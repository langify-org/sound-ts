import * as assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as url from "node:url";
import { extractPrograms, type SoundProgram } from "./extract.ts";
import { type SoundTy, type SoundVal, jsToSoundVal } from "./runtime.ts";
import * as validCore from "../examples/valid-core.ts";
import * as rt from "./runtime.ts";

const THIS_DIR = path.dirname(url.fileURLToPath(import.meta.url));
const BRIDGE_DIR = path.resolve(THIS_DIR, "..");
const REPO_DIR = path.resolve(BRIDGE_DIR, "..");
const TSCONFIG_PATH = path.resolve(BRIDGE_DIR, "tsconfig.json");

interface BatchReq {
  id: string;
  kind: "check" | "lint" | "eval";
  program: SoundProgram;
  fn?: string;
  args?: SoundVal[];
  fuel?: number;
}

interface BatchDiagnostic {
  code: string;
  declKind: string;
  declName: string;
  span?: { file: string; line: number; col: number } | null;
  message: string;
}

interface BatchResp {
  id: string;
  checked: boolean;
  diagnostics?: BatchDiagnostic[];
  outcome?: {
    tag: "ok" | "thrown" | "stuck" | "outOfFuel";
    val?: SoundVal;
    heap?: [string, SoundVal][];
    msg?: string;
  };
}

function runLeanBatch(reqs: BatchReq[]): Map<string, BatchResp> {
  const tmpFile = path.join(os.tmpdir(), `sound-ts-batch-${process.pid}-${Date.now()}.json`);
  fs.writeFileSync(tmpFile, JSON.stringify(reqs), "utf8");
  try {
    const stdout = execFileSync(
      "lake",
      ["env", "lean", "--run", "Main.lean", "batch", tmpFile],
      { cwd: REPO_DIR, encoding: "utf8", maxBuffer: 16 * 1024 * 1024 },
    );
    const parsed = JSON.parse(stdout.trim()) as BatchResp[];
    const map = new Map<string, BatchResp>();
    for (const item of parsed) {
      map.set(item.id, item);
    }
    return map;
  } finally {
    fs.rmSync(tmpFile, { force: true });
  }
}

// ---------- Deterministic Seeded PRNG + 60-Case Differential Fuzzer ----------

function makePrng(seed: number): () => number {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(s ^ (s >>> 15), 1 | s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

interface FuzzNode {
  ty: SoundTy;
  expr: Record<string, unknown>;
  js: string;
}

interface FuzzCase {
  id: string;
  program: SoundProgram;
  fnName: string;
  retTy: SoundTy;
  jsEval: () => unknown;
}

const POS_INT_SCHEMA = {
  name: "PositiveInt",
  baseTy: { tag: "int" } as SoundTy,
  param: "n",
  pred: {
    tag: "binOp",
    op: "ltInt",
    lhs: { tag: "intLit", val: 0 },
    rhs: { tag: "var", name: "n" },
  },
};

const NON_EMPTY_STR_SCHEMA = {
  name: "NonEmptyStr",
  baseTy: { tag: "str" } as SoundTy,
  param: "s",
  pred: {
    tag: "binOp",
    op: "ltInt",
    lhs: { tag: "intLit", val: 0 },
    rhs: { tag: "unOp", op: "strLen", arg: { tag: "var", name: "s" } },
  },
};

const POS_RT_SCHEMA = rt.defineSchema("PositiveInt", (n: number) => n > 0);
const NES_RT_SCHEMA = rt.defineSchema("NonEmptyStr", (s: string) => s.length > 0);

function generateFuzzCase(idx: number, rand: () => number): FuzzCase {
  let varCounter = 0;
  const freshVar = (prefix: string): string => `${prefix}_${idx}_${varCounter++}`;
  const randInt = (min: number, max: number): number =>
    min + Math.floor(rand() * (max - min + 1));
  const pick = <T,>(arr: readonly T[]): T => arr[Math.floor(rand() * arr.length)]!;

  const helperArgName = "h_x";
  const helperMult = randInt(-4, 5);
  const helperBias = randInt(-7, 7);
  const helperFn = {
    name: "helperLinear",
    params: [[helperArgName, { tag: "int" } as SoundTy]] as [string, SoundTy][],
    retTy: { tag: "int" } as SoundTy,
    body: {
      tag: "binOp",
      op: "add",
      lhs: {
        tag: "binOp",
        op: "mul",
        lhs: { tag: "var", name: helperArgName },
        rhs: { tag: "intLit", val: helperMult },
      },
      rhs: { tag: "intLit", val: helperBias },
    },
    exported: false,
    layer: "core" as const,
  };
  const helperLinear = (x: number): number => {
    const res = x * helperMult + helperBias;
    return res === 0 ? 0 : res;
  };

  interface EnvBinding {
    name: string;
    ty: SoundTy;
  }

  const words = ["", "a", "ts", "lean", "sound", "ok", "err"];

  function genInt(env: EnvBinding[], depth: number): FuzzNode {
    const intVars = env.filter((b) => b.ty.tag === "int");
    if (depth <= 0) {
      if (intVars.length > 0 && rand() < 0.45) {
        const chosen = pick(intVars);
        return { ty: { tag: "int" }, expr: { tag: "var", name: chosen.name }, js: chosen.name };
      }
      const n = randInt(-12, 12);
      return { ty: { tag: "int" }, expr: { tag: "intLit", val: n }, js: `(${n})` };
    }

    const choice = randInt(0, 8);
    if (choice === 0) {
      const a = genInt(env, depth - 1);
      const b = genInt(env, depth - 1);
      const op = pick(["add", "sub", "mul"] as const);
      const jsOp = op === "add" ? "+" : op === "sub" ? "-" : "*";
      return {
        ty: { tag: "int" },
        expr: { tag: "binOp", op, lhs: a.expr, rhs: b.expr },
        js: `norm0(${a.js} ${jsOp} ${b.js})`,
      };
    }
    if (choice === 1) {
      const a = genInt(env, depth - 1);
      return {
        ty: { tag: "int" },
        expr: { tag: "unOp", op: "negInt", arg: a.expr },
        js: `norm0(-(${a.js}))`,
      };
    }
    if (choice === 2) {
      const s = genStr(env, depth - 1);
      return {
        ty: { tag: "int" },
        expr: { tag: "unOp", op: "strLen", arg: s.expr },
        js: `(${s.js}).length`,
      };
    }
    if (choice === 3) {
      const c = genBool(env, depth - 1);
      const t = genInt(env, depth - 1);
      const e = genInt(env, depth - 1);
      return {
        ty: { tag: "int" },
        expr: { tag: "ifElse", cond: c.expr, thenBr: t.expr, elseBr: e.expr },
        js: `(${c.js} ? ${t.js} : ${e.js})`,
      };
    }
    if (choice === 4) {
      // letConst binding
      const vName = freshVar("v");
      const rhs = genInt(env, depth - 1);
      const body = genInt([...env, { name: vName, ty: { tag: "int" } }], depth - 1);
      return {
        ty: { tag: "int" },
        expr: { tag: "letConst", name: vName, ty: { tag: "int" }, rhs: rhs.expr, body: body.expr },
        js: `((${vName}) => ${body.js})(${rhs.js})`,
      };
    }
    if (choice === 5) {
      // safeDiv + matchResult
      const num = genInt(env, depth - 1);
      const rawDen = randInt(-3, 3);
      const denNode: FuzzNode = {
        ty: { tag: "int" },
        expr: { tag: "intLit", val: rawDen },
        js: `(${rawDen})`,
      };
      const okV = freshVar("q");
      const errV = freshVar("derr");
      const okBody = genInt([...env, { name: okV, ty: { tag: "int" } }], depth - 2);
      const errLenNode: FuzzNode = {
        ty: { tag: "int" },
        expr: { tag: "unOp", op: "strLen", arg: { tag: "var", name: errV } },
        js: `(${errV}).length`,
      };
      return {
        ty: { tag: "int" },
        expr: {
          tag: "matchResult",
          scrut: { tag: "binOp", op: "safeDiv", lhs: num.expr, rhs: denNode.expr },
          okVar: okV,
          okBr: okBody.expr,
          errVar: errV,
          errBr: errLenNode.expr,
        },
        js: `rt.matchResult(rt.safeDiv(${num.js}, ${denNode.js}), (${okV}) => ${okBody.js}, (${errV}) => ${errLenNode.js})`,
      };
    }
    if (choice === 6) {
      // List map + filter + reduce
      const xsLen = randInt(0, 4);
      const elems = Array.from({ length: xsLen }, () => genInt(env, 0));
      const mVar = freshVar("m");
      const fVar = freshVar("f");
      const accVar = freshVar("acc");
      const rVar = freshVar("rv");
      const delta = randInt(-3, 4);
      const thresh = randInt(-5, 3);
      const initNode = genInt(env, 0);
      const xsExpr = { tag: "listLit", elemTy: { tag: "int" }, elems: elems.map((e) => e.expr) };
      const xsJs = `[${elems.map((e) => e.js).join(", ")}]`;
      return {
        ty: { tag: "int" },
        expr: {
          tag: "listReduce",
          xs: {
            tag: "listFilter",
            xs: {
              tag: "listMap",
              xs: xsExpr,
              elemVar: mVar,
              body: {
                tag: "binOp",
                op: "add",
                lhs: { tag: "var", name: mVar },
                rhs: { tag: "intLit", val: delta },
              },
            },
            elemVar: fVar,
            pred: {
              tag: "binOp",
              op: "ltInt",
              lhs: { tag: "intLit", val: thresh },
              rhs: { tag: "var", name: fVar },
            },
          },
          init: initNode.expr,
          accVar,
          elemVar: rVar,
          body: {
            tag: "binOp",
            op: "add",
            lhs: { tag: "var", name: accVar },
            rhs: { tag: "var", name: rVar },
          },
        },
        js: `${xsJs}.map((${mVar}) => norm0(${mVar} + (${delta}))).filter((${fVar}) => (${thresh}) < ${fVar}).reduce((${accVar}, ${rVar}) => norm0(${accVar} + ${rVar}), ${initNode.js})`,
      };
    }
    if (choice === 7) {
      // ADT + exhaustive switch
      const adtTy: SoundTy = {
        tag: "adt",
        variants: [
          ["num", { tag: "int" }],
          ["word", { tag: "str" }],
        ],
      };
      const useNum = rand() < 0.5;
      const pNode = useNum ? genInt(env, depth - 1) : genStr(env, depth - 1);
      const scrutExpr = {
        tag: "adtCtor",
        ctorTag: useNum ? "num" : "word",
        payload: pNode.expr,
        adtTy,
      };
      const scrutJs = `({ tag: ${JSON.stringify(useNum ? "num" : "word")}, value: ${pNode.js} })`;
      const nb = freshVar("nb");
      const wb = freshVar("wb");
      const nBr = genInt([...env, { name: nb, ty: { tag: "int" } }], depth - 2);
      const wBr: FuzzNode = {
        ty: { tag: "int" },
        expr: {
          tag: "binOp",
          op: "mul",
          lhs: { tag: "unOp", op: "strLen", arg: { tag: "var", name: wb } },
          rhs: { tag: "intLit", val: 3 },
        },
        js: `norm0((${wb}).length * 3)`,
      };
      return {
        ty: { tag: "int" },
        expr: {
          tag: "switch",
          scrut: scrutExpr,
          cases: [
            ["num", nb, nBr.expr],
            ["word", wb, wBr.expr],
          ],
        },
        js: `rt.matchAdt(${scrutJs}, { num: (${nb}) => ${nBr.js}, word: (${wb}) => ${wBr.js} })`,
      };
    }
    // choice === 8: schemaDecode + brandUnwrap + callFunc + record fieldGet
    const rawNode = genInt(env, depth - 1);
    const pBrand = freshVar("pb");
    const eStr = freshVar("es");
    const helperArg = {
      tag: "matchResult",
      scrut: { tag: "schemaDecode", schemaName: "PositiveInt", raw: rawNode.expr },
      okVar: pBrand,
      okBr: {
        tag: "callFunc",
        fnName: "helperLinear",
        args: [{ tag: "brandUnwrap", target: { tag: "var", name: pBrand } }],
      },
      errVar: eStr,
      errBr: { tag: "unOp", op: "strLen", arg: { tag: "var", name: eStr } },
    };
    const helperJs = `rt.matchResult(rt.schemaDecode(posSchema, ${rawNode.js}), (${pBrand}) => helperLinear(rt.brandUnwrap(${pBrand})), (${eStr}) => (${eStr}).length)`;
    return {
      ty: { tag: "int" },
      expr: {
        tag: "fieldGet",
        target: {
          tag: "recordLit",
          fields: [
            ["val", helperArg],
            ["tag", { tag: "strLit", val: "fuzz" }],
          ],
        },
        field: "val",
      },
      js: `({ val: ${helperJs}, tag: "fuzz" }).val`,
    };
  }

  function genStr(env: EnvBinding[], depth: number): FuzzNode {
    if (depth <= 0 || rand() < 0.4) {
      const s = pick(words);
      return { ty: { tag: "str" }, expr: { tag: "strLit", val: s }, js: JSON.stringify(s) };
    }
    if (rand() < 0.5) {
      const a = genStr(env, depth - 1);
      const b = genStr(env, depth - 1);
      return {
        ty: { tag: "str" },
        expr: { tag: "binOp", op: "strConcat", lhs: a.expr, rhs: b.expr },
        js: `(${a.js} + ${b.js})`,
      };
    }
    const rawS = genStr(env, depth - 1);
    const bVar = freshVar("sb");
    const eVar = freshVar("se");
    return {
      ty: { tag: "str" },
      expr: {
        tag: "matchResult",
        scrut: { tag: "schemaDecode", schemaName: "NonEmptyStr", raw: rawS.expr },
        okVar: bVar,
        okBr: { tag: "brandUnwrap", target: { tag: "var", name: bVar } },
        errVar: eVar,
        errBr: { tag: "var", name: eVar },
      },
      js: `rt.matchResult(rt.schemaDecode(nesSchema, ${rawS.js}), (${bVar}) => rt.brandUnwrap(${bVar}), (${eVar}) => ${eVar})`,
    };
  }

  function genBool(env: EnvBinding[], depth: number): FuzzNode {
    if (depth <= 0) {
      const b = rand() < 0.5;
      return { ty: { tag: "bool" }, expr: { tag: "boolLit", val: b }, js: `${b}` };
    }
    const c = randInt(0, 4);
    if (c === 0) {
      const a = genInt(env, depth - 1);
      const b = genInt(env, depth - 1);
      const op = pick(["ltInt", "eqInt"] as const);
      const jsOp = op === "ltInt" ? "<" : "===";
      return {
        ty: { tag: "bool" },
        expr: { tag: "binOp", op, lhs: a.expr, rhs: b.expr },
        js: `(${a.js} ${jsOp} ${b.js})`,
      };
    }
    if (c === 1) {
      const a = genStr(env, depth - 1);
      const b = genStr(env, depth - 1);
      return {
        ty: { tag: "bool" },
        expr: { tag: "binOp", op: "eqStr", lhs: a.expr, rhs: b.expr },
        js: `(${a.js} === ${b.js})`,
      };
    }
    if (c === 2) {
      const a = genBool(env, depth - 1);
      return {
        ty: { tag: "bool" },
        expr: { tag: "unOp", op: "notBool", arg: a.expr },
        js: `(!(${a.js}))`,
      };
    }
    const a = genBool(env, depth - 1);
    const b = genBool(env, depth - 1);
    const op = pick(["andBool", "orBool", "eqBool"] as const);
    const jsOp = op === "andBool" ? "&&" : op === "orBool" ? "||" : "===";
    return {
      ty: { tag: "bool" },
      expr: { tag: "binOp", op, lhs: a.expr, rhs: b.expr },
      js: `(${a.js} ${jsOp} ${b.js})`,
    };
  }

  // Generate diverse top-level return types across the 60 cases
  const topKind = idx % 4;
  const root: FuzzNode =
    topKind === 0
      ? genInt([], 3)
      : topKind === 1
        ? (() => {
            const left = genInt([], 2);
            const flag = genBool([], 2);
            const label = genStr([], 1);
            return {
              ty: {
                tag: "record",
                fields: [
                  ["score", { tag: "int" }],
                  ["flag", { tag: "bool" }],
                  ["label", { tag: "str" }],
                ],
              },
              expr: {
                tag: "recordLit",
                fields: [
                  ["score", left.expr],
                  ["flag", flag.expr],
                  ["label", label.expr],
                ],
              },
              js: `({ score: ${left.js}, flag: ${flag.js}, label: ${label.js} })`,
            };
          })()
        : topKind === 2
          ? (() => {
              const a = genInt([], 2);
              const b = randInt(-3, 3);
              return {
                ty: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } },
                expr: {
                  tag: "binOp",
                  op: "safeDiv",
                  lhs: a.expr,
                  rhs: { tag: "intLit", val: b },
                },
                js: `rt.safeDiv(${a.js}, ${b})`,
              };
            })()
          : genStr([], 2);

  const fnName = `fuzzMain_${idx}`;
  const mainFn = {
    name: fnName,
    params: [] as [string, SoundTy][],
    retTy: root.ty,
    body: root.expr,
    exported: true,
    layer: "core" as const,
  };
  const program: SoundProgram = {
    schemas: [NON_EMPTY_STR_SCHEMA, POS_INT_SCHEMA],
    ffis: [],
    funcs: [mainFn, helperFn],
  };

  const compiled = new Function(
    "rt",
    "posSchema",
    "nesSchema",
    "helperLinear",
    "norm0",
    `"use strict"; return (${root.js});`,
  ) as (
    rtMod: typeof rt,
    p: typeof POS_RT_SCHEMA,
    n: typeof NES_RT_SCHEMA,
    h: (x: number) => number,
    norm0: (x: number) => number,
  ) => unknown;

  const norm0 = (x: number): number => (x === 0 ? 0 : x);

  return {
    id: `fuzz_${idx}`,
    program,
    fnName,
    retTy: root.ty,
    jsEval: () => compiled(rt, POS_RT_SCHEMA, NES_RT_SCHEMA, helperLinear, norm0),
  };
}

// ---------- Main Test Suite ----------

const VALID_FILES = ["examples/valid-core.ts", "examples/valid-layered.ts"];
const DIRTY_FILES = [
  "examples/dirty-throw.ts",
  "examples/dirty-while.ts",
  "examples/dirty-cast.ts",
  "examples/dirty-impure.ts",
  "examples/dirty-default-switch.ts",
  "examples/dirty-missing-case.ts",
  "examples/dirty-recursion.ts",
  "examples/dirty-core-ffi.ts",
];

console.log("=== Part 1: TypeScript Compiler API Extraction -> Lean checkProgram ===");
const allExampleAbs = [...VALID_FILES, ...DIRTY_FILES].map((rel) => path.resolve(BRIDGE_DIR, rel));
const extractedMap = extractPrograms(allExampleAbs, TSCONFIG_PATH);

const batchReqs: BatchReq[] = [];
for (const rel of [...VALID_FILES, ...DIRTY_FILES]) {
  const abs = path.resolve(BRIDGE_DIR, rel);
  const prog = extractedMap.get(abs)!;
  batchReqs.push({ id: `ex:${rel}`, kind: "lint", program: prog });
}

console.log("=== Preparing Part 2: Concrete Node.js V8 vs Lean 4 evalFuel ===");
const validCoreProg = extractedMap.get(path.resolve(BRIDGE_DIR, "examples/valid-core.ts"))!;

interface ConcreteTest {
  id: string;
  fn: string;
  argsJson: SoundVal[];
  retTy: SoundTy;
  jsVal: unknown;
}

const concreteTests: ConcreteTest[] = [
  { id: "c:parsePos:5", fn: "parsePositive", argsJson: [{ tag: "vInt", val: 5 }], retTy: { tag: "result", ok: { tag: "brand", name: "PositiveInt" }, err: { tag: "str" } }, jsVal: validCore.parsePositive(5) },
  { id: "c:parsePos:0", fn: "parsePositive", argsJson: [{ tag: "vInt", val: 0 }], retTy: { tag: "result", ok: { tag: "brand", name: "PositiveInt" }, err: { tag: "str" } }, jsVal: validCore.parsePositive(0) },
  { id: "c:parsePos:-3", fn: "parsePositive", argsJson: [{ tag: "vInt", val: -3 }], retTy: { tag: "result", ok: { tag: "brand", name: "PositiveInt" }, err: { tag: "str" } }, jsVal: validCore.parsePositive(-3) },
  { id: "c:unwrap:5", fn: "unwrapDoublePos", argsJson: [{ tag: "vBrand", name: "PositiveInt", raw: { tag: "vInt", val: 5 } }], retTy: { tag: "int" }, jsVal: validCore.unwrapDoublePos(5 as validCore.PositiveInt) },
  { id: "c:double:6", fn: "doubleIfPositive", argsJson: [{ tag: "vInt", val: 6 }], retTy: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } }, jsVal: validCore.doubleIfPositive(6) },
  { id: "c:double:-3", fn: "doubleIfPositive", argsJson: [{ tag: "vInt", val: -3 }], retTy: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } }, jsVal: validCore.doubleIfPositive(-3) },
  { id: "c:div:10:2", fn: "safeRatio", argsJson: [{ tag: "vInt", val: 10 }, { tag: "vInt", val: 2 }], retTy: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(10, 2) },
  { id: "c:div:10:0", fn: "safeRatio", argsJson: [{ tag: "vInt", val: 10 }, { tag: "vInt", val: 0 }], retTy: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(10, 0) },
  { id: "c:div:-7:2", fn: "safeRatio", argsJson: [{ tag: "vInt", val: -7 }, { tag: "vInt", val: 2 }], retTy: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(-7, 2) },
  { id: "c:div:7:-2", fn: "safeRatio", argsJson: [{ tag: "vInt", val: 7 }, { tag: "vInt", val: -2 }], retTy: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(7, -2) },
  { id: "c:div:-7:-2", fn: "safeRatio", argsJson: [{ tag: "vInt", val: -7 }, { tag: "vInt", val: -2 }], retTy: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(-7, -2) },
  { id: "c:status:ok:4", fn: "classifyStatus", argsJson: [{ tag: "vAdt", ctorTag: "ok", payload: { tag: "vInt", val: 4 } }], retTy: { tag: "str" }, jsVal: validCore.classifyStatus({ tag: "ok", value: 4 }) },
  { id: "c:status:ok:-1", fn: "classifyStatus", argsJson: [{ tag: "vAdt", ctorTag: "ok", payload: { tag: "vInt", val: -1 } }], retTy: { tag: "str" }, jsVal: validCore.classifyStatus({ tag: "ok", value: -1 }) },
  { id: "c:status:err", fn: "classifyStatus", argsJson: [{ tag: "vAdt", ctorTag: "err", payload: { tag: "vStr", val: "bad" } }], retTy: { tag: "str" }, jsVal: validCore.classifyStatus({ tag: "err", value: "bad" }) },
  { id: "c:sum:empty", fn: "sumPositives", argsJson: [{ tag: "vList", elems: [] }], retTy: { tag: "int" }, jsVal: validCore.sumPositives([]) },
  { id: "c:sum:mixed", fn: "sumPositives", argsJson: [{ tag: "vList", elems: [-3, 5, 0, 7, -1].map((n) => ({ tag: "vInt", val: n })) }], retTy: { tag: "int" }, jsVal: validCore.sumPositives([-3, 5, 0, 7, -1]) },
  { id: "c:rec:mixed", fn: "summaryRecord", argsJson: [{ tag: "vList", elems: [1, -2, 4].map((n) => ({ tag: "vInt", val: n })) }], retTy: { tag: "int" }, jsVal: validCore.summaryRecord([1, -2, 4]) },
];

for (const tc of concreteTests) {
  batchReqs.push({
    id: tc.id,
    kind: "eval",
    program: validCoreProg,
    fn: tc.fn,
    args: tc.argsJson,
    fuel: 200,
  });
}

console.log("=== Preparing Part 3: 60-Case Deterministic Differential Fuzzing (V8 vs Lean) ===");
const FUZZ_COUNT = 60;
const rand = makePrng(0x50a9d75);
const fuzzCases: FuzzCase[] = [];
for (let i = 0; i < FUZZ_COUNT; i++) {
  const fc = generateFuzzCase(i, rand);
  fuzzCases.push(fc);
  batchReqs.push({
    id: fc.id,
    kind: "eval",
    program: fc.program,
    fn: fc.fnName,
    args: [],
    fuel: 300,
  });
}

const respMap = runLeanBatch(batchReqs);

// Verify Part 1
for (const rel of VALID_FILES) {
  const r = respMap.get(`ex:${rel}`)!;
  assert.equal(r.checked, true, `Expected valid file '${rel}' to pass lint`);
  assert.equal(r.diagnostics?.length ?? 0, 0, `Expected empty diagnostics for '${rel}'`);
  console.log(`[PASS] E2E lint accepted: ${rel}`);
}
for (const rel of DIRTY_FILES) {
  const r = respMap.get(`ex:${rel}`)!;
  assert.equal(r.checked, false, `Expected dirty file '${rel}' to fail lint`);
  assert.ok((r.diagnostics?.length ?? 0) >= 1, `Expected diagnostics for '${rel}'`);
  const d0 = r.diagnostics![0]!;
  assert.ok(d0.span && d0.span.file.endsWith(rel) && d0.span.line >= 1, `Expected valid SourceSpan for '${rel}'`);
  console.log(`[PASS] E2E lint rejected (${d0.code} @ line ${d0.span.line}): ${rel}`);
}

// Verify Part 2
for (const tc of concreteTests) {
  const r = respMap.get(tc.id)!;
  assert.equal(r.checked, true, `${tc.id} program must be checked`);
  assert.equal(r.outcome?.tag, "ok", `${tc.id} must terminate .ok`);
  assert.deepEqual(r.outcome?.heap, [], `${tc.id} core must not mutate heap`);
  const expected = jsToSoundVal(tc.retTy, tc.jsVal);
  assert.deepEqual(r.outcome?.val, expected, `${tc.id} V8 vs Lean mismatch`);
}
console.log(`[PASS] Concrete V8 vs Lean 4 differential check (${concreteTests.length}/${concreteTests.length} exact matches)`);

// Verify Part 3
for (const fc of fuzzCases) {
  const r = respMap.get(fc.id)!;
  assert.equal(r.checked, true, `${fc.id} failed checkProgram`);
  assert.equal(r.outcome?.tag, "ok", `${fc.id} outcome was ${r.outcome?.tag}`);
  assert.deepEqual(r.outcome?.heap, [], `${fc.id} core mutated heap`);
  const v8Val = jsToSoundVal(fc.retTy, fc.jsEval());
  assert.deepEqual(r.outcome?.val, v8Val, `${fc.id} V8 vs Lean divergence`);
}
console.log(`[PASS] Differential fuzzing (${FUZZ_COUNT}/${FUZZ_COUNT} random ts_mini programs match identically between Node.js V8 and Lean 4)`);
