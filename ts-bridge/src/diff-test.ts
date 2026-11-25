import * as assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as url from "node:url";
import { extractBundledProgram, extractPrograms, type SoundProgram } from "./extract.ts";
import { type SoundTy, type SoundVal, jsToSoundVal } from "./runtime.ts";
import * as validCore from "../examples/valid-core.ts";
import * as validSub from "../examples/valid-subtyping-closures.ts";
import * as pipelineMod from "../realistic-app/pipeline.ts";
import * as syncShellMod from "../realistic-app/sync-shell.ts";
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

// ---------- Deterministic Seeded PRNG + 60-Case Differential Fuzzer (v0.5) ----------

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
    lhs: { tag: "intLit", val: "0" },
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
    lhs: { tag: "intLit", val: "0" },
    rhs: { tag: "unOp", op: "strLen", arg: { tag: "var", name: "s" } },
  },
};

const POS_RT_SCHEMA = rt.defineSchema("PositiveInt", (n: bigint) => n > 0n);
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
        rhs: { tag: "intLit", val: String(helperMult) },
      },
      rhs: { tag: "intLit", val: String(helperBias) },
    },
    exported: false,
    layer: "core" as const,
  };
  const helperLinear = (x: bigint): bigint => x * BigInt(helperMult) + BigInt(helperBias);

  interface EnvBinding {
    name: string;
    ty: SoundTy;
  }

  const words = ["", "a", "ts", "lean", "sound", "ok", "err"];

  function genSafeInt(env: EnvBinding[], depth: number): FuzzNode {
    const safeVars = env.filter((b) => b.ty.tag === "safeInt");
    if (depth <= 0) {
      if (safeVars.length > 0 && rand() < 0.45) {
        const chosen = pick(safeVars);
        return { ty: { tag: "safeInt" }, expr: { tag: "var", name: chosen.name }, js: chosen.name };
      }
      const n = randInt(-20, 20);
      return { ty: { tag: "safeInt" }, expr: { tag: "safeIntLit", val: n }, js: `(${n})` };
    }

    const choice = randInt(0, 4);
    if (choice === 0) {
      // Checked 53-bit arithmetic near boundary or small range
      const a = rand() < 0.25
        ? { ty: { tag: "safeInt" } as SoundTy, expr: { tag: "safeIntLit", val: 9007199254740990 }, js: "9007199254740990" }
        : genSafeInt(env, depth - 1);
      const b = rand() < 0.25
        ? { ty: { tag: "safeInt" } as SoundTy, expr: { tag: "safeIntLit", val: 5 }, js: "5" }
        : genSafeInt(env, depth - 1);
      const op = pick(["safeAdd", "safeSub", "safeMul", "safeDiv53"] as const);
      const okV = freshVar("sok");
      const errV = freshVar("serr");
      const fallback = randInt(-5, 5);
      return {
        ty: { tag: "safeInt" },
        expr: {
          tag: "matchResult",
          scrut: { tag: "binOp", op, lhs: a.expr, rhs: b.expr },
          okVar: okV,
          okBr: { tag: "var", name: okV },
          errVar: errV,
          errBr: { tag: "safeIntLit", val: fallback },
        },
        js: `rt.matchResult(rt.${op}(${a.js}, ${b.js}), (${okV}) => ${okV}, (${errV}) => (${fallback}))`,
      };
    }
    if (choice === 1) {
      // First-class Pure Closure + Width Record Subtyping
      const paramName = freshVar("rec");
      const lamBody: FuzzNode = {
        ty: { tag: "safeInt" },
        expr: { tag: "fieldGet", target: { tag: "var", name: paramName }, field: "v" },
        js: `${paramName}.v`,
      };
      const valNode = genSafeInt(env, depth - 1);
      const narrowTy: SoundTy = { tag: "record", fields: [["v", { tag: "safeInt" }]] };
      return {
        ty: { tag: "safeInt" },
        expr: {
          tag: "callClosure",
          callee: {
            tag: "lam",
            isShell: false,
            params: [[paramName, narrowTy]],
            retTy: { tag: "safeInt" },
            body: lamBody.expr,
          },
          args: [
            {
              tag: "recordLit",
              fields: [
                ["extra", { tag: "boolLit", val: true }],
                ["v", valNode.expr],
              ],
            },
          ],
        },
        js: `(((${paramName}) => ${lamBody.js})({ extra: true, v: ${valNode.js} }))`,
      };
    }
    if (choice === 2) {
      // Option + matchOpt
      const optSomeVal = genSafeInt(env, depth - 1);
      const noneBrVal = genSafeInt(env, depth - 1);
      const useSome = rand() < 0.6;
      const optExpr = useSome
        ? { tag: "optSome", val: optSomeVal.expr }
        : { tag: "optNone", elemTy: { tag: "safeInt" } };
      const optJs = useSome ? `rt.some(${optSomeVal.js})` : `rt.none()`;
      const ov = freshVar("ov");
      return {
        ty: { tag: "safeInt" },
        expr: {
          tag: "matchOpt",
          scrut: optExpr,
          someVar: ov,
          someBr: { tag: "unOp", op: "negSafeInt", arg: { tag: "var", name: ov } },
          noneBr: noneBrVal.expr,
        },
        js: `rt.matchOption(${optJs}, (${ov}) => norm0(-(${ov})), () => ${noneBrVal.js})`,
      };
    }
    const c = genBool(env, depth - 1);
    const t = genSafeInt(env, depth - 1);
    const e = genSafeInt(env, depth - 1);
    return {
      ty: { tag: "safeInt" },
      expr: { tag: "ifElse", cond: c.expr, thenBr: t.expr, elseBr: e.expr },
      js: `(${c.js} ? ${t.js} : ${e.js})`,
    };
  }

  function genBigInt(env: EnvBinding[], depth: number): FuzzNode {
    const intVars = env.filter((b) => b.ty.tag === "int");
    if (depth <= 0) {
      if (intVars.length > 0 && rand() < 0.45) {
        const chosen = pick(intVars);
        return { ty: { tag: "int" }, expr: { tag: "var", name: chosen.name }, js: chosen.name };
      }
      const n = rand() < 0.15 ? (1n << 70n) + BigInt(randInt(1, 50)) : BigInt(randInt(-12, 12));
      return { ty: { tag: "int" }, expr: { tag: "intLit", val: n.toString() }, js: `(${n}n)` };
    }

    const choice = randInt(0, 7);
    if (choice === 0) {
      const a = genBigInt(env, depth - 1);
      const b = genBigInt(env, depth - 1);
      const op = pick(["add", "sub", "mul"] as const);
      const jsOp = op === "add" ? "+" : op === "sub" ? "-" : "*";
      return {
        ty: { tag: "int" },
        expr: { tag: "binOp", op, lhs: a.expr, rhs: b.expr },
        js: `(${a.js} ${jsOp} ${b.js})`,
      };
    }
    if (choice === 1) {
      const a = genBigInt(env, depth - 1);
      return {
        ty: { tag: "int" },
        expr: { tag: "unOp", op: "negInt", arg: a.expr },
        js: `(-(${a.js}))`,
      };
    }
    if (choice === 2) {
      const s = genStr(env, depth - 1);
      return {
        ty: { tag: "int" },
        expr: { tag: "unOp", op: "strLen", arg: s.expr },
        js: `BigInt((${s.js}).length)`,
      };
    }
    if (choice === 3) {
      const c = genBool(env, depth - 1);
      const t = genBigInt(env, depth - 1);
      const e = genBigInt(env, depth - 1);
      return {
        ty: { tag: "int" },
        expr: { tag: "ifElse", cond: c.expr, thenBr: t.expr, elseBr: e.expr },
        js: `(${c.js} ? ${t.js} : ${e.js})`,
      };
    }
    if (choice === 4) {
      const vName = freshVar("v");
      const rhs = genBigInt(env, depth - 1);
      const body = genBigInt([...env, { name: vName, ty: { tag: "int" } }], depth - 1);
      return {
        ty: { tag: "int" },
        expr: { tag: "letConst", name: vName, ty: { tag: "int" }, rhs: rhs.expr, body: body.expr },
        js: `((${vName}) => ${body.js})(${rhs.js})`,
      };
    }
    if (choice === 5) {
      const num = genBigInt(env, depth - 1);
      const rawDen = randInt(-3, 3);
      const denNode: FuzzNode = {
        ty: { tag: "int" },
        expr: { tag: "intLit", val: String(rawDen) },
        js: `(${rawDen}n)`,
      };
      const okV = freshVar("q");
      const errV = freshVar("derr");
      const okBody = genBigInt([...env, { name: okV, ty: { tag: "int" } }], depth - 2);
      const errLenNode: FuzzNode = {
        ty: { tag: "int" },
        expr: { tag: "unOp", op: "strLen", arg: { tag: "var", name: errV } },
        js: `BigInt((${errV}).length)`,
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
        js: `rt.matchResult(rt.safeDivBig(${num.js}, ${denNode.js}), (${okV}) => ${okBody.js}, (${errV}) => ${errLenNode.js})`,
      };
    }
    if (choice === 6) {
      const xsLen = randInt(0, 4);
      const elems = Array.from({ length: xsLen }, () => genBigInt(env, 0));
      const mVar = freshVar("m");
      const fVar = freshVar("f");
      const accVar = freshVar("acc");
      const rVar = freshVar("rv");
      const delta = randInt(-3, 4);
      const thresh = randInt(-5, 3);
      const initNode = genBigInt(env, 0);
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
                rhs: { tag: "intLit", val: String(delta) },
              },
            },
            elemVar: fVar,
            pred: {
              tag: "binOp",
              op: "ltInt",
              lhs: { tag: "intLit", val: String(thresh) },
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
        js: `${xsJs}.map((${mVar}) => (${mVar} + (${delta}n))).filter((${fVar}) => (${thresh}n) < ${fVar}).reduce((${accVar}, ${rVar}) => (${accVar} + ${rVar}), ${initNode.js})`,
      };
    }
    const rawNode = genBigInt(env, depth - 1);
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
    const helperJs = `rt.matchResult(rt.schemaDecode(posSchema, ${rawNode.js}), (${pBrand}) => helperLinear(rt.brandUnwrap(${pBrand})), (${eStr}) => BigInt((${eStr}).length))`;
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
      const a = genBigInt(env, depth - 1);
      const b = genBigInt(env, depth - 1);
      const op = pick(["ltInt", "eqInt"] as const);
      const jsOp = op === "ltInt" ? "<" : "===";
      return {
        ty: { tag: "bool" },
        expr: { tag: "binOp", op, lhs: a.expr, rhs: b.expr },
        js: `(${a.js} ${jsOp} ${b.js})`,
      };
    }
    if (c === 1) {
      const a = genSafeInt(env, depth - 1);
      const b = genSafeInt(env, depth - 1);
      const op = pick(["ltSafeInt", "eqSafeInt"] as const);
      const jsOp = op === "ltSafeInt" ? "<" : "===";
      return {
        ty: { tag: "bool" },
        expr: { tag: "binOp", op, lhs: a.expr, rhs: b.expr },
        js: `(${a.js} ${jsOp} ${b.js})`,
      };
    }
    if (c === 2) {
      const a = genStr(env, depth - 1);
      const b = genStr(env, depth - 1);
      return {
        ty: { tag: "bool" },
        expr: { tag: "binOp", op: "eqStr", lhs: a.expr, rhs: b.expr },
        js: `(${a.js} === ${b.js})`,
      };
    }
    if (c === 3) {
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

  const topKind = idx % 5;
  const root: FuzzNode =
    topKind === 0
      ? genBigInt([], 3)
      : topKind === 1
        ? genSafeInt([], 3)
        : topKind === 2
          ? (() => {
              const left = genSafeInt([], 2);
              const flag = genBool([], 2);
              const label = genStr([], 1);
              return {
                ty: {
                  tag: "record",
                  fields: [
                    ["score", { tag: "safeInt" }],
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
          : topKind === 3
            ? (() => {
                const a = genBigInt([], 2);
                const b = randInt(-3, 3);
                return {
                  ty: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } },
                  expr: {
                    tag: "binOp",
                    op: "safeDiv",
                    lhs: a.expr,
                    rhs: { tag: "intLit", val: String(b) },
                  },
                  js: `rt.safeDivBig(${a.js}, ${b}n)`,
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
    h: (x: bigint) => bigint,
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

const VALID_FILES = [
  "examples/valid-core.ts",
  "examples/valid-layered.ts",
  "examples/valid-subtyping-closures.ts",
];
const DIRTY_FILES = [
  "examples/dirty-throw.ts",
  "examples/dirty-while.ts",
  "examples/dirty-cast.ts",
  "examples/dirty-impure.ts",
  "examples/dirty-default-switch.ts",
  "examples/dirty-missing-case.ts",
  "examples/dirty-recursion.ts",
  "examples/dirty-core-ffi.ts",
  "examples/dirty-unchecked-arith.ts",
  "examples/dirty-overflow-lit.ts",
];

console.log("=== Part 1: TypeScript Compiler API Extraction -> Lean checkProgram / diagnoseProgram ===");
const allExampleAbs = [...VALID_FILES, ...DIRTY_FILES].map((rel) => path.resolve(BRIDGE_DIR, rel));
const extractedMap = extractPrograms(allExampleAbs, TSCONFIG_PATH);

const batchReqs: BatchReq[] = [];
for (const rel of [...VALID_FILES, ...DIRTY_FILES]) {
  const abs = path.resolve(BRIDGE_DIR, rel);
  const prog = extractedMap.get(abs)!;
  batchReqs.push({ id: `ex:${rel}`, kind: "lint", program: prog });
}

console.log("=== Preparing Part 2: Concrete Node.js V8 vs Lean 4 evalFuel (v0.5) ===");
const validCoreProg = extractedMap.get(path.resolve(BRIDGE_DIR, "examples/valid-core.ts"))!;
const validSubProg = extractedMap.get(path.resolve(BRIDGE_DIR, "examples/valid-subtyping-closures.ts"))!;

interface ConcreteTest {
  id: string;
  prog: SoundProgram;
  fn: string;
  argsJson: SoundVal[];
  retTy: SoundTy;
  jsVal: unknown;
}

const pow2_100 = 2n ** 100n;

const concreteTests: ConcreteTest[] = [
  { id: "c:parsePos:5", prog: validCoreProg, fn: "parsePositive", argsJson: [{ tag: "vSafeInt", val: 5 }], retTy: { tag: "result", ok: { tag: "brand", name: "PositiveInt" }, err: { tag: "str" } }, jsVal: validCore.parsePositive(5) },
  { id: "c:parsePos:0", prog: validCoreProg, fn: "parsePositive", argsJson: [{ tag: "vSafeInt", val: 0 }], retTy: { tag: "result", ok: { tag: "brand", name: "PositiveInt" }, err: { tag: "str" } }, jsVal: validCore.parsePositive(0) },
  { id: "c:parsePos:-3", prog: validCoreProg, fn: "parsePositive", argsJson: [{ tag: "vSafeInt", val: -3 }], retTy: { tag: "result", ok: { tag: "brand", name: "PositiveInt" }, err: { tag: "str" } }, jsVal: validCore.parsePositive(-3) },
  { id: "c:unwrap:5", prog: validCoreProg, fn: "unwrapDoublePos", argsJson: [{ tag: "vBrand", name: "PositiveInt", raw: { tag: "vSafeInt", val: 5 } }], retTy: { tag: "safeInt" }, jsVal: validCore.unwrapDoublePos(5 as validCore.PositiveInt) },
  { id: "c:double:6", prog: validCoreProg, fn: "doubleIfPositive", argsJson: [{ tag: "vSafeInt", val: 6 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validCore.doubleIfPositive(6) },
  { id: "c:double:-3", prog: validCoreProg, fn: "doubleIfPositive", argsJson: [{ tag: "vSafeInt", val: -3 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validCore.doubleIfPositive(-3) },
  { id: "c:div:10:2", prog: validCoreProg, fn: "safeRatio", argsJson: [{ tag: "vSafeInt", val: 10 }, { tag: "vSafeInt", val: 2 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(10, 2) },
  { id: "c:div:10:0", prog: validCoreProg, fn: "safeRatio", argsJson: [{ tag: "vSafeInt", val: 10 }, { tag: "vSafeInt", val: 0 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(10, 0) },
  { id: "c:div:-7:2", prog: validCoreProg, fn: "safeRatio", argsJson: [{ tag: "vSafeInt", val: -7 }, { tag: "vSafeInt", val: 2 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(-7, 2) },
  { id: "c:div:7:-2", prog: validCoreProg, fn: "safeRatio", argsJson: [{ tag: "vSafeInt", val: 7 }, { tag: "vSafeInt", val: -2 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(7, -2) },
  { id: "c:div:-7:-2", prog: validCoreProg, fn: "safeRatio", argsJson: [{ tag: "vSafeInt", val: -7 }, { tag: "vSafeInt", val: -2 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validCore.safeRatio(-7, -2) },
  { id: "c:status:ok:4", prog: validCoreProg, fn: "classifyStatus", argsJson: [{ tag: "vAdt", ctorTag: "ok", payload: { tag: "vSafeInt", val: 4 } }], retTy: { tag: "str" }, jsVal: validCore.classifyStatus({ tag: "ok", value: 4 }) },
  { id: "c:status:ok:-1", prog: validCoreProg, fn: "classifyStatus", argsJson: [{ tag: "vAdt", ctorTag: "ok", payload: { tag: "vSafeInt", val: -1 } }], retTy: { tag: "str" }, jsVal: validCore.classifyStatus({ tag: "ok", value: -1 }) },
  { id: "c:status:err", prog: validCoreProg, fn: "classifyStatus", argsJson: [{ tag: "vAdt", ctorTag: "err", payload: { tag: "vStr", val: "bad" } }], retTy: { tag: "str" }, jsVal: validCore.classifyStatus({ tag: "err", value: "bad" }) },
  { id: "c:sum:empty", prog: validCoreProg, fn: "sumPositives", argsJson: [{ tag: "vList", elems: [] }], retTy: { tag: "safeInt" }, jsVal: validCore.sumPositives([]) },
  { id: "c:sum:mixed", prog: validCoreProg, fn: "sumPositives", argsJson: [{ tag: "vList", elems: [-3, 5, 0, 7, -1].map((n) => ({ tag: "vSafeInt", val: n })) }], retTy: { tag: "safeInt" }, jsVal: validCore.sumPositives([-3, 5, 0, 7, -1]) },
  { id: "c:rec:mixed", prog: validCoreProg, fn: "summaryRecord", argsJson: [{ tag: "vList", elems: [1, -2, 4].map((n) => ({ tag: "vSafeInt", val: n })) }], retTy: { tag: "safeInt" }, jsVal: validCore.summaryRecord([1, -2, 4]) },
  // v0.5 concrete differential tests
  { id: "c5:subClos:some", prog: validSubProg, fn: "higherOrderSubtyping", argsJson: [{ tag: "vSafeInt", val: 40 }, { tag: "vSome", val: { tag: "vSafeInt", val: 2 } }], retTy: { tag: "safeInt" }, jsVal: validSub.higherOrderSubtyping(40, rt.some(2)) },
  { id: "c5:subClos:none", prog: validSubProg, fn: "higherOrderSubtyping", argsJson: [{ tag: "vSafeInt", val: 40 }, { tag: "vNone" }], retTy: { tag: "safeInt" }, jsVal: validSub.higherOrderSubtyping(40, rt.none()) },
  { id: "c5:optCoalesce:none", prog: validSubProg, fn: "optionCoalesce", argsJson: [{ tag: "vNone" }, { tag: "vSafeInt", val: 99 }], retTy: { tag: "safeInt" }, jsVal: validSub.optionCoalesce(undefined, 99) },
  { id: "c5:optCoalesce:some", prog: validSubProg, fn: "optionCoalesce", argsJson: [{ tag: "vSome", val: { tag: "vSafeInt", val: 7 } }, { tag: "vSafeInt", val: 99 }], retTy: { tag: "safeInt" }, jsVal: validSub.optionCoalesce(7, 99) },
  { id: "c5:safe53:maxOk", prog: validSubProg, fn: "safeAddBoundary", argsJson: [{ tag: "vSafeInt", val: 9007199254740990 }, { tag: "vSafeInt", val: 1 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validSub.safeAddBoundary(9007199254740990, 1) },
  { id: "c5:safe53:overflow", prog: validSubProg, fn: "safeAddBoundary", argsJson: [{ tag: "vSafeInt", val: 9007199254740991 }, { tag: "vSafeInt", val: 1 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validSub.safeAddBoundary(9007199254740991, 1) },
  { id: "c5:safe53:underflow", prog: validSubProg, fn: "safeAddBoundary", argsJson: [{ tag: "vSafeInt", val: -9007199254740991 }, { tag: "vSafeInt", val: -1 }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validSub.safeAddBoundary(-9007199254740991, -1) },
  { id: "c5:bigint100", prog: validSubProg, fn: "bigIntMulAndDiv", argsJson: [{ tag: "vInt", val: pow2_100.toString() }, { tag: "vInt", val: "3" }], retTy: { tag: "result", ok: { tag: "int" }, err: { tag: "str" } }, jsVal: validSub.bigIntMulAndDiv(pow2_100, 3n) },
  { id: "c5:bigToSafe:ok", prog: validSubProg, fn: "checkedBigToSafe", argsJson: [{ tag: "vInt", val: "9007199254740991" }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validSub.checkedBigToSafe(9007199254740991n) },
  { id: "c5:bigToSafe:ovf", prog: validSubProg, fn: "checkedBigToSafe", argsJson: [{ tag: "vInt", val: pow2_100.toString() }], retTy: { tag: "result", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validSub.checkedBigToSafe(pow2_100) },
  { id: "c5:promoteShell", prog: validSubProg, fn: "promotePureToShell", argsJson: [{ tag: "vSafeInt", val: 32 }], retTy: { tag: "effect", ok: { tag: "safeInt" }, err: { tag: "str" } }, jsVal: validSub.promotePureToShell(32) },
];

for (const tc of concreteTests) {
  batchReqs.push({
    id: tc.id,
    kind: "eval",
    program: tc.prog,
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

// === Part 4: Realistic multi-file app & buggy PR candidate (v0.6) ===
const realisticCleanPath = path.resolve(BRIDGE_DIR, "realistic-app/sync-shell.ts");
const realisticBuggyPath = path.resolve(BRIDGE_DIR, "realistic-app/buggy-pr-candidate.ts");
const realisticCleanBundle = extractBundledProgram(realisticCleanPath, TSCONFIG_PATH);
const realisticBuggyBundle = extractBundledProgram(realisticBuggyPath, TSCONFIG_PATH);

assert.equal(
  realisticCleanBundle.bundledFiles.length,
  3,
  `Expected 3 bundled files for sync-shell.ts, got ${realisticCleanBundle.bundledFiles.length}`,
);
assert.equal(typeof syncShellMod.processCheckout, "function");

batchReqs.push({
  id: "realistic:clean-lint",
  kind: "lint",
  program: realisticCleanBundle.program,
});
batchReqs.push({
  id: "realistic:buggy-lint",
  kind: "lint",
  program: realisticBuggyBundle.program,
});

const realisticCartJs = [
  { sku: "A", unitCents: 500, qty: 3, couponOffCents: 200 },
  { sku: "B", unitCents: 400, qty: 2 },
];
const realisticCartLean: SoundVal[] = [
  {
    tag: "vRecord",
    fields: [
      ["sku", { tag: "vStr", val: "A" }],
      ["unitCents", { tag: "vSafeInt", val: 500 }],
      ["qty", { tag: "vSafeInt", val: 3 }],
      ["couponOffCents", { tag: "vSome", val: { tag: "vSafeInt", val: 200 } }],
    ],
  },
  {
    tag: "vRecord",
    fields: [
      ["sku", { tag: "vStr", val: "B" }],
      ["unitCents", { tag: "vSafeInt", val: 400 }],
      ["qty", { tag: "vSafeInt", val: 2 }],
      ["couponOffCents", { tag: "vNone" }],
    ],
  },
];
batchReqs.push({
  id: "realistic:computeNetTotal",
  kind: "eval",
  program: realisticCleanBundle.program,
  fn: "computeNetTotal",
  args: [
    { tag: "vList", elems: realisticCartLean },
    { tag: "vSome", val: { tag: "vSafeInt", val: 100 } },
  ],
  fuel: 300,
});
batchReqs.push({
  id: "realistic:scaleNanoLedger",
  kind: "eval",
  program: realisticCleanBundle.program,
  fn: "scaleNanoLedger",
  args: [
    { tag: "vSafeInt", val: 1500 },
    { tag: "vInt", val: "3" },
  ],
  fuel: 300,
});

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
  if (rel.endsWith("dirty-unchecked-arith.ts")) {
    assert.ok(r.diagnostics!.some((d) => d.code === "UncheckedSafeIntArith"), `Expected UncheckedSafeIntArith in ${rel}`);
  }
  if (rel.endsWith("dirty-overflow-lit.ts")) {
    assert.ok(r.diagnostics!.some((d) => d.code === "SafeIntOutOfRange"), `Expected SafeIntOutOfRange in ${rel}`);
  }
  console.log(`[PASS] E2E lint rejected (${d0.code} @ line ${d0.span.line}): ${rel}`);
}

// Verify Part 2
for (const tc of concreteTests) {
  const r = respMap.get(tc.id)!;
  assert.equal(r.checked, true, `${tc.id} program must be checked`);
  assert.equal(r.outcome?.tag, "ok", `${tc.id} must terminate .ok`);
  assert.deepEqual(r.outcome?.heap, [], `${tc.id} pure/effect mock-free eval must not mutate heap`);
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

// Verify Part 4
const cleanLintResp = respMap.get("realistic:clean-lint")!;
assert.equal(
  cleanLintResp.checked,
  true,
  `Expected realistic-app clean bundle to pass lint, got: ${JSON.stringify(cleanLintResp.diagnostics)}`,
);
assert.equal(cleanLintResp.diagnostics?.length ?? 0, 0);
console.log(
  `[PASS] Realistic multi-file bundle accepted (${realisticCleanBundle.bundledFiles.length} files merged cleanly)`,
);

const buggyLintResp = respMap.get("realistic:buggy-lint")!;
assert.equal(buggyLintResp.checked, false, "Expected buggy-pr-candidate.ts to fail lint");
const buggyCodes = new Set((buggyLintResp.diagnostics ?? []).map((d) => d.code));
for (const expectedCode of [
  "UncheckedSafeIntArith",
  "ForbiddenImpureGlobal",
  "ForbiddenMutation",
  "ForbiddenSwitchDefault",
  "ForbiddenThrow",
  "CoreCallsFfi",
  "ForbiddenUnsafeCast",
]) {
  assert.ok(
    buggyCodes.has(expectedCode),
    `Expected diagnostic code ${expectedCode}, got [${[...buggyCodes].join(", ")}]`,
  );
}
console.log(
  `[PASS] Realistic PR candidate multi-error diagnostics caught (${buggyLintResp.diagnostics?.length ?? 0} diagnostics, codes: ${[...buggyCodes].join(", ")})`,
);

const netTotalResp = respMap.get("realistic:computeNetTotal")!;
assert.equal(netTotalResp.checked, true, "realistic:computeNetTotal must be checked");
assert.equal(netTotalResp.outcome?.tag, "ok", `realistic:computeNetTotal outcome: ${netTotalResp.outcome?.tag}`);
assert.deepEqual(netTotalResp.outcome?.heap, [], "pure core must not mutate heap");
assert.deepEqual(
  netTotalResp.outcome?.val,
  jsToSoundVal({ tag: "safeInt" }, pipelineMod.computeNetTotal(realisticCartJs, 100)),
  "computeNetTotal V8 vs Lean mismatch",
);

const scaleResp = respMap.get("realistic:scaleNanoLedger")!;
assert.equal(scaleResp.checked, true, "realistic:scaleNanoLedger must be checked");
assert.equal(scaleResp.outcome?.tag, "ok", `realistic:scaleNanoLedger outcome: ${scaleResp.outcome?.tag}`);
assert.deepEqual(scaleResp.outcome?.heap, [], "pure core must not mutate heap");
assert.deepEqual(
  scaleResp.outcome?.val,
  jsToSoundVal({ tag: "result", ok: { tag: "int" }, err: { tag: "str" } }, pipelineMod.scaleNanoLedger(1500, 3n)),
  "scaleNanoLedger V8 vs Lean mismatch",
);
console.log("[PASS] Realistic multi-file Core V8 vs Lean 4 differential eval matched cleanly (2/2)");
