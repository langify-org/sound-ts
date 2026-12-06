import assert from "node:assert/strict";
import * as fs from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import * as path from "node:path";
import { after, before, describe, it } from "node:test";
import { pathToFileURL } from "node:url";
import { isDeepStrictEqual } from "node:util";
import {
  runKernelCheck,
  runKernelEff,
  runKernelEval,
  snapshotSources,
  type KernelEffTraceEvent,
  type ScriptedEffHandler,
} from "@sound-ts/cli";
import { Eff, Shape, type EffRunResult, type EffTraceEvent } from "sound-ts";
import { dispatchScripted, makeV8SoundTempDir } from "./helpers.ts";

// ============================================================================
// 1. Deterministic SplitMix64 PRNG & Environment Config
// ============================================================================

const MASK64 = (1n << 64n) - 1n;

class SplitMix64 {
  private state: bigint;

  constructor(seed: bigint) {
    this.state = seed & MASK64;
  }

  nextU64(): bigint {
    this.state = (this.state + 0x9e3779b97f4a7c15n) & MASK64;
    let z = this.state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & MASK64;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & MASK64;
    return (z ^ (z >> 31n)) & MASK64;
  }

  nextU32(): number {
    return Number((this.nextU64() >> 32n) & 0xffff_ffffn);
  }

  nextFloat(): number {
    return this.nextU32() / 0x1_0000_0000;
  }

  int(min: number, max: number): number {
    if (max <= min) return min;
    const span = max - min + 1;
    return min + (this.nextU32() % span);
  }

  bool(prob = 0.5): boolean {
    return this.nextFloat() < prob;
  }

  pick<T>(items: readonly T[]): T {
    if (items.length === 0) {
      throw new Error("SplitMix64.pick called on empty array");
    }
    const idx = this.nextU32() % items.length;
    const chosen = items[idx];
    if (chosen === undefined) {
      throw new Error("SplitMix64.pick index out of range");
    }
    return chosen;
  }

  shuffle<T>(items: readonly T[]): T[] {
    const out = [...items];
    for (let i = out.length - 1; i > 0; i -= 1) {
      const j = this.nextU32() % (i + 1);
      const a = out[i];
      const b = out[j];
      if (a !== undefined && b !== undefined) {
        out[i] = b;
        out[j] = a;
      }
    }
    return out;
  }

  fork(salt: bigint, index: number): SplitMix64 {
    const mixed =
      (this.state ^ ((salt * 0x9e3779b97f4a7c15n) & MASK64) ^ (BigInt(index + 1) * 0xbf58476d1ce4e5b9n)) &
      MASK64;
    return new SplitMix64(mixed);
  }
}

function parseSeedEnv(raw: string | undefined, fallback: bigint): bigint {
  if (raw === undefined || raw.trim() === "") return fallback;
  const trimmed = raw.trim();
  try {
    return BigInt(trimmed) & MASK64;
  } catch {
    throw new Error(`Invalid SOUND_TS_FUZZ_SEED value: ${JSON.stringify(raw)}`);
  }
}

function parsePositiveIntEnv(raw: string | undefined, fallback: number): number {
  if (raw === undefined || raw.trim() === "") return fallback;
  const parsed = Number.parseInt(raw.trim(), 10);
  if (!Number.isFinite(parsed) || parsed <= 0) {
    throw new Error(`Invalid positive integer env var value: ${JSON.stringify(raw)}`);
  }
  return parsed;
}

const DEFAULT_SEED = 20261205n;
const FUZZ_SEED = parseSeedEnv(process.env["SOUND_TS_FUZZ_SEED"], DEFAULT_SEED);
const FUZZ_PURE_COUNT = parsePositiveIntEnv(process.env["SOUND_TS_FUZZ_PURE"], 40);
const FUZZ_EFF_COUNT = parsePositiveIntEnv(process.env["SOUND_TS_FUZZ_EFF"], 20);
const FUZZ_VERDICT_COUNT = parsePositiveIntEnv(process.env["SOUND_TS_FUZZ_VERDICT"], 24);
const FUZZ_REJECT_COUNT = parsePositiveIntEnv(process.env["SOUND_TS_FUZZ_REJECT"], 36);
const FUZZ_EVALS_ENV =
  process.env["SOUND_TS_FUZZ_EVALS"] !== undefined
    ? parsePositiveIntEnv(process.env["SOUND_TS_FUZZ_EVALS"], 2)
    : undefined;

// ============================================================================
// 2. Formatting & Diagnostic Reporting Helpers
// ============================================================================

function formatValue(val: unknown): string {
  if (val === undefined) return "undefined";
  if (val === null) return "null";
  if (typeof val === "bigint") return `${val.toString()}n`;
  if (typeof val === "string") return JSON.stringify(val);
  if (typeof val === "boolean" || typeof val === "number") return String(val);
  if (Array.isArray(val)) {
    return `[${val.map((x) => formatValue(x)).join(", ")}]`;
  }
  if (typeof val === "object") {
    const entries = Object.entries(val as Record<string, unknown>).map(
      ([k, v]) => `${JSON.stringify(k)}: ${formatValue(v)}`,
    );
    return `{ ${entries.join(", ")} }`;
  }
  return String(val);
}

function formatNumberedSource(src: string): string {
  return src
    .split("\n")
    .map((line, idx) => `${String(idx + 1).padStart(3, " ")} | ${line}`)
    .join("\n");
}

function formatReproBanner(opts: {
  readonly kind: "pure" | "eff" | "verdict" | "reject";
  readonly index: number;
  readonly seed: bigint;
  readonly phase: string;
  readonly args?: readonly unknown[];
  readonly detail: string;
  readonly source: string;
}): string {
  const lines = [
    `=== SOUND-TS DIFFERENTIAL FUZZ FAILURE (${opts.kind.toUpperCase()} #${opts.index}) ===`,
    `Seed: SOUND_TS_FUZZ_SEED=${opts.seed.toString()} (0x${opts.seed.toString(16)})`,
    `Phase: ${opts.phase}`,
  ];
  if (opts.args !== undefined) {
    lines.push(`Args: ${formatValue(opts.args)}`);
  }
  lines.push(`Detail:\n${opts.detail}`);
  lines.push(`Program source:\n${formatNumberedSource(opts.source)}`);
  return lines.join("\n");
}

// ============================================================================
// 3. Shared Literal & Input Value Pools (incl. Unicode / Emoji / >53-bit BigInt)
// ============================================================================

const COLORS = ["red", "green", "blue"] as const;
type ColorLit = (typeof COLORS)[number];

const SCOPES = ["docs:read", "events:read", "events:write", "admin"] as const;
type ScopeLit = (typeof SCOPES)[number];

const STRING_POOL: readonly string[] = [
  "",
  "a",
  "alpha",
  "beta",
  "red",
  "docs:read",
  "prefix/",
  "prefix/item",
  "🚀",
  "🚀launch",
  "🎉ok",
  "日本語",
  "日本語テスト",
  "🧪🔥mix",
  "a:b\\c",
  "line1\nline2",
  'say "hi"',
];

const UNICODE_PREFIXES: readonly string[] = [
  "",
  "a",
  "prefix/",
  "🚀",
  "🎉",
  "日本語",
  "🧪",
  "docs:",
];

const BIG_POOL: readonly bigint[] = [
  0n,
  1n,
  -1n,
  2n,
  -2n,
  5n,
  -7n,
  13n,
  -42n,
  100n,
  -999n,
  9007199254740993n,
  -9007199254740995n,
];

const SMALL_BIG_POOL: readonly bigint[] = [-5n, -2n, -1n, 0n, 1n, 2n, 3n, 5n, 7n];

function quoteStr(s: string): string {
  return JSON.stringify(s);
}

function fmtBig(n: bigint): string {
  return n < 0n ? `(-${(-n).toString()}n)` : `${n.toString()}n`;
}

// ============================================================================
// 4. Type-Directed Pure SoundTS Program Generator
// ============================================================================

type PureType =
  | "big"
  | "str"
  | "bool"
  | "color"
  | "scope"
  | "scopeFlags"
  | "fuzzUnion"
  | "tagARec"
  | "plainRec"
  | "optBig"
  | "optStr"
  | "tagBrand"
  | "boxOpaque"
  | "listBig"
  | "listStr"
  | "listBool"
  | "listColor"
  | "listUnion"
  | "listOptBig"
  | "listTagA";

type EntryParamType = Exclude<PureType, "tagBrand" | "boxOpaque">;

const PURE_COVERAGE_KEYS = [
  "bigArith",
  "strConcat",
  "strStartsWithUnicode",
  "boolLogic",
  "compoundAndNarrow",
  "strEnum",
  "taggedUnion",
  "switchUnion",
  "switchEnumStacked",
  "switchStringDefault",
  "switchTrailingBreak",
  "nestedIfElseIf",
  "synthTernary",
  "optNarrow",
  "recordSpread",
  "singletonLiteralUnionCoerce",
  "enumUnionAndFlags",
  "brandWrap",
  "opaqueWrapUnwrap",
  "listLiteral",
  "listMap",
  "listFilter",
  "listReduceNonCommutative",
  "listReduceStatefulRec",
  "listSome",
  "listEvery",
  "listIncludesPrim",
  "listBigIntLength",
  "listLengthSugar",
  "helperFnCall",
] as const;

type PureFeatureCoverage = Record<(typeof PURE_COVERAGE_KEYS)[number], number>;

function createEmptyCoverage<K extends string>(keys: readonly K[]): Record<K, number> {
  return Object.fromEntries(keys.map((k) => [k, 0])) as Record<K, number>;
}

function createEmptyPureCoverage(): PureFeatureCoverage {
  return createEmptyCoverage(PURE_COVERAGE_KEYS);
}

function rngArray<T>(rng: SplitMix64, minLen: number, maxLen: number, elem: () => T): T[] {
  const len = rng.int(minLen, maxLen);
  const arr: T[] = [];
  for (let i = 0; i < len; i += 1) arr.push(elem());
  return arr;
}

const ENTRY_PARAM_SPECS: Readonly<
  Record<
    EntryParamType,
    {
      readonly tsType: string;
      readonly shapeExpr: string;
      readonly isList?: boolean;
      readonly genValue: (rng: SplitMix64) => unknown;
    }
  >
> = {
  big: { tsType: "bigint", shapeExpr: "Shape.big", genValue: (rng) => rng.pick(BIG_POOL) },
  str: { tsType: "string", shapeExpr: "Shape.str", genValue: (rng) => rng.pick(STRING_POOL) },
  bool: { tsType: "boolean", shapeExpr: "Shape.bool", genValue: (rng) => rng.bool() },
  color: { tsType: "Color", shapeExpr: "ColorShape", genValue: (rng) => rng.pick(COLORS) },
  scope: { tsType: "AllScope", shapeExpr: "AllScopesShape", genValue: (rng) => rng.pick(SCOPES) },
  scopeFlags: {
    tsType: "ScopeFlags",
    shapeExpr: "ScopeFlagsShape",
    genValue: (rng) => ({
      admin: rng.bool(),
      "docs:read": rng.bool(),
      "events:read": rng.bool(),
      "events:write": rng.bool(),
    }),
  },
  fuzzUnion: {
    tsType: "FuzzUnion",
    shapeExpr: "FuzzUnionShape",
    genValue: (rng) => {
      const k = rng.int(0, 2);
      if (k === 0) return { kind: "a", n: rng.pick(BIG_POOL), s: rng.pick(STRING_POOL) };
      if (k === 1) return { kind: "b", flag: rng.bool() };
      return { kind: "c" };
    },
  },
  tagARec: {
    tsType: "TagARec",
    shapeExpr: "TagARecShape",
    genValue: (rng) => ({ kind: "a", n: rng.pick(BIG_POOL), s: rng.pick(STRING_POOL) }),
  },
  plainRec: {
    tsType: "PlainRec",
    shapeExpr: "PlainRecShape",
    genValue: (rng) => ({
      count: rng.pick(BIG_POOL),
      label: rng.pick(STRING_POOL),
      active: rng.bool(),
      note: rng.bool(0.55) ? rng.pick(STRING_POOL) : undefined,
    }),
  },
  optBig: {
    tsType: "bigint | undefined",
    shapeExpr: "Shape.opt(Shape.big)",
    genValue: (rng) => (rng.bool(0.6) ? rng.pick(BIG_POOL) : undefined),
  },
  optStr: {
    tsType: "string | undefined",
    shapeExpr: "Shape.opt(Shape.str)",
    genValue: (rng) => (rng.bool(0.6) ? rng.pick(STRING_POOL) : undefined),
  },
  listBig: {
    tsType: "List<bigint>",
    shapeExpr: "Shape.list(Shape.big)",
    isList: true,
    genValue: (rng) => rngArray(rng, 0, 4, () => rng.pick(SMALL_BIG_POOL)),
  },
  listStr: {
    tsType: "List<string>",
    shapeExpr: "Shape.list(Shape.str)",
    isList: true,
    genValue: (rng) => rngArray(rng, 0, 4, () => rng.pick(STRING_POOL)),
  },
  listBool: {
    tsType: "List<boolean>",
    shapeExpr: "Shape.list(Shape.bool)",
    isList: true,
    genValue: (rng) => rngArray(rng, 0, 4, () => rng.bool()),
  },
  listColor: {
    tsType: "List<Color>",
    shapeExpr: "Shape.list(ColorShape)",
    isList: true,
    genValue: (rng) => rngArray(rng, 0, 4, () => rng.pick(COLORS)),
  },
  listUnion: {
    tsType: "List<FuzzUnion>",
    shapeExpr: "Shape.list(FuzzUnionShape)",
    isList: true,
    genValue: (rng) => rngArray(rng, 0, 3, () => genRandomValue(rng, "fuzzUnion")),
  },
  listOptBig: {
    tsType: "List<bigint | undefined>",
    shapeExpr: "Shape.list(Shape.opt(Shape.big))",
    isList: true,
    genValue: (rng) => rngArray(rng, 0, 4, () => (rng.bool(0.6) ? rng.pick(SMALL_BIG_POOL) : undefined)),
  },
  listTagA: {
    tsType: "List<TagARec>",
    shapeExpr: "Shape.list(TagARecShape)",
    isList: true,
    genValue: (rng) => rngArray(rng, 0, 3, () => genRandomValue(rng, "tagARec")),
  },
};

const PURE_TYPE_SPECS: Readonly<Record<PureType, { readonly tsType: string; readonly isList?: boolean }>> = {
  ...ENTRY_PARAM_SPECS,
  tagBrand: { tsType: "TagBrand" },
  boxOpaque: { tsType: "BoxOpaque" },
};

function pureTsType(t: PureType): string {
  return PURE_TYPE_SPECS[t].tsType;
}

function entryParamShapeExpr(t: EntryParamType): string {
  return ENTRY_PARAM_SPECS[t].shapeExpr;
}

function genRandomValue(rng: SplitMix64, t: EntryParamType): unknown {
  return ENTRY_PARAM_SPECS[t].genValue(rng);
}

interface PureEnv {
  readonly vars: ReadonlyMap<string, PureType>;
  readonly narrowedA: ReadonlySet<string>;
  readonly narrowedB: ReadonlySet<string>;
  readonly narrowedAnyUnion: ReadonlySet<string>;
  readonly narrowedEnum: ReadonlySet<string>;
}

function emptyPureEnv(): PureEnv {
  return {
    vars: new Map(),
    narrowedA: new Set(),
    narrowedB: new Set(),
    narrowedAnyUnion: new Set(),
    narrowedEnum: new Set(),
  };
}

function withPureVar(env: PureEnv, name: string, ty: PureType): PureEnv {
  const vars = new Map(env.vars);
  vars.set(name, ty);
  return {
    vars,
    narrowedA: new Set(env.narrowedA),
    narrowedB: new Set(env.narrowedB),
    narrowedAnyUnion: new Set(env.narrowedAnyUnion),
    narrowedEnum: new Set(env.narrowedEnum),
  };
}

function withNarrowedEnum(env: PureEnv, name: string): PureEnv {
  const narrowedEnum = new Set(env.narrowedEnum);
  narrowedEnum.add(name);
  return { ...env, narrowedEnum };
}

function withNarrowedUnionA(env: PureEnv, name: string): PureEnv {
  const narrowedA = new Set(env.narrowedA);
  narrowedA.add(name);
  const narrowedAnyUnion = new Set(env.narrowedAnyUnion);
  narrowedAnyUnion.add(name);
  return { ...env, narrowedA, narrowedAnyUnion };
}

function withNarrowedUnionB(env: PureEnv, name: string): PureEnv {
  const narrowedB = new Set(env.narrowedB);
  narrowedB.add(name);
  const narrowedAnyUnion = new Set(env.narrowedAnyUnion);
  narrowedAnyUnion.add(name);
  return { ...env, narrowedB, narrowedAnyUnion };
}

function withNarrowedUnionC(env: PureEnv, name: string): PureEnv {
  const narrowedAnyUnion = new Set(env.narrowedAnyUnion);
  narrowedAnyUnion.add(name);
  return { ...env, narrowedAnyUnion };
}

function unnarrowedUnionVars(env: PureEnv): string[] {
  return varsOfType(env, "fuzzUnion").filter((u) => !env.narrowedAnyUnion.has(u));
}

function varsOfType(env: PureEnv, ty: PureType): string[] {
  const out: string[] = [];
  for (const [k, v] of env.vars.entries()) {
    if (v === ty) out.push(k);
  }
  return out;
}

function anyListVars(env: PureEnv): readonly (readonly [string, PureType])[] {
  const out: (readonly [string, PureType])[] = [];
  for (const [k, v] of env.vars.entries()) {
    if (PURE_TYPE_SPECS[v].isList === true) {
      out.push([k, v]);
    }
  }
  return out;
}

interface PureHelperSpec {
  readonly name: string;
  readonly params: readonly (readonly [string, PureType])[];
  readonly retTy: PureType;
}

class PureProgramBuilder {
  private readonly rng: SplitMix64;
  private readonly cov: PureFeatureCoverage;
  private idCounter = 0;
  private helpers: readonly PureHelperSpec[] = [];

  constructor(rng: SplitMix64, cov: PureFeatureCoverage) {
    this.rng = rng;
    this.cov = cov;
  }

  fresh(prefix = "v"): string {
    const id = this.idCounter;
    this.idCounter += 1;
    return `${prefix}${id}`;
  }

  setHelpers(helpers: readonly PureHelperSpec[]): void {
    this.helpers = helpers;
  }

  genExpr(ty: PureType, env: PureEnv, depth: number, inCheckedPos: boolean, allowNarrow = true): string {
    const directVars = varsOfType(env, ty);

    // Base case: small leaf expression
    if (depth <= 0) {
      if (directVars.length > 0 && this.rng.bool(0.75)) {
        return this.rng.pick(directVars);
      }
      return this.genLeaf(ty, env, inCheckedPos);
    }

    switch (ty) {
      case "big":
        return this.genBigExpr(env, depth, directVars);
      case "str":
        return this.genStrExpr(env, depth, directVars);
      case "bool":
        return this.genBoolExpr(env, depth, directVars, allowNarrow);
      case "color":
        return this.genColorExpr(env, depth, directVars);
      case "scope":
        return this.genScopeExpr(env, depth, directVars);
      case "scopeFlags":
        return this.genScopeFlagsExpr(env, depth, directVars);
      case "plainRec":
        return this.genPlainRecExpr(env, depth, directVars);
      case "tagARec":
        return this.genTagARecExpr(env, depth, directVars);
      case "fuzzUnion":
        return this.genFuzzUnionExpr(env, depth, directVars, inCheckedPos);
      case "optBig":
        return this.genOptBigExpr(env, depth, directVars);
      case "optStr":
        return this.genOptStrExpr(env, depth, directVars);
      case "tagBrand": {
        this.cov.brandWrap += 1;
        return `TagBrand.wrap(${this.genExpr("str", env, depth - 1, true)})`;
      }
      case "boxOpaque": {
        this.cov.opaqueWrapUnwrap += 1;
        const vExpr = this.genExpr("big", env, depth - 1, true);
        const tExpr = this.genExpr("str", env, depth - 1, true);
        return `BoxOpaque.wrap({ v: ${vExpr}, tag: ${tExpr} })`;
      }
      case "listBig":
        return this.genListBigExpr(env, depth, directVars, inCheckedPos);
      case "listStr":
        return this.genListStrExpr(env, depth, directVars, inCheckedPos);
      case "listBool":
        return this.genListBoolExpr(env, depth, directVars, inCheckedPos);
      case "listColor":
        return this.genListColorExpr(env, depth, directVars, inCheckedPos);
      case "listUnion":
        return this.genListUnionExpr(env, depth, directVars, inCheckedPos);
      case "listOptBig":
        return this.genListOptBigExpr(env, depth, directVars, inCheckedPos);
      case "listTagA":
        return this.genListTagAExpr(env, depth, directVars, inCheckedPos);
    }
  }

  private genLeaf(ty: PureType, env: PureEnv, inCheckedPos: boolean): string {
    const directVars = varsOfType(env, ty);
    switch (ty) {
      case "big": {
        if (directVars.length > 0 && this.rng.bool(0.5)) return this.rng.pick(directVars);
        const recVars = varsOfType(env, "plainRec");
        if (recVars.length > 0 && this.rng.bool(0.35)) return `${this.rng.pick(recVars)}.count`;
        const tagVars = varsOfType(env, "tagARec");
        if (tagVars.length > 0 && this.rng.bool(0.35)) return `${this.rng.pick(tagVars)}.n`;
        const boxVars = varsOfType(env, "boxOpaque");
        if (boxVars.length > 0 && this.rng.bool(0.4)) {
          this.cov.opaqueWrapUnwrap += 1;
          return `BoxOpaque.unwrap(${this.rng.pick(boxVars)}).v`;
        }
        return fmtBig(this.rng.pick(SMALL_BIG_POOL));
      }
      case "str": {
        if (directVars.length > 0 && this.rng.bool(0.5)) return this.rng.pick(directVars);
        const brandVars = varsOfType(env, "tagBrand");
        if (inCheckedPos && brandVars.length > 0 && this.rng.bool(0.4)) return this.rng.pick(brandVars);
        const recVars = varsOfType(env, "plainRec");
        if (recVars.length > 0 && this.rng.bool(0.3)) return `${this.rng.pick(recVars)}.label`;
        return quoteStr(this.rng.pick(STRING_POOL));
      }
      case "bool": {
        if (directVars.length > 0 && this.rng.bool(0.5)) return this.rng.pick(directVars);
        const flagVars = varsOfType(env, "scopeFlags");
        if (flagVars.length > 0 && this.rng.bool(0.45)) {
          this.cov.enumUnionAndFlags += 1;
          const fv = this.rng.pick(flagVars);
          const key = this.rng.pick(SCOPES);
          return key === "admin" ? `${fv}.admin` : `${fv}[${quoteStr(key)}]`;
        }
        return this.rng.bool() ? "true" : "false";
      }
      case "color": {
        this.cov.strEnum += 1;
        if (directVars.length > 0 && this.rng.bool(0.6)) return this.rng.pick(directVars);
        return quoteStr(this.rng.pick(COLORS));
      }
      case "scope": {
        this.cov.enumUnionAndFlags += 1;
        if (directVars.length > 0 && this.rng.bool(0.6)) return this.rng.pick(directVars);
        return quoteStr(this.rng.pick(SCOPES));
      }
      case "scopeFlags": {
        this.cov.enumUnionAndFlags += 1;
        if (directVars.length > 0 && this.rng.bool(0.75)) return this.rng.pick(directVars);
        return `{ admin: ${this.rng.bool()}, "docs:read": ${this.rng.bool()}, "events:read": ${this.rng.bool()}, "events:write": ${this.rng.bool()} }`;
      }
      case "plainRec": {
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        const fields = this.rng.shuffle([
          `count: ${fmtBig(this.rng.pick(SMALL_BIG_POOL))}`,
          `label: ${quoteStr(this.rng.pick(STRING_POOL))}`,
          `active: ${this.rng.bool()}`,
          `note: ${this.rng.bool() ? quoteStr(this.rng.pick(STRING_POOL)) : "undefined"}`,
        ]);
        return `{ ${fields.join(", ")} }`;
      }
      case "tagARec": {
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        return `{ kind: "a", n: ${fmtBig(this.rng.pick(SMALL_BIG_POOL))}, s: ${quoteStr(this.rng.pick(STRING_POOL))} }`;
      }
      case "fuzzUnion": {
        this.cov.taggedUnion += 1;
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        const tagVars = varsOfType(env, "tagARec");
        if (inCheckedPos && tagVars.length > 0 && this.rng.bool(0.5)) {
          this.cov.singletonLiteralUnionCoerce += 1;
          return this.rng.pick(tagVars);
        }
        if (!inCheckedPos) {
          // Cannot synthesize union from literal without expected type
          if (directVars.length > 0) return this.rng.pick(directVars);
        }
        const k = this.rng.int(0, 2);
        if (k === 0) {
          return `{ kind: "a", n: ${fmtBig(this.rng.pick(SMALL_BIG_POOL))}, s: ${quoteStr(this.rng.pick(STRING_POOL))} }`;
        }
        if (k === 1) return `{ kind: "b", flag: ${this.rng.bool()} }`;
        return `{ kind: "c" }`;
      }
      case "optBig": {
        if (directVars.length > 0 && this.rng.bool(0.65)) return this.rng.pick(directVars);
        return this.rng.bool(0.5) ? "undefined" : fmtBig(this.rng.pick(SMALL_BIG_POOL));
      }
      case "optStr": {
        if (directVars.length > 0 && this.rng.bool(0.65)) return this.rng.pick(directVars);
        return this.rng.bool(0.5) ? "undefined" : quoteStr(this.rng.pick(STRING_POOL));
      }
      case "tagBrand": {
        this.cov.brandWrap += 1;
        if (directVars.length > 0 && this.rng.bool(0.6)) return this.rng.pick(directVars);
        return `TagBrand.wrap(${quoteStr(this.rng.pick(STRING_POOL))})`;
      }
      case "boxOpaque": {
        this.cov.opaqueWrapUnwrap += 1;
        if (directVars.length > 0 && this.rng.bool(0.6)) return this.rng.pick(directVars);
        return `BoxOpaque.wrap({ v: ${fmtBig(this.rng.pick(SMALL_BIG_POOL))}, tag: ${quoteStr(this.rng.pick(STRING_POOL))} })`;
      }
      case "listBig": {
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        this.cov.listLiteral += 1;
        if (inCheckedPos && this.rng.bool(0.25)) return "[]";
        return `[${fmtBig(this.rng.pick(SMALL_BIG_POOL))}, ${fmtBig(this.rng.pick(SMALL_BIG_POOL))}]`;
      }
      case "listStr": {
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        this.cov.listLiteral += 1;
        if (inCheckedPos && this.rng.bool(0.25)) return "[]";
        return `[${quoteStr(this.rng.pick(STRING_POOL))}, ${quoteStr(this.rng.pick(STRING_POOL))}]`;
      }
      case "listBool": {
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        this.cov.listLiteral += 1;
        if (inCheckedPos && this.rng.bool(0.25)) return "[]";
        return `[${this.rng.bool()}, ${this.rng.bool()}]`;
      }
      case "listColor": {
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        this.cov.listLiteral += 1;
        if (inCheckedPos && this.rng.bool(0.25)) return "[]";
        return `[${quoteStr(this.rng.pick(COLORS))}, ${quoteStr(this.rng.pick(COLORS))}]`;
      }
      case "listUnion": {
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        const tagAList = varsOfType(env, "listTagA");
        if (inCheckedPos && tagAList.length > 0 && this.rng.bool(0.6)) {
          this.cov.singletonLiteralUnionCoerce += 1;
          return this.rng.pick(tagAList);
        }
        this.cov.listLiteral += 1;
        if (inCheckedPos && this.rng.bool(0.3)) return "[]";
        return `[{ kind: "a", n: 1n, s: "u" }, { kind: "b", flag: true }, { kind: "c" }]`;
      }
      case "listOptBig": {
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        this.cov.listLiteral += 1;
        if (inCheckedPos && this.rng.bool(0.25)) return "[]";
        return `[1n, undefined, (-2n)]`;
      }
      case "listTagA": {
        if (directVars.length > 0 && this.rng.bool(0.7)) return this.rng.pick(directVars);
        this.cov.listLiteral += 1;
        if (inCheckedPos && this.rng.bool(0.25)) return "[]";
        return `[{ kind: "a", n: 3n, s: "ta" }]`;
      }
    }
  }

  private genBigExpr(env: PureEnv, depth: number, directVars: readonly string[]): string {
    const candidates: (() => string)[] = [];

    if (directVars.length > 0) {
      candidates.push(() => this.rng.pick(directVars));
    }

    // Binary arithmetic (+, -, *) & unary minus
    candidates.push(() => {
      this.cov.bigArith += 1;
      const op = this.rng.pick(["+", "-", "*"] as const);
      const l = this.genExpr("big", env, depth - 1, true);
      // Keep right side of * small to avoid huge digit explosion
      const r =
        op === "*"
          ? fmtBig(this.rng.pick(SMALL_BIG_POOL))
          : this.genExpr("big", env, depth - 1, true);
      return `(${l} ${op} ${r})`;
    });

    candidates.push(() => {
      this.cov.bigArith += 1;
      return `(-(${this.genExpr("big", env, depth - 1, true)}))`;
    });

    // Narrowed union .n, plainRec.count, tagARec.n, boxOpaque unwrap
    for (const u of env.narrowedA) {
      candidates.push(() => `${u}.n`);
    }
    const recVars = varsOfType(env, "plainRec");
    if (recVars.length > 0) {
      candidates.push(() => `${this.rng.pick(recVars)}.count`);
    }
    const tagAVars = varsOfType(env, "tagARec");
    if (tagAVars.length > 0) {
      candidates.push(() => `${this.rng.pick(tagAVars)}.n`);
    }
    const boxVars = varsOfType(env, "boxOpaque");
    if (boxVars.length > 0) {
      candidates.push(() => {
        this.cov.opaqueWrapUnwrap += 1;
        return `BoxOpaque.unwrap(${this.rng.pick(boxVars)}).v`;
      });
    }

    // BigInt(xs.length)
    const lists = anyListVars(env);
    if (lists.length > 0) {
      candidates.push(() => {
        this.cov.listBigIntLength += 1;
        const [lname] = this.rng.pick(lists);
        return `BigInt(${lname}.length)`;
      });
    }

    // Non-commutative reduce on listBig -> bigint: acc * 2n - x + outer capture (order-sensitive + De Bruijn capture!)
    const listBigs = varsOfType(env, "listBig");
    if (listBigs.length > 0) {
      candidates.push(() => {
        this.cov.listReduceNonCommutative += 1;
        const acc = this.fresh("acc");
        const item = this.fresh("it");
        const xs = this.rng.pick(listBigs);
        const init = fmtBig(this.rng.pick(SMALL_BIG_POOL));
        if (directVars.length > 0 && this.rng.bool(0.5)) {
          const cap = this.rng.pick(directVars);
          const tmp = this.fresh("rb");
          return `${xs}.reduce((${acc}, ${item}) => { const ${tmp} = ${acc} * 2n - ${item}; return ${tmp} + ${cap}; }, ${init})`;
        }
        return `${xs}.reduce((${acc}, ${item}) => (${acc} * 2n - ${item}), ${init})`;
      });
    }

    // Reduce on listOptBig -> bigint
    const listOptBigs = varsOfType(env, "listOptBig");
    if (listOptBigs.length > 0) {
      candidates.push(() => {
        this.cov.optNarrow += 1;
        this.cov.listReduceNonCommutative += 1;
        const acc = this.fresh("acc");
        const item = this.fresh("it");
        const xs = this.rng.pick(listOptBigs);
        return `${xs}.reduce((${acc}: bigint, ${item}) => (${item} === undefined ? ${acc} - 1n : ${acc} * 2n + ${item}), 0n)`;
      });
    }

    // Ternary
    candidates.push(() => {
      const cond = this.genExpr("bool", env, Math.max(0, depth - 1), true);
      const t = this.genExpr("big", env, depth - 1, true);
      const f = this.genExpr("big", env, depth - 1, true);
      return `(${cond} ? ${t} : ${f})`;
    });

    // Helper call returning big
    const bigHelpers = this.helpers.filter((h) => h.retTy === "big");
    if (bigHelpers.length > 0) {
      candidates.push(() => {
        this.cov.helperFnCall += 1;
        const h = this.rng.pick(bigHelpers);
        const args = h.params.map(([, pty]) => this.genExpr(pty, env, Math.max(0, depth - 1), true));
        return `${h.name}(${args.join(", ")})`;
      });
    }

    return this.rng.pick(candidates)();
  }

  private genStrExpr(env: PureEnv, depth: number, directVars: readonly string[]): string {
    const candidates: (() => string)[] = [];

    if (directVars.length > 0) {
      candidates.push(() => this.rng.pick(directVars));
    }

    // String concat
    candidates.push(() => {
      this.cov.strConcat += 1;
      const l = this.genExpr("str", env, Math.max(0, depth - 1), true);
      const r = this.genLeaf("str", env, true);
      return `(${l} + ${r})`;
    });

    // Narrowed union .s, plainRec.label, tagARec.s, tagBrand, boxOpaque, color, scope
    for (const u of env.narrowedA) {
      candidates.push(() => `${u}.s`);
    }
    const recVars = varsOfType(env, "plainRec");
    if (recVars.length > 0) {
      candidates.push(() => `${this.rng.pick(recVars)}.label`);
    }
    const tagAVars = varsOfType(env, "tagARec");
    if (tagAVars.length > 0) {
      candidates.push(() => `${this.rng.pick(tagAVars)}.s`);
    }
    const brandVars = varsOfType(env, "tagBrand");
    if (brandVars.length > 0) {
      candidates.push(() => `(${this.rng.pick(brandVars)} + ":")`);
    }
    const boxVars = varsOfType(env, "boxOpaque");
    if (boxVars.length > 0) {
      candidates.push(() => {
        this.cov.opaqueWrapUnwrap += 1;
        return `BoxOpaque.unwrap(${this.rng.pick(boxVars)}).tag`;
      });
    }
    const colorVars = varsOfType(env, "color");
    if (colorVars.length > 0) {
      candidates.push(() => {
        this.cov.strEnum += 1;
        return `("c:" + ${this.rng.pick(colorVars)})`;
      });
    }
    const scopeVars = varsOfType(env, "scope");
    if (scopeVars.length > 0) {
      candidates.push(() => {
        this.cov.enumUnionAndFlags += 1;
        return `("sc:" + ${this.rng.pick(scopeVars)})`;
      });
    }

    // Non-commutative CPS reduce on listStr -> string (with block body + outer capture!)
    const listStrs = varsOfType(env, "listStr");
    if (listStrs.length > 0) {
      candidates.push(() => {
        this.cov.listReduceNonCommutative += 1;
        const acc = this.fresh("acc");
        const item = this.fresh("s");
        const xs = this.rng.pick(listStrs);
        const sep = this.rng.pick([":", "|", "🚀"] as const);
        if (directVars.length > 0 && this.rng.bool(0.5)) {
          const cap = this.rng.pick(directVars);
          const tmp = this.fresh("rs");
          return `${xs}.reduce((${acc}, ${item}) => { const ${tmp} = ${acc} + ${quoteStr(sep)} + ${item}; return ${tmp}; }, ${cap})`;
        }
        return `${xs}.reduce((${acc}, ${item}) => ${acc} + ${quoteStr(sep)} + ${item}, "head")`;
      });
    }

    // Non-commutative reduce on listUnion -> string
    const listUnions = varsOfType(env, "listUnion");
    if (listUnions.length > 0) {
      candidates.push(() => {
        this.cov.listReduceNonCommutative += 1;
        this.cov.taggedUnion += 1;
        const acc = this.fresh("acc");
        const item = this.fresh("u");
        const xs = this.rng.pick(listUnions);
        return `${xs}.reduce((${acc}: string, ${item}) => ${acc} + "/" + (${item}.kind === "a" ? ${item}.s : ${item}.kind === "b" ? (${item}.flag ? "T" : "F") : "C"), "U")`;
      });
    }

    // Ternary
    candidates.push(() => {
      const cond = this.genExpr("bool", env, Math.max(0, depth - 1), true);
      const t = this.genExpr("str", env, depth - 1, false);
      const f = this.genExpr("str", env, depth - 1, false);
      return `(${cond} ? ${t} : ${f})`;
    });

    // Helper call returning str
    const strHelpers = this.helpers.filter((h) => h.retTy === "str");
    if (strHelpers.length > 0) {
      candidates.push(() => {
        this.cov.helperFnCall += 1;
        const h = this.rng.pick(strHelpers);
        const args = h.params.map(([, pty]) => this.genExpr(pty, env, Math.max(0, depth - 1), true));
        return `${h.name}(${args.join(", ")})`;
      });
    }

    return this.rng.pick(candidates)();
  }

  private genBoolExpr(
    env: PureEnv,
    depth: number,
    directVars: readonly string[],
    allowNarrow = true,
  ): string {
    const candidates: (() => string)[] = [];

    if (directVars.length > 0) {
      candidates.push(() => this.rng.pick(directVars));
    }

    // Boolean logic: !, &&, ||
    candidates.push(() => {
      this.cov.boolLogic += 1;
      return `(!(${this.genExpr("bool", env, depth - 1, true, allowNarrow)}))`;
    });
    candidates.push(() => {
      this.cov.boolLogic += 1;
      const op = this.rng.pick(["&&", "||"] as const);
      const l = this.genExpr("bool", env, depth - 1, true, allowNarrow);
      const r = this.genExpr("bool", env, depth - 1, true, allowNarrow);
      return `(${l} ${op} ${r})`;
    });

    // BigInt comparisons (<, <=, >, >=, ===, !==)
    candidates.push(() => {
      this.cov.bigArith += 1;
      const op = this.rng.pick(["<", "<=", ">", ">=", "===", "!=="] as const);
      const l = this.genExpr("big", env, depth - 1, true);
      const r = this.genExpr("big", env, depth - 1, true);
      return `(${l} ${op} ${r})`;
    });

    // String / Color / Scope equality
    candidates.push(() => {
      const op = this.rng.pick(["===", "!=="] as const);
      const l = this.genExpr("str", env, depth - 1, true);
      const r = this.genExpr("str", env, depth - 1, true);
      return `(${l} ${op} ${r})`;
    });

    // s.startsWith(prefix) with Unicode / emoji prefixes!
    candidates.push(() => {
      this.cov.strStartsWithUnicode += 1;
      const target = this.genExpr("str", env, Math.max(0, depth - 1), true);
      const pref = this.rng.bool(0.7)
        ? quoteStr(this.rng.pick(UNICODE_PREFIXES))
        : this.genLeaf("str", env, true);
      return `(${target}).startsWith(${pref})`;
    });

    // Compound && narrowing chain as a boolean expression!
    const optBigs = varsOfType(env, "optBig");
    const optStrs = varsOfType(env, "optStr");
    const unions = unnarrowedUnionVars(env);
    const recs = varsOfType(env, "plainRec");
    if (allowNarrow && optBigs.length > 0 && optStrs.length > 0) {
      candidates.push(() => {
        this.cov.compoundAndNarrow += 1;
        this.cov.optNarrow += 1;
        const ob = this.rng.pick(optBigs);
        const os = this.rng.pick(optStrs);
        return `(${ob} !== undefined && ${ob} >= 0n && ${os} !== undefined && ${os}.startsWith(${quoteStr(this.rng.pick(UNICODE_PREFIXES))}))`;
      });
    }
    if (allowNarrow && unions.length > 0) {
      candidates.push(() => {
        this.cov.compoundAndNarrow += 1;
        this.cov.taggedUnion += 1;
        const u = this.rng.pick(unions);
        if (this.rng.bool()) {
          return `(${u}.kind === "a" && ${u}.n > (-5n) && ${u}.s.startsWith(${quoteStr(this.rng.pick(UNICODE_PREFIXES))}))`;
        }
        return `(${u}.kind === "b" && ${u}.flag)`;
      });
    }
    if (recs.length > 0 && this.rng.bool(0.35)) {
      candidates.push(() => {
        const r = this.rng.pick(recs);
        return `(${r}.active && ${r}.count >= 0n)`;
      });
    }

    // Narrowed union .flag
    for (const u of env.narrowedB) {
      candidates.push(() => `${u}.flag`);
    }

    // ScopeFlags property access (dot + bracket colon key)
    const flagVars = varsOfType(env, "scopeFlags");
    if (flagVars.length > 0) {
      candidates.push(() => {
        this.cov.enumUnionAndFlags += 1;
        const fv = this.rng.pick(flagVars);
        return `(${fv}.admin || ${fv}["docs:read"] || (${fv}["events:read"] && ${fv}["events:write"]))`;
      });
    }

    // List .some / .every
    const listBigs = varsOfType(env, "listBig");
    if (listBigs.length > 0) {
      candidates.push(() => {
        const xs = this.rng.pick(listBigs);
        const it = this.fresh("n");
        const thresh = fmtBig(this.rng.pick(SMALL_BIG_POOL));
        if (this.rng.bool()) {
          this.cov.listSome += 1;
          return `${xs}.some((${it}) => ${it} > ${thresh})`;
        }
        this.cov.listEvery += 1;
        return `${xs}.every((${it}) => ${it} >= ${thresh})`;
      });
    }
    const listStrs = varsOfType(env, "listStr");
    if (listStrs.length > 0) {
      candidates.push(() => {
        const xs = this.rng.pick(listStrs);
        const it = this.fresh("s");
        const pref = quoteStr(this.rng.pick(UNICODE_PREFIXES));
        if (this.rng.bool()) {
          this.cov.listSome += 1;
          this.cov.strStartsWithUnicode += 1;
          return `${xs}.some((${it}) => ${it}.startsWith(${pref}))`;
        }
        this.cov.listEvery += 1;
        return `${xs}.every((${it}) => ${it} !== "")`;
      });
    }

    // Primitive-only .includes (bigint, string, boolean, Color, TagBrand)
    if (listBigs.length > 0) {
      candidates.push(() => {
        this.cov.listIncludesPrim += 1;
        return `${this.rng.pick(listBigs)}.includes(${fmtBig(this.rng.pick(SMALL_BIG_POOL))})`;
      });
    }
    if (listStrs.length > 0) {
      candidates.push(() => {
        this.cov.listIncludesPrim += 1;
        return `${this.rng.pick(listStrs)}.includes(${quoteStr(this.rng.pick(STRING_POOL))})`;
      });
    }
    const listBools = varsOfType(env, "listBool");
    if (listBools.length > 0) {
      candidates.push(() => {
        this.cov.listIncludesPrim += 1;
        return `${this.rng.pick(listBools)}.includes(${this.rng.bool()})`;
      });
    }
    const listColors = varsOfType(env, "listColor");
    if (listColors.length > 0) {
      candidates.push(() => {
        this.cov.listIncludesPrim += 1;
        this.cov.strEnum += 1;
        return `${this.rng.pick(listColors)}.includes(${quoteStr(this.rng.pick(COLORS))})`;
      });
    }
    const brandVars = varsOfType(env, "tagBrand");
    if (brandVars.length > 0) {
      candidates.push(() => {
        this.cov.listIncludesPrim += 1;
        this.cov.brandWrap += 1;
        this.cov.listLiteral += 1;
        const bv = this.rng.pick(brandVars);
        return `[TagBrand.wrap("alpha"), TagBrand.wrap("🚀"), ${bv}].includes(TagBrand.wrap(${this.genLeaf("str", env, true)}))`;
      });
    }

    // xs.length sugar (xs.length > 0, xs.length === 0, xs.length !== 0, 0 < xs.length, xs.length >= 1)
    const lists = anyListVars(env);
    if (lists.length > 0) {
      candidates.push(() => {
        this.cov.listLengthSugar += 1;
        const [lname] = this.rng.pick(lists);
        const form = this.rng.int(0, 4);
        if (form === 0) return `(${lname}.length > 0)`;
        if (form === 1) return `(${lname}.length === 0)`;
        if (form === 2) return `(${lname}.length !== 0)`;
        if (form === 3) return `(0 < ${lname}.length)`;
        return `(${lname}.length >= 1)`;
      });
    }

    return this.rng.pick(candidates)();
  }

  private genColorExpr(env: PureEnv, depth: number, directVars: readonly string[]): string {
    this.cov.strEnum += 1;
    if (directVars.length > 0 && this.rng.bool(0.5)) {
      return this.rng.pick(directVars);
    }
    if (this.rng.bool(0.45)) {
      const c = this.genExpr("bool", env, Math.max(0, depth - 1), true);
      return `(${c} ? ${quoteStr(this.rng.pick(COLORS))} : ${quoteStr(this.rng.pick(COLORS))})`;
    }
    return quoteStr(this.rng.pick(COLORS));
  }

  private genScopeExpr(env: PureEnv, _depth: number, directVars: readonly string[]): string {
    this.cov.enumUnionAndFlags += 1;
    if (directVars.length > 0 && this.rng.bool(0.6)) {
      return this.rng.pick(directVars);
    }
    return quoteStr(this.rng.pick(SCOPES));
  }

  private genScopeFlagsExpr(env: PureEnv, depth: number, directVars: readonly string[]): string {
    this.cov.enumUnionAndFlags += 1;
    if (directVars.length > 0 && this.rng.bool(0.65)) {
      this.cov.recordSpread += 1;
      const base = this.rng.pick(directVars);
      const b1 = this.genExpr("bool", env, Math.max(0, depth - 1), true);
      if (this.rng.bool()) {
        return `{ ...${base}, "docs:read": ${b1}, admin: !(${base}.admin) }`;
      }
      return `{ ...${base}, "events:write": ${b1} }`;
    }
    return this.genLeaf("scopeFlags", env, true);
  }

  private genPlainRecExpr(env: PureEnv, depth: number, directVars: readonly string[]): string {
    if (directVars.length > 0 && this.rng.bool(0.65)) {
      this.cov.recordSpread += 1;
      const base = this.rng.pick(directVars);
      const overrides: string[] = [];
      if (this.rng.bool(0.7)) {
        overrides.push(`count: ${this.genExpr("big", env, depth - 1, true)}`);
      }
      if (this.rng.bool(0.6)) {
        overrides.push(`label: ${this.genExpr("str", env, depth - 1, true)}`);
      }
      if (this.rng.bool(0.5)) {
        overrides.push(`active: ${this.genExpr("bool", env, depth - 1, true)}`);
      }
      if (this.rng.bool(0.6) || overrides.length === 0) {
        overrides.push(`note: ${this.genExpr("optStr", env, depth - 1, true)}`);
      }
      return `{ ...${base}, ${overrides.join(", ")} }`;
    }
    const fields = this.rng.shuffle([
      `count: ${this.genExpr("big", env, depth - 1, true)}`,
      `label: ${this.genExpr("str", env, depth - 1, true)}`,
      `active: ${this.genExpr("bool", env, depth - 1, true)}`,
      `note: ${this.genExpr("optStr", env, depth - 1, true)}`,
    ]);
    return `{ ${fields.join(", ")} }`;
  }

  private genTagARecExpr(env: PureEnv, depth: number, directVars: readonly string[]): string {
    if (directVars.length > 0 && this.rng.bool(0.65)) {
      this.cov.recordSpread += 1;
      const base = this.rng.pick(directVars);
      const nExpr = this.genExpr("big", env, depth - 1, true);
      if (this.rng.bool()) {
        const sExpr = this.genExpr("str", env, depth - 1, true);
        return `{ ...${base}, n: ${nExpr}, s: ${sExpr} }`;
      }
      return `{ ...${base}, n: ${nExpr} }`;
    }
    const nExpr = this.genExpr("big", env, depth - 1, true);
    const sExpr = this.genExpr("str", env, depth - 1, true);
    return `{ kind: "a", n: ${nExpr}, s: ${sExpr} }`;
  }

  private genFuzzUnionExpr(
    env: PureEnv,
    depth: number,
    directVars: readonly string[],
    inCheckedPos: boolean,
  ): string {
    this.cov.taggedUnion += 1;
    const tagAVars = varsOfType(env, "tagARec");

    // Singleton string-literal tagged record coercing into union!
    if (inCheckedPos && tagAVars.length > 0 && this.rng.bool(0.35)) {
      this.cov.singletonLiteralUnionCoerce += 1;
      if (this.rng.bool(0.6)) {
        this.cov.recordSpread += 1;
        const base = this.rng.pick(tagAVars);
        return `{ ...${base}, n: ${this.genExpr("big", env, depth - 1, true)} }`;
      }
      return this.rng.pick(tagAVars);
    }

    if (!inCheckedPos && directVars.length > 0) {
      return this.rng.pick(directVars);
    }

    if (inCheckedPos && depth > 0 && this.rng.bool(0.4)) {
      const cond = this.genExpr("bool", env, Math.max(0, depth - 1), true);
      const t = this.genExpr("fuzzUnion", env, depth - 1, true);
      const f = this.genExpr("fuzzUnion", env, depth - 1, true);
      return `(${cond} ? ${t} : ${f})`;
    }

    const k = this.rng.int(0, 2);
    if (k === 0) {
      return `{ kind: "a", n: ${this.genExpr("big", env, depth - 1, true)}, s: ${this.genExpr("str", env, depth - 1, true)} }`;
    }
    if (k === 1) {
      return `{ kind: "b", flag: ${this.genExpr("bool", env, depth - 1, true)} }`;
    }
    return `{ kind: "c" }`;
  }

  private genOptBigExpr(env: PureEnv, depth: number, directVars: readonly string[]): string {
    if (directVars.length > 0 && this.rng.bool(0.4)) {
      return this.rng.pick(directVars);
    }
    const cond = this.genExpr("bool", env, Math.max(0, depth - 1), true);
    const val = this.genExpr("big", env, depth - 1, true);
    return `(${cond} ? ${val} : undefined)`;
  }

  private genOptStrExpr(env: PureEnv, depth: number, directVars: readonly string[]): string {
    if (directVars.length > 0 && this.rng.bool(0.4)) {
      return this.rng.pick(directVars);
    }
    const cond = this.genExpr("bool", env, Math.max(0, depth - 1), true);
    const val = this.genExpr("str", env, depth - 1, true);
    return `(${cond} ? ${val} : undefined)`;
  }

  private genListBigExpr(
    env: PureEnv,
    depth: number,
    directVars: readonly string[],
    inCheckedPos: boolean,
  ): string {
    if (directVars.length > 0) {
      const choice = this.rng.int(0, 3);
      const xs = this.rng.pick(directVars);
      if (choice === 0) {
        this.cov.listFilter += 1;
        this.cov.listMap += 1;
        const p1 = this.fresh("x");
        const p2 = this.fresh("y");
        const thresh = fmtBig(this.rng.pick(SMALL_BIG_POOL));
        const bigCaps = varsOfType(env, "big");
        if (bigCaps.length > 0 && this.rng.bool(0.5)) {
          const cap = this.rng.pick(bigCaps);
          const sh = this.fresh("sh");
          return `${xs}.filter((${p1}) => { const ${sh} = ${p1} + ${cap}; return ${sh} >= ${thresh}; }).map((${p2}) => ${p2} * 2n + ${cap})`;
        }
        return `${xs}.filter((${p1}) => ${p1} >= ${thresh}).map((${p2}) => ${p2} * 2n + 1n)`;
      }
      if (choice === 1) {
        this.cov.listMap += 1;
        const p = this.fresh("x");
        return `${xs}.map((${p}) => (-(${p})) + 3n)`;
      }
      if (choice === 2) {
        this.cov.listFilter += 1;
        const p = this.fresh("x");
        return `${xs}.filter((${p}) => ${p} !== 0n)`;
      }
      return xs;
    }
    const listUnions = varsOfType(env, "listUnion");
    if (listUnions.length > 0 && this.rng.bool(0.5)) {
      this.cov.listMap += 1;
      const xs = this.rng.pick(listUnions);
      const u = this.fresh("u");
      return `${xs}.map((${u}) => (${u}.kind === "a" ? ${u}.n : ${u}.kind === "b" ? (${u}.flag ? 1n : 0n) : (-1n)))`;
    }
    this.cov.listLiteral += 1;
    if (inCheckedPos && this.rng.bool(0.2)) return "[]";
    return `[${this.genExpr("big", env, depth - 1, true)}, ${this.genExpr("big", env, depth - 1, true)}]`;
  }

  private genListStrExpr(
    env: PureEnv,
    depth: number,
    directVars: readonly string[],
    inCheckedPos: boolean,
  ): string {
    if (directVars.length > 0) {
      const choice = this.rng.int(0, 3);
      const xs = this.rng.pick(directVars);
      if (choice === 0) {
        this.cov.listFilter += 1;
        this.cov.listMap += 1;
        this.cov.strStartsWithUnicode += 1;
        const p1 = this.fresh("s");
        const p2 = this.fresh("t");
        const pref = quoteStr(this.rng.pick(UNICODE_PREFIXES));
        return `${xs}.filter((${p1}) => ${p1}.startsWith(${pref})).map((${p2}) => ${p2} + "!")`;
      }
      if (choice === 1) {
        this.cov.listMap += 1;
        const p = this.fresh("s");
        return `${xs}.map((${p}) => "p:" + ${p})`;
      }
      if (choice === 2) {
        this.cov.listFilter += 1;
        const p = this.fresh("s");
        return `${xs}.filter((${p}) => ${p} !== "")`;
      }
      return xs;
    }
    this.cov.listLiteral += 1;
    if (inCheckedPos && this.rng.bool(0.2)) return "[]";
    return `[${this.genExpr("str", env, depth - 1, true)}, ${this.genExpr("str", env, depth - 1, true)}]`;
  }

  private genListBoolExpr(
    env: PureEnv,
    depth: number,
    directVars: readonly string[],
    inCheckedPos: boolean,
  ): string {
    if (directVars.length > 0 && this.rng.bool(0.6)) {
      this.cov.listMap += 1;
      const p = this.fresh("b");
      return `${this.rng.pick(directVars)}.map((${p}) => !${p})`;
    }
    return this.genLeaf("listBool", env, inCheckedPos);
  }

  private genListColorExpr(
    env: PureEnv,
    _depth: number,
    directVars: readonly string[],
    inCheckedPos: boolean,
  ): string {
    if (directVars.length > 0 && this.rng.bool(0.65)) {
      this.cov.listFilter += 1;
      const p = this.fresh("c");
      return `${this.rng.pick(directVars)}.filter((${p}) => ${p} !== ${quoteStr(this.rng.pick(COLORS))})`;
    }
    return this.genLeaf("listColor", env, inCheckedPos);
  }

  private genListUnionExpr(
    env: PureEnv,
    _depth: number,
    directVars: readonly string[],
    inCheckedPos: boolean,
  ): string {
    const tagALists = varsOfType(env, "listTagA");
    if (inCheckedPos && tagALists.length > 0 && this.rng.bool(0.5)) {
      this.cov.singletonLiteralUnionCoerce += 1;
      return this.rng.pick(tagALists);
    }
    if (directVars.length > 0 && this.rng.bool(0.65)) {
      this.cov.listFilter += 1;
      const u = this.fresh("u");
      return `${this.rng.pick(directVars)}.filter((${u}) => ${u}.kind !== "c")`;
    }
    return this.genLeaf("listUnion", env, inCheckedPos);
  }

  private genListOptBigExpr(
    env: PureEnv,
    _depth: number,
    directVars: readonly string[],
    inCheckedPos: boolean,
  ): string {
    if (directVars.length > 0 && this.rng.bool(0.7)) {
      return this.rng.pick(directVars);
    }
    return this.genLeaf("listOptBig", env, inCheckedPos);
  }

  private genListTagAExpr(
    env: PureEnv,
    _depth: number,
    directVars: readonly string[],
    inCheckedPos: boolean,
  ): string {
    if (directVars.length > 0 && this.rng.bool(0.65)) {
      this.cov.listMap += 1;
      this.cov.recordSpread += 1;
      const a = this.fresh("ta");
      return `${this.rng.pick(directVars)}.map((${a}) => ({ ...${a}, n: ${a}.n + 1n }))`;
    }
    return this.genLeaf("listTagA", env, inCheckedPos);
  }

  genStmts(retTy: PureType, env0: PureEnv, depth: number, indent: string): string {
    const lines: string[] = [];
    let env = env0;

    // Emit 1..3 local const declarations (exercising synthesized ternaries, spreads, Brand/Opaque, stateful reduce, singleton widening)
    const declCount = depth > 0 ? this.rng.int(1, 3) : this.rng.int(0, 1);
    for (let i = 0; i < declCount; i += 1) {
      const kind = this.rng.int(0, 8);
      if (kind === 0) {
        // Synthesized ternary WITHOUT explicit type annotation!
        this.cov.synthTernary += 1;
        const recs = varsOfType(env, "plainRec");
        const tagAs = varsOfType(env, "tagARec");
        const synthChoices: PureType[] = ["big", "str", "bool"];
        if (recs.length > 0) synthChoices.push("plainRec");
        if (tagAs.length > 0) synthChoices.push("tagARec");
        const synthTy = this.rng.pick(synthChoices);
        const v = this.fresh("syn");
        const cond = this.genExpr("bool", env, 1, true);
        const a =
          synthTy === "plainRec"
            ? this.rng.pick(recs)
            : synthTy === "tagARec"
              ? this.rng.pick(tagAs)
              : this.genExpr(synthTy, env, 1, false);
        const b =
          synthTy === "plainRec"
            ? `{ ...${this.rng.pick(recs)}, count: ${this.genExpr("big", env, 0, true)}, note: undefined }`
            : synthTy === "tagARec"
              ? `{ ...${this.rng.pick(tagAs)}, n: ${this.genExpr("big", env, 0, true)} }`
              : this.genExpr(synthTy, env, 1, false);
        lines.push(`${indent}const ${v} = ${cond} ? ${a} : ${b};`);
        env = withPureVar(env, v, synthTy);
      } else if (kind === 1) {
        // Brand wrap (transparent carrier)
        this.cov.brandWrap += 1;
        const v = this.fresh("br");
        lines.push(`${indent}const ${v} = TagBrand.wrap(${this.genExpr("str", env, 1, true)});`);
        env = withPureVar(env, v, "tagBrand");
      } else if (kind === 2) {
        // Opaque wrap + unwrap
        this.cov.opaqueWrapUnwrap += 1;
        const v = this.fresh("bx");
        const un = this.fresh("bv");
        lines.push(
          `${indent}const ${v} = BoxOpaque.wrap({ v: ${this.genExpr("big", env, 1, true)}, tag: ${this.genExpr("str", env, 1, true)} });`,
        );
        lines.push(`${indent}const ${un} = BoxOpaque.unwrap(${v}).v + 1n;`);
        env = withPureVar(env, v, "boxOpaque");
        env = withPureVar(env, un, "big");
      } else if (kind === 3) {
        // Stateful accumulator record .reduce (non-commutative!)
        const listStrs = varsOfType(env, "listStr");
        const listBigs = varsOfType(env, "listBig");
        if (listStrs.length > 0) {
          this.cov.listReduceStatefulRec += 1;
          this.cov.listReduceNonCommutative += 1;
          const st = this.fresh("st");
          const acc = this.fresh("acc");
          const item = this.fresh("it");
          const outB = this.fresh("stN");
          const outS = this.fresh("stS");
          const xs = this.rng.pick(listStrs);
          lines.push(
            `${indent}const ${st} = ${xs}.reduce((${acc}: { readonly acc: bigint; readonly trace: string }, ${item}) => ({ acc: ${acc}.acc * 2n + 1n, trace: ${acc}.trace + ":" + ${item} }), { acc: 0n, trace: "R" });`,
          );
          lines.push(`${indent}const ${outB} = ${st}.acc;`);
          lines.push(`${indent}const ${outS} = ${st}.trace;`);
          env = withPureVar(env, outB, "big");
          env = withPureVar(env, outS, "str");
        } else if (listBigs.length > 0) {
          this.cov.listReduceStatefulRec += 1;
          this.cov.listReduceNonCommutative += 1;
          const st = this.fresh("st");
          const acc = this.fresh("acc");
          const item = this.fresh("it");
          const outB = this.fresh("stN");
          const xs = this.rng.pick(listBigs);
          lines.push(
            `${indent}const ${st} = ${xs}.reduce((${acc}: { readonly sum: bigint; readonly count: bigint }, ${item}) => ({ sum: ${acc}.sum * 2n + ${item}, count: ${acc}.count + 1n }), { sum: 1n, count: 0n });`,
          );
          lines.push(`${indent}const ${outB} = ${st}.sum + ${st}.count;`);
          env = withPureVar(env, outB, "big");
        }
      } else if (kind === 4) {
        // Record spread on PlainRec or TagARec or ScopeFlags
        const recs = varsOfType(env, "plainRec");
        const tagAs = varsOfType(env, "tagARec");
        const flags = varsOfType(env, "scopeFlags");
        if (recs.length > 0) {
          this.cov.recordSpread += 1;
          const v = this.fresh("rec");
          const expr = this.genPlainRecExpr(env, 1, recs);
          const ann = expr.startsWith("{ ...") ? "" : ": PlainRec";
          lines.push(`${indent}const ${v}${ann} = ${expr};`);
          env = withPureVar(env, v, "plainRec");
        } else if (tagAs.length > 0) {
          this.cov.recordSpread += 1;
          this.cov.singletonLiteralUnionCoerce += 1;
          const v = this.fresh("ta");
          const u = this.fresh("uW");
          const base = this.rng.pick(tagAs);
          lines.push(`${indent}const ${v} = { ...${base}, n: ${this.genExpr("big", env, 1, true)} };`);
          lines.push(`${indent}const ${u}: FuzzUnion = ${v};`);
          env = withPureVar(env, v, "tagARec");
          env = withPureVar(env, u, "fuzzUnion");
        } else if (flags.length > 0) {
          this.cov.recordSpread += 1;
          const v = this.fresh("fl");
          lines.push(`${indent}const ${v} = ${this.genScopeFlagsExpr(env, 1, flags)};`);
          env = withPureVar(env, v, "scopeFlags");
        }
      } else if (kind === 5) {
        // Singleton tagged record -> FuzzUnion coercion
        const tagAs = varsOfType(env, "tagARec");
        if (tagAs.length > 0) {
          this.cov.singletonLiteralUnionCoerce += 1;
          const u = this.fresh("wid");
          lines.push(`${indent}const ${u}: FuzzUnion = ${this.rng.pick(tagAs)};`);
          env = withPureVar(env, u, "fuzzUnion");
        }
      } else if (kind === 6) {
        // Typed local binding exercising lists / arithmetic / bool
        const ty = this.rng.pick(["big", "str", "bool", "listBig", "listStr"] as const);
        const v = this.fresh("loc");
        lines.push(`${indent}const ${v}: ${pureTsType(ty)} = ${this.genExpr(ty, env, 1, true)};`);
        env = withPureVar(env, v, ty);
      } else if (kind === 7) {
        // Early-return narrowing guard on optBig / optStr (no else, narrows rest of block!)
        const optBigs = varsOfType(env, "optBig");
        const optStrs = varsOfType(env, "optStr");
        if (optBigs.length > 0 && this.rng.bool(0.5)) {
          this.cov.optNarrow += 1;
          const ob = this.rng.pick(optBigs);
          lines.push(`${indent}if (${ob} === undefined) {`);
          lines.push(`${indent}  return ${this.genExpr(retTy, env, Math.max(0, depth - 1), true)};`);
          lines.push(`${indent}}`);
          env = withPureVar(env, ob, "big");
        } else if (optStrs.length > 0) {
          this.cov.optNarrow += 1;
          const os = this.rng.pick(optStrs);
          lines.push(`${indent}if (${os} === undefined) {`);
          lines.push(`${indent}  return ${this.genExpr(retTy, env, Math.max(0, depth - 1), true)};`);
          lines.push(`${indent}}`);
          env = withPureVar(env, os, "str");
        }
      } else {
        // Synthesized plainRec or tagARec literal
        const v = this.fresh("ta");
        lines.push(`${indent}const ${v}: TagARec = ${this.genTagARecExpr(env, 1, varsOfType(env, "tagARec"))};`);
        env = withPureVar(env, v, "tagARec");
      }
    }

    // Terminating statement
    if (depth <= 0) {
      lines.push(`${indent}return ${this.genExpr(retTy, env, 1, true)};`);
      return lines.join("\n");
    }

    const ctrl = this.rng.int(0, 6);
    if (ctrl === 0) {
      lines.push(this.genSwitchUnion(retTy, env, depth - 1, indent));
    } else if (ctrl === 1) {
      lines.push(this.genSwitchEnumStacked(retTy, env, depth - 1, indent));
    } else if (ctrl === 2) {
      lines.push(this.genSwitchStringDefault(retTy, env, depth - 1, indent));
    } else if (ctrl === 3) {
      lines.push(this.genCompoundAndNarrowIf(retTy, env, depth - 1, indent));
    } else if (ctrl === 4) {
      lines.push(this.genNestedIfElseIf(retTy, env, depth - 1, indent));
    } else if (ctrl === 5) {
      lines.push(this.genOptNarrowIf(retTy, env, depth - 1, indent));
    } else {
      lines.push(`${indent}return ${this.genExpr(retTy, env, 2, true)};`);
    }

    return lines.join("\n");
  }

  private genSwitchUnion(retTy: PureType, env: PureEnv, depth: number, indent: string): string {
    const unions = unnarrowedUnionVars(env);
    if (unions.length === 0) {
      return this.genNestedIfElseIf(retTy, env, depth, indent);
    }
    this.cov.switchUnion += 1;
    this.cov.taggedUnion += 1;
    const u = this.rng.pick(unions);
    // 25% chance: partial union switch with default: (still exhaustive without unreachable default!)
    if (this.rng.bool(0.25)) {
      const aEnv = withNarrowedUnionA(env, u);
      return [
        `${indent}switch (${u}.kind) {`,
        `${indent}  case "a": {`,
        this.genStmts(retTy, aEnv, depth, `${indent}    `),
        `${indent}  }`,
        `${indent}  default: {`,
        this.genStmts(retTy, withNarrowedUnionC(env, u), depth, `${indent}    `),
        `${indent}  }`,
        `${indent}}`,
      ].join("\n");
    }
    const useTrailingBreak = this.rng.bool(0.5);
    const order = this.rng.shuffle(["a", "b", "c"] as const);
    const out: string[] = [`${indent}switch (${u}.kind) {`];

    for (const tag of order) {
      const branchEnv =
        tag === "a"
          ? withNarrowedUnionA(env, u)
          : tag === "b"
            ? withNarrowedUnionB(env, u)
            : withNarrowedUnionC(env, u);
      if (useTrailingBreak && tag === order[0]) {
        this.cov.switchTrailingBreak += 1;
        out.push(`${indent}  case ${quoteStr(tag)}: {`);
        out.push(this.genSimpleIfElse(retTy, branchEnv, Math.max(0, depth - 1), `${indent}    `));
        out.push(`${indent}  }`);
        out.push(`${indent}  break;`);
      } else {
        out.push(`${indent}  case ${quoteStr(tag)}: {`);
        out.push(this.genStmts(retTy, branchEnv, depth, `${indent}    `));
        out.push(`${indent}  }`);
      }
    }
    out.push(`${indent}}`);
    return out.join("\n");
  }

  private genSwitchEnumStacked(retTy: PureType, env: PureEnv, depth: number, indent: string): string {
    const colors = varsOfType(env, "color").filter((x) => !env.narrowedEnum.has(x));
    const scopes = varsOfType(env, "scope").filter((x) => !env.narrowedEnum.has(x));
    if (colors.length > 0 && (scopes.length === 0 || this.rng.bool(0.5))) {
      this.cov.switchEnumStacked += 1;
      this.cov.strEnum += 1;
      const c = this.rng.pick(colors);
      const cEnv = withNarrowedEnum(env, c);
      const shuffled = this.rng.shuffle(COLORS);
      const c0 = shuffled[0]!;
      const c1 = shuffled[1]!;
      const c2 = shuffled[2]!;
      const useBreak = this.rng.bool(0.55);
      const out: string[] = [
        `${indent}switch (${c}) {`,
        `${indent}  case ${quoteStr(c0)}:`,
        `${indent}  case ${quoteStr(c1)}:`,
      ];
      if (useBreak) {
        this.cov.switchTrailingBreak += 1;
        out.push(`${indent}    {`);
        out.push(this.genSimpleIfElse(retTy, cEnv, Math.max(0, depth - 1), `${indent}      `));
        out.push(`${indent}    }`);
        out.push(`${indent}    break;`);
      } else {
        out.push(`${indent}    {`);
        out.push(this.genStmts(retTy, cEnv, depth, `${indent}      `));
        out.push(`${indent}    }`);
      }
      out.push(`${indent}  case ${quoteStr(c2)}: {`);
      out.push(this.genStmts(retTy, cEnv, depth, `${indent}    `));
      out.push(`${indent}  }`);
      out.push(`${indent}}`);
      return out.join("\n");
    }
    if (scopes.length > 0) {
      this.cov.switchEnumStacked += 1;
      this.cov.enumUnionAndFlags += 1;
      const sc = this.rng.pick(scopes);
      const scEnv = withNarrowedEnum(env, sc);
      const shuffled = this.rng.shuffle(SCOPES);
      const out: string[] = [
        `${indent}switch (${sc}) {`,
        `${indent}  case ${quoteStr(shuffled[0]!)}:`,
        `${indent}  case ${quoteStr(shuffled[1]!)}: {`,
        this.genStmts(retTy, scEnv, depth, `${indent}    `),
        `${indent}  }`,
        `${indent}  case ${quoteStr(shuffled[2]!)}: {`,
        this.genSimpleIfElse(retTy, scEnv, Math.max(0, depth - 1), `${indent}    `),
        `${indent}  }`,
        `${indent}  break;`,
        `${indent}  case ${quoteStr(shuffled[3]!)}: {`,
        this.genStmts(retTy, scEnv, depth, `${indent}    `),
        `${indent}  }`,
        `${indent}}`,
      ];
      this.cov.switchTrailingBreak += 1;
      return out.join("\n");
    }
    return this.genSwitchStringDefault(retTy, env, depth, indent);
  }

  private genSwitchStringDefault(retTy: PureType, env: PureEnv, depth: number, indent: string): string {
    this.cov.switchStringDefault += 1;
    const strs = varsOfType(env, "str");
    const scrut =
      strs.length > 0 && this.rng.bool(0.65)
        ? this.rng.pick(strs)
        : `(${this.genExpr("str", env, 1, true)} + "")`;
    const lits = this.rng.shuffle(["alpha", "🚀", "日本語", "prefix/", ""]).slice(0, 3);
    const useBreak = this.rng.bool(0.5);
    const out: string[] = [`${indent}switch (${scrut}) {`];
    out.push(`${indent}  case ${quoteStr(lits[0]!)}:`);
    out.push(`${indent}  case ${quoteStr(lits[1]!)}: {`);
    if (useBreak) {
      this.cov.switchTrailingBreak += 1;
      out.push(this.genSimpleIfElse(retTy, env, Math.max(0, depth - 1), `${indent}    `));
      out.push(`${indent}  }`);
      out.push(`${indent}  break;`);
    } else {
      out.push(this.genStmts(retTy, env, depth, `${indent}    `));
      out.push(`${indent}  }`);
    }
    out.push(`${indent}  case ${quoteStr(lits[2]!)}: {`);
    out.push(this.genStmts(retTy, env, depth, `${indent}    `));
    out.push(`${indent}  }`);
    out.push(`${indent}  default: {`);
    out.push(this.genStmts(retTy, env, depth, `${indent}    `));
    out.push(`${indent}  }`);
    out.push(`${indent}}`);
    return out.join("\n");
  }

  private genCompoundAndNarrowIf(retTy: PureType, env: PureEnv, depth: number, indent: string): string {
    const clauses: string[] = [];
    let thenEnv = env;

    const optBigs = varsOfType(env, "optBig");
    if (optBigs.length > 0) {
      const ob = this.rng.pick(optBigs);
      // Randomly exercise reversed `undefined !== x` symmetric narrowing too!
      const cmp = this.rng.bool(0.4) ? `undefined !== ${ob}` : `${ob} !== undefined`;
      clauses.push(cmp, `${ob} > (-10n)`);
      thenEnv = withPureVar(thenEnv, ob, "big");
    }
    const optStrs = varsOfType(env, "optStr");
    if (optStrs.length > 0) {
      const os = this.rng.pick(optStrs);
      const cmp = this.rng.bool(0.4) ? `undefined !== ${os}` : `${os} !== undefined`;
      clauses.push(cmp, `${os}.startsWith(${quoteStr(this.rng.pick(UNICODE_PREFIXES))})`);
      thenEnv = withPureVar(thenEnv, os, "str");
    }
    const unions = unnarrowedUnionVars(env);
    if (unions.length > 0 && clauses.length < 4) {
      const u = this.rng.pick(unions);
      const cmp = this.rng.bool(0.4) ? `"a" === ${u}.kind` : `${u}.kind === "a"`;
      clauses.push(cmp, `${u}.n >= (-5n)`);
      thenEnv = withNarrowedUnionA(thenEnv, u);
    }

    if (clauses.length < 2) {
      return this.genNestedIfElseIf(retTy, env, depth, indent);
    }

    this.cov.compoundAndNarrow += 1;
    this.cov.optNarrow += 1;
    return [
      `${indent}if (${clauses.join(" && ")}) {`,
      this.genStmts(retTy, thenEnv, depth, `${indent}  `),
      `${indent}} else {`,
      this.genStmts(retTy, env, depth, `${indent}  `),
      `${indent}}`,
    ].join("\n");
  }

  private genNestedIfElseIf(retTy: PureType, env: PureEnv, depth: number, indent: string): string {
    this.cov.nestedIfElseIf += 1;
    const c1 = this.genExpr("bool", env, 1, true, false);
    const c2 = this.genExpr("bool", env, 1, true, false);
    return [
      `${indent}if (${c1}) {`,
      this.genStmts(retTy, env, depth, `${indent}  `),
      `${indent}} else if (${c2}) {`,
      this.genStmts(retTy, env, depth, `${indent}  `),
      `${indent}} else {`,
      this.genStmts(retTy, env, depth, `${indent}  `),
      `${indent}}`,
    ].join("\n");
  }

  private genOptNarrowIf(retTy: PureType, env: PureEnv, depth: number, indent: string): string {
    const optBigs = varsOfType(env, "optBig");
    const optStrs = varsOfType(env, "optStr");
    if (optBigs.length > 0 && (optStrs.length === 0 || this.rng.bool(0.5))) {
      this.cov.optNarrow += 1;
      const ob = this.rng.pick(optBigs);
      const narrowed = withPureVar(env, ob, "big");
      if (this.rng.bool()) {
        return [
          `${indent}if (${ob} !== undefined) {`,
          this.genStmts(retTy, narrowed, depth, `${indent}  `),
          `${indent}} else {`,
          this.genStmts(retTy, env, depth, `${indent}  `),
          `${indent}}`,
        ].join("\n");
      }
      return [
        `${indent}if (${ob} === undefined) {`,
        this.genStmts(retTy, env, depth, `${indent}  `),
        `${indent}} else {`,
        this.genStmts(retTy, narrowed, depth, `${indent}  `),
        `${indent}}`,
      ].join("\n");
    }
    if (optStrs.length > 0) {
      this.cov.optNarrow += 1;
      const os = this.rng.pick(optStrs);
      const narrowed = withPureVar(env, os, "str");
      return [
        `${indent}if (${os} !== undefined) {`,
        this.genStmts(retTy, narrowed, depth, `${indent}  `),
        `${indent}} else {`,
        this.genStmts(retTy, env, depth, `${indent}  `),
        `${indent}}`,
      ].join("\n");
    }
    return this.genSimpleIfElse(retTy, env, depth, indent);
  }

  private genSimpleIfElse(retTy: PureType, env: PureEnv, depth: number, indent: string): string {
    const cond = this.genExpr("bool", env, 1, true, false);
    return [
      `${indent}if (${cond}) {`,
      this.genStmts(retTy, env, depth, `${indent}  `),
      `${indent}} else {`,
      this.genStmts(retTy, env, depth, `${indent}  `),
      `${indent}}`,
    ].join("\n");
  }
}

interface GeneratedPureProgram {
  readonly modName: string;
  readonly fileName: string;
  readonly source: string;
  readonly paramTypes: readonly EntryParamType[];
  readonly evalArgSets: readonly (readonly unknown[])[];
}

const PURE_PRELUDE = `import { Brand, Opaque, Shape, boundary, type Data, type Infer, type InferShape, type List } from "sound-ts";

export const ColorShape = Shape.enum(["red", "green", "blue"]);
export type Color = InferShape<typeof ColorShape>;

export const ReadScopesShape = Shape.enum(["docs:read", "events:read"]);
export const WriteScopesShape = Shape.enum(["events:read", "events:write"]);
export const AdminScopeShape = Shape.literal("admin");
export const AllScopesShape = Shape.enumUnion(ReadScopesShape, WriteScopesShape, AdminScopeShape);
export type AllScope = InferShape<typeof AllScopesShape>;

export const ScopeFlagsShape = Shape.flags(AllScopesShape);
export type ScopeFlags = InferShape<typeof ScopeFlagsShape>;

export const TagARecShape = Shape.record({
  kind: Shape.literal("a"),
  n: Shape.big,
  s: Shape.str,
});
export type TagARec = InferShape<typeof TagARecShape>;

export const FuzzUnionShape = Shape.union("kind", {
  a: Shape.record({ n: Shape.big, s: Shape.str }),
  b: Shape.record({ flag: Shape.bool }),
  c: Shape.record({}),
});
export type FuzzUnion = Data<InferShape<typeof FuzzUnionShape>>;

export const PlainRecShape = Shape.record({
  count: Shape.big,
  label: Shape.str,
  active: Shape.bool,
  note: Shape.opt(Shape.str),
});
export type PlainRec = InferShape<typeof PlainRecShape>;

export const TagBrand = Brand("TagBrand", Shape.str);
export type TagBrand = Infer<typeof TagBrand>;

export const BoxOpaque = Opaque("BoxOpaque", Shape.record({ v: Shape.big, tag: Shape.str }));
export type BoxOpaque = Infer<typeof BoxOpaque>;
`;

const ENTRY_PARAM_PALETTE: readonly EntryParamType[] = [
  "big",
  "str",
  "bool",
  "color",
  "scope",
  "scopeFlags",
  "fuzzUnion",
  "tagARec",
  "plainRec",
  "optBig",
  "optStr",
  "listBig",
  "listStr",
  "listBool",
  "listColor",
  "listUnion",
  "listOptBig",
  "listTagA",
];

const ENTRY_RETURN_PALETTE: readonly PureType[] = [
  "big",
  "str",
  "bool",
  "color",
  "fuzzUnion",
  "plainRec",
  "optBig",
  "optStr",
  "listBig",
  "listStr",
  "listUnion",
  "scopeFlags",
];

function generatePureProgram(
  rng: SplitMix64,
  index: number,
  cov: PureFeatureCoverage,
): GeneratedPureProgram {
  const builder = new PureProgramBuilder(rng, cov);
  const modName = `fuzz_pure_${index}`;
  const fileName = `${modName}.sound.ts`;

  // Pick 5..7 diverse parameter types (guaranteeing rich interaction across features)
  const shuffledPalette = rng.shuffle(ENTRY_PARAM_PALETTE);
  const paramCount = rng.int(5, 7);
  const paramTypes: EntryParamType[] = shuffledPalette.slice(0, paramCount);
  // Rotate mandatory focus types across program index so all 18 param types get deep coverage
  const focusA = ENTRY_PARAM_PALETTE[index % ENTRY_PARAM_PALETTE.length]!;
  const focusB = ENTRY_PARAM_PALETTE[(index * 5 + 3) % ENTRY_PARAM_PALETTE.length]!;
  if (!paramTypes.includes(focusA)) paramTypes[0] = focusA;
  if (!paramTypes.includes(focusB)) paramTypes[1] = focusB;

  // Generate 0..2 pure helper functions
  const helperCount = rng.int(1, 2);
  const helperSpecs: PureHelperSpec[] = [];
  const helperCodes: string[] = [];

  for (let h = 0; h < helperCount; h += 1) {
    const hName = `helper_${h}`;
    const hRet = rng.pick(["big", "str", "bool", "fuzzUnion", "plainRec"] as const);
    const hParamTys = rng.shuffle(["big", "str", "bool", "color", "fuzzUnion", "plainRec", "optBig", "tagARec"] as const).slice(0, rng.int(2, 3));
    const hParams: (readonly [string, PureType])[] = hParamTys.map((t) => [builder.fresh("hp"), t]);
    let hEnv = emptyPureEnv();
    for (const [pn, pt] of hParams) {
      hEnv = withPureVar(hEnv, pn, pt);
    }
    const hBody = builder.genStmts(hRet, hEnv, 1, "  ");
    const sig = hParams.map(([pn, pt]) => `${pn}: ${pureTsType(pt)}`).join(", ");
    helperCodes.push(`function ${hName}(${sig}): ${pureTsType(hRet)} {\n${hBody}\n}`);
    helperSpecs.push({ name: hName, params: hParams, retTy: hRet });
    builder.setHelpers([...helperSpecs]);
  }

  // Generate entrypoint wrapped in boundary([Shapes...], ...)
  const entryParams: (readonly [string, EntryParamType])[] = paramTypes.map((t) => [
    builder.fresh("p"),
    t,
  ]);
  let entryEnv = emptyPureEnv();
  for (const [pn, pt] of entryParams) {
    entryEnv = withPureVar(entryEnv, pn, pt);
  }

  const useCompositeReturn = rng.bool(0.35);
  const retTy: PureType = rng.pick(ENTRY_RETURN_PALETTE);
  const shapesList = paramTypes.map(entryParamShapeExpr).join(", ");
  const paramsSig = entryParams.map(([pn, pt]) => `${pn}: ${pureTsType(pt)}`).join(", ");

  let entryCode: string;
  if (useCompositeReturn) {
    const bVar = builder.fresh("outB");
    const sVar = builder.fresh("outS");
    const flVar = builder.fresh("outFl");
    const uVar = builder.fresh("outU");
    const rVar = builder.fresh("outR");
    const lVar = builder.fresh("outL");
    const bodyInner = builder.genStmts(retTy, entryEnv, 2, "  ");
    const innerHelperName = `computeMain`;
    const innerHelper = `function ${innerHelperName}(${paramsSig}): ${pureTsType(retTy)} {\n${bodyInner}\n}`;
    helperCodes.push(innerHelper);
    const callArgs = entryParams.map(([pn]) => pn).join(", ");
    entryCode = [
      `export const entry = boundary(`,
      `  [${shapesList}],`,
      `  (${paramsSig}): { readonly main: ${pureTsType(retTy)}; readonly b: bigint; readonly s: string; readonly ok: boolean; readonly u: FuzzUnion; readonly r: PlainRec; readonly xs: List<bigint> } => {`,
      `    const ${bVar}: bigint = ${builder.genExpr("big", entryEnv, 2, true)};`,
      `    const ${sVar}: string = ${builder.genExpr("str", entryEnv, 2, true)};`,
      `    const ${flVar}: boolean = ${builder.genExpr("bool", entryEnv, 2, true)};`,
      `    const ${uVar}: FuzzUnion = ${builder.genExpr("fuzzUnion", entryEnv, 1, true)};`,
      `    const ${rVar}: PlainRec = ${builder.genExpr("plainRec", entryEnv, 1, true)};`,
      `    const ${lVar}: List<bigint> = ${builder.genExpr("listBig", entryEnv, 1, true)};`,
      `    return {`,
      `      main: ${innerHelperName}(${callArgs}),`,
      `      b: ${bVar},`,
      `      s: ${sVar},`,
      `      ok: ${flVar},`,
      `      u: ${uVar},`,
      `      r: ${rVar},`,
      `      xs: ${lVar},`,
      `    };`,
      `  },`,
      `);`,
    ].join("\n");
  } else {
    const entryBody = builder.genStmts(retTy, entryEnv, 2, "    ");
    entryCode = [
      `export const entry = boundary(`,
      `  [${shapesList}],`,
      `  (${paramsSig}): ${pureTsType(retTy)} => {`,
      entryBody,
      `  },`,
      `);`,
    ].join("\n");
  }

  const source = [PURE_PRELUDE, ...helperCodes, entryCode, ""].join("\n");

  // Generate 2..3 diverse valid random input tuples matching entry's Shapes
  const evalCount = FUZZ_EVALS_ENV ?? rng.int(2, 3);
  const evalArgSets: (readonly unknown[])[] = [];
  for (let e = 0; e < evalCount; e += 1) {
    evalArgSets.push(paramTypes.map((pt) => genRandomValue(rng, pt)));
  }

  return { modName, fileName, source, paramTypes, evalArgSets };
}

// ============================================================================
// 5. Type-Directed Effectful + Secret Non-Interference Program Generator
// ============================================================================

const EFF_COVERAGE_KEYS = [
  "unitIfNoElse",
  "unitIfElseJoin",
  "unitIfNested",
  "unitIfNarrow",
  "switchUnion",
  "switchEnumStacked",
  "switchStringDefault",
  "switchTrailingBreak",
  "effParColdReuse",
  "effParHet",
  "effBracketOk",
  "effBracketFail",
  "effBracketAcqFail",
  "effBracketNested",
  "effForEachHappy",
  "effForEachEmpty",
  "effForEachMidFail",
  "effSecretVault",
  "effSecretNI",
] as const;

type EffFeatureCoverage = Record<(typeof EFF_COVERAGE_KEYS)[number], number>;

function createEmptyEffCoverage(): EffFeatureCoverage {
  return createEmptyCoverage(EFF_COVERAGE_KEYS);
}

const EFF_PRELUDE = `import {
  Eff,
  Secret,
  Shape,
  boundary,
  type Capability,
  type Data,
  type Infer,
  type InferShape,
  type List,
  type Resource,
} from "sound-ts";

export const FuzzSecret = Secret("FuzzSecret", Shape.str);
export type FuzzSecret = Infer<typeof FuzzSecret>;

export const ColorShape = Shape.enum(["red", "green", "blue"]);
export type Color = InferShape<typeof ColorShape>;

export const FuzzUnionShape = Shape.union("kind", {
  a: Shape.record({ n: Shape.big, s: Shape.str }),
  b: Shape.record({ flag: Shape.bool }),
  c: Shape.record({}),
});
export type FuzzUnion = Data<InferShape<typeof FuzzUnionShape>>;

export const FuzzInputShape = Shape.record({
  n: Shape.big,
  s: Shape.str,
  flag: Shape.bool,
  flag2: Shape.bool,
  color: ColorShape,
  u: FuzzUnionShape,
  optStr: Shape.opt(Shape.str),
  optBig: Shape.opt(Shape.big),
  items: Shape.list(Shape.str),
  secret: Shape.secret(FuzzSecret),
});
export type FuzzInput = InferShape<typeof FuzzInputShape>;

export const FetchResShape = Shape.record({
  code: Shape.big,
  body: Shape.str,
});
export type FetchRes = InferShape<typeof FetchResShape>;

export const ResHandleShape = Shape.record({
  id: Shape.str,
  seq: Shape.big,
});
export type ResHandle = InferShape<typeof ResHandleShape>;

export type VaultReq = Data<{
  tag: string;
  secret: FuzzSecret;
}>;

export type FuzzCaps = Data<{
  log: Capability<"log", string, string>;
  fetch: Capability<"fetch", string, FetchRes>;
  vault: Capability<"vault", VaultReq, string>;
  res: Resource<"res", string, ResHandle>;
  lock: Resource<"lock", string, string>;
}>;

export const FuzzCapsShape = Shape.capRecord({
  log: Shape.cap("log", Shape.str),
  fetch: Shape.cap("fetch", FetchResShape),
  vault: Shape.cap("vault", Shape.str),
  res: Shape.res("res", ResHandleShape),
  lock: Shape.res("lock", Shape.str),
});

export type EffOut = Data<{
  tag: string;
  score: bigint;
  collected: List<string>;
}>;
`;

interface FuzzEffInput {
  readonly n: bigint;
  readonly s: string;
  readonly flag: boolean;
  readonly flag2: boolean;
  readonly color: ColorLit;
  readonly u:
    | { readonly kind: "a"; readonly n: bigint; readonly s: string }
    | { readonly kind: "b"; readonly flag: boolean }
    | { readonly kind: "c" };
  readonly optStr: string | undefined;
  readonly optBig: bigint | undefined;
  readonly items: readonly string[];
  readonly secret: unknown;
}

interface EffScenario {
  readonly label: string;
  readonly input: FuzzEffInput;
  readonly ext: Readonly<Record<string, ScriptedEffHandler>>;
  readonly res: Readonly<Record<string, ScriptedEffHandler>>;
}

interface GeneratedEffProgram {
  readonly modName: string;
  readonly fileName: string;
  readonly source: string;
  readonly usesVault: boolean;
  readonly scenarios: readonly EffScenario[];
}

class EffProgramBuilder {
  private readonly rng: SplitMix64;
  private readonly cov: EffFeatureCoverage;
  private idCounter = 0;
  public usesVault = false;

  constructor(rng: SplitMix64, cov: EffFeatureCoverage) {
    this.rng = rng;
    this.cov = cov;
  }

  fresh(prefix = "e"): string {
    const id = this.idCounter;
    this.idCounter += 1;
    return `${prefix}${id}`;
  }

  private genPublicStr(strVars: readonly string[]): string {
    if (strVars.length > 0 && this.rng.bool(0.55)) {
      return this.rng.pick(strVars);
    }
    const choices = [
      `input.s`,
      `("c:" + input.color)`,
      quoteStr(this.rng.pick(["ok", "step", "🚀", "alpha", "日本語"])),
      `(input.flag ? input.s : "alt")`,
    ];
    return this.rng.pick(choices);
  }

  private genPublicCond(): string {
    const choices = [
      `input.flag`,
      `input.flag2`,
      `(input.n > 0n)`,
      `(input.n < 0n)`,
      `(!input.flag && input.flag2)`,
      `(uVal.kind === "a" && uVal.n >= 0n)`,
      `(input.s.startsWith("🚀") || input.color === "red")`,
    ];
    return this.rng.pick(choices);
  }

  genUnitIfStep(indent: string, strVars: readonly string[]): string {
    const flavor = this.rng.int(0, 3);
    if (flavor === 0) {
      // Unit if with narrowing (no else)
      this.cov.unitIfNoElse += 1;
      this.cov.unitIfNarrow += 1;
      const lines = [
        `${indent}if (optStrVal !== undefined) {`,
        `${indent}  yield* caps.log("opt:" + optStrVal);`,
      ];
      if (this.rng.bool(0.5)) {
        this.cov.unitIfNested += 1;
        lines.push(`${indent}  if (optBigVal !== undefined && optBigVal >= 0n) {`);
        lines.push(`${indent}    yield* caps.log("pos:" + optStrVal);`);
        lines.push(`${indent}  }`);
      }
      lines.push(`${indent}}`);
      return lines.join("\n");
    }
    if (flavor === 1) {
      // Unit if/else join point (both branches fall through to continuation!)
      this.cov.unitIfElseJoin += 1;
      const fRes = this.fresh("fr");
      const lines = [
        `${indent}if (${this.genPublicCond()}) {`,
        `${indent}  const ${fRes} = yield* caps.fetch("then:" + ${this.genPublicStr(strVars)});`,
        `${indent}  yield* caps.log("ft:" + ${fRes}.body);`,
        `${indent}} else {`,
        `${indent}  yield* caps.log("else:" + ${this.genPublicStr(strVars)});`,
      ];
      if (this.rng.bool(0.5)) {
        this.usesVault = true;
        this.cov.effSecretVault += 1;
        lines.push(`${indent}  yield* caps.vault({ tag: "unit-else", secret: input.secret });`);
      }
      lines.push(`${indent}}`);
      return lines.join("\n");
    }
    if (flavor === 2) {
      // Unit if with Eff.bracket inside!
      this.cov.unitIfNoElse += 1;
      this.cov.unitIfNested += 1;
      const h = this.fresh("lk");
      return [
        `${indent}if (${this.genPublicCond()}) {`,
        `${indent}  yield* Eff.bracket(caps.lock, "u-lk", (${h}) => caps.log("lk:" + ${h}));`,
        `${indent}}`,
      ].join("\n");
    }
    // Unit if/else with union narrowing (neither branch returns!)
    this.cov.unitIfElseJoin += 1;
    return [
      `${indent}if (uVal.kind === "a") {`,
      `${indent}  yield* caps.log("ua:" + uVal.s);`,
      `${indent}} else {`,
      `${indent}  yield* caps.log("u-other:" + uVal.kind);`,
      `${indent}}`,
    ].join("\n");
  }

  genParStep(
    indent: string,
    strVars: string[],
    bigVars: string[],
  ): string {
    const flavor = this.rng.int(0, 2);
    if (flavor === 0) {
      // Cold local Eff reuse: Eff.par(job, job)!
      this.cov.effParColdReuse += 1;
      const job = this.fresh("job");
      const r = this.fresh("jr");
      const pair = this.fresh("pair");
      const out = this.fresh("parS");
      const coldArg = this.genPublicStr(strVars);
      const withBracketInCold = this.rng.bool(0.45);
      strVars.push(out);
      if (withBracketInCold) {
        const lk = this.fresh("clk");
        return [
          `${indent}const ${job} = Eff.bracket(caps.lock, "cold-lk", (${lk}) =>`,
          `${indent}  Eff.bind(caps.log("cold:" + ${lk} + ":" + ${coldArg}), (${r}) => Eff.pure("[" + ${r} + "]")),`,
          `${indent});`,
          `${indent}const ${pair} = yield* Eff.par(${job}, ${job});`,
          `${indent}const ${out} = ${pair}.left + "+" + ${pair}.right;`,
        ].join("\n");
      }
      return [
        `${indent}const ${job} = Eff.do(function* () {`,
        `${indent}  const ${r} = yield* caps.log("cold:" + ${coldArg});`,
        `${indent}  return "[" + ${r} + "]";`,
        `${indent}});`,
        `${indent}const ${pair} = yield* Eff.par(${job}, ${job});`,
        `${indent}const ${out} = ${pair}.left + "+" + ${pair}.right;`,
      ].join("\n");
    }
    if (flavor === 1) {
      // Heterogeneous Eff.par with bracket + fetch (and optional vault!)
      this.cov.effParHet += 1;
      const h = this.fresh("ph");
      const pair = this.fresh("pair");
      const outS = this.fresh("parS");
      const outB = this.fresh("parB");
      strVars.push(outS);
      bigVars.push(outB);
      const rightExpr = this.rng.bool(0.5)
        ? `caps.fetch("par:" + input.s)`
        : `Eff.do(function* () { const ${this.fresh("vl")} = yield* caps.vault({ tag: "par-v", secret: input.secret }); return { code: 1n, body: "v:" + input.color }; })`;
      if (rightExpr.includes("caps.vault")) {
        this.usesVault = true;
        this.cov.effSecretVault += 1;
      }
      return [
        `${indent}const ${pair} = yield* Eff.par(`,
        `${indent}  Eff.bracket(caps.lock, "par-lk", (${h}) => caps.log("plk:" + ${h})),`,
        `${indent}  ${rightExpr},`,
        `${indent});`,
        `${indent}const ${outS} = ${pair}.left + "|" + ${pair}.right.body;`,
        `${indent}const ${outB} = ${pair}.right.code;`,
      ].join("\n");
    }
    // Eff.par where one branch may Eff.fail while sibling holds a bracket!
    this.cov.effParHet += 1;
    const h = this.fresh("sh");
    const pair = this.fresh("pair");
    const outS = this.fresh("parS");
    strVars.push(outS);
    return [
      `${indent}const ${pair} = yield* Eff.par(`,
      `${indent}  Eff.do(function* () {`,
      `${indent}    if (input.n < (-100n)) {`,
      `${indent}      return yield* Eff.fail("par-left-fail");`,
      `${indent}    }`,
      `${indent}    return yield* caps.log("par-ok:" + input.color);`,
      `${indent}  }),`,
      `${indent}  Eff.bracket(caps.res, "par-res", (${h}) => caps.log("pres:" + ${h}.id)),`,
      `${indent});`,
      `${indent}const ${outS} = ${pair}.left + "/" + ${pair}.right;`,
    ].join("\n");
  }

  genBracketStep(
    indent: string,
    strVars: string[],
    bigVars: string[],
    allowFailBranch: boolean,
  ): string {
    const h = this.fresh("h");
    const brEff = this.fresh("brEff");
    const outVar = this.fresh("brOut");
    const fRes = this.fresh("bf");
    const lines = [
      `${indent}const ${brEff}: Eff<"log" | "fetch" | "vault" | "res" | "lock", { readonly tag: string; readonly seq: bigint }> = Eff.bracket(caps.res, "res:" + input.color, (${h}) =>`,
      `${indent}  Eff.do(function* () {`,
      `${indent}    const ${fRes} = yield* caps.fetch("in-br:" + ${h}.id);`,
    ];
    if (this.rng.bool(0.55)) {
      this.usesVault = true;
      this.cov.effSecretVault += 1;
      const vRes = this.fresh("vr");
      lines.push(
        `${indent}    const ${vRes} = yield* caps.vault({ tag: ${h}.id, secret: input.secret });`,
      );
      lines.push(`${indent}    yield* caps.log("after-v:" + ${vRes});`);
    }
    if (this.rng.bool(0.45)) {
      // Nested Eff.bracket inside Eff.bracket (tests LIFO release ordering!)
      this.cov.effBracketNested += 1;
      const innerLk = this.fresh("lk");
      lines.push(
        `${indent}    yield* Eff.bracket(caps.lock, "inner:" + ${h}.id, (${innerLk}) => caps.log("nested:" + ${innerLk}));`,
      );
    }
    if (allowFailBranch) {
      lines.push(`${indent}    if (${fRes}.code < 0n || (input.flag && input.n < 0n)) {`);
      lines.push(`${indent}      return yield* Eff.fail("bracket-abort:" + ${h}.id);`);
      lines.push(`${indent}    }`);
    }
    const ack = this.fresh("ack");
    lines.push(`${indent}    const ${ack} = yield* caps.log(${h}.id + ":" + ${fRes}.body);`);
    lines.push(`${indent}    return { tag: ${ack}, seq: ${h}.seq + ${fRes}.code };`);
    lines.push(`${indent}  }),`);
    lines.push(`${indent});`);
    lines.push(`${indent}const ${outVar} = yield* ${brEff};`);
    const tagV = this.fresh("brT");
    const seqV = this.fresh("brN");
    lines.push(`${indent}const ${tagV} = ${outVar}.tag;`);
    lines.push(`${indent}const ${seqV} = ${outVar}.seq;`);
    strVars.push(tagV);
    bigVars.push(seqV);
    return lines.join("\n");
  }

  genForEachStep(indent: string, listVars: string[]): string {
    const outVar = this.fresh("feOut");
    const item = this.fresh("it");
    const useBracketInside = this.rng.bool(0.6);
    listVars.push(outVar);
    if (useBracketInside) {
      const h = this.fresh("fh");
      return [
        `${indent}const ${outVar} = yield* Eff.forEach(input.items, (${item}) =>`,
        `${indent}  Eff.bracket(caps.res, "fe:" + ${item}, (${h}) =>`,
        `${indent}    Eff.do(function* () {`,
        `${indent}      if (${item} === "eff-fail-item") {`,
        `${indent}        return yield* Eff.fail("forEach-abort:" + ${item});`,
        `${indent}      }`,
        `${indent}      return yield* caps.log(${h}.id + ":" + ${item});`,
        `${indent}    }),`,
        `${indent}  ),`,
        `${indent});`,
      ].join("\n");
    }
    const fRes = this.fresh("fr");
    return [
      `${indent}const ${outVar} = yield* Eff.forEach(input.items, (${item}) =>`,
      `${indent}  Eff.do(function* () {`,
      `${indent}    const ${fRes} = yield* caps.fetch("item:" + ${item});`,
      `${indent}    return yield* caps.log(${fRes}.body + ":" + ${item});`,
      `${indent}  }),`,
      `${indent});`,
    ].join("\n");
  }

  genTerminatingSwitch(
    indent: string,
    strVars: readonly string[],
    bigVars: readonly string[],
    listVars: readonly string[],
  ): string {
    const listExpr = listVars.length > 0 ? this.rng.pick(listVars) : `input.items`;
    const bigExpr = bigVars.length > 0 ? `${this.rng.pick(bigVars)} + input.n` : `input.n`;
    const strExpr = this.genPublicStr(strVars);
    const kind = this.rng.int(0, 2);

    if (kind === 0) {
      // Exhaustive switch on union tag inside Eff.do + unreachable trailing break;
      this.cov.switchUnion += 1;
      this.cov.switchTrailingBreak += 1;
      const rA = this.fresh("swA");
      const rB = this.fresh("swB");
      const rC = this.fresh("swC");
      return [
        `${indent}switch (uVal.kind) {`,
        `${indent}  case "a": {`,
        `${indent}    if (uVal.n >= 0n) {`,
        `${indent}      const ${rA} = yield* caps.log("sw-a-pos:" + uVal.s);`,
        `${indent}      return { tag: ${rA}, score: ${bigExpr} + uVal.n, collected: ${listExpr} };`,
        `${indent}    } else {`,
        `${indent}      return yield* Eff.fail("sw-a-neg:" + uVal.s);`,
        `${indent}    }`,
        `${indent}  }`,
        `${indent}  break;`,
        `${indent}  case "b": {`,
        `${indent}    const ${rB} = yield* caps.log(uVal.flag ? "sw-b-t" : "sw-b-f");`,
        `${indent}    return { tag: ${rB} + ":" + ${strExpr}, score: ${bigExpr}, collected: ${listExpr} };`,
        `${indent}  }`,
        `${indent}  case "c": {`,
        `${indent}    const ${rC} = yield* caps.log("sw-c:" + ${strExpr});`,
        `${indent}    return { tag: ${rC}, score: ${bigExpr} - 1n, collected: ${listExpr} };`,
        `${indent}  }`,
        `${indent}}`,
      ].join("\n");
    }

    if (kind === 1) {
      // Exhaustive switch on Color strEnum with stacked cases + trailing break;
      this.cov.switchEnumStacked += 1;
      this.cov.switchTrailingBreak += 1;
      const shuffled = this.rng.shuffle(COLORS);
      const r1 = this.fresh("sc1");
      const r2 = this.fresh("sc2");
      const r3 = this.fresh("sc3");
      return [
        `${indent}switch (input.color) {`,
        `${indent}  case ${quoteStr(shuffled[0]!)}:`,
        `${indent}  case ${quoteStr(shuffled[1]!)}: {`,
        `${indent}    if (input.flag2) {`,
        `${indent}      const ${r1} = yield* caps.log("col-hi:" + input.color);`,
        `${indent}      return { tag: ${r1}, score: ${bigExpr} + 10n, collected: ${listExpr} };`,
        `${indent}    } else {`,
        `${indent}      const ${r2} = yield* caps.log("col-lo:" + input.color);`,
        `${indent}      return { tag: ${r2}, score: ${bigExpr} - 10n, collected: ${listExpr} };`,
        `${indent}    }`,
        `${indent}  }`,
        `${indent}  break;`,
        `${indent}  case ${quoteStr(shuffled[2]!)}: {`,
        `${indent}    const ${r3} = yield* caps.log("col-other:" + ${strExpr});`,
        `${indent}    return { tag: ${r3}, score: ${bigExpr}, collected: ${listExpr} };`,
        `${indent}  }`,
        `${indent}}`,
      ].join("\n");
    }

    // Plain string switch with default: inside Eff.do + trailing break;
    this.cov.switchStringDefault += 1;
    this.cov.switchTrailingBreak += 1;
    const r0 = this.fresh("ss0");
    const r1 = this.fresh("ss1");
    const rDef = this.fresh("ssD");
    return [
      `${indent}switch (input.s) {`,
      `${indent}  case "alpha":`,
      `${indent}  case "🚀": {`,
      `${indent}    if (input.flag) {`,
      `${indent}      const ${r0} = yield* caps.log("str-hit-t:" + input.s);`,
      `${indent}      return { tag: ${r0}, score: ${bigExpr} + 5n, collected: ${listExpr} };`,
      `${indent}    } else {`,
      `${indent}      const ${r1} = yield* caps.log("str-hit-f:" + input.s);`,
      `${indent}      return { tag: ${r1}, score: ${bigExpr}, collected: ${listExpr} };`,
      `${indent}    }`,
      `${indent}  }`,
      `${indent}  break;`,
      `${indent}  default: {`,
      `${indent}    const ${rDef} = yield* caps.log("str-def:" + ${strExpr});`,
      `${indent}    return { tag: ${rDef}, score: ${bigExpr}, collected: ${listExpr} };`,
      `${indent}  }`,
      `${indent}}`,
    ].join("\n");
  }
}

function genEffInput(
  rng: SplitMix64,
  overrides: Partial<FuzzEffInput> = {},
): FuzzEffInput {
  const uChoice = rng.int(0, 2);
  const u: FuzzEffInput["u"] =
    uChoice === 0
      ? { kind: "a", n: rng.pick([0n, 3n, -2n, 10n]), s: rng.pick(["alpha", "🚀", "ok"]) }
      : uChoice === 1
        ? { kind: "b", flag: rng.bool() }
        : { kind: "c" };
  return {
    n: overrides.n ?? rng.pick([-3n, 0n, 1n, 7n, 42n]),
    s: overrides.s ?? rng.pick(["alpha", "beta", "🚀", "日本語", ""]),
    flag: overrides.flag ?? rng.bool(),
    flag2: overrides.flag2 ?? rng.bool(),
    color: overrides.color ?? rng.pick(COLORS),
    u: overrides.u ?? u,
    optStr: "optStr" in overrides ? overrides.optStr : rng.bool(0.6) ? rng.pick(["warn", "🚀hi", "note"]) : undefined,
    optBig: "optBig" in overrides ? overrides.optBig : rng.bool(0.6) ? rng.pick([-1n, 0n, 5n]) : undefined,
    items: overrides.items ?? rng.pick([["i0", "i1", "i2"], ["i0", "mid", "i2"], ["x"], []] as const),
    secret: overrides.secret ?? "secret-A",
  };
}

function makeScriptedHandlers(
  rng: SplitMix64,
  mode: "happy" | "midFail" | "acqFail" | "capFail" | "bracketFail",
  index: number,
): {
  readonly ext: Readonly<Record<string, ScriptedEffHandler>>;
  readonly res: Readonly<Record<string, ScriptedEffHandler>>;
} {
  const baseLog: ScriptedEffHandler = {
    cases: [
      { arg: "u-lk", response: { kind: "ok", value: "ack-ulk" } },
      { arg: "h-i0:i0", response: { kind: "ok", value: "logged-i0" } },
      { arg: "h-mid:mid", response: mode === "midFail" ? { kind: "err", reason: "log-mid-boom" } : { kind: "ok", value: "logged-mid" } },
      { arg: "h-i2:i2", response: { kind: "ok", value: "logged-i2" } },
      { arg: "fb-mid:mid", response: mode === "midFail" ? { kind: "err", reason: "log-mid-boom" } : { kind: "ok", value: "logged-fb-mid" } },
      { arg: "sw-c:alpha", response: { kind: "ok", value: "ack-swc" } },
    ],
    default:
      mode === "capFail" && rng.bool(0.45)
        ? { kind: "err", reason: `log-fail-${index}` }
        : { kind: "ok", value: `log-ok-${index}` },
  };

  const baseFetch: ScriptedEffHandler = {
    cases: [
      { arg: "item:i0", response: { kind: "ok", value: { code: 200n, body: "fb-i0" } } },
      {
        arg: "item:mid",
        response:
          mode === "midFail"
            ? { kind: "err", reason: "fetch-mid-boom" }
            : { kind: "ok", value: { code: 200n, body: "fb-mid" } },
      },
      { arg: "item:i2", response: { kind: "ok", value: { code: 200n, body: "fb-i2" } } },
    ],
    default:
      mode === "bracketFail"
        ? { kind: "ok", value: { code: -1n, body: "neg-code" } }
        : mode === "capFail" && rng.bool(0.5)
          ? { kind: "err", reason: `fetch-fail-${index}` }
          : { kind: "ok", value: { code: 200n, body: `body-${index}` } },
  };

  // Vault handler NEVER branches on secret (preserves Secret Non-Interference!)
  const baseVault: ScriptedEffHandler =
    mode === "capFail" && rng.bool(0.25)
      ? { kind: "err", reason: `vault-fail-${index}` }
      : { kind: "ok", value: `vault-ok-${index}` };

  const baseRes: ScriptedEffHandler =
    mode === "acqFail"
      ? { kind: "err", reason: `res-acq-fail-${index}` }
      : {
          cases: [
            { arg: "fe:i0", response: { kind: "ok", value: { id: "h-i0", seq: 1n } } },
            { arg: "fe:mid", response: { kind: "ok", value: { id: "h-mid", seq: 2n } } },
            { arg: "fe:i2", response: { kind: "ok", value: { id: "h-i2", seq: 3n } } },
          ],
          default: { kind: "ok", value: { id: `h-def-${index}`, seq: BigInt(index + 1) } },
        };

  const baseLock: ScriptedEffHandler =
    mode === "acqFail" && rng.bool(0.5)
      ? { kind: "err", reason: `lock-acq-fail-${index}` }
      : { kind: "ok", value: `lk-${index}` };

  return {
    ext: { log: baseLog, fetch: baseFetch, vault: baseVault },
    res: { res: baseRes, lock: baseLock },
  };
}

function generateEffProgram(
  rng: SplitMix64,
  index: number,
  cov: EffFeatureCoverage,
): GeneratedEffProgram {
  const builder = new EffProgramBuilder(rng, cov);
  const modName = `fuzz_eff_${index}`;
  const fileName = `${modName}.sound.ts`;

  const strVars: string[] = [];
  const bigVars: string[] = [];
  const listVars: string[] = [];
  const steps: string[] = [];

  // Always compose a rich random pipeline of 3..5 effectful stages
  const stagePool = rng.shuffle(["unitIf", "par", "bracket", "forEach", "vault"] as const);
  const stageCount = rng.int(3, 5);
  const chosenStages = stagePool.slice(0, stageCount);
  // Guarantee coverage rotation by index
  const forcedStage = (["unitIf", "par", "bracket", "forEach", "vault"] as const)[index % 5]!;
  if (!chosenStages.includes(forcedStage)) {
    chosenStages[0] = forcedStage;
  }

  for (const st of chosenStages) {
    if (st === "unitIf") {
      steps.push(builder.genUnitIfStep("      ", strVars));
    } else if (st === "par") {
      steps.push(builder.genParStep("      ", strVars, bigVars));
    } else if (st === "bracket") {
      steps.push(builder.genBracketStep("      ", strVars, bigVars, true));
    } else if (st === "forEach") {
      steps.push(builder.genForEachStep("      ", listVars));
    } else if (st === "vault") {
      builder.usesVault = true;
      cov.effSecretVault += 1;
      const vOut = builder.fresh("vAck");
      steps.push(
        `      const ${vOut} = yield* caps.vault({ tag: "top:" + input.color, secret: input.secret });`,
      );
      strVars.push(vOut);
    }
  }

  // Terminating switch inside Eff.do (with trailing break;) OR direct return
  const useSwitchEnd = rng.bool(0.8);
  if (useSwitchEnd) {
    steps.push(builder.genTerminatingSwitch("      ", strVars, bigVars, listVars));
  } else {
    const fin = builder.fresh("fin");
    const listExpr = listVars.length > 0 ? rng.pick(listVars) : `input.items`;
    const bigExpr = bigVars.length > 0 ? `${rng.pick(bigVars)} + input.n` : `input.n`;
    steps.push(`      const ${fin} = yield* caps.log("end:" + input.color);`);
    steps.push(`      return { tag: ${fin}, score: ${bigExpr}, collected: ${listExpr} };`);
  }

  const runEntryCode = [
    `export const runEntry = boundary(`,
    `  [FuzzInputShape, FuzzCapsShape],`,
    `  (input: FuzzInput, caps: FuzzCaps): Eff<"log" | "fetch" | "vault" | "res" | "lock", EffOut> =>`,
    `    Eff.do(function* () {`,
    `      const uVal = input.u;`,
    `      const optStrVal = input.optStr;`,
    `      const optBigVal = input.optBig;`,
    ...steps,
    `    }),`,
    `);`,
  ].join("\n");

  const source = `${EFF_PRELUDE}\n${runEntryCode}\n`;

  // Construct 2 diverse scenarios per effectful program:
  // Scenario 0: happy path (or empty list rotation)
  // Scenario 1: adversarial failure mode (middle forEach failure / bracket Eff.fail / acquire failure / cap failure)
  const happyItems = index % 4 === 0 ? ([] as const) : (["i0", "i1", "i2"] as const);
  const happyInput = genEffInput(rng, {
    n: 5n,
    flag: false,
    u: { kind: "a", n: 4n, s: "alpha" },
    items: happyItems,
    secret: `secret-A-${index}`,
  });
  const happyHandlers = makeScriptedHandlers(rng, "happy", index);

  const advModes = ["midFail", "bracketFail", "acqFail", "capFail"] as const;
  const advMode = advModes[index % advModes.length]!;
  const advInput = genEffInput(rng, {
    n: advMode === "bracketFail" ? -5n : 2n,
    flag: advMode === "bracketFail" ? true : rng.bool(),
    items:
      advMode === "midFail"
        ? rng.bool(0.5)
          ? ["i0", "mid", "i2"]
          : ["i0", "eff-fail-item", "i2"]
        : ["i0", "i1"],
    secret: `secret-A-${index}`,
  });
  const advHandlers = makeScriptedHandlers(rng, advMode, index);

  const scenarios: EffScenario[] = [
    { label: "happy", input: happyInput, ext: happyHandlers.ext, res: happyHandlers.res },
    { label: advMode, input: advInput, ext: advHandlers.ext, res: advHandlers.res },
  ];

  return { modName, fileName, source, usesVault: builder.usesVault, scenarios };
}

// ============================================================================
// 6. V8 Scripted Capability Dispatcher & Bracket Balance Invariant Checker
// ============================================================================

const V8_FETCH_RES_SHAPE = Shape.record({ code: Shape.big, body: Shape.str });
const V8_RES_HANDLE_SHAPE = Shape.record({ id: Shape.str, seq: Shape.big });

function buildV8Caps(
  ext: Readonly<Record<string, ScriptedEffHandler>>,
  res: Readonly<Record<string, ScriptedEffHandler>>,
): Record<string, unknown> {
  const logH = ext["log"]!;
  const fetchH = ext["fetch"]!;
  const vaultH = ext["vault"]!;
  const resH = res["res"]!;
  const lockH = res["lock"]!;
  return {
    log: Eff.capability("log", Shape.str, (arg: string) => dispatchScripted(logH, arg) as string),
    fetch: Eff.capability(
      "fetch",
      V8_FETCH_RES_SHAPE,
      (arg: string) => dispatchScripted(fetchH, arg) as { readonly code: bigint; readonly body: string },
    ),
    vault: Eff.capability("vault", Shape.str, (arg: unknown) => dispatchScripted(vaultH, arg) as string),
    res: Eff.resource(
      "res",
      V8_RES_HANDLE_SHAPE,
      (arg: string) => dispatchScripted(resH, arg) as { readonly id: string; readonly seq: bigint },
      () => {},
    ),
    lock: Eff.resource(
      "lock",
      Shape.str,
      (arg: string) => dispatchScripted(lockH, arg) as string,
      () => {},
    ),
  };
}

function assertBracketBalance(
  trace: readonly (KernelEffTraceEvent | EffTraceEvent)[],
  contextMsg: string,
): { readonly acquires: number; readonly releases: number } {
  const stack: { readonly resource: string; readonly handle: unknown }[] = [];
  let acquires = 0;
  let releases = 0;
  for (const ev of trace) {
    if (ev.kind === "acquire") {
      acquires += 1;
      stack.push({ resource: ev.resource, handle: ev.handle });
    } else if (ev.kind === "release") {
      releases += 1;
      const top = stack.pop();
      assert.ok(
        top !== undefined,
        `${contextMsg}: unmatched release event ${formatValue(ev)}`,
      );
      assert.equal(
        ev.resource,
        top.resource,
        `${contextMsg}: release resource mismatch (got ${ev.resource}, expected ${top.resource})`,
      );
      assert.deepStrictEqual(
        ev.handle,
        top.handle,
        `${contextMsg}: release handle mismatch`,
      );
    }
  }
  assert.equal(
    stack.length,
    0,
    `${contextMsg}: leaked un-released resource handle(s): ${formatValue(stack)}`,
  );
  return { acquires, releases };
}

function publicTraceOnly<T extends { readonly kind: string; readonly name?: string }>(
  trace: readonly T[],
): readonly T[] {
  return trace.filter((ev) => ev.kind !== "ext" || ev.name !== "vault");
}

// ============================================================================
// 7. Test Suite: Pure + Effectful + Secret Non-Interference Differential Fuzzer
// ============================================================================

describe(`Program-Level Differential Fuzzer (Lean ≡ Node V8, seed=${FUZZ_SEED}, pure=${FUZZ_PURE_COUNT}, eff=${FUZZ_EFF_COUNT})`, () => {
  let tmpDir = "";

  before(() => {
    tmpDir = makeV8SoundTempDir("sound-ts-fuzz-");
  });

  after(() => {
    if (tmpDir !== "" && fs.existsSync(tmpDir)) {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  it(`fuzzes ${FUZZ_PURE_COUNT} randomly generated pure SoundTS programs (Lean ≡ V8 bit-for-bit parity)`, async (t) => {
    const masterRng = new SplitMix64(FUZZ_SEED);
    const cov = createEmptyPureCoverage();
    let totalEvals = 0;

    for (let i = 0; i < FUZZ_PURE_COUNT; i += 1) {
      const progRng = masterRng.fork(0x5055_5245n, i);
      const prog = generatePureProgram(progRng, i, cov);

      // 1. Verify Node 26 stripTypeScriptTypes succeeds (erasableSyntaxOnly)
      let stripped: string;
      try {
        stripped = stripTypeScriptTypes(prog.source, { mode: "strip" });
      } catch (err) {
        assert.fail(
          formatReproBanner({
            kind: "pure",
            index: i,
            seed: FUZZ_SEED,
            phase: "stripTypeScriptTypes",
            detail: String(err),
            source: prog.source,
          }),
        );
      }
      assert.ok(stripped.length > 0);

      // 2. Verify Lean kernel check succeeds (ok === true)
      const snap = snapshotSources({ [prog.fileName]: prog.source });
      const check = runKernelCheck(snap);
      if (!check.ok) {
        assert.fail(
          formatReproBanner({
            kind: "pure",
            index: i,
            seed: FUZZ_SEED,
            phase: "runKernelCheck",
            detail: JSON.stringify(check.diagnostics ?? check.error, null, 2),
            source: prog.source,
          }),
        );
      }

      // 3. Dynamically import into Node 26 V8 from os.tmpdir()
      const tmpFile = path.join(tmpDir, prog.fileName);
      fs.writeFileSync(tmpFile, prog.source, "utf8");
      const v8Mod = (await import(pathToFileURL(tmpFile).href)) as {
        readonly entry: (...args: readonly unknown[]) => unknown;
      };

      // 4. Evaluate 2..3 random valid input tuples on BOTH Lean and V8 and assert bit-for-bit equality
      for (const args of prog.evalArgSets) {
        totalEvals += 1;
        const lean = runKernelEval(snap, prog.modName, "entry", args);
        if (!lean.ok) {
          assert.fail(
            formatReproBanner({
              kind: "pure",
              index: i,
              seed: FUZZ_SEED,
              phase: "runKernelEval",
              args,
              detail: JSON.stringify(lean.diagnostics ?? lean.error, null, 2),
              source: prog.source,
            }),
          );
        }

        let v8Val: unknown;
        try {
          v8Val = v8Mod.entry(...args);
        } catch (err) {
          assert.fail(
            formatReproBanner({
              kind: "pure",
              index: i,
              seed: FUZZ_SEED,
              phase: "V8 entry(...args) threw",
              args,
              detail: `Lean returned: ${formatValue(lean.value)}\nV8 threw: ${String(err)}`,
              source: prog.source,
            }),
          );
        }

        if (!isDeepStrictEqual(v8Val, lean.value)) {
          assert.fail(
            formatReproBanner({
              kind: "pure",
              index: i,
              seed: FUZZ_SEED,
              phase: "Lean ≠ V8 value divergence",
              args,
              detail: `Lean value:\n  ${formatValue(lean.value)}\nV8 value:\n  ${formatValue(v8Val)}`,
              source: prog.source,
            }),
          );
        }
      }
    }

    assert.ok(totalEvals >= FUZZ_PURE_COUNT * 2, `Expected >= ${FUZZ_PURE_COUNT * 2} pure evals, got ${totalEvals}`);

    // When running at default scale (>= 20 programs), verify EVERY required Frontend feature was exercised!
    if (FUZZ_PURE_COUNT >= 20) {
      for (const [feature, count] of Object.entries(cov)) {
        assert.ok(
          count > 0,
          `Pure fuzzer missed required feature '${feature}' (count=0 across ${FUZZ_PURE_COUNT} programs)`,
        );
      }
    }
    t.diagnostic(
      `pure: ${FUZZ_PURE_COUNT} programs, ${totalEvals} Lean≡V8 evals, ${Object.keys(cov).length} features covered (seed=${FUZZ_SEED})`,
    );
  });

  it(`fuzzes ${FUZZ_EFF_COUNT} randomly generated effectful SoundTS programs (Lean ≡ V8 outcome+trace parity + Secret Non-Interference)`, async (t) => {
    const masterRng = new SplitMix64(FUZZ_SEED);
    const cov = createEmptyEffCoverage();
    let totalRuns = 0;

    for (let i = 0; i < FUZZ_EFF_COUNT; i += 1) {
      const progRng = masterRng.fork(0x4546_4653n, i);
      const prog = generateEffProgram(progRng, i, cov);

      // 1. Verify Node 26 stripTypeScriptTypes succeeds
      let stripped: string;
      try {
        stripped = stripTypeScriptTypes(prog.source, { mode: "strip" });
      } catch (err) {
        assert.fail(
          formatReproBanner({
            kind: "eff",
            index: i,
            seed: FUZZ_SEED,
            phase: "stripTypeScriptTypes",
            detail: String(err),
            source: prog.source,
          }),
        );
      }
      assert.ok(stripped.length > 0);

      // 2. Verify Lean kernel check succeeds AND effect manifest is PROVED [P] + isBoundary === true
      const snap = snapshotSources({ [prog.fileName]: prog.source });
      const check = runKernelCheck(snap);
      if (!check.ok) {
        assert.fail(
          formatReproBanner({
            kind: "eff",
            index: i,
            seed: FUZZ_SEED,
            phase: "runKernelCheck",
            detail: JSON.stringify(check.diagnostics ?? check.error, null, 2),
            source: prog.source,
          }),
        );
      }
      const modMan = check.modules.find((m) => m.modName === prog.modName);
      assert.ok(modMan !== undefined, `Missing module manifest for ${prog.modName}`);
      const effMan = modMan.effects.find((e) => e.fnName === "runEntry");
      assert.ok(effMan !== undefined, `Missing effect manifest for runEntry in ${prog.modName}`);
      assert.equal(effMan.stratum, "[P]", `Expected stratum [P] for ${prog.modName}.runEntry`);
      assert.equal(effMan.isBoundary, true, `Expected isBoundary=true for ${prog.modName}.runEntry`);
      if (prog.usesVault) {
        assert.ok(
          effMan.secretCaps.includes("vault"),
          `Expected 'vault' in secretCaps for ${prog.modName}: ${JSON.stringify(effMan)}`,
        );
        assert.ok(
          !effMan.obsCaps.includes("vault"),
          `Secret cap 'vault' must NOT appear in obsCaps for ${prog.modName}: ${JSON.stringify(effMan)}`,
        );
      }

      // 3. Dynamically import into Node 26 V8 from os.tmpdir()
      const tmpFile = path.join(tmpDir, prog.fileName);
      fs.writeFileSync(tmpFile, prog.source, "utf8");
      const v8Mod = (await import(pathToFileURL(tmpFile).href)) as {
        readonly FuzzSecret: { readonly conceal: (s: string) => unknown };
        readonly runEntry: (input: FuzzEffInput, caps: Record<string, unknown>) => ReturnType<typeof Eff.pure>;
      };

      // 4. Run each scripted scenario on BOTH Lean and V8, checking outcome + exact trace + bracket balance
      for (const sc of prog.scenarios) {
        totalRuns += 1;
        const inputWithSecret: FuzzEffInput = {
          ...sc.input,
          secret: v8Mod.FuzzSecret.conceal(String(sc.input.secret)),
        };

        const lean = runKernelEff(
          snap,
          prog.modName,
          "runEntry",
          [inputWithSecret],
          sc.ext,
          sc.res,
        );
        if (!lean.ok) {
          assert.fail(
            formatReproBanner({
              kind: "eff",
              index: i,
              seed: FUZZ_SEED,
              phase: `runKernelEff (${sc.label})`,
              args: [inputWithSecret],
              detail: JSON.stringify(lean.diagnostics ?? lean.error, null, 2),
              source: prog.source,
            }),
          );
        }

        let v8: { readonly outcome: EffRunResult<unknown>; readonly trace: readonly EffTraceEvent[] };
        try {
          v8 = await Eff.runTraced(v8Mod.runEntry(inputWithSecret, buildV8Caps(sc.ext, sc.res)));
        } catch (err) {
          assert.fail(
            formatReproBanner({
              kind: "eff",
              index: i,
              seed: FUZZ_SEED,
              phase: `V8 Eff.runTraced threw (${sc.label})`,
              args: [inputWithSecret],
              detail: `Lean outcome=${formatValue(lean.outcome)}\nV8 threw: ${String(err)}`,
              source: prog.source,
            }),
          );
        }

        if (!isDeepStrictEqual(v8.outcome, lean.outcome)) {
          assert.fail(
            formatReproBanner({
              kind: "eff",
              index: i,
              seed: FUZZ_SEED,
              phase: `Lean ≠ V8 outcome divergence (${sc.label})`,
              args: [inputWithSecret],
              detail: `Lean outcome:\n  ${formatValue(lean.outcome)}\nV8 outcome:\n  ${formatValue(v8.outcome)}\nLean trace:\n  ${formatValue(lean.trace)}\nV8 trace:\n  ${formatValue(v8.trace)}`,
              source: prog.source,
            }),
          );
        }

        if (!isDeepStrictEqual(v8.trace, lean.trace)) {
          assert.fail(
            formatReproBanner({
              kind: "eff",
              index: i,
              seed: FUZZ_SEED,
              phase: `Lean ≠ V8 trace divergence (${sc.label})`,
              args: [inputWithSecret],
              detail: `Outcome:\n  ${formatValue(lean.outcome)}\nLean trace:\n  ${formatValue(lean.trace)}\nV8 trace:\n  ${formatValue(v8.trace)}`,
              source: prog.source,
            }),
          );
        }

        const bal = assertBracketBalance(lean.trace, `${prog.modName}/${sc.label}`);

        // Record observed runtime coverage on real executions
        if (sc.label === "happy") {
          if (sc.input.items.length === 0) cov.effForEachEmpty += 1;
          else if (lean.outcome.kind === "ok") cov.effForEachHappy += 1;
          if (bal.acquires > 0 && lean.outcome.kind === "ok") cov.effBracketOk += 1;
        } else if (sc.label === "midFail" && lean.outcome.kind === "err") {
          cov.effForEachMidFail += 1;
        } else if (sc.label === "bracketFail" && lean.outcome.kind === "err" && bal.releases > 0) {
          cov.effBracketFail += 1;
        } else if (sc.label === "acqFail" && lean.outcome.kind === "err") {
          cov.effBracketAcqFail += 1;
        }

        // 5. Automated Secret Non-Interference Differential Check on Scenario 0 (happy)
        if (sc.label === "happy") {
          totalRuns += 1;
          cov.effSecretNI += 1;
          const inputSecretB: FuzzEffInput = {
            ...sc.input,
            secret: v8Mod.FuzzSecret.conceal(`secret-B-ALT-${i}`),
          };
          const leanB = runKernelEff(
            snap,
            prog.modName,
            "runEntry",
            [inputSecretB],
            sc.ext,
            sc.res,
          );
          if (!leanB.ok) {
            assert.fail(
              formatReproBanner({
                kind: "eff",
                index: i,
                seed: FUZZ_SEED,
                phase: "runKernelEff (Secret NI run B)",
                args: [inputSecretB],
                detail: JSON.stringify(leanB.diagnostics ?? leanB.error, null, 2),
                source: prog.source,
              }),
            );
          }
          const v8B = await Eff.runTraced(
            v8Mod.runEntry(inputSecretB, buildV8Caps(sc.ext, sc.res)),
          );

          // First verify Lean ≡ V8 on run B itself (including full trace)
          assert.deepStrictEqual(v8B.outcome, leanB.outcome);
          assert.deepStrictEqual(v8B.trace, leanB.trace);

          // Now verify Secret Non-Interference: Run A vs Run B have 100% IDENTICAL outcomes & public traces!
          if (!isDeepStrictEqual(lean.outcome, leanB.outcome)) {
            assert.fail(
              formatReproBanner({
                kind: "eff",
                index: i,
                seed: FUZZ_SEED,
                phase: "SECRET NON-INTERFERENCE VIOLATION (Lean outcome)",
                detail: `Secret A outcome: ${formatValue(lean.outcome)}\nSecret B outcome: ${formatValue(leanB.outcome)}`,
                source: prog.source,
              }),
            );
          }
          if (!isDeepStrictEqual(v8.outcome, v8B.outcome)) {
            assert.fail(
              formatReproBanner({
                kind: "eff",
                index: i,
                seed: FUZZ_SEED,
                phase: "SECRET NON-INTERFERENCE VIOLATION (V8 outcome)",
                detail: `Secret A outcome: ${formatValue(v8.outcome)}\nSecret B outcome: ${formatValue(v8B.outcome)}`,
                source: prog.source,
              }),
            );
          }
          const pubLeanA = publicTraceOnly(lean.trace);
          const pubLeanB = publicTraceOnly(leanB.trace);
          const pubV8A = publicTraceOnly(v8.trace);
          const pubV8B = publicTraceOnly(v8B.trace);
          if (!isDeepStrictEqual(pubLeanA, pubLeanB)) {
            assert.fail(
              formatReproBanner({
                kind: "eff",
                index: i,
                seed: FUZZ_SEED,
                phase: "SECRET NON-INTERFERENCE VIOLATION (Lean public trace)",
                detail: `Public trace A:\n  ${formatValue(pubLeanA)}\nPublic trace B:\n  ${formatValue(pubLeanB)}`,
                source: prog.source,
              }),
            );
          }
          assert.deepStrictEqual(pubV8A, pubV8B);
          assert.deepStrictEqual(pubV8A, pubLeanA);
        }
      }
    }

    assert.equal(totalRuns, FUZZ_EFF_COUNT * 3);

    // When running at default scale (>= 15 programs), verify EVERY required effectful feature was exercised!
    if (FUZZ_EFF_COUNT >= 15) {
      for (const [feature, count] of Object.entries(cov)) {
        assert.ok(
          count > 0,
          `Effectful fuzzer missed required feature '${feature}' (count=0 across ${FUZZ_EFF_COUNT} programs)`,
        );
      }
    }
    t.diagnostic(
      `eff: ${FUZZ_EFF_COUNT} programs, ${totalRuns} Lean≡V8 runs (${cov.effSecretNI} Secret NI pairs), ${Object.keys(cov).length} features covered (seed=${FUZZ_SEED})`,
    );
  });

  // ==========================================================================
  // 8. Verdict Fuzzing: Every PROVED [P] Obligation Holds 100% in V8, and
  //    Intentionally Broken Contracts Are NEVER Laundered to PROVED [P]
  // ==========================================================================
  it(`verdict-fuzzes ${FUZZ_VERDICT_COUNT} randomly generated contracted programs (every PROVED [P] holds 100% in V8; broken mutants never PROVED [P])`, async (t) => {
    const masterRng = new SplitMix64(FUZZ_SEED);
    const verdictCov: Record<string, number> = {
      linArithBranch: 0,
      callRequiresChain: 0,
      finiteEnumSwitch: 0,
      unionOptNarrow: 0,
      strEqBrand: 0,
      effLocalRow: 0,
    };
    const families = Object.keys(verdictCov);
    let totalProvedObls = 0;
    let totalV8PostChecks = 0;
    let totalBuggyCaught = 0;

    const loadV8 = async (fileName: string, source: string): Promise<Record<string, unknown>> => {
      const stripped = stripTypeScriptTypes(source, { mode: "strip" });
      const jsPath = path.join(tmpDir, fileName.replace(/\.ts$/, ".mjs"));
      fs.writeFileSync(jsPath, stripped, "utf8");
      return (await import(pathToFileURL(jsPath).href)) as Record<string, unknown>;
    };

    for (let i = 0; i < FUZZ_VERDICT_COUNT; i += 1) {
      const rng = masterRng.fork(0x5645_5244n, i);
      const family = families[i % families.length]!;
      verdictCov[family] = (verdictCov[family] ?? 0) + 1;
      const modName = `fuzz_verdict_${i}`;
      const fileName = `${modName}.sound.ts`;

      if (family === "linArithBranch") {
        const lo = BigInt(rng.int(-20, 10));
        const hi = lo + BigInt(rng.int(5, 40));
        const delta = BigInt(rng.int(1, 8));
        const src = `import type { Refined } from "sound-ts";
export const req = (x: bigint, y: bigint): boolean => x >= ${lo}n && x <= ${hi}n && y >= 0n && y <= ${delta}n;
export const ens = (x: bigint, y: bigint, res: bigint): boolean => res >= ${lo}n && res <= ${hi + delta}n && res >= x;
export const entry: Refined<(x: bigint, y: bigint) => bigint, typeof ens, typeof req> = (x, y) => {
  if (x + y <= ${hi}n) {
    return x + y;
  }
  return ${hi}n;
};
`;
        const check = runKernelCheck(snapshotSources({ [fileName]: src }));
        assert.equal(
          check.ok,
          true,
          formatReproBanner({ kind: "verdict", index: i, seed: FUZZ_SEED, phase: "check linArithBranch", detail: JSON.stringify(check), source: src }),
        );
        const proved = check.modules[0]!.obligations.filter((o) => o.verdict === "PROVED" && o.stratum === "[P]");
        assert.ok(proved.length >= 1, `expected PROVED [P] for ${modName}`);
        totalProvedObls += proved.length;

        const mod = await loadV8(fileName, src);
        const fn = mod["entry"] as (x: bigint, y: bigint) => bigint;
        const ens = mod["ens"] as (x: bigint, y: bigint, r: bigint) => boolean;
        const req = mod["req"] as (x: bigint, y: bigint) => boolean;
        for (let k = 0; k < 25; k += 1) {
          const x = k === 0 ? lo : k === 1 ? hi : BigInt(rng.int(Number(lo), Number(hi)));
          const y = k === 0 ? 0n : k === 1 ? delta : BigInt(rng.int(0, Number(delta)));
          assert.equal(req(x, y), true);
          const res = fn(x, y);
          assert.equal(
            ens(x, y, res),
            true,
            formatReproBanner({ kind: "verdict", index: i, seed: FUZZ_SEED, phase: "V8 ens check", args: [x, y, res], detail: "PROVED [P] postcondition failed in V8!", source: src }),
          );
          totalV8PostChecks += 1;
        }

        // Buggy mutant: return x - 1n violates res >= x -> MUST NEVER be PROVED [P]
        const buggySrc = src.replace("return x + y;", "return x - 1n;");
        const buggyCheck = runKernelCheck(snapshotSources({ [`${modName}_bug.sound.ts`]: buggySrc }));
        assert.equal(buggyCheck.ok, false, `buggy linArithBranch #${i} must be rejected`);
        assert.ok((buggyCheck.refuted?.length ?? 0) > 0, `buggy linArithBranch #${i} must have REFUTED witness`);
        totalBuggyCaught += 1;
      } else if (family === "callRequiresChain") {
        const minV = BigInt(rng.int(1, 15));
        const addK = BigInt(rng.int(1, 10));
        const src = `import type { Refined } from "sound-ts";
export const helperReq = (n: bigint): boolean => n >= ${minV}n;
export const helperEns = (n: bigint, res: bigint): boolean => res >= n + ${addK}n;
export const helper: Refined<(n: bigint) => bigint, typeof helperEns, typeof helperReq> = (n) => n + ${addK}n;

export const callerReq = (a: bigint, b: bigint): boolean => a >= 0n && b >= 0n;
export const callerEns = (a: bigint, b: bigint, res: bigint): boolean => res >= ${minV + addK}n && res >= a + ${addK}n;
export const entry: Refined<(a: bigint, b: bigint) => bigint, typeof callerEns, typeof callerReq> = (a, b) => {
  if (a >= ${minV}n && b >= 0n) {
    return helper(a);
  }
  return helper(${minV}n + a);
};
`;
        const check = runKernelCheck(snapshotSources({ [fileName]: src }));
        assert.equal(
          check.ok,
          true,
          formatReproBanner({ kind: "verdict", index: i, seed: FUZZ_SEED, phase: "check callRequiresChain", detail: JSON.stringify(check), source: src }),
        );
        const obls = check.modules[0]!.obligations;
        assert.ok(
          obls.length >= 3 && obls.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"),
          `expected all callRequires + ensures PROVED [P], got ${JSON.stringify(obls)}`,
        );
        totalProvedObls += obls.length;

        const mod = await loadV8(fileName, src);
        const fn = mod["entry"] as (a: bigint, b: bigint) => bigint;
        const ens = mod["callerEns"] as (a: bigint, b: bigint, r: bigint) => boolean;
        for (let k = 0; k < 25; k += 1) {
          const a = k === 0 ? 0n : k === 1 ? minV : BigInt(rng.int(0, 60));
          const b = BigInt(rng.int(0, 20));
          const res = fn(a, b);
          assert.equal(ens(a, b, res), true);
          totalV8PostChecks += 1;
        }

        // Buggy mutant: caller passes a directly without minV guard -> callRequires REFUTED
        const buggySrc = src.replace(`return helper(${minV}n + a);`, "return helper(a);");
        const buggyCheck = runKernelCheck(snapshotSources({ [`${modName}_bug.sound.ts`]: buggySrc }));
        assert.equal(buggyCheck.ok, false, `buggy callRequiresChain #${i} must be rejected`);
        assert.ok((buggyCheck.refuted?.length ?? 0) > 0);
        totalBuggyCaught += 1;
      } else if (family === "finiteEnumSwitch") {
        const bonus = BigInt(rng.int(1, 5));
        const src = `import type { Refined } from "sound-ts";
export type Mode = "idle" | "active" | "done";
export const ens = (m: Mode, urgent: boolean, res: bigint): boolean =>
  m === "done" ? res === 0n : res >= 1n && res <= ${10n + bonus}n;
export const entry: Refined<(m: Mode, urgent: boolean) => bigint, typeof ens> = (m, urgent) => {
  switch (m) {
    case "done":
      return 0n;
    case "idle":
    case "active":
      return urgent ? ${5n + bonus}n : 1n;
  }
};
`;
        const check = runKernelCheck(snapshotSources({ [fileName]: src }));
        assert.equal(
          check.ok,
          true,
          formatReproBanner({ kind: "verdict", index: i, seed: FUZZ_SEED, phase: "check finiteEnumSwitch", detail: JSON.stringify(check), source: src }),
        );
        const proved = check.modules[0]!.obligations.filter((o) => o.verdict === "PROVED" && o.stratum === "[P]");
        assert.ok(proved.length >= 1);
        totalProvedObls += proved.length;

        const mod = await loadV8(fileName, src);
        const fn = mod["entry"] as (m: string, u: boolean) => bigint;
        const ens = mod["ens"] as (m: string, u: boolean, r: bigint) => boolean;
        for (const m of ["idle", "active", "done"]) {
          for (const u of [false, true]) {
            assert.equal(ens(m, u, fn(m, u)), true);
            totalV8PostChecks += 1;
          }
        }

        const buggySrc = src.replace("return 0n;", "return 1n;");
        const buggyCheck = runKernelCheck(snapshotSources({ [`${modName}_bug.sound.ts`]: buggySrc }));
        assert.equal(buggyCheck.ok, false);
        assert.ok((buggyCheck.refuted?.length ?? 0) > 0);
        totalBuggyCaught += 1;
      } else if (family === "unionOptNarrow") {
        const cap = BigInt(rng.int(10, 50));
        const src = `import type { Data, Refined } from "sound-ts";
export type Item = Data<{ readonly tag: "ok"; readonly v: bigint } | { readonly tag: "none" }>;
export type State = Data<{ readonly count: bigint; readonly label: string }>;
export const req = (st: State, item: Item, opt: bigint | undefined): boolean =>
  st.count >= 0n && st.count <= ${cap}n;
export const ens = (st: State, item: Item, opt: bigint | undefined, res: State): boolean =>
  res.count >= 0n && res.count >= st.count;
export const entry: Refined<(st: State, item: Item, opt: bigint | undefined) => State, typeof ens, typeof req> = (st, item, opt) => {
  if (item.tag === "ok" && opt !== undefined && item.v >= 0n && opt >= 0n) {
    return { ...st, count: st.count + item.v + opt };
  }
  return { ...st, count: st.count };
};
`;
        const check = runKernelCheck(snapshotSources({ [fileName]: src }));
        assert.equal(
          check.ok,
          true,
          formatReproBanner({ kind: "verdict", index: i, seed: FUZZ_SEED, phase: "check unionOptNarrow", detail: JSON.stringify(check), source: src }),
        );
        const proved = check.modules[0]!.obligations.filter((o) => o.verdict === "PROVED" && o.stratum === "[P]");
        assert.ok(proved.length >= 1);
        totalProvedObls += proved.length;

        const mod = await loadV8(fileName, src);
        const fn = mod["entry"] as (st: { count: bigint; label: string }, it: unknown, opt: bigint | undefined) => { count: bigint; label: string };
        const ens = mod["ens"] as (st: { count: bigint; label: string }, it: unknown, opt: bigint | undefined, res: { count: bigint; label: string }) => boolean;
        for (let k = 0; k < 20; k += 1) {
          const st = { count: BigInt(rng.int(0, Number(cap))), label: "ok" };
          const item = rng.bool() ? { tag: "ok", v: BigInt(rng.int(-5, 20)) } : { tag: "none" };
          const opt = rng.bool() ? BigInt(rng.int(-5, 20)) : undefined;
          const res = fn(st, item, opt);
          assert.equal(ens(st, item, opt, res), true);
          totalV8PostChecks += 1;
        }
      } else if (family === "strEqBrand") {
        const expectedRole = rng.pick(["admin", "editor", "auditor"] as const);
        const src = `import { Brand, Shape, type Infer, type Refined } from "sound-ts";
export const RoleBrand = Brand("FuzzRole_${i}", Shape.str);
export type Role = Infer<typeof RoleBrand>;
export const ens = (name: string, res: Role): boolean => res === "${expectedRole}";
export const entry: Refined<(name: string) => Role, typeof ens> = (name) => {
  if (name === "${expectedRole}") {
    return RoleBrand.wrap(name);
  }
  return RoleBrand.wrap("${expectedRole}");
};
`;
        const check = runKernelCheck(snapshotSources({ [fileName]: src }));
        assert.equal(
          check.ok,
          true,
          formatReproBanner({ kind: "verdict", index: i, seed: FUZZ_SEED, phase: "check strEqBrand", detail: JSON.stringify(check), source: src }),
        );
        const proved = check.modules[0]!.obligations.filter((o) => o.verdict === "PROVED" && o.stratum === "[P]");
        assert.ok(proved.length >= 1);
        totalProvedObls += proved.length;

        const mod = await loadV8(fileName, src);
        const fn = mod["entry"] as (s: string) => unknown;
        const ens = mod["ens"] as (s: string, r: unknown) => boolean;
        for (const s of ["", "guest", expectedRole, "other"]) {
          assert.equal(ens(s, fn(s)), true);
          totalV8PostChecks += 1;
        }
      } else {
        // effLocalRow
        const kVal = BigInt(rng.int(1, 30));
        const src = `import { Eff, Shape, boundary, type Capability, type Data, type InferShape } from "sound-ts";
export const RowShape = Shape.enum(["log", "db"]);
export type Caps = Data<{
  log: Capability<"log", string, string>;
  db: Capability<"db", bigint, bigint>;
}>;
export const CapsShape = Shape.capRecord({
  log: Shape.cap("log", Shape.str),
  db: Shape.cap("db", Shape.big),
});
export const entry = boundary(
  [Shape.bool, CapsShape],
  (flag: boolean, caps: Caps): Eff<InferShape<typeof RowShape>, bigint> =>
    Eff.do(function* () {
      const pureJob: Eff<never, bigint> = Eff.pure(${kVal}n);
      const logJob: Eff<"log", string> = caps.log("start");
      yield* logJob;
      const base = yield* pureJob;
      if (flag) {
        const res = yield* caps.db(base);
        return res;
      }
      return base;
    }),
);
`;
        const check = runKernelCheck(snapshotSources({ [fileName]: src }));
        assert.equal(
          check.ok,
          true,
          formatReproBanner({ kind: "verdict", index: i, seed: FUZZ_SEED, phase: "check effLocalRow", detail: JSON.stringify(check), source: src }),
        );
        assert.equal(check.modules[0]!.effects[0]!.stratum, "[P]");
        totalProvedObls += 1;

        const mod = await loadV8(fileName, src);
        const fn = mod["entry"] as (flag: boolean, caps: unknown) => unknown;
        const caps = {
          log: Eff.capability("log", Shape.str, () => "ok"),
          db: Eff.capability("db", Shape.big, (n: bigint) => n + 1n),
        };
        const rTrue = await Eff.runTraced(fn(true, caps) as never);
        const rFalse = await Eff.runTraced(fn(false, caps) as never);
        assert.deepStrictEqual(rTrue.outcome, { kind: "ok", value: kVal + 1n });
        assert.deepStrictEqual(rFalse.outcome, { kind: "ok", value: kVal });
        totalV8PostChecks += 2;
      }
    }

    for (const [fam, cnt] of Object.entries(verdictCov)) {
      assert.ok(cnt > 0, `Verdict fuzzer missed family '${fam}'`);
    }
    assert.ok(totalProvedObls >= FUZZ_VERDICT_COUNT);
    assert.ok(totalBuggyCaught >= Math.floor(FUZZ_VERDICT_COUNT / 2));
    t.diagnostic(
      `verdict: ${FUZZ_VERDICT_COUNT} programs, ${totalProvedObls} PROVED [P] obls verified across ${totalV8PostChecks} V8 checks, ${totalBuggyCaught} buggy mutants refuted (seed=${FUZZ_SEED})`,
    );
  });

  // ==========================================================================
  // 9. Rejection Fuzzing: Systematically Mutated Invalid Programs MUST Fail
  //    (ok === false with structured diagnostic) Across All Frontend Gates
  // ==========================================================================
  it(`rejection-fuzzes ${FUZZ_REJECT_COUNT} mutated invalid programs across all 12 soundness rejection classes`, (t) => {
    const masterRng = new SplitMix64(FUZZ_SEED);
    const categories = [
      "wrongPrimType",
      "unnarrowedOpt",
      "unnarrowedUnion",
      "nonExhaustiveSwitch",
      "andElseUnsound",
      "effUndeclaredCap",
      "effLocalRowViolation",
      "effEscapePure",
      "nonOwnerBrandOp",
      "capReturnBrand",
      "nominalSpread",
      "boundaryAndRefCycle",
    ] as const;
    const rejCov: Record<string, number> = Object.fromEntries(categories.map((c) => [c, 0]));

    for (let i = 0; i < FUZZ_REJECT_COUNT; i += 1) {
      const rng = masterRng.fork(0x5245_4a45n, i);
      const cat = categories[i % categories.length]!;
      rejCov[cat] = (rejCov[cat] ?? 0) + 1;
      const k = BigInt(rng.int(1, 50));
      let files: Record<string, string>;
      let expectedCodes: readonly string[];

      switch (cat) {
        case "wrongPrimType":
          expectedCodes = ["E_TYPE_MISMATCH"];
          files = {
            [`rej_${i}.sound.ts`]: rng.bool()
              ? `export const f = (x: bigint): string => x + ${k}n;\n`
              : `export const f = (s: string): boolean => s + "x";\n`,
          };
          break;
        case "unnarrowedOpt":
          expectedCodes = ["E_NULLABLE_DEREF", "E_TYPE_MISMATCH"];
          files = {
            [`rej_${i}.sound.ts`]: rng.bool()
              ? `export const f = (x: bigint | undefined): bigint => x + ${k}n;\n`
              : `export type Box = { readonly v: bigint };\nexport const f = (b: Box | undefined): bigint => b.v;\n`,
          };
          break;
        case "unnarrowedUnion":
          expectedCodes = ["E_UNKNOWN_FIELD", "E_UNNARROWED_UNION", "E_TYPE_MISMATCH"];
          files = {
            [`rej_${i}.sound.ts`]: `export type U = { readonly tag: "a"; readonly v: bigint } | { readonly tag: "b"; readonly s: string };
export const f = (u: U): bigint => ${rng.bool() ? "u.v" : 'u.tag === "b" ? u.v : 0n'};
`,
          };
          break;
        case "nonExhaustiveSwitch":
          expectedCodes = ["E_NON_EXHAUSTIVE_SWITCH"];
          files = {
            [`rej_${i}.sound.ts`]: rng.bool()
              ? `export type S = "a" | "b" | "c";
export const f = (s: S): bigint => {
  switch (s) {
    case "a": return 1n;
    case "b": return 2n;
  }
};
`
              : `export type U = { readonly kind: "x"; readonly n: bigint } | { readonly kind: "y" } | { readonly kind: "z" };
export const f = (u: U): bigint => {
  switch (u.kind) {
    case "x": return u.n;
    case "y": return 0n;
  }
};
`,
          };
          break;
        case "andElseUnsound":
          expectedCodes = ["E_NULLABLE_DEREF", "E_TYPE_MISMATCH"];
          files = {
            [`rej_${i}.sound.ts`]: `export const f = (a: bigint | undefined, b: bigint | undefined): bigint => {
  if (a !== undefined && b !== undefined) {
    return a + b;
  }
  return ${rng.bool() ? `a + ${k}n` : `b + ${k}n`};
};
`,
          };
          break;
        case "effUndeclaredCap":
          expectedCodes = ["E_UNDECLARED_CAP"];
          files = {
            [`rej_${i}.sound.ts`]: rng.bool()
              ? `import { Eff, type Capability } from "sound-ts";
export const f = (log: Capability<"log", string, string>, db: Capability<"db", bigint, bigint>): Eff<"log", bigint> =>
  Eff.do(function* () {
    yield* log("ok");
    const r = yield* db(${k}n);
    return r;
  });
`
              : `import { Eff, type Resource } from "sound-ts";
export const f = (res: Resource<"db", string, string>): Eff<never, string> =>
  Eff.bracket(res, "k", (h) => Eff.pure(h));
`,
          };
          break;
        case "effLocalRowViolation":
          expectedCodes = ["E_UNDECLARED_CAP"];
          files = {
            [`rej_${i}.sound.ts`]: rng.bool()
              ? `import { Eff, type Capability } from "sound-ts";
export const f = (log: Capability<"log", string, string>): Eff<"log", string> => {
  const job: Eff<never, string> = log("bad");
  return job;
};
`
              : `import { Eff, type Capability } from "sound-ts";
export const f = (log: Capability<"log", string, string>): Eff<"log", string> => {
  const step = log("sneaky");
  const pureJob: Eff<never, string> = step;
  return pureJob;
};
`,
          };
          break;
        case "effEscapePure":
          expectedCodes = ["E_EFF_IN_PURE"];
          files = {
            [`rej_${i}.sound.ts`]: `import { Eff, type Capability } from "sound-ts";
export const f = (log: Capability<"log", string, string>): string => {
  const e = log("hi");
  return "nope";
};
`,
          };
          break;
        case "nonOwnerBrandOp":
          expectedCodes = ["E_UNAUTHORIZED_WRAP", "E_UNAUTHORIZED_UNWRAP"];
          files = {
            [`owner_${i}.sound.ts`]: `import { Opaque, Shape, type Infer } from "sound-ts";
export const Tok = Opaque("RejTok_${i}", Shape.str);
export type TokVal = Infer<typeof Tok>;
export const make = (s: string): TokVal => Tok.wrap(s);
`,
            [`thief_${i}.sound.ts`]: `import { Tok, type TokVal } from "./owner_${i}.sound.ts";
export const forge = (${rng.bool() ? "s: string): TokVal => Tok.wrap(s)" : "t: TokVal): string => Tok.unwrap(t)"};
`,
          };
          break;
        case "capReturnBrand":
          expectedCodes = ["E_CAP_BRAND_RETURN"];
          files = {
            [`rej_${i}.sound.ts`]: `import { Brand, Eff, Shape, type Capability, type Infer } from "sound-ts";
export const Id = Brand("RejCapId_${i}", Shape.str);
export type IdVal = Infer<typeof Id>;
export const f = (c: Capability<"fetch", string, IdVal>): Eff<"fetch", IdVal> => c("k");
`,
          };
          break;
        case "nominalSpread":
          expectedCodes = ["E_SPREAD_UNSUPPORTED", "E_TYPE_MISMATCH"];
          files = {
            [`rej_${i}.sound.ts`]: rng.bool()
              ? `import { Brand, Shape, type Infer } from "sound-ts";
export const RShape = Shape.record({ a: Shape.big, b: Shape.str });
export type R = { readonly a: bigint; readonly b: string };
export const BR = Brand("RejBR_${i}", RShape);
export type BRVal = Infer<typeof BR>;
export const f = (r: BRVal): R => ({ ...r, a: ${k}n });
`
              : `export type U = { readonly tag: "a"; readonly v: bigint } | { readonly tag: "b"; readonly v: bigint };
export const f = (u: U): U => ({ ...u, v: ${k}n });
`,
          };
          break;
        case "boundaryAndRefCycle": {
          const variant = i % 3;
          if (variant === 0) {
            expectedCodes = ["E_BOUNDARY_UNREFINED_SHAPE"];
            files = {
              [`rej_${i}.sound.ts`]: `import { Shape, boundary, type Refined } from "sound-ts";
const isPos = (n: bigint): boolean => n > 0n;
type Pos = Refined<bigint, typeof isPos>;
export const f = boundary([Shape.big], (n: Pos): bigint => n);
`,
            };
          } else if (variant === 1) {
            expectedCodes = ["E_REFINEMENT_CYCLE", "E_REFINED_PRED_PARAM"];
            files = {
              [`rej_${i}.sound.ts`]: `import type { Refined } from "sound-ts";
const pred = (x: A): boolean => x > 0n;
export type A = Refined<bigint, typeof pred>;
`,
            };
          } else {
            expectedCodes = ["E_INCLUDES_NON_PRIMITIVE", "E_TYPE_MISMATCH"];
            files = {
              [`rej_${i}.sound.ts`]: `import type { List } from "sound-ts";
export type Rec = { readonly x: bigint };
export const f = (xs: List<Rec>, target: Rec): boolean => xs.includes(target);
`,
            };
          }
          break;
        }
      }

      const res = runKernelCheck(snapshotSources(files));
      if (res.ok) {
        assert.fail(
          formatReproBanner({
            kind: "reject",
            index: i,
            seed: FUZZ_SEED,
            phase: `rejection mutant (${cat}) UNEXPECTEDLY ACCEPTED`,
            detail: `Expected ok === false, got ok === true:\n${res.manifest}`,
            source: Object.entries(files)
              .map(([fn, code]) => `// --- ${fn} ---\n${code}`)
              .join("\n"),
          }),
        );
      }
      const actualCodes = (res.diagnostics ?? []).map((d) => d.code);
      assert.ok(
        actualCodes.some((c) => expectedCodes.includes(c)),
        formatReproBanner({
          kind: "reject",
          index: i,
          seed: FUZZ_SEED,
          phase: `rejection mutant (${cat}) failed with unexpected diagnostic code`,
          detail: `Expected one of ${JSON.stringify(expectedCodes)}, got ${JSON.stringify(res.diagnostics)}`,
          source: Object.entries(files)
            .map(([fn, code]) => `// --- ${fn} ---\n${code}`)
            .join("\n"),
        }),
      );
    }

    for (const cat of categories) {
      assert.ok((rejCov[cat] ?? 0) > 0, `Rejection fuzzer missed category '${cat}'`);
    }
    t.diagnostic(
      `reject: ${FUZZ_REJECT_COUNT} invalid mutants 100% rejected across all ${categories.length} soundness gates (seed=${FUZZ_SEED})`,
    );
  });
});
