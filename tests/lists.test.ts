import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { checkSources, runKernelEval, snapshotSources } from "@sound-ts/cli";

describe("Step 3a: Minimal List<T>, .map/.filter/CPS-foldl .reduce, BigInt(xs.length), s.startsWith, and Eff.forEach", () => {
  it("supports List<T>, readonly T[], Data<{ items: T[] }>, Shape.list, InferShape, optional/nested/brand/union/enum lists, and boundary checks", () => {
    const res = checkSources({
      "types.sound.ts": `
import { Brand, Shape, boundary, type Data, type Infer, type InferShape, type List, type Refined } from "sound-ts";

export const UserName = Brand("UserName", Shape.str);
export type UserName = Infer<typeof UserName>;

export type Currency = "USD" | "EUR" | "JPY";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export const StringListShape = Shape.list(Shape.str);
export type StringList = InferShape<typeof StringListShape>;

export const isNonEmptyStrings = (xs: List<string>): boolean => xs.length > 0;
export type NonEmptyStrings = Refined<List<string>, typeof isNonEmptyStrings>;
export const NonEmptyStringsShape = Shape.refined(Shape.list(Shape.str), isNonEmptyStrings);

export type LineItem = Data<{
  sku: string;
  qty: bigint;
}>;

export type Basket = Data<{
  tags: string[];
  matrix: bigint[][];
  items: LineItem[];
}>;

export type Event = Data<
  | { kind: "click"; label: string }
  | { kind: "noop" }
>;

export function widenBrands(xs: List<UserName>): readonly string[] {
  return xs;
}

export function widenNonNegs(xs: List<NonNeg>): List<bigint> {
  return xs;
}

export function countAll(b: Basket): bigint {
  return BigInt(b.tags.length) + BigInt(b.matrix.length) + BigInt(b.items.length);
}

export function describeEvents(xs: List<Event>): List<string> {
  return xs.map((ev) => {
    if (ev.kind === "click") {
      return "click:" + ev.label;
    }
    return "noop";
  });
}

export function countCurrencies(xs: List<Currency>): bigint {
  return BigInt(xs.filter((c) => c === "USD").length);
}

export function compactStrings(xs: List<string | undefined>): List<string> {
  return xs.reduce((acc: List<string>, item) => {
    if (item === undefined) {
      return acc;
    }
    return acc;
  }, []);
}

export function makeNonNegPair(a: NonNeg, b: NonNeg): List<NonNeg> {
  return [a + 1n, b + 2n];
}

export const echoBoundary = boundary(
  [NonEmptyStringsShape, Shape.list(NonNegShape), Shape.list(Shape.opt(Shape.str))],
  (names, amounts, opts): { readonly count: bigint; readonly optCount: bigint } => ({
    count: BigInt(names.length) + BigInt(amounts.length),
    optCount: BigInt(opts.length),
  }),
);
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const mod = res.modules.find((m) => m.modName === "types")!;
    // makeNonNegPair has scalar NonNeg params (no list param), so its 2 element refinements are PROVED [P]!
    const pairObls = mod.obligations.filter((o) => o.fnName === "makeNonNegPair");
    assert.equal(pairObls.length, 2, JSON.stringify(pairObls));
    assert.ok(pairObls.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"));

    // Boundary unrefined shape rejection for List<NonNeg> and Refined<List<string>, ...>
    const badBoundaryElem = checkSources({
      "bad.sound.ts": `
import { Shape, boundary, type List, type Refined } from "sound-ts";
export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;
export const f = boundary([Shape.list(Shape.big)], (xs: List<NonNeg>): bigint => BigInt(xs.length));
`,
    });
    assert.equal(badBoundaryElem.ok, false);
    assert.ok((badBoundaryElem.diagnostics ?? []).some((d) => d.code === "E_BOUNDARY_UNREFINED_SHAPE"), JSON.stringify(badBoundaryElem.diagnostics));

    const badBoundaryTop = checkSources({
      "bad2.sound.ts": `
import { Shape, boundary, type List, type Refined } from "sound-ts";
export const isNonEmpty = (xs: List<string>): boolean => xs.length > 0;
export type NonEmpty = Refined<List<string>, typeof isNonEmpty>;
export const f = boundary([Shape.list(Shape.str)], (xs: NonEmpty): bigint => BigInt(xs.length));
`,
    });
    assert.equal(badBoundaryTop.ok, false);
    assert.ok((badBoundaryTop.diagnostics ?? []).some((d) => d.code === "E_BOUNDARY_UNREFINED_SHAPE"), JSON.stringify(badBoundaryTop.diagnostics));
  });

  it("evaluates .map, .filter, CPS-foldl .reduce (non-commutative order), BigInt(xs.length), xs.length sugar, captures, and s.startsWith", () => {
    const src = `
import { Brand, Shape, type Infer, type List } from "sound-ts";

export const Path = Brand("Path", Shape.str);
export type Path = Infer<typeof Path>;
export type Scheme = "https://a" | "http://b";

export function joinLeft(xs: List<string>, init: string): string {
  return xs.reduce((acc, s) => acc + ":" + s, init);
}

export function pipeline(xs: List<bigint>, threshold: bigint, offset: bigint): bigint {
  return xs
    .filter((x) => {
      const shifted = x + offset;
      return shifted >= threshold;
    })
    .map((x: bigint): bigint => x * 2n + offset)
    .reduce((acc: bigint, y: bigint): bigint => acc + y, 0n);
}

export function firstMatching(xs: List<string>, prefix: string): string | undefined {
  return xs.reduce((acc: string | undefined, item) => {
    if (acc !== undefined) {
      return acc;
    }
    if (item.startsWith(prefix)) {
      return item;
    }
    return undefined;
  }, undefined);
}

export function lengthChecks(xs: List<string>): {
  readonly len: bigint;
  readonly isEmpty: boolean;
  readonly isNonEmpty: boolean;
  readonly gtZero: boolean;
  readonly geOne: boolean;
  readonly revLt: boolean;
  readonly eqTwo: boolean;
} {
  return {
    len: BigInt(xs.length),
    isEmpty: xs.length === 0,
    isNonEmpty: xs.length !== 0,
    gtZero: xs.length > 0,
    geOne: xs.length >= 1,
    revLt: 0 < xs.length,
    eqTwo: xs.length === 2,
  };
}

export function checkPrefixes(raw: string, scheme: Scheme): {
  readonly brandMatch: boolean;
  readonly enumMatch: boolean;
  readonly unicodeMatch: boolean;
} {
  const p = Path.wrap(raw);
  return {
    brandMatch: p.startsWith("/api/"),
    enumMatch: scheme.startsWith("https://"),
    unicodeMatch: raw.startsWith("🚀"),
  };
}
`;
    const snap = snapshotSources({ "ops.sound.ts": src });
    const chk = checkSources({ "ops.sound.ts": src });
    assert.equal(chk.ok, true, JSON.stringify(chk));

    // Non-commutative CPS foldl order check: MUST be "start:a:b:c" (NOT "start:c:b:a")!
    const rJoin = runKernelEval(snap, "ops", "joinLeft", [["a", "b", "c"], "start"]);
    assert.equal(rJoin.ok, true, JSON.stringify(rJoin));
    assert.equal(rJoin.value, "start:a:b:c");

    const rEmpty = runKernelEval(snap, "ops", "joinLeft", [[], "start"]);
    assert.equal(rEmpty.ok, true);
    assert.equal(rEmpty.value, "start");

    // Pipeline with outer captures & block callbacks:
    // xs=[1, 4, 2, 5], threshold=5, offset=2 => shifted=[3,6,4,7] => filtered=[4,5] => mapped=[10,12] => sum=22
    const rPipe = runKernelEval(snap, "ops", "pipeline", [[1n, 4n, 2n, 5n], 5n, 2n]);
    if (!rPipe.ok) assert.fail(JSON.stringify(rPipe));
    assert.equal(rPipe.value, 22n);

    // Optional accumulator in reduce (first match preserves left-to-right order!)
    const rMatch = runKernelEval(snap, "ops", "firstMatching", [["foo", "pre-1", "pre-2"], "pre-"]);
    assert.equal(rMatch.ok, true, JSON.stringify(rMatch));
    assert.equal(rMatch.value, "pre-1");

    const rNoMatch = runKernelEval(snap, "ops", "firstMatching", [["foo", "bar"], "pre-"]);
    assert.equal(rNoMatch.ok, true);
    assert.equal(rNoMatch.value, undefined);

    // Length checks on [], ["a"], ["a", "b"]
    const rLen0 = runKernelEval(snap, "ops", "lengthChecks", [[]]);
    assert.equal(rLen0.ok, true);
    assert.deepEqual(rLen0.value, {
      len: 0n,
      isEmpty: true,
      isNonEmpty: false,
      gtZero: false,
      geOne: false,
      revLt: false,
      eqTwo: false,
    });
    const rLen2 = runKernelEval(snap, "ops", "lengthChecks", [["a", "b"]]);
    assert.equal(rLen2.ok, true);
    assert.deepEqual(rLen2.value, {
      len: 2n,
      isEmpty: false,
      isNonEmpty: true,
      gtZero: true,
      geOne: true,
      revLt: true,
      eqTwo: true,
    });

    // startsWith on Brand, strEnum, and supplementary Unicode emoji
    const rPre = runKernelEval(snap, "ops", "checkPrefixes", ["🚀launch", "https://a"]);
    assert.equal(rPre.ok, true, JSON.stringify(rPre));
    assert.deepEqual(rPre.value, {
      brandMatch: false,
      enumMatch: true,
      unicodeMatch: true,
    });
  });

  it("verifies and refutes refined lists (List<NonNeg>, Refined<List<T>, isNonEmpty>, .reduce accumulator invariants, and startsWith predicates)", () => {
    // 1. Valid refined list operations + constant-folded startsWith PROVED [P]
    const valid = checkSources({
      "refined.sound.ts": `
import type { List, Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

export const isNonEmpty = (xs: List<string>): boolean => xs.length > 0;
export type NonEmptyStrings = Refined<List<string>, typeof isNonEmpty>;

export const isHttps = (s: string): boolean => s.startsWith("https://");
export type HttpsUrl = Refined<string, typeof isHttps>;

export function incAll(xs: List<NonNeg>): List<NonNeg> {
  return xs.map((x) => x + 1n);
}

export function sumNonNeg(xs: List<NonNeg>): NonNeg {
  return xs.reduce((acc, x) => acc + x, 0n);
}

export function singleton(s: string): NonEmptyStrings {
  return [s];
}

export function countNonEmpty(xs: NonEmptyStrings): NonNeg {
  return BigInt(xs.length);
}

export function defaultHttps(): HttpsUrl {
  return "https://example.com";
}
`,
    });
    assert.equal(valid.ok, true, JSON.stringify(valid));
    assert.deepEqual(valid.refuted, []);
    const mod = valid.modules.find((m) => m.modName === "refined")!;
    // Ensure NONE of the obligations are VACUOUS!
    assert.ok(mod.obligations.every((o) => o.verdict !== "VACUOUS"), JSON.stringify(mod.obligations));
    // Constant-folded startsWith predicate is PROVED [P]!
    const httpsObls = mod.obligations.filter((o) => o.fnName === "defaultHttps");
    assert.equal(httpsObls.length, 1);
    assert.equal(httpsObls[0]!.verdict, "PROVED");
    assert.equal(httpsObls[0]!.stratum, "[P]");

    // 2. Broken List<NonNeg> map -> REFUTED via lifted element refinement obligation!
    const badMap = checkSources({
      "badmap.sound.ts": `
import type { List, Refined } from "sound-ts";
export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;
export function decAll(xs: List<NonNeg>): List<NonNeg> {
  return xs.map((x) => x - 1n);
}
`,
    });
    assert.equal(badMap.ok, false);
    assert.ok((badMap.refuted ?? []).length >= 1, JSON.stringify(badMap));
    assert.ok((badMap.diagnostics ?? []).some((d) => d.code === "CONTRACT_REFUTED"));

    // 3. Broken .reduce accumulator invariant -> REFUTED!
    const badReduce = checkSources({
      "badred.sound.ts": `
import type { List, Refined } from "sound-ts";
export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;
export function subAll(xs: List<NonNeg>): NonNeg {
  return xs.reduce((acc, x) => acc - x, 0n);
}
`,
    });
    assert.equal(badReduce.ok, false);
    assert.ok((badReduce.refuted ?? []).length >= 1, JSON.stringify(badReduce));
    assert.ok((badReduce.diagnostics ?? []).some((d) => d.code === "CONTRACT_REFUTED"));

    // 4. Broken Refined<List<string>, isNonEmpty> returning [] -> REFUTED!
    const badEmpty = checkSources({
      "badempty.sound.ts": `
import type { List, Refined } from "sound-ts";
export const isNonEmpty = (xs: List<string>): boolean => xs.length > 0;
export type NonEmptyStrings = Refined<List<string>, typeof isNonEmpty>;
export function emptyList(): NonEmptyStrings {
  return [];
}
`,
    });
    assert.equal(badEmpty.ok, false);
    assert.ok((badEmpty.refuted ?? []).length >= 1, JSON.stringify(badEmpty));

    // 5. Broken constant startsWith refinement -> REFUTED [P]!
    const badHttps = checkSources({
      "badhttps.sound.ts": `
import type { Refined } from "sound-ts";
export const isHttps = (s: string): boolean => s.startsWith("https://");
export type HttpsUrl = Refined<string, typeof isHttps>;
export function badUrl(): HttpsUrl {
  return "http://insecure.example";
}
`,
    });
    assert.equal(badHttps.ok, false);
    assert.ok((badHttps.refuted ?? []).length >= 1, JSON.stringify(badHttps));
    assert.equal(badHttps.modules?.[0]?.obligations[0]?.stratum, "[P]");

    // 6. Broken scalar-param array literal element -> REFUTED [P]!
    const badLit = checkSources({
      "badlit.sound.ts": `
import type { List, Refined } from "sound-ts";
export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;
export function badPair(a: NonNeg, b: NonNeg): List<NonNeg> {
  return [a - 1n, b];
}
`,
    });
    assert.equal(badLit.ok, false);
    assert.ok((badLit.refuted ?? []).length >= 1, JSON.stringify(badLit));
  });

  it("verifies Eff.forEach capability containment, bracket balance, Secret non-interference, and rejects undeclared capabilities", () => {
    const okEff = checkSources({
      "eff_lists.sound.ts": `
import { Eff, Secret, Shape, boundary, type Capability, type Data, type Infer, type List, type Resource } from "sound-ts";

export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;

export type Caps = Data<{
  send: Capability<"send", string, bigint>;
  auth: Capability<"auth", ApiKey, string>;
  db: Resource<"db", string, { readonly tx: string }>;
}>;

export const CapsShape = Shape.capRecord({
  send: Shape.cap("send", Shape.big),
  auth: Shape.cap("auth", Shape.str),
  db: Shape.res("db", Shape.record({ tx: Shape.str })),
});

export const processItems = boundary(
  [Shape.list(Shape.str), CapsShape],
  (xs, caps: Caps): Eff<"send" | "db", List<bigint>> =>
    Eff.do(function* () {
      const results = yield* Eff.forEach(xs, (item) =>
        Eff.bracket(caps.db, item, (conn) => caps.send(conn.tx + ":" + item)),
      );
      return results;
    }),
);

export const authAll = (
  keys: List<ApiKey>,
  auth: Capability<"auth", ApiKey, string>,
): Eff<"auth", List<string>> =>
  Eff.forEach(keys, (k) => auth(k));
`,
    });
    assert.equal(okEff.ok, true, JSON.stringify(okEff));
    const mod = okEff.modules.find((m) => m.modName === "eff_lists")!;
    const proc = mod.effects.find((e) => e.fnName === "processItems")!;
    assert.equal(proc.isBoundary, true);
    assert.equal(proc.stratum, "[P]");
    assert.deepEqual(proc.allowedCaps, ["send"]);
    assert.deepEqual(proc.allowedRes, ["db"]);
    assert.equal(proc.allPurePublic, true);

    const authFn = mod.effects.find((e) => e.fnName === "authAll")!;
    assert.equal(authFn.stratum, "[P]");
    assert.deepEqual(authFn.secretCaps, ["auth"]);
    assert.deepEqual(authFn.obsCaps, []);
    assert.equal(authFn.allPurePublic, true);

    // Undeclared capability inside Eff.forEach callback -> E_UNDECLARED_CAP
    const badCap = checkSources({
      "badcap.sound.ts": `
import { Eff, type Capability, type List } from "sound-ts";
export const run = (
  xs: List<string>,
  send: Capability<"send", string, string>,
): Eff<never, List<string>> =>
  Eff.forEach(xs, (x) => send(x));
`,
    });
    assert.equal(badCap.ok, false);
    assert.ok((badCap.diagnostics ?? []).some((d) => d.code === "E_UNDECLARED_CAP"), JSON.stringify(badCap.diagnostics));

    // Secret returned via Eff.pure inside Eff.forEach marks allPurePublic = false (no false [P] secret-noninterfering claim!)
    const leakEff = checkSources({
      "leak.sound.ts": `
import { Eff, Secret, Shape, type Infer, type List } from "sound-ts";
export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;
export const leakKeys = (keys: List<ApiKey>): Eff<never, List<ApiKey>> =>
  Eff.forEach(keys, (k) => Eff.pure(k));
`,
    });
    assert.equal(leakEff.ok, true, JSON.stringify(leakEff));
    const leakFn = leakEff.modules[0]!.effects.find((e) => e.fnName === "leakKeys")!;
    assert.equal(leakFn.allPurePublic, false);
  });

  it("rejects mutable arrays, unimported List, higher-order/effectful lists, missing reduce init, number lengths, and invalid startsWith", () => {
    const cases: ReadonlyArray<{ readonly label: string; readonly src: string; readonly code: string }> = [
      {
        label: "mutable T[] outside Data<...>",
        src: `export function f(xs: string[]): bigint { return BigInt(xs.length); }`,
        code: "E_MUTABLE_ARRAY",
      },
      {
        label: "List<T> without importing List from sound-ts",
        src: `export function f(xs: List<string>): bigint { return BigInt(xs.length); }`,
        code: "E_UNKNOWN_TYPE",
      },
      {
        label: "value-importing List from sound-ts",
        src: `import { List } from "sound-ts"; export function f(xs: List<string>): bigint { return BigInt(xs.length); }`,
        code: "E_UNKNOWN_RUNTIME_IMPORT",
      },
      {
        label: "List<Eff<...>> rejected (first-order data purity)",
        src: `import type { Eff, List } from "sound-ts"; export type Bad = List<Eff<never, string>>;`,
        code: "E_EFF_IN_PURE",
      },
      {
        label: "readonly Capability[] rejected",
        src: `import type { Capability } from "sound-ts"; export type Bad = readonly Capability<"a", string, string>[];`,
        code: "E_EFF_IN_PURE",
      },
      {
        label: "List<Resource<...>> rejected",
        src: `import type { List, Resource } from "sound-ts"; export type Bad = List<Resource<"db", string, string>>;`,
        code: "E_EFF_IN_PURE",
      },
      {
        label: "Eff.pure inside .map callback rejected",
        src: `import { Eff, type List } from "sound-ts"; export function f(xs: List<string>): List<string> { return xs.map((x) => Eff.pure(x)); }`,
        code: "E_EFF_IN_PURE",
      },
      {
        label: "xs.reduce without mandatory initial value rejected",
        src: `import type { List } from "sound-ts"; export function f(xs: List<bigint>): bigint { return xs.reduce((a, b) => a + b); }`,
        code: "E_SYNTAX",
      },
      {
        label: "xs.map with 2 parameters (number index) rejected",
        src: `import type { List } from "sound-ts"; export function f(xs: List<string>): List<string> { return xs.map((x, _i) => x); }`,
        code: "E_SYNTAX",
      },
      {
        label: "standalone xs.length rejected (no number value type)",
        src: `import type { List } from "sound-ts"; export function f(xs: List<string>): bigint { const n = xs.length; return n; }`,
        code: "E_NUMBER_FORBIDDEN",
      },
      {
        label: "s.length / BigInt(s.length) rejected (string length out of Step 3a)",
        src: `export function f(s: string): bigint { return BigInt(s.length); }`,
        code: "E_NUMBER_FORBIDDEN",
      },
      {
        label: "s.length === 0 rejected (string length sugar forbidden)",
        src: `export function f(s: string): boolean { return s.length === 0; }`,
        code: "E_NUMBER_FORBIDDEN",
      },
      {
        label: "empty array [] without expected type rejected",
        src: `export function f(): bigint { const xs = []; return BigInt(xs.length); }`,
        code: "E_EMPTY_ARRAY_NEEDS_TYPE",
      },
      {
        label: "calling .map on List<string> | undefined before narrowing rejected",
        src: `import type { List } from "sound-ts"; export function f(xs: List<string> | undefined): List<string> { return xs.map((s) => s); }`,
        code: "E_NULLABLE_DEREF",
      },
      {
        label: "calling s.startsWith with non-string argument rejected",
        src: `export function f(s: string): boolean { return s.startsWith(1n); }`,
        code: "E_TYPE_MISMATCH",
      },
      {
        label: "calling startsWith on bigint rejected",
        src: `export function f(n: bigint): boolean { return n.startsWith("1"); }`,
        code: "E_TYPE_MISMATCH",
      },
    ];

    for (const c of cases) {
      const r = checkSources({ "neg.sound.ts": c.src });
      assert.equal(r.ok, false, `${c.label}: expected failure`);
      assert.ok(
        (r.diagnostics ?? []).some((d) => d.code === c.code),
        `${c.label}: expected code ${c.code}, got ${JSON.stringify(r.diagnostics)}`,
      );
    }
  });
});
