import {
  type Effect,
  type Option,
  type Result,
  effectSucceed,
  intToSafeInt,
  matchOption,
  matchResult,
  none,
  safeAdd,
  safeDivBig,
  some,
} from "../src/runtime.ts";

export type NarrowMetric = { readonly id: string; readonly score: number };
export type TinyMetric = { readonly score: number };

export function scoreFromNarrow(rec: NarrowMetric): number {
  return rec.score;
}

export function applyMetricFn(
  fn: (m: NarrowMetric) => number,
  wideArg: { readonly id: string; readonly score: number; readonly active: boolean },
): number {
  return fn(wideArg);
}

export function higherOrderSubtyping(base: number, bonus: Option<number>): number {
  const delta: number = matchOption(bonus, (b) => b, () => 1);
  // Contravariant function parameter: `(m: TinyMetric) => number` <: `(m: NarrowMetric) => number`
  const projectTiny = (r: TinyMetric): number => r.score;
  const wide = { id: "item", score: base, active: true };
  const s1: number = applyMetricFn(projectTiny, wide);
  return matchResult(safeAdd(s1, delta), (v) => v, (_e) => 0);
}

export function safeAddBoundary(a: number, b: number): Result<number, string> {
  return safeAdd(a, b);
}

export function bigIntMulAndDiv(a: bigint, b: bigint): Result<bigint, string> {
  const prod: bigint = a * b;
  return safeDivBig(prod, 3n);
}

export function checkedBigToSafe(n: bigint): Result<number, string> {
  return intToSafeInt(n);
}

export function optionCoalesce(opt: Option<number>, fallback: number): number {
  return opt ?? fallback;
}

export function mkOptionalNone(): Option<number> {
  return none();
}

export function mkOptionalSome(n: number): Option<number> {
  return some(n);
}

/** @layer shell */
export function runWithShellCallback(
  cb: (n: number) => Effect<number, string>,
  x: number,
): Effect<number, string> {
  return cb(x);
}

/** @layer shell */
export function promotePureToShell(x: number): Effect<number, string> {
  const adder: /** @layer shell */ (n: number) => number = (n: number): number =>
    matchResult(safeAdd(n, 10), (v) => v, (_e) => 0);
  return effectSucceed(adder(x));
}
