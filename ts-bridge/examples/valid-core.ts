import {
  type Brand,
  type Result,
  brandUnwrap,
  defineSchema,
  err,
  ok,
  matchResult,
  safeAdd,
  safeDiv53,
  safeMul,
  schemaDecode,
} from "../src/runtime.ts";

export type PositiveInt = Brand<"PositiveInt", number>;

export type Status =
  | { readonly tag: "ok"; readonly value: number }
  | { readonly tag: "err"; readonly value: string };

export const PositiveIntSchema = defineSchema("PositiveInt", (n: number) => n > 0);

export function parsePositive(raw: number): Result<PositiveInt, string> {
  return schemaDecode(PositiveIntSchema, raw);
}

export function unwrapDoublePos(p: PositiveInt): number {
  const raw: number = brandUnwrap(p);
  return matchResult(safeMul(raw, 2), (v) => v, (_e) => 0);
}

export function doubleIfPositive(raw: number): Result<number, string> {
  return matchResult(
    parsePositive(raw),
    (p) => ok(unwrapDoublePos(p)),
    (e) => err(e),
  );
}

export function safeRatio(num: number, den: number): Result<number, string> {
  return safeDiv53(num, den);
}

export function classifyStatus(st: Status): string {
  switch (st.tag) {
    case "ok": {
      const x = st.value;
      return x > 0 ? "positive" : "non_positive";
    }
    case "err": {
      const msg = st.value;
      return "error:" + msg;
    }
  }
}

export function sumPositives(xs: readonly number[]): number {
  return xs
    .map((n) => n)
    .filter((m) => m > 0)
    .reduce((acc, v) => matchResult(safeAdd(acc, v), (s) => s, (_e) => acc), 0);
}

export function summaryRecord(xs: readonly number[]): number {
  const total: number = sumPositives(xs);
  return { total, tag: "ok" }.total;
}
