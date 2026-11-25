import { err, ok } from "../src/runtime.ts";
import { arb, defineSpec } from "../src/spec.ts";
import {
  type LineItem,
  type PositiveCents,
  effectiveCoupon,
  extractCents,
  parseOrderId,
  parsePositiveCents,
} from "./domain.ts";

export const parseOrderIdSpec = defineSpec({
  name: "parseOrderId",
  targetFile: "./domain.ts",
  targetExport: "parseOrderId",
  fn: parseOrderId,
  witnesses: [
    { label: "empty-rejected", args: [""], expected: err("schema_failed:OrderId") },
    { label: "single-char-accepted", args: ["a"], check: (r) => r.tag === "ok" && r.value === "a" },
    { label: "order-id-accepted", args: ["order-1"], check: (r) => r.tag === "ok" && r.value === "order-1" },
  ],
  properties: [
    {
      label: "non-empty strings decode to ok and roundtrip; empty fails",
      arb: arb.tuple(arb.str()),
      numRuns: 300,
      check: (res, s) =>
        s.length > 0
          ? res.tag === "ok" && (res.value as string) === s
          : res.tag === "err" && res.error === "schema_failed:OrderId",
    },
  ],
});

export const parsePositiveCentsSpec = defineSpec({
  name: "parsePositiveCents",
  targetFile: "./domain.ts",
  targetExport: "parsePositiveCents",
  fn: parsePositiveCents,
  witnesses: [
    { label: "zero-rejected", args: [0], expected: err("schema_failed:PositiveCents") },
    { label: "neg-rejected", args: [-5], expected: err("schema_failed:PositiveCents") },
    { label: "one-accepted", args: [1], check: (r) => r.tag === "ok" && extractCents(r.value) === 1 },
    { label: "hundred-accepted", args: [100], check: (r) => r.tag === "ok" && extractCents(r.value) === 100 },
  ],
  exhaustive: [
    {
      label: "exhaustive integers in [-10..10]",
      domain: arb.tuple(arb.intRange(-10, 10)),
      check: (res, n) =>
        n > 0
          ? res.tag === "ok" && extractCents(res.value) === n
          : res.tag === "err" && res.error === "schema_failed:PositiveCents",
    },
  ],
  properties: [
    {
      label: "positive SafeInts decode to PositiveCents; <= 0 rejected",
      arb: arb.tuple(arb.safeInt()),
      numRuns: 300,
      check: (res, n) =>
        n > 0
          ? res.tag === "ok" && extractCents(res.value) === n
          : res.tag === "err" && res.error === "schema_failed:PositiveCents",
    },
  ],
});

const samplePos1 = (() => {
  const r = parsePositiveCents(1);
  if (r.tag !== "ok") throw new Error("unreachable");
  return r.value;
})();

const samplePos1001 = (() => {
  const r = parsePositiveCents(1001);
  if (r.tag !== "ok") throw new Error("unreachable");
  return r.value;
})();

export const extractCentsSpec = defineSpec({
  name: "extractCents",
  targetFile: "./domain.ts",
  targetExport: "extractCents",
  fn: extractCents,
  witnesses: [
    { label: "unwrap-1", args: [samplePos1], expected: 1 },
    { label: "unwrap-1001", args: [samplePos1001], expected: 1001 },
  ],
  exhaustive: [
    {
      label: "roundtrip inverse over parsePositiveCents [1..25]",
      domain: arb.tuple(
        arb.map(arb.intRange(1, 25), (n): PositiveCents => {
          const r = parsePositiveCents(n);
          if (r.tag !== "ok") throw new Error("unreachable");
          return r.value;
        }),
      ),
      check: (out, branded) => out > 0 && parsePositiveCents(out).tag === "ok" && out === (branded as number),
    },
  ],
});

const itemWithCoupon: LineItem = { sku: "SKU1", unitCents: 500, qty: 2, couponOffCents: 50 };
const itemWithoutCoupon: LineItem = { sku: "SKU2", unitCents: 300, qty: 1 };

export const effectiveCouponSpec = defineSpec({
  name: "effectiveCoupon",
  targetFile: "./domain.ts",
  targetExport: "effectiveCoupon",
  fn: effectiveCoupon,
  witnesses: [
    { label: "with-coupon", args: [itemWithCoupon], expected: 50 },
    { label: "without-coupon", args: [itemWithoutCoupon], expected: undefined },
  ],
  properties: [
    {
      label: "returns exact optional couponOffCents field",
      arb: arb.tuple(
        arb.record<LineItem>({
          sku: arb.str({ minLen: 1, maxLen: 8 }),
          unitCents: arb.safeInt({ min: 0, max: 100_000 }),
          qty: arb.safeInt({ min: 0, max: 100 }),
          couponOffCents: arb.option(arb.safeInt({ min: 0, max: 10_000 })),
        }),
      ),
      numRuns: 300,
      check: (out, item) => out === item.couponOffCents,
    },
  ],
});

export const specs = [
  parseOrderIdSpec,
  parsePositiveCentsSpec,
  extractCentsSpec,
  effectiveCouponSpec,
];
