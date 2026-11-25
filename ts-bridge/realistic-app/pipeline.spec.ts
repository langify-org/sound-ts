import { MAX_SAFE_INT, err, ok } from "../src/runtime.ts";
import { arb, defineSpec } from "../src/spec.ts";
import type { LineItem, LinePricingView, OrderStatus } from "./domain.ts";
import {
  applyPricer,
  computeNetTotal,
  priceLineCents,
  scaleNanoLedger,
  summarizeOrderStatus,
} from "./pipeline.ts";

const itemArb = arb.record<LineItem>({
  sku: arb.str({ minLen: 1, maxLen: 6 }),
  unitCents: arb.safeInt({ extraBoundaries: [0, 1, 500, MAX_SAFE_INT] }),
  qty: arb.safeInt({ extraBoundaries: [0, 1, 2, 3, MAX_SAFE_INT] }),
  couponOffCents: arb.option(arb.safeInt({ extraBoundaries: [0, 1, 200, 9999, MAX_SAFE_INT] })),
});

export const applyPricerSpec = defineSpec({
  name: "applyPricer",
  targetFile: "./pipeline.ts",
  targetExport: "applyPricer",
  fn: applyPricer,
  witnesses: [
    {
      label: "basic-pricer-call",
      args: [
        (v: LinePricingView) => v.unitCents + v.qty,
        { sku: "A", unitCents: 100, qty: 3, couponOffCents: 10 },
      ],
      expected: 103,
    },
  ],
  properties: [
    {
      label: "delegates structurally to pricer on unitCents & qty",
      arb: arb.tuple(
        arb.oneOf(
          (v: LinePricingView) => v.unitCents,
          (v: LinePricingView) => v.qty,
        ),
        itemArb,
      ),
      numRuns: 300,
      check: (out, pricer, item) => out === pricer({ unitCents: item.unitCents, qty: item.qty }),
    },
  ],
});

export const priceLineCentsSpec = defineSpec({
  name: "priceLineCents",
  targetFile: "./pipeline.ts",
  targetExport: "priceLineCents",
  fn: priceLineCents,
  witnesses: [
    { label: "with-discount", args: [500, 3, 200], expected: ok(1300) },
    { label: "without-discount", args: [400, 2, undefined], expected: ok(800) },
    { label: "mul-overflow-err", args: [MAX_SAFE_INT, 2, undefined], expected: err("safe_int_overflow") },
    { label: "sub-overflow-err", args: [-MAX_SAFE_INT, 1, 10], expected: err("safe_int_overflow") },
  ],
  properties: [
    {
      label: "matches exact bigint arithmetic within 53-bit SafeInt bounds",
      arb: arb.tuple(arb.safeInt(), arb.safeInt(), arb.option(arb.safeInt())),
      numRuns: 350,
      check: (res, unitCents, qty, discOpt) => {
        const minS = BigInt(-MAX_SAFE_INT);
        const maxS = BigInt(MAX_SAFE_INT);
        const gross = BigInt(unitCents) * BigInt(qty);
        if (gross < minS || gross > maxS) {
          return res.tag === "err" && res.error === "safe_int_overflow";
        }
        const net = gross - BigInt(discOpt ?? 0);
        if (net < minS || net > maxS) {
          return res.tag === "err" && res.error === "safe_int_overflow";
        }
        return res.tag === "ok" && BigInt(res.value) === net;
      },
    },
  ],
});

const smallValidItemArb = arb.record<LineItem>({
  sku: arb.str({ minLen: 1, maxLen: 5 }),
  unitCents: arb.safeInt({ min: 1, max: 100_000, extraBoundaries: [1, 500] }),
  qty: arb.safeInt({ min: 1, max: 100, extraBoundaries: [1, 2, 3] }),
  couponOffCents: arb.option(arb.safeInt({ min: 0, max: 50_000, extraBoundaries: [0, 1, 200] })),
});

export const computeNetTotalSpec = defineSpec({
  name: "computeNetTotal",
  targetFile: "./pipeline.ts",
  targetExport: "computeNetTotal",
  fn: computeNetTotal,
  witnesses: [
    {
      label: "two-items-with-bonus",
      args: [
        [
          { sku: "A", unitCents: 500, qty: 3, couponOffCents: 200 },
          { sku: "B", unitCents: 400, qty: 2 },
        ],
        100,
      ],
      expected: 2000,
    },
    {
      label: "one-cent-unit-and-negative-coupon-filtered",
      args: [
        [
          { sku: "PENNY", unitCents: 1, qty: 1 },
          { sku: "FREE", unitCents: 0, qty: 5 },
          { sku: "NEG", unitCents: 10, qty: 1, couponOffCents: 500 },
        ],
        undefined,
      ],
      expected: 1,
    },
    {
      label: "mul-overflow-falls-back-zero-and-sub-overflow-bonus",
      args: [
        [
          { sku: "OVER", unitCents: MAX_SAFE_INT, qty: 2 },
          { sku: "SUBOVER", unitCents: -MAX_SAFE_INT, qty: 1, couponOffCents: 10 },
          { sku: "KEEP", unitCents: 50, qty: 1 },
        ],
        10,
      ],
      expected: 40,
    },
    {
      label: "sum-overflow-keeps-acc-and-bonus-underflow-zero",
      args: [
        [
          { sku: "BIG1", unitCents: MAX_SAFE_INT, qty: 1 },
          { sku: "BIG2", unitCents: 10, qty: 1 },
        ],
        undefined,
      ],
      expected: MAX_SAFE_INT,
    },
    {
      label: "bonus-sub-overflow-fallback",
      args: [
        [{ sku: "A", unitCents: 10, qty: 1 }],
        -MAX_SAFE_INT,
      ],
      expected: 0,
    },
  ],
  properties: [
    {
      label: "output is always a valid SafeInt integer",
      arb: arb.tuple(arb.array(itemArb, { maxLen: 6 }), arb.option(arb.safeInt())),
      numRuns: 350,
      check: (out) => Number.isInteger(out) && out >= -MAX_SAFE_INT && out <= MAX_SAFE_INT,
    },
    {
      label: "exact conservation law on bounded positive carts",
      arb: arb.tuple(
        arb.array(smallValidItemArb, { maxLen: 6 }),
        arb.option(arb.safeInt({ min: 0, max: 10_000 })),
      ),
      numRuns: 350,
      check: (out, items, bonusOpt) => {
        let sum = 0;
        for (const it of items) {
          const net = it.unitCents * it.qty - (it.couponOffCents ?? 0);
          if (net > 0) sum += net;
        }
        return out === sum - (bonusOpt ?? 0);
      },
    },
  ],
  differentialOracle: {
    label: "bigint-safe oracle over arbitrary SafeInt carts",
    arb: arb.tuple(arb.array(itemArb, { maxLen: 6 }), arb.option(arb.safeInt())),
    numRuns: 300,
    oracle: (items, bonusOpt) => {
      const minB = BigInt(-MAX_SAFE_INT);
      const maxB = BigInt(MAX_SAFE_INT);
      const lineTotals = items.map((it) => {
        const m = BigInt(it.unitCents) * BigInt(it.qty);
        const vt = m >= minB && m <= maxB ? m : 0n;
        const s = vt - BigInt(it.couponOffCents ?? 0);
        return s >= minB && s <= maxB ? s : 0n;
      });
      let acc = 0n;
      for (const cur of lineTotals.filter((c) => c > 0n)) {
        const next = acc + cur;
        acc = next >= minB && next <= maxB ? next : acc;
      }
      const fin = acc - BigInt(bonusOpt ?? 0);
      return fin >= minB && fin <= maxB ? Number(fin) : 0;
    },
  },
});

export const scaleNanoLedgerSpec = defineSpec({
  name: "scaleNanoLedger",
  targetFile: "./pipeline.ts",
  targetExport: "scaleNanoLedger",
  fn: scaleNanoLedger,
  witnesses: [
    { label: "normal-scale", args: [1500, 3n], expected: ok(45000000n) },
    { label: "negative-euclidean", args: [-1, 1n], expected: ok(-10000n) },
    { label: "zero-rate", args: [1234, 0n], expected: ok(0n) },
  ],
  properties: [
    {
      label: "exact arbitrary-precision scaling identity",
      arb: arb.tuple(arb.safeInt(), arb.bigInt()),
      numRuns: 350,
      check: (res, totalCents, rateMilli) =>
        res.tag === "ok" && res.value === BigInt(totalCents) * rateMilli * 10000n,
    },
  ],
});

const statusExhaustiveArb = arb.adt<{ paid: number; refunded: string; pending: number }>({
  paid: arb.oneOf(-5, 0, 1, 999, 1000, 1001),
  refunded: arb.oneOf("", "dup", "partial"),
  pending: arb.oneOf(-1, 0, 1, 50),
});

export const summarizeOrderStatusSpec = defineSpec({
  name: "summarizeOrderStatus",
  targetFile: "./pipeline.ts",
  targetExport: "summarizeOrderStatus",
  fn: summarizeOrderStatus,
  witnesses: [
    { label: "paid-vip-1001", args: [{ tag: "paid", value: 1001 }], expected: "paid_vip" },
    { label: "paid-std-1000", args: [{ tag: "paid", value: 1000 }], expected: "paid_std" },
    { label: "paid-std-1", args: [{ tag: "paid", value: 1 }], expected: "paid_std" },
    { label: "paid-zero-0", args: [{ tag: "paid", value: 0 }], expected: "paid_zero" },
    { label: "paid-zero-neg", args: [{ tag: "paid", value: -3 }], expected: "paid_zero" },
    { label: "refunded-reason", args: [{ tag: "refunded", value: "dup" }], expected: "refunded:dup" },
    { label: "pending-due", args: [{ tag: "pending", value: 1 }], expected: "pending_due" },
    { label: "pending-settled-0", args: [{ tag: "pending", value: 0 }], expected: "pending_settled" },
    { label: "pending-settled-neg", args: [{ tag: "pending", value: -1 }], expected: "pending_settled" },
  ],
  exhaustive: [
    {
      label: "exhaustive across all 3 ADT constructors & threshold boundaries",
      domain: arb.tuple(statusExhaustiveArb),
      check: (out, st) => {
        switch (st.tag) {
          case "paid":
            return st.value <= 0
              ? out === "paid_zero"
              : st.value > 1000
                ? out === "paid_vip"
                : out === "paid_std";
          case "refunded":
            return out === `refunded:${st.value}`;
          case "pending":
            return out === (st.value > 0 ? "pending_due" : "pending_settled");
        }
      },
    },
  ],
  properties: [
    {
      label: "universal partition specification over arbitrary SafeInts and strings",
      arb: arb.tuple(
        arb.adt<{ paid: number; refunded: string; pending: number }>({
          paid: arb.safeInt({ extraBoundaries: [0, 1, 1000, 1001] }),
          refunded: arb.str(),
          pending: arb.safeInt({ extraBoundaries: [-1, 0, 1] }),
        }),
      ),
      numRuns: 300,
      check: (out, st: OrderStatus) => {
        switch (st.tag) {
          case "paid":
            return out === (st.value <= 0 ? "paid_zero" : st.value > 1000 ? "paid_vip" : "paid_std");
          case "refunded":
            return out === `refunded:${st.value}`;
          case "pending":
            return out === (st.value > 0 ? "pending_due" : "pending_settled");
        }
      },
    },
  ],
});

export const specs = [
  applyPricerSpec,
  priceLineCentsSpec,
  computeNetTotalSpec,
  scaleNanoLedgerSpec,
  summarizeOrderStatusSpec,
];
