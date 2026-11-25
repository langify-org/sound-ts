// Deliberately flawed PR candidate: passes `tsc --noEmit` strictly,
// yet contains multiple static bugs caught together by SoundTs multi-error linter.
import { type Effect, defineFfi, effectSucceed, ffiCall } from "../src/runtime.ts";
import { type OrderStatus } from "./domain.ts";

const leakMetricsFfi = defineFfi("leakMetrics", (_n: number): Effect<void, string> =>
  effectSucceed(undefined),
);

export function buggyQuickTotal(price: number, qty: number): number {
  const jitter = Math.random();
  return price * qty + jitter;
}

export function buggyStatefulCounter(start: number): number {
  let acc = start;
  acc = start + 1;
  return acc;
}

export function buggyStatusLabel(st: OrderStatus): string {
  switch (st.tag) {
    case "paid":
      return "ok";
    default:
      return "other";
  }
}

export function buggyCoreCallsEffect(n: number): Effect<void, string> {
  if (n < 0) {
    throw new Error("negative");
  }
  return ffiCall(leakMetricsFfi, n);
}

export function buggyForceOrder(raw: unknown): number {
  return (raw as { readonly unitCents: number }).unitCents;
}
