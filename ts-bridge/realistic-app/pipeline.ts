import {
  type Option,
  type Result,
  matchOption,
  matchResult,
  safeAdd,
  safeDivBig,
  safeIntToInt,
  safeMul,
  safeSub,
} from "../src/runtime.ts";
import {
  type LineItem,
  type LinePricingView,
  type OrderStatus,
  extractCents,
  parsePositiveCents,
} from "./domain.ts";

export function applyPricer(
  pricer: (v: LinePricingView) => number,
  item: LineItem,
): number {
  // Record width + depth subtyping: `LineItem` <: `LinePricingView`
  return pricer(item);
}

export function priceLineCents(
  unitCents: number,
  qty: number,
  discountOpt: Option<number>,
): Result<number, string> {
  return matchResult(
    safeMul(unitCents, qty),
    (gross) => {
      const discount: number = discountOpt ?? 0;
      return safeSub(gross, discount);
    },
    (e) => ({ tag: "err", error: e }),
  );
}

export function computeNetTotal(
  items: readonly LineItem[],
  bonusDiscountOpt: Option<number>,
): number {
  const lineTotals: readonly number[] = items.map((item) => {
    const viewTotal: number = applyPricer(
      (v: LinePricingView): number =>
        matchResult(safeMul(v.unitCents, v.qty), (x) => x, (_e) => 0),
      item,
    );
    const coupon: number = matchOption(item.couponOffCents, (c) => c, () => 0);
    return matchResult(safeSub(viewTotal, coupon), (net) => net, (_e) => 0);
  });

  const sumGross: number = lineTotals
    .filter((cents) => cents > 0)
    .reduce(
      (acc, cur) => matchResult(safeAdd(acc, cur), (next) => next, (_e) => acc),
      0,
    );

  const bonus: number = bonusDiscountOpt ?? 0;
  return matchResult(safeSub(sumGross, bonus), (res) => res, (_e) => 0);
}

export function scaleNanoLedger(totalCents: number, rateMilli: bigint): Result<bigint, string> {
  const baseBig: bigint = safeIntToInt(totalCents);
  const scaled: bigint = baseBig * rateMilli * 1000000n;
  return safeDivBig(scaled, 100n);
}

export function summarizeOrderStatus(st: OrderStatus): string {
  switch (st.tag) {
    case "paid": {
      const cents = st.value;
      return matchResult(
        parsePositiveCents(cents),
        (p) => (extractCents(p) > 1000 ? "paid_vip" : "paid_std"),
        (_err) => "paid_zero",
      );
    }
    case "refunded": {
      const reason = st.value;
      return "refunded:" + reason;
    }
    case "pending": {
      const due = st.value;
      return due > 0 ? "pending_due" : "pending_settled";
    }
  }
}
