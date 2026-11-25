import {
  type Effect,
  defineFfi,
  effectBind,
  effectCatch,
  effectFail,
  effectSucceed,
  ffiCall,
  matchResult,
  none,
  safeAdd,
  some,
} from "../src/runtime.ts";
import { type OrderStatus, parseOrderId } from "./domain.ts";
import { computeNetTotal, summarizeOrderStatus } from "./pipeline.ts";

const loadCouponFfi = defineFfi("loadCoupon", (orderKey: string): Effect<number, string> =>
  orderKey === "VIP" ? effectSucceed(200) : effectFail("coupon_service_down"),
);

const publishAuditFfi = defineFfi("publishOrderAudit", (_summary: string): Effect<void, string> =>
  effectSucceed(undefined),
);

/** @layer shell */
export function processCheckout(
  rawOrderId: string,
  unitCents: number,
  qty: number,
): Effect<number, string> {
  return matchResult(
    parseOrderId(rawOrderId),
    (_oid) =>
      effectBind(
        effectCatch(ffiCall(loadCouponFfi, rawOrderId), (_err) => effectSucceed(0)),
        (coupon) => {
          const item = { sku: rawOrderId, unitCents, qty, couponOffCents: some(coupon) };
          const total: number = computeNetTotal([item], none());
          const st: OrderStatus = { tag: "paid", value: total };
          const summary: string = summarizeOrderStatus(st);
          return effectBind(ffiCall(publishAuditFfi, summary), (_u) =>
            effectSucceed(total),
          );
        },
      ),
    (errMsg) => effectFail(errMsg),
  );
}

/** @layer shell */
export function processWithFee(
  rawOrderId: string,
  unitCents: number,
  qty: number,
  feeCents: number,
): Effect<number, string> {
  return effectBind(processCheckout(rawOrderId, unitCents, qty), (subtotal) =>
    matchResult(
      safeAdd(subtotal, feeCents),
      (total) => effectSucceed(total),
      (ovfErr) => effectFail(ovfErr),
    ),
  );
}
