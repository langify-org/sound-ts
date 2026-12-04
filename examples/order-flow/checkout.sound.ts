import { Shape, boundary, type InferShape, type Refined } from "sound-ts";
import { PaymentApiKey, approvePayment, type ApprovedPayment } from "./auth.sound.ts";
import {
  CurrencyShape,
  NonNegShape,
  addMoney,
  formatCents,
  getCents,
  mkMoney,
  type NonNeg,
} from "./money.sound.ts";
import {
  OrderEventShape,
  OrderStateShape,
  canShip,
  transition,
  type OrderEvent,
  type OrderState,
} from "./state.sound.ts";

export const CheckoutInputShape = Shape.record({
  orderId: Shape.str,
  balanceCents: NonNegShape,
  priceCents: NonNegShape,
  shippingCents: NonNegShape,
  currency: CurrencyShape,
  apiKey: Shape.secret(PaymentApiKey),
});
export type CheckoutInput = InferShape<typeof CheckoutInputShape>;

export type CheckoutOutput =
  | {
      readonly kind: "paid";
      readonly state: OrderState;
      readonly receipt: ApprovedPayment;
      readonly remainingCents: NonNeg;
      readonly remainingLabel: string;
      readonly readyToShip: boolean;
      readonly key: PaymentApiKey;
    }
  | { readonly kind: "failed"; readonly state: OrderState; readonly reason: string };

export const OrderSnapshotShape = Shape.record({
  orderId: Shape.str,
  state: OrderStateShape,
  paidCents: NonNegShape,
  currency: CurrencyShape,
});
export type OrderSnapshot = InferShape<typeof OrderSnapshotShape>;

export type AdvanceOutput =
  | { readonly kind: "updated"; readonly order: OrderSnapshot; readonly readyToShip: boolean }
  | { readonly kind: "rejected"; readonly from: OrderState };

const runCheckoutEns = (input: CheckoutInput, res: CheckoutOutput): boolean =>
  res.kind === "failed" ||
  (res.receipt.paidCents === input.priceCents + input.shippingCents &&
    res.remainingCents + res.receipt.paidCents === input.balanceCents);

export const runCheckout: Refined<(input: CheckoutInput) => CheckoutOutput, typeof runCheckoutEns> =
  boundary([CheckoutInputShape], (input): CheckoutOutput => {
    const balance = mkMoney(input.balanceCents, input.currency);
    const total = addMoney(
      mkMoney(input.priceCents, input.currency),
      mkMoney(input.shippingCents, input.currency),
    );
    const decision = approvePayment(input.orderId, balance, total, input.apiKey);
    if (decision.kind === "rejected") {
      return { kind: "failed", state: "draft", reason: decision.reason };
    }
    const tr = transition("draft", "pay");
    if (tr.kind === "err") {
      return { kind: "failed", state: "draft", reason: "invalid transition" };
    }
    return {
      kind: "paid",
      state: tr.next,
      receipt: decision.receipt,
      remainingCents: getCents(decision.remaining),
      remainingLabel: formatCents(decision.remaining),
      readyToShip: canShip(tr.next),
      key: decision.key,
    };
  });

const advanceOrderEns = (order: OrderSnapshot, _event: OrderEvent, res: AdvanceOutput): boolean =>
  res.kind === "updated" ? res.order.orderId === order.orderId : res.from === order.state;

export const advanceOrder: Refined<
  (order: OrderSnapshot, event: OrderEvent) => AdvanceOutput,
  typeof advanceOrderEns
> = boundary([OrderSnapshotShape, OrderEventShape], (order, event): AdvanceOutput => {
  const tr = transition(order.state, event);
  if (tr.kind === "ok") {
    return {
      kind: "updated",
      order: {
        orderId: order.orderId,
        state: tr.next,
        paidCents: order.paidCents,
        currency: order.currency,
      },
      readyToShip: canShip(tr.next),
    };
  }
  return { kind: "rejected", from: tr.from };
});

export const summarizeAudit = boundary(
  [OrderSnapshotShape, Shape.secret(PaymentApiKey)],
  (order, _apiKey): string =>
    "order=" + order.orderId + " state=" + order.state + " currency=" + order.currency,
);
