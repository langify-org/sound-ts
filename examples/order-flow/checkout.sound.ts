import { Shape, boundary, type Refined } from "sound-ts";
import { PaymentApiKey, approvePayment, type ApprovedPayment } from "./auth.sound.ts";
import {
  addMoney,
  formatCents,
  getCents,
  isNonNeg,
  mkMoney,
  type Currency,
  type NonNeg,
} from "./money.sound.ts";
import { canShip, transition, type OrderEvent, type OrderState } from "./state.sound.ts";

export type CheckoutInput = {
  readonly orderId: string;
  readonly balanceCents: NonNeg;
  readonly priceCents: NonNeg;
  readonly shippingCents: NonNeg;
  readonly currency: Currency;
  readonly apiKey: PaymentApiKey;
};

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

export type OrderSnapshot = {
  readonly orderId: string;
  readonly state: OrderState;
  readonly paidCents: NonNeg;
  readonly currency: Currency;
};

export type AdvanceOutput =
  | { readonly kind: "updated"; readonly order: OrderSnapshot; readonly readyToShip: boolean }
  | { readonly kind: "rejected"; readonly from: OrderState };

const runCheckoutEns = (input: CheckoutInput, res: CheckoutOutput): boolean => {
  if (res.kind === "paid") {
    return (
      res.state === "paid" &&
      res.readyToShip &&
      res.receipt.orderId === input.orderId &&
      res.receipt.paidCents === input.priceCents + input.shippingCents &&
      res.remainingCents + res.receipt.paidCents === input.balanceCents
    );
  }
  return res.state === "draft" && res.reason !== "";
};

export const runCheckout: Refined<(input: CheckoutInput) => CheckoutOutput, typeof runCheckoutEns> =
  boundary(
    [
      Shape.record({
        orderId: Shape.str,
        balanceCents: Shape.refined(Shape.big, isNonNeg),
        priceCents: Shape.refined(Shape.big, isNonNeg),
        shippingCents: Shape.refined(Shape.big, isNonNeg),
        currency: Shape.enum(["USD", "EUR", "JPY"]),
        apiKey: Shape.secret(PaymentApiKey),
      }),
    ],
    (input): CheckoutOutput => {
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
    },
  );

const advanceOrderEns = (order: OrderSnapshot, _event: OrderEvent, res: AdvanceOutput): boolean =>
  res.kind === "updated" ? res.order.orderId === order.orderId : res.from === order.state;

export const advanceOrder: Refined<
  (order: OrderSnapshot, event: OrderEvent) => AdvanceOutput,
  typeof advanceOrderEns
> = boundary(
  [
    Shape.record({
      orderId: Shape.str,
      state: Shape.enum(["draft", "paid", "shipped", "cancelled"]),
      paidCents: Shape.refined(Shape.big, isNonNeg),
      currency: Shape.enum(["USD", "EUR", "JPY"]),
    }),
    Shape.enum(["pay", "ship", "cancel"]),
  ],
  (order, event): AdvanceOutput => {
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
  },
);

export const summarizeAudit = boundary(
  [
    Shape.record({
      orderId: Shape.str,
      state: Shape.enum(["draft", "paid", "shipped", "cancelled"]),
      paidCents: Shape.refined(Shape.big, isNonNeg),
      currency: Shape.enum(["USD", "EUR", "JPY"]),
      apiKey: Shape.secret(PaymentApiKey),
    }),
  ],
  (rec): string => "order=" + rec.orderId + " state=" + rec.state + " currency=" + rec.currency,
);
