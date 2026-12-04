import { Shape, boundary, contract } from "sound-ts";
import { PaymentApiKey, approvePayment, type ApprovedPayment } from "./auth.sound.ts";
import { addMoney, formatCents, getCents, parseMoney } from "./money.sound.ts";
import { canShip, transition, type OrderEvent, type OrderState } from "./state.sound.ts";

export type CheckoutInput = {
  readonly orderId: string;
  readonly balanceCents: bigint;
  readonly priceCents: bigint;
  readonly shippingCents: bigint;
  readonly currency: string;
  readonly apiKey: PaymentApiKey;
};

export type CheckoutOutput =
  | {
      readonly kind: "paid";
      readonly state: OrderState;
      readonly receipt: ApprovedPayment;
      readonly remainingCents: bigint;
      readonly remainingLabel: string;
      readonly readyToShip: boolean;
      readonly key: PaymentApiKey;
    }
  | { readonly kind: "failed"; readonly state: OrderState; readonly reason: string };

export type OrderSnapshot = {
  readonly orderId: string;
  readonly state: OrderState;
  readonly paidCents: bigint;
  readonly currency: string;
};

export type AdvanceOutput =
  | { readonly kind: "updated"; readonly order: OrderSnapshot; readonly readyToShip: boolean }
  | { readonly kind: "rejected"; readonly from: OrderState };

export const runCheckoutCore = contract(
  {
    ensures: (input, res) => {
      if (res.kind === "paid") {
        return (
          res.state.kind === "paid" &&
          res.readyToShip &&
          res.receipt.orderId === input.orderId &&
          res.receipt.paidCents === input.priceCents + input.shippingCents &&
          res.remainingCents + res.receipt.paidCents === input.balanceCents
        );
      }
      return res.state.kind === "draft" && res.reason !== "";
    },
  },
  (input: CheckoutInput): CheckoutOutput => {
    const balRes = parseMoney(input.balanceCents, input.currency);
    if (balRes.kind === "err") {
      return { kind: "failed", state: { kind: "draft" }, reason: balRes.reason };
    }
    const priceRes = parseMoney(input.priceCents, input.currency);
    if (priceRes.kind === "err") {
      return { kind: "failed", state: { kind: "draft" }, reason: priceRes.reason };
    }
    const shipRes = parseMoney(input.shippingCents, input.currency);
    if (shipRes.kind === "err") {
      return { kind: "failed", state: { kind: "draft" }, reason: shipRes.reason };
    }
    const total = addMoney(priceRes.value, shipRes.value);
    const decision = approvePayment(input.orderId, balRes.value, total, input.apiKey);
    if (decision.kind === "rejected") {
      return { kind: "failed", state: { kind: "draft" }, reason: decision.reason };
    }
    const tr = transition({ kind: "draft" }, { kind: "pay" });
    if (tr.kind === "err") {
      return { kind: "failed", state: { kind: "draft" }, reason: "invalid transition" };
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

export const runCheckout = boundary(
  [
    Shape.record({
      orderId: Shape.str,
      balanceCents: Shape.big,
      priceCents: Shape.big,
      shippingCents: Shape.big,
      currency: Shape.str,
      apiKey: Shape.secret(PaymentApiKey),
    }),
  ],
  (input): CheckoutOutput => runCheckoutCore(input),
);

export const advanceOrderCore = contract(
  {
    ensures: (order, _event, res) =>
      res.kind === "updated"
        ? res.order.orderId === order.orderId
        : res.from.kind === order.state.kind,
  },
  (order: OrderSnapshot, event: OrderEvent): AdvanceOutput => {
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

export const advanceOrder = boundary(
  [
    Shape.record({
      orderId: Shape.str,
      state: Shape.union("kind", {
        draft: Shape.record({}),
        paid: Shape.record({}),
        shipped: Shape.record({}),
        cancelled: Shape.record({}),
      }),
      paidCents: Shape.big,
      currency: Shape.str,
    }),
    Shape.union("kind", {
      pay: Shape.record({}),
      ship: Shape.record({}),
      cancel: Shape.record({}),
    }),
  ],
  (order, event): AdvanceOutput => advanceOrderCore(order, event),
);

export const summarizeAudit = boundary(
  [
    Shape.record({
      orderId: Shape.str,
      state: Shape.union("kind", {
        draft: Shape.record({}),
        paid: Shape.record({}),
        shipped: Shape.record({}),
        cancelled: Shape.record({}),
      }),
      paidCents: Shape.big,
      currency: Shape.str,
      apiKey: Shape.secret(PaymentApiKey),
    }),
  ],
  (rec): string => "order=" + rec.orderId + " state=" + rec.state.kind + " currency=" + rec.currency,
);
