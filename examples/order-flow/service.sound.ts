import {
  Eff,
  Shape,
  boundary,
  type Capability,
  type Data,
  type InferShape,
  type Resource,
} from "sound-ts";
import { approvePayment, type ApprovedPayment, type PaymentApiKey } from "./auth.sound.ts";
import { CheckoutInputShape, type CheckoutInput } from "./checkout.sound.ts";
import {
  addMoney,
  formatCents,
  getCents,
  mkMoney,
  type Currency,
  type NonNeg,
} from "./money.sound.ts";
import { canShip, transition, type OrderState } from "./state.sound.ts";

export type FraudReq = Data<{
  orderId: string;
  totalCents: NonNeg;
  currency: Currency;
}>;

export const FraudResShape = Shape.record({
  allowed: Shape.bool,
  score: Shape.big,
});
export type FraudRes = InferShape<typeof FraudResShape>;

export type StockReq = Data<{
  orderId: string;
  currency: Currency;
}>;

export const StockResShape = Shape.record({
  available: Shape.bool,
  warehouse: Shape.str,
});
export type StockRes = InferShape<typeof StockResShape>;

export const DbTxShape = Shape.record({
  txId: Shape.str,
});
export type DbTx = InferShape<typeof DbTxShape>;

export type GatewayReq = Data<{
  txId: string;
  orderId: string;
  amountCents: NonNeg;
  currency: Currency;
  apiKey: PaymentApiKey;
}>;

export const GatewayResShape = Shape.union("kind", {
  charged: Shape.record({ chargeId: Shape.str }),
  declined: Shape.record({ reason: Shape.str }),
});
export type GatewayRes = InferShape<typeof GatewayResShape>;

export const LogResShape = Shape.str;

export type LogEntry = Data<{
  orderId: string;
  status: string;
  detail: string;
}>;

export type OrderCaps = Data<{
  fraud: Capability<"fraud", FraudReq, FraudRes>;
  stock: Capability<"stock", StockReq, StockRes>;
  db: Resource<"db", string, DbTx>;
  gateway: Capability<"gateway", GatewayReq, GatewayRes>;
  log: Capability<"log", LogEntry, string>;
}>;

export const OrderCapsShape = Shape.capRecord({
  fraud: Shape.cap("fraud", FraudResShape),
  stock: Shape.cap("stock", StockResShape),
  db: Shape.res("db", DbTxShape),
  gateway: Shape.cap("gateway", GatewayResShape),
  log: Shape.cap("log", LogResShape),
});

export type OrderServiceResult = Data<
  | {
      kind: "completed";
      orderId: string;
      state: OrderState;
      chargeId: string;
      receipt: ApprovedPayment;
      remainingCents: NonNeg;
      remainingLabel: string;
      readyToShip: boolean;
      warehouse: string;
    }
  | {
      kind: "rejected";
      state: OrderState;
      reason: string;
    }
>;

export const processOrder = boundary(
  [CheckoutInputShape, OrderCapsShape],
  (
    input: CheckoutInput,
    caps: OrderCaps,
  ): Eff<"fraud" | "stock" | "db" | "gateway" | "log", OrderServiceResult> =>
    Eff.do(function* () {
    const balance = mkMoney(input.balanceCents, input.currency);
    const total = addMoney(
      mkMoney(input.priceCents, input.currency),
      mkMoney(input.shippingCents, input.currency),
    );
    const totalCents = getCents(total);

    const checks = yield* Eff.par(
      caps.fraud({ orderId: input.orderId, totalCents, currency: input.currency }),
      caps.stock({ orderId: input.orderId, currency: input.currency }),
    );

    if (!checks.left.allowed) {
      yield* caps.log({
        orderId: input.orderId,
        status: "rejected",
        detail: "fraud-check-failed",
      });
      return { kind: "rejected", state: "draft", reason: "fraud-check-failed" };
    }

    if (!checks.right.available) {
      yield* caps.log({
        orderId: input.orderId,
        status: "rejected",
        detail: "out-of-stock",
      });
      return { kind: "rejected", state: "draft", reason: "out-of-stock" };
    }

    const decision = approvePayment(input.orderId, balance, total, input.apiKey);
    if (decision.kind === "rejected") {
      yield* caps.log({
        orderId: input.orderId,
        status: "rejected",
        detail: decision.reason,
      });
      return { kind: "rejected", state: "draft", reason: decision.reason };
    }

    const tr = transition("draft", "pay");
    switch (tr.kind) {
      case "err":
        yield* caps.log({
          orderId: input.orderId,
          status: "rejected",
          detail: "invalid-transition",
        });
        return { kind: "rejected", state: "draft", reason: "invalid-transition" };
      case "ok":
        return yield* Eff.bracket(caps.db, input.orderId, (tx) =>
          Eff.do(function* () {
            const gw = yield* caps.gateway({
              txId: tx.txId,
              orderId: input.orderId,
              amountCents: totalCents,
              currency: input.currency,
              apiKey: input.apiKey,
            });
            switch (gw.kind) {
              case "declined":
                yield* caps.log({
                  orderId: input.orderId,
                  status: "declined",
                  detail: gw.reason,
                });
                return yield* Eff.fail("gateway-declined:" + gw.reason);
              case "charged":
                yield* caps.log({
                  orderId: input.orderId,
                  status: "completed",
                  detail: tx.txId + ":" + gw.chargeId,
                });
                return {
                  kind: "completed",
                  orderId: input.orderId,
                  state: tr.next,
                  chargeId: gw.chargeId,
                  receipt: decision.receipt,
                  remainingCents: getCents(decision.remaining),
                  remainingLabel: formatCents(decision.remaining),
                  readyToShip: canShip(tr.next),
                  warehouse: checks.right.warehouse,
                };
            }
          }),
        );
    }
  }),
);
