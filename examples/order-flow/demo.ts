import assert from "node:assert/strict";
import { PaymentApiKey } from "./auth.sound.ts";
import {
  advanceOrder,
  runCheckout,
  summarizeAudit,
  type OrderSnapshot,
} from "./checkout.sound.ts";

// 1. Secret concealment (only available in outer JS/TS, never inside *.sound.ts)
const keyA = PaymentApiKey.conceal("sk_live_alpha_9999");
const keyB = PaymentApiKey.conceal("sk_live_beta_0000");

// 2. Happy path checkout: balance=5000c, price=3200c, shipping=500c -> remaining=1300c
const paid = runCheckout({
  orderId: "ord-1001",
  balanceCents: 5000n,
  priceCents: 3200n,
  shippingCents: 500n,
  currency: "USD",
  apiKey: keyA,
});

assert.equal(paid.kind, "paid");
assert.equal(paid.state, "paid");
assert.equal(paid.receipt.orderId, "ord-1001");
assert.equal(paid.receipt.paidCents, 3700n);
assert.equal(paid.receipt.currency, "USD");
assert.equal(paid.remainingCents, 1300n);
assert.equal(paid.remainingLabel, "USD:positive");
assert.equal(paid.readyToShip, true);
assert.equal(PaymentApiKey.reveal(paid.key), "sk_live_alpha_9999");
console.log("[1] Happy checkout:", {
  orderId: paid.receipt.orderId,
  state: paid.state,
  paidCents: paid.receipt.paidCents,
  remainingCents: paid.remainingCents,
  remainingLabel: paid.remainingLabel,
  readyToShip: paid.readyToShip,
});

// 3. Rejected: insufficient funds (balance=1000c < price+shipping=3700c)
const insufficient = runCheckout({
  orderId: "ord-1002",
  balanceCents: 1000n,
  priceCents: 3200n,
  shippingCents: 500n,
  currency: "USD",
  apiKey: keyA,
});
assert.equal(insufficient.kind, "failed");
assert.equal(insufficient.state, "draft");
assert.equal(insufficient.reason, "insufficient funds");
console.log("[2] Insufficient funds rejected:", insufficient);

// 4. Finite State Machine transitions (PROVED [P] in state.sound.ts)
const paidOrder: OrderSnapshot = {
  orderId: paid.receipt.orderId,
  state: paid.state,
  paidCents: paid.receipt.paidCents,
  currency: paid.receipt.currency,
};

const shipped = advanceOrder(paidOrder, "ship");
assert.equal(shipped.kind, "updated");
assert.equal(shipped.order.state, "shipped");
assert.equal(shipped.readyToShip, false);

const illegalCancel = advanceOrder(shipped.order, "cancel");
assert.equal(illegalCancel.kind, "rejected");
assert.equal(illegalCancel.from, "shipped");

const draftCancel = advanceOrder(
  { orderId: "ord-1004", state: "draft", paidCents: 0n, currency: "USD" },
  "cancel",
);
assert.equal(draftCancel.kind, "updated");
assert.equal(draftCancel.order.state, "cancelled");
console.log("[3] FSM transitions:", {
  paidToShip: shipped.order.state,
  shippedCancelRejectedFrom: illegalCancel.from,
  draftToCancel: draftCancel.order.state,
});

// 5. Secret Non-Interference ([P]): public audit output is independent of PaymentApiKey
const auditA = summarizeAudit({
  orderId: shipped.order.orderId,
  state: shipped.order.state,
  paidCents: shipped.order.paidCents,
  currency: shipped.order.currency,
  apiKey: keyA,
});
const auditB = summarizeAudit({
  orderId: shipped.order.orderId,
  state: shipped.order.state,
  paidCents: shipped.order.paidCents,
  currency: shipped.order.currency,
  apiKey: keyB,
});
assert.equal(auditA, auditB);
assert.equal(auditA, "order=ord-1001 state=shipped currency=USD");
console.log("[4] Non-interfering audit summary:", auditA);

// 6. Boundary runtime hardening: rejects negative NonNeg, unknown Currency, wrong types & extra fields with TypeError
assert.throws(
  () =>
    runCheckout({
      orderId: "ord-neg",
      balanceCents: -10n, // rejected ONCE at boundary via Shape.refined(Shape.big, isNonNeg)!
      priceCents: 100n,
      shippingCents: 0n,
      currency: "USD",
      apiKey: keyA,
    }),
  TypeError,
);

assert.throws(
  () =>
    (runCheckout as (x: unknown) => unknown)({
      orderId: "ord-cur",
      balanceCents: 5000n,
      priceCents: 100n,
      shippingCents: 0n,
      currency: "BTC", // rejected ONCE at boundary via Shape.enum!
      apiKey: keyA,
    }),
  TypeError,
);

assert.throws(
  () =>
    (runCheckout as (x: unknown) => unknown)({
      orderId: "ord-bad",
      balanceCents: 5000, // JS number instead of bigint!
      priceCents: 100n,
      shippingCents: 0n,
      currency: "USD",
      apiKey: keyA,
    }),
  TypeError,
);

assert.throws(
  () => (advanceOrder as (a: unknown, b: unknown) => unknown)(paidOrder, "hacked"),
  TypeError,
);

assert.throws(
  () =>
    (summarizeAudit as (x: unknown) => unknown)({
      orderId: "ord-bad",
      state: "paid",
      paidCents: 100n,
      currency: "USD",
      apiKey: keyA,
      extraField: "forged",
    }),
  TypeError,
);

// 7. Boundary deep-freeze guarantee on returned objects
assert.equal(Object.isFrozen(paid), true);
assert.equal(Object.isFrozen(paid.receipt), true);
assert.throws(() => {
  (paid.receipt as { paidCents: bigint }).paidCents = 0n;
}, TypeError);
console.log("[5] Boundary Shape.refined / Shape.enum TypeError checks & deep-freeze verified!");
