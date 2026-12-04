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
assert.equal(paid.state.kind, "paid");
assert.equal(paid.receipt.orderId, "ord-1001");
assert.equal(paid.receipt.paidCents, 3700n);
assert.equal(paid.receipt.currency, "USD");
assert.equal(paid.remainingCents, 1300n);
assert.equal(paid.remainingLabel, "USD:positive");
assert.equal(paid.readyToShip, true);
assert.equal(PaymentApiKey.reveal(paid.key), "sk_live_alpha_9999");
console.log("[1] Happy checkout:", {
  orderId: paid.receipt.orderId,
  state: paid.state.kind,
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
assert.equal(insufficient.state.kind, "draft");
assert.equal(insufficient.reason, "insufficient funds");
console.log("[2] Insufficient funds rejected:", insufficient);

// 4. Rejected: invalid negative money or empty currency
const badMoney = runCheckout({
  orderId: "ord-1003",
  balanceCents: -10n,
  priceCents: 100n,
  shippingCents: 0n,
  currency: "USD",
  apiKey: keyA,
});
assert.equal(badMoney.kind, "failed");
assert.equal(badMoney.reason, "amount cannot be negative");
console.log("[3] Negative money rejected:", badMoney);

// 5. Finite State Machine transitions (PROVED [P] in state.sound.ts)
const paidOrder: OrderSnapshot = {
  orderId: paid.receipt.orderId,
  state: paid.state,
  paidCents: paid.receipt.paidCents,
  currency: paid.receipt.currency,
};

const shipped = advanceOrder(paidOrder, { kind: "ship" });
assert.equal(shipped.kind, "updated");
assert.equal(shipped.order.state.kind, "shipped");
assert.equal(shipped.readyToShip, false);

const illegalCancel = advanceOrder(shipped.order, { kind: "cancel" });
assert.equal(illegalCancel.kind, "rejected");
assert.equal(illegalCancel.from.kind, "shipped");

const draftCancel = advanceOrder(
  { orderId: "ord-1004", state: { kind: "draft" }, paidCents: 0n, currency: "USD" },
  { kind: "cancel" },
);
assert.equal(draftCancel.kind, "updated");
assert.equal(draftCancel.order.state.kind, "cancelled");
console.log("[4] FSM transitions:", {
  paidToShip: shipped.order.state.kind,
  shippedCancelRejectedFrom: illegalCancel.from.kind,
  draftToCancel: draftCancel.order.state.kind,
});

// 6. Secret Non-Interference ([P]): public audit output is independent of PaymentApiKey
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
console.log("[5] Non-interfering audit summary:", auditA);

// 7. Boundary runtime hardening: rejects malformed/forged untrusted JS input with TypeError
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
  () =>
    (advanceOrder as (a: unknown, b: unknown) => unknown)(
      paidOrder,
      { kind: "hacked" }, // forged union discriminant!
    ),
  TypeError,
);

assert.throws(
  () =>
    (summarizeAudit as (x: unknown) => unknown)({
      orderId: "ord-bad",
      state: { kind: "paid" },
      paidCents: 100n,
      currency: "USD",
      apiKey: keyA,
      extraField: "forged", // extra property rejected!
    }),
  TypeError,
);

// 8. Boundary deep-freeze guarantee on returned objects
assert.equal(Object.isFrozen(paid), true);
assert.equal(Object.isFrozen(paid.receipt), true);
assert.equal(Object.isFrozen(paid.state), true);
assert.throws(() => {
  (paid.receipt as { paidCents: bigint }).paidCents = 0n;
}, TypeError);
console.log("[6] Boundary TypeError checks & deep-freeze verified!");
