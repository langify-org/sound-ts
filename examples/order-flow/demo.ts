import assert from "node:assert/strict";
import { Eff } from "sound-ts";
import { PaymentApiKey } from "./auth.sound.ts";
import {
  advanceOrder,
  runCheckout,
  summarizeAudit,
  type CheckoutInput,
  type OrderSnapshot,
} from "./checkout.sound.ts";
import {
  DbTxShape,
  FraudResShape,
  GatewayResShape,
  LogResShape,
  StockResShape,
  processOrder,
  type OrderCaps,
} from "./service.sound.ts";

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
const auditA = summarizeAudit(shipped.order, keyA);
const auditB = summarizeAudit(shipped.order, keyB);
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
    (summarizeAudit as (a: unknown, b: unknown) => unknown)(
      {
        orderId: "ord-bad",
        state: "paid",
        paidCents: 100n,
        currency: "USD",
        extraField: "forged",
      },
      keyA,
    ),
  TypeError,
);

// 7. Boundary deep-freeze guarantee on returned objects
assert.equal(Object.isFrozen(paid), true);
assert.equal(Object.isFrozen(paid.receipt), true);
assert.throws(() => {
  (paid.receipt as { paidCents: bigint }).paidCents = 0n;
}, TypeError);
console.log("[5] Boundary Shape.refined / Shape.enum TypeError checks & deep-freeze verified!");

// 8. Algebraic Effects (Step 2.5): Cold Eff.do + Eff.par + Eff.bracket + Inbound Shape Quarantine + Eff boundary
const makeOrderCaps = (opts: {
  readonly gatewayMode: "charge" | "decline";
  readonly releasedTxs: string[];
  readonly logEvents: string[];
}): OrderCaps => ({
  fraud: Eff.capability("fraud", FraudResShape, async (req) => ({
    allowed: req.totalCents <= 10000n,
    score: 12n,
  })),
  stock: Eff.capability("stock", StockResShape, async (_req) => ({
    available: true,
    warehouse: "us-east-1",
  })),
  db: Eff.resource(
    "db",
    DbTxShape,
    async (orderId) => ({ txId: `tx-${orderId}` }),
    async (tx) => {
      opts.releasedTxs.push(tx.txId);
    },
  ),
  gateway: Eff.capability("gateway", GatewayResShape, async (req) => {
    // Only the outer JS gateway handler can reveal PaymentApiKey!
    const rawKey = PaymentApiKey.reveal(req.apiKey);
    assert.ok(rawKey.startsWith("sk_live_"));
    if (opts.gatewayMode === "decline") {
      return { kind: "declined", reason: "card-declined" } as const;
    }
    return { kind: "charged", chargeId: `ch-${req.orderId}` } as const;
  }),
  log: Eff.capability("log", LogResShape, (entry) => {
    const line = `${entry.orderId}:${entry.status}:${entry.detail}`;
    opts.logEvents.push(line);
    return line;
  }),
});

const effInputA: CheckoutInput = {
  orderId: "ord-2001",
  balanceCents: 5000n,
  priceCents: 3200n,
  shippingCents: 500n,
  currency: "USD",
  apiKey: keyA,
};
const effInputB: CheckoutInput = { ...effInputA, apiKey: keyB };

// 8a. Happy path with concurrent Eff.par + Eff.bracket guaranteed DB release
const releasedHappy: string[] = [];
const logsHappy: string[] = [];
const effHappy = await Eff.run(
  processOrder(
    effInputA,
    makeOrderCaps({ gatewayMode: "charge", releasedTxs: releasedHappy, logEvents: logsHappy }),
  ),
);
assert.equal(effHappy.kind, "ok");
assert.equal(effHappy.value.kind, "completed");
assert.equal(effHappy.value.chargeId, "ch-ord-2001");
assert.equal(effHappy.value.remainingCents, 1300n);
assert.equal(effHappy.value.warehouse, "us-east-1");
assert.deepEqual(releasedHappy, ["tx-ord-2001"]);
assert.deepEqual(logsHappy, ["ord-2001:completed:tx-ord-2001:ch-ord-2001"]);
console.log("[6] Effectful processOrder happy path:", {
  orderId: effHappy.value.orderId,
  chargeId: effHappy.value.chargeId,
  warehouse: effHappy.value.warehouse,
  releasedTxs: releasedHappy,
});

// 8b. Gateway failure inside Eff.bracket: DB transaction STILL released!
const releasedOnErr: string[] = [];
const logsOnErr: string[] = [];
const effDeclined = await Eff.run(
  processOrder(
    effInputA,
    makeOrderCaps({ gatewayMode: "decline", releasedTxs: releasedOnErr, logEvents: logsOnErr }),
  ),
);
assert.equal(effDeclined.kind, "err");
assert.equal(effDeclined.reason, "gateway-declined:card-declined");
assert.deepEqual(releasedOnErr, ["tx-ord-2001"]);
assert.deepEqual(logsOnErr, ["ord-2001:declined:card-declined"]);
console.log("[7] Effectful bracket cleanup on failure:", {
  reason: effDeclined.reason,
  releasedTxs: releasedOnErr,
});

// 8c. Secret non-interference ([P]) across observable traces (fraud/stock/db/log)
const tracedA = await Eff.runTraced(
  processOrder(
    effInputA,
    makeOrderCaps({ gatewayMode: "charge", releasedTxs: [], logEvents: [] }),
  ),
);
const tracedB = await Eff.runTraced(
  processOrder(
    effInputB,
    makeOrderCaps({ gatewayMode: "charge", releasedTxs: [], logEvents: [] }),
  ),
);
const obsOnly = (trace: typeof tracedA.trace) =>
  trace.filter((ev) => ev.kind !== "ext" || ev.name !== "gateway");
assert.deepEqual(tracedA.outcome, tracedB.outcome);
assert.deepEqual(obsOnly(tracedA.trace), obsOnly(tracedB.trace));
assert.equal(Object.isFrozen(effHappy.value), true);
console.log("[8] Effectful Secret non-interference verified: observable trace events =", obsOnly(tracedA.trace).length);

// 8d. Effectful boundary & inbound Shape quarantine hardening:
// 1. processOrder rejects negative NonNeg balanceCents at entry with TypeError!
const validCaps = makeOrderCaps({ gatewayMode: "charge", releasedTxs: [], logEvents: [] });
assert.throws(
  () =>
    processOrder(
      { ...effInputA, balanceCents: -10n },
      validCaps,
    ),
  TypeError,
);

// 2. processOrder rejects a forged raw capability function in caps with TypeError!
assert.throws(
  () =>
    processOrder(effInputA, {
      ...validCaps,
      fraud: (() => Eff.pure({ allowed: true, score: 0n })) as OrderCaps["fraud"],
    }),
  TypeError,
);

// 3. Ill-typed response from an outer JS capability handler is quarantined into { kind: "err" }
//    and NEVER leaks into service.sound.ts!
const badRespCaps: OrderCaps = {
  ...validCaps,
  fraud: Eff.capability("fraud", FraudResShape, (async () => ({
    allowed: "not-a-boolean",
    score: 12,
  })) as unknown as (req: Parameters<OrderCaps["fraud"]>[0]) => Promise<{ readonly allowed: boolean; readonly score: bigint }>),
};
const quarantined = await Eff.runTraced(processOrder(effInputA, badRespCaps));
assert.equal(quarantined.outcome.kind, "err");
assert.match(quarantined.outcome.reason, /capability 'fraud' returned invalid value/);
assert.equal(quarantined.trace.some((ev) => ev.kind === "ext" && ev.name === "fraud"), false);
console.log("[9] Effectful boundary & inbound Shape quarantine verified:", quarantined.outcome.reason);
