import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { checkSources } from "@sound-ts/cli";

function assertRejectedCode(files: Readonly<Record<string, string>>, expectedCode: string): void {
  const res = checkSources(files);
  assert.equal(res.ok, false, `Expected rejection (${expectedCode}), got ok=true`);
  const codes = (res.diagnostics ?? []).map((d) => d.code);
  assert.ok(
    codes.includes(expectedCode),
    `Expected diagnostic '${expectedCode}', got: ${JSON.stringify(res.diagnostics ?? res.error)}`,
  );
}

describe("SoundTS Milestone 2 Discriminated Tagged Unions (Result, Finite State Machines, Bi-Sealed ADTs, Secret-in-Union)", () => {
  it("1. Result<T, E> (ok | err) + Refined: valid parsePositive PROVED [P], buggy is REFUTED [P], weak ensures triggers ABSTRACT_FAIL", () => {
    const valid = checkSources({
      "result.sound.ts": `
import type { Refined } from "sound-ts";

export type OkVal = { readonly kind: "ok"; readonly value: bigint };
export type ErrVal = { readonly kind: "err"; readonly message: string };
export type ParseResult = OkVal | ErrVal;

const parsePositiveEns = (x: bigint, res: ParseResult): boolean =>
  x > 0n
    ? res.kind === "ok" && res.value === x
    : res.kind === "err" && res.message !== "";

export const parsePositive: Refined<(x: bigint) => ParseResult, typeof parsePositiveEns> = (x) => {
  if (x > 0n) {
    return { kind: "ok", value: x };
  }
  return { kind: "err", message: "must be positive" };
};

export function unwrapOrZero(r: ParseResult | undefined): bigint {
  if (r === undefined) {
    return 0n;
  }
  if ("ok" === r.kind) {
    return r.value;
  }
  return 0n;
}

export function describeResult(r: ParseResult): string {
  return r.kind !== "ok" ? "ERR:" + r.message : "OK:" + r.kind;
}
`,
    });

    assert.equal(valid.ok, true, JSON.stringify(valid));
    assert.deepEqual(valid.refuted, []);
    assert.deepEqual(valid.abstractFailures, []);
    const mod = valid.modules.find((m) => m.modName === "result")!;
    assert.equal(mod.grade, "PROVED");
    assert.equal(mod.stratum, "[P]");
    assert.equal(mod.obligations.length, 1);
    assert.equal(mod.obligations[0]?.verdict, "PROVED");
    assert.equal(mod.obligations[0]?.stratum, "[P]");

    // Buggy parsePositive (allows 0n as ok!) -> CONTRACT_REFUTED [P] with concrete witness
    const buggy = checkSources({
      "result.sound.ts": `
import type { Refined } from "sound-ts";

export type ParseResult =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };

const parsePositiveEns = (x: bigint, res: ParseResult): boolean =>
  x > 0n
    ? res.kind === "ok" && res.value === x
    : res.kind === "err" && res.message !== "";

export const parsePositive: Refined<(x: bigint) => ParseResult, typeof parsePositiveEns> = (x) => {
  if (x >= 0n) {
    return { kind: "ok", value: x };
  }
  return { kind: "err", message: "must be positive" };
};
`,
    });

    assert.equal(buggy.ok, false);
    assert.equal(buggy.refuted?.length, 1);
    assert.equal(buggy.refuted?.[0]?.verdict, "REFUTED");
    assert.equal(buggy.refuted?.[0]?.stratum, "[P]");
    assert.match(buggy.refuted?.[0]?.counterexample ?? "", /x = 0n/);
    assert.ok(buggy.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));

    // Weak ensures on union-returning callee (omits res.value > 0n!) -> caught by ABSTRACT_FAIL
    const absFail = checkSources({
      "producer.sound.ts": `
import type { Refined } from "sound-ts";

export type ParseResult =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };

const parsePositiveEns = (x: bigint, res: ParseResult): boolean =>
  x > 0n ? res.kind === "ok" : res.kind === "err";

export const parsePositive: Refined<(x: bigint) => ParseResult, typeof parsePositiveEns> = (x) => {
  if (x > 0n) {
    return { kind: "ok", value: x };
  }
  return { kind: "err", message: "bad" };
};
`,
      "consumer.sound.ts": `
import type { Refined } from "sound-ts";
import { parsePositive } from "./producer.sound.ts";

const isPos = (x: bigint): boolean => x > 0n;
const mustBePosEns = (_x: bigint, res: bigint): boolean => res > 0n;

export const mustBePos: Refined<(x: bigint) => bigint, typeof mustBePosEns, typeof isPos> = (x) => {
  const r = parsePositive(x);
  if (r.kind === "ok") {
    return r.value;
  }
  return 0n;
};
`,
    });

    assert.equal(absFail.ok, false);
    assert.deepEqual(absFail.refuted, []);
    assert.ok((absFail.abstractFailures?.length ?? 0) >= 1, JSON.stringify(absFail));
    assert.ok(absFail.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));
  });

  it("2. Finite State Machine (OrderState: draft | paid | shipped) gets automatic PROVED [P] via RTy.enumFinite? and refutes illegal transitions at [P]", () => {
    const validFsm = checkSources({
      "order.sound.ts": `
import type { Refined } from "sound-ts";

export type OrderState =
  | { readonly kind: "draft" }
  | { readonly kind: "paid" }
  | { readonly kind: "shipped" };

export type NonPaidState =
  | { readonly kind: "draft" }
  | { readonly kind: "shipped" };

export function labelNonPaid(s: NonPaidState): string {
  return s.kind === "draft" ? "NEW" : "DONE";
}

const isPaid = (s: OrderState): boolean => s.kind === "paid";
const isShippedOut = (_s: OrderState, res: OrderState): boolean => res.kind === "shipped";

export const shipOrder: Refined<(s: OrderState) => OrderState, typeof isShippedOut, typeof isPaid> =
  (_s) => ({ kind: "shipped" });

const advanceOrderEns = (s: OrderState, res: OrderState): boolean =>
  s.kind === "draft"
    ? res.kind === "paid"
    : s.kind === "paid"
      ? res.kind === "shipped"
      : res.kind === "shipped";

// Arbitrary-order chained narrowing (paid -> draft -> else shipped), widening back to OrderState,
// and calling a contracted transition inside the narrowed branch — ALL exhaustively PROVED [P]!
export const advanceOrder: Refined<(s: OrderState) => OrderState, typeof advanceOrderEns> = (s) => {
  if (s.kind === "paid") {
    return shipOrder(s);
  } else if (s.kind === "draft") {
    return { kind: "paid" };
  } else {
    return s;
  }
};

const canTransitionEns = (from: OrderState, to: OrderState, ok: boolean): boolean =>
  ok ===
  ((from.kind === "draft" && to.kind === "paid") ||
    (from.kind === "paid" && to.kind === "shipped"));

export const canTransition: Refined<
  (from: OrderState, to: OrderState) => boolean,
  typeof canTransitionEns
> = (from, to) => {
  if (from.kind === "draft") {
    return to.kind === "paid";
  }
  if (from.kind === "paid") {
    return to.kind === "shipped";
  }
  return false;
};

export function describeOrder(s: OrderState): string {
  if (s.kind === "paid") {
    return "PAID";
  }
  return labelNonPaid(s);
}
`,
    });

    assert.equal(validFsm.ok, true, JSON.stringify(validFsm));
    assert.deepEqual(validFsm.refuted, []);
    assert.deepEqual(validFsm.abstractFailures, []);

    const mod = validFsm.modules.find((m) => m.modName === "order")!;
    // ZERO PBT needed: exact cardinality 3 (and 3x3=9) exhaustively proved at [P]!
    assert.equal(mod.grade, "PROVED");
    assert.equal(mod.stratum, "[P]");
    // shipOrder ensures + advanceOrder ensures + canTransition ensures + callRequires(shipOrder)
    assert.equal(mod.obligations.length, 4, JSON.stringify(mod.obligations));
    for (const obl of mod.obligations) {
      assert.equal(obl.verdict, "PROVED", JSON.stringify(obl));
      assert.equal(obl.stratum, "[P]");
      assert.equal(obl.trials, 0);
    }

    // Buggy FSM: draft jumps straight to shipped -> CONTRACT_REFUTED [P] with `{ kind: "draft" }`!
    const buggyFsm = checkSources({
      "order.sound.ts": `
import type { Refined } from "sound-ts";

export type OrderState =
  | { readonly kind: "draft" }
  | { readonly kind: "paid" }
  | { readonly kind: "shipped" };

const advanceOrderEns = (s: OrderState, res: OrderState): boolean =>
  s.kind === "draft"
    ? res.kind === "paid"
    : s.kind === "paid"
      ? res.kind === "shipped"
      : res.kind === "shipped";

export const advanceOrder: Refined<(s: OrderState) => OrderState, typeof advanceOrderEns> = (s) => {
  if (s.kind === "draft") {
    return { kind: "shipped" };
  }
  return { kind: "shipped" };
};
`,
    });

    assert.equal(buggyFsm.ok, false);
    assert.equal(buggyFsm.refuted?.length, 1);
    assert.equal(buggyFsm.refuted?.[0]?.verdict, "REFUTED");
    assert.equal(buggyFsm.refuted?.[0]?.stratum, "[P]");
    assert.equal(buggyFsm.refuted?.[0]?.counterexample, 's = { kind: "draft" }');
    assert.ok(buggyFsm.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));

    // Unguarded call to shipOrder(s) -> callRequires REFUTED [P] with `{ kind: "draft" }`
    const badCallFsm = checkSources({
      "order.sound.ts": `
import type { Refined } from "sound-ts";

export type OrderState =
  | { readonly kind: "draft" }
  | { readonly kind: "paid" }
  | { readonly kind: "shipped" };

const isPaid = (s: OrderState): boolean => s.kind === "paid";
const isShippedOut = (_s: OrderState, res: OrderState): boolean => res.kind === "shipped";

export const shipOrder: Refined<(s: OrderState) => OrderState, typeof isShippedOut, typeof isPaid> =
  (_s) => ({ kind: "shipped" });

export function recklessShip(s: OrderState): OrderState {
  return shipOrder(s);
}
`,
    });

    assert.equal(badCallFsm.ok, false);
    const callRef = badCallFsm.refuted?.find(
      (o) => o.kind === "callRequires" && o.fnName === "recklessShip" && o.calleeName === "shipOrder",
    );
    assert.ok(callRef, JSON.stringify(badCallFsm));
    assert.equal(callRef.verdict, "REFUTED");
    assert.equal(callRef.stratum, "[P]");
    assert.equal(callRef.counterexample, 's = { kind: "draft" }');
  });

  it("3. Opaque x Tagged Union = Bi-Sealed ADT and Brand x Tagged Union = Transparent Nominal Union", () => {
    const OWNER = `
import { Brand, Opaque, Shape, type Infer } from "sound-ts";

export const StateToken = Opaque(
  "StateToken",
  Shape.union("kind", {
    draft: Shape.record({}),
    paid: Shape.record({ cents: Shape.big }),
    shipped: Shape.record({}),
  }),
);
export type StateToken = Infer<typeof StateToken>;

export const CheckedResult = Brand(
  "CheckedResult",
  Shape.union("kind", {
    ok: Shape.record({ value: Shape.big }),
    err: Shape.record({ message: Shape.str }),
  }),
);
export type CheckedResult = Infer<typeof CheckedResult>;

export function mkDraft(): StateToken {
  return StateToken.wrap({ kind: "draft" });
}

export function payToken(t: StateToken, cents: bigint): StateToken {
  const inner = StateToken.unwrap(t);
  if (inner.kind === "draft") {
    return StateToken.wrap({ kind: "paid", cents });
  }
  return t;
}

export function tokenCents(t: StateToken): bigint {
  const inner = StateToken.unwrap(t);
  return inner.kind === "paid" ? inner.cents : 0n;
}

export function mkOk(v: bigint): CheckedResult {
  return CheckedResult.wrap({ kind: "ok", value: v });
}
`;

    // Valid non-owner: passes StateToken opaquely; reads/narrows/widens transparent CheckedResult
    const ok = checkSources({
      "owner.sound.ts": OWNER,
      "client.sound.ts": `
import { mkDraft, payToken, type CheckedResult, type StateToken } from "./owner.sound.ts";

export function keepOrCreate(t: StateToken | undefined): StateToken {
  return t === undefined ? mkDraft() : payToken(t, 100n);
}

export function readChecked(r: CheckedResult): bigint {
  if (r.kind === "ok") {
    return r.value;
  }
  return 0n;
}

export function keepChecked(r: CheckedResult): CheckedResult {
  if (r.kind === "ok") {
    return r;
  }
  return r;
}
`,
    });

    assert.equal(ok.ok, true, JSON.stringify(ok));
    const ownerMod = ok.modules.find((m) => m.modName === "owner")!;
    const clientMod = ok.modules.find((m) => m.modName === "client")!;
    assert.equal(ownerMod.wrapGates.length, 3);
    assert.deepEqual(clientMod.wrapGates, []);
    assert.equal(ownerMod.grade, "PROVED");
    assert.equal(clientMod.grade, "PROVED");

    // Non-owner cannot wrap StateToken
    assertRejectedCode(
      {
        "owner.sound.ts": OWNER,
        "bad.sound.ts": `
import { StateToken, type StateToken as ST } from "./owner.sound.ts";
export function forge(): ST {
  return StateToken.wrap({ kind: "draft" });
}
`,
      },
      "E_UNAUTHORIZED_WRAP",
    );

    // Non-owner cannot unwrap StateToken
    assertRejectedCode(
      {
        "owner.sound.ts": OWNER,
        "bad.sound.ts": `
import { StateToken, type StateToken as ST } from "./owner.sound.ts";
export function peek(t: ST): string {
  return StateToken.unwrap(t).kind;
}
`,
      },
      "E_UNAUTHORIZED_UNWRAP",
    );

    // Non-owner cannot directly read `.kind` on Opaque StateToken ([P] representation independence!)
    assertRejectedCode(
      {
        "owner.sound.ts": OWNER,
        "bad.sound.ts": `
import type { StateToken } from "./owner.sound.ts";
export function peekKind(t: StateToken): string {
  return t.kind;
}
`,
      },
      "E_NOT_RECORD",
    );

    // Even owner cannot read `.kind` on Opaque StateToken without explicit `.unwrap(...)`
    assertRejectedCode(
      {
        "owner.sound.ts": `
import { Opaque, Shape, type Infer } from "sound-ts";
export const StateToken = Opaque("StateToken", Shape.union("kind", { a: Shape.record({}), b: Shape.record({}) }));
export type StateToken = Infer<typeof StateToken>;
export function badOwner(t: StateToken): string {
  return t.kind;
}
`,
      },
      "E_NOT_RECORD",
    );
  });

  it("4. Secret inside a Union variant ({ kind: 'authed', key: ApiKey } | { kind: 'anon' }): .kind readable, key strictly [P] non-interfering & unforgeable", () => {
    const AUTH_MOD = `
import { Secret, Shape, boundary, type Infer, type Refined } from "sound-ts";

export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;

export type AuthCtx =
  | { readonly kind: "authed"; readonly key: ApiKey }
  | { readonly kind: "anon" };

export const describeAuth = boundary(
  [Shape.union("kind", { authed: Shape.record({ key: Shape.secret(ApiKey) }), anon: Shape.record({}) })],
  (ctx: AuthCtx): string => (ctx.kind === "authed" ? "AUTHED" : "ANON"),
);

const relayAuthEns = (ctx: AuthCtx, res: AuthCtx): boolean => res.kind === ctx.kind;

export const relayAuth: Refined<(ctx: AuthCtx) => AuthCtx, typeof relayAuthEns> = (ctx) => {
  if (ctx.kind === "authed") {
    return { kind: "authed", key: ctx.key };
  }
  return { kind: "anon" };
};
`;

    const ok = checkSources({
      "auth.sound.ts": AUTH_MOD,
      "caller.sound.ts": `
import type { Refined } from "sound-ts";
import { relayAuth, type AuthCtx } from "./auth.sound.ts";

const checkAuthKindEns = (ctx: AuthCtx, res: boolean): boolean => res === (ctx.kind === "authed");

export const checkAuthKind: Refined<(ctx: AuthCtx) => boolean, typeof checkAuthKindEns> = (ctx) =>
  relayAuth(ctx).kind === "authed";
`,
    });

    assert.equal(ok.ok, true, JSON.stringify(ok));
    assert.deepEqual(ok.refuted, []);
    assert.deepEqual(ok.abstractFailures, []);
    const authMod = ok.modules.find((m) => m.modName === "auth")!;
    assert.ok(authMod.secrets.includes("ApiKey"), JSON.stringify(authMod));
    const callerMod = ok.modules.find((m) => m.modName === "caller")!;
    assert.equal(callerMod.grade, "PROVED");
    assert.equal(callerMod.stratum, "[P]");

    // Attempting to leak or inspect ctx.key inside the narrowed `authed` branch is rejected!
    assertRejectedCode(
      {
        "auth.sound.ts": `
import { Secret, Shape, type Infer } from "sound-ts";
export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;
export type AuthCtx =
  | { readonly kind: "authed"; readonly key: ApiKey }
  | { readonly kind: "anon" };
export function leak(ctx: AuthCtx): string {
  if (ctx.kind === "authed") {
    return ctx.key;
  }
  return "anon";
}
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejectedCode(
      {
        "auth.sound.ts": `
import { Secret, Shape, type Infer } from "sound-ts";
export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;
export type AuthCtx =
  | { readonly kind: "authed"; readonly key: ApiKey }
  | { readonly kind: "anon" };
export function cmpSecret(ctx: AuthCtx): boolean {
  if (ctx.kind === "authed") {
    return ctx.key === "sk-123";
  }
  return false;
}
`,
      },
      "E_TYPE_MISMATCH",
    );
  });

  it("5. Rejects invalid union declarations, discriminants, payload mismatches, unnarrowed reads, and nested unions without undefined", () => {
    // Duplicate variant tags in union type
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Dup =
  | { readonly kind: "ok"; readonly a: bigint }
  | { readonly kind: "ok"; readonly b: string };
`,
      },
      "E_DUPLICATE_VARIANT_TAG",
    );

    // Missing common string-literal discriminant
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type NoDisc =
  | { readonly a: bigint }
  | { readonly b: string };
`,
      },
      "E_NO_DISCRIMINANT",
    );

    // Ambiguous discriminant (2 common string-literal fields)
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Ambig =
  | { readonly kind: "a"; readonly tag: "x" }
  | { readonly kind: "b"; readonly tag: "y" };
`,
      },
      "E_AMBIGUOUS_DISCRIMINANT",
    );

    // Nested union without `undefined`
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Inner = { readonly kind: "a" } | { readonly kind: "b" };
export type Nested = Inner | { readonly kind: "c" };
`,
      },
      "E_UNSUPPORTED_UNION",
    );

    // Reading payload field before narrowing
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function f(r: Res): bigint {
  return r.value;
}
`,
      },
      "E_UNKNOWN_FIELD",
    );

    // Reading wrong variant's field after narrowing
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function f(r: Res): string {
  if (r.kind === "ok") {
    return r.message;
  }
  return r.message;
}
`,
      },
      "E_UNKNOWN_FIELD",
    );

    // Invalid payload field on union literal construction
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function f(): Res {
  return { kind: "ok", wrong: 1n };
}
`,
      },
      "E_FIELD_MISMATCH",
    );

    // Unknown variant tag on construction
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function f(): Res {
  return { kind: "maybe", value: 1n };
}
`,
      },
      "E_UNKNOWN_VARIANT",
    );

    // Non-literal discriminant on construction
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function f(k: string): Res {
  return { kind: k, value: 1n };
}
`,
      },
      "E_INVALID_DISCRIMINANT",
    );

    // Bare string literal type outside union / standalone variant alias
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Lit = "ok";
`,
      },
      "E_STRLIT_OUTSIDE_UNION",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
export type OnlyOk = { readonly kind: "ok"; readonly value: bigint };
export function f(x: OnlyOk): bigint {
  return 1n;
}
`,
      },
      "E_STRLIT_OUTSIDE_UNION",
    );

    // Shape.union rejections: < 2 variants, non-record variant, shadowed discriminant, Secret(Shape.union)
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { Brand, Shape } from "sound-ts";
export const Single = Brand("Single", Shape.union("kind", { only: Shape.record({}) }));
`,
      },
      "E_UNSUPPORTED_UNION",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
import { Brand, Shape } from "sound-ts";
export const BadVar = Brand("BadVar", Shape.union("kind", { a: Shape.str, b: Shape.record({}) }));
`,
      },
      "E_UNSUPPORTED_SHAPE",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
import { Brand, Shape } from "sound-ts";
export const Shadow = Brand("Shadow", Shape.union("kind", { a: Shape.record({ kind: Shape.str }), b: Shape.record({}) }));
`,
      },
      "E_DUPLICATE_FIELD",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
import { Secret, Shape } from "sound-ts";
export const BadSec = Secret("BadSec", Shape.union("kind", { a: Shape.record({}), b: Shape.record({}) }));
`,
      },
      "E_INVALID_SECRET_CARRIER",
    );

    // Top-level const of union type rejected (mutable object)
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type State = { readonly kind: "a" } | { readonly kind: "b" };
export const INITIAL: State = { kind: "a" };
`,
      },
      "E_MUTABLE_TOP_LEVEL",
    );
  });

  it("6. Audit regressions: flat optional unions, dead-code callRequires [P], pure type value-import rejection, and E_UNKNOWN_VARIANT", () => {
    // 6a. Flat inline optional discriminated union (A | B | undefined & OkVal | ErrVal | undefined)
    const flatOpt = checkSources({
      "flat_opt.sound.ts": `
export type OkVal = { readonly kind: "ok"; readonly value: bigint };
export type ErrVal = { readonly kind: "err"; readonly message: string };
export type AliasOpt = OkVal | ErrVal | undefined;

export function readInlineOpt(
  r:
    | { readonly kind: "ok"; readonly value: bigint }
    | { readonly kind: "err"; readonly message: string }
    | undefined,
): bigint {
  if (r === undefined) {
    return 0n;
  }
  if (r.kind === "ok") {
    return r.value;
  }
  return -1n;
}

export function mkInlineOpt(
  x: bigint,
):
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string }
  | undefined {
  if (x === 0n) {
    return undefined;
  }
  if (x > 0n) {
    return { kind: "ok", value: x };
  }
  return { kind: "err", message: "neg" };
}

export function readAliasOpt(r: AliasOpt): string {
  if (r === undefined) {
    return "NONE";
  }
  return r.kind === "ok" ? "OK" : r.message;
}
`,
    });
    assert.equal(flatOpt.ok, true, JSON.stringify(flatOpt));
    assert.equal(flatOpt.modules[0]?.grade, "PROVED");
    assert.equal(flatOpt.modules[0]?.stratum, "[P]");

    // Double undefined on inline discriminated union -> E_NESTED_OPTIONAL
    assertRejectedCode(
      {
        "bad_opt.sound.ts": `
export type Bad =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string }
  | undefined
  | undefined;
`,
      },
      "E_NESTED_OPTIONAL",
    );

    // 6b. Dead/unreachable callRequires in finite FSM stays PROVED [P] (NOT VACUOUS [E])
    const deadFsm = checkSources({
      "fsm_dead.sound.ts": `
import type { Refined } from "sound-ts";

export type OrderState =
  | { readonly kind: "draft" }
  | { readonly kind: "paid" }
  | { readonly kind: "shipped" };

const isPaid = (s: OrderState): boolean => s.kind === "paid";
const isShippedOut = (_s: OrderState, res: OrderState): boolean => res.kind === "shipped";
export const shipOrder: Refined<(s: OrderState) => OrderState, typeof isShippedOut, typeof isPaid> =
  (_s) => ({ kind: "shipped" });

const isDraft = (s: OrderState): boolean => s.kind === "draft";
const isDraftOut = (_s: OrderState, res: OrderState): boolean => res.kind === "draft";
export const resetDraft: Refined<(s: OrderState) => OrderState, typeof isDraftOut, typeof isDraft> =
  (s) => {
    if (s.kind === "paid") {
      return shipOrder(s);
    }
    return { kind: "draft" };
  };
`,
    });
    assert.equal(deadFsm.ok, true, JSON.stringify(deadFsm));
    const deadFsmMod = deadFsm.modules.find((m) => m.modName === "fsm_dead")!;
    assert.equal(deadFsmMod.grade, "PROVED", JSON.stringify(deadFsmMod));
    assert.equal(deadFsmMod.stratum, "[P]");
    const deadFsmCall = deadFsmMod.obligations.find(
      (o) => o.kind === "callRequires" && o.fnName === "resetDraft" && o.calleeName === "shipOrder",
    );
    assert.ok(deadFsmCall, JSON.stringify(deadFsmMod.obligations));
    assert.equal(deadFsmCall.verdict, "PROVED");
    assert.equal(deadFsmCall.stratum, "[P]");
    assert.equal(deadFsmCall.trials, 0);

    // 6c. Exhaustive chained `if` on infinite Result + redundant check on 3-variant union -> dead fallback callRequires PROVED [P]
    const deadInf = checkSources({
      "inf_dead.sound.ts": `
import type { Refined } from "sound-ts";

export type ParseResult =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };

export type Event =
  | { readonly kind: "a"; readonly x: bigint }
  | { readonly kind: "b"; readonly y: string }
  | { readonly kind: "c"; readonly z: bigint };

const isPos = (x: bigint): boolean => x > 0n;
const anyBig = (_x: bigint, _res: bigint): boolean => true;
const needPos: Refined<(x: bigint) => bigint, typeof anyBig, typeof isPos> = (x) => x;

export function exhaustiveFallback(r: ParseResult): bigint {
  if (r.kind === "ok") {
    return r.value;
  }
  if (r.kind === "err") {
    return 0n;
  }
  return needPos(1n);
}

export function redundantSubCheck(e: Event): bigint {
  if (e.kind === "a") {
    return e.x;
  }
  if (e.kind === "a") {
    return needPos(1n);
  }
  if (e.kind === "b") {
    return 0n;
  }
  return e.z;
}
`,
    });
    assert.equal(deadInf.ok, true, JSON.stringify(deadInf));
    const deadInfMod = deadInf.modules.find((m) => m.modName === "inf_dead")!;
    assert.equal(deadInfMod.grade, "PROVED", JSON.stringify(deadInfMod));
    assert.equal(deadInfMod.stratum, "[P]");
    const deadCallObls = deadInfMod.obligations.filter((o) => o.kind === "callRequires");
    assert.equal(deadCallObls.length, 2, JSON.stringify(deadInfMod.obligations));
    for (const obl of deadCallObls) {
      assert.equal(obl.verdict, "PROVED", JSON.stringify(obl));
      assert.equal(obl.stratum, "[P]");
      assert.equal(obl.trials, 0);
    }

    // 6d. Value-importing pure `export type Res` / `OkVal` without `type` keyword is REJECTED (prevents V8 SyntaxError)
    const TYPES_MOD = `
export type OkVal = { readonly kind: "ok"; readonly value: bigint };
export type ErrVal = { readonly kind: "err"; readonly message: string };
export type Res = OkVal | ErrVal;
export function helper(x: bigint): bigint {
  return x + 1n;
}
`;
    assertRejectedCode(
      {
        "types.sound.ts": TYPES_MOD,
        "bad_val_import_res.sound.ts": `
import { helper, Res } from "./types.sound.ts";
export function useRes(r: Res): bigint {
  return r.kind === "ok" ? helper(r.value) : 0n;
}
`,
      },
      "E_UNKNOWN_IMPORT",
    );

    assertRejectedCode(
      {
        "types.sound.ts": TYPES_MOD,
        "bad_val_import_ok.sound.ts": `
import { helper, OkVal } from "./types.sound.ts";
export function f(x: bigint): bigint {
  return helper(x);
}
`,
      },
      "E_UNKNOWN_IMPORT",
    );

    assertRejectedCode(
      {
        "types.sound.ts": TYPES_MOD,
        "bad_val_import_ok_used.sound.ts": `
import { helper, OkVal } from "./types.sound.ts";
export type MyRes = OkVal | { readonly kind: "err" };
export function f(x: bigint): bigint {
  return helper(x);
}
`,
      },
      "E_UNKNOWN_TYPE",
    );

    // Inline `type` modifier on pure types still passes cleanly
    const goodMixedImp = checkSources({
      "types.sound.ts": TYPES_MOD,
      "good_mixed_import.sound.ts": `
import { helper, type OkVal, type Res } from "./types.sound.ts";
export type CustomRes = OkVal | { readonly kind: "none" };
export function useRes(r: Res): bigint {
  return r.kind === "ok" ? helper(r.value) : 0n;
}
`,
    });
    assert.equal(goodMixedImp.ok, true, JSON.stringify(goodMixedImp));

    // 6e. Unknown union discriminant tag comparisons rejected with E_UNKNOWN_VARIANT
    assertRejectedCode(
      {
        "bad_tag.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function f(r: Res): bigint {
  if (r.kind === "typo") {
    return 1n;
  }
  return 0n;
}
`,
      },
      "E_UNKNOWN_VARIANT",
    );

    assertRejectedCode(
      {
        "bad_tag_yoda.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function f(r: Res): boolean {
  return "typo" !== r.kind;
}
`,
      },
      "E_UNKNOWN_VARIANT",
    );

    assertRejectedCode(
      {
        "bad_tag_narrowed.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function f(r: Res): bigint {
  if (r.kind === "ok") {
    return r.value;
  }
  if (r.kind === "typo") {
    return 1n;
  }
  return 0n;
}
`,
      },
      "E_UNKNOWN_VARIANT",
    );

    assertRejectedCode(
      {
        "bad_tag_call.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function mk(x: bigint): Res {
  return { kind: "ok", value: x };
}
export function f(x: bigint): boolean {
  return mk(x).kind === "typo";
}
`,
      },
      "E_UNKNOWN_VARIANT",
    );
  });

  it("7. String-Literal Enum Types (Currency, 4x3 OrderState FSM, Shape.enum, Brand/Opaque): automatic PROVED [P], REFUTED [P], widening, and rejections", () => {
    // 7a. 4x3 FSM (OrderState x OrderAction = 12 states) + Currency + Currency | undefined + widening + exhaustive fallback [P]
    const validEnum = checkSources({
      "enum_fsm.sound.ts": `
import { Brand, Opaque, Shape, boundary, type Infer, type Refined } from "sound-ts";

export type Currency = "USD" | "EUR" | "JPY";
export type OrderState = "draft" | "paid" | "shipped" | "cancelled";
export type OrderAction = "pay" | "ship" | "cancel";
export type ActiveState = "draft" | "paid";

export const DEFAULT_CURRENCY: Currency = "USD";

export const CheckedCurrency = Brand("CheckedCurrency", Shape.enum(["USD", "EUR", "JPY"]));
export type CheckedCurrency = Infer<typeof CheckedCurrency>;

export const CurrencyCode = Opaque("CurrencyCode", Shape.enum(["USD", "EUR", "JPY"]));
export type CurrencyCode = Infer<typeof CurrencyCode>;

export function wrapCurrency(c: Currency): CheckedCurrency {
  return CheckedCurrency.wrap(c);
}

export function wrapCode(c: Currency): CurrencyCode {
  return CurrencyCode.wrap(c);
}

export function unwrapCode(code: CurrencyCode): Currency {
  return CurrencyCode.unwrap(code);
}

const isPos = (x: bigint): boolean => x > 0n;
const anyBig = (_x: bigint, _res: bigint): boolean => true;
const needPos: Refined<(x: bigint) => bigint, typeof anyBig, typeof isPos> = (x) => x;

const isPaidState = (s: OrderState): boolean => s === "paid";
const isShippedOut = (_s: OrderState, res: OrderState): boolean => res === "shipped";
const shipOnlyPaid: Refined<(s: OrderState) => OrderState, typeof isShippedOut, typeof isPaidState> =
  (_s) => "shipped";

const transitionOrderEns = (state: OrderState, action: OrderAction, next: OrderState): boolean =>
  state === "draft"
    ? action === "pay"
      ? next === "paid"
      : action === "cancel"
        ? next === "cancelled"
        : next === "draft"
    : state === "paid"
      ? action === "ship"
        ? next === "shipped"
        : action === "cancel"
          ? next === "cancelled"
          : next === "paid"
      : next === state;

// 4 x 3 = 12 states -> automatically PROVED [P] via RTy.enumFinite? (0 PBT trials!)
export const transitionOrder: Refined<
  (state: OrderState, action: OrderAction) => OrderState,
  typeof transitionOrderEns
> = (state, action) => {
  if (state === "paid") {
    if (action === "ship") {
      return shipOnlyPaid(state);
    } else if (action === "cancel") {
      return "cancelled";
    } else {
      return state;
    }
  } else if (state === "draft") {
    return action === "pay" ? "paid" : action === "cancel" ? "cancelled" : state;
  } else if (state === "shipped") {
    return state;
  } else if (state === "cancelled") {
    return state;
  } else {
    // Exhaustive fallback: narrowed to single literal -> folds to statically unreachable -> PROVED [P]!
    const _dead = needPos(1n);
    return state;
  }
};

export function formatCurrency(c: Currency): string {
  return "currency=" + c;
}

export function formatOptCurrency(c: Currency | undefined, inlineOpt: "USD" | "EUR" | "JPY" | undefined): string {
  if (c === undefined) {
    return inlineOpt === undefined ? "currency=" + DEFAULT_CURRENCY : inlineOpt + "!";
  }
  return c === "JPY" ? "YEN:" + c : "currency=" + c;
}

export function widenActive(s: ActiveState): OrderState {
  return s;
}

export const acceptEnumBoundary = boundary(
  [Shape.enum(["USD", "EUR", "JPY"]), Shape.opt(Shape.enum(["USD", "EUR", "JPY"]))],
  (c: Currency, fallback: Currency | undefined): string =>
    fallback === undefined ? "currency=" + c : c + "/" + fallback,
);
`,
      "enum_client.sound.ts": `
import { wrapCurrency, type CheckedCurrency, type CurrencyCode } from "./enum_fsm.sound.ts";

export function readCheckedCurrency(c: CheckedCurrency): string {
  if (c === "USD") {
    return "US:" + c;
  }
  return "OTHER:" + c;
}

export function keepCheckedCurrency(c: CheckedCurrency): CheckedCurrency {
  if (c === "JPY") {
    return c;
  }
  return c;
}

export function relayCode(code: CurrencyCode): CurrencyCode {
  return code;
}

export function mkDefaultChecked(): CheckedCurrency {
  return wrapCurrency("USD");
}
`,
    });

    assert.equal(validEnum.ok, true, JSON.stringify(validEnum));
    assert.deepEqual(validEnum.refuted, []);
    assert.deepEqual(validEnum.abstractFailures, []);

    const fsmMod = validEnum.modules.find((m) => m.modName === "enum_fsm")!;
    assert.equal(fsmMod.grade, "PROVED", JSON.stringify(fsmMod));
    assert.equal(fsmMod.stratum, "[P]");
    assert.ok(fsmMod.obligations.length >= 4, JSON.stringify(fsmMod.obligations));
    for (const obl of fsmMod.obligations) {
      assert.equal(obl.verdict, "PROVED", JSON.stringify(obl));
      assert.equal(obl.stratum, "[P]");
      assert.equal(obl.trials, 0);
    }
    const clientMod = validEnum.modules.find((m) => m.modName === "enum_client")!;
    assert.equal(clientMod.grade, "PROVED");
    assert.deepEqual(clientMod.wrapGates, []);

    // 7b. Buggy 4-state transition -> CONTRACT_REFUTED [P] with `"draft"` counterexample
    const buggyEnum = checkSources({
      "buggy_fsm.sound.ts": `
import type { Refined } from "sound-ts";

export type OrderState = "draft" | "paid" | "shipped" | "cancelled";

const advanceEns = (s: OrderState, next: OrderState): boolean =>
  s === "draft"
    ? next === "paid"
    : s === "paid"
      ? next === "shipped"
      : next === s;

export const advance: Refined<(s: OrderState) => OrderState, typeof advanceEns> = (s) => {
  if (s === "draft") {
    return "shipped";
  }
  if (s === "paid") {
    return "shipped";
  }
  return s;
};
`,
    });
    assert.equal(buggyEnum.ok, false);
    assert.equal(buggyEnum.refuted?.length, 1);
    assert.equal(buggyEnum.refuted?.[0]?.verdict, "REFUTED");
    assert.equal(buggyEnum.refuted?.[0]?.stratum, "[P]");
    assert.equal(buggyEnum.refuted?.[0]?.counterexample, 's = "draft"');
    assert.ok(buggyEnum.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));

    // 7c. Abstract Mode catches weak ensures on strEnum-returning callee
    const absEnum = checkSources({
      "cur_prod.sound.ts": `
import type { Refined } from "sound-ts";
export type Currency = "USD" | "EUR" | "JPY";
const notJpy = (_x: bigint, res: Currency): boolean => res !== "JPY";
export const pickCurrency: Refined<(x: bigint) => Currency, typeof notJpy> = (_x) => "USD";
`,
      "cur_cons.sound.ts": `
import type { Refined } from "sound-ts";
import { pickCurrency } from "./cur_prod.sound.ts";
const isTrue = (_x: bigint, ok: boolean): boolean => ok;
export const expectUsd: Refined<(x: bigint) => boolean, typeof isTrue> = (x) =>
  pickCurrency(x) === "USD";
`,
    });
    assert.equal(absEnum.ok, false);
    assert.deepEqual(absEnum.refuted, []);
    assert.ok((absEnum.abstractFailures?.length ?? 0) >= 1, JSON.stringify(absEnum));
    assert.ok(absEnum.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));

    // 7d. Unknown enum literal rejections (construction, direct comparison, yoda, call result, narrowed)
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Currency = "USD" | "EUR" | "JPY";
export function f(): Currency { return "BTC"; }
`,
      },
      "E_UNKNOWN_VARIANT",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Currency = "USD" | "EUR" | "JPY";
export function f(c: Currency): boolean { return c === "BTC"; }
`,
      },
      "E_UNKNOWN_VARIANT",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Currency = "USD" | "EUR" | "JPY";
export function f(c: Currency): boolean { return "BTC" !== c; }
`,
      },
      "E_UNKNOWN_VARIANT",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Currency = "USD" | "EUR" | "JPY";
export function mk(): Currency { return "USD"; }
export function f(): boolean { return mk() === "BTC"; }
`,
      },
      "E_UNKNOWN_VARIANT",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Currency = "USD" | "EUR" | "JPY";
export function f(c: Currency): boolean {
  if (c === "USD") { return true; }
  return c === "BTC";
}
`,
      },
      "E_UNKNOWN_VARIANT",
    );

    // Mixed record + strLit union, duplicate literals, <2 Shape.enum literals, Secret(Shape.enum), Opaque opacity, disjoint comparison
    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Mixed = "USD" | { readonly kind: "ok" };
`,
      },
      "E_UNSUPPORTED_UNION",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Currency = "USD" | "EUR" | "JPY";
export type MixedAlias = Currency | { readonly kind: "ok" };
`,
      },
      "E_UNSUPPORTED_UNION",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Dup = "USD" | "USD";
`,
      },
      "E_DUPLICATE_VARIANT_TAG",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
import { Brand, Shape } from "sound-ts";
export const Bad = Brand("Bad", Shape.enum(["USD"]));
`,
      },
      "E_UNSUPPORTED_UNION",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
import { Brand, Shape } from "sound-ts";
export const Bad = Brand("Bad", Shape.enum(["USD", "USD"]));
`,
      },
      "E_DUPLICATE_VARIANT_TAG",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
import { Secret, Shape } from "sound-ts";
export const BadSec = Secret("BadSec", Shape.enum(["USD", "EUR"]));
`,
      },
      "E_INVALID_SECRET_CARRIER",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
import { Opaque, Shape, type Infer } from "sound-ts";
export const Code = Opaque("Code", Shape.enum(["USD", "EUR"]));
export type Code = Infer<typeof Code>;
export function badCompare(c: Code): boolean { return c === "USD"; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
export type Currency = "USD" | "EUR";
export type State = "draft" | "paid";
export function badDisjoint(c: Currency, s: State): boolean { return c === s; }
`,
      },
      "E_TYPE_MISMATCH",
    );
  });

  it("8. Compound && narrowing regressions: N-conjunct chains without parens, if/ternary body narrowing, multi-var &&, and sound else-branch isolation", () => {
    const valid = checkSources({
      "and_narrow.sound.ts": `
import type { Refined } from "sound-ts";

export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };

export type Currency = "USD" | "EUR" | "JPY";

const isPos = (x: bigint): boolean => x > 0n;
const anyBig = (_x: bigint, _res: bigint): boolean => true;
const needPos: Refined<(x: bigint) => bigint, typeof anyBig, typeof isPos> = (x) => x;

const parseBoundedEns = (x: bigint, res: Res): boolean =>
  x > 0n && x < 100n
    ? res.kind === "ok" && res.value > 0n && res.value < 100n
    : res.kind === "err" && res.message !== "";

// 3-conjunct left-associative && chain WITHOUT extra parentheses in ensures & expression body!
export const parseBounded: Refined<(x: bigint) => Res, typeof parseBoundedEns> = (x) => {
  if (x > 0n && x < 100n) {
    return { kind: "ok", value: x };
  }
  return { kind: "err", message: "out of range" };
};

export function checkFourConjuncts(r: Res | undefined): boolean {
  return r !== undefined && r.kind === "ok" && r.value > 0n && r.value < 100n;
}

const readPosOkEns = (_r: Res, out: bigint): boolean => out >= 0n;

// if (r.kind === "ok" && r.value > 0n) body narrowing + guarded callRequires
export const readPosOk: Refined<(r: Res) => bigint, typeof readPosOkEns> = (r) => {
  if (r.kind === "ok" && r.value > 0n) {
    return needPos(r.value);
  }
  return 0n;
};

// Multi-variable && narrowing in if and ternary
export function sumTwoOk(a: Res, b: Res): bigint {
  if (a.kind === "ok" && b.kind === "ok") {
    return a.value + b.value;
  }
  return 0n;
}

export function sumTwoNegated(a: Res, b: Res): bigint {
  if (!(a.kind === "err") && !(b.kind === "err")) {
    return a.value + b.value;
  }
  return 0n;
}

export function ternaryCompound(r: Res): bigint {
  return r.kind === "ok" && r.value > 0n ? r.value : 0n;
}

export function chainedUndefAndDisc(r: Res | undefined): bigint {
  if (r !== undefined && r.kind === "ok" && r.value > 0n) {
    return r.value;
  }
  return 0n;
}

export function chainedEnumAndUndef(c: Currency | undefined): string {
  if (c !== undefined && c === "USD") {
    return "US:" + c;
  }
  return "OTHER";
}
`,
    });

    assert.equal(valid.ok, true, JSON.stringify(valid));
    assert.deepEqual(valid.refuted, []);
    assert.deepEqual(valid.abstractFailures, []);
    const mod = valid.modules.find((m) => m.modName === "and_narrow")!;
    assert.equal(mod.grade, "PROVED");
    assert.equal(mod.stratum, "[P]");
    // parseBounded ensures + readPosOk ensures + readPosOk->needPos callRequires ALL PROVED [P]
    assert.equal(mod.obligations.length, 3, JSON.stringify(mod.obligations));
    for (const obl of mod.obligations) {
      assert.equal(obl.verdict, "PROVED", JSON.stringify(obl));
      assert.equal(obl.stratum, "[P]");
    }

    // Off-by-one guard `r.kind === "ok" && r.value >= 0n` calling `needPos(r.value)` MUST be REFUTED [P] at 0n!
    const badGuard = checkSources({
      "bad_and_guard.sound.ts": `
import type { Refined } from "sound-ts";
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
const isPos = (x: bigint): boolean => x > 0n;
const anyBig = (_x: bigint, _res: bigint): boolean => true;
const needPos: Refined<(x: bigint) => bigint, typeof anyBig, typeof isPos> = (x) => x;
export function badRead(r: Res): bigint {
  if (r.kind === "ok" && r.value >= 0n) {
    return needPos(r.value);
  }
  return 0n;
}
`,
    });
    assert.equal(badGuard.ok, false);
    const callRef = badGuard.refuted?.find(
      (o) => o.kind === "callRequires" && o.fnName === "badRead" && o.calleeName === "needPos",
    );
    assert.ok(callRef, JSON.stringify(badGuard));
    assert.equal(callRef.verdict, "REFUTED");
    assert.equal(callRef.stratum, "[P]");
    assert.match(callRef.counterexample ?? "", /value: 0n/);

    // Soundness of else-branch: `!(r.kind === "ok" && r.value > 0n)` does NOT narrow `r` to `"err"`!
    assertRejectedCode(
      {
        "bad_else.sound.ts": `
export type Res =
  | { readonly kind: "ok"; readonly value: bigint }
  | { readonly kind: "err"; readonly message: string };
export function f(r: Res): string {
  if (r.kind === "ok" && r.value > 0n) {
    return "OK";
  }
  return r.message;
}
`,
      },
      "E_UNKNOWN_FIELD",
    );
  });
});
