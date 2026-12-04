import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { Brand, Opaque, Secret, Shape, boundary, contract, type Infer } from "sound-ts";

const AdminUser = Brand("AdminUser", Shape.record({ role: Shape.str, name: Shape.str }));
type AdminUser = Infer<typeof AdminUser>;

const NonEmptyName = Brand("NonEmptyName", Shape.str);
type NonEmptyName = Infer<typeof NonEmptyName>;

const OtherName = Brand("OtherName", Shape.str);
type OtherName = Infer<typeof OtherName>;

const UserId = Opaque("UserId", Shape.str);
type UserId = Infer<typeof UserId>;

const OrderId = Opaque("OrderId", Shape.str);
type OrderId = Infer<typeof OrderId>;

const Money = Opaque("Money", Shape.record({ cents: Shape.big }));
type Money = Infer<typeof Money>;

const ApiKey = Secret("ApiKey", Shape.str);
type ApiKey = Infer<typeof ApiKey>;

const DbToken = Secret("DbToken", Shape.str);
type DbToken = Infer<typeof DbToken>;

const handleUser = boundary(
  [Shape.record({ role: Shape.str, name: Shape.str }), Shape.opt(Shape.str)],
  (raw, label): { readonly admin: AdminUser; readonly label: string | undefined } => ({
    admin: AdminUser.wrap(raw),
    label,
  }),
);

describe("SoundTS Stateless Runtime (Brand, Opaque, Secret, boundary)", () => {
  it("supports erased Brand (owner, all) with transparent carrier access and nominal spread protection", () => {
    const admin = AdminUser.wrap({ role: "admin", name: "alice" });
    assert.equal(admin.role, "admin");
    assert.equal(admin.name, "alice");

    const plain: { readonly role: string; readonly name: string } = admin;
    assert.equal(plain.name, "alice");

    const tagged = NonEmptyName.wrap("alice");
    assert.equal(typeof tagged, "string");
    assert.equal(tagged + "!", "alice!");
    const rawStr: string = tagged;
    assert.equal(rawStr, "alice");

    const spreadObj = { ...admin };
    // @ts-expect-error Spread strips BrandNominalMarker and must NOT satisfy AdminUser
    const _forged1: AdminUser = spreadObj;
    // @ts-expect-error Raw structural object must NOT satisfy AdminUser
    const _forged2: AdminUser = { role: "admin", name: "alice" };
    // @ts-expect-error Raw string must NOT satisfy NonEmptyName
    const _forged3: NonEmptyName = "alice";
    // @ts-expect-error Distinct Brand tags must NOT be interchangeable
    const _forged4: OtherName = tagged;
    void _forged1;
    void _forged2;
    void _forged3;
    void _forged4;
  });

  it("supports erased Opaque (owner, owner) blocking cross-tag and carrier ops without .unwrap", () => {
    const uid = UserId.wrap("u-100");
    const oid = OrderId.wrap("o-200");
    const money = Money.wrap({ cents: 500n });

    // Completely erased at runtime
    assert.equal(typeof uid, "string");
    assert.equal(UserId.unwrap(uid), "u-100");
    assert.equal(OrderId.unwrap(oid), "o-200");
    assert.equal(Money.unwrap(money).cents, 500n);

    // Compile-time opacity checks on UserId, OrderId, and record-backed Money
    // @ts-expect-error OpaqueValue<"UserId", string> must NOT be assignable to string
    const _leakedStr: string = uid;
    // @ts-expect-error Raw string must NOT be assignable to UserId without .wrap
    const _rawUid: UserId = "u-100";
    // @ts-expect-error UserId and OrderId must NOT be interchangeable
    const _wrongId: OrderId = uid;
    // @ts-expect-error OrderId.unwrap must reject UserId
    const _wrongUnwrap = OrderId.unwrap(uid);
    // @ts-expect-error Operator '+' cannot inspect Opaque UserId without .unwrap
    const _concat = uid + "x";
    // @ts-expect-error Comparing UserId === OrderId is rejected by TypeScript
    const _crossEq = uid === oid;
    // @ts-expect-error Comparing UserId to carrier string literal is rejected
    const _litEq = uid === "u-100";
    // @ts-expect-error Template literal cannot implicitly stringify Opaque UserId
    const _tmpl = `id:${uid}`;
    // @ts-expect-error Direct property access on record-backed Opaque requires .unwrap
    const _cents = money.cents;
    void _leakedStr;
    void _rawUid;
    void _wrongId;
    void _wrongUnwrap;
    void _concat;
    void _crossEq;
    void _litEq;
    void _tmpl;
    void _cents;
  });

  it("supports erased Reader-Free Secret (none, none) with opaque TS phantom type and outer conceal/reveal", () => {
    const concealed = ApiKey.conceal("sk-live-12345");
    assert.equal(ApiKey.reveal(concealed), "sk-live-12345");
    assert.equal(typeof concealed, "string");

    const passSecret = boundary([Shape.secret(ApiKey)], (k): ApiKey => k);
    const out = passSecret(concealed);
    assert.equal(ApiKey.reveal(out), "sk-live-12345");

    assert.throws(() => ApiKey.conceal("\uD800"), TypeError);
    assert.throws(() => ApiKey.conceal(123 as unknown as string), TypeError);
    assert.throws(() => passSecret(123 as unknown as ApiKey), TypeError);
    assert.throws(() => passSecret("\uD800" as unknown as ApiKey), TypeError);
    assert.throws(() => Secret("BadRec", Shape.record({ a: Shape.str }) as unknown as Shape<string>), TypeError);
    assert.throws(() => Secret("BadOpt", Shape.opt(Shape.str) as unknown as Shape<string>), TypeError);
    assert.throws(() => Shape.secret({} as unknown as typeof ApiKey), TypeError);

    // @ts-expect-error SecretValue<"ApiKey", string> must NOT be assignable to string
    const _leakedStr: string = concealed;
    // @ts-expect-error Raw string must NOT be assignable to ApiKey without conceal
    const _rawKey: ApiKey = "sk-raw";
    // @ts-expect-error Distinct Secret tags must NOT be interchangeable
    const _wrongTag: DbToken = concealed;
    // @ts-expect-error Operator '+' cannot inspect an opaque SecretValue
    const _concat = concealed + "x";
    // @ts-expect-error Template literal cannot implicitly stringify an opaque SecretValue
    const _tmpl = `Bearer ${concealed}`;
    // @ts-expect-error Comparing opaque SecretValue to carrier literal is rejected
    const _cmp = concealed === "sk-live-12345";
    void _leakedStr;
    void _rawKey;
    void _wrongTag;
    void _concat;
    void _tmpl;
    void _cmp;
  });

  it("validates, deep-clones, and deep-freezes boundary arguments and return values against host hazards", () => {
    const res = handleUser({ role: "admin", name: "alice" }, undefined);
    assert.deepEqual(res, { admin: { role: "admin", name: "alice" }, label: undefined });
    assert.ok(Object.isFrozen(res));
    assert.ok(Object.isFrozen(res.admin));
    assert.throws(() => {
      (res.admin as { role: string }).role = "guest";
    }, TypeError);

    // Deep-freezes nested mutable records returned from inside boundary
    const makeMutable = boundary([Shape.str], (name) => {
      const inner = { cents: 42n, label: name };
      return Object.freeze({ box: inner });
    });
    const ret = makeMutable("alice");
    assert.ok(Object.isFrozen(ret));
    assert.ok(Object.isFrozen(ret.box));

    // Rejects wrong arity, null, extra/missing keys, wrong types, lone surrogates, getters, cycles, symbols, prototypes
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)(), TypeError);
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)(null, undefined), TypeError);
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)({ role: "admin", name: "a", extra: 1 }, undefined), TypeError);
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)({ role: "admin" }, undefined), TypeError);
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)({ role: "admin", name: 123n }, undefined), TypeError);
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)({ role: "admin", name: "\uD800" }, undefined), TypeError);
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)({ role: "admin", name: "a" }, null), TypeError);

    const getterTrap = {
      get role(): string {
        return "admin";
      },
      name: "alice",
    };
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)(getterTrap, undefined), TypeError);

    const cyclic: Record<string, unknown> = { role: "admin" };
    cyclic["name"] = cyclic;
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)(cyclic, undefined), TypeError);

    const withSym = { role: "admin", name: "alice", [Symbol("s")]: 1 };
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)(withSym, undefined), TypeError);

    class FakeUser {
      role = "admin";
      name = "alice";
    }
    assert.throws(() => (handleUser as (...a: unknown[]) => unknown)(new FakeUser(), undefined), TypeError);

    // Descriptor construction guards
    assert.throws(() => Shape.opt(Shape.opt(Shape.str)), TypeError);
    assert.throws(() => Brand("BadOpt", Shape.opt(Shape.str)), TypeError);
    assert.throws(() => Opaque("BadOpt", Shape.opt(Shape.str)), TypeError);
    assert.throws(
      () => Shape.record(Object.defineProperty({}, "__proto__", { value: Shape.str, enumerable: true })),
      TypeError,
    );
  });

  it("provides zero-cost contract(spec, fn) returning fn untouched with NoInfer parameter typing", () => {
    const innerClamp = (x: bigint, lo: bigint, hi: bigint): bigint =>
      x < lo ? lo : x > hi ? hi : x;

    // Unannotated requires/ensures params infer exact (bigint, bigint, bigint) / bigint via NoInfer
    const clamped = contract(
      {
        requires: (_x, lo, hi) => lo <= hi,
        ensures: (_x, lo, hi, res) => lo <= res && res <= hi,
      },
      innerClamp,
    );
    assert.strictEqual(clamped, innerClamp);
    assert.equal(clamped(5n, 0n, 10n), 5n);
    assert.equal(clamped(-3n, 0n, 10n), 0n);
    assert.equal(clamped(42n, 0n, 10n), 10n);

    // Explicit matching annotations on requires/ensures also typecheck cleanly
    const explicit = contract(
      {
        requires: (x: bigint, lo: bigint, hi: bigint): boolean => x >= lo || lo <= hi,
        ensures: (_x: bigint, lo: bigint, hi: bigint, res: bigint): boolean => lo <= res && res <= hi,
      },
      innerClamp,
    );
    assert.strictEqual(explicit, innerClamp);

    // Compile-time checks: NoInfer flows fn param/return types into spec and rejects bad clauses
    const _badSpec = contract(
      {
        // @ts-expect-error lo is inferred as bigint, not string
        requires: (_x, lo) => lo.startsWith("a"),
        // @ts-expect-error ensures must return boolean, not bigint
        ensures: (_x, _lo, _hi, res) => res + 1n,
      },
      innerClamp,
    );
    void _badSpec;
  });

  it("supports Shape.union validation, deep-freezing, Brand/Opaque union carriers, and host-hazard rejection", () => {
    const ResultShape = Shape.union("kind", {
      ok: Shape.record({ value: Shape.big }),
      err: Shape.record({ message: Shape.str }),
    });
    const CheckedResult = Brand("CheckedResult", ResultShape);
    type CheckedResult = Infer<typeof CheckedResult>;

    const StateToken = Opaque(
      "StateToken",
      Shape.union("kind", {
        draft: Shape.record({}),
        paid: Shape.record({ cents: Shape.big }),
        shipped: Shape.record({}),
      }),
    );
    type StateToken = Infer<typeof StateToken>;

    // Brand x union: transparent narrowing + nominal spread protection
    const okBranded = CheckedResult.wrap({ kind: "ok", value: 42n });
    if (okBranded.kind === "ok") {
      assert.equal(okBranded.value, 42n);
      const kept: CheckedResult = okBranded;
      assert.equal(kept.kind, "ok");
    } else {
      assert.fail("Expected ok variant");
    }
    const spreadUnion = { ...okBranded };
    // @ts-expect-error Spread strips BrandNominalMarker and must NOT satisfy CheckedResult
    const _forgedUnion: CheckedResult = spreadUnion;
    // @ts-expect-error Raw union literal must NOT satisfy CheckedResult
    const _rawUnion: CheckedResult = { kind: "ok", value: 42n };
    void _forgedUnion;
    void _rawUnion;

    // Opaque x union: completely opaque until .unwrap
    const tok = StateToken.wrap({ kind: "paid", cents: 250n });
    const unwrapped = StateToken.unwrap(tok);
    assert.equal(unwrapped.kind, "paid");
    if (unwrapped.kind === "paid") {
      assert.equal(unwrapped.cents, 250n);
    }
    // @ts-expect-error Direct discriminant read on Opaque union requires .unwrap
    const _badKind = tok.kind;
    void _badKind;

    // Secret rejects Shape.union at runtime
    assert.throws(
      () => Secret("BadUnionSecret", ResultShape as unknown as Shape<string>),
      TypeError,
    );

    // boundary + Shape.union validates & deep-freezes incoming and outgoing variants
    const inspectResult = boundary([ResultShape], (r) => {
      assert.ok(Object.isFrozen(r));
      return r.kind === "ok"
        ? { kind: "ok" as const, value: r.value + 1n }
        : { kind: "err" as const, message: r.message + "!" };
    });

    const outOk = inspectResult({ kind: "ok", value: 9n });
    assert.deepEqual(outOk, { kind: "ok", value: 10n });
    assert.ok(Object.isFrozen(outOk));
    assert.throws(() => {
      (outOk as { kind: string }).kind = "err";
    }, TypeError);

    const outErr = inspectResult({ kind: "err", message: "boom" });
    assert.deepEqual(outErr, { kind: "err", message: "boom!" });
    assert.ok(Object.isFrozen(outErr));

    // Rejects bad discriminant, prototype keys, missing/extra fields, wrong payload types, getters, symbols, cycles, classes
    const rawInspect = inspectResult as (...a: unknown[]) => unknown;
    assert.throws(() => rawInspect(null), TypeError);
    assert.throws(() => rawInspect({}), TypeError);
    assert.throws(() => rawInspect({ kind: "unknown", value: 1n }), TypeError);
    assert.throws(() => rawInspect({ kind: "toString" }), TypeError);
    assert.throws(() => rawInspect({ kind: "__proto__" }), TypeError);
    assert.throws(() => rawInspect({ kind: 123 }), TypeError);
    assert.throws(() => rawInspect({ kind: "\uD800" }), TypeError);
    assert.throws(() => rawInspect({ kind: "ok" }), TypeError);
    assert.throws(() => rawInspect({ kind: "ok", value: 1n, extra: true }), TypeError);
    assert.throws(() => rawInspect({ kind: "ok", value: "not-a-bigint" }), TypeError);
    assert.throws(() => rawInspect({ kind: "err", message: "\uD800" }), TypeError);
    assert.throws(() => rawInspect({ kind: "ok", value: 1n, [Symbol("s")]: 1 }), TypeError);

    const getterDisc = {
      get kind(): string {
        return "ok";
      },
      value: 1n,
    };
    assert.throws(() => rawInspect(getterDisc), TypeError);

    class FakeVariant {
      kind = "ok";
      value = 1n;
    }
    assert.throws(() => rawInspect(new FakeVariant()), TypeError);

    // Descriptor construction guards for Shape.union
    assert.throws(() => Shape.union("", { a: Shape.record({}), b: Shape.record({}) }), TypeError);
    assert.throws(() => Shape.union("__proto__", { a: Shape.record({}), b: Shape.record({}) }), TypeError);
    assert.throws(() => Shape.union("\uD800", { a: Shape.record({}), b: Shape.record({}) }), TypeError);
    assert.throws(() => Shape.union("kind", { only: Shape.record({}) }), TypeError);
    assert.throws(
      () => Shape.union("kind", { a: Shape.str as unknown as Shape<Record<string, unknown>>, b: Shape.record({}) }),
      TypeError,
    );
    assert.throws(
      () => Shape.union("kind", { a: Shape.record({ kind: Shape.str }), b: Shape.record({}) }),
      TypeError,
    );
    assert.throws(
      () =>
        Shape.union(
          "kind",
          Object.defineProperty(
            { a: Shape.record({}) },
            "__proto__",
            { value: Shape.record({}), enumerable: true },
          ),
        ),
      TypeError,
    );
  });

  it("supports Shape.enum validation, Brand/Opaque enum carriers, optional enum, and host-hazard rejection", () => {
    const CurrencyShape = Shape.enum(["USD", "EUR", "JPY"]);
    const CheckedCurrency = Brand("CheckedCurrency", CurrencyShape);
    type CheckedCurrency = Infer<typeof CheckedCurrency>;

    const CurrencyCode = Opaque("CurrencyCode", CurrencyShape);
    type CurrencyCode = Infer<typeof CurrencyCode>;

    // Brand x enum: transparent string/literal access + nominal protection
    const usd = CheckedCurrency.wrap("USD");
    assert.equal(usd, "USD");
    const rawLit: "USD" | "EUR" | "JPY" = usd;
    const rawStr: string = usd;
    assert.equal(rawLit, "USD");
    assert.equal("currency=" + rawStr, "currency=USD");
    // @ts-expect-error Raw literal string must NOT satisfy Brand<CheckedCurrency>
    const _rawBranded: CheckedCurrency = "USD";
    void _rawBranded;

    // Opaque x enum: completely opaque until .unwrap
    const code = CurrencyCode.wrap("EUR");
    assert.equal(CurrencyCode.unwrap(code), "EUR");
    // @ts-expect-error Opaque enum cannot be assigned to string without .unwrap
    const _leakedCode: string = code;
    // @ts-expect-error Opaque enum cannot be compared to carrier literal without .unwrap
    const _cmpCode = code === "EUR";
    // @ts-expect-error Opaque enum cannot be concatenated without .unwrap
    const _catCode = code + "!";
    void _leakedCode;
    void _cmpCode;
    void _catCode;

    // Secret rejects Shape.enum at runtime
    assert.throws(
      () => Secret("BadEnumSecret", CurrencyShape as unknown as Shape<string>),
      TypeError,
    );

    // boundary + Shape.enum and Shape.opt(Shape.enum)
    const formatPrice = boundary(
      [CurrencyShape, Shape.opt(CurrencyShape)],
      (primary, fallback): string => (fallback === undefined ? primary : `${primary}/${fallback}`),
    );
    assert.equal(formatPrice("USD", undefined), "USD");
    assert.equal(formatPrice("EUR", "JPY"), "EUR/JPY");

    const rawFormat = formatPrice as (...a: unknown[]) => unknown;
    assert.throws(() => rawFormat("BTC", undefined), TypeError);
    assert.throws(() => rawFormat("", undefined), TypeError);
    assert.throws(() => rawFormat(123, undefined), TypeError);
    assert.throws(() => rawFormat(null, undefined), TypeError);
    assert.throws(() => rawFormat(undefined, undefined), TypeError);
    assert.throws(() => rawFormat("\uD800", undefined), TypeError);
    assert.throws(() => rawFormat("USD", "BTC"), TypeError);
    assert.throws(() => rawFormat("USD", null), TypeError);

    // Constructor guards for Shape.enum
    const rawEnum = Shape.enum as (lits: unknown) => unknown;
    assert.throws(() => rawEnum("USD"), TypeError);
    assert.throws(() => rawEnum([]), TypeError);
    assert.throws(() => rawEnum(["USD"]), TypeError);
    assert.throws(() => rawEnum(["USD", "USD"]), TypeError);
    assert.throws(() => rawEnum(["USD", 123]), TypeError);
    assert.throws(() => rawEnum(["USD", "\uD800"]), TypeError);
    // eslint-disable-next-line no-sparse-arrays
    assert.throws(() => rawEnum(["USD", , "EUR"]), TypeError);
    const getterArr = ["USD"];
    Object.defineProperty(getterArr, 1, { get: () => "EUR", enumerable: true });
    assert.throws(() => rawEnum(getterArr), TypeError);
  });
});
