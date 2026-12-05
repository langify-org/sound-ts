import assert from "node:assert/strict";
import { describe, it } from "node:test";
import {
  Brand,
  Eff,
  Opaque,
  Secret,
  Shape,
  boundary,
  type Capability,
  type Data,
  type Infer,
  type InferShape,
  type List,
  type Refined,
  type Resource,
} from "sound-ts";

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

  it("provides 0-byte erasable Refined<T, _Ens, _Req?> for values, unions, records, Opaque, and functions, plus Shape.refined validation", () => {
    // 1. Value & record Σ-type refinements are 0-byte erasable type aliases
    const isNonNeg = (n: bigint): boolean => n >= 0n;
    type NonNeg = Refined<bigint, typeof isNonNeg>;

    const isRange = (r: { readonly min: bigint; readonly max: bigint }): boolean => r.min <= r.max;
    type Range = Refined<{ readonly min: bigint; readonly max: bigint }, typeof isRange>;

    // Non-distributive union refinement (`[T] extends [...]` prevents distributing over union members)
    type Status = "draft" | "paid" | "shipped";
    const isActive = (s: Status): boolean => s !== "shipped";
    type ActiveStatus = Refined<Status, typeof isActive>;

    // Opaque companion invariant
    const isMoney = (m: Infer<typeof Money>): boolean => Money.unwrap(m).cents >= 0n;
    type PosMoney = Refined<Infer<typeof Money>, typeof isMoney>;

    // Function Π-type refinement with post & pre predicates, plus precondition-only (undefined _Ens)
    const clampReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
    const clampEns = (_x: bigint, lo: bigint, hi: bigint, res: bigint): boolean =>
      lo <= res && res <= hi;
    const clamp: Refined<
      (x: bigint, lo: bigint, hi: bigint) => bigint,
      typeof clampEns,
      typeof clampReq
    > = (x, lo, hi) => (x < lo ? lo : x > hi ? hi : x);

    const geReq = (a: bigint, b: bigint): boolean => a >= b;
    const safeSub: Refined<(a: bigint, b: bigint) => bigint, undefined, typeof geReq> = (a, b) =>
      a - b;
    assert.equal(safeSub(10n, 3n), 7n);

    const n: NonNeg = 5n;
    const r: Range = { min: 0n, max: 10n };
    const s: ActiveStatus = "paid";
    const m: PosMoney = Money.wrap({ cents: 50n });
    assert.equal(typeof clamp, "function");
    assert.equal(clamp(n, r.min, r.max), 5n);
    assert.equal(clamp(-3n, 0n, 10n), 0n);
    assert.equal(clamp(42n, 0n, 10n), 10n);
    assert.equal(s, "paid");
    assert.equal(Money.unwrap(m).cents, 50n);

    // Compile-time checks: PostPred / PrePred reject mismatched predicate signatures
    const badPred = (x: string): boolean => x !== "";
    const badReturnPred = (x: bigint): bigint => x + 1n;
    // @ts-expect-error badPred expects string, not bigint
    type _BadValRef = Refined<bigint, typeof badPred>;
    // @ts-expect-error badReturnPred returns bigint, not boolean
    type _BadRetRef = Refined<bigint, typeof badReturnPred>;
    // @ts-expect-error _Req on non-function value refinement must be rejected
    type _BadValReq = Refined<bigint, typeof isNonNeg, typeof isNonNeg>;
    // @ts-expect-error Value refinement cannot omit predicate with undefined
    type _BadValUndef = Refined<bigint, undefined>;
    const badFnEns = (_x: bigint, res: string): boolean => res !== "";
    // @ts-expect-error Function postcondition return-value parameter must match return type bigint
    type _BadFnEns = Refined<(x: bigint) => bigint, typeof badFnEns>;
    void badPred;
    void badReturnPred;
    void badFnEns;

    // 2. Shape.refined validates inner shape, deep-freezes, and enforces pred === true once at boundary
    const NonNegShape = Shape.refined(Shape.big, isNonNeg);
    const RangeShape = Shape.refined(
      Shape.record({ min: Shape.big, max: Shape.big }),
      (val) => Object.isFrozen(val) && val.min <= val.max,
    );

    const useBoundary = boundary(
      [NonNegShape, RangeShape],
      (x, range): bigint => clamp(x, range.min, range.max),
    );

    assert.equal(useBoundary(5n, { min: 0n, max: 10n }), 5n);
    assert.equal(useBoundary(0n, { min: 0n, max: 0n }), 0n);

    // Rejects predicate failure (-1n, min > max), wrong inner type, and non-boolean pred return
    const rawUse = useBoundary as (...a: unknown[]) => unknown;
    assert.throws(() => rawUse(-1n, { min: 0n, max: 10n }), TypeError);
    assert.throws(() => rawUse(5n, { min: 10n, max: 5n }), TypeError);
    assert.throws(() => rawUse(5, { min: 0n, max: 10n }), TypeError);
    assert.throws(() => rawUse(5n, { min: 0n, max: 10n, extra: 1n }), TypeError);

    // Non-strict truthy predicate return (e.g. returning 1 instead of true) MUST fail (`=== true`)
    const truthyPred = Shape.refined(Shape.big, (() => 1) as unknown as (v: bigint) => boolean);
    const withTruthy = boundary([truthyPred], (x): bigint => x);
    assert.throws(() => withTruthy(1n), TypeError);

    // Constructor guards for Shape.refined + Brand/Opaque rejecting Shape.opt inside Shape.refined
    const rawRefined = Shape.refined as (inner: unknown, pred: unknown) => unknown;
    assert.throws(() => rawRefined({}, isNonNeg), TypeError);
    assert.throws(() => rawRefined(Shape.big, "not-a-fn"), TypeError);
    assert.throws(() => Brand("BadRefOpt", Shape.refined(Shape.opt(Shape.big), () => true)), TypeError);
    assert.throws(() => Opaque("BadRefOpt", Shape.refined(Shape.opt(Shape.big), () => true)), TypeError);
    assert.throws(() => Shape.opt(Shape.refined(Shape.opt(Shape.big), () => true)), TypeError);
    assert.throws(
      () => Secret("BadRefSecret", Shape.refined(Shape.str, () => true) as unknown as Shape<string>),
      TypeError,
    );

    // 3. InferShape<typeof FooShape> single source of truth across enum/record/union/opt/refined
    const CurShape = Shape.enum(["USD", "EUR", "JPY"]);
    type Cur = InferShape<typeof CurShape>;
    const OkPayload = Shape.record({ cents: NonNegShape, currency: CurShape });
    const ErrPayload = Shape.record({ reason: Shape.str });
    const ResShape = Shape.union("kind", { ok: OkPayload, err: ErrPayload });
    type Res = InferShape<typeof ResShape>;
    const SnapShape = Shape.record({
      cur: CurShape,
      cents: NonNegShape,
      optCur: Shape.opt(CurShape),
      last: ResShape,
    });
    type Snap = InferShape<typeof SnapShape>;

    const checkSnap = boundary([SnapShape], (snap: Snap): Cur => snap.cur);
    const sampleSnap: Snap = {
      cur: "USD",
      cents: 100n,
      optCur: undefined,
      last: { kind: "ok", cents: 50n, currency: "EUR" },
    };
    const sampleRes: Res = sampleSnap.last;
    assert.equal(sampleRes.kind, "ok");
    assert.equal(checkSnap(sampleSnap), "USD");
    assert.throws(
      () =>
        checkSnap({
          cur: "USD",
          cents: 100n,
          optCur: undefined,
          last: { kind: "ok", cents: -5n, currency: "EUR" },
        }),
      TypeError,
    );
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

  it("provides 0-byte recursive Data<T> deep-freezing records/unions while preserving Brand/Opaque/Secret phantom types", () => {
    // 1. Nested records deep-marked readonly
    type NestedRec = Data<{ a: string; nested: { n: bigint; flag: boolean } }>;
    const rec: NestedRec = { a: "hello", nested: { n: 42n, flag: true } };
    assert.equal(rec.a, "hello");
    assert.equal(rec.nested.n, 42n);
    // @ts-expect-error Data<T> marks top-level properties readonly
    rec.a = "mutated";
    // @ts-expect-error Data<T> recursively marks nested record properties readonly
    rec.nested.n = 99n;

    // 2. Discriminated unions distribute cleanly and mark all variant fields readonly
    type Result = Data<{ kind: "ok"; val: bigint } | { kind: "err"; msg: string }>;
    const okRes: Result = { kind: "ok", val: 7n };
    const errRes: Result = { kind: "err", msg: "fail" };
    if (okRes.kind === "ok") {
      assert.equal(okRes.val, 7n);
      // @ts-expect-error Data<T> distributes over unions and marks variant fields readonly
      okRes.val = 8n;
    }
    if (errRes.kind === "err") {
      assert.equal(errRes.msg, "fail");
      // @ts-expect-error Data<T> marks err variant fields readonly
      errRes.msg = "changed";
    }

    // 3. Brand, Opaque, Secret preserved intact both top-level and inside Data<...> records/unions
    const admin = AdminUser.wrap({ role: "admin", name: "alice" });
    const uid = UserId.wrap("u-1");
    const money = Money.wrap({ cents: 500n });
    const key = ApiKey.conceal("sk-test-999");

    const dAdmin: Data<AdminUser> = admin;
    const dUid: Data<UserId> = uid;
    const dMoney: Data<Money> = money;
    const dKey: Data<ApiKey> = key;
    assert.equal(dAdmin.name, "alice");
    assert.equal(UserId.unwrap(dUid), "u-1");
    assert.equal(Money.unwrap(dMoney).cents, 500n);
    assert.equal(ApiKey.reveal(dKey), "sk-test-999");

    // @ts-expect-error Data<AdminUser> preserves BrandNominalMarker (raw record rejected)
    const _forgedAdmin: Data<AdminUser> = { role: "admin", name: "alice" };
    // @ts-expect-error Data<UserId> preserves Opaque symbol phantom (not assignable to string)
    const _leakedUid: string = dUid;
    // @ts-expect-error Data<Money> preserves Opaque phantom (cannot read .cents without .unwrap)
    const _leakedMoney = dMoney.cents;
    // @ts-expect-error Data<ApiKey> preserves Secret phantom (not assignable to string)
    const _leakedKey: string = dKey;
    void _forgedAdmin;
    void _leakedUid;
    void _leakedMoney;
    void _leakedKey;

    type Envelope = Data<{
      admin: AdminUser;
      user: UserId;
      money: Money;
      key: ApiKey;
      tags: string[];
      fn: (x: bigint) => bigint;
    }>;
    const env: Envelope = {
      admin,
      user: uid,
      money,
      key,
      tags: ["a", "b"],
      fn: (x) => x + 1n,
    };
    assert.equal(env.admin.role, "admin");
    assert.equal(UserId.unwrap(env.user), "u-1");
    assert.equal(Money.unwrap(env.money).cents, 500n);
    assert.equal(ApiKey.reveal(env.key), "sk-test-999");
    assert.equal(env.fn(41n), 42n);

    // @ts-expect-error Envelope fields are readonly
    env.admin = admin;
    // @ts-expect-error Envelope array field becomes readonly
    env.tags.push("c");
    // @ts-expect-error Envelope.user preserves Opaque phantom (cannot assign to string)
    const _envUidLeak: string = env.user;
    // @ts-expect-error Envelope.key preserves Secret phantom (cannot assign to string)
    const _envKeyLeak: string = env.key;
    // @ts-expect-error Envelope.money preserves Opaque phantom (cannot read .cents directly)
    const _envMoneyLeak = env.money.cents;
    // @ts-expect-error Envelope.admin preserves Brand nominal marker (raw object rejected)
    const _badEnv: Envelope = { ...env, admin: { role: "admin", name: "forged" } };
    void _envUidLeak;
    void _envKeyLeak;
    void _envMoneyLeak;
    void _badEnv;
  });

  it("enforces compile-time and runtime Effect boundary & per-slot capability Shape contracts", async () => {
    const PosShape = Shape.refined(Shape.big, (n) => n > 0n);
    const ResShape = Shape.record({ ok: Shape.bool });
    type Caps = Data<{
      ping: Capability<"ping", bigint, { readonly ok: boolean }>;
      db: Resource<"db", string, string>;
    }>;

    const CapsShape = Shape.capRecord({
      ping: Shape.cap("ping", ResShape),
      db: Shape.res("db", Shape.str),
    });

    const okEntry = boundary(
      [PosShape, CapsShape],
      (n, caps: Caps): Eff<"ping" | "db", boolean> =>
        Eff.bracket(caps.db, "k", (_h) =>
          Eff.do(function* () {
            const r = yield* caps.ping(n);
            return r.ok;
          }),
        ),
    );

    const caps: Caps = {
      ping: Eff.capability("ping", ResShape, (n) => ({ ok: n > 0n })),
      db: Eff.resource(
        "db",
        Shape.str,
        (k) => `conn:${k}`,
        () => {},
      ),
    };

    const res = await Eff.run(okEntry(3n, caps));
    assert.deepEqual(res, { kind: "ok", value: true });
    assert.throws(() => okEntry(0n, caps), TypeError);
    assert.throws(
      () => okEntry(3n, { ...caps, ping: (() => Eff.pure({ ok: true })) as Caps["ping"] }),
      TypeError,
    );

    // Runtime vault isolation: CapShape/ResShape/CapRecordShape NEVER accepted by data Shapes/Brand/Opaque/Secret/safeParse
    const pingCapShape = Shape.cap("ping", ResShape);
    const dbResShape = Shape.res("db", Shape.str);
    assert.throws(() => Shape.record({ c: pingCapShape as unknown as Shape<string> }), TypeError);
    assert.throws(() => Shape.safeParse(pingCapShape as unknown as Shape<string>, caps.ping), TypeError);
    assert.throws(() => Brand("BadCapBrand", pingCapShape as unknown as Shape<string>), TypeError);
    assert.throws(() => Opaque("BadCapOpaque", dbResShape as unknown as Shape<string>), TypeError);
    assert.throws(() => Secret("BadCapSecret", CapsShape as unknown as Shape<string>), TypeError);
    assert.throws(() => Shape.capRecord({}), TypeError);
    assert.throws(
      () => Shape.capRecord({ bad: Shape.str as unknown as typeof pingCapShape }),
      TypeError,
    );

    // Compile-time + runtime checks: omitting CapShape, wrong cap name, data after cap, non-Eff return rejected
    assert.throws(
      () =>
        // @ts-expect-error trailing non-capability parameter without Shape must be rejected by boundary
        boundary([PosShape], (n: bigint, bad: bigint): Eff<never, bigint> => Eff.pure(n + bad)),
      TypeError,
    );
    assert.throws(
      () =>
        // @ts-expect-error omitting CapShape on Eff boundary must be rejected by boundary
        boundary([PosShape], (n: bigint, _caps: Caps): Eff<never, bigint> => Eff.pure(n)),
      TypeError,
    );
    assert.throws(
      () =>
        // @ts-expect-error data Shape after CapShape must be rejected
        boundary([Shape.cap("a", Shape.str), Shape.str], (_c: Capability<"a", string, string>, s: string): Eff<"a", string> => Eff.pure(s)),
      TypeError,
    );
    // @ts-expect-error non-Eff return with capability Shape must be rejected at compile time
    const _badRet = boundary([PosShape, CapsShape], (n: bigint, _caps: Caps): bigint => n);
    // @ts-expect-error capability name mismatch between Shape.cap and Capability<Name, ...> must be rejected
    const _badName = boundary([Shape.cap("wrong", Shape.str)], (_c: Capability<"right", string, string>): Eff<"right", string> => Eff.pure("x"));
    assert.throws(() => _badRet(3n, caps), TypeError);
    void _badName;
  });

  it("supports List<T>, Shape.list validation & deep-freezing, array return cloning, and host-hazard hardening", () => {
    const NonNegShape = Shape.refined(Shape.big, (n) => n >= 0n);
    const NonEmptyStrList = Shape.refined(Shape.list(Shape.str), (xs) => xs.length > 0);
    const OptListShape = Shape.list(Shape.opt(Shape.str));
    const RecListShape = Shape.list(Shape.record({ tag: Shape.str, count: NonNegShape }));

    type InferredNonEmpty = InferShape<typeof NonEmptyStrList>;
    const typed: List<string> = ["a", "b"];
    const inferred: InferredNonEmpty = typed;
    assert.equal(inferred.length, 2);
    // @ts-expect-error List<T> is readonly T[] so .push must be rejected at compile time
    typed.push("c");

    const summarize = boundary(
      [NonEmptyStrList, OptListShape, RecListShape],
      (names, opts, recs) => {
        // Return a fresh mutable nested array to confirm cloneAndFreezeValue deep-freezes return arrays
        return {
          names,
          opts,
          echoed: recs.map((r) => ({ tag: r.tag, count: r.count + 1n })),
        };
      },
    );

    const inputNames = ["alice", "bob"];
    const inputRecs = [{ tag: "x", count: 2n }];
    const out = summarize(inputNames, ["ok", undefined], inputRecs);
    assert.deepEqual(out, {
      names: ["alice", "bob"],
      opts: ["ok", undefined],
      echoed: [{ tag: "x", count: 3n }],
    });
    assert.ok(Object.isFrozen(out));
    assert.ok(Object.isFrozen(out.names));
    assert.ok(Object.isFrozen(out.opts));
    assert.ok(Object.isFrozen(out.echoed));
    assert.ok(Object.isFrozen(out.echoed[0]));
    // Mutating caller's original arrays must NOT affect frozen boundary output
    inputNames.push("mutated");
    inputRecs[0]!.tag = "mutated";
    assert.deepEqual(out.names, ["alice", "bob"]);
    assert.deepEqual(out.echoed, [{ tag: "x", count: 3n }]);

    const listCheck = boundary([Shape.list(Shape.str)], (xs): List<string> => xs);
    assert.deepEqual(listCheck([]), []);
    assert.ok(Object.isFrozen(listCheck([])));

    // Rejects non-arrays, array-like objects, subclassed arrays, sparse holes, extra props, symbols, getters, cycles, bad elems
    assert.throws(() => listCheck(null as unknown as List<string>), TypeError);
    assert.throws(() => listCheck({} as unknown as List<string>), TypeError);
    assert.throws(() => listCheck("abc" as unknown as List<string>), TypeError);
    assert.throws(() => listCheck({ 0: "a", length: 1 } as unknown as List<string>), TypeError);

    class SubArr extends Array<string> {}
    const sub = new SubArr();
    sub.push("a");
    assert.throws(() => listCheck(sub), TypeError);

    // Sparse arrays (holes)
    const sparse1 = new Array<string>(2);
    assert.throws(() => listCheck(sparse1), TypeError);
    const sparse2: string[] = [];
    sparse2[1] = "a";
    assert.throws(() => listCheck(sparse2), TypeError);

    // Extra non-index property
    const withExtra = Object.assign(["a"], { extra: 1 });
    assert.throws(() => listCheck(withExtra), TypeError);

    // Symbol property
    const withSym = Object.assign(["a"], { [Symbol("k")]: 1 });
    assert.throws(() => listCheck(withSym), TypeError);

    // Accessor / getter index
    const withGetter: string[] = [];
    Object.defineProperty(withGetter, 0, { get: () => "a", enumerable: true });
    assert.throws(() => listCheck(withGetter), TypeError);

    // Cyclic array
    const cyclic: unknown[] = [];
    cyclic.push(cyclic);
    assert.throws(() => listCheck(cyclic as unknown as List<string>), TypeError);

    // Invalid element & failed list refinement
    assert.throws(() => listCheck(["ok", 123 as unknown as string]), TypeError);
    assert.throws(() => listCheck(["\uD800"]), TypeError);
    assert.throws(() => summarize([], [], []), TypeError);
    assert.throws(() => summarize(["ok"], [], [{ tag: "bad", count: -1n }]), TypeError);

    // cloneAndFreezeValue also rejects sparse/extra-prop/cyclic arrays returned from boundary body
    const badReturnSparse = boundary([Shape.str], (_x) => new Array<string>(1));
    assert.throws(() => badReturnSparse("x"), TypeError);
    const badReturnExtra = boundary([Shape.str], (_x) => Object.assign(["x"], { sneaky: true }));
    assert.throws(() => badReturnExtra("x"), TypeError);
    const badReturnCycle = boundary([Shape.str], (_x) => {
      const a: unknown[] = [];
      a.push(a);
      return a;
    });
    assert.throws(() => badReturnCycle("x"), TypeError);
  });

  it("executes Eff.forEach coldly, sequentially, fail-fast, with Eff.bracket release and frozen outputs", async () => {
    const order: string[] = [];
    let factoryCalls = 0;

    const work = Eff.capability("work", Shape.str, async (item: string) => {
      order.push(`start:${item}`);
      // Delay item 0 slightly longer than item 1 to prove sequential execution (not parallel!)
      if (item === "first") {
        await new Promise((r) => setTimeout(r, 15));
      }
      if (item === "boom") {
        throw new Error("item-boom");
      }
      order.push(`end:${item}`);
      return `done:${item}`;
    });

    const db = Eff.resource(
      "db",
      Shape.str,
      (k: string) => `h:${k}`,
      (h: string) => {
        order.push(`rel:${h}`);
      },
    );

    const prog = Eff.forEach(["first", "second"], (item) => {
      factoryCalls += 1;
      return work(item);
    });
    // 100% Cold: constructing Eff.forEach invokes neither fn nor capabilities!
    assert.equal(factoryCalls, 0);
    assert.deepEqual(order, []);

    const r1 = await Eff.runTraced(prog);
    assert.equal(factoryCalls, 2);
    assert.deepEqual(r1.outcome, { kind: "ok", value: ["done:first", "done:second"] });
    assert.ok(r1.outcome.kind === "ok" && Object.isFrozen(r1.outcome.value));
    assert.deepEqual(order, ["start:first", "end:first", "start:second", "end:second"]);
    assert.deepEqual(r1.trace, [
      { kind: "ext", name: "work", arg: "first", resp: "done:first" },
      { kind: "ext", name: "work", arg: "second", resp: "done:second" },
    ]);

    // Cold repeatability: running the same Eff.forEach again runs cleanly a second time
    const r2 = await Eff.run(prog);
    assert.equal(factoryCalls, 4);
    assert.deepEqual(r2, { kind: "ok", value: ["done:first", "done:second"] });

    // Empty list produces frozen [] with 0 trace events
    const rEmpty = await Eff.runTraced(Eff.forEach([] as List<string>, (x) => work(x)));
    assert.deepEqual(rEmpty.outcome, { kind: "ok", value: [] });
    assert.ok(rEmpty.outcome.kind === "ok" && Object.isFrozen(rEmpty.outcome.value));
    assert.deepEqual(rEmpty.trace, []);

    // Fail-fast short-circuit + Eff.bracket release on item 2: item 3 MUST NEVER be called!
    const seen: string[] = [];
    const rFail = await Eff.runTraced(
      Eff.forEach(["ok1", "boom", "never3"], (item) => {
        seen.push(item);
        return Eff.bracket(db, item, (_h) => work(item));
      }),
    );
    assert.deepEqual(rFail.outcome, { kind: "err", reason: "item-boom" });
    assert.deepEqual(seen, ["ok1", "boom"]);
    assert.deepEqual(rFail.trace, [
      { kind: "acquire", resource: "db", handle: "h:ok1" },
      { kind: "ext", name: "work", arg: "ok1", resp: "done:ok1" },
      { kind: "release", resource: "db", handle: "h:ok1" },
      { kind: "acquire", resource: "db", handle: "h:boom" },
      { kind: "release", resource: "db", handle: "h:boom" },
    ]);

    // Rejects non-array and sparse array inputs
    assert.throws(() => Eff.forEach(null as unknown as List<string>, (x) => Eff.pure(x)), TypeError);
    assert.throws(() => Eff.forEach(new Array<string>(2), (x) => Eff.pure(x)), TypeError);
  });
});
