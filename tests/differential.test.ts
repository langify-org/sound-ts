import assert from "node:assert/strict";
import * as fs from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import * as path from "node:path";
import { after, before, describe, it } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import {
  runKernelCheck,
  runKernelEval,
  snapshotProjectFromFiles,
} from "@sound-ts/cli";
import type { TsProjectSnapshot } from "@sound-ts/cli/snapshot";

const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
const TMP_DIR = path.join(TESTS_DIR, `.tmp-diff-${process.pid}`);

const DIFF_FILES: Readonly<Record<string, string>> = {
  "auth.sound.ts": `
import { Brand, Opaque, Secret, Shape, type Infer, type Refined } from "sound-ts";

export type RawUser = {
  readonly role: string;
  readonly name: string;
};

export const AdminUser = Brand(
  "AdminUser",
  Shape.record({ role: Shape.str, name: Shape.str }),
);
export type AdminUser = Infer<typeof AdminUser>;

export const UserId = Opaque("UserId", Shape.str);
export type UserId = Infer<typeof UserId>;

export const OrderId = Opaque("OrderId", Shape.str);
export type OrderId = Infer<typeof OrderId>;

export const Money = Opaque("Money", Shape.record({ cents: Shape.big }));
export type Money = Infer<typeof Money>;

export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;

export function makeAdmin(raw: RawUser): AdminUser | undefined {
  if (raw.role === "admin" && raw.name !== "") {
    return AdminUser.wrap(raw);
  }
  return undefined;
}

export function mkUserId(raw: string): UserId {
  return UserId.wrap(raw);
}

export function mkOrderId(raw: string): OrderId {
  return OrderId.wrap(raw);
}

export function sameUserId(a: UserId, b: UserId): boolean {
  return UserId.unwrap(a) === UserId.unwrap(b);
}

export function addMoney(a: Money, b: Money): Money {
  return Money.wrap({ cents: Money.unwrap(a).cents + Money.unwrap(b).cents });
}

export function mkMoney(cents: bigint): Money {
  return Money.wrap({ cents });
}

export function readMoneyCents(m: Money): bigint {
  return Money.unwrap(m).cents;
}

const promoteAdminEns = (_raw: RawUser, res: AdminUser | undefined): boolean =>
  res === undefined || (res.role === "admin" && res.name !== "");

export const promoteAdmin: Refined<
  (raw: RawUser) => AdminUser | undefined,
  typeof promoteAdminEns
> = (raw) => {
  if (raw.role === "admin" && raw.name !== "") {
    return AdminUser.wrap(raw);
  }
  return undefined;
};
`,
  "math.sound.ts": `
import type { Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

const clampReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
const clampEns = (_x: bigint, lo: bigint, hi: bigint, res: bigint): boolean =>
  lo <= res && res <= hi;

export const clamp: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof clampEns,
  typeof clampReq
> = (x, lo, hi) => {
  if (x < lo) {
    return lo;
  }
  if (x > hi) {
    return hi;
  }
  return x;
};

export const isRange = (r: { readonly min: bigint; readonly max: bigint }): boolean =>
  r.min <= r.max;
export type Range = Refined<{ readonly min: bigint; readonly max: bigint }, typeof isRange>;

const clampInRangeEns = (_x: bigint, r: Range, res: bigint): boolean =>
  r.min <= res && res <= r.max;

export const clampInRange: Refined<
  (x: bigint, r: Range) => bigint,
  typeof clampInRangeEns
> = (x, r) => clamp(x, r.min, r.max);
`,
  "routing.sound.ts": `
import type { AdminUser, OrderId, UserId } from "./auth.sound.ts";

export function tagAdmin(u: AdminUser, prefix: string): string {
  return prefix + ":" + u.name + ":" + u.role;
}

export function routeOrder(
  user: UserId,
  order: OrderId,
  label: string,
): { readonly user: UserId; readonly order: OrderId; readonly label: string } {
  return { user, order, label: "ROUTE:" + label };
}

export function hasUserId(maybeUser: UserId | undefined): boolean {
  return maybeUser !== undefined;
}
`,
  "api.sound.ts": `
import { Shape, boundary, type Data, type Refined } from "sound-ts";
import {
  AdminUser,
  ApiKey,
  addMoney,
  makeAdmin,
  mkMoney,
  mkOrderId,
  mkUserId,
  readMoneyCents,
  sameUserId,
  type OrderId,
  type UserId,
} from "./auth.sound.ts";
import { clampInRange, isNonNeg, isRange, type NonNeg, type Range } from "./math.sound.ts";
import { routeOrder, tagAdmin } from "./routing.sound.ts";

export const DEFAULT_PREFIX: string = "DEFAULT";

export const runAdminPipeline = boundary(
  [Shape.record({ name: Shape.str, role: Shape.str }), Shape.opt(Shape.str)],
  (raw, tag): string => {
    const admin = makeAdmin(raw);
    const prefix: string = tag === undefined ? DEFAULT_PREFIX : tag;
    return admin === undefined ? "DENIED" : tagAdmin(admin, prefix);
  },
);

export const checkSameUser = boundary(
  [Shape.str, Shape.str],
  (a, b): boolean => sameUserId(mkUserId(a), mkUserId(b)),
);

export const sumMoneyCents = boundary(
  [Shape.big, Shape.big],
  (a, b): bigint => readMoneyCents(addMoney(mkMoney(a), mkMoney(b))),
);

export const bigMath = boundary(
  [Shape.big, Shape.big],
  (a, b): { readonly sum: bigint; readonly diff: bigint; readonly prod: bigint; readonly lt: boolean; readonly le: boolean; readonly gt: boolean; readonly ge: boolean } => ({
    prod: (-a) * b,
    lt: a < b,
    le: a <= b,
    gt: a > b,
    ge: a >= b,
    diff: a - b,
    sum: a + b,
  }),
);

export const boolLogic = boundary(
  [Shape.bool, Shape.bool],
  (p, q): { readonly orVal: boolean; readonly notP: boolean; readonly eq: boolean; readonly neq: boolean } => ({
    orVal: p || q,
    notP: !p,
    eq: p === q,
    neq: p !== q,
  }),
);

export function c2UndefName(x: string | undefined, __undef: string): string {
  if (x === undefined) {
    return __undef;
  }
  return x + ":" + __undef;
}

export const formatAuditLog = boundary(
  [Shape.record({ role: Shape.str, name: Shape.str }), Shape.str, Shape.secret(ApiKey)],
  (raw, uid, apiKey): { readonly actor: AdminUser | undefined; readonly user: UserId; readonly message: string } => {
    const admin = makeAdmin(raw);
    const ignored = apiKey;
    return {
      actor: admin,
      user: mkUserId(uid),
      message: admin === undefined ? "GUEST" : "AUDIT:" + admin.name,
    };
  },
);

export const buildRequestPlan = boundary(
  [Shape.str, Shape.str, Shape.secret(ApiKey)],
  (uid, oid, apiKey): { readonly user: UserId; readonly order: OrderId; readonly target: string; readonly authKey: ApiKey } => {
    const routed = routeOrder(mkUserId(uid), mkOrderId(oid), "v1");
    return {
      user: routed.user,
      order: routed.order,
      target: routed.label,
      authKey: apiKey,
    };
  },
);

export const hasApiKey = boundary(
  [Shape.opt(Shape.secret(ApiKey))],
  (maybeKey): boolean => maybeKey !== undefined,
);

export type ParseResult = Data<
  | { kind: "ok"; value: bigint }
  | { kind: "err"; message: string }
>;

export type OrderState = Data<
  | { kind: "draft" }
  | { kind: "paid" }
  | { kind: "shipped" }
>;

export type AuthCtx = Data<
  | { kind: "authed"; key: ApiKey }
  | { kind: "anon" }
>;

export const parsePositive = boundary(
  [Shape.big],
  (x): ParseResult => {
    if (x > 0n) {
      return { kind: "ok", value: x };
    }
    return { kind: "err", message: "non-positive" };
  },
);

export const describeResult = boundary(
  [Shape.union("kind", { ok: Shape.record({ value: Shape.big }), err: Shape.record({ message: Shape.str }) })],
  (r: ParseResult): string => (r.kind === "ok" ? "OK" : "ERR:" + r.message),
);

export const advanceOrder = boundary(
  [Shape.union("kind", { draft: Shape.record({}), paid: Shape.record({}), shipped: Shape.record({}) })],
  (s: OrderState): OrderState => {
    if (s.kind === "paid") {
      return { kind: "shipped" };
    } else if (s.kind === "draft") {
      return { kind: "paid" };
    } else {
      return s;
    }
  },
);

export const describeAuth = boundary(
  [Shape.union("kind", { authed: Shape.record({ key: Shape.secret(ApiKey) }), anon: Shape.record({}) })],
  (ctx: AuthCtx): string => (ctx.kind === "authed" ? "AUTHED" : "ANON"),
);

export const relayAuth = boundary(
  [Shape.union("kind", { authed: Shape.record({ key: Shape.secret(ApiKey) }), anon: Shape.record({}) })],
  (ctx: AuthCtx): AuthCtx => {
    if (ctx.kind === "authed") {
      return { kind: "authed", key: ctx.key };
    }
    return { kind: "anon" };
  },
);

export type Currency = "USD" | "EUR" | "JPY";
export type OrderStateEnum = "draft" | "paid" | "shipped" | "cancelled";

export const formatCurrency = boundary(
  [Shape.enum(["USD", "EUR", "JPY"]), Shape.opt(Shape.enum(["USD", "EUR", "JPY"]))],
  (c: Currency, alt: Currency | undefined): string =>
    alt === undefined ? "currency=" + c : c + "->" + alt,
);

export const stepOrderState = boundary(
  [Shape.enum(["draft", "paid", "shipped", "cancelled"])],
  (s: OrderStateEnum): OrderStateEnum => {
    if (s === "paid") {
      return "shipped";
    } else if (s === "draft") {
      return "paid";
    } else if (s === "shipped") {
      return s;
    } else {
      return "cancelled";
    }
  },
);

export const sumTwoPositiveOk = boundary(
  [
    Shape.union("kind", { ok: Shape.record({ value: Shape.big }), err: Shape.record({ message: Shape.str }) }),
    Shape.union("kind", { ok: Shape.record({ value: Shape.big }), err: Shape.record({ message: Shape.str }) }),
  ],
  (a: ParseResult, b: ParseResult): bigint => {
    if (a.kind === "ok" && b.kind === "ok" && a.value > 0n && b.value > 0n) {
      return a.value + b.value;
    }
    return 0n;
  },
);

const boundedAddEns = (x: NonNeg, r: Range, res: bigint): boolean =>
  r.min <= res && res <= r.max;

export const boundedAdd: Refined<
  (x: NonNeg, r: Range) => bigint,
  typeof boundedAddEns
> = boundary(
  [Shape.refined(Shape.big, isNonNeg), Shape.refined(Shape.record({ min: Shape.big, max: Shape.big }), isRange)],
  (x, r): bigint => clampInRange(x + 1n, r),
);

export const switchUnion = boundary(
  [Shape.union("kind", { ok: Shape.record({ value: Shape.big }), err: Shape.record({ message: Shape.str }) })],
  (r: ParseResult): string => {
    switch (r.kind) {
      case "ok": {
        const doubled = r.value + r.value;
        return doubled > 0n ? "POS" : "NONPOS";
      }
      case "err":
        return "ERR:" + r.message;
    }
  },
);

export const switchStackedEnum = boundary(
  [Shape.enum(["draft", "paid", "shipped", "cancelled"])],
  (s: OrderStateEnum): string => {
    switch (s) {
      case "draft":
        return "OPEN";
      case "paid":
        return "READY";
      case "shipped":
      case "cancelled":
        return "CLOSED";
    }
  },
);

export const switchStringDefault = boundary(
  [Shape.str],
  (role: string): bigint => {
    switch (role) {
      case "admin":
      case "owner":
        return 2n;
      case "member":
        return 1n;
      default:
        return 0n;
    }
  },
);
`,
};

describe("SoundTS Term-Seam & Non-Interference Differential Oracle", () => {
  let project: TsProjectSnapshot;
  let authMod: Record<string, unknown>;
  let mathMod: Record<string, unknown>;
  let routingMod: Record<string, unknown>;
  let apiMod: Record<string, unknown>;

  before(async () => {
    fs.mkdirSync(TMP_DIR, { recursive: true });
    const absFiles: string[] = [];
    for (const [rel, code] of Object.entries(DIFF_FILES)) {
      const abs = path.join(TMP_DIR, rel);
      fs.writeFileSync(abs, code, "utf8");
      absFiles.push(abs);
    }
    project = snapshotProjectFromFiles(TMP_DIR, absFiles);
    const checkRes = runKernelCheck(project);
    assert.equal(checkRes.ok, true, JSON.stringify(checkRes));

    // Direct-Exec: V8 imports the EXACT `.sound.ts` files checked by the Lean kernel!
    authMod = (await import(pathToFileURL(path.join(TMP_DIR, "auth.sound.ts")).href)) as Record<string, unknown>;
    mathMod = (await import(pathToFileURL(path.join(TMP_DIR, "math.sound.ts")).href)) as Record<string, unknown>;
    routingMod = (await import(pathToFileURL(path.join(TMP_DIR, "routing.sound.ts")).href)) as Record<string, unknown>;
    apiMod = (await import(pathToFileURL(path.join(TMP_DIR, "api.sound.ts")).href)) as Record<string, unknown>;
  });

  after(() => {
    fs.rmSync(TMP_DIR, { recursive: true, force: true });
  });

  it("Erasable Syntax: every accepted *.sound.ts fixture strips cleanly under Node 26 stripTypeScriptTypes", () => {
    for (const [rel, code] of Object.entries(DIFF_FILES)) {
      const stripped = stripTypeScriptTypes(code, { mode: "strip" });
      assert.equal(typeof stripped, "string", `Expected stripped JS for ${rel}`);
      assert.ok(stripped.length > 0, `Expected non-empty stripped JS for ${rel}`);
    }
  });

  it("Term Seam: VerifiedProject.eval matches Node 26 V8 across Brand, Opaque, bigints, optionals, and C2", () => {
    const cases: readonly {
      readonly mod: string;
      readonly v8Mod: () => Record<string, unknown>;
      readonly fn: string;
      readonly args: readonly unknown[];
    }[] = [
      { mod: "auth", v8Mod: () => authMod, fn: "makeAdmin", args: [{ role: "admin", name: "alice" }] },
      { mod: "auth", v8Mod: () => authMod, fn: "makeAdmin", args: [{ role: "guest", name: "bob" }] },
      { mod: "auth", v8Mod: () => authMod, fn: "promoteAdmin", args: [{ role: "admin", name: "alice" }] },
      { mod: "auth", v8Mod: () => authMod, fn: "promoteAdmin", args: [{ role: "admin", name: "" }] },
      { mod: "auth", v8Mod: () => authMod, fn: "promoteAdmin", args: [{ role: "guest", name: "bob" }] },
      { mod: "math", v8Mod: () => mathMod, fn: "clamp", args: [-5n, 0n, 10n] },
      { mod: "math", v8Mod: () => mathMod, fn: "clamp", args: [5n, 0n, 10n] },
      { mod: "math", v8Mod: () => mathMod, fn: "clamp", args: [99n, 0n, 10n] },
      { mod: "api", v8Mod: () => apiMod, fn: "runAdminPipeline", args: [{ role: "admin", name: "alice" }, "PROD"] },
      { mod: "api", v8Mod: () => apiMod, fn: "runAdminPipeline", args: [{ role: "admin", name: "alice" }, undefined] },
      { mod: "api", v8Mod: () => apiMod, fn: "runAdminPipeline", args: [{ role: "guest", name: "mallory" }, "PROD"] },
      { mod: "api", v8Mod: () => apiMod, fn: "checkSameUser", args: ["u-1", "u-1"] },
      { mod: "api", v8Mod: () => apiMod, fn: "checkSameUser", args: ["u-1", "u-2"] },
      { mod: "api", v8Mod: () => apiMod, fn: "sumMoneyCents", args: [1250n, 3750n] },
      { mod: "api", v8Mod: () => apiMod, fn: "bigMath", args: [9007199254740993n, -1000000000000000000n] },
      { mod: "api", v8Mod: () => apiMod, fn: "bigMath", args: [0n, 0n] },
      { mod: "api", v8Mod: () => apiMod, fn: "bigMath", args: [-5n, 3n] },
      { mod: "api", v8Mod: () => apiMod, fn: "boolLogic", args: [true, false] },
      { mod: "api", v8Mod: () => apiMod, fn: "boolLogic", args: [false, false] },
      { mod: "api", v8Mod: () => apiMod, fn: "c2UndefName", args: [undefined, "FALLBACK"] },
      { mod: "api", v8Mod: () => apiMod, fn: "c2UndefName", args: ["OK", "FALLBACK"] },
      { mod: "api", v8Mod: () => apiMod, fn: "parsePositive", args: [42n] },
      { mod: "api", v8Mod: () => apiMod, fn: "parsePositive", args: [0n] },
      { mod: "api", v8Mod: () => apiMod, fn: "parsePositive", args: [-7n] },
      { mod: "api", v8Mod: () => apiMod, fn: "describeResult", args: [{ kind: "ok", value: 99n }] },
      { mod: "api", v8Mod: () => apiMod, fn: "describeResult", args: [{ kind: "err", message: "bad" }] },
      { mod: "api", v8Mod: () => apiMod, fn: "advanceOrder", args: [{ kind: "draft" }] },
      { mod: "api", v8Mod: () => apiMod, fn: "advanceOrder", args: [{ kind: "paid" }] },
      { mod: "api", v8Mod: () => apiMod, fn: "advanceOrder", args: [{ kind: "shipped" }] },
      { mod: "api", v8Mod: () => apiMod, fn: "formatCurrency", args: ["USD", undefined] },
      { mod: "api", v8Mod: () => apiMod, fn: "formatCurrency", args: ["EUR", "JPY"] },
      { mod: "api", v8Mod: () => apiMod, fn: "stepOrderState", args: ["draft"] },
      { mod: "api", v8Mod: () => apiMod, fn: "stepOrderState", args: ["paid"] },
      { mod: "api", v8Mod: () => apiMod, fn: "stepOrderState", args: ["shipped"] },
      { mod: "api", v8Mod: () => apiMod, fn: "stepOrderState", args: ["cancelled"] },
      { mod: "api", v8Mod: () => apiMod, fn: "sumTwoPositiveOk", args: [{ kind: "ok", value: 10n }, { kind: "ok", value: 32n }] },
      { mod: "api", v8Mod: () => apiMod, fn: "sumTwoPositiveOk", args: [{ kind: "ok", value: 0n }, { kind: "ok", value: 32n }] },
      { mod: "api", v8Mod: () => apiMod, fn: "sumTwoPositiveOk", args: [{ kind: "err", message: "no" }, { kind: "ok", value: 32n }] },
      { mod: "math", v8Mod: () => mathMod, fn: "clampInRange", args: [15n, { min: 0n, max: 10n }] },
      { mod: "api", v8Mod: () => apiMod, fn: "boundedAdd", args: [4n, { min: 0n, max: 10n }] },
      { mod: "api", v8Mod: () => apiMod, fn: "boundedAdd", args: [20n, { min: 0n, max: 10n }] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchUnion", args: [{ kind: "ok", value: 5n }] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchUnion", args: [{ kind: "ok", value: 0n }] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchUnion", args: [{ kind: "err", message: "oops" }] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchStackedEnum", args: ["draft"] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchStackedEnum", args: ["paid"] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchStackedEnum", args: ["shipped"] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchStackedEnum", args: ["cancelled"] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchStringDefault", args: ["admin"] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchStringDefault", args: ["owner"] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchStringDefault", args: ["member"] },
      { mod: "api", v8Mod: () => apiMod, fn: "switchStringDefault", args: ["guest"] },
    ];

    for (const c of cases) {
      const leanRes = runKernelEval(project, c.mod, c.fn, c.args);
      if (!leanRes.ok) {
        assert.fail(`Lean eval failed for ${c.mod}.${c.fn}: ${JSON.stringify(leanRes)}`);
      }
      const v8Fn = c.v8Mod()[c.fn] as (...a: unknown[]) => unknown;
      const v8Val = v8Fn(...c.args);
      assert.deepEqual(
        v8Val,
        leanRes.value,
        `Term-seam mismatch on ${c.mod}.${c.fn}(${JSON.stringify(c.args, (_k, v) => (typeof v === "bigint" ? `${v}n` : v))})`,
      );
    }
  });

  it("Secret Non-Interference Differential: ApiKey invariance matches across Lean evalDAG and V8", () => {
    const ApiKey = authMod["ApiKey"] as {
      readonly conceal: (v: string) => unknown;
      readonly reveal: (v: unknown) => string;
    };
    const formatAuditLog = apiMod["formatAuditLog"] as (u: unknown, uid: string, k: unknown) => unknown;
    const buildRequestPlan = apiMod["buildRequestPlan"] as (uid: string, oid: string, k: unknown) => {
      readonly user: unknown;
      readonly order: unknown;
      readonly target: string;
      readonly authKey: unknown;
    };
    const hasApiKey = apiMod["hasApiKey"] as (k: unknown) => boolean;

    const admin = { role: "admin", name: "alice" };
    const k1 = ApiKey.conceal("sk-live-secret-alpha-001");
    const k2 = ApiKey.conceal("sk-live-totally-different-999");

    // 1. Secret-free return type (containing both Brand AdminUser and Opaque UserId): strictly invariant across k1 != k2!
    const leanLog1 = runKernelEval(project, "api", "formatAuditLog", [admin, "u-42", k1]);
    const leanLog2 = runKernelEval(project, "api", "formatAuditLog", [admin, "u-42", k2]);
    assert.equal(leanLog1.ok, true, JSON.stringify(leanLog1));
    assert.equal(leanLog2.ok, true, JSON.stringify(leanLog2));
    const v8Log1 = formatAuditLog(admin, "u-42", k1);
    const v8Log2 = formatAuditLog(admin, "u-42", k2);
    assert.deepEqual(v8Log1, leanLog1.value);
    assert.deepEqual(v8Log2, leanLog2.value);
    assert.deepEqual(v8Log1, v8Log2);
    assert.deepEqual(leanLog1.value, leanLog2.value);

    // 2. Mixed return type: public fields strictly invariant, Secret authKey passes through intact
    const leanPlan1 = runKernelEval(project, "api", "buildRequestPlan", ["u-42", "ord-7", k1]);
    const leanPlan2 = runKernelEval(project, "api", "buildRequestPlan", ["u-42", "ord-7", k2]);
    assert.equal(leanPlan1.ok, true, JSON.stringify(leanPlan1));
    assert.equal(leanPlan2.ok, true, JSON.stringify(leanPlan2));
    const v8Plan1 = buildRequestPlan("u-42", "ord-7", k1);
    const v8Plan2 = buildRequestPlan("u-42", "ord-7", k2);
    assert.deepEqual(v8Plan1, leanPlan1.value);
    assert.deepEqual(v8Plan2, leanPlan2.value);
    assert.equal(v8Plan1.target, v8Plan2.target);
    assert.equal(ApiKey.reveal(v8Plan1.authKey), "sk-live-secret-alpha-001");
    assert.equal(ApiKey.reveal(v8Plan2.authKey), "sk-live-totally-different-999");

    // 3. Optional Secret presence check matches across Lean & V8
    for (const [arg, expected] of [
      [k1, true],
      [k2, true],
      [undefined, false],
    ] as const) {
      const leanHas = runKernelEval(project, "api", "hasApiKey", [arg]);
      assert.equal(leanHas.ok, true, JSON.stringify(leanHas));
      assert.equal(leanHas.value, expected);
      assert.equal(hasApiKey(arg), expected);
    }

    // 4. Secret inside a union variant: public result may depend on .kind while invariant across k1 != k2!
    const describeAuth = apiMod["describeAuth"] as (ctx: unknown) => string;
    const relayAuth = apiMod["relayAuth"] as (ctx: unknown) => { readonly kind: string; readonly key?: unknown };

    const auth1 = { kind: "authed", key: k1 };
    const auth2 = { kind: "authed", key: k2 };
    const anon = { kind: "anon" };

    const leanDesc1 = runKernelEval(project, "api", "describeAuth", [auth1]);
    const leanDesc2 = runKernelEval(project, "api", "describeAuth", [auth2]);
    const leanDescAnon = runKernelEval(project, "api", "describeAuth", [anon]);
    assert.equal(leanDesc1.ok, true, JSON.stringify(leanDesc1));
    assert.equal(leanDesc2.ok, true, JSON.stringify(leanDesc2));
    assert.equal(leanDescAnon.ok, true, JSON.stringify(leanDescAnon));
    assert.equal(describeAuth(auth1), "AUTHED");
    assert.equal(describeAuth(auth2), "AUTHED");
    assert.equal(describeAuth(anon), "ANON");
    assert.equal(leanDesc1.value, "AUTHED");
    assert.equal(leanDesc2.value, "AUTHED");
    assert.equal(leanDescAnon.value, "ANON");

    const leanRelay1 = runKernelEval(project, "api", "relayAuth", [auth1]);
    const leanRelay2 = runKernelEval(project, "api", "relayAuth", [auth2]);
    const leanRelayAnon = runKernelEval(project, "api", "relayAuth", [anon]);
    assert.equal(leanRelay1.ok, true, JSON.stringify(leanRelay1));
    assert.equal(leanRelay2.ok, true, JSON.stringify(leanRelay2));
    assert.equal(leanRelayAnon.ok, true, JSON.stringify(leanRelayAnon));
    const v8Relay1 = relayAuth(auth1);
    const v8Relay2 = relayAuth(auth2);
    const v8RelayAnon = relayAuth(anon);
    assert.deepEqual(v8Relay1, leanRelay1.value);
    assert.deepEqual(v8Relay2, leanRelay2.value);
    assert.deepEqual(v8RelayAnon, leanRelayAnon.value);
    assert.equal(ApiKey.reveal(v8Relay1.key), "sk-live-secret-alpha-001");
    assert.equal(ApiKey.reveal(v8Relay2.key), "sk-live-totally-different-999");
  });

  it("Opaque Non-Owner Non-Interference Differential: routing module matches across Lean evalDAG and V8", () => {
    const UserId = authMod["UserId"] as { readonly wrap: (v: string) => unknown; readonly unwrap: (v: unknown) => string };
    const OrderId = authMod["OrderId"] as { readonly wrap: (v: string) => unknown };
    const routeOrder = routingMod["routeOrder"] as (u: unknown, o: unknown, label: string) => {
      readonly user: unknown;
      readonly order: unknown;
      readonly label: string;
    };
    const hasUserId = routingMod["hasUserId"] as (u: unknown) => boolean;

    const u1 = UserId.wrap("user-alpha");
    const u2 = UserId.wrap("user-omega");
    const ord = OrderId.wrap("order-99");

    const lean1 = runKernelEval(project, "routing", "routeOrder", [u1, ord, "fast"]);
    const lean2 = runKernelEval(project, "routing", "routeOrder", [u2, ord, "fast"]);
    assert.equal(lean1.ok, true, JSON.stringify(lean1));
    assert.equal(lean2.ok, true, JSON.stringify(lean2));
    const v81 = routeOrder(u1, ord, "fast");
    const v82 = routeOrder(u2, ord, "fast");
    assert.deepEqual(v81, lean1.value);
    assert.deepEqual(v82, lean2.value);
    assert.equal(v81.label, v82.label);
    assert.equal(UserId.unwrap(v81.user), "user-alpha");
    assert.equal(UserId.unwrap(v82.user), "user-omega");

    for (const [arg, expected] of [
      [u1, true],
      [u2, true],
      [undefined, false],
    ] as const) {
      const leanHas = runKernelEval(project, "routing", "hasUserId", [arg]);
      assert.equal(leanHas.ok, true, JSON.stringify(leanHas));
      assert.equal(leanHas.value, expected);
      assert.equal(hasUserId(arg), expected);
    }
  });
});
