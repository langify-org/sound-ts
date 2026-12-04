import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { checkSources, runKernelCheck, snapshotSources, type TsCstNode } from "@sound-ts/cli";

const AUTH_CLEAN = `
import { Brand, Opaque, Secret, Shape, type Infer } from "sound-ts";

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

export function mkMoney(cents: bigint): Money {
  return Money.wrap({ cents });
}

export function moneyCents(m: Money): bigint {
  return Money.unwrap(m).cents;
}
`;

const ROUTING_CLIENT = `
import type { AdminUser, OrderId, UserId } from "./auth.sound.ts";

export function describeAdmin(u: AdminUser): string {
  return u.role + ":" + u.name;
}

export function routeIds(u: UserId, o: OrderId): { readonly user: UserId; readonly order: OrderId; readonly status: string } {
  return { user: u, order: o, status: "ROUTED" };
}

export function hasUserId(u: UserId | undefined): boolean {
  return u !== undefined;
}
`;

const API_CLEAN = `
import { Shape, boundary } from "sound-ts";
import { AdminUser, ApiKey, makeAdmin, mkOrderId, mkUserId, type OrderId, type UserId } from "./auth.sound.ts";
import { describeAdmin, routeIds } from "./routing.sound.ts";

export const DEFAULT_PREFIX: string = "OK";

export const handleAdmin = boundary(
  [Shape.record({ name: Shape.str, role: Shape.str }), Shape.str],
  (raw, prefix): string => {
    const admin = makeAdmin(raw);
    return admin === undefined ? "DENIED" : prefix + ":" + describeAdmin(admin);
  },
);

export const formatAuditLog = boundary(
  [Shape.record({ role: Shape.str, name: Shape.str }), Shape.str, Shape.secret(ApiKey)],
  (raw, uid, apiKey): { readonly actor: AdminUser | undefined; readonly user: UserId; readonly message: string } => {
    const admin = makeAdmin(raw);
    const id = mkUserId(uid);
    const ignored = apiKey;
    return {
      actor: admin,
      user: id,
      message: admin === undefined ? "GUEST" : "AUDIT:" + admin.name,
    };
  },
);

export const buildRequestPlan = boundary(
  [Shape.str, Shape.str, Shape.secret(ApiKey)],
  (uid, oid, apiKey): { readonly user: UserId; readonly order: OrderId; readonly authKey: ApiKey; readonly status: string } => {
    const routed = routeIds(mkUserId(uid), mkOrderId(oid));
    return {
      user: routed.user,
      order: routed.order,
      authKey: apiKey,
      status: routed.status,
    };
  },
);

export const hasApiKey = boundary(
  [Shape.opt(Shape.secret(ApiKey))],
  (maybeKey): boolean => maybeKey !== undefined,
);
`;

function assertRejected(files: Readonly<Record<string, string>>, expectedCode: string): void {
  const res = checkSources(files);
  assert.equal(res.ok, false, `Expected rejection (${expectedCode}), but kernel accepted.`);
  const codes = (res.diagnostics ?? []).map((d) => d.code);
  assert.ok(
    codes.includes(expectedCode),
    `Expected diagnostic '${expectedCode}', got: ${JSON.stringify(res.diagnostics ?? res.error)}`,
  );
}

describe("SoundTS Lean Kernel 2-Bit Policy, CST Integrity & Localization", () => {
  it("verifies multi-module Brand + Opaque + Secret + boundary and localizes owner wrap gates", () => {
    const base = checkSources({
      "auth.sound.ts": AUTH_CLEAN,
      "routing.sound.ts": ROUTING_CLIENT,
      "api.sound.ts": API_CLEAN,
    });
    assert.equal(base.ok, true, JSON.stringify(base));
    assert.equal(base.modules.length, 3);

    const authMod = base.modules.find((m) => m.modName === "auth")!;
    const routingMod = base.modules.find((m) => m.modName === "routing")!;
    const apiMod = base.modules.find((m) => m.modName === "api")!;

    // Brand modes emitted cleanly
    assert.equal(authMod.brands.find((b) => b.tag === "AdminUser")?.mode, "transparent");
    assert.equal(authMod.brands.find((b) => b.tag === "UserId")?.mode, "opaque");
    assert.equal(authMod.brands.find((b) => b.tag === "OrderId")?.mode, "opaque");
    assert.equal(authMod.brands.find((b) => b.tag === "Money")?.mode, "opaque");
    assert.match(base.manifest, /brand AdminUser mode=transparent/);
    assert.match(base.manifest, /brand UserId mode=opaque/);
    assert.match(base.manifest, /secrets \(non-interfering\): ApiKey/);
    assert.match(base.manifest, /export handleAdmin: \[boundary\]/);
    assert.match(base.manifest, /export makeAdmin: \[internal\]/);

    // Non-owner modules have zero wrap gates (verifiedProject_non_owner_zero_wrap_gates)
    assert.deepEqual(routingMod.deps, []);
    assert.deepEqual(routingMod.wrapGates, []);
    assert.deepEqual(apiMod.wrapGates, []);
    assert.deepEqual(apiMod.secrets, ["ApiKey"]);

    // Owner module has exact wrap gates with clean envTys (no bogus ': undefined')
    assert.equal(authMod.wrapGates.length, 4);
    assert.equal(base.totalWrapGates, 4);
    for (const g of authMod.wrapGates) {
      assert.equal(g.ownerMod, "auth");
      assert.ok(
        !g.envTys.some((e) => e.endsWith(": undefined")),
        `Unexpected bogus ': undefined' in envTys: ${JSON.stringify(g.envTys)}`,
      );
    }

    // Editing non-owner api.sound.ts leaves owner wrapGates unchanged and api wrapGates empty
    const editedNonOwner = checkSources({
      "auth.sound.ts": AUTH_CLEAN,
      "routing.sound.ts": ROUTING_CLIENT,
      "api.sound.ts": API_CLEAN.replace('"DENIED"', '"REJECTED"'),
    });
    assert.equal(editedNonOwner.ok, true, JSON.stringify(editedNonOwner));
    const authMod2 = editedNonOwner.modules.find((m) => m.modName === "auth")!;
    const apiMod2 = editedNonOwner.modules.find((m) => m.modName === "api")!;
    assert.deepEqual(authMod2.wrapGates, authMod.wrapGates);
    assert.deepEqual(apiMod2.wrapGates, []);
  });

  it("canonicalizes record field order across types, literals, and shapes, and preserves C2 hygiene", () => {
    const res = checkSources({
      "order.sound.ts": `
import { Brand, Shape, boundary, type Infer } from "sound-ts";

export type A = { readonly z: bigint; readonly a: string };
export type B = { readonly a: string; readonly z: bigint };

export const Pair = Brand("Pair", Shape.record({ z: Shape.big, a: Shape.str }));
export type Pair = Infer<typeof Pair>;

export function swap(x: A): B {
  return x;
}

export const check = boundary(
  [Shape.record({ a: Shape.str, z: Shape.big })],
  (x): Pair => Pair.wrap(swap({ z: x.z, a: x.a })),
);

export function useUndefName(x: string | undefined, __undef: string): string {
  if (x === undefined) {
    return __undef;
  }
  return x + ":" + __undef;
}
`,
    });
    assert.equal(res.ok, true, JSON.stringify(res));
    assert.equal(res.totalWrapGates, 1);
  });

  it("enforces 2-bit Brand (owner, all) and Opaque (owner, owner) capabilities strictly", () => {
    // Non-owner cannot .wrap transparent Brand
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "evil_brand_wrap.sound.ts": `
import { AdminUser, type RawUser } from "./auth.sound.ts";
export function forge(raw: RawUser): AdminUser { return AdminUser.wrap(raw); }
`,
      },
      "E_UNAUTHORIZED_WRAP",
    );

    // Owner cannot .unwrap transparent Brand (only Opaque has .unwrap)
    assertRejected(
      {
        "brand_unwrap.sound.ts": `
import { Brand, Shape, type Infer } from "sound-ts";
export const Tag = Brand("Tag", Shape.str);
export type Tag = Infer<typeof Tag>;
export function bad(x: Tag): string { return Tag.unwrap(x); }
`,
      },
      "E_NOT_OPAQUE",
    );

    // Transparent Brand cannot be forged from raw carrier or swapped with another Brand
    assertRejected(
      {
        "brands.sound.ts": `
import { Brand, Shape, type Infer } from "sound-ts";
export const A = Brand("A", Shape.str);
export type A = Infer<typeof A>;
export const B = Brand("B", Shape.str);
export type B = Infer<typeof B>;
export function mix(a: A): B { return a; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    // Non-owner cannot .wrap Opaque
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "evil_op_wrap.sound.ts": `
import { UserId } from "./auth.sound.ts";
export function forge(s: string): UserId { return UserId.wrap(s); }
`,
      },
      "E_UNAUTHORIZED_WRAP",
    );

    // Non-owner cannot .unwrap Opaque
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "evil_op_unwrap.sound.ts": `
import { UserId } from "./auth.sound.ts";
export function leak(u: UserId): string { return UserId.unwrap(u); }
`,
      },
      "E_UNAUTHORIZED_UNWRAP",
    );

    // Non-owner cannot transparently use Opaque as carrier (+, ===, .prop, coercion, UserId vs OrderId)
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "op_plus.sound.ts": `
import type { UserId } from "./auth.sound.ts";
export function bad(u: UserId): string { return u + "!"; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "op_eq_cross.sound.ts": `
import type { OrderId, UserId } from "./auth.sound.ts";
export function bad(u: UserId, o: OrderId): boolean { return u === o; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "op_eq_same.sound.ts": `
import type { UserId } from "./auth.sound.ts";
export function bad(a: UserId, b: UserId): boolean { return a === b; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "op_prop.sound.ts": `
import type { Money } from "./auth.sound.ts";
export function bad(m: Money): bigint { return m.cents; }
`,
      },
      "E_NOT_RECORD",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "op_coerce.sound.ts": `
import type { UserId } from "./auth.sound.ts";
export function bad(u: UserId): string { return u; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "op_mix.sound.ts": `
import type { OrderId, UserId } from "./auth.sound.ts";
export function bad(u: UserId): OrderId { return u; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    // Even inside owner module, reading Opaque carrier requires explicit .unwrap(v)
    assertRejected(
      {
        "owner_implicit_str.sound.ts": `
import { Opaque, Shape, type Infer } from "sound-ts";
export const UserId = Opaque("UserId", Shape.str);
export type UserId = Infer<typeof UserId>;
export function bad(u: UserId): string { return u; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "owner_implicit_plus.sound.ts": `
import { Opaque, Shape, type Infer } from "sound-ts";
export const UserId = Opaque("UserId", Shape.str);
export type UserId = Infer<typeof UserId>;
export function bad(u: UserId): string { return u + "!"; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "owner_implicit_prop.sound.ts": `
import { Opaque, Shape, type Infer } from "sound-ts";
export const Money = Opaque("Money", Shape.record({ cents: Shape.big }));
export type Money = Infer<typeof Money>;
export function bad(m: Money): bigint { return m.cents; }
`,
      },
      "E_NOT_RECORD",
    );
  });

  it("rejects all removed legacy Sealed / trySeal / seal / Shape.brand forms", () => {
    assertRejected(
      {
        "legacy_import.sound.ts": `
import { Sealed, Shape } from "sound-ts";
export const X = Sealed("X", Shape.str, (s): boolean => s !== "");
`,
      },
      "E_SYNTAX",
    );

    assertRejected(
      {
        "legacy_import_only.sound.ts": `
import { Sealed } from "sound-ts";
export function f(s: string): string { return s; }
`,
      },
      "E_UNKNOWN_RUNTIME_IMPORT",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "legacy_shape_brand.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { AdminUser } from "./auth.sound.ts";
export const f = boundary([Shape.brand(AdminUser)], (u): string => u.name);
`,
      },
      "E_SYNTAX",
    );

    assertRejected(
      {
        "legacy_tryseal.sound.ts": `
import { Brand, Shape, type Infer } from "sound-ts";
export const Tag = Brand("Tag", Shape.str);
export type Tag = Infer<typeof Tag>;
export function f(s: string): Tag | undefined { return Tag.trySeal(s); }
`,
      },
      "E_SYNTAX",
    );

    assertRejected(
      {
        "legacy_seal.sound.ts": `
import { Brand, Shape, type Infer } from "sound-ts";
export const Tag = Brand("Tag", Shape.str);
export type Tag = Infer<typeof Tag>;
export function f(s: string): Tag { return Tag.seal(s); }
`,
      },
      "E_SYNTAX",
    );
  });

  it("rejects distinct semantic, type, Secret, and Pass-1/2 hygiene violations", () => {
    // Brand / Opaque / Secret tag collision
    assertRejected(
      {
        "a.sound.ts": `
import { Opaque, Shape } from "sound-ts";
export const Foo = Opaque("SharedTag", Shape.str);
`,
        "b.sound.ts": `
import { Secret, Shape } from "sound-ts";
export const Bar = Secret("SharedTag", Shape.str);
`,
      },
      "E_DUPLICATE_BRAND_TAG",
    );

    // Import cycle
    assertRejected(
      {
        "a.sound.ts": `
import { fb } from "./b.sound.ts";
export function fa(s: string): string { return fb(s); }
`,
        "b.sound.ts": `
import { fa } from "./a.sound.ts";
export function fb(s: string): string { return fa(s); }
`,
      },
      "E_IMPORT_CYCLE",
    );

    // Non-primitive Secret carrier
    assertRejected(
      {
        "rec_sec.sound.ts": `
import { Secret, Shape } from "sound-ts";
export const Bad = Secret("Bad", Shape.record({ a: Shape.str }));
`,
      },
      "E_INVALID_SECRET_CARRIER",
    );

    // Optional Brand / Opaque carrier
    assertRejected(
      {
        "opt_brand.sound.ts": `
import { Brand, Shape } from "sound-ts";
export const Bad = Brand("Bad", Shape.opt(Shape.str));
`,
      },
      "E_OPTIONAL_CARRIER",
    );

    assertRejected(
      {
        "opt_opaque.sound.ts": `
import { Opaque, Shape } from "sound-ts";
export const Bad = Opaque("Bad", Shape.opt(Shape.str));
`,
      },
      "E_OPTIONAL_CARRIER",
    );

    // Nested optional
    assertRejected(
      {
        "opt.sound.ts": `
export type OptStr = string | undefined;
export function f(x: OptStr | undefined): boolean { return x === undefined; }
`,
      },
      "E_NESTED_OPTIONAL",
    );

    // Mutable top-level record (including Opaque over record)
    assertRejected(
      {
        "mutable_top.sound.ts": `
import { Opaque, Shape, type Infer } from "sound-ts";
export const Money = Opaque("Money", Shape.record({ cents: Shape.big }));
export type Money = Infer<typeof Money>;
export const ZERO: Money = Money.wrap({ cents: 0n });
`,
      },
      "E_MUTABLE_TOP_LEVEL",
    );

    // Forbidden __proto__ field
    assertRejected(
      {
        "proto.sound.ts": `
export type Bad = { readonly "__proto__": string };
`,
      },
      "E_FORBIDDEN_FIELD",
    );

    // Type-only brand and secret runtime misuse
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "type_op.sound.ts": `
import type { UserId } from "./auth.sound.ts";
export function f(s: string): UserId { return UserId.wrap(s); }
`,
      },
      "E_UNKNOWN_BRAND",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "type_sec.sound.ts": `
import { Shape, boundary } from "sound-ts";
import type { ApiKey } from "./auth.sound.ts";
export const f = boundary([Shape.secret(ApiKey)], (k): ApiKey => k);
`,
      },
      "E_UNKNOWN_SECRET",
    );

    // Secret op, coercion, wrap, unwrap, reveal
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "sec_eq.sound.ts": `
import type { ApiKey } from "./auth.sound.ts";
export function leak(k1: ApiKey, k2: ApiKey): boolean { return k1 === k2; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "sec_coerce.sound.ts": `
import type { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): string { return k; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "sec_wrap.sound.ts": `
import { ApiKey } from "./auth.sound.ts";
export function forge(s: string): ApiKey { return ApiKey.wrap(s); }
`,
      },
      "E_SECRET_OP",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "sec_unwrap.sound.ts": `
import { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): string { return ApiKey.unwrap(k); }
`,
      },
      "E_SECRET_OP",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "sec_reveal.sound.ts": `
import { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): string { return ApiKey.reveal(k); }
`,
      },
      "E_SYNTAX",
    );

    // First-order fn, width subtyping, recursion, boundary type mismatch, reserved ident
    assertRejected(
      {
        "fo.sound.ts": `
export function id(s: string): string { return s; }
export function bad(): string {
  const g = id;
  return "x";
}
`,
      },
      "E_FIRST_ORDER",
    );

    assertRejected(
      {
        "width.sound.ts": `
export type Small = { readonly a: string };
export function f(): Small { return { a: "ok", extra: "bad" }; }
`,
      },
      "E_FIELD_MISMATCH",
    );

    assertRejected(
      {
        "rec.sound.ts": `
export function loop(n: bigint): bigint { return loop(n); }
`,
      },
      "E_UNKNOWN_FN",
    );

    assertRejected(
      {
        "mismatch.sound.ts": `
import { Shape, boundary } from "sound-ts";
export const f = boundary([Shape.str], (x: bigint): bigint => x);
`,
      },
      "E_BOUNDARY_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "reserved.sound.ts": `
export function cast(undefined: string): string | undefined { return undefined; }
`,
      },
      "E_RESERVED_IDENT",
    );

    // Pass-1 / Pass-2 hygiene collisions
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "imp_brand_clash.sound.ts": `
import { Brand, Shape } from "sound-ts";
import { makeAdmin } from "./auth.sound.ts";
export const makeAdmin = Brand("Clash", Shape.str);
`,
      },
      "E_SHADOWING",
    );

    assertRejected(
      {
        "val_infer.sound.ts": `
import { Infer } from "sound-ts";
export function f(s: string): string { return s; }
`,
      },
      "E_UNKNOWN_RUNTIME_IMPORT",
    );

    assertRejected(
      {
        "dup_sound_ts.sound.ts": `
import { Brand } from "sound-ts";
import { Brand } from "sound-ts";
export function f(s: string): string { return s; }
`,
      },
      "E_SHADOWING",
    );

    assertRejected(
      {
        "double_companion.sound.ts": `
import { Opaque, Shape, type Infer } from "sound-ts";
export const Foo = Opaque("Foo", Shape.str);
export type Foo = Infer<typeof Foo>;
export type Foo = Infer<typeof Foo>;
`,
      },
      "E_SHADOWING",
    );
  });

  it("rejects distinct CST erasure hazards and tampered TsProjectSnapshot payloads", () => {
    // 1. TypeScript `this` parameter (erased by V8 type stripping, shifts arguments!)
    assertRejected(
      {
        "this_param.sound.ts": `
export function pick(this: string, s: string): string { return s; }
`,
      },
      "E_SYNTAX",
    );

    // 2. Local `declare const`
    assertRejected(
      {
        "declare_local.sound.ts": `
export function f(): string {
  declare const x: string;
  return x;
}
`,
      },
      "E_SYNTAX",
    );

    // 3. `await using`
    assertRejected(
      {
        "await_using.sound.ts": `
export function f(x: string): string {
  await using y = x;
  return y;
}
`,
      },
      "E_SYNTAX",
    );

    // 4. Empty `import {}`
    assertRejected(
      {
        "empty_imp.sound.ts": `
import {} from "./evil.js";
export function f(s: string): string { return s; }
`,
      },
      "E_SYNTAX",
    );

    // 5. Import attributes (`with { type: "json" }`)
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "imp_with.sound.ts": `
import { AdminUser } from "./auth.sound.ts" with { type: "json" };
export function f(s: string): string { return s; }
`,
      },
      "E_SYNTAX",
    );

    // 6. All-type-specifier value import `import { type X }`
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "type_spec_only.sound.ts": `
import { type RawUser } from "./auth.sound.ts";
export function f(s: string): string { return s; }
`,
      },
      "E_SYNTAX",
    );

    // 7. Lone UTF-16 surrogate literal
    assertRejected(
      {
        "surr.sound.ts": `
export function bad(): string { return "\\uD800"; }
`,
      },
      "E_SYNTAX",
    );

    // 8. Tampered TsProjectSnapshot: drop a statement node from CST while leaving `source` intact
    const clean = snapshotSources({
      "tamper.sound.ts": `export const A: string = "a";\nexport const B: string = "b";\n`,
    });
    const file0 = clean.files[0]!;
    assert.ok(file0.root?.children && file0.root.children.length === 2);
    const stmtList = file0.root.children[0]!;
    const eofTok = file0.root.children[1]!;
    assert.ok(stmtList.children && stmtList.children.length === 2);
    const tamperedRoot: TsCstNode = {
      ...file0.root,
      children: [{ ...stmtList, children: [stmtList.children[0]!] }, eofTok],
    };
    const tamperedRes = runKernelCheck({
      files: [{ ...file0, root: tamperedRoot }],
    });
    assert.equal(tamperedRes.ok, false, "Expected verifyLeavesSpellSource to reject tampered CST");
    assert.ok(
      (tamperedRes.diagnostics ?? []).some((d) => d.code === "E_SYNTAX"),
      `Expected E_SYNTAX for tampered CST, got: ${JSON.stringify(tamperedRes)}`,
    );
  });
});
