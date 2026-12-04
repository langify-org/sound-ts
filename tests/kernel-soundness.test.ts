import assert from "node:assert/strict";
import * as fs from "node:fs";
import * as path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import { checkSources, runKernelCheck } from "@sound-ts/cli";

const AUTH_CLEAN = `
import { Sealed, Shape, type Infer } from "sound-ts";

export type RawUser = {
  readonly role: string;
  readonly name: string;
};

export const AdminUser = Sealed(
  "AdminUser",
  Shape.record({ role: Shape.str, name: Shape.str }),
  (u): boolean => u.role === "admin" && u.name !== "",
);
export type AdminUser = Infer<typeof AdminUser>;

export function makeAdmin(raw: RawUser): AdminUser | undefined {
  return AdminUser.trySeal(raw);
}
`;

const TASK_CLEAN = `
import { Sealed, Shape, type Infer } from "sound-ts";
import { AdminUser, makeAdmin, type RawUser } from "./auth.sound.ts";

export const AuthorizedTask = Sealed(
  "AuthorizedTask",
  Shape.record({ assignee: Shape.brand(AdminUser), title: Shape.str }),
  (t): boolean => t.assignee.role === "admin" && t.title !== "",
);
export type AuthorizedTask = Infer<typeof AuthorizedTask>;

export function createAuthorizedTask(raw: RawUser, title: string): AuthorizedTask | undefined {
  const admin = makeAdmin(raw);
  if (admin === undefined) {
    return undefined;
  }
  return AuthorizedTask.trySeal({ title, assignee: admin });
}
`;

const API_CLEAN = `
import { Shape, boundary } from "sound-ts";
import { AuthorizedTask, createAuthorizedTask } from "./task.sound.ts";
import type { RawUser } from "./auth.sound.ts";

export const executeTask = boundary(
  [Shape.brand(AuthorizedTask), Shape.str],
  (task, prefix): string => prefix + ":" + task.assignee.name + ":" + task.title,
);

export const handleRequest = boundary(
  [Shape.record({ name: Shape.str, role: Shape.str }), Shape.str],
  (raw, title): string => {
    const task = createAuthorizedTask(raw, title);
    return task === undefined ? "DENIED" : executeTask(task, "OK");
  },
);
`;

const TASK_WITH_SEAL_GATE = `
import { Sealed, Shape, type Infer } from "sound-ts";
import { AdminUser } from "./auth.sound.ts";

export const AuthorizedTask = Sealed(
  "AuthorizedTask",
  Shape.record({ assignee: Shape.brand(AdminUser), title: Shape.str }),
  (t): boolean => t.assignee.role === "admin" && t.title !== "",
);
export type AuthorizedTask = Infer<typeof AuthorizedTask>;

export function forceTask(admin: AdminUser, title: string): AuthorizedTask {
  return AuthorizedTask.seal({ assignee: admin, title });
}
`;

function assertRejected(files: Readonly<Record<string, string>>, expectedCode?: string): void {
  const res = checkSources(files);
  assert.equal(res.ok, false, `Expected rejection (${expectedCode ?? "any"}), but kernel accepted.`);
  if (expectedCode) {
    const codes = (res.diagnostics ?? []).map((d) => d.code);
    assert.ok(
      codes.includes(expectedCode),
      `Expected diagnostic '${expectedCode}', got: ${JSON.stringify(res.diagnostics ?? res.error)}`,
    );
  }
}

describe("SoundTS v0.1 Lean Kernel Soundness & Localization", () => {
  it("verifies multi-module 2-brand AuthorizedTask + boundary with zero residual gates", () => {
    const res = checkSources({
      "auth.sound.ts": AUTH_CLEAN,
      "task.sound.ts": TASK_CLEAN,
      "api.sound.ts": API_CLEAN,
    });
    assert.equal(res.ok, true, JSON.stringify(res));
    assert.equal(res.totalResidual, 0);
    assert.equal(res.modules.length, 3);
    for (const m of res.modules) {
      assert.deepEqual(m.localResidual, []);
      assert.deepEqual(m.transResidual, []);
    }
    assert.match(res.manifest, /brand AdminUser/);
    assert.match(res.manifest, /brand AuthorizedTask/);
    assert.match(res.manifest, /export executeTask: \[boundary\]/);
    assert.match(res.manifest, /export handleRequest: \[boundary\]/);
    assert.match(res.manifest, /export makeAdmin: \[internal\]/);
  });

  it("extracts owner .seal wrap gate with envTys and localizes non-owner edits", () => {
    const base = checkSources({
      "auth.sound.ts": AUTH_CLEAN,
      "task.sound.ts": TASK_WITH_SEAL_GATE,
      "api.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { AdminUser } from "./auth.sound.ts";
import { forceTask } from "./task.sound.ts";

export const run = boundary(
  [Shape.brand(AdminUser), Shape.str],
  (admin, title): string => {
    const t = forceTask(admin, title);
    return t.title;
  },
);
`,
    });
    assert.equal(base.ok, true, JSON.stringify(base));
    assert.equal(base.totalResidual, 1);
    const taskMod = base.modules.find((m) => m.modName === "task")!;
    const apiMod = base.modules.find((m) => m.modName === "api")!;
    assert.equal(taskMod.localResidual.length, 1);
    assert.equal(taskMod.localResidual[0]!.tag, "AuthorizedTask");
    assert.equal(taskMod.localResidual[0]!.kind, "wrap");
    assert.ok(taskMod.localResidual[0]!.envTys.length > 0, "Expected ambient envTys on wrap gate");
    assert.deepEqual(apiMod.localResidual, []);
    assert.deepEqual(apiMod.transResidual, taskMod.localResidual);

    // Editing non-owner api.sound.ts leaves Γ completely unchanged
    const editedNonOwner = checkSources({
      "auth.sound.ts": AUTH_CLEAN,
      "task.sound.ts": TASK_WITH_SEAL_GATE,
      "api.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { AdminUser } from "./auth.sound.ts";
import { forceTask } from "./task.sound.ts";

export const run = boundary(
  [Shape.brand(AdminUser), Shape.str],
  (admin, title): string => {
    const t = forceTask(admin, title);
    return t.assignee.name + ":" + t.title;
  },
);
`,
    });
    assert.equal(editedNonOwner.ok, true, JSON.stringify(editedNonOwner));
    const apiMod2 = editedNonOwner.modules.find((m) => m.modName === "api")!;
    assert.deepEqual(apiMod2.localResidual, []);
    assert.deepEqual(apiMod2.transResidual, apiMod.transResidual);

    // Editing owner .seal expression changes ONLY task.sound.ts localResidual
    const editedOwner = checkSources({
      "auth.sound.ts": AUTH_CLEAN,
      "task.sound.ts": TASK_WITH_SEAL_GATE.replace(
        "{ assignee: admin, title }",
        '{ assignee: admin, title: title + "!" }',
      ),
      "api.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { AdminUser } from "./auth.sound.ts";
import { forceTask } from "./task.sound.ts";

export const run = boundary(
  [Shape.brand(AdminUser), Shape.str],
  (admin, title): string => forceTask(admin, title).title,
);
`,
    });
    assert.equal(editedOwner.ok, true, JSON.stringify(editedOwner));
    const taskMod2 = editedOwner.modules.find((m) => m.modName === "task")!;
    assert.notEqual(taskMod2.localResidual[0]!.expr, taskMod.localResidual[0]!.expr);
  });

  it("canonicalizes record field order across types, literals, and shapes", () => {
    const res = checkSources({
      "order.sound.ts": `
import { Sealed, Shape, boundary, type Infer } from "sound-ts";

export type A = { readonly z: bigint; readonly a: string };
export type B = { readonly a: string; readonly z: bigint };

export const Pair = Sealed(
  "Pair",
  Shape.record({ z: Shape.big, a: Shape.str }),
  (p): boolean => p.z > 0n && p.a !== "",
);
export type Pair = Infer<typeof Pair>;

export function swap(x: A): B {
  return x;
}

export const check = boundary(
  [Shape.record({ a: Shape.str, z: Shape.big })],
  (x): Pair | undefined => Pair.trySeal(swap({ z: x.z, a: x.a })),
);
`,
    });
    assert.equal(res.ok, true, JSON.stringify(res));
    assert.equal(res.totalResidual, 0);
  });

  it("supports user variable '__undef' alongside optional narrowing (C2 hygiene)", () => {
    const res = checkSources({
      "c2.sound.ts": `
export function useUndefName(x: string | undefined, __undef: string): string {
  if (x === undefined) {
    return __undef;
  }
  return x + ":" + __undef;
}
`,
    });
    assert.equal(res.ok, true, JSON.stringify(res));
  });

  it("rejects unauthorized non-owner .seal and .trySeal calls", () => {
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "evil.sound.ts": `
import { AdminUser, type RawUser } from "./auth.sound.ts";
export function forge(raw: RawUser): AdminUser {
  return AdminUser.seal(raw);
}
`,
      },
      "E_UNAUTHORIZED_SEAL",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "evil.sound.ts": `
import { AdminUser, type RawUser } from "./auth.sound.ts";
export function forgeTry(raw: RawUser): AdminUser | undefined {
  return AdminUser.trySeal(raw);
}
`,
      },
      "E_UNAUTHORIZED_SEAL",
    );
  });

  it("rejects .seal and .trySeal gates inside brand predicates via AllGates.decidable", () => {
    assertRejected(
      {
        "pred_seal.sound.ts": `
import { Sealed, Shape } from "sound-ts";
export const A = Sealed("A", Shape.str, (s): boolean => s !== "");
export const B = Sealed("B", Shape.str, (s): boolean => {
  const a = A.seal(s);
  return a === "ok";
});
`,
      },
      "E_GATE_IN_PRED",
    );

    assertRejected(
      {
        "pred_tryseal.sound.ts": `
import { Sealed, Shape } from "sound-ts";
export const A = Sealed("A", Shape.str, (s): boolean => s !== "");
export const B = Sealed("B", Shape.str, (s): boolean => {
  const a = A.trySeal(s);
  return a !== undefined;
});
`,
      },
      "E_GATE_IN_PRED",
    );
  });

  it("rejects duplicate tags, import cycles, shadowing, nested optionals, __proto__, type-only brand misuse", () => {
    // Duplicate brand tag across modules
    assertRejected(
      {
        "a.sound.ts": `
import { Sealed, Shape } from "sound-ts";
export const X = Sealed("DupTag", Shape.str, (s): boolean => s !== "");
`,
        "b.sound.ts": `
import { Sealed, Shape } from "sound-ts";
export const Y = Sealed("DupTag", Shape.str, (s): boolean => s === "ok");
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

    // Variable shadowing (closes C1/M5) and brand-name shadowing
    assertRejected(
      {
        "shadow.sound.ts": `
export function f(x: string): string {
  const x: string = "override";
  return x;
}
`,
      },
      "E_SHADOWING",
    );

    assertRejected(
      {
        "shadow_brand.sound.ts": `
import { Sealed, Shape } from "sound-ts";
export const Tag = Sealed("Tag", Shape.str, (s): boolean => s !== "");
export function f(): string {
  const Tag: string = "hijack";
  return Tag;
}
`,
      },
      "E_SHADOWING",
    );

    // Unknown type-only import rejected
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "bad_type_imp.sound.ts": `
import type { DoesNotExist } from "./auth.sound.ts";
export function id(s: string): string { return s; }
`,
      },
      "E_UNKNOWN_TYPE_IMPORT",
    );

    // Lone UTF-16 surrogate literal rejected
    assertRejected(
      {
        "surr.sound.ts": `
export function bad(): string { return "\\uD800"; }
`,
      },
      "E_SYNTAX",
    );

    // Must-Fix #1: `undefined`, `Sealed`, `Shape`, `boundary` rejected in ALL binding positions
    assertRejected(
      {
        "undef_param.sound.ts": `
export function cast(undefined: string): string | undefined { return undefined; }
`,
      },
      "E_RESERVED_IDENT",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "undef_imp.sound.ts": `
import { AdminUser as undefined } from "./auth.sound.ts";
export function f(): string { return "ok"; }
`,
      },
      "E_RESERVED_IDENT",
    );

    assertRejected(
      {
        "sealed_bind.sound.ts": `
export function f(): string {
  const Sealed: string = "fake";
  return Sealed;
}
`,
      },
      "E_RESERVED_IDENT",
    );

    // Must-Fix #2: top-level mutable record `valDecl` rejected (primitives & primitive brands allowed)
    assertRejected(
      {
        "mutable_top.sound.ts": `
export const cfg: { readonly name: string } = { name: "root" };
`,
      },
      "E_MUTABLE_TOP_LEVEL",
    );

    const primValOk = checkSources({
      "prim_top.sound.ts": `
import { Sealed, Shape, type Infer } from "sound-ts";
export const NonEmpty = Sealed("NonEmpty", Shape.str, (s): boolean => s !== "");
export type NonEmpty = Infer<typeof NonEmpty>;
export const DEFAULT_TAG: string = "prod";
export const ROOT_NAME: NonEmpty | undefined = NonEmpty.trySeal("root");
export const LIMIT: bigint = 100n;
`,
    });
    assert.equal(primValOk.ok, true, JSON.stringify(primValOk));
    assert.equal(primValOk.totalResidual, 0);

    // Nested optional type (closes C3)
    assertRejected(
      {
        "opt.sound.ts": `
export type OptStr = string | undefined;
export function f(x: OptStr | undefined): boolean { return x === undefined; }
`,
      },
      "E_NESTED_OPTIONAL",
    );

    // Nested Shape.opt
    assertRejected(
      {
        "opt_shape.sound.ts": `
import { Shape, boundary } from "sound-ts";
export const f = boundary([Shape.opt(Shape.opt(Shape.str))], (x): boolean => x === undefined);
`,
      },
      "E_NESTED_OPTIONAL",
    );

    // Optional brand carrier
    assertRejected(
      {
        "opt_carrier.sound.ts": `
import { Sealed, Shape } from "sound-ts";
export const Bad = Sealed("Bad", Shape.opt(Shape.str), (s): boolean => s !== undefined);
`,
      },
      "E_OPTIONAL_CARRIER",
    );

    // __proto__ field banned
    assertRejected(
      {
        "proto.sound.ts": `
export type Bad = { readonly "__proto__": string };
`,
      },
      "E_FORBIDDEN_FIELD",
    );

    // import type used as runtime Shape.brand
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "bad.sound.ts": `
import { Shape, boundary } from "sound-ts";
import type { AdminUser } from "./auth.sound.ts";
export const f = boundary([Shape.brand(AdminUser)], (u): string => u.name);
`,
      },
      "E_UNKNOWN_BRAND",
    );

    // Boundary parameter annotation mismatch
    assertRejected(
      {
        "mismatch.sound.ts": `
import { Shape, boundary } from "sound-ts";
export const f = boundary([Shape.str], (x: bigint): bigint => x);
`,
      },
      "E_BOUNDARY_TYPE_MISMATCH",
    );

    // First-order function used as value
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

    // Extra field (width subtyping rejected)
    assertRejected(
      {
        "width.sound.ts": `
export type Small = { readonly a: string };
export function f(): Small {
  return { a: "ok", extra: "bad" };
}
`,
      },
      "E_FIELD_MISMATCH",
    );

    // Recursion rejected
    assertRejected(
      {
        "rec.sound.ts": `
export function loop(n: bigint): bigint {
  return loop(n);
}
`,
      },
      "E_UNKNOWN_FN",
    );

    // Unsupported syntax: as-cast, let, number, syntax error
    assertRejected(
      {
        "cast.sound.ts": `
export function f(s: string): string { return s as string; }
`,
      },
      "E_SYNTAX",
    );

    assertRejected(
      {
        "let_mut.sound.ts": `
export function f(s: string): string { let x = s; return x; }
`,
      },
      "E_SYNTAX",
    );

    assertRejected(
      {
        "num.sound.ts": `
export function f(n: number): number { return n; }
`,
      },
      "E_SYNTAX",
    );

    assertRejected(
      {
        "broken.sound.ts": `
export function f(s: string): string { return ;
`,
      },
      "E_SYNTAX",
    );
  });

  it("verifies Positive (AdminUser) + Reader-Free Negative (ApiKey) Seal composition with zero residual", () => {
    const res = checkSources({
      "auth.sound.ts": `
import { Sealed, Secret, Shape, type Infer } from "sound-ts";

export const AdminUser = Sealed(
  "AdminUser",
  Shape.record({ role: Shape.str, name: Shape.str }),
  (u): boolean => u.role === "admin" && u.name !== "",
);
export type AdminUser = Infer<typeof AdminUser>;

export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;
`,
      "api.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { AdminUser, ApiKey } from "./auth.sound.ts";

export const formatAuditLog = boundary(
  [Shape.record({ user: Shape.brand(AdminUser), apiKey: Shape.secret(ApiKey) })],
  (req): { readonly actor: AdminUser; readonly message: string } => ({
    actor: req.user,
    message: "AUDIT:" + req.user.name,
  }),
);

export const buildRequestPlan = boundary(
  [Shape.brand(AdminUser), Shape.secret(ApiKey)],
  (user, apiKey): { readonly actor: AdminUser; readonly targetUrl: string; readonly authKey: ApiKey } => ({
    actor: user,
    targetUrl: "https://api.example.com/users/" + user.name,
    authKey: apiKey,
  }),
);

export const hasApiKey = boundary(
  [Shape.opt(Shape.secret(ApiKey))],
  (maybeKey): boolean => maybeKey !== undefined,
);
`,
    });
    assert.equal(res.ok, true, JSON.stringify(res));
    assert.equal(res.totalResidual, 0);
    const apiMod = res.modules.find((m) => m.modName === "api")!;
    assert.deepEqual(apiMod.secrets, ["ApiKey"]);
    assert.match(res.manifest, /secrets \(non-interfering\): ApiKey/);
  });

  it("blocks all red-team Secret inspection, coercion, forgery, collision, and reveal attempts inside *.sound.ts", () => {
    const SECRET_AUTH = `
import { Sealed, Secret, Shape, type Infer } from "sound-ts";
export const AdminUser = Sealed("AdminUser", Shape.str, (s): boolean => s !== "");
export type AdminUser = Infer<typeof AdminUser>;
export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;
`;

    // 1. Concatenating a Secret
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "leak_concat.sound.ts": `
import type { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): string { return "Bearer " + k; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    // 2. Comparing a Secret to a literal
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "leak_eq_lit.sound.ts": `
import type { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): boolean { return k === "sk-live"; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    // 3. Comparing two Secrets (leaks equality bit!)
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "leak_eq_pair.sound.ts": `
import type { ApiKey } from "./auth.sound.ts";
export function leak(k1: ApiKey, k2: ApiKey): boolean { return k1 === k2; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    // 4. Coercing a Secret to its carrier type
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "leak_coerce.sound.ts": `
import type { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): string { return k; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    // 5. Property access on a Secret
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "leak_prop.sound.ts": `
import type { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): string { return k.length; }
`,
      },
      "E_NOT_RECORD",
    );

    // 6. Calling .reveal / .conceal inside *.sound.ts
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "leak_reveal.sound.ts": `
import { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): string { return ApiKey.reveal(k); }
`,
      },
      "E_SYNTAX",
    );

    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "forge_conceal.sound.ts": `
import { ApiKey } from "./auth.sound.ts";
export function forge(): ApiKey { return ApiKey.conceal("fake"); }
`,
      },
      "E_SYNTAX",
    );

    // 7. Calling .seal / .trySeal on a Secret, or mixing Shape.brand / Shape.secret
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "forge_seal.sound.ts": `
import { ApiKey } from "./auth.sound.ts";
export function forge(): ApiKey { return ApiKey.seal("fake"); }
`,
      },
      "E_UNKNOWN_BRAND",
    );

    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "mix_brand.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { ApiKey } from "./auth.sound.ts";
export const f = boundary([Shape.brand(ApiKey)], (k): ApiKey => k);
`,
      },
      "E_UNKNOWN_BRAND",
    );

    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "mix_secret.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { AdminUser } from "./auth.sound.ts";
export const f = boundary([Shape.secret(AdminUser)], (u): AdminUser => u);
`,
      },
      "E_UNKNOWN_SECRET",
    );

    // 8. CRITICAL: Tag collision between Sealed brand and Secret MUST be rejected
    assertRejected(
      {
        "a.sound.ts": `
import { Sealed, Shape } from "sound-ts";
export const Foo = Sealed("SharedTag", Shape.str, (s): boolean => s !== "");
`,
        "b.sound.ts": `
import { Secret, Shape } from "sound-ts";
export const Bar = Secret("SharedTag", Shape.str);
`,
      },
      "E_DUPLICATE_BRAND_TAG",
    );

    // 9. Duplicate Secret tags across modules
    assertRejected(
      {
        "a.sound.ts": `
import { Secret, Shape } from "sound-ts";
export const K1 = Secret("DupSec", Shape.str);
`,
        "b.sound.ts": `
import { Secret, Shape } from "sound-ts";
export const K2 = Secret("DupSec", Shape.big);
`,
      },
      "E_DUPLICATE_BRAND_TAG",
    );

    // 10. Non-primitive Secret carriers rejected
    assertRejected(
      {
        "rec_sec.sound.ts": `
import { Secret, Shape } from "sound-ts";
export const Bad = Secret("Bad", Shape.record({ a: Shape.str }));
`,
      },
      "E_INVALID_SECRET_CARRIER",
    );

    assertRejected(
      {
        "opt_sec.sound.ts": `
import { Secret, Shape } from "sound-ts";
export const Bad = Secret("Bad", Shape.opt(Shape.str));
`,
      },
      "E_INVALID_SECRET_CARRIER",
    );

    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "brand_sec.sound.ts": `
import { Secret, Shape } from "sound-ts";
import { AdminUser } from "./auth.sound.ts";
export const Bad = Secret("Bad", Shape.brand(AdminUser));
`,
      },
      "E_INVALID_SECRET_CARRIER",
    );

    // 11. Type-only Secret import used at runtime in Shape.secret
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "type_sec.sound.ts": `
import { Shape, boundary } from "sound-ts";
import type { ApiKey } from "./auth.sound.ts";
export const f = boundary([Shape.secret(ApiKey)], (k): ApiKey => k);
`,
      },
      "E_UNKNOWN_SECRET",
    );

    // 12. Shadowing reserved `Secret` or a declared Secret identifier
    assertRejected(
      {
        "shadow_kw.sound.ts": `
export function f(): string {
  const Secret: string = "hijack";
  return Secret;
}
`,
      },
      "E_RESERVED_IDENT",
    );

    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "shadow_sec.sound.ts": `
import { ApiKey } from "./auth.sound.ts";
export function f(): string {
  const ApiKey: string = "hijack";
  return ApiKey;
}
`,
      },
      "E_SHADOWING",
    );

    // 13. Inspecting a Secret field inside a Sealed brand predicate
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "pred_leak.sound.ts": `
import { Sealed, Shape } from "sound-ts";
import { ApiKey } from "./auth.sound.ts";
export const BadReq = Sealed(
  "BadReq",
  Shape.record({ key: Shape.secret(ApiKey) }),
  (r): boolean => r.key === "sk-live",
);
`,
      },
      "E_TYPE_MISMATCH",
    );

    // 14. CRITICAL Term-Seam Regression: TypeScript `this` parameter erasure MUST be rejected!
    // (V8 type-stripping erases `this: ApiKey` and shifts all remaining arguments left by 1.)
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "this_param_fn.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { ApiKey } from "./auth.sound.ts";
function pick(this: ApiKey, s: string): string { return s; }
export const audit = boundary([Shape.secret(ApiKey), Shape.str], (k, s): string => pick(k, s));
`,
      },
      "E_SYNTAX",
    );

    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "this_param_arrow.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { ApiKey } from "./auth.sound.ts";
export const audit = boundary([Shape.secret(ApiKey), Shape.str], (this: ApiKey, s: string): string => s);
`,
      },
      "E_SYNTAX",
    );

    // Also verify Lean's own reservedIdents rejects `this` (even if parser.ts were bypassed!),
    // `arguments` / `eval` parameters, and cross-namespace duplicate imports
    const rawThisRes = runKernelCheck({
      files: [
        {
          modName: "bypass",
          filePath: "/virtual/bypass.sound.ts",
          imports: [],
          decls: [
            {
              kind: "fnDecl",
              exported: true,
              isBoundary: false,
              name: "pick",
              params: [
                { name: "this", ty: { kind: "prim", name: "string" }, shape: null },
                { name: "s", ty: { kind: "prim", name: "string" }, shape: null },
              ],
              retTy: { kind: "prim", name: "string" },
              body: [{ kind: "ret", expr: { kind: "var", name: "s", span: { line: 1, col: 1 } }, span: { line: 1, col: 1 } }],
              span: { line: 1, col: 1 },
            },
          ],
        },
      ],
    });
    assert.equal(rawThisRes.ok, false);
    assert.ok((rawThisRes.diagnostics ?? []).some((d) => d.code === "E_RESERVED_IDENT"));

    assertRejected(
      {
        "bad_args.sound.ts": `
export function f(arguments: string): string { return arguments; }
`,
      },
      "E_RESERVED_IDENT",
    );

    assertRejected(
      {
        "auth.sound.ts": `
import { Sealed, Shape } from "sound-ts";
export const Email = Sealed("Email", Shape.str, (s): boolean => s !== "");
export function helper(s: string): string { return s; }
`,
        "dup_imp.sound.ts": `
import { helper as X, Email as X } from "./auth.sound.ts";
export function f(s: string): string { return X(s); }
`,
      },
      "E_SHADOWING",
    );
  });

  it("keeps SoundTs/Model strictly isolated from Frontend, Cli, Json, and IO", () => {
    const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
    const modelDir = path.join(repoRoot, "SoundTs", "Model");
    const files = fs
      .readdirSync(modelDir)
      .filter((f) => f.endsWith(".lean"))
      .sort();
    assert.ok(files.length > 0, "Expected Lean files under SoundTs/Model/");
    for (const file of files) {
      const content = fs.readFileSync(path.join(modelDir, file), "utf8");
      for (const line of content.split(/\r?\n/)) {
        const trimmed = line.trim();
        const m = /^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)/.exec(trimmed);
        if (m) {
          const target = m[1]!;
          assert.ok(
            target.startsWith("Residual.") || target.startsWith("SoundTs.Model."),
            `SoundTs/Model/${file} has forbidden import '${target}' (must only import Residual.* or SoundTs.Model.*)`,
          );
        }
      }
    }
  });
});
