import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { checkSources, runKernelCheck, snapshotSources, type TsCstNode } from "@sound-ts/cli";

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

export const DEFAULT_PREFIX: string = "OK";

export const executeTask = boundary(
  [Shape.brand(AuthorizedTask), Shape.str],
  (task, prefix): string => prefix + ":" + task.assignee.name + ":" + task.title,
);

export const handleRequest = boundary(
  [Shape.record({ name: Shape.str, role: Shape.str }), Shape.str],
  (raw, title): string => {
    const task = createAuthorizedTask(raw, title);
    return task === undefined ? "DENIED" : executeTask(task, DEFAULT_PREFIX);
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

const SECRET_AUTH = `
import { Sealed, Secret, Shape, type Infer } from "sound-ts";
export const AdminUser = Sealed(
  "AdminUser",
  Shape.record({ role: Shape.str, name: Shape.str }),
  (u): boolean => u.role === "admin" && u.name !== "",
);
export type AdminUser = Infer<typeof AdminUser>;
export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;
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

describe("SoundTS v0.1 Lean Kernel Soundness, CST Integrity & Localization", () => {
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

  it("extracts owner .seal wrap gate with clean envTys (no bogus undefined) and localizes non-owner edits", () => {
    const base = checkSources({
      "auth.sound.ts": AUTH_CLEAN,
      "task.sound.ts": TASK_WITH_SEAL_GATE,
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
    assert.equal(base.ok, true, JSON.stringify(base));
    assert.equal(base.totalResidual, 1);
    const taskMod = base.modules.find((m) => m.modName === "task")!;
    const apiMod = base.modules.find((m) => m.modName === "api")!;
    assert.equal(taskMod.localResidual.length, 1);
    assert.equal(taskMod.localResidual[0]!.tag, "AuthorizedTask");
    assert.equal(taskMod.localResidual[0]!.kind, "wrap");
    assert.ok(taskMod.localResidual[0]!.envTys.length > 0, "Expected ambient envTys on wrap gate");
    assert.equal(taskMod.localResidual[0]!.envTys[0], "#0: string");
    assert.ok(
      !taskMod.localResidual[0]!.envTys.some((e) => e.endsWith(": undefined")),
      `Unexpected bogus ': undefined' in envTys: ${JSON.stringify(taskMod.localResidual[0]!.envTys)}`,
    );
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

    // Editing owner .seal expression updates ONLY task.sound.ts localResidual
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

  it("verifies Positive (AdminUser) + Reader-Free Negative (ApiKey) Seal composition with zero residual", () => {
    const res = checkSources({
      "auth.sound.ts": SECRET_AUTH,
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

  it("rejects unauthorized .seal/.trySeal and predicate gates (AllGates.decidable)", () => {
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "evil_seal.sound.ts": `
import { AdminUser, type RawUser } from "./auth.sound.ts";
export function forge(raw: RawUser): AdminUser { return AdminUser.seal(raw); }
`,
      },
      "E_UNAUTHORIZED_SEAL",
    );

    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "evil_try.sound.ts": `
import { AdminUser, type RawUser } from "./auth.sound.ts";
export function forgeTry(raw: RawUser): AdminUser | undefined { return AdminUser.trySeal(raw); }
`,
      },
      "E_UNAUTHORIZED_SEAL",
    );

    assertRejected(
      {
        "pred_gate.sound.ts": `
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

  it("rejects distinct semantic, type, Secret, and Pass-1/3 scope violations", () => {
    // Sealed / Secret tag collision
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

    // Mutable top-level record
    assertRejected(
      {
        "mutable_top.sound.ts": `
export const cfg: { readonly name: string } = { name: "root" };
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
        "auth.sound.ts": SECRET_AUTH,
        "type_brand.sound.ts": `
import { Shape, boundary } from "sound-ts";
import type { AdminUser } from "./auth.sound.ts";
export const f = boundary([Shape.brand(AdminUser)], (u): string => u.name);
`,
      },
      "E_UNKNOWN_BRAND",
    );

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

    // Width subtyping (extra field)
    assertRejected(
      {
        "width.sound.ts": `
export type Small = { readonly a: string };
export function f(): Small { return { a: "ok", extra: "bad" }; }
`,
      },
      "E_FIELD_MISMATCH",
    );

    // Recursion
    assertRejected(
      {
        "rec.sound.ts": `
export function loop(n: bigint): bigint { return loop(n); }
`,
      },
      "E_UNKNOWN_FN",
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

    // Reserved identifier
    assertRejected(
      {
        "reserved.sound.ts": `
export function cast(undefined: string): string | undefined { return undefined; }
`,
      },
      "E_RESERVED_IDENT",
    );

    // Secret op/coercion, brand-predicate leak, and .reveal
    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "sec_eq.sound.ts": `
import type { ApiKey } from "./auth.sound.ts";
export function leak(k1: ApiKey, k2: ApiKey): boolean { return k1 === k2; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "sec_coerce.sound.ts": `
import type { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): string { return k; }
`,
      },
      "E_TYPE_MISMATCH",
    );

    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "sec_pred.sound.ts": `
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

    assertRejected(
      {
        "auth.sound.ts": SECRET_AUTH,
        "sec_reveal.sound.ts": `
import { ApiKey } from "./auth.sound.ts";
export function leak(k: ApiKey): string { return ApiKey.reveal(k); }
`,
      },
      "E_SYNTAX",
    );

    // Pass-1 / Pass-3 hygiene collisions
    assertRejected(
      {
        "auth.sound.ts": AUTH_CLEAN,
        "imp_brand_clash.sound.ts": `
import { Sealed, Shape } from "sound-ts";
import { makeAdmin } from "./auth.sound.ts";
export const makeAdmin = Sealed("Clash", Shape.str, (s): boolean => s !== "");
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
import { Sealed } from "sound-ts";
import { Sealed } from "sound-ts";
export function f(s: string): string { return s; }
`,
      },
      "E_SHADOWING",
    );

    assertRejected(
      {
        "double_companion.sound.ts": `
import { Sealed, Shape, type Infer } from "sound-ts";
export const Foo = Sealed("Foo", Shape.str, (s): boolean => s !== "");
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

    // 2. Local `declare const` (erased by Node 26 -> ReferenceError / outer scope capture)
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

    // 3. `await using` (non-const VariableDeclarationList)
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

    // 4. Empty `import {}` (runtime side-effect import!)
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

    // 6. All-type-specifier value import `import { type X }` (Node 26 leaves runtime `import {}`!)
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
    // Lean's `verifyLeavesSpellSource` MUST reject the mismatch!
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
