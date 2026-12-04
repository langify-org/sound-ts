import assert from "node:assert/strict";
import * as fs from "node:fs";
import * as path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import { checkSources } from "@sound-ts/cli";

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
        if (trimmed.startsWith("import ")) {
          const target = trimmed.slice("import ".length).trim();
          assert.ok(
            target.startsWith("Residual.") || target.startsWith("SoundTs.Model."),
            `SoundTs/Model/${file} has forbidden import '${target}' (must only import Residual.* or SoundTs.Model.*)`,
          );
        }
      }
    }
  });
});
