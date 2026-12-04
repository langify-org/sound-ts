import assert from "node:assert/strict";
import * as fs from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import * as path from "node:path";
import { after, before, describe, it } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import {
  runKernelCheck,
  runKernelEval,
  runKernelValidateBoundary,
  runKernelValidateBrand,
  snapshotProjectFromFiles,
} from "@sound-ts/cli";
import type { TsProjectSnapshot } from "@sound-ts/cli/snapshot";

const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
const TMP_DIR = path.join(TESTS_DIR, `.tmp-diff-${process.pid}`);

const DIFF_FILES: Readonly<Record<string, string>> = {
  "auth.sound.ts": `
import { Sealed, Secret, Shape, type Infer } from "sound-ts";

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

export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;

export function makeAdmin(raw: RawUser): AdminUser | undefined {
  return AdminUser.trySeal(raw);
}
`,
  "task.sound.ts": `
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
`,
  "api.sound.ts": `
import { Shape, boundary } from "sound-ts";
import { AdminUser, ApiKey } from "./auth.sound.ts";
import { AuthorizedTask, createAuthorizedTask } from "./task.sound.ts";

export const runTaskPipeline = boundary(
  [Shape.record({ name: Shape.str, role: Shape.str }), Shape.str],
  (raw, title): string => {
    const task = createAuthorizedTask(raw, title);
    return task === undefined ? "DENIED" : task.assignee.name + ":" + task.title;
  },
);

export const DEFAULT_PREFIX: string = "DEFAULT";

export const executeTask = boundary(
  [Shape.brand(AuthorizedTask), Shape.opt(Shape.str)],
  (task, tag): string => {
    const prefix: string = tag === undefined ? DEFAULT_PREFIX : tag;
    return prefix + "/" + task.assignee.name + "/" + task.title;
  },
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
};

describe("SoundTS v0.1 Dual-Seam Differential Oracle (Term Seam + Value Seam)", () => {
  let project: TsProjectSnapshot;
  let authMod: Record<string, unknown>;
  let taskMod: Record<string, unknown>;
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
    assert.equal(checkRes.totalResidual, 0);

    // Direct-Exec: V8 imports the EXACT `.sound.ts` files checked by the Lean kernel!
    authMod = (await import(pathToFileURL(path.join(TMP_DIR, "auth.sound.ts")).href)) as Record<string, unknown>;
    taskMod = (await import(pathToFileURL(path.join(TMP_DIR, "task.sound.ts")).href)) as Record<string, unknown>;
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

  it("Term Seam: VerifiedProject.eval matches Node 26 V8 across modules, brands, bigints, optionals, and C2", () => {
    const cases: readonly {
      readonly mod: string;
      readonly v8Mod: () => Record<string, unknown>;
      readonly fn: string;
      readonly args: readonly unknown[];
    }[] = [
      { mod: "auth", v8Mod: () => authMod, fn: "makeAdmin", args: [{ role: "admin", name: "alice" }] },
      { mod: "auth", v8Mod: () => authMod, fn: "makeAdmin", args: [{ role: "guest", name: "bob" }] },
      { mod: "task", v8Mod: () => taskMod, fn: "createAuthorizedTask", args: [{ role: "admin", name: "alice" }, "ship"] },
      { mod: "task", v8Mod: () => taskMod, fn: "createAuthorizedTask", args: [{ role: "admin", name: "alice" }, ""] },
      { mod: "api", v8Mod: () => apiMod, fn: "runTaskPipeline", args: [{ role: "admin", name: "alice" }, "deploy"] },
      { mod: "api", v8Mod: () => apiMod, fn: "runTaskPipeline", args: [{ role: "guest", name: "mallory" }, "deploy"] },
      {
        mod: "api",
        v8Mod: () => apiMod,
        fn: "executeTask",
        args: [{ assignee: { role: "admin", name: "alice" }, title: "release" }, "PROD"],
      },
      {
        mod: "api",
        v8Mod: () => apiMod,
        fn: "executeTask",
        args: [{ assignee: { role: "admin", name: "alice" }, title: "release" }, undefined],
      },
      { mod: "api", v8Mod: () => apiMod, fn: "bigMath", args: [9007199254740993n, -1000000000000000000n] },
      { mod: "api", v8Mod: () => apiMod, fn: "bigMath", args: [0n, 0n] },
      { mod: "api", v8Mod: () => apiMod, fn: "bigMath", args: [-5n, 3n] },
      { mod: "api", v8Mod: () => apiMod, fn: "boolLogic", args: [true, false] },
      { mod: "api", v8Mod: () => apiMod, fn: "boolLogic", args: [false, false] },
      { mod: "api", v8Mod: () => apiMod, fn: "c2UndefName", args: [undefined, "FALLBACK"] },
      { mod: "api", v8Mod: () => apiMod, fn: "c2UndefName", args: ["OK", "FALLBACK"] },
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

  it("Non-Interference Differential: Positive (AdminUser) + Negative (ApiKey) match across Lean evalDAG and V8", () => {
    const ApiKey = authMod["ApiKey"] as {
      readonly conceal: (v: string) => unknown;
      readonly reveal: (v: unknown) => string;
    };
    const formatAuditLog = apiMod["formatAuditLog"] as (req: unknown) => unknown;
    const buildRequestPlan = apiMod["buildRequestPlan"] as (u: unknown, k: unknown) => {
      readonly actor: unknown;
      readonly targetUrl: string;
      readonly authKey: unknown;
    };
    const hasApiKey = apiMod["hasApiKey"] as (k: unknown) => boolean;

    const admin = { role: "admin", name: "alice" };
    const k1 = ApiKey.conceal("sk-live-secret-alpha-001");
    const k2 = ApiKey.conceal("sk-live-totally-different-999");

    // 1. Secret-free return type (still containing Positive Seal AdminUser): outputs strictly equal across k1 != k2!
    const leanLog1 = runKernelEval(project, "api", "formatAuditLog", [{ user: admin, apiKey: k1 }]);
    const leanLog2 = runKernelEval(project, "api", "formatAuditLog", [{ user: admin, apiKey: k2 }]);
    assert.equal(leanLog1.ok, true, JSON.stringify(leanLog1));
    assert.equal(leanLog2.ok, true, JSON.stringify(leanLog2));
    const v8Log1 = formatAuditLog({ user: admin, apiKey: k1 });
    const v8Log2 = formatAuditLog({ user: admin, apiKey: k2 });
    assert.deepEqual(v8Log1, leanLog1.value);
    assert.deepEqual(v8Log2, leanLog2.value);
    assert.deepEqual(v8Log1, v8Log2);
    assert.deepEqual(leanLog1.value, leanLog2.value);

    // 2. Mixed return type: public fields (actor, targetUrl) strictly invariant, Secret authKey passes through intact!
    const leanPlan1 = runKernelEval(project, "api", "buildRequestPlan", [admin, k1]);
    const leanPlan2 = runKernelEval(project, "api", "buildRequestPlan", [admin, k2]);
    assert.equal(leanPlan1.ok, true, JSON.stringify(leanPlan1));
    assert.equal(leanPlan2.ok, true, JSON.stringify(leanPlan2));
    const v8Plan1 = buildRequestPlan(admin, k1);
    const v8Plan2 = buildRequestPlan(admin, k2);
    assert.deepEqual(v8Plan1, leanPlan1.value);
    assert.deepEqual(v8Plan2, leanPlan2.value);
    assert.deepEqual(v8Plan1.actor, v8Plan2.actor);
    assert.equal(v8Plan1.targetUrl, v8Plan2.targetUrl);
    assert.equal(ApiKey.reveal(v8Plan1.authKey), "sk-live-secret-alpha-001");
    assert.equal(ApiKey.reveal(v8Plan2.authKey), "sk-live-totally-different-999");

    // 3. Optional Secret presence check (outside the box) matches across Lean & V8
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
  });

  it("Value Seam: Lean decodeDataVal + checkDataRel (proved <-> Rel) matches V8 trySeal and boundary", () => {
    const AdminUser = authMod["AdminUser"] as { readonly trySeal: (v: unknown) => unknown };
    const AuthorizedTask = taskMod["AuthorizedTask"] as { readonly trySeal: (v: unknown) => unknown };
    const executeTask = apiMod["executeTask"] as (...args: unknown[]) => unknown;
    const bigMath = apiMod["bigMath"] as (...args: unknown[]) => unknown;
    const formatAuditLog = apiMod["formatAuditLog"] as (...args: unknown[]) => unknown;

    // 1. Brand trySeal differential matrix (AdminUser & nested AuthorizedTask)
    const brandInputs: readonly { readonly tag: string; readonly brand: { readonly trySeal: (v: unknown) => unknown }; readonly input: unknown; readonly label: string }[] = [
      { tag: "AdminUser", brand: AdminUser, input: { role: "admin", name: "alice" }, label: "valid admin" },
      { tag: "AdminUser", brand: AdminUser, input: { name: "alice", role: "admin" }, label: "valid admin reversed keys" },
      { tag: "AdminUser", brand: AdminUser, input: { role: "guest", name: "alice" }, label: "wrong role" },
      { tag: "AdminUser", brand: AdminUser, input: { role: "admin", name: "" }, label: "empty name" },
      { tag: "AdminUser", brand: AdminUser, input: { role: "admin" }, label: "missing field" },
      { tag: "AdminUser", brand: AdminUser, input: { role: "admin", name: "alice", extra: "x" }, label: "extra field" },
      { tag: "AdminUser", brand: AdminUser, input: { role: "admin", name: 123n }, label: "bigint where string expected" },
      { tag: "AdminUser", brand: AdminUser, input: null, label: "null" },
      { tag: "AdminUser", brand: AdminUser, input: undefined, label: "undefined" },
      { tag: "AdminUser", brand: AdminUser, input: 42, label: "number" },
      { tag: "AdminUser", brand: AdminUser, input: [], label: "array" },
      {
        tag: "AuthorizedTask",
        brand: AuthorizedTask,
        input: { assignee: { role: "admin", name: "alice" }, title: "deploy" },
        label: "valid nested brand",
      },
      {
        tag: "AuthorizedTask",
        brand: AuthorizedTask,
        input: { assignee: { role: "guest", name: "alice" }, title: "deploy" },
        label: "invalid inner AdminUser predicate",
      },
      {
        tag: "AuthorizedTask",
        brand: AuthorizedTask,
        input: { assignee: { role: "admin", name: "" }, title: "deploy" },
        label: "inner AdminUser fails empty name (caught by recursive checkDataRel + validateAndFreeze!)",
      },
      {
        tag: "AuthorizedTask",
        brand: AuthorizedTask,
        input: { assignee: { role: "admin", name: "alice" }, title: "" },
        label: "outer AuthorizedTask predicate fails",
      },
    ];

    for (const tc of brandInputs) {
      const leanRes = runKernelValidateBrand(project, tc.tag, tc.input);
      assert.equal(leanRes.ok, true, `Lean validate failed (${tc.label}): ${JSON.stringify(leanRes)}`);
      const v8Accepted = tc.brand.trySeal(tc.input) !== undefined;
      assert.equal(
        v8Accepted,
        leanRes.valid,
        `Value-seam mismatch on ${tc.tag} [${tc.label}]: V8=${v8Accepted}, Lean=${leanRes.valid} (${leanRes.stage})`,
      );
    }

    // 2. Boundary multi-argument validation matrix
    const boundaryCases: readonly {
      readonly exportName: string;
      readonly v8Fn: (...args: unknown[]) => unknown;
      readonly args: readonly unknown[];
      readonly label: string;
    }[] = [
      {
        exportName: "executeTask",
        v8Fn: executeTask,
        args: [{ assignee: { role: "admin", name: "alice" }, title: "go" }, "TAG"],
        label: "valid task + string tag",
      },
      {
        exportName: "executeTask",
        v8Fn: executeTask,
        args: [{ assignee: { role: "admin", name: "alice" }, title: "go" }, undefined],
        label: "valid task + undefined opt",
      },
      {
        exportName: "executeTask",
        v8Fn: executeTask,
        args: [{ assignee: { role: "admin", name: "alice" }, title: "go" }, null],
        label: "null rejected for string | undefined",
      },
      {
        exportName: "executeTask",
        v8Fn: executeTask,
        args: [{ assignee: { role: "guest", name: "mallory" }, title: "pwn" }, "TAG"],
        label: "forged guest rejected at boundary",
      },
      {
        exportName: "executeTask",
        v8Fn: executeTask,
        args: [{ assignee: { role: "admin", name: "alice" }, title: "go" }],
        label: "arity mismatch",
      },
      { exportName: "bigMath", v8Fn: bigMath, args: [10n, -5n], label: "valid bigints" },
      { exportName: "bigMath", v8Fn: bigMath, args: ["10", -5n], label: "string rejected for bigint" },
      { exportName: "bigMath", v8Fn: bigMath, args: [10, -5n], label: "number rejected for bigint" },
      {
        exportName: "formatAuditLog",
        v8Fn: formatAuditLog,
        args: [{ user: { role: "admin", name: "alice" }, apiKey: "sk-live-1" }],
        label: "valid AdminUser + Secret ApiKey",
      },
      {
        exportName: "formatAuditLog",
        v8Fn: formatAuditLog,
        args: [{ user: { role: "admin", name: "alice" }, apiKey: 42 }],
        label: "non-string rejected for Secret ApiKey",
      },
      {
        exportName: "formatAuditLog",
        v8Fn: formatAuditLog,
        args: [{ user: { role: "guest", name: "mallory" }, apiKey: "sk-live-1" }],
        label: "forged guest rejected alongside valid Secret ApiKey",
      },
    ];

    for (const tc of boundaryCases) {
      const leanRes = runKernelValidateBoundary(project, "api", tc.exportName, tc.args);
      assert.equal(leanRes.ok, true, `Lean validateBoundary failed (${tc.label}): ${JSON.stringify(leanRes)}`);
      let v8Accepted = true;
      try {
        tc.v8Fn(...tc.args);
      } catch (err) {
        if (err instanceof TypeError) v8Accepted = false;
        else throw err;
      }
      assert.equal(
        v8Accepted,
        leanRes.valid,
        `Boundary value-seam mismatch on ${tc.exportName} [${tc.label}]: V8=${v8Accepted}, Lean=${leanRes.valid} (${leanRes.stage})`,
      );
    }
  });
});
