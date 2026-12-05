import assert from "node:assert/strict";
import * as fs from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import * as path from "node:path";
import { after, before, describe, it } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import {
  checkSources,
  runKernelCheck,
  runKernelEff,
  runKernelEval,
  snapshotProjectFromFiles,
  type ScriptedEffHandler,
} from "@sound-ts/cli";
import {
  SOUND_TS_OXLINT_OVERRIDE,
  SOUND_TS_UNUSED_VARS_IGNORE_PATTERN,
  soundTsEslintConfig,
  default as defaultEslintConfig,
} from "@sound-ts/cli/eslint";
import { Eff, Shape } from "sound-ts";
import type { TsProjectSnapshot } from "@sound-ts/cli/snapshot";

const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
const TMP_DIR = path.join(TESTS_DIR, `.tmp-wave4-${process.pid}`);

function assertRejectedCode(files: Readonly<Record<string, string>>, expectedCode: string): void {
  const res = checkSources(files);
  assert.equal(res.ok, false, `expected rejection ${expectedCode}, got ok: ${JSON.stringify(res)}`);
  assert.ok(
    (res.diagnostics ?? []).some((d) => d.code === expectedCode),
    `expected diagnostic code ${expectedCode}, got: ${JSON.stringify(res.diagnostics)}`,
  );
}

const WAVE4_ORACLE_FILES: Readonly<Record<string, string>> = {
  "wave4.sound.ts": `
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

// --- 1. Singleton string literals, Shape.literal, & tagged record -> union coercion ---

export type AppTag = "app";
export const AppTagShape = Shape.literal("app");
export const AppActorShape = Shape.record({
  kind: AppTagShape,
  appId: Shape.str,
});
export type AppActor = InferShape<typeof AppActorShape>;

export const UserActorShape = Shape.record({
  kind: Shape.literal("user"),
  userId: Shape.str,
});
export type UserActor = InferShape<typeof UserActorShape>;

export type Actor = AppActor | UserActor;

export const makeAppActor = boundary(
  [Shape.str],
  (appId: string): AppActor => ({ kind: "app", appId }),
);

export const widenAppToActor = boundary(
  [AppActorShape],
  (a: AppActor): Actor => a,
);

export function widenAppListToActors(xs: List<AppActor>): List<Actor> {
  return xs;
}

export function widenTagToString(t: AppTag): string {
  return t;
}

export function widenTagToEnum(t: AppTag): "app" | "user" {
  return t;
}

export type GenericRec = Data<{ kind: string; appId: string }>;
export function widenAppRecFields(a: AppActor): GenericRec {
  return a;
}

// Finite-domain singleton record proved at [P] via Verify.Discharge
export type AdminApp = Data<{ kind: "app"; isAdmin: boolean }>;
const canManageEns = (a: AdminApp, ok: boolean): boolean => ok === (a.kind === "app" && a.isAdmin);
export const canManage: Refined<(a: AdminApp) => boolean, typeof canManageEns> = (a) =>
  a.kind === "app" && a.isAdmin;

// --- 2. Shape.enumUnion & Shape.flags (finite MCP-style tool policy PROVED [P]) ---

export const ReadScopesShape = Shape.enum(["docs:read", "events:read"]);
export const WriteScopesShape = Shape.enum(["events:read", "events:write"]);
export const AdminScopeShape = Shape.literal("admin");

export const AllScopesShape = Shape.enumUnion(ReadScopesShape, WriteScopesShape, AdminScopeShape);
export type AllScope = InferShape<typeof AllScopesShape>;

export const ScopeFlagsShape = Shape.flags(AllScopesShape);
export type ScopeFlags = InferShape<typeof ScopeFlagsShape>;

export const ToolActionShape = Shape.enum(["readDocs", "writeEvent", "deleteAll"]);
export type ToolAction = InferShape<typeof ToolActionShape>;

const allowToolEns = (flags: ScopeFlags, action: ToolAction, allowed: boolean): boolean =>
  action === "deleteAll"
    ? allowed === flags.admin
    : action === "writeEvent"
      ? allowed === (flags.admin || flags["events:write"])
      : allowed === (flags.admin || flags["docs:read"]);

export const allowTool: Refined<
  (flags: ScopeFlags, action: ToolAction) => boolean,
  typeof allowToolEns
> = (flags, action) => {
  switch (action) {
    case "readDocs":
      return flags.admin || flags["docs:read"];
    case "writeEvent":
      return flags.admin || flags["events:write"];
    case "deleteAll":
      return flags.admin;
  }
};

export const checkToolBoundary = boundary(
  [ScopeFlagsShape, ToolActionShape],
  (flags: ScopeFlags, action: ToolAction): boolean => allowTool(flags, action),
);

// --- 3. Ternary type synthesis (without explicit local annotation) ---

export function synthTernaryDemo(flag: boolean, opt: string | undefined, actor: Actor): string {
  const prefix = flag ? "yes" : "no";
  const label = opt !== undefined ? opt : "none";
  const id = actor.kind === "app" ? actor.appId : actor.userId;
  const count = flag ? 1n : 0n;
  const suffix = count === 1n ? "!" : ".";
  return prefix + ":" + label + ":" + id + suffix;
}

// --- 4. .some / .every / primitive-only .includes ---

export const ScopeTag = Brand("ScopeTag", Shape.str);
export type ScopeTag = Infer<typeof ScopeTag>;

export function hasBigGtTen(xs: List<bigint>): boolean {
  return xs.some((n) => n > 10n);
}

export function allNonNeg(xs: List<bigint>): boolean {
  return xs.every((n) => n >= 0n);
}

export function includesStr(xs: List<string>, target: string): boolean {
  return xs.includes(target);
}

export function includesBig(xs: List<bigint>, target: bigint): boolean {
  return xs.includes(target);
}

export function includesBool(xs: List<boolean>, target: boolean): boolean {
  return xs.includes(target);
}

export function includesScope(xs: List<AllScope>, target: AllScope): boolean {
  return xs.includes(target);
}

export function includesBrandedTag(xs: List<ScopeTag>, target: ScopeTag): boolean {
  return xs.includes(target);
}

// --- 5. Plain-record { ...rec, field: val } spread ---

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

export type Profile = Data<{
  name: string;
  age: NonNeg;
  note: string | undefined;
  role: AllScope;
}>;

const bumpProfileEns = (p: Profile, res: Profile): boolean =>
  res.name === p.name && res.age === p.age + 1n && res.note === undefined;

export const bumpProfile: Refined<(p: Profile) => Profile, typeof bumpProfileEns> = (p) => {
  const next = { ...p, age: p.age + 1n, note: undefined };
  return next;
};

export function renameAppToActor(a: AppActor, newId: string): Actor {
  const updated = { ...a, appId: newId };
  return updated;
}

// Keep unused Brand/Opaque/Secret exports for runtime sanity
export const SecretToken = Secret("SecretToken", Shape.str);
export const OpaqueRec = Opaque("OpaqueRec", Shape.record({ x: Shape.big }));

// --- 6. Eff.do unit-valued if join points & unreachable trailing break; ---

export type LogCaps = Data<{
  log: Capability<"log", string, string>;
  db: Resource<"db", string, string>;
}>;

export const LogCapsShape = Shape.capRecord({
  log: Shape.cap("log", Shape.str),
  db: Shape.res("db", Shape.str),
});

export const runJoinPointDemo = boundary(
  [Shape.opt(Shape.str), Shape.bool, Shape.bool, LogCapsShape],
  (
    warn: string | undefined,
    useElse: boolean,
    withBracket: boolean,
    caps: LogCaps,
  ): Eff<"log" | "db", string> =>
    Eff.do(function* () {
      if (warn !== undefined) {
        yield* caps.log("warn:" + warn);
      }
      if (useElse) {
        yield* caps.log("branch:then");
      } else {
        yield* caps.log("branch:else");
      }
      if (withBracket) {
        yield* Eff.bracket(caps.db, "conn1", (h) => caps.log("in-db:" + h));
      }
      const tail = yield* caps.log("done");
      return tail;
    }),
);

export const runNestedSwitchWithBreak = boundary(
  [ToolActionShape, AllScopesShape, LogCapsShape],
  (action: ToolAction, scope: AllScope, caps: LogCaps): Eff<"log", bigint> =>
    Eff.do(function* () {
      switch (action) {
        case "readDocs": {
          switch (scope) {
            case "docs:read":
            case "admin":
              yield* caps.log("allow-read");
              return 1n;
            case "events:read":
            case "events:write":
              yield* caps.log("deny-read");
              return 0n;
          }
          break;
        }
        case "writeEvent":
          switch (scope) {
            case "events:write":
            case "admin":
              yield* caps.log("allow-write");
              return 2n;
            case "docs:read":
            case "events:read":
              yield* caps.log("deny-write");
              return 0n;
          }
          break;
        case "deleteAll": {
          if (scope === "admin") {
            yield* caps.log("allow-delete");
            return 3n;
          } else {
            yield* caps.log("deny-delete");
            return 0n;
          }
        }
        break;
      }
    }),
);
`,
};

describe("Wave 4: Minimal Frontend Desugars, Shape Builders, Differential Oracle & ESLint Preset", () => {
  let snapshot: TsProjectSnapshot;
  let v8Mod: Record<string, unknown>;

  before(async () => {
    fs.mkdirSync(TMP_DIR, { recursive: true });
    const absFiles: string[] = [];
    for (const [rel, code] of Object.entries(WAVE4_ORACLE_FILES)) {
      const abs = path.join(TMP_DIR, rel);
      fs.writeFileSync(abs, code, "utf8");
      absFiles.push(abs);
      // Verify Node 26 erasableSyntaxOnly stripping succeeds
      const stripped = stripTypeScriptTypes(code, { mode: "strip" });
      assert.ok(stripped.length > 0);
    }
    snapshot = snapshotProjectFromFiles(TMP_DIR, absFiles);
    const check = runKernelCheck(snapshot);
    assert.equal(check.ok, true, JSON.stringify(check, null, 2));
    assert.deepEqual(check.refuted, []);
    assert.deepEqual(check.abstractFailures, []);

    const mod = check.modules.find((m) => m.modName === "wave4")!;
    assert.equal(mod.grade, "PROVED", JSON.stringify(mod, null, 2));
    assert.equal(mod.stratum, "[P]");
    for (const ob of mod.obligations) {
      assert.equal(ob.verdict, "PROVED", `Expected PROVED for ${ob.kind} ${ob.fnName}: ${JSON.stringify(ob)}`);
      assert.equal(ob.stratum, "[P]");
    }

    const modUrl = pathToFileURL(path.join(TMP_DIR, "wave4.sound.ts")).href;
    v8Mod = (await import(modUrl)) as Record<string, unknown>;
  });

  after(() => {
    fs.rmSync(TMP_DIR, { recursive: true, force: true });
  });

  it("1. Eff.do unit if join points: Lean ≡ V8 differential oracle (no-else, if/else, narrowing, Eff.bracket) & scope hygiene rejections", async () => {
    const runJoinPointDemo = v8Mod["runJoinPointDemo"] as (
      w: string | undefined,
      useElse: boolean,
      withBracket: boolean,
      caps: unknown,
    ) => ReturnType<typeof Eff.pure>;

    const scenarios: readonly {
      readonly label: string;
      readonly args: readonly [string | undefined, boolean, boolean];
      readonly ext: Readonly<Record<string, ScriptedEffHandler>>;
      readonly res: Readonly<Record<string, ScriptedEffHandler>>;
    }[] = [
      {
        label: "warn present + then + bracket",
        args: ["disk-low", true, true],
        ext: {
          log: {
            cases: [
              { arg: "warn:disk-low", response: { kind: "ok", value: "ack-warn" } },
              { arg: "branch:then", response: { kind: "ok", value: "ack-then" } },
              { arg: "in-db:tx-99", response: { kind: "ok", value: "ack-db" } },
              { arg: "done", response: { kind: "ok", value: "final-ok" } },
            ],
            default: { kind: "ok", value: "fallback" },
          },
        },
        res: { db: { kind: "ok", value: "tx-99" } },
      },
      {
        label: "warn undefined + else + no bracket",
        args: [undefined, false, false],
        ext: {
          log: {
            cases: [
              { arg: "branch:else", response: { kind: "ok", value: "ack-else" } },
              { arg: "done", response: { kind: "ok", value: "final-else" } },
            ],
            default: { kind: "ok", value: "fallback" },
          },
        },
        res: { db: { kind: "ok", value: "unused" } },
      },
      {
        label: "bracket inner failure still releases resource before continuation",
        args: [undefined, true, true],
        ext: {
          log: {
            cases: [
              { arg: "branch:then", response: { kind: "ok", value: "ack-then" } },
              { arg: "in-db:tx-err", response: { kind: "err", reason: "io-boom" } },
            ],
            default: { kind: "ok", value: "fallback" },
          },
        },
        res: { db: { kind: "ok", value: "tx-err" } },
      },
    ];

    for (const sc of scenarios) {
      const leanRes = runKernelEff(snapshot, "wave4", "runJoinPointDemo", sc.args, sc.ext, sc.res);
      assert.equal(leanRes.ok, true, `${sc.label}: ${JSON.stringify(leanRes)}`);

      const logHandler = sc.ext["log"]!;
      const dbHandler = sc.res["db"]!;
      const dispatch = (h: ScriptedEffHandler, arg: unknown): unknown => {
        if ("cases" in h) {
          const hit = h.cases.find((c) => c.arg === arg);
          const chosen = hit ? hit.response : h.default!;
          if (chosen.kind === "err") throw new Error(chosen.reason);
          return chosen.value;
        }
        if (h.kind === "err") throw new Error(h.reason);
        return h.value;
      };
      const caps = {
        log: Eff.capability("log", Shape.str, (s: string) => dispatch(logHandler, s) as string),
        db: Eff.resource(
          "db",
          Shape.str,
          (a: string) => dispatch(dbHandler, a) as string,
          () => {},
        ),
      };
      const v8Res = await Eff.runTraced(runJoinPointDemo(sc.args[0], sc.args[1], sc.args[2], caps));
      assert.deepEqual(leanRes.outcome, v8Res.outcome, `outcome mismatch for ${sc.label}`);
      assert.deepEqual(leanRes.trace, v8Res.trace, `trace mismatch for ${sc.label}`);
    }

    // Scope hygiene: binding declared inside unit `if` MUST NOT escape to continuation
    assertRejectedCode(
      {
        "escape.sound.ts": `
import { Eff, type Capability } from "sound-ts";
export function bad(flag: boolean, log: Capability<"log", string, string>): Eff<"log", string> {
  return Eff.do(function* () {
    if (flag) {
      const secret = yield* log("hi");
      yield* log(secret);
    }
    return secret;
  });
}
`,
      },
      "E_UNKNOWN_VAR",
    );

    // Scope hygiene: narrowing inside `if (x !== undefined)` MUST NOT leak past join point
    assertRejectedCode(
      {
        "narrow_leak.sound.ts": `
import { Eff, type Capability } from "sound-ts";
export function bad(x: string | undefined, log: Capability<"log", string, string>): Eff<"log", string> {
  return Eff.do(function* () {
    if (x !== undefined) {
      yield* log(x);
    }
    return yield* log(x);
  });
}
`,
      },
      "E_TYPE_MISMATCH",
    );

    // Mixing early return in one branch of if/else with trailing statements is still rejected
    assertRejectedCode(
      {
        "mixed_ret.sound.ts": `
import { Eff, type Capability } from "sound-ts";
export function bad(flag: boolean, log: Capability<"log", string, string>): Eff<"log", string> {
  return Eff.do(function* () {
    if (flag) {
      return yield* log("early");
    } else {
      yield* log("fall");
    }
    return "after";
  });
}
`,
      },
      "E_TRAILING_STMT",
    );
  });

  it("2. Ternary type synthesis: matching arms pass without annotation (Lean ≡ V8), mismatched arms fail with E_ITE_NEEDS_TYPE", () => {
    const fn = v8Mod["synthTernaryDemo"] as (f: boolean, o: string | undefined, a: unknown) => string;
    const cases: readonly (readonly [boolean, string | undefined, unknown])[] = [
      [true, "hi", { kind: "app", appId: "a1" }],
      [false, undefined, { kind: "user", userId: "u7" }],
    ];
    for (const args of cases) {
      const lean = runKernelEval(snapshot, "wave4", "synthTernaryDemo", args);
      assert.equal(lean.ok, true, JSON.stringify(lean));
      assert.deepEqual(lean.value, fn(args[0], args[1], args[2]));
    }

    assertRejectedCode(
      {
        "bad_ite.sound.ts": `
export function f(flag: boolean): bigint {
  const x = flag ? 1n : "one";
  return 0n;
}
`,
      },
      "E_ITE_NEEDS_TYPE",
    );
  });

  it("3. Singleton string literals + Shape.literal + tagged record -> union coercion (Lean ≡ V8, PROVED [P], runtime validation)", () => {
    const makeApp = v8Mod["makeAppActor"] as (id: string) => unknown;
    const widenApp = v8Mod["widenAppToActor"] as (a: unknown) => unknown;
    const widenList = v8Mod["widenAppListToActors"] as (xs: unknown) => unknown;
    const widenTagStr = v8Mod["widenTagToString"] as (t: string) => string;
    const widenTagEnum = v8Mod["widenTagToEnum"] as (t: string) => string;
    const widenRec = v8Mod["widenAppRecFields"] as (a: unknown) => unknown;
    const canManage = v8Mod["canManage"] as (a: unknown) => boolean;

    const app = { kind: "app", appId: "svc-42" };
    for (const [name, fn, args] of [
      ["makeAppActor", makeApp, ["svc-42"]],
      ["widenAppToActor", widenApp, [app]],
      ["widenAppListToActors", widenList, [[app, { kind: "app", appId: "svc-99" }]]],
      ["widenTagToString", widenTagStr, ["app"]],
      ["widenTagToEnum", widenTagEnum, ["app"]],
      ["widenAppRecFields", widenRec, [app]],
      ["canManage", canManage, [{ kind: "app", isAdmin: true }]],
      ["canManage", canManage, [{ kind: "app", isAdmin: false }]],
    ] as const) {
      const lean = runKernelEval(snapshot, "wave4", name, args);
      assert.equal(lean.ok, true, `${name}: ${JSON.stringify(lean)}`);
      assert.deepEqual(lean.value, (fn as (...a: readonly unknown[]) => unknown)(...args), name);
    }

    // Runtime Shape.literal validation
    const LitShape = Shape.literal("app");
    assert.deepEqual(Shape.safeParse(LitShape, "app"), { ok: true, value: "app" });
    assert.equal(Shape.safeParse(LitShape, "user").ok, false);
    assert.equal(Shape.safeParse(LitShape, 42).ok, false);
    assert.equal(Shape.safeParse(LitShape, "\uD800").ok, false);
    assert.throws(() => Shape.literal(""), TypeError);
    assert.throws(() => Shape.literal("\uD800"), TypeError);
    assert.throws(() => Shape.literal(123 as unknown as string), TypeError);

    // Lean rejects empty Shape.literal("")
    assertRejectedCode(
      {
        "bad_lit.sound.ts": `
import { Shape } from "sound-ts";
export const Empty = Shape.literal("");
`,
      },
      "E_UNSUPPORTED_SHAPE",
    );
  });

  it("4. Shape.enumUnion & Shape.flags: finite MCP policy PROVED [P], Lean ≡ V8 parity, runtime deep-freeze & invalid-key rejection", () => {
    const checkToolBoundary = v8Mod["checkToolBoundary"] as (f: unknown, a: string) => boolean;
    const flagCases = [
      { admin: false, "docs:read": true, "events:read": false, "events:write": false },
      { admin: false, "docs:read": false, "events:read": true, "events:write": true },
      { admin: true, "docs:read": false, "events:read": false, "events:write": false },
    ];
    for (const flags of flagCases) {
      for (const action of ["readDocs", "writeEvent", "deleteAll"] as const) {
        const lean = runKernelEval(snapshot, "wave4", "checkToolBoundary", [flags, action]);
        assert.equal(lean.ok, true, JSON.stringify(lean));
        assert.equal(lean.value, checkToolBoundary(flags, action));
      }
    }

    // Runtime validation & deep-freeze for Shape.enumUnion and Shape.flags
    const A = Shape.enum(["read", "write"]);
    const B = Shape.literal("admin");
    const UnionShape = Shape.enumUnion(A, B);
    assert.deepEqual(Shape.safeParse(UnionShape, "read"), { ok: true, value: "read" });
    assert.deepEqual(Shape.safeParse(UnionShape, "admin"), { ok: true, value: "admin" });
    assert.equal(Shape.safeParse(UnionShape, "other").ok, false);

    const FlagsShape = Shape.flags(UnionShape);
    const parsed = Shape.safeParse(FlagsShape, { read: true, write: false, admin: false });
    assert.equal(parsed.ok, true);
    if (parsed.ok) {
      assert.equal(Object.isFrozen(parsed.value), true);
      assert.deepEqual(parsed.value, { read: true, write: false, admin: false });
    }
    // Missing key, extra invalid key, and non-boolean value rejected
    assert.equal(Shape.safeParse(FlagsShape, { read: true, write: false }).ok, false);
    assert.equal(
      Shape.safeParse(FlagsShape, { read: true, write: false, admin: false, bogus: true }).ok,
      false,
    );
    assert.equal(
      Shape.safeParse(FlagsShape, { read: "yes", write: false, admin: false }).ok,
      false,
    );

    // Invalid Shape arguments rejected at runtime and in Lean
    assert.throws(() => Shape.flags(Shape.str as never), TypeError);
    assert.throws(() => (Shape.enumUnion as (...a: unknown[]) => unknown)(A), TypeError);
    assert.throws(() => Shape.enumUnion(A, Shape.str as never), TypeError);

    assertRejectedCode(
      {
        "bad_flags.sound.ts": `
import { Shape } from "sound-ts";
export const Bad = Shape.flags(Shape.str);
`,
      },
      "E_UNSUPPORTED_SHAPE",
    );
    assertRejectedCode(
      {
        "bad_eu.sound.ts": `
import { Shape } from "sound-ts";
export const A = Shape.enum(["a", "b"]);
export const Bad = Shape.enumUnion(A, Shape.str);
`,
      },
      "E_UNSUPPORTED_SHAPE",
    );
  });

  it("5. .some, .every, and primitive-only .includes: Lean ≡ V8 parity + negative rejections for non-primitive .includes & Eff callbacks", () => {
    const calls: readonly (readonly [string, readonly unknown[]])[] = [
      ["hasBigGtTen", [[]]],
      ["hasBigGtTen", [[1n, 5n, 10n]]],
      ["hasBigGtTen", [[1n, 11n, 2n]]],
      ["allNonNeg", [[]]],
      ["allNonNeg", [[0n, 1n, 99n]]],
      ["allNonNeg", [[0n, -1n, 99n]]],
      ["includesStr", [[], "a"]],
      ["includesStr", [["a", "b", "c"], "b"]],
      ["includesStr", [["a", "b", "c"], "z"]],
      ["includesBig", [[1n, 2n, 3n], 2n]],
      ["includesBig", [[1n, 2n, 3n], 9n]],
      ["includesBool", [[false, false], true]],
      ["includesBool", [[false, true], true]],
      ["includesScope", [["docs:read", "admin"], "admin"]],
      ["includesScope", [["docs:read", "events:read"], "events:write"]],
      ["includesBrandedTag", [["t1", "t2"], "t2"]],
      ["includesBrandedTag", [["t1", "t2"], "t3"]],
    ];

    for (const [fnName, args] of calls) {
      const lean = runKernelEval(snapshot, "wave4", fnName, args);
      if (!lean.ok) assert.fail(`${fnName}: ${lean.error}`);
      const v8Val = (v8Mod[fnName] as (...a: readonly unknown[]) => unknown)(...args);
      assert.deepEqual(lean.value, v8Val, `${fnName}`);
    }

    // Reject .includes on List<Record>, List<Union>, List<List<T>>, List<Opaque>, List<Secret>, List<T | undefined>
    const badIncludesCases: readonly [string, string][] = [
      [
        "record",
        `import type { List } from "sound-ts";
export function f(xs: List<{ readonly a: bigint }>, v: { readonly a: bigint }): boolean {
  return xs.includes(v);
}`,
      ],
      [
        "union",
        `import type { List } from "sound-ts";
export type U = { readonly kind: "a" } | { readonly kind: "b" };
export function f(xs: List<U>, v: U): boolean { return xs.includes(v); }`,
      ],
      [
        "list",
        `import type { List } from "sound-ts";
export function f(xs: List<List<string>>, v: List<string>): boolean { return xs.includes(v); }`,
      ],
      [
        "opaque",
        `import { Opaque, Shape, type Infer, type List } from "sound-ts";
export const Id = Opaque("Id", Shape.str);
export type Id = Infer<typeof Id>;
export function f(xs: List<Id>, v: Id): boolean { return xs.includes(v); }`,
      ],
      [
        "secret",
        `import { Secret, Shape, type Infer, type List } from "sound-ts";
export const Key = Secret("Key", Shape.str);
export type Key = Infer<typeof Key>;
export function f(xs: List<Key>, v: Key): boolean { return xs.includes(v); }`,
      ],
      [
        "optional",
        `import type { List } from "sound-ts";
export function f(xs: List<string | undefined>, v: string | undefined): boolean { return xs.includes(v); }`,
      ],
    ];
    for (const [label, src] of badIncludesCases) {
      const res = checkSources({ [`bad_${label}.sound.ts`]: src });
      assert.equal(res.ok, false, `expected .includes rejection for ${label}`);
      assert.ok(
        (res.diagnostics ?? []).some(
          (d) =>
            d.code === "E_TYPE_MISMATCH" &&
            d.message.includes("'.includes' is only supported on lists of immutable primitives"),
        ),
        `unexpected diagnostics for ${label}: ${JSON.stringify(res.diagnostics)}`,
      );
    }

    // Reject Eff inside .some / .every callback
    assertRejectedCode(
      {
        "eff_some.sound.ts": `
import { Eff, type List } from "sound-ts";
export function f(xs: List<bigint>): boolean {
  return xs.some((_n) => {
    const _e = Eff.pure(true);
    return true;
  });
}
`,
      },
      "E_EFF_IN_PURE",
    );
    assertRejectedCode(
      {
        "eff_every.sound.ts": `
import { Eff, type List } from "sound-ts";
export function f(xs: List<bigint>): boolean {
  return xs.every((_n) => {
    const _e = Eff.pure(true);
    return true;
  });
}
`,
      },
      "E_EFF_IN_PURE",
    );
  });

  it("6. Plain-record { ...rec, field: val } spread: Lean ≡ V8 parity, refined fields PROVED [P], and nominal Brand/Opaque/union rejections", () => {
    const bumpProfile = v8Mod["bumpProfile"] as (p: unknown) => unknown;
    const renameApp = v8Mod["renameAppToActor"] as (a: unknown, id: string) => unknown;

    const p1 = { name: "Ada", age: 30n, note: "hello", role: "docs:read" };
    const leanBump = runKernelEval(snapshot, "wave4", "bumpProfile", [p1]);
    if (!leanBump.ok) assert.fail(`bumpProfile failed: ${leanBump.error}`);
    assert.deepEqual(leanBump.value, bumpProfile(p1));
    assert.deepEqual(leanBump.value, { name: "Ada", age: 31n, note: undefined, role: "docs:read" });

    const a1 = { kind: "app", appId: "old" };
    const leanRename = runKernelEval(snapshot, "wave4", "renameAppToActor", [a1, "new"]);
    if (!leanRename.ok) assert.fail(`renameAppToActor failed: ${leanRename.error}`);
    assert.deepEqual(leanRename.value, renameApp(a1, "new"));
    assert.deepEqual(leanRename.value, { kind: "app", appId: "new" });

    // Negative: Brand record spread rejected
    assertRejectedCode(
      {
        "brand_spread.sound.ts": `
import { Brand, Shape, type Infer } from "sound-ts";
export const User = Brand("User", Shape.record({ name: Shape.str }));
export type User = Infer<typeof User>;
export function f(u: User): { readonly name: string } {
  return { ...u, name: "bob" };
}
`,
      },
      "E_SPREAD_UNSUPPORTED",
    );

    // Negative: Opaque record spread rejected
    assertRejectedCode(
      {
        "opaque_spread.sound.ts": `
import { Opaque, Shape, type Infer } from "sound-ts";
export const Box = Opaque("Box", Shape.record({ x: Shape.big }));
export type Box = Infer<typeof Box>;
export function f(b: Box): { readonly x: bigint } {
  return { ...b, x: 1n };
}
`,
      },
      "E_SPREAD_UNSUPPORTED",
    );

    // Negative: Union spread rejected
    assertRejectedCode(
      {
        "union_spread.sound.ts": `
export type U = { readonly kind: "a"; readonly x: bigint } | { readonly kind: "b"; readonly y: string };
export function f(u: U): U {
  return { ...u };
}
`,
      },
      "E_SPREAD_UNSUPPORTED",
    );

    // Negative: Optional record spread rejected
    assertRejectedCode(
      {
        "opt_spread.sound.ts": `
export function f(r: { readonly x: bigint } | undefined): { readonly x: bigint } {
  return { ...r, x: 1n };
}
`,
      },
      "E_SPREAD_UNSUPPORTED",
    );

    // Negative: Multiple spreads rejected
    assertRejectedCode(
      {
        "multi_spread.sound.ts": `
export function f(a: { readonly x: bigint }, b: { readonly x: bigint }): { readonly x: bigint } {
  return { ...a, ...b };
}
`,
      },
      "E_SPREAD_UNSUPPORTED",
    );

    // Negative: Unknown override field rejected
    assertRejectedCode(
      {
        "unknown_override.sound.ts": `
export function f(r: { readonly x: bigint }): { readonly x: bigint } {
  return { ...r, extra: 2n };
}
`,
      },
      "E_UNKNOWN_FIELD",
    );

    // Negative: Bad refined field override refuted at [P]
    const badRef = checkSources({
      "bad_ref_spread.sound.ts": `
import type { Data, Refined } from "sound-ts";
export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;
export type Rec = Data<{ a: NonNeg; b: NonNeg }>;
export function bad(r: Rec): Rec {
  return { ...r, b: -5n };
}
`,
    });
    assert.equal(badRef.ok, false);
    assert.ok((badRef.refuted ?? []).length > 0, JSON.stringify(badRef));
  });

  it("7. Unreachable trailing break; after terminating switch/if passes (Lean ≡ V8), while mid-block and non-terminating break; fail", async () => {
    const runSw = v8Mod["runNestedSwitchWithBreak"] as (
      action: string,
      scope: string,
      caps: unknown,
    ) => ReturnType<typeof Eff.pure>;

    const ext: Readonly<Record<string, ScriptedEffHandler>> = {
      log: { kind: "ok", value: "ok" },
    };
    const res: Readonly<Record<string, ScriptedEffHandler>> = {};
    for (const [action, scope] of [
      ["readDocs", "docs:read"],
      ["readDocs", "events:write"],
      ["writeEvent", "events:write"],
      ["writeEvent", "docs:read"],
      ["deleteAll", "admin"],
      ["deleteAll", "docs:read"],
    ] as const) {
      const lean = runKernelEff(snapshot, "wave4", "runNestedSwitchWithBreak", [action, scope], ext, res);
      if (!lean.ok) assert.fail(`runNestedSwitchWithBreak failed: ${lean.error}`);
      const caps = {
        log: Eff.capability("log", Shape.str, () => "ok"),
        db: Eff.resource("db", Shape.str, () => "unused", () => {}),
      };
      const v8 = await Eff.runTraced(runSw(action, scope, caps));
      assert.deepEqual(lean.outcome, v8.outcome);
      assert.deepEqual(lean.trace, v8.trace);
    }

    // Mid-block break -> E_SWITCH_BREAK
    assertRejectedCode(
      {
        "mid_break.sound.ts": `
export function f(s: "a" | "b"): bigint {
  switch (s) {
    case "a":
      break;
      return 1n;
    case "b":
      return 2n;
  }
}
`,
      },
      "E_SWITCH_BREAK",
    );

    // Standalone break -> E_SWITCH_BREAK
    assertRejectedCode(
      {
        "alone_break.sound.ts": `
export function f(s: "a" | "b"): bigint {
  switch (s) {
    case "a":
      break;
    case "b":
      return 2n;
  }
}
`,
      },
      "E_SWITCH_BREAK",
    );

    // Non-terminating statement before break -> E_SWITCH_BREAK
    assertRejectedCode(
      {
        "nonterm_stmt_break.sound.ts": `
export function f(s: "a" | "b"): bigint {
  switch (s) {
    case "a":
      const x = 1n;
      break;
    case "b":
      return 2n;
  }
}
`,
      },
      "E_SWITCH_BREAK",
    );

    // Non-terminating `if` before trailing break -> E_MISSING_RETURN
    assertRejectedCode(
      {
        "nonterm_if_break.sound.ts": `
import { Eff, type Capability } from "sound-ts";
export function f(s: "a" | "b", flag: boolean, log: Capability<"log", string, string>): Eff<"log", bigint> {
  return Eff.do(function* () {
    switch (s) {
      case "a":
        if (flag) {
          yield* log("hi");
        }
        break;
      case "b":
        return 2n;
    }
  });
}
`,
      },
      "E_MISSING_RETURN",
    );
  });

  it("8. @sound-ts/cli/eslint exports valid ESLint 9/10 flat-config & oxlint override objects", () => {
    assert.strictEqual(defaultEslintConfig, soundTsEslintConfig);
    assert.deepEqual(soundTsEslintConfig.files, ["**/*.sound.ts"]);
    assert.equal(soundTsEslintConfig.rules["no-unused-vars"], "off");
    assert.equal(soundTsEslintConfig.rules["no-fallthrough"], "off");
    assert.equal(SOUND_TS_OXLINT_OVERRIDE.rules["no-fallthrough"], "off");
    assert.deepEqual(SOUND_TS_OXLINT_OVERRIDE.files, ["**/*.sound.ts"]);

    const re = new RegExp(SOUND_TS_UNUSED_VARS_IGNORE_PATTERN);
    assert.equal(re.test("isNonNeg"), true);
    assert.equal(re.test("isApprovedPayment"), true);
    assert.equal(re.test("debitMoneyEns"), true);
    assert.equal(re.test("canDebitReq"), true);
    assert.equal(re.test("_ignored"), true);
    assert.equal(re.test("regularUnusedVar"), false);

    const tsRule = soundTsEslintConfig.rules["@typescript-eslint/no-unused-vars"] as readonly [
      string,
      { readonly varsIgnorePattern: string },
    ];
    assert.equal(tsRule[0], "error");
    assert.equal(tsRule[1].varsIgnorePattern, SOUND_TS_UNUSED_VARS_IGNORE_PATTERN);
  });
});
