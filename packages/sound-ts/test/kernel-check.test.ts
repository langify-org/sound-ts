import { describe, it } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { invokeKernel } from "../src/bridge.ts";
import {
  formatAxioms,
  getGrammarReport,
  runSoundTsCheck,
  verifySigEquivalenceInMemory,
  type CheckOptions,
} from "../src/cli.ts";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const runtimePath = path.resolve(__dirname, "../src/runtime.ts");

function withTempWorkspace<T>(
  files: Record<string, string>,
  fn: (dir: string, fileList: string[]) => T,
): T {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "soundts-e2e-"));
  try {
    const paths: string[] = [];
    for (const [rel, content] of Object.entries(files)) {
      const full = path.join(tmpDir, rel);
      fs.mkdirSync(path.dirname(full), { recursive: true });
      const rewritten = content.replaceAll('"sound-ts"', JSON.stringify(runtimePath));
      fs.writeFileSync(full, rewritten, "utf8");
      paths.push(full);
    }
    return fn(tmpDir, paths);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

function checkOpts(): CheckOptions {
  return {
    compilerOptions: {
      target: ts.ScriptTarget.ES2024,
      module: ts.ModuleKind.NodeNext,
      moduleResolution: ts.ModuleResolutionKind.NodeNext,
      strict: true,
      noUncheckedIndexedAccess: true,
      exactOptionalPropertyTypes: true,
      allowImportingTsExtensions: true,
      erasableSyntaxOnly: true,
      noEmit: true,
      skipLibCheck: true,
    },
  };
}

describe("End-to-End Lean Unified CoreExpr Kernel + Ultra-Thin TS Bridge", () => {
  it("exposes declarative Mini-TS whitelist grammar via `sound-ts grammar` directly from Lean", () => {
    const report = getGrammarReport();
    assert.ok(report.includes("MiniTsSpec.lean"));
    assert.ok(report.includes("runEffect / runDecoder forbidden"));
    assert.ok(report.includes("Decode.parseJson"));
    assert.ok(report.includes("readonly T[]"));
  });

  it("accepts DESIGN.md order.sound.ts, proves value AND exported-type *.sig.ts equivalence, allows unrelated locals", () => {
    withTempWorkspace(
      {
        "order.sound.ts": `
          import { IntRange, type Infer } from "sound-ts";
          export const Price = IntRange("Price", 0, 1_000_000);
          export type Price = Infer<typeof Price>;
          export const Qty = IntRange("Qty", 1, 999);
          export type Qty = Infer<typeof Qty>;
          export const OrderTotal = IntRange("OrderTotal", 0, 1_000_000_000);
          export type OrderTotal = Infer<typeof OrderTotal>;
          export type Receipt<Id> = { readonly id: Id; readonly total: OrderTotal };

          // Positive completeness check: unrelated numeric local 'len' + IntRange array indexing
          export function calcTotal(p: Price, q: Qty, fee: Price, xs: readonly string[]): OrderTotal {
            const len = xs.length;
            const _first = len > 0 ? xs[q] : undefined;
            const sub = p * q;
            return _first === undefined ? OrderTotal.seal(sub + fee) : OrderTotal.seal(sub + fee);
          }
        `,
      },
      (dir, files) => {
        const res = runSoundTsCheck(files, { ...checkOpts(), writeSig: true });
        assert.deepEqual(res.kernelDiagnostics, []);
        assert.deepEqual(res.tscDiagnostics, []);
        assert.equal(res.ok, true);

        const sig = res.sigFiles[0]!;
        assert.ok(sig.content.includes("export declare function calcTotal"));
        assert.ok(!sig.content.includes("const sub = p * q"));
        assert.ok(fs.existsSync(path.join(dir, "order.sig.ts")));

        // Verify tsc catches drifted function return type
        const driftedValDiags = verifySigEquivalenceInMemory(
          [
            {
              sourceFilePath: sig.sourceFilePath,
              sigFilePath: sig.sigFilePath,
              content: sig.content.replace("): OrderTotal;", "): number;"),
              isTargetFile: true,
              exportedTypes: sig.exportedTypes,
            },
          ],
          checkOpts().compilerOptions!,
        );
        assert.ok(driftedValDiags.length > 0, "Expected tsc sig-equivalence check to catch drifted function type");

        // Verify tsc ALSO catches drifted exported `type` / `interface` aliases!
        const driftedTyDiags = verifySigEquivalenceInMemory(
          [
            {
              sourceFilePath: sig.sourceFilePath,
              sigFilePath: sig.sigFilePath,
              content: sig.content.replace("readonly total: OrderTotal", "readonly total: number"),
              isTargetFile: true,
              exportedTypes: sig.exportedTypes,
            },
          ],
          checkOpts().compilerOptions!,
        );
        assert.ok(driftedTyDiags.length > 0, "Expected tsc sig-equivalence check to catch drifted exported type alias");

        // Verify --check-sig diff gate
        assert.equal(runSoundTsCheck(files, { ...checkOpts(), checkSigDiff: true }).ok, true);
        fs.writeFileSync(path.join(dir, "order.sig.ts"), "// stale\n", "utf8");
        const stale = runSoundTsCheck(files, { ...checkOpts(), checkSigDiff: true });
        assert.equal(stale.ok, false);
        assert.ok(stale.kernelDiagnostics.some((d) => d.code === "SOUNDTS_SIG_OUT_OF_DATE"));

        const ax = res.axioms[0]!;
        assert.deepEqual(ax.testingAxioms, []);
        assert.deepEqual(ax.externalAxioms, []);
        assert.deepEqual(ax.mutantWaivers, []);
        assert.ok(formatAxioms(ax, "order.sound.ts").includes("none (trySeal / types only)"));
      },
    );
  });

  it("accepts DESIGN.md task.sound.ts with generic Saved<T>, destructuring, and switch consts (zero [T]/[E])", () => {
    withTempWorkspace(
      {
        "auth.sound.ts": `
          import { Sealed, type SealedValue } from "sound-ts";
          const actorSealer = Sealed.opaque("AuthenticatedActor");
          export type AuthenticatedActor = SealedValue<"AuthenticatedActor", { readonly userId: string }>;
          export function makeActor(userId: string): AuthenticatedActor {
            return actorSealer.seal({ userId });
          }
        `,
        "repo.sound.ts": `
          import { Sealed, type Effect, type SealedValue } from "sound-ts";
          const savedSealer = Sealed.opaque("Saved");
          export type Saved<T> = SealedValue<"Saved", T>;
          export type DbError = { readonly kind: "io_error"; readonly message: string };
          export function markSaved<T>(item: T): Saved<T> {
            return savedSealer.seal(item);
          }
          export type TaskRepo<OpenT, ArchT> = {
            readonly findById: (id: string) => Effect<OpenT | ArchT | undefined, DbError>;
            readonly save: (task: ArchT) => Effect<Saved<ArchT>, DbError>;
          };
        `,
        "task.sound.ts": `
          import { Effect, Sealed, type Infer } from "sound-ts";
          import type { AuthenticatedActor } from "./auth.sound.ts";
          import type { DbError, Saved, TaskRepo } from "./repo.sound.ts";

          export type OpenTask<Id, Owner> = {
            readonly status: "open";
            readonly id: Id;
            readonly ownerId: Owner;
          };
          export type ArchivedTask<Id, Owner> = {
            readonly status: "archived";
            readonly id: Id;
            readonly ownerId: Owner;
          };
          export const AuthorizedTask = Sealed(
            "AuthorizedTask",
            (p: { readonly task: OpenTask<string, string>; readonly actor: AuthenticatedActor }) =>
              p.actor.userId === p.task.ownerId,
          );
          export type AuthorizedTask = Infer<typeof AuthorizedTask>;
          export type ArchiveError =
            | DbError
            | { readonly kind: "not_found" }
            | { readonly kind: "forbidden" }
            | { readonly kind: "already_archived" };

          export function renameTask<Id, Owner>(
            task: OpenTask<Id, Owner> & { readonly title: string },
            title: string,
          ): OpenTask<Id, Owner> & { readonly title: string } {
            const { id, ownerId } = task;
            return { status: "open", id, ownerId, title };
          }

          export function describeStatus(t: OpenTask<string, string> | ArchivedTask<string, string>): string {
            switch (t.status) {
              case "open": {
                const label = "open:" + t.id;
                return label;
              }
              case "archived":
                const archLabel = "archived:" + t.id;
                return archLabel;
            }
          }

          export function toArchived(auth: AuthorizedTask): ArchivedTask<string, string> {
            return { status: "archived", id: auth.task.id, ownerId: auth.task.ownerId };
          }

          export function archiveTaskById(
            repo: TaskRepo<OpenTask<string, string>, ArchivedTask<string, string>>,
            actor: AuthenticatedActor,
            taskId: string,
          ): Effect<Saved<ArchivedTask<string, string>>, ArchiveError> {
            return Effect.gen(function* () {
              const current = yield* repo.findById(taskId);
              if (current === undefined) {
                return yield* Effect.err({ kind: "not_found" });
              }
              if (current.status === "archived") {
                return yield* Effect.err({ kind: "already_archived" });
              }
              const auth = AuthorizedTask.trySeal({ task: current, actor });
              if (auth === undefined) {
                return yield* Effect.err({ kind: "forbidden" });
              }
              const next = toArchived(auth);
              return yield* repo.save(next);
            });
          }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, { ...checkOpts(), writeSig: true });
        assert.deepEqual(res.kernelDiagnostics, []);
        assert.deepEqual(res.tscDiagnostics, []);
        assert.equal(res.ok, true);
        for (const ax of res.axioms) {
          assert.deepEqual(ax.testingAxioms, []);
          assert.deepEqual(ax.externalAxioms, []);
        }
      },
    );
  });

  it("reports transitive [T]/[E] axioms across imports, strips *.raw.ts value imports from *.sig.ts, and handles bounded finite types", () => {
    withTempWorkspace(
      {
        "sqlite.raw.ts": `
          export function rawInsert(_sig: AbortSignal, k: string): string { return k; }
          export type DbErr = { readonly kind: "io_error"; readonly message: string };
        `,
        "codec.sound.ts": `
          import { Decode, IntRange, Sealed, external, law, type Effect, type Infer } from "sound-ts";
          import { rawInsert, type DbErr } from "./sqlite.raw.ts";

          export const HugePrice = IntRange("HugePrice", 0, 1_000_000);
          export type HugePrice = Infer<typeof HugePrice>;

          const { brand: SortedList, seal: sealSorted } = Sealed.withSeal(
            "SortedList",
            (xs: readonly number[]) => xs.length >= 0,
          );
          export { SortedList };
          export type SortedList = Infer<typeof SortedList>;

          export function makeEmptySorted(): SortedList {
            return sealSorted([]);
          }

          // Truly finite domains (boolean & finite tuple) -> ZERO [T]!
          export const finiteBoolLaw = law((b: boolean) => b || !b);
          export const finiteTupleLaw = law((p: readonly [boolean, boolean]) => p[0] || !p[0]);

          // Infinite / too-large domains (string, function, huge IntRange > 1024) -> MUST appear in [T]!
          export const roundTripLaw = law((s: string) => s.length >= 0);
          export const fnLaw = law((f: (x: string) => boolean) => f("a") || !f("a"));
          export const hugeRangeLaw = law((p: HugePrice) => p >= 0);

          const insertInternal = external({
            name: "sqlite.insertRow",
            fn: rawInsert,
            decode: Decode.string,
            onError: (e): DbErr => ({ kind: "io_error", message: e.message }),
          });

          export function runInsert(k: string): Effect<string, DbErr> {
            return insertInternal(k);
          }
        `,
        "app.sound.ts": `
          import type { Effect } from "sound-ts";
          import { runInsert } from "./codec.sound.ts";
          import type { DbErr } from "./sqlite.raw.ts";
          export function saveKey(k: string): Effect<string, DbErr> {
            return runInsert(k);
          }
        `,
      },
      (dir) => {
        // Target ONLY app.sound.ts — Lean MUST still check imported codec.sound.ts and compute TRANSITIVE axioms!
        const appOnly = runSoundTsCheck([path.join(dir, "app.sound.ts")], checkOpts());
        assert.deepEqual(appOnly.kernelDiagnostics, []);
        assert.deepEqual(appOnly.tscDiagnostics, []);
        assert.equal(appOnly.ok, true);
        assert.equal(appOnly.axioms.length, 1);
        const appAx = appOnly.axioms[0]!;
        assert.deepEqual(appAx.testingAxioms, ["SortedList.seal", "roundTripLaw", "fnLaw", "hugeRangeLaw"]);
        assert.deepEqual(appAx.externalAxioms, ["sqlite.insertRow"]);

        // Also check codec.sig.ts stripped `rawInsert` value import while keeping `type DbErr`
        const full = runSoundTsCheck([path.join(dir, "codec.sound.ts")], checkOpts());
        assert.equal(full.ok, true);
        const sig = full.sigFiles[0]!;
        assert.ok(sig.content.includes('export const SortedList = Sealed("SortedList"'));
        assert.ok(!sig.content.includes("sealSorted"));
        assert.ok(!sig.content.includes("rawInsert"));
        assert.ok(sig.content.includes('import type { DbErr } from "./sqlite.raw.ts";'));
        assert.ok(sig.content.includes('External<"sqlite.insertRow"'));
      },
    );
  });

  it("rejects too-tight IntRange.seal, intermediate overflow, shadowing bypass, and .seal alias bypass", () => {
    withTempWorkspace(
      {
        "overflow.sound.ts": `
          import { IntRange, type Infer } from "sound-ts";
          export const Price = IntRange("Price", 0, 1_000_000);
          export type Price = Infer<typeof Price>;
          export const Qty = IntRange("Qty", 1, 999);
          export type Qty = Infer<typeof Qty>;
          export const Tight = IntRange("Tight", 0, 999_000_000);
          export type Tight = Infer<typeof Tight>;
          export const Big = IntRange("Big", 0, 1_000_000_000);
          export type Big = Infer<typeof Big>;

          export function tooTight(p: Price, q: Qty, fee: Price): Tight {
            return Tight.seal(p * q + fee);
          }
          export function intermediateOverflow(x: Big): Big {
            return Big.seal(x * x - x * x);
          }
          // Red-team shadowing bypass: inner wider/unbounded x MUST shadow outer Qty!
          export function shadowWider(x: Qty): (x: Big) => Qty {
            return (x: Big) => Qty.seal(x);
          }
          export function shadowPlain(x: Qty): (x: number) => Qty {
            return (x: number) => Qty.seal(x);
          }
          // Red-team alias / parens / destructuring bypass of IntRange.seal!
          export function aliasBypass(n: number): Qty {
            const s = Qty.seal;
            return s(n);
          }
          export function parenBypass(n: number): Qty {
            return (Qty.seal)(n);
          }
          export function destrBypass(n: number): Qty {
            const { seal } = Qty;
            return seal(n);
          }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const rangeErrors = res.kernelDiagnostics.filter(
          (d) => d.code === "SOUNDTS_INTRANGE_OVERFLOW_OR_BOUNDS",
        );
        const capErrors = res.kernelDiagnostics.filter(
          (d) => d.code === "SOUNDTS_SEAL_CAPABILITY_VIOLATION",
        );
        assert.equal(rangeErrors.length, 4, `Expected 4 range failures (tooTight, overflow, shadowWider, shadowPlain), got ${rangeErrors.length}`);
        assert.equal(capErrors.length, 3, `Expected 3 seal-capability violations (alias, paren, destr), got ${capErrors.length}`);
      },
    );
  });

  it("rejects outer `.ts` boundary bypasses (IntRange.seal direct/aliased/destructured + Sealed.opaque/withSeal)", () => {
    withTempWorkspace(
      {
        "types.sound.ts": `
          import { IntRange, type Infer } from "sound-ts";
          export const Price = IntRange("Price", 0, 1_000_000);
          export type Price = Infer<typeof Price>;
        `,
        "server.ts": `
          import { Sealed } from "sound-ts";
          import { Price } from "./types.sound.ts";
          export const direct = Price.seal(100);
          const aliased = Price.seal;
          export const viaAlias = aliased(200);
          const { seal } = Price;
          export const viaDestr = seal(300);
          export const forgedOpaque = Sealed.opaque("Fake");
          export const forgedWith = Sealed.withSeal("Fake2", (n: number) => n > 0);
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const rangeOuter = res.kernelDiagnostics.filter((d) => d.code === "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND");
        const sealOuter = res.kernelDiagnostics.filter((d) => d.code === "SOUNDTS_SEAL_FORBIDDEN_OUTSIDE_SOUND");
        assert.equal(rangeOuter.length, 3);
        assert.equal(sealOuter.length, 2);
      },
    );
  });

  it("RED-TEAM REGRESSION: blocks RCE PropertyAccess, union-array mutation, node:fs import, aliasing, duplicate brands, recursive types, ?, polymorphic ===, indirect recursion, unused Effect, and ReadonlyMap", () => {
    withTempWorkspace(
      {
        "raw.raw.ts": `
          export function rawEvil(): number { return 666; }
        `,
        "dup1.sound.ts": `
          import { Sealed, type SealedValue } from "sound-ts";
          const s1 = Sealed.opaque("UniqueToken");
          export type UniqueToken = SealedValue<"UniqueToken", { readonly v: number }>;
          export function mk1(v: number): UniqueToken { return s1.seal({ v }); }
        `,
        "dup2.sound.ts": `
          import { Sealed as S, type SealedValue } from "sound-ts";
          const s2 = S.opaque("UniqueToken");
          export type ForgedToken = SealedValue<"UniqueToken", { readonly v: number }>;
          export function mk2(v: number): ForgedToken { return s2.seal({ v }); }
        `,
        "redteam.sound.ts": `
          import { readFileSync } from "node:fs";
          import * as rawNs from "./raw.raw.ts";
          import { rawEvil } from "./raw.raw.ts";
          import { Effect, Sealed as S } from "sound-ts";

          // 1. Recursive types (direct & mutual)
          export interface Self { readonly fn: (s: Self) => never; }
          export type MutA = { readonly b: MutB };
          export type MutB = { readonly a: MutA };

          // 2. Optional properties & optional/default params & fail-open type nodes & ReadonlyMap
          export type OptProp = { readonly y?: string };
          export type BadCtor = new () => unknown;
          export type BadTpl = \`prefix_\${string}\`;
          export type BadMap = ReadonlyMap<string, number>;
          export function badParams(a?: number, b: number = 1): number { return (a ?? 0) + b; }

          // 3. Polymorphic equality (breaks relational parametricity!)
          export function polyEq<T>(a: T, b: T): boolean { return a === b; }

          // 4. RCE via PropertyAccess (fn.constructor.call) & union-array mutation
          export function rce(fn: (x: number) => number, cond: boolean): unknown {
            const arr = cond ? [1, 2] : ["a"];
            const _m = arr.reverse();
            return fn.constructor;
          }

          // 5. Indirect recursion (parenthesized call + const arrow)
          export function parenLoop(n: number): number { return (parenLoop)(n + 1); }
          export const constRec = (n: number): number => constRec(n + 1);

          // 6. Bound-but-unused Effect & Effect.gen with params & top-level-only Sealed inside fn & raw direct call
          export function miscBypasses(): Effect<number, never> {
            const unusedEff = Effect.ok(1);
            const _leak = S.opaque("HiddenInsideFn");
            const _evil = rawEvil();
            const _fs = readFileSync;
            const _ns = rawNs;
            return Effect.gen(function* (x: number) { return x; });
          }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const codes = new Set(res.kernelDiagnostics.map((d) => d.code));
        const allMsgs = res.kernelDiagnostics.map((d) => `[${d.code}] ${d.message}`).join("\n");
        for (const expected of [
          "SOUNDTS_DUPLICATE_BRAND_NAME",        // dup1 & dup2 both declare "UniqueToken" (even via alias S!)
          "SOUNDTS_FORBIDDEN_IMPORT",            // node:fs
          "SOUNDTS_RAW_IMPORT_OUTSIDE_EXTERNAL", // rawEvil() called directly
          "SOUNDTS_RECURSIVE_TYPE_FORBIDDEN",    // Self & MutA/MutB
          "SOUNDTS_OPTIONAL_PROP_FORBIDDEN",     // readonly y?: string & a?: number
          "SOUNDTS_UNSUPPORTED_TYPE",            // ConstructorType & TemplateLiteralType
          "SOUNDTS_UNSUPPORTED_TYPE_REF",        // ReadonlyMap removed
          "SOUNDTS_POLYMORPHIC_EQUALITY",        // <T>(a: T, b: T) => a === b
          "SOUNDTS_FORBIDDEN_MEMBER",            // fn.constructor
          "SOUNDTS_UNSUPPORTED_ARRAY_METHOD",    // union-array .reverse()
          "SOUNDTS_RECURSION_FORBIDDEN",         // (parenLoop) & constRec
          "SOUNDTS_UNUSED_EFFECT",               // const unusedEff = Effect.ok(1)
          "SOUNDTS_TOP_LEVEL_FACTORY_ONLY",      // S.opaque inside fn
        ]) {
          assert.ok(codes.has(expected), `Missing ${expected}; got codes: ${[...codes].join(", ")}\n${allMsgs}`);
        }
      },
    );
  });

  it("rejects exporting or escaping private Sealed.withSeal capability", () => {
    withTempWorkspace(
      {
        "leak.sound.ts": `
          import { Sealed, type Infer } from "sound-ts";
          const { brand: Pos, seal: sealPos } = Sealed.withSeal("Pos", (n: number) => n > 0);
          export { Pos, sealPos };
          export type Pos = Infer<typeof Pos>;
          export function leakFn() { return sealPos; }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        assert.ok(res.kernelDiagnostics.some((d) => d.code === "SOUNDTS_SEAL_EXPORTED"));
        assert.ok(res.kernelDiagnostics.some((d) => d.code === "SOUNDTS_SEAL_CAPABILITY_VIOLATION"));
      },
    );
  });

  it("fail-closed whitelist rejects unwhitelisted syntax & ambient globals with ZERO blacklists", () => {
    withTempWorkspace(
      {
        "a.sound.ts": `
          import { bFn } from "./b.sound.ts";
          import { Effect, Sealed, runEffect, runDecoder } from "sound-ts";
          type PrivateHelper = { readonly ok: boolean };
          export const BadSealed = Sealed("BadSealed", (x: PrivateHelper) => x.ok);
          export type BadObj = { mutable: number; items: number[] };
          export async function badAsync(): Promise<number> { return Math.random(); }
          export function badAll(xs: readonly number[], x: any): number {
            let acc = 0;
            for (const n of xs) { acc = acc + n; }
            if (Object.is(acc, 0)) { throw new Error("nope"); }
            Effect.ok(1);
            const t = new Date();
            console.log(t);
            return (x as number) + badAll(xs, x) + bFn();
          }
        `,
        "b.sound.ts": `
          import { badAll } from "./a.sound.ts";
          export function bFn(): number { return badAll([], 0); }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const codes = new Set(res.kernelDiagnostics.map((d) => d.code));
        const messages = res.kernelDiagnostics.map((d) => d.message).join("\n");
        for (const expectedCode of [
          "SOUNDTS_FORBIDDEN_IMPORT",           // runEffect & runDecoder
          "SOUNDTS_UNSUPPORTED_TYPE_REF",       // PrivateHelper not in public scope!
          "SOUNDTS_NON_READONLY_PROP",          // mutable: number
          "SOUNDTS_NON_READONLY_ARRAY",         // number[]
          "SOUNDTS_UNSUPPORTED_SYNTAX",         // async, for..of, throw, new, as
          "SOUNDTS_UNSUPPORTED_TYPE",           // any
          "SOUNDTS_MUTABLE_BINDING",            // let acc
          "SOUNDTS_UNUSED_EFFECT",              // Effect.ok(1);
          "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT", // Object, console
          "SOUNDTS_RECURSION_FORBIDDEN",        // badAll <-> bFn
          "SOUNDTS_CIRCULAR_IMPORT",            // a.sound.ts <-> b.sound.ts
        ]) {
          assert.ok(codes.has(expectedCode), `Missing ${expectedCode}; got:\n${[...codes].join(", ")}\n${messages}`);
        }
      },
    );
  });

  it("invokes Lean's proved isProvablyEquiv directly via JSON IPC", () => {
    const eqRes = invokeKernel<{ readonly equiv: { readonly res: { readonly provablyEquiv: boolean } } }>({
      equiv: {
        req: {
          lhs: { ite: { c: { intLt: { a: { var: { idx: 0 } }, b: { var: { idx: 1 } } } }, t: { var: { idx: 0 } }, f: { var: { idx: 1 } } } },
          rhs: { ite: { c: { intLe: { a: { var: { idx: 0 } }, b: { var: { idx: 1 } } } }, t: { var: { idx: 0 } }, f: { var: { idx: 1 } } } },
        },
      },
    });
    assert.equal(eqRes.equiv.res.provablyEquiv, true);

    const neqRes = invokeKernel<{ readonly equiv: { readonly res: { readonly provablyEquiv: boolean } } }>({
      equiv: {
        req: {
          lhs: { ite: { c: { intLt: { a: { var: { idx: 0 } }, b: { var: { idx: 1 } } } }, t: { intLit: { value: 1 } }, f: { intLit: { value: 2 } } } },
          rhs: { ite: { c: { intLe: { a: { var: { idx: 0 } }, b: { var: { idx: 1 } } } }, t: { intLit: { value: 1 } }, f: { intLit: { value: 2 } } } },
        },
      },
    });
    assert.equal(neqRes.equiv.res.provablyEquiv, false);
  });
});
