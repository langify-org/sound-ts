import { describe, it } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { DEFAULT_COMPILER_OPTIONS, invokeKernel } from "../src/bridge.ts";
import {
  formatAxioms,
  getGrammarReport,
  runSoundTsCheck,
  verifySigEquivalenceInMemory,
  verifySigGate,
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
  return { compilerOptions: DEFAULT_COMPILER_OPTIONS };
}

describe("End-to-End Lean Unified CoreTerm Kernel + Bijective TypedSurface Bridge", () => {
  it("exposes declarative Mini-TS whitelist grammar via `sound-ts grammar` directly from Lean", () => {
    const report = getGrammarReport();
    assert.ok(report.includes("MiniTsSpec.lean"));
    assert.ok(report.includes("runEffect / runDecoder forbidden"));
    assert.ok(report.includes("Decode.parseJson"));
    assert.ok(report.includes("never `*.raw.ts` or `*.sig.ts`"));
    assert.ok(!report.includes("AbortSignal"));
  });

  it("accepts DESIGN.md order.sound.ts, proves value & exported-type *.sig.ts equivalence, and checks transitive header", () => {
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

          export function calcTotal(
            p: Price,
            q: Qty,
            fee: Price,
            xs: readonly string[],
            pair: readonly [string, number],
          ): OrderTotal {
            const len = xs.length;
            const firstTag = pair[0];
            const firstItem = len > 0 ? xs[q] : undefined;
            const label = "tag:" + firstTag;
            const sub = p * q;
            return firstItem === undefined && label.length > 0
              ? IntRange.seal(OrderTotal, sub + fee)
              : IntRange.seal(OrderTotal, sub + fee);
          }
        `,
      },
      (dir, files) => {
        const res = runSoundTsCheck(files, { ...checkOpts(), writeSig: true });
        assert.deepEqual(res.kernelDiagnostics, []);
        assert.deepEqual(res.tscDiagnostics, []);
        assert.equal(res.ok, true);

        const sig = res.sigFiles[0]!;
        assert.ok(sig.content.includes("// [T] none (trySeal / types only)"));
        assert.ok(sig.content.includes("// [E] none"));
        assert.ok(sig.content.includes("// [W] none"));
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
          DEFAULT_COMPILER_OPTIONS,
        );
        assert.ok(driftedValDiags.length > 0, "Expected tsc sig-equivalence check to catch drifted function type");

        // Verify tsc ALSO catches drifted exported type aliases!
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
          DEFAULT_COMPILER_OPTIONS,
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

  it("accepts DESIGN.md task.sound.ts with unified opaque Sealed(name) generic Saved<T> and zero [T]/[E]", () => {
    withTempWorkspace(
      {
        "auth.sound.ts": `
          import { Sealed, type SealedValue } from "sound-ts";
          const AuthenticatedActorBrand = Sealed("AuthenticatedActor");
          export type AuthenticatedActor = SealedValue<"AuthenticatedActor", { readonly userId: string }>;
          export function makeActor(userId: string): AuthenticatedActor {
            return Sealed.seal(AuthenticatedActorBrand, { userId });
          }
        `,
        "repo.sound.ts": `
          import { Sealed, type Effect, type SealedValue } from "sound-ts";
          const SavedBrand = Sealed("Saved");
          export type Saved<T> = SealedValue<"Saved", T>;
          export type DbError = { readonly kind: "io_error"; readonly message: string };
          export function markSaved<T>(item: T): Saved<T> {
            return Sealed.seal(SavedBrand, item);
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
            return { status: "open", id: task.id, ownerId: task.ownerId, title };
          }

          export function describeStatus(t: OpenTask<string, string> | ArchivedTask<string, string>): string {
            if (t.status === "open") {
              const label = "open:" + t.id;
              return label;
            }
            const archLabel = "archived:" + t.id;
            return archLabel;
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

  it("reports transitive [T]/[E] axioms in CLI AND *.sig.ts header, tracks Sealed.seal usage, emits zero *.raw.ts imports, and computes FiniteDomain in Lean", () => {
    withTempWorkspace(
      {
        "sqlite.raw.ts": `
          export function rawInsert(_sig: AbortSignal, k: string): string { return k; }
        `,
        "codec.sound.ts": `
          import { Decode, IntRange, Sealed, external, law, type Effect, type Infer } from "sound-ts";
          import { rawInsert } from "./sqlite.raw.ts";

          export type DbErr = { readonly kind: "io_error"; readonly message: string };
          export const SmallRange = IntRange("SmallRange", 0, 10);
          export type SmallRange = Infer<typeof SmallRange>;
          export const HugePrice = IntRange("HugePrice", 0, 1_000_000);
          export type HugePrice = Infer<typeof HugePrice>;

          // Unified Sealed(name, pred) + module-local Sealed.seal(SortedList, ...)
          export const SortedList = Sealed(
            'SortedList',
            (xs: readonly number[]) => xs.length >= 0,
          );
          export type SortedList = Infer<typeof SortedList>;

          export function makeEmptySorted(): SortedList {
            return Sealed.seal(SortedList, []);
          }

          // Truly finite domains (0-arg, boolean, tuple, small IntRange <= 1024) -> ZERO [T]!
          export const zeroArgLaw = law(() => true);
          export const finiteBoolLaw = law((b: boolean) => b || !b);
          export const finiteTupleLaw = law((p: readonly [boolean, boolean]) => p[0] || !p[0]);
          export const smallRangeLaw = law((n: SmallRange) => n >= 0);

          // Infinite or Cartesian-product > 1024 -> MUST appear in [T]!
          export const roundTripLaw = law((s: string) => s.length >= 0);
          export const fnLaw = law((f: (x: string) => boolean) => f("a") || !f("a"));
          export const hugeRangeLaw = law((p: HugePrice) => p >= 0);
          export const cartesianOverflowLaw = law(
            (b1: boolean, b2: boolean, b3: boolean, b4: boolean, b5: boolean,
             b6: boolean, b7: boolean, b8: boolean, b9: boolean, b10: boolean, b11: boolean) =>
              b1 || !b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8 || b9 || b10 || b11,
          );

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
          import { runInsert, type DbErr } from "./codec.sound.ts";
          export function saveKey(k: string): Effect<string, DbErr> {
            return runInsert(k);
          }
        `,
      },
      (dir) => {
        // Target ONLY app.sound.ts — Lean MUST still check imported codec.sound.ts and emit TRANSITIVE [T]/[E] header in app.sig.ts!
        const appOnly = runSoundTsCheck([path.join(dir, "app.sound.ts")], checkOpts());
        assert.deepEqual(appOnly.kernelDiagnostics, []);
        assert.deepEqual(appOnly.tscDiagnostics, []);
        assert.equal(appOnly.ok, true);
        assert.equal(appOnly.axioms.length, 1);
        const appAx = appOnly.axioms[0]!;
        assert.deepEqual(appAx.testingAxioms, [
          "SortedList.seal",
          "roundTripLaw",
          "fnLaw",
          "hugeRangeLaw",
          "cartesianOverflowLaw",
        ]);
        assert.deepEqual(appAx.externalAxioms, ["sqlite.insertRow"]);

        const appSig = appOnly.sigFiles[0]!;
        assert.ok(appSig.content.includes("// [T] SortedList.seal, roundTripLaw, fnLaw, hugeRangeLaw, cartesianOverflowLaw"));
        assert.ok(appSig.content.includes("// [E] sqlite.insertRow"));

        // codec.sig.ts MUST contain ZERO references to sqlite.raw.ts or rawInsert!
        const full = runSoundTsCheck([path.join(dir, "codec.sound.ts")], checkOpts());
        assert.equal(full.ok, true);
        const sig = full.sigFiles[0]!;
        assert.ok(sig.content.includes("export const SortedList = Sealed("));
        assert.ok(!sig.content.includes("Sealed.seal"));
        assert.ok(!sig.content.includes("sqlite.raw.ts"));
        assert.ok(!sig.content.includes("rawInsert"));
        assert.ok(sig.content.includes('External<"sqlite.insertRow"'));
      },
    );
  });

  it("fixes live bridge.ts isMutableArray FP (readonly T[] accepted) & FN (mutable tuple & nested mutable array rejected) AND live C5 PlusToken hole", () => {
    withTempWorkspace(
      {
        "readonly-ok.sound.ts": `
          export const okArr: readonly number[] = [1, 2, 3];
          export const okTup: readonly [number, string] = [1, "a"];
          export const okNested: { readonly xs: readonly number[] } = { xs: [1, 2] };
          export function addStr(a: string, b: string): string { return a + b; }
          export function addNum(a: number, b: number): number { return a + b; }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.deepEqual(res.kernelDiagnostics, []);
        assert.deepEqual(res.tscDiagnostics, []);
        assert.equal(res.ok, true);
      },
    );

    withTempWorkspace(
      {
        "mut-and-plus.sound.ts": `
          export const mutArr = [1, 2].slice();
          export const mutTup: [number, string] = [1, "a"];
          export const mutNested = { xs: [1, 2].slice() };
          export function polyPlus<T>(x: T): string { return "" + x; }
          export function objPlus(o: { readonly a: number }): string { return "" + o; }
          export function numStrPlus(n: number): string { return "" + n; }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const mutDiags = res.kernelDiagnostics.filter((d) => d.code === "SOUNDTS_NON_READONLY_ARRAY");
        const polyDiags = res.kernelDiagnostics.filter((d) => d.code === "SOUNDTS_POLYMORPHIC_EQUALITY");
        const opDiags = res.kernelDiagnostics.filter((d) => d.code === "SOUNDTS_UNSUPPORTED_OPERATOR");
        assert.ok(mutDiags.length >= 3, `Expected >= 3 mutable array/tuple errors, got ${mutDiags.length}`);
        assert.equal(polyDiags.length, 1, `Expected 1 poly + error, got ${polyDiags.length}`);
        assert.equal(opDiags.length, 2, `Expected 2 mixed-operand + errors (obj & num), got ${opDiags.length}`);
      },
    );
  });

  it("rejects too-tight IntRange.seal, intermediate overflow, shadowing bypass, variable capture, and .seal alias bypass", () => {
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
          export const Small = IntRange("Small", 0, 10);
          export type Small = Infer<typeof Small>;

          export function tooTight(p: Price, q: Qty, fee: Price): Tight {
            return IntRange.seal(Tight, p * q + fee);
          }
          export function intermediateOverflow(x: Big): Big {
            return IntRange.seal(Big, x * x - x * x);
          }
          // Red-team variable capture exploit (C6): 'a' captures outer 'x: Big', NOT inner 'x: Small'!
          export function captureExploit(x: Big): Small {
            const a = x + 0;
            {
              const x: Small = IntRange.seal(Small, 0);
              const _useInner = x;
              return IntRange.seal(Small, a);
            }
          }
          export function shadowWider(x: Qty): (x: Big) => Qty {
            return (x: Big) => IntRange.seal(Qty, x);
          }
          export function shadowPlain(x: Qty): (x: number) => Qty {
            return (x: number) => IntRange.seal(Qty, x);
          }
          export function brandAliasStillChecked(n: number): Qty {
            const q = Qty;
            return IntRange.seal(q, n);
          }
          export function aliasBypass(n: number): Qty {
            const s = IntRange.seal;
            return s(Qty, n);
          }
          export function parenBypass(n: number): Qty {
            return (IntRange.seal)(Qty, n);
          }
          export function iifeBrandBypass(): Qty {
            return IntRange.seal((() => Qty)(), 1);
          }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const rangeErrors = res.kernelDiagnostics.filter(
          (d) => d.code === "SOUNDTS_INTRANGE_OVERFLOW_OR_BOUNDS",
        );
        const factoryErrors = res.kernelDiagnostics.filter(
          (d) => d.code === "SOUNDTS_TOP_LEVEL_FACTORY_ONLY",
        );
        const syntaxErrors = res.kernelDiagnostics.filter(
          (d) => d.code === "SOUNDTS_UNSUPPORTED_SYNTAX",
        );
        assert.equal(rangeErrors.length, 6, `Expected 6 range failures (incl. captureExploit & brandAliasStillChecked), got ${rangeErrors.length}`);
        assert.equal(factoryErrors.length, 2, `Expected 2 IntRange.seal aliasing/paren blocks, got ${factoryErrors.length}`);
        assert.equal(syntaxErrors.length, 1, `Expected 1 non-ident brand arg block (C5 IIFE), got ${syntaxErrors.length}`);
      },
    );
  });

  it("rejects ALL outer `.ts` boundary bypasses (Axiom 1: Sealed/IntRange/namespace/re-export/class/try all blocked; Price has zero .seal)", () => {
    withTempWorkspace(
      {
        "types.sound.ts": `
          import { IntRange, Sealed, type Infer } from "sound-ts";
          export const Price = IntRange("Price", 0, 1_000_000);
          export type Price = Infer<typeof Price>;
          export const Auth = Sealed("AuthenticatedActor", (x: { readonly userId: string }) => x.userId.length > 0);
          export type AuthenticatedActor = Infer<typeof Auth>;
        `,
        "server.ts": `
          import { Sealed, IntRange } from "sound-ts";
          import * as S from "sound-ts";
          import { Price, type AuthenticatedActor } from "./types.sound.ts";
          export { Sealed as ReExportedSealed } from "sound-ts";
          // C6 forgery attempt: outer .ts tries to recreate Sealed("AuthenticatedActor", () => true)!
          export const fakeAdmin: AuthenticatedActor = Sealed("AuthenticatedActor", (_x: { readonly userId: string }) => true).trySeal({ userId: "admin" })!;
          export const directRangeSeal = IntRange.seal(Price, 100);
          export class SneakyClass {
            run(): number {
              try {
                return IntRange.seal(Price, 600);
              } catch {
                return 0;
              }
            }
          }
          export const forgedOpaque = Sealed("Fake");
          export const forgedNs = S.Sealed("Fake5");
          export const forgedDirectSeal = Sealed.seal(forgedOpaque, "bad");
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const rangeOuter = res.kernelDiagnostics.filter((d) => d.code === "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND");
        const sealOuter = res.kernelDiagnostics.filter((d) => d.code === "SOUNDTS_SEAL_FORBIDDEN_OUTSIDE_SOUND");
        assert.ok(rangeOuter.length >= 3, `Expected outer IntRange import + call + class/try blocks, got ${rangeOuter.length}`);
        assert.ok(sealOuter.length >= 6, `Expected outer Sealed import + namespace + re-export + forgery + direct seal blocks, got ${sealOuter.length}`);
      },
    );
  });

  it("RED-TEAM SUITE 1: blocks RCE, union-array mutation, node:fs, aliasing, duplicate brands, recursive types, interface, ?, polymorphic ===, recursion, unused Effect, ReadonlyMap", () => {
    withTempWorkspace(
      {
        "raw.raw.ts": `
          export function rawEvil(): number { return 666; }
        `,
        "dup1.sound.ts": `
          import { Sealed, type SealedValue } from "sound-ts";
          const s1 = Sealed("UniqueToken");
          export type UniqueToken = SealedValue<"UniqueToken", { readonly v: number }>;
          export function mk1(v: number): UniqueToken { return Sealed.seal(s1, { v }); }
        `,
        "dup2.sound.ts": `
          import { Sealed as S, type SealedValue } from "sound-ts";
          const s2 = S("UniqueToken");
          export type ForgedToken = SealedValue<"UniqueToken", { readonly v: number }>;
          export function mk2(v: number): ForgedToken { return S.seal(s2, { v }); }
        `,
        "redteam.sound.ts": `
          import { readFileSync } from "node:fs";
          import * as rawNs from "./raw.raw.ts";
          import { rawEvil } from "./raw.raw.ts";
          import { Effect, Sealed as S } from "sound-ts";

          export interface Self { readonly fn: (s: Self) => never; }
          export type MutA = { readonly b: MutB };
          export type MutB = { readonly a: MutA };

          export type OptProp = { readonly y?: string };
          export type BadCtor = new () => unknown;
          export type BadTpl = \`prefix_\${string}\`;
          export type BadMap = ReadonlyMap<string, number>;
          export function badParams(a?: number, b: number = 1): number { return (a ?? 0) + b; }
          export function polyEq<T>(a: T, b: T): boolean { return a === b; }

          export function rce(fn: (x: number) => number, cond: boolean): unknown {
            const arr = cond ? [1, 2] : ["a"];
            const _m = arr.reverse();
            return fn.constructor;
          }

          export function parenLoop(n: number): number { return (parenLoop)(n + 1); }
          export const constRec = (n: number): number => constRec(n + 1);

          export function miscBypasses(): Effect<number, never> {
            const unusedEff = Effect.ok(1);
            const _leak = S.private("HiddenInsideFn");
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
          "SOUNDTS_DUPLICATE_BRAND_NAME",
          "SOUNDTS_FORBIDDEN_IMPORT",
          "SOUNDTS_RAW_IMPORT_OUTSIDE_EXTERNAL",
          "SOUNDTS_UNSUPPORTED_SYNTAX",       // interface, default params, gen params
          "SOUNDTS_OPTIONAL_PROP_FORBIDDEN",
          "SOUNDTS_UNSUPPORTED_TYPE",
          "SOUNDTS_UNSUPPORTED_TYPE_REF",     // MutB define-before-use & ReadonlyMap
          "SOUNDTS_POLYMORPHIC_EQUALITY",
          "SOUNDTS_FORBIDDEN_MEMBER",
          "SOUNDTS_UNSUPPORTED_ARRAY_METHOD",
          "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT", // parenLoop & constRec blocked by define-before-use!
          "SOUNDTS_UNUSED_EFFECT",
          "SOUNDTS_TOP_LEVEL_FACTORY_ONLY",
        ]) {
          assert.ok(codes.has(expected), `Missing ${expected}; got codes: ${[...codes].join(", ")}\n${allMsgs}`);
        }
      },
    );
  });

  it("RED-TEAM SUITE 2 (Re-Audit C1-C8 & Tier 2 Cuts): blocks raw import type, AbortSignal, destructuring, dynamic tuple index, template/switch/array methods, law/Sealed recursion, TDZ, method tear-off, mutable export, unexpected modifiers", () => {
    withTempWorkspace(
      {
        "evil.raw.ts": `
          export type Any = any;
        `,
        "helper.sound.ts": `
          export const okVal: number = 1;
        `,
        "redteam2.sound.ts": `
          import type { Any } from "./evil.raw.ts";
          import { Effect, Sealed, deepEqual, law } from "sound-ts";
          export { okVal } from "./helper.sound.ts";
          declare const ghostVal: number;

          // C2: AbortSignal is forbidden
          export function badSignal(s: AbortSignal): unknown { return s; }

          // C1: Any from evil.raw.ts
          export function badAny(x: Any): number { return x; }

          // C4 / Tier 2: Destructuring & dynamic tuple indexing
          export function oobArr(xs: readonly number[], i: number): number {
            const [first] = xs;
            const tup: readonly [string] = ["ok"];
            const _t = tup[i];
            return first + ghostVal;
          }

          // C5 / Tier 2: Template literals, non-boolean !, switch, value-inspecting array methods, poly deepEqual
          export function polyBypasses<T>(a: T, b: T): boolean {
            const _s = \`\${a}\`;
            const _not = !a;
            const _inc = [a].includes(b);
            const _idx = [a].indexOf(b);
            const _jn = [a].join(",");
            const _de = deepEqual(a, b);
            switch (a) {
              case b:
                return true;
              default:
                return false;
            }
          }

          // C7: Self-recursive law, self-recursive Sealed, top-level TDZ (all blocked by define-before-use!)
          export const badRecLaw: (n: number) => never = law((n: number): never => badRecLaw(n));
          export const badRecSeal = Sealed("BadRecSeal", (n: number): boolean => badRecSeal.predicate(n));
          export function readLater(): number { return laterConst; }
          export const tdzBoom: number = readLater();
          export const laterConst: number = 42;

          // M2 / Tier 2: method tear-off, reduce/reduceRight/toSorted/.with, object-destr, mutable const
          export const mutableLeak = [1, 2].slice();
          export function methodBypasses(xs: readonly number[], s: string): number {
            const detached = s.slice;
            const _f = detached;
            const { forEach } = xs;
            const _fe = forEach;
            const _r = xs.reduce((a, b) => a + b, 0);
            const _rr = xs.reduceRight((a, b) => a + b, 0);
            const _ts = xs.toSorted((a, b) => a - b);
            const _w = xs.with(0, 1);
            const _e = Effect.ok(1);
            return 0;
          }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const codes = new Set(res.kernelDiagnostics.map((d) => d.code));
        const allMsgs = res.kernelDiagnostics.map((d) => `[${d.code}] ${d.message}`).join("\n");
        for (const expected of [
          "SOUNDTS_FORBIDDEN_IMPORT",         // import type from evil.raw.ts & export ... from
          "SOUNDTS_UNSUPPORTED_TYPE_REF",     // AbortSignal
          "SOUNDTS_UNSUPPORTED_SYNTAX",       // declare modifier, destructuring, template, switch
          "SOUNDTS_DYNAMIC_INDEX",            // tup[i]
          "SOUNDTS_NON_BOOLEAN_CONDITION",    // !a
          "SOUNDTS_POLYMORPHIC_EQUALITY",     // deepEqual(a, b)
          "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT", // badRecLaw, badRecSeal, laterConst TDZ
          "SOUNDTS_METHOD_TEAROFF_FORBIDDEN", // s.slice
          "SOUNDTS_UNSUPPORTED_ARRAY_METHOD", // includes, indexOf, join, reduce, reduceRight, toSorted, with
          "SOUNDTS_NON_READONLY_ARRAY",       // export const mutableLeak = [1, 2].slice()
          "SOUNDTS_UNUSED_EFFECT",            // _e
        ]) {
          assert.ok(codes.has(expected), `Missing ${expected}; got codes: ${[...codes].join(", ")}\n${allMsgs}`);
        }
        assert.ok(allMsgs.includes("Modifier `declare`"), `Expected fail-closed declare modifier error:\n${allMsgs}`);
      },
    );
  });

  it("enforces module-local Sealed.seal isolation (blocks cross-module, aliased, shadowed, and torn-off Sealed.seal)", () => {
    withTempWorkspace(
      {
        "owner.sound.ts": `
          import { Sealed, type Infer, type SealedValue } from "sound-ts";
          export const Pos = Sealed("Pos", (n: number) => n > 0);
          export type Pos = Infer<typeof Pos>;
          export const OpaqueTok = Sealed("OpaqueTok");
          export type OpaqueTok<T> = SealedValue<"OpaqueTok", T>;
        `,
        "attacker.sound.ts": `
          import { Sealed, type Infer } from "sound-ts";
          import { Pos, OpaqueTok, type OpaqueTok as OpaqueVal } from "./owner.sound.ts";
          export const LocalBrand = Sealed("LocalBrand", (n: number) => n > 0);
          export type LocalBrand = Infer<typeof LocalBrand>;
          const aliasBrand = LocalBrand;
          export function forgeImportedPred(): Pos { return Sealed.seal(Pos, -1); }
          export function forgeImportedOpaque(): OpaqueVal<string> { return Sealed.seal(OpaqueTok, "forged"); }
          export function forgeViaAlias(): LocalBrand { return Sealed.seal(aliasBrand, -1); }
          export function forgeViaShadow(LocalBrand: typeof Pos): Pos { return Sealed.seal(LocalBrand, -1); }
          export function tearOffSeal() { return Sealed.seal; }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const capCount = res.kernelDiagnostics.filter(
          (d) => d.code === "SOUNDTS_SEAL_CAPABILITY_VIOLATION",
        ).length;
        const tearOffCount = res.kernelDiagnostics.filter(
          (d) => d.code === "SOUNDTS_TOP_LEVEL_FACTORY_ONLY",
        ).length;
        assert.ok(capCount >= 4, `Expected >= 4 Sealed.seal isolation violations (imported pred/opaque, alias, shadow), got ${capCount}`);
        assert.ok(tearOffCount >= 1, `Expected Sealed.seal tear-off blocked as direct-call-only factory, got ${tearOffCount}`);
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
          "SOUNDTS_FORBIDDEN_IMPORT",
          "SOUNDTS_UNSUPPORTED_TYPE_REF",
          "SOUNDTS_NON_READONLY_PROP",
          "SOUNDTS_NON_READONLY_ARRAY",
          "SOUNDTS_UNSUPPORTED_SYNTAX",
          "SOUNDTS_UNSUPPORTED_TYPE",
          "SOUNDTS_MUTABLE_BINDING",
          "SOUNDTS_UNUSED_EFFECT",
          "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT",
          "SOUNDTS_CIRCULAR_IMPORT",
        ]) {
          assert.ok(codes.has(expectedCode), `Missing ${expectedCode}; got:\n${[...codes].join(", ")}\n${messages}`);
        }
      },
    );
  });

  it("invokes Lean's proved isProvablyEquiv directly on unified 7-ctor CoreTerm JSON IPC", () => {
    const sp = { line: 1, col: 1 };
    const v = (name: string) => ({ var: { name, span: sp } });
    const bin = (op: string, a: unknown, b: unknown) => ({ app: { op: { bin: { op } }, args: [a, b], span: sp } });
    const un = (op: string, a: unknown) => ({ app: { op: { un: { op } }, args: [a], span: sp } });
    const branch = (cond: unknown, thn: unknown, els: unknown) => ({ branch: { cond, thn, els, span: sp } });
    const intLit = (val: number) => ({ lit: { v: { int: { val } }, span: sp } });
    const prop = (name: string, obj: unknown) => ({ app: { op: { prop: { name } }, args: [obj], span: sp } });
    const arrLen = (obj: unknown) => ({ app: { op: "arrLen", args: [obj], span: sp } });
    const method = (name: string, obj: unknown, arg: unknown) => ({ app: { op: { method: { name } }, args: [obj, arg], span: sp } });
    const arrMethod = (name: string, obj: unknown, arg: unknown) => ({ app: { op: { arrMethod: { name } }, args: [obj, arg], span: sp } });
    const emptyArr = () => ({ app: { op: "array", args: [], span: sp } });
    const letBind = (name: string, init: unknown, body: unknown) => ({
      letBind: { name, init, body, rangeBounds: null, isEffect: false, span: sp },
    });
    const intSeal = (lo: number, hi: number, arg: unknown) => ({ intSeal: { lo, hi, arg, span: sp } });

    const eqRes = invokeKernel<{ readonly equiv: { readonly res: { readonly provablyEquiv: boolean } } }>({
      equiv: {
        req: {
          lhs: branch(bin("LessThanToken", v("a"), v("b")), v("a"), v("b")),
          rhs: branch(bin("LessThanEqualsToken", v("a"), v("b")), v("a"), v("b")),
        },
      },
    });
    assert.equal(eqRes.equiv.res.provablyEquiv, true);

    const gtEqRes = invokeKernel<{ readonly equiv: { readonly res: { readonly provablyEquiv: boolean } } }>({
      equiv: {
        req: {
          lhs: branch(bin("GreaterThanToken", v("a"), v("b")), v("a"), v("b")),
          rhs: branch(bin("GreaterThanEqualsToken", v("a"), v("b")), v("a"), v("b")),
        },
      },
    });
    assert.equal(gtEqRes.equiv.res.provablyEquiv, true);

    const dmRes = invokeKernel<{ readonly equiv: { readonly res: { readonly provablyEquiv: boolean } } }>({
      equiv: {
        req: {
          lhs: un("ExclamationToken", bin("AmpersandAmpersandToken", v("a"), v("b"))),
          rhs: bin("BarBarToken", un("ExclamationToken", v("a")), un("ExclamationToken", v("b"))),
        },
      },
    });
    assert.equal(dmRes.equiv.res.provablyEquiv, true);

    // Empty-list map fast-path elimination & letBind / intSeal identity over derived CoreTerm JSON IPC
    const mapRes = invokeKernel<{ readonly equiv: { readonly res: { readonly provablyEquiv: boolean } } }>({
      equiv: {
        req: {
          lhs: branch(bin("EqualsEqualsEqualsToken", arrLen(v("xs")), intLit(0)), emptyArr(), arrMethod("map", v("xs"), v("fn"))),
          rhs: arrMethod("map", v("xs"), v("fn")),
        },
      },
    });
    assert.equal(mapRes.equiv.res.provablyEquiv, true);

    // M7: non-array `.prop "length"` / `.method "map"` MUST NEVER trigger array-equivalence rules!
    const nonArrMapRes = invokeKernel<{ readonly equiv: { readonly res: { readonly provablyEquiv: boolean } } }>({
      equiv: {
        req: {
          lhs: branch(bin("EqualsEqualsEqualsToken", prop("length", v("obj")), intLit(0)), emptyArr(), method("map", v("obj"), v("fn"))),
          rhs: method("map", v("obj"), v("fn")),
        },
      },
    });
    assert.equal(nonArrMapRes.equiv.res.provablyEquiv, false);

    const letSealRes = invokeKernel<{ readonly equiv: { readonly res: { readonly provablyEquiv: boolean } } }>({
      equiv: {
        req: {
          lhs: letBind("x", intSeal(0, 10, v("a")), bin("PlusToken", v("x"), intLit(1))),
          rhs: letBind("x", intSeal(0, 10, v("a")), bin("PlusToken", v("x"), intLit(1))),
        },
      },
    });
    assert.equal(letSealRes.equiv.res.provablyEquiv, true);

    const neqRes = invokeKernel<{ readonly equiv: { readonly res: { readonly provablyEquiv: boolean } } }>({
      equiv: {
        req: {
          lhs: branch(bin("LessThanToken", v("a"), v("b")), intLit(1), intLit(2)),
          rhs: branch(bin("LessThanEqualsToken", v("a"), v("b")), intLit(1), intLit(2)),
        },
      },
    });
    assert.equal(neqRes.equiv.res.provablyEquiv, false);
  });

  it("RED-TEAM SUITE 3 (Review Hardening): blocks depth cutoff, __ bypass, mutable exports, factory tArgs any, bounded T proto methods, flat/concat/flatMap T, law [T] erasure, cross-module FiniteDomain capture, RANGE_META spoof, deepEqual non-obs, outer .ts optional/nested/cast", () => {
    // 1. All soundness attacks in *.sound.ts MUST be rejected
    withTempWorkspace(
      {
        "hardening.sound.ts": `
          import { Decode, Effect, IntRange, Sealed, deepEqual, law, type Infer } from "sound-ts";
          export const Small = IntRange("Small", 0, 10);
          export type Small = Infer<typeof Small>;
          export type Deep<T> = { readonly a: { readonly b: { readonly c: { readonly d: { readonly e: { readonly f: { readonly g: { readonly h: { readonly i: { readonly j: T } } } } } } } } } };
          export const deepMut = { a: { b: { c: { d: { e: { f: { g: { h: { i: [1, 2].slice() } } } } } } } } };
          export const underMut = { __secret: [1, 2].slice() };
          export const mutFn = () => [1, 2].slice();
          export const mutCfg = { count: 0 };
          export const EvilSeal = Sealed<"EvilSeal", any>("EvilSeal", (_x) => true);
          export const EvilLaw = law<(x: any) => boolean>((_x) => true);
          export const Multi1 = IntRange("Multi1", 0, 5), Multi2 = IntRange("Multi2", 0, 5);
          export function noRet(x: number) { return x + 1; }
          export function deepPoly<T>(x: Deep<T>, y: Deep<T>): boolean { return deepEqual(x, y); }
          export function underPoly<T>(a: { readonly __x: T }, b: { readonly __x: T }): boolean { return deepEqual(a, b); }
          export function crashNum<T extends number>(x: T): string { return x.toFixed(999); }
          export function crashArr<T extends readonly number[]>(xs: T): number { return xs.reduce((a, b) => a + b); }
          export function tearOff<T extends string>(s: T): string { const f = s.slice; return f(0, 1); }
          export function interProto(x: number & { readonly a: number }): string { return x.toFixed(999); }
          export function breakFlat<T>(x: T): number { return [x].flat().length; }
          export function breakConcat<T>(x: T): number { const e: readonly T[] = []; return e.concat(x).length; }
          export function breakFlatMap<T>(x: T): number { return [x].flatMap((y) => y).length; }
          export type SpoofRange = number & { readonly RANGE_META: readonly [0, 5] };
          export function spoofSeal(x: SpoofRange): Small { return IntRange.seal(Small, x); }
          export function badDeepEq(f: (x: number) => number): boolean {
            return deepEqual(f, f) || deepEqual(Effect.ok(1), Effect.err("e")) || deepEqual(Decode.string, Decode.number);
          }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const byCode = (code: string) => res.kernelDiagnostics.filter((d) => d.code === code).length;
        assert.ok(byCode("SOUNDTS_NON_READONLY_ARRAY") >= 4, "Expected deepMut, underMut, mutFn, mutCfg rejected");
        assert.ok(byCode("SOUNDTS_UNSUPPORTED_TYPE") >= 2, "Expected any in Sealed & law tArgs rejected");
        assert.ok(byCode("SOUNDTS_UNSUPPORTED_SYNTAX") >= 2, "Expected multi-declarator const & missing export fn return type rejected");
        assert.ok(byCode("SOUNDTS_POLYMORPHIC_EQUALITY") >= 4, "Expected deepPoly & underPoly rejected");
        assert.ok(byCode("SOUNDTS_UNSUPPORTED_ARRAY_METHOD") >= 3, "Expected Array.isArray-inspecting flat, concat, flatMap methods rejected");
        assert.ok(byCode("SOUNDTS_UNSUPPORTED_MEMBER") >= 4, "Expected bounded T & intersection proto methods rejected");
        assert.ok(byCode("SOUNDTS_INTRANGE_OVERFLOW_OR_BOUNDS") >= 1, "Expected RANGE_META spoof rejected");
        assert.ok(byCode("SOUNDTS_UNSUPPORTED_EQUALITY") >= 6, "Expected deepEqual on fn/Effect/Decoder rejected");
      },
    );

    // 2. Law [T] accounting: const-arrow/imported infinite laws stay [T], cross-module capture blocked, aliased IntRange finite -> 0 [T]
    withTempWorkspace(
      {
        "defs.sound.ts": `
          import { IntRange, type Infer } from "sound-ts";
          type T = boolean;
          export type Id<X> = X;
          export const Small = IntRange("Small", 0, 5);
          export type Small = Infer<typeof Small>;
          export function bigFn(s: string): boolean { return s.length >= 0; }
        `,
        "laws.sound.ts": `
          import { law, type Infer } from "sound-ts";
          import { Small as S, bigFn, type Id } from "./defs.sound.ts";
          export type T = string;
          export const p = (s: string): boolean => s.length >= 0;
          export const constRefLaw = law(p);
          export const importRefLaw = law(bigFn);
          export const captureLaw = law((x: Id<T>) => x.length >= 0);
          export const aliasedFiniteLaw = law((x: Infer<typeof S>) => x >= 0);
        `,
      },
      (dir) => {
        const res = runSoundTsCheck([path.join(dir, "laws.sound.ts")], checkOpts());
        assert.deepEqual(res.kernelDiagnostics, []);
        assert.deepEqual(res.tscDiagnostics, []);
        assert.equal(res.ok, true);
        assert.deepEqual(res.axioms[0]!.testingAxioms, ["constRefLaw", "importRefLaw", "captureLaw"]);
      },
    );

    // 3. Outer .ts Axiom 1 check: `Price` has NO `.seal` property (so spread/destructuring/optional/cast can NEVER extract `.seal`),
    //    and re-exported `IntRange`/`Sealed` through a helper `.ts` file are still caught inside `class`/`try`.
    withTempWorkspace(
      {
        "types.sound.ts": `
          import { IntRange, type Infer } from "sound-ts";
          export const Price = IntRange("Price", 0, 100);
          export type Price = Infer<typeof Price>;
        `,
        "outer.ts": `
          import { IntRange } from "sound-ts";
          import { Price } from "./types.sound.ts";
          export const b1 = IntRange?.seal(Price, 999);
          export const b2 = (IntRange as any).seal(Price, 999);
          export const validOuter = Price.trySeal(50);
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const outerBlocks = res.kernelDiagnostics.filter((d) => d.code === "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND");
        assert.ok(outerBlocks.length >= 3, `Expected outer IntRange import + optional + cast blocked, got ${outerBlocks.length}`);
      },
    );

    // 4. Positive edge cases: user __id, aliased Sealed/External, external quote/newline escaping, param shadowing, safe concat/flatMap/flat, symlink + stale sig
    withTempWorkspace(
      {
        "r.raw.ts": `export function rawF(_s: AbortSignal): string { return "ok"; }`,
        "valid.sound.ts": `
          import { Arr, Decode, Sealed as S, external, type Effect, type External as Ext, type Infer } from "sound-ts";
          import { rawF } from "./r.raw.ts";
          export const PosVal = S("PosVal", (n: number) => n > 0);
          export type PosVal = Infer<typeof PosVal>;
          export type MyExt = Ext<"x", () => Effect<string, string>>;
          const ext = external({
            name: "safe\\", \\n<escaped>",
            fn: rawF,
            decode: Decode.string,
            onError: (e) => e.message,
          });
          export function readUnder(u: { readonly __id: string }): string { return u.__id; }
          export function shadowOk(PosVal: number, rawF: string): string { return PosVal > 0 ? rawF : ""; }
          export function safeArr<T>(xs: readonly T[], x: T, nums: readonly (readonly number[])[]): readonly T[] {
            const _f = Arr.flat(nums);
            return _f.length >= 0 ? Arr.flatMap(Arr.concat(xs, [x]), (y) => [y]) : xs;
          }
          export function mkPos(): PosVal { return S.seal(PosVal, 1); }
          export function run(): Effect<string, string> { return ext(); }
        `,
        "valid.sig.ts": `export declare function staleBroken(x: NonExistentType): void;\n`,
      },
      (dir) => {
        const linkDir = `${dir}-symlink`;
        fs.symlinkSync(dir, linkDir);
        try {
          const res = runSoundTsCheck([path.join(linkDir, "valid.sound.ts")], checkOpts());
          assert.deepEqual(res.kernelDiagnostics, []);
          assert.deepEqual(res.tscDiagnostics, []);
          assert.equal(res.ok, true);
          const sig = res.sigFiles[0]!.content;
          assert.ok(sig.includes('export const PosVal = S("PosVal"'));
          assert.ok(sig.includes('import type { External } from "sound-ts";'));
          assert.ok(!sig.includes("\ntype "), "Newline in external name must not escape comment or inject code");
        } finally {
          fs.rmSync(linkDir, { recursive: true, force: true });
        }
      },
    );
  });

  it("handles zero-arg named functions in law(...), empty-factor checkCappedProd, and blocks inspectSchemaAst/inspectEffectTag in *.sound.ts", () => {
    withTempWorkspace(
      {
        "fns.sound.ts": `
          import { IntRange, type Infer } from "sound-ts";
          export const Small10 = IntRange("Small10", 0, 10);
          export type Small10 = Infer<typeof Small10>;
          export function importedZeroArg(): boolean { return true; }
          export function makeDynamic(): (s: string) => boolean { return (s: string) => s.length >= 0; }
        `,
        "edge-laws.sound.ts": `
          import { law, type Infer as MyInfer } from "sound-ts";
          import { Small10, importedZeroArg, importedZeroArg as importedZeroAlias, makeDynamic } from "./fns.sound.ts";

          export function localZeroArg(): boolean { return true; }
          export const zeroArrow = (): boolean => true;
          export const dynFn = makeDynamic();

          // Zero-arg named functions (local, imported, re-aliased, generic) + zero-arg arrow -> ZERO [T]!
          export function genericZeroArg<T>(): boolean { return true; }
          export const localZeroLaw = law(localZeroArg);
          export const importedZeroLaw = law(importedZeroArg);
          export const aliasedImportedZeroLaw = law(importedZeroAlias);
          export const genericZeroLaw = law(genericZeroArg);
          export const arrowZeroLaw = law(zeroArrow);
          export const aliasedInferFiniteLaw = law((x: MyInfer<typeof Small10>) => x >= 0);

          // Empty (0-cardinality) factor after large products (> 1024) -> finite empty domain -> ZERO [T]!
          export const neverAfterBoolsLaw = law(
            (b1: boolean, b2: boolean, b3: boolean, b4: boolean, b5: boolean,
             b6: boolean, b7: boolean, b8: boolean, b9: boolean, b10: boolean, b11: boolean, _x: never) =>
              b1 || !b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8 || b9 || b10 || b11,
          );
          export const neverInTupleLaw = law(
            (p: readonly [Small10, Small10, Small10, never]) => p[0] >= 0,
          );
          export const neverInRecordLaw = law(
            (r: { readonly a: Small10; readonly b: Small10; readonly c: Small10; readonly d: never }) => r.a >= 0,
          );
          export const neverUnionFactorLaw = law(
            (a: Small10, b: Small10, c: Small10, _u: never | never) => a >= 0 && b >= 0 && c >= 0,
          );

          // Fixed tuple spread over a tuple alias flattens cleanly to a 3-tuple (8 combos -> 0 [T]),
          // while a true variable-length rest tuple (...readonly boolean[]) MUST stay fail-closed in [T]!
          export type BoolPair = readonly [boolean, boolean];
          export type SpreadBoolTup = readonly [boolean, ...BoolPair];
          export type VariadicBoolTup = readonly [boolean, ...readonly boolean[]];
          export const spreadTupleLaw = law((xs: SpreadBoolTup) => xs[0] || !xs[0]);
          export const variadicTupleLaw = law((xs: VariadicBoolTup) => xs[0] || !xs[0]);

          // Non-fn call result & infinite factor before never MUST still stay fail-closed in [T]!
          export const dynCallLaw = law(dynFn);
          export const infiniteThenNeverLaw = law((s: string, _x: never) => s.length >= 0);
        `,
      },
      (dir) => {
        const res = runSoundTsCheck([path.join(dir, "edge-laws.sound.ts")], checkOpts());
        assert.deepEqual(res.kernelDiagnostics, []);
        assert.deepEqual(res.tscDiagnostics, []);
        assert.equal(res.ok, true);
        assert.deepEqual(res.axioms[0]!.testingAxioms, ["variadicTupleLaw", "dynCallLaw", "infiniteThenNeverLaw"]);
      },
    );

    // [T]-erasure regression suite: generic type-param capture, Sealed brand-name collision, and builtin type shadowing
    withTempWorkspace(
      {
        "inf.sound.ts": `
          export function importedInf(s: string): boolean { return s.length >= 0; }
        `,
        "erasure-attacks.sound.ts": `
          import { IntRange, Sealed, law } from "sound-ts";
          import { importedInf } from "./inf.sound.ts";

          // 1. Generic function/arrow type-param T MUST NOT capture top-level type T = boolean
          export type T = boolean;
          export function polyFn<T>(x: T): boolean { return true; }
          export const polyConst = <T>(x: T): boolean => true;
          export const lawPolyFn = law(polyFn);
          export const lawPolyArrow = law(<T>(x: T): boolean => true);
          export const lawPolyConst = law(polyConst);

          // 2. Sealed brand name colliding with local or imported infinite function MUST NOT shadow lookupBody
          export const FakeLocal = Sealed("localInf", (_b: boolean) => true);
          export function localInf(s: string): boolean { return s.length >= 0; }
          export const FakeImport = Sealed("importedInf", (_b: boolean) => true);
          export const lawLocalShadow = law(localInf);
          export const lawImportShadow = law(importedInf);

          // 3. Shadowed Readonly / SealedValue / IntRangeValue / Infer MUST NOT match sound-ts builtins
          export const Small5 = IntRange("Small5", 0, 5);
          export type Readonly<X> = string;
          export type SealedValue<N, X> = string;
          export type IntRangeValue<N, A, B> = string;
          export type Infer<X> = string;
          export const lawShadowRo = law((x: Readonly<boolean>) => x.length >= 0);
          export const lawShadowSv = law((x: SealedValue<"A", boolean>) => x.length >= 0);
          export const lawShadowIr = law((x: IntRangeValue<"A", 0, 1>) => x.length >= 0);
          export const lawShadowInf = law((x: Infer<typeof Small5>) => x.length >= 0);
        `,
      },
      (dir) => {
        const res = runSoundTsCheck([path.join(dir, "erasure-attacks.sound.ts")], checkOpts());
        assert.deepEqual(res.kernelDiagnostics, []);
        assert.deepEqual(res.tscDiagnostics, []);
        assert.equal(res.ok, true);
        assert.deepEqual(res.axioms[0]!.testingAxioms, [
          "lawPolyFn",
          "lawPolyArrow",
          "lawPolyConst",
          "lawLocalShadow",
          "lawImportShadow",
          "lawShadowRo",
          "lawShadowSv",
          "lawShadowIr",
          "lawShadowInf",
        ]);
      },
    );

    // Outer-.ts-only runtime introspection helpers MUST be rejected inside *.sound.ts
    withTempWorkspace(
      {
        "bad-inspect.sound.ts": `
          import { Decode, Effect, inspectSchemaAst, inspectEffectTag } from "sound-ts";
          export const s = inspectSchemaAst(Decode.string);
          export const e = inspectEffectTag(Effect.ok(1));
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const forbidden = res.kernelDiagnostics.filter((d) => d.code === "SOUNDTS_FORBIDDEN_IMPORT");
        assert.equal(forbidden.length, 2);
      },
    );
  });

  it("RED-TEAM SUITE 4 (5-Axiom Hardening & Phase 3 Readiness): closes C1-C8, M1, M6, I3, R6, I4, .ite interval, and FiniteDomain SealedValue", () => {
    // 1. C1 recursive shapePairs (direct, fn return, record field, array elem, union target, generic nested call, contravariant param)
    const c1Attacks: readonly string[] = [
      `export type NumCrasher = { readonly toFixed: (d: number) => string }; const g = () => 1; export const f: () => NumCrasher = g;`,
      `export type NumCrasher = { readonly toFixed: (d: number) => string }; const o = { a: 1 }; export const p: { readonly a: NumCrasher } = o;`,
      `export type NumCrasher = { readonly toFixed: (d: number) => string }; const xs: readonly number[] = [1]; export const ys: readonly NumCrasher[] = xs;`,
      `export type NumCrasher = { readonly toFixed: (d: number) => string }; const g = () => 1; export const f: (() => NumCrasher) | undefined = g;`,
      `export type NumCrasher = { readonly toFixed: (d: number) => string }; const useBox = <T extends { readonly a: NumCrasher }>(b: T): string => b.a.toFixed(999); export const run = () => useBox({ a: 1 });`,
      `export type HasInc = { readonly includes: (x: number) => boolean }; const sink = (x: HasInc): boolean => x.includes(1); export const f: (xs: readonly number[]) => boolean = sink;`,
      `export const badReduce = (xs: readonly number[]): number => xs.reduce((a, b) => a + b);`,
    ];
    for (const src of c1Attacks) {
      withTempWorkspace({ "c1.sound.ts": src }, (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false, `Expected C1 attack to be rejected:\n${src}`);
      });
    }

    // 2. C2 (F-bounded Omega), C3 (truthiness predicate), C4 (deepEqual alias/paren), C5 (external onError overflow), C8 (external unsafe types), M1 (__proto__), M6 (curried law)
    const coreAttacks: readonly [string, Record<string, string>][] = [
      ["C2_omega", { "a.sound.ts": `export type Omega<T extends { readonly f: (x: T) => number }> = T;` }],
      ["C2_forward_tparam", { "a.sound.ts": `export const f = <A extends B, B extends { readonly x: number }>(a: A): number => a.x;` }],
      ["C3_some_num", { "a.sound.ts": `export const f = (xs: readonly number[]): boolean => xs.some((x) => x);` }],
      ["C3_filter_str", { "a.sound.ts": `export const f = (xs: readonly string[]): readonly string[] => xs.filter((x) => x);` }],
      ["C3_every_obj", { "a.sound.ts": `export const f = (xs: readonly { readonly a: number }[]): boolean => xs.every((x) => x);` }],
      ["C4_alias", { "a.sound.ts": `import { deepEqual } from "sound-ts"; const eq = deepEqual; export const f = (a: () => number, b: () => number): boolean => eq(a, b);` }],
      ["C4_paren", { "a.sound.ts": `import { deepEqual } from "sound-ts"; export const f = (a: number, b: number): boolean => (deepEqual)(a, b);` }],
      [
        "C5_ext_onError_overflow",
        {
          "io.raw.ts": `export function rawFn(_sig: AbortSignal): string { return "ok"; }`,
          "a.sound.ts": `import { Decode, external, IntRange } from "sound-ts"; import { rawFn } from "./io.raw.ts"; const Price = IntRange("Price", 0, 100); export const run = external({ name: "x", fn: rawFn, decode: Decode.string, onError: () => IntRange.seal(Price, 999999999) });`,
        },
      ],
      [
        "C8_ext_raw_any_mut_date",
        {
          "io.raw.ts": `export function rawMut(_sig: AbortSignal, xs: number[], d: Date): string { return String(xs.length + d.getTime()); }`,
          "a.sound.ts": `import { Decode, external } from "sound-ts"; import { rawMut } from "./io.raw.ts"; export const run = external({ name: "x", fn: rawMut, decode: Decode.string, onError: (e) => e.message });`,
        },
      ],
      ["M1_proto_lit", { "a.sound.ts": `export const mk = (p: { readonly a: number }) => ({ __proto__: p, b: 1 });` }],
      ["M6_curried_law", { "a.sound.ts": `import { law } from "sound-ts"; export const badLaw = law(() => (s: string) => s === s);` }],
      ["I3_float_intrange_decl", { "a.sound.ts": `import { IntRange } from "sound-ts"; export const BadFrac = IntRange("Frac", 0.5, 1.5);` }],
      ["I3_float_intrange_value_no_ipc_crash", { "a.sound.ts": `import { IntRange, type IntRangeValue } from "sound-ts"; export const P = IntRange("P", 0, 10); export type BadFrac = IntRangeValue<"Frac", 0.5, 1.5>; export const f = (x: BadFrac) => IntRange.seal(P, x);` }],
      ["ite_interval_overflow", { "a.sound.ts": `import { IntRange, type Infer } from "sound-ts"; export const P = IntRange("P", 0, 100); export type P = Infer<typeof P>; export function badPick(a: P, b: P): P { return IntRange.seal(P, a < b ? a : b + 1); }` }],
    ];
    for (const [label, filesMap] of coreAttacks) {
      withTempWorkspace(filesMap, (dir) => {
        const res = runSoundTsCheck([path.join(dir, "a.sound.ts")], checkOpts());
        assert.equal(res.ok, false, `Expected ${label} to fail`);
      });
    }

    // 3. Positive verification: 2-arg reduce, backward tparam, .ite interval join, R6 constrained generic export,
    //    I4 auto-import Effect/Decoder + comment in export function + .sound.js rewrite, C7 dup imports,
    //    and FiniteDomain SealedValue (predicate -> [T], opaque Sealed.private -> finite 0 [T])
    withTempWorkspace(
      {
        "leaf.raw.ts": `export function readLeaf(_sig: AbortSignal): string { return "leaf"; }`,
        "leaf.sound.ts": `
          import { Decode, external } from "sound-ts";
          import { readLeaf } from "./leaf.raw.ts";
          export const fetchLeaf = external({ name: "leaf.read", fn: readLeaf, decode: Decode.string, onError: (e) => e.message });
        `,
        "mid.sound.ts": `
          import { fetchLeaf } from "./leaf.sound.js";
          export const a = fetchLeaf;
          export const b = fetchLeaf;
        `,
        "main.sound.ts": `
          import { Decode, Effect, IntRange, Sealed, law, type Infer, type SealedValue } from "sound-ts";
          import { a } from "./mid.sound.ts";
          import { b } from "./mid.sound.ts";
          import { a as a2 } from "./mid.sound.ts";
          import { b as b2 } from "./mid.sound.ts";

          export type Base = { readonly id: string };
          export type Box<T extends Base> = { readonly item: T };
          export const P = IntRange("P", 0, 100);
          export type P = Infer<typeof P>;

          // Comment between export & function (I4) + .ite interval proof (Pillar 2)
          export /* header comment */ function minPrice(x: P, y: P): P {
            return IntRange.seal(P, x < y ? x : y);
          }
          // 2-arg reduce accepted
          export const sumAll = (xs: readonly number[]): number => xs.reduce((acc, n) => acc + n, 0);
          // Backward type-parameter constraint accepted
          export const getId = <B extends Base, A extends B>(v: A): string => v.id;
          // Auto-imported Decoder & Effect in *.sig.ts without explicit type imports (I4)
          export const myDec = Decode.object({ id: Decode.string });
          export const myEff = Effect.ok("ready");
          export const useLeaves = () => Effect.all([a(), b(), a2(), b2()]);

          // FiniteDomain SealedValue precision: predicate-bearing brand stays [T], opaque Sealed(name) is finite
          const SavedFlagBrand = Sealed("SavedFlag");
          export type SavedFlag = SealedValue<"SavedFlag", boolean>;
          export const saveFlag = (v: boolean): SavedFlag => Sealed.seal(SavedFlagBrand, v);
          export const OnlyTrue = Sealed("OnlyTrue", (v: boolean) => v === true);
          export type OnlyTrueVal = SealedValue<"OnlyTrue", boolean>;
          export const lawOpaqueFinite = law((x: SavedFlag) => x === true || x === false);
          export const lawPredRequiresT = law((x: OnlyTrueVal) => x === true);
        `,
      },
      (dir) => {
        const res = runSoundTsCheck([path.join(dir, "main.sound.ts")], checkOpts());
        assert.deepEqual(res.kernelDiagnostics, []);
        assert.deepEqual(res.tscDiagnostics, []);
        assert.equal(res.ok, true);
        // C7: duplicate imports did not lose transitive [E] "leaf.read"!
        assert.deepEqual(res.axioms[0]!.externalAxioms, ["leaf.read"]);
        // Phase 3 FiniteDomain: lawOpaqueFinite is finite (0 [T]), lawPredRequiresT stays in [T]!
        assert.deepEqual(res.axioms[0]!.testingAxioms, ["lawPredRequiresT"]);
        const mainSig = res.sigFiles[0]!.content;
        assert.ok(mainSig.includes("export declare function minPrice(x: P, y: P): P;"));
        assert.ok(mainSig.includes("Decoder"));
      },
    );
  });

  it("Layer 0 verifySigGate blocks adversarial Layer 2 *.sig.ts tampering (header, __External_* stamp, raw import, dropped exportedTypes)", () => {
    withTempWorkspace(
      {
        "db.raw.ts": `export function rawQuery(_s: AbortSignal): string { return "ok"; }`,
        "svc.sound.ts": `
          import { Decode, external, type Effect } from "sound-ts";
          import { rawQuery } from "./db.raw.ts";
          export type Row = { readonly id: string };
          const query = external({ name: "db.query", fn: rawQuery, decode: Decode.string, onError: (e) => e.message });
          export function run(): Effect<string, string> { return query(); }
        `,
      },
      (_dir, files) => {
        const svcPath = files.find((f) => f.endsWith("svc.sound.ts"))!;
        const res = runSoundTsCheck([svcPath], checkOpts());
        assert.equal(res.ok, true);
        const sig = res.sigFiles[0]!;
        const ax = res.axioms[0]!;
        const sf = ts.createSourceFile(svcPath, fs.readFileSync(svcPath, "utf8"), ts.ScriptTarget.ES2024, true);

        // Baseline valid Layer 2 signature passes gate
        assert.deepEqual(verifySigGate(sf, sig, ax), []);

        // 1. Adversarial Layer 2 lies about [E] header ("none" instead of "db.query")
        const forgedHeader = verifySigGate(
          sf,
          { ...sig, content: sig.content.replace("// [E] db.query", "// [E] none") },
          ax,
        );
        assert.ok(forgedHeader.some((d) => d.code === "SOUNDTS_SIG_GATE_HEADER_MISMATCH"));

        // 2. Adversarial Layer 2 strips __External_query stamp
        const strippedStamp = verifySigGate(
          sf,
          { ...sig, content: sig.content.replace(/export type __External_query[^\n]+\n/, "") },
          ax,
        );
        assert.ok(strippedStamp.some((d) => d.code === "SOUNDTS_SIG_GATE_MISSING_EXTERNAL_STAMP"));

        // 3. Adversarial Layer 2 shadows `External` type locally
        const shadowedExt = verifySigGate(
          sf,
          { ...sig, content: sig.content.replace('import type { External } from "sound-ts";', "type External<N, T> = T;") },
          ax,
        );
        assert.ok(shadowedExt.some((d) => d.code === "SOUNDTS_SIG_GATE_MISSING_EXTERNAL_STAMP"));

        // 4. Adversarial Layer 2 leaks *.raw.ts import
        const rawLeak = verifySigGate(
          sf,
          { ...sig, content: sig.content.replace("export type Row", 'import { rawQuery } from "./db.raw.ts";\nexport type Row') },
          ax,
        );
        assert.ok(rawLeak.some((d) => d.code === "SOUNDTS_SIG_GATE_RAW_IMPORT"));

        // 5. Adversarial Layer 2 drops exportedTypes to skip tsc bidirectional alias check
        const droppedTypes = verifySigGate(sf, { ...sig, exportedTypes: [] }, ax);
        assert.ok(droppedTypes.some((d) => d.code === "SOUNDTS_SIG_GATE_EXPORTED_TYPES_MISMATCH"));
      },
    );
  });
});
