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

describe("End-to-End Lean Whitelist Kernel + Ultra-Thin TS Bridge", () => {
  it("exposes declarative Mini-TS whitelist grammar via `sound-ts grammar` directly from Lean", () => {
    const report = getGrammarReport();
    assert.ok(report.includes("MiniTsSpec.lean"));
    assert.ok(report.includes("runEffect forbidden"));
    assert.ok(report.includes("readonly T[]"));
  });

  it("accepts DESIGN.md order.sound.ts, proves *.sound.ts <-> *.sig.ts equivalence via tsc, reports zero [T]/[E]", () => {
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
          export function calcTotal(p: Price, q: Qty, fee: Price): OrderTotal {
            const sub = p * q;
            return OrderTotal.seal(sub + fee);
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

        // Verify tsc catches ANY drifted signature between order.sound.ts and order.sig.ts!
        const driftedDiags = verifySigEquivalenceInMemory(
          [
            {
              sourceFilePath: sig.sourceFilePath,
              sigFilePath: sig.sigFilePath,
              content: sig.content.replace("): OrderTotal;", "): number;"),
            },
          ],
          checkOpts().compilerOptions!,
        );
        assert.ok(driftedDiags.length > 0, "Expected tsc sig-equivalence check to catch drifted return type");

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

  it("accepts DESIGN.md task.sound.ts (Effect.gen + Sealed + generic renameTask) with zero [T]/[E] and verified task.sig.ts", () => {
    withTempWorkspace(
      {
        "auth.sound.ts": `
          import { Sealed, type Infer } from "sound-ts";
          const actorSealer = Sealed.opaque<{ readonly userId: string }>()("AuthenticatedActor");
          export type AuthenticatedActor = Infer<typeof actorSealer>;
          export function makeActor(userId: string): AuthenticatedActor {
            return actorSealer.seal({ userId });
          }
        `,
        "task.sound.ts": `
          import { Effect, Sealed, type Infer } from "sound-ts";
          import type { AuthenticatedActor } from "./auth.sound.ts";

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
            | { readonly kind: "not_found" }
            | { readonly kind: "forbidden" }
            | { readonly kind: "already_archived" };

          export function renameTask<Id, Owner>(
            task: OpenTask<Id, Owner> & { readonly title: string },
            title: string,
          ): OpenTask<Id, Owner> & { readonly title: string } {
            return { status: "open", id: task.id, ownerId: task.ownerId, title };
          }

          export function toArchived(auth: AuthorizedTask): ArchivedTask<string, string> {
            return { status: "archived", id: auth.task.id, ownerId: auth.task.ownerId };
          }

          export function tryArchive(
            current: OpenTask<string, string> | ArchivedTask<string, string> | undefined,
            actor: AuthenticatedActor,
          ): Effect<ArchivedTask<string, string>, ArchiveError> {
            return Effect.gen(function* () {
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
              return toArchived(auth);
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

  it("reports scoped [T] only for Sealed.withSeal and infinite laws, zero [T] for finite laws, and stamps non-exported externals", () => {
    withTempWorkspace(
      {
        "raw.ts": `
          export function rawInsert(_sig: AbortSignal, k: string): string { return k; }
          export function decodeStr(v: unknown): string | undefined {
            return typeof v === "string" ? v : undefined;
          }
          export type DbErr = { readonly kind: "io_error"; readonly message: string };
          export function makeErr(e: { readonly message: string }): DbErr {
            return { kind: "io_error", message: e.message };
          }
        `,
        "codec.sound.ts": `
          import { Sealed, external, law, type Effect, type Infer } from "sound-ts";
          import { rawInsert, decodeStr, makeErr, type DbErr } from "./raw.ts";

          const { brand: SortedList, seal: sealSorted } = Sealed.withSeal(
            "SortedList",
            (xs: readonly number[]) => xs.length >= 0,
          );
          export { SortedList };
          export type SortedList = Infer<typeof SortedList>;

          export function makeEmptySorted(): SortedList {
            return sealSorted([]);
          }

          export const finiteBoolLaw = law((b: boolean) => b || !b);
          export const roundTripLaw = law((s: string) => s.length >= 0);

          const insertInternal = external({
            name: "sqlite.insertRow",
            fn: rawInsert,
            decode: decodeStr,
            onError: makeErr,
          });

          export function runInsert(k: string): Effect<string, DbErr> {
            return insertInternal(k);
          }
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.deepEqual(res.kernelDiagnostics, []);
        assert.deepEqual(res.tscDiagnostics, []);
        assert.equal(res.ok, true);

        const ax = res.axioms.find((a) => a.filePath.endsWith("codec.sound.ts"))!;
        assert.deepEqual(ax.testingAxioms, ["SortedList.seal", "roundTripLaw"]);
        assert.deepEqual(ax.externalAxioms, ["sqlite.insertRow"]);

        const sig = res.sigFiles.find((s) => s.sourceFilePath.endsWith("codec.sound.ts"))!;
        assert.ok(sig.content.includes('export const SortedList = Sealed("SortedList"'));
        assert.ok(!sig.content.includes("sealSorted"));
        assert.ok(sig.content.includes('External<"sqlite.insertRow"'));
      },
    );
  });

  it("rejects too-tight IntRange.seal and intermediate 53-bit overflow via Lean's proved inferInterval", () => {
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
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        const rangeErrors = res.kernelDiagnostics.filter(
          (d) => d.code === "SOUNDTS_INTRANGE_OVERFLOW_OR_BOUNDS",
        );
        assert.equal(rangeErrors.length, 2);
        for (const err of rangeErrors) {
          assert.ok(err.message.includes("53-bit interval proof failed"), err.message);
        }
      },
    );
  });

  it("rejects IntRange.seal called from regular .ts file outside *.sound.ts", () => {
    withTempWorkspace(
      {
        "types.sound.ts": `
          import { IntRange, type Infer } from "sound-ts";
          export const Price = IntRange("Price", 0, 1_000_000);
          export type Price = Infer<typeof Price>;
        `,
        "server.ts": `
          import { Price } from "./types.sound.ts";
          export const forged = Price.seal(100);
        `,
      },
      (_dir, files) => {
        const res = runSoundTsCheck(files, checkOpts());
        assert.equal(res.ok, false);
        assert.ok(
          res.kernelDiagnostics.some((d) => d.code === "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND"),
        );
      },
    );
  });

  it("rejects exporting or escaping private Sealed.withSeal capability (syntactically via call-site-only rule)", () => {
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
          import { Effect, Sealed, runEffect } from "sound-ts";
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
          "SOUNDTS_FORBIDDEN_IMPORT",       // runEffect
          "SOUNDTS_UNSUPPORTED_TYPE_REF",   // PrivateHelper not in public scope!
          "SOUNDTS_NON_READONLY_PROP",      // mutable: number
          "SOUNDTS_NON_READONLY_ARRAY",     // number[]
          "SOUNDTS_UNSUPPORTED_SYNTAX",     // async, for..of, throw, new, as
          "SOUNDTS_UNSUPPORTED_TYPE",       // any
          "SOUNDTS_MUTABLE_BINDING",        // let acc
          "SOUNDTS_UNUSED_EFFECT",          // Effect.ok(1);
          "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT", // Object, console
          "SOUNDTS_RECURSION_FORBIDDEN",    // badAll <-> bFn
          "SOUNDTS_CIRCULAR_IMPORT",        // a.sound.ts <-> b.sound.ts
        ]) {
          assert.ok(codes.has(expectedCode), `Missing ${expectedCode}; got:\n${[...codes].join(", ")}\n${messages}`);
        }
        // Verify unblacklisted ambient globals (Math, console, new Date) were blocked fail-closed!
        assert.ok(messages.includes("async function badAsync"));
        assert.ok(messages.includes("NewExpression") || messages.includes("Date"));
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
