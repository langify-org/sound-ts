import { describe, it } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { invokeKernel } from "../src/bridge.ts";
import { formatAxioms, runSoundTsCheck, type CheckOptions } from "../src/cli.ts";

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

describe("End-to-End Lean Kernel + Thin TS Bridge (`sound-ts check` & `sound-ts axioms`)", () => {
  it("accepts DESIGN.md order.sound.ts (53-bit calcTotal with let + seal), emits order.sig.ts, reports zero [T]/[E]", () => {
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
        assert.equal(res.sigFiles.length, 1);

        const sig = res.sigFiles[0]!;
        assert.ok(sig.content.includes("export declare function calcTotal"));
        assert.ok(!sig.content.includes("const sub = p * q"));
        assert.ok(fs.existsSync(path.join(dir, "order.sig.ts")));

        // Verify --check-sig passes when synced and fails if tampered
        const synced = runSoundTsCheck(files, { ...checkOpts(), checkSigDiff: true });
        assert.equal(synced.ok, true);
        fs.writeFileSync(path.join(dir, "order.sig.ts"), "// stale\n", "utf8");
        const stale = runSoundTsCheck(files, { ...checkOpts(), checkSigDiff: true });
        assert.equal(stale.ok, false);
        assert.ok(stale.kernelDiagnostics.some((d) => d.code === "SOUNDTS_SIG_OUT_OF_DATE"));

        // Verify zero [T], zero [E], zero [W]
        const ax = res.axioms[0]!;
        assert.deepEqual(ax.testingAxioms, []);
        assert.deepEqual(ax.externalAxioms, []);
        assert.deepEqual(ax.mutantWaivers, []);
        assert.ok(formatAxioms(ax, "order.sound.ts").includes("none (trySeal / types only)"));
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
        assert.deepEqual(ax.mutantWaivers, []);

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
          assert.ok(
            err.message.includes("53-bit interval proof failed"),
            `Expected Lean 53-bit interval proof failure, got: ${err.message}`,
          );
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
        assert.ok(res.kernelDiagnostics.some((d) => d.code === "SOUNDTS_SEAL_ESCAPED"));
      },
    );
  });

  it("rejects Mini-TS banned syntax, non-readonly, loops, recursion, circular imports, and non-exported sig refs", () => {
    withTempWorkspace(
      {
        "a.sound.ts": `
          import { bFn } from "./b.sound.ts";
          import { Effect, Sealed, runEffect } from "sound-ts";
          type PrivateHelper = { readonly ok: boolean };
          export const BadSealed = Sealed("BadSealed", (x: PrivateHelper) => x.ok);
          export type BadObj = { mutable: number; items: number[] };
          export function badAll(xs: readonly number[], x: any): number {
            let acc = 0;
            for (const n of xs) { acc = acc + n; }
            if (Object.is(acc, 0)) { throw new Error("nope"); }
            Effect.ok(1);
            void runEffect(Effect.ok(1));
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
        for (const expected of [
          "SOUNDTS_SIG_NON_EXPORT_REF",
          "SOUNDTS_SYNTAX_nonReadonlyProp",
          "SOUNDTS_SYNTAX_nonReadonlyArray",
          "SOUNDTS_SYNTAX_anyType",
          "SOUNDTS_SYNTAX_reassignment",
          "SOUNDTS_SYNTAX_loop",
          "SOUNDTS_SYNTAX_throw",
          "SOUNDTS_SYNTAX_asExpression",
          "SOUNDTS_SYNTAX_unusedEffect",
          "SOUNDTS_FORBIDDEN_API",
          "SOUNDTS_RUN_EFFECT_IN_SOUND",
          "SOUNDTS_RECURSION_FORBIDDEN",
          "SOUNDTS_CIRCULAR_IMPORT",
        ]) {
          assert.ok(codes.has(expected), `Expected Lean diagnostic ${expected}, got ${[...codes].join(", ")}`);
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
