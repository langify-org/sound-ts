import { describe, it } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { Decode, IntRange, Sealed, deepEqual, repeat, runDecoder } from "../src/runtime.ts";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const runtimePath = path.resolve(__dirname, "../src/runtime.ts");

function typecheckVirtualProject(files: Record<string, string>): readonly ts.Diagnostic[] {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "soundts-typecheck-"));
  try {
    const filePaths: string[] = [];
    for (const [rel, content] of Object.entries(files)) {
      const full = path.join(tmpDir, rel);
      fs.mkdirSync(path.dirname(full), { recursive: true });
      const rewritten = content.replaceAll('"sound-ts"', JSON.stringify(runtimePath));
      fs.writeFileSync(full, rewritten, "utf8");
      filePaths.push(full);
    }
    const options: ts.CompilerOptions = {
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
    };
    const program = ts.createProgram(filePaths, options);
    return ts.getPreEmitDiagnostics(program);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

describe("TypeScript 5.x Sealed / IntRange / Decode / *.sig.ts Type PoC (tsc --strict + erasableSyntaxOnly)", () => {
  it("accepts DESIGN.md task.sound.ts and generated task.sig.ts cleanly with zero diagnostics", () => {
    const diags = typecheckVirtualProject({
      "auth.sig.ts": `
        import type { SealedValue } from "sound-ts";
        export type AuthenticatedActor = SealedValue<"AuthenticatedActor", { readonly userId: string }>;
      `,
      "repo.sig.ts": `
        import type { Effect, SealedValue } from "sound-ts";
        import type { ArchivedTask, OpenTask } from "./task.sig.ts";
        export type DbError = { readonly kind: "io_error"; readonly message: string };
        export type Saved<T> = SealedValue<"Saved", T>;
        export type TaskRepo = {
          readonly findById: (id: string) => Effect<OpenTask<string, string> | ArchivedTask<string, string> | undefined, DbError>;
          readonly save: (task: ArchivedTask<string, string>) => Effect<Saved<ArchivedTask<string, string>>, DbError>;
        };
      `,
      "task.sig.ts": `
        import { type Effect, Sealed, type Infer } from "sound-ts";
        import type { AuthenticatedActor } from "./auth.sig.ts";
        import type { DbError, Saved, TaskRepo } from "./repo.sig.ts";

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
        export declare function toArchived(auth: AuthorizedTask): ArchivedTask<string, string>;
        export declare function archiveTaskById(
          repo: TaskRepo,
          actor: AuthenticatedActor,
          taskId: string,
        ): Effect<Saved<ArchivedTask<string, string>>, ArchiveError>;
      `,
      "task.sound.ts": `
        import { Effect, Sealed, type Infer } from "sound-ts";
        import type { AuthenticatedActor } from "./auth.sig.ts";
        import type { DbError, Saved, TaskRepo } from "./repo.sig.ts";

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
        export function toArchived(auth: AuthorizedTask): ArchivedTask<string, string> {
          return { status: "archived", id: auth.task.id, ownerId: auth.task.ownerId };
        }
        export function archiveTaskById(
          repo: TaskRepo,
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
    });
    const msgs = diags.map((d) => ts.flattenDiagnosticMessageText(d.messageText, "\n"));
    assert.deepEqual(msgs, []);
  });

  it("blocks spread forgery `{ ...sealed }` on both plain objects AND union types (`Obj | undefined`)", () => {
    const diags1 = typecheckVirtualProject({
      "forge.ts": `
        import { Sealed, type Infer } from "sound-ts";
        const Auth = Sealed("Auth", (x: { readonly id: string; readonly ok: boolean }) => x.ok);
        type Auth = Infer<typeof Auth>;
        export function attempt(a: Auth): Auth {
          return { ...a, ok: false };
        }
      `,
    });
    assert.ok(diags1.length > 0, "Expected spread forgery to fail tsc --strict");

    // Regression: union distribution MUST NOT strip SealedNominalMarker!
    const diags2 = typecheckVirtualProject({
      "forge-union.ts": `
        import { Sealed, type Infer } from "sound-ts";
        const OptAuth = Sealed("OptAuth", (x: { readonly id: string; readonly ok: boolean } | undefined) => x === undefined || x.ok);
        type OptAuth = Infer<typeof OptAuth>;
        export function attemptUnion(a: OptAuth): OptAuth {
          if (a === undefined) return a;
          return { ...a, ok: false };
        }
      `,
    });
    assert.ok(diags2.length > 0, "Expected spread forgery on union SealedValue to fail tsc --strict");
  });

  it("allows intersecting multiple Sealed brands without collapsing to never", () => {
    const diags = typecheckVirtualProject({
      "intersect.ts": `
        import { Sealed, type Infer } from "sound-ts";
        type Item = { readonly x: number };
        const Positive = Sealed("Positive", (i: Item) => i.x > 0);
        const Even = Sealed("Even", (i: Item) => i.x % 2 === 0);
        type Positive = Infer<typeof Positive>;
        type Even = Infer<typeof Even>;
        type Both = Positive & Even;
        type AssertNotNever<T> = [T] extends [never] ? false : true;
        export const ok: AssertNotNever<Both> = true;
        export function readBoth(v: Both): number {
          const a: Positive = v;
          const b: Even = v;
          return a.x + b.x;
        }
      `,
    });
    const msgs = diags.map((d) => ts.flattenDiagnosticMessageText(d.messageText, "\n"));
    assert.deepEqual(msgs, []);
  });

  it("prevents calling .seal on tryOnly Sealed and on exported brand of Sealed.withSeal", () => {
    const diags = typecheckVirtualProject({
      "no-seal.ts": `
        import { Sealed } from "sound-ts";
        const TryOnly = Sealed("TryOnly", (x: { readonly n: number }) => x.n > 0);
        const { brand: WithSealBrand } = Sealed.withSeal("Sorted", (xs: readonly number[]) => xs.length >= 0);
        // @ts-expect-error tryOnly Sealed has no .seal method
        TryOnly.seal({ n: 1 });
        // @ts-expect-error exported brand of withSeal has no .seal method
        WithSealBrand.seal([1, 2]);
      `,
    });
    const msgs = diags.map((d) => ts.flattenDiagnosticMessageText(d.messageText, "\n"));
    assert.deepEqual(msgs, []);
  });

  it("supports 1-arg Sealed.opaque for generic `Saved<T>` AND monomorphic opaque tokens", () => {
    const diags = typecheckVirtualProject({
      "opaque.ts": `
        import { Sealed, type SealedValue } from "sound-ts";
        const savedSealer = Sealed.opaque("Saved");
        export type Saved<T> = SealedValue<"Saved", T>;
        export function saveIt<T>(item: T): Saved<T> {
          return savedSealer.seal(item);
        }
        // @ts-expect-error raw object cannot forge opaque Saved<T> token
        export const forged: Saved<{ readonly id: string }> = { id: "fake" };
      `,
    });
    const msgs = diags.map((d) => ts.flattenDiagnosticMessageText(d.messageText, "\n"));
    assert.deepEqual(msgs, []);
  });

  it("enforces IntRange brand distinction while allowing natural + - * arithmetic", () => {
    const diags = typecheckVirtualProject({
      "order.sound.ts": `
        import { IntRange, type Infer } from "sound-ts";
        export const Price = IntRange("Price", 0, 1_000_000);
        export type Price = Infer<typeof Price>;
        export const Qty = IntRange("Qty", 1, 999);
        export type Qty = Infer<typeof Qty>;
        export const OrderTotal = IntRange("OrderTotal", 0, 1_000_000_000);
        export type OrderTotal = Infer<typeof OrderTotal>;
        export function calcTotal(p: Price, q: Qty, fee: Price): OrderTotal {
          return OrderTotal.seal(p * q + fee);
        }
        export function badCalls(p: Price, q: Qty): void {
          // @ts-expect-error swapping Price and Qty must fail
          calcTotal(q, p, p);
          // @ts-expect-error raw number cannot be passed as Price
          calcTotal(-999, q, p);
        }
      `,
    });
    const msgs = diags.map((d) => ts.flattenDiagnosticMessageText(d.messageText, "\n"));
    assert.deepEqual(msgs, []);
  });

  it("runtime sanity: IntRange, Sealed deep-freeze TOCTOU defense, Decode, repeat, and deepEqual", () => {
    const Price = IntRange("Price", 0, 1_000_000);
    assert.equal(Price.trySeal(500), 500);
    assert.equal(Price.trySeal(-1), undefined);
    assert.equal(Price.trySeal(1.5), undefined);
    assert.throws(() => Price.seal(1_000_001), RangeError);

    // TOCTOU defense: mutating the original object after trySeal MUST NOT corrupt the sealed value
    const Auth = Sealed("Auth", (x: { readonly id: string; readonly ok: boolean }) => x.ok);
    const mutable = { id: "u1", ok: true };
    const sealed = Auth.trySeal(mutable);
    assert.ok(sealed !== undefined);
    mutable.ok = false;
    assert.equal(sealed.ok, true);
    assert.throws(() => {
      (sealed as { ok: boolean }).ok = false;
    }, TypeError);

    // Valid DAG shared references MUST succeed (not falsely rejected as cyclic), while true cycles throw!
    const shared = { n: 1 };
    const Dag = Sealed(
      "Dag",
      (_: { readonly a: { readonly n: number }; readonly b: { readonly n: number } }) => true,
    );
    const dagSealed = Dag.trySeal({ a: shared, b: shared });
    assert.ok(dagSealed !== undefined);
    assert.equal(dagSealed.a.n, 1);
    assert.equal(dagSealed.b.n, 1);

    const cyclic: Record<string, unknown> = {};
    cyclic["self"] = cyclic;
    assert.throws(() => Dag.trySeal(cyclic as never), TypeError);
    assert.equal(deepEqual(cyclic, cyclic), true);
    const cyclic2: Record<string, unknown> = {};
    cyclic2["self"] = cyclic2;
    assert.equal(deepEqual(cyclic, cyclic2), false);

    // Parametricity-safe declarative Decode combinators + parseJson + runDecoder (incl. plain "constructor" key)
    const OrderDec = Decode.object({
      kind: Decode.literal("order"),
      price: Decode.sealed(Price, Decode.number),
      tags: Decode.array(Decode.string),
    });
    const okJson = Decode.parseJson(OrderDec, '{"kind":"order","price":500,"tags":["a","b"]}');
    assert.equal(okJson.ok, true);
    if (okJson.ok) {
      assert.equal(okJson.value.price, 500);
      assert.deepEqual(okJson.value.tags, ["a", "b"]);
    }
    const ctorDec = Decode.object({ constructor: Decode.string });
    const okCtor = Decode.parseJson(ctorDec, '{"constructor":"plain"}');
    assert.equal(okCtor.ok, true);
    if (okCtor.ok) assert.equal(okCtor.value.constructor, "plain");
    const badRange = Decode.parseJson(OrderDec, '{"kind":"order","price":-10,"tags":[]}');
    assert.equal(badRange.ok, false);
    const badNan = runDecoder(Decode.number, Number.NaN);
    assert.equal(badNan.ok, false);

    assert.equal(deepEqual(+0, -0), true);
    assert.equal(deepEqual({ a: [1, -0] }, { a: [1, +0] }), true);
    assert.equal(repeat(5, 0, (acc, i) => acc + i), 10);
  });
});
