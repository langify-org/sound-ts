import { describe, it } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { Arr, Decode, IntRange, Sealed, deepEqual, inspectSchemaAst, repeat, runDecoder } from "../src/runtime.ts";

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

  it("keeps public Sealed brands non-authority (no .seal method) and enforces typed Sealed.seal(brand, value)", () => {
    const diags = typecheckVirtualProject({
      "no-seal.ts": `
        import { Sealed, type Infer } from "sound-ts";
        const TryOnly = Sealed("TryOnly", (x: { readonly n: number }) => x.n > 0);
        type TryOnly = Infer<typeof TryOnly>;
        const Sorted = Sealed("Sorted", (xs: readonly number[]) => xs.length >= 0);
        // @ts-expect-error SealedBrand has no .seal method
        TryOnly.seal({ n: 1 });
        // @ts-expect-error SealedBrand has no .seal method
        Sorted.seal([1, 2]);
        // @ts-expect-error Sealed.seal must NOT fall back to OpaqueBrand overload on wrong payload type
        export const wrongPayload: TryOnly = Sealed.seal(TryOnly, { n: "wrong" });
        export const okSealed: TryOnly = Sealed.seal(TryOnly, { n: 1 });
      `,
    });
    const msgs = diags.map((d) => ts.flattenDiagnosticMessageText(d.messageText, "\n"));
    assert.deepEqual(msgs, []);

    const brand = Sealed("RuntimeSorted", (xs: readonly number[]) => xs.length >= 0);
    assert.equal("seal" in brand, false);
    assert.equal(typeof brand.trySeal, "function");
    assert.deepEqual(Sealed.seal(brand, [1, 2]), [1, 2]);
    assert.throws(
      () => Sealed.seal({ name: "Spoof" } as never, [1, 2]),
      /requires a genuine SoundTS Sealed brand/,
    );
  });

  it("supports unified 1-arg Sealed(name) opaque brands for generic `Saved<T>` and pure parametric Arr helpers", () => {
    const diags = typecheckVirtualProject({
      "opaque.ts": `
        import { Arr, Sealed, type SealedValue } from "sound-ts";
        const Saved = Sealed("Saved");
        export type Saved<T> = SealedValue<"Saved", T>;
        export function saveIt<T>(item: T): Saved<T> {
          return Sealed.seal(Saved, item);
        }
        // @ts-expect-error 1-arg opaque brand has no .trySeal method
        export const noTrySeal = Saved.trySeal("x");
        // @ts-expect-error 1-arg opaque brand has no .seal method
        export const noSeal = Saved.seal("x");
        // @ts-expect-error raw object cannot forge opaque Saved<T> token
        export const forged: Saved<{ readonly id: string }> = { id: "fake" };
        export function arrOps<T>(xs: readonly T[], ys: readonly T[], nested: readonly (readonly T[])[]): readonly T[] {
          return Arr.flatMap(Arr.concat(xs, Arr.flat(nested)), (v) => Arr.concat([v], ys));
        }
      `,
    });
    const msgs = diags.map((d) => ts.flattenDiagnosticMessageText(d.messageText, "\n"));
    assert.deepEqual(msgs, []);

    // Pure parametric Arr.concat MUST NOT inspect Array.isArray to flatten nested array elements!
    const nested: readonly (readonly number[])[] = [[1, 2]];
    const concatted = Arr.concat<readonly number[]>([], nested);
    assert.equal(concatted.length, 1);
    assert.deepEqual(concatted, [[1, 2]]);
    assert.equal(Object.isFrozen(concatted), true);
    const flatRes = Arr.flat([[1, 2], [3]]);
    assert.deepEqual(flatRes, [1, 2, 3]);
    assert.equal(Object.isFrozen(flatRes), true);
    const flatMapped = Arr.flatMap([1, 2], (n) => [n, n * 10]);
    assert.deepEqual(flatMapped, [1, 10, 2, 20]);
    assert.equal(Object.isFrozen(flatMapped), true);
  });

  it("supports unified Infer<S> and IntRange directly as a Decoder<IntRangeValue<...>>", () => {
    const diags = typecheckVirtualProject({
      "unified-infer.ts": `
        import { Decode, IntRange, Sealed, type Infer } from "sound-ts";
        const Price = IntRange("Price", 0, 1_000_000);
        type Price = Infer<typeof Price>;
        const OptAuth = Sealed("OptAuth", (x: { readonly ok: boolean } | undefined) => x === undefined || x.ok);
        type OptAuth = Infer<typeof OptAuth>;
        const OrderDec = Decode.object({
          kind: Decode.literal("order"),
          price: Price,
          tags: Decode.array(Decode.string),
        });
        type Order = Infer<typeof OrderDec>;
        export function readOrder(o: Order, a: OptAuth): Price {
          const _ok: boolean = a === undefined ? true : a.ok;
          return _ok ? o.price : o.price;
        }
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
          return IntRange.seal(OrderTotal, p * q + fee);
        }
        export function badCalls(p: Price, q: Qty): void {
          // @ts-expect-error swapping Price and Qty must fail
          calcTotal(q, p, p);
          // @ts-expect-error raw number cannot be passed as Price
          calcTotal(-999, q, p);
          // @ts-expect-error public IntRangeBrand has NO .seal property (Axiom 1)
          OrderTotal.seal(1);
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
    assert.equal("seal" in Price, false);
    assert.throws(() => IntRange.seal(Price, 1_000_001), RangeError);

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

    // IntRange directly as a Decoder (without wrapping in Decode.sealed)
    const DirectOrderDec = Decode.object({ price: Price, auth: Decode.sealed(Auth, Decode.object({ id: Decode.string, ok: Decode.boolean })) });
    const directOk = runDecoder(DirectOrderDec, { price: 42, auth: { id: "u1", ok: true } });
    assert.equal(directOk.ok, true);
    if (directOk.ok) {
      assert.equal(directOk.value.price, 42);
      assert.equal(Object.isFrozen(directOk.value), true);
      assert.equal(Object.isFrozen(directOk.value.auth), true);
    }
    const directBad = runDecoder(DirectOrderDec, { price: 42, auth: { id: "u1", ok: false } });
    assert.equal(directBad.ok, false);
    const directBadPrice = runDecoder(Price, 1.5);
    assert.equal(directBadPrice.ok, false);

    // Single-pass cycle rejection in runDecoder
    const cycArr: unknown[] = [];
    cycArr.push(cycArr);
    const cycRes = runDecoder(Decode.array(Decode.array(Decode.number)), cycArr);
    assert.equal(cycRes.ok, false);
    if (!cycRes.ok) assert.ok(cycRes.error.includes("Cyclic"));

    // Sparse arrays must be materialized densely (no prototype-falling holes) & Decode.literal(-0) normalizes to +0
    const sparse: (number | undefined)[] = new Array(2);
    sparse[1] = 42;
    const SparseBrand = Sealed("Sparse", (xs: readonly (number | undefined)[]) => xs.length === 2);
    const frozenSparse = SparseBrand.trySeal(sparse);
    assert.ok(frozenSparse !== undefined);
    assert.equal(Object.prototype.hasOwnProperty.call(frozenSparse, 0), true);
    assert.equal(frozenSparse[0], undefined);
    assert.equal(frozenSparse[1], 42);
    const negZeroDec = runDecoder(Decode.literal(-0), 0);
    assert.equal(negZeroDec.ok, true);
    if (negZeroDec.ok) assert.equal(Object.is(negZeroDec.value, 0), true);

    assert.equal(deepEqual(+0, -0), true);
    assert.equal(deepEqual({ a: [1, -0] }, { a: [1, +0] }), true);
    assert.equal(repeat(5, 0, (acc, i) => acc + i), 10);
  });

  it("constructs WeakMap-hidden SchemaAst (zero exposed .ast) & inspects all 11 decoder node kinds via inspectSchemaAst", () => {
    const Price = IntRange("InspectPrice", 0, 100);
    const Pos = Sealed("InspectPos", (n: number) => n > 0);
    const mutShape: Record<string, typeof Decode.string> = { a: Decode.string };
    const objDec = Decode.object(mutShape);
    mutShape["injected"] = Decode.string; // Mutating caller shape MUST NOT alter frozen SchemaAst

    const litZero = Decode.literal(-0);
    const arrDec = Decode.array(Decode.boolean);
    const unionDec = Decode.union(Decode.string, Decode.null);
    const sealedDec = Decode.sealed(Pos, Decode.number);

    const allDecoders = [
      Decode.string, Decode.number, Decode.boolean, Decode.undefined, Decode.null,
      litZero, Price, arrDec, objDec, unionDec, sealedDec,
    ] as const;
    for (const dec of allDecoders) {
      assert.equal("ast" in dec, false, "Decoder token must NOT expose .ast property");
      const ast = inspectSchemaAst(dec);
      assert.ok(ast !== undefined);
      assert.equal(Object.isFrozen(ast), true);
    }
    assert.deepEqual(Object.keys(Decode.string), []);
    assert.deepEqual(Object.keys(objDec), []);

    assert.equal(inspectSchemaAst(Decode.string)?.tag, "string");
    assert.equal(inspectSchemaAst(Decode.number)?.tag, "number");
    assert.equal(inspectSchemaAst(Decode.boolean)?.tag, "boolean");
    assert.equal(inspectSchemaAst(Decode.undefined)?.tag, "undefined");
    assert.equal(inspectSchemaAst(Decode.null)?.tag, "null");

    const litAst = inspectSchemaAst(litZero);
    assert.equal(litAst?.tag, "literal");
    if (litAst?.tag === "literal") assert.equal(Object.is(litAst.value, 0), true);

    const rangeAst = inspectSchemaAst(Price);
    assert.deepEqual(rangeAst, { tag: "intRange", name: "InspectPrice", min: 0, max: 100 });
    assert.equal(Object.is(IntRange.seal(Price, -0), 0), true);
    assert.throws(() => IntRange("BadOrder", 10, 5), RangeError);
    assert.throws(() => IntRange("BadFloat", 1.5, 5), RangeError);
    assert.throws(() => IntRange("BadUnsafe", 0, Number.MAX_SAFE_INTEGER + 1), RangeError);

    const arrAst = inspectSchemaAst(arrDec);
    assert.equal(arrAst?.tag, "array");
    if (arrAst?.tag === "array") assert.equal(arrAst.elem, Decode.boolean);

    const objAst = inspectSchemaAst(objDec);
    assert.equal(objAst?.tag, "object");
    if (objAst?.tag === "object") {
      assert.equal(Object.isFrozen(objAst.fields), true);
      assert.equal(objAst.fields.length, 1);
      assert.deepEqual(objAst.fields[0], ["a", Decode.string]);
    }

    const unionAst = inspectSchemaAst(unionDec);
    assert.equal(unionAst?.tag, "union");
    if (unionAst?.tag === "union") {
      assert.equal(Object.isFrozen(unionAst.branches), true);
      assert.deepEqual(unionAst.branches, [Decode.string, Decode.null]);
    }

    const sealedAst = inspectSchemaAst(sealedDec);
    assert.equal(sealedAst?.tag, "sealed");
    if (sealedAst?.tag === "sealed") {
      assert.equal(sealedAst.brand.name, "InspectPos");
      assert.equal(sealedAst.base, Decode.number);
    }

    // Forged plain object token must fail closed in both inspectSchemaAst and runDecoder
    const forged = {} as typeof Decode.string;
    assert.equal(inspectSchemaAst(forged), undefined);
    assert.deepEqual(runDecoder(forged, "hello"), { ok: false, error: "invalid decoder token" });

    // IntRange(-0, 0) normalizes min/max on both brand and SchemaAst to +0
    const negZeroRange = IntRange("NegZeroRange", -0, -0);
    assert.equal(Object.is(negZeroRange.min, 0), true);
    assert.equal(Object.is(negZeroRange.max, 0), true);
    const nzAst = inspectSchemaAst(negZeroRange);
    assert.equal(nzAst?.tag, "intRange");
    if (nzAst?.tag === "intRange") {
      assert.equal(Object.is(nzAst.min, 0), true);
      assert.equal(Object.is(nzAst.max, 0), true);
    }

    // Custom mutable outer-.ts brand in Decode.sealed: AST snapshots brand & output is deep-frozen / cycle-safe / catches throw
    const mutableCustomBrand = {
      name: "CustomOrig",
      trySeal: (n: number): { readonly wrapped: number } | undefined => (n > 0 ? { wrapped: n } : undefined),
    };
    const customSealedDec = Decode.sealed(mutableCustomBrand, Decode.number);
    mutableCustomBrand.name = "MutatedLater";
    const customAst = inspectSchemaAst(customSealedDec);
    assert.equal(customAst?.tag, "sealed");
    if (customAst?.tag === "sealed") {
      assert.equal(customAst.brand.name, "CustomOrig");
      assert.equal(Object.isFrozen(customAst.brand), true);
    }
    const customOk = runDecoder(customSealedDec, 7);
    assert.equal(customOk.ok, true);
    if (customOk.ok) {
      assert.equal(customOk.value.wrapped, 7);
      assert.equal(Object.isFrozen(customOk.value), true);
    }
    const throwingDec = Decode.sealed(
      { name: "Boom", trySeal: () => { throw new Error("brand blew up"); } },
      Decode.number,
    );
    assert.deepEqual(runDecoder(throwingDec, 1), { ok: false, error: "brand blew up" });
    const cyclicCustomDec = Decode.sealed(
      {
        name: "Cyc",
        trySeal: () => {
          const c: Record<string, unknown> = {};
          c["self"] = c;
          return c;
        },
      },
      Decode.number,
    );
    const cycCustomRes = runDecoder(cyclicCustomDec, 1);
    assert.equal(cycCustomRes.ok, false);
    if (!cycCustomRes.ok) assert.ok(cycCustomRes.error.includes("Cyclic"));

    // Special object keys (__proto__, constructor, toString) stay own frozen props without prototype pollution
    const specialObjDec = Decode.object({ ["__proto__"]: Decode.string, constructor: Decode.string, toString: Decode.string });
    const specialAst = inspectSchemaAst(specialObjDec);
    assert.equal(specialAst?.tag, "object");
    if (specialAst?.tag === "object") {
      assert.deepEqual(specialAst.fields.map(([k]) => k), ["__proto__", "constructor", "toString"]);
    }
    const specialRes = Decode.parseJson(specialObjDec, '{"__proto__":"p","constructor":"c","toString":"s"}');
    assert.equal(specialRes.ok, true);
    if (specialRes.ok) {
      assert.equal(Object.getPrototypeOf(specialRes.value), Object.prototype);
      assert.equal(Object.isFrozen(specialRes.value), true);
      assert.deepEqual(Object.keys(specialRes.value), ["__proto__", "constructor", "toString"]);
    }

    // R1: Sealing an Effect or Decoder via unified Sealed.seal preserves WeakMap token identity (never breaks vault)
    const SavedToken = Sealed("SavedToken");
    const wrappedDec = Sealed.seal(SavedToken, Decode.string);
    assert.equal(inspectSchemaAst(wrappedDec)?.tag, "string");
    assert.deepEqual(runDecoder(wrappedDec, "ok"), { ok: true, value: "ok" });
    const wrappedNested = Sealed.seal(SavedToken, { dec: Decode.number, tag: "v1" });
    assert.equal(inspectSchemaAst(wrappedNested.dec)?.tag, "number");
    assert.equal(Object.isFrozen(wrappedNested), true);

    // R4: deepEqual handles sparse arrays symmetrically & exposes clean 2-arg signature
    const sparse2 = new Array<number>(2);
    assert.equal(deepEqual(sparse2, [1, 2]), false);
    assert.equal(deepEqual([1, 2], sparse2), false);
    assert.equal(deepEqual(new Array(1), [undefined]), true);
    assert.equal(deepEqual([undefined], new Array(1)), true);
    assert.equal(deepEqual.length, 2);

    // R5: Sealed cloneAndFreeze preserves own `"__proto__"` data property safely without prototype pollution
    const withOwnProto: Record<string, unknown> = {};
    Object.defineProperty(withOwnProto, "__proto__", { value: "safe-data", enumerable: true, configurable: true, writable: true });
    const sealedProto = Sealed.seal(SavedToken, withOwnProto);
    assert.equal(Object.getPrototypeOf(sealedProto), Object.prototype);
    assert.deepEqual(Object.keys(sealedProto), ["__proto__"]);
    assert.equal(Object.getOwnPropertyDescriptor(sealedProto, "__proto__")?.value, "safe-data");
  });
});
