// SoundTS Minimal V8 Runtime Core (zero dependencies, Node.js 26 erasableSyntaxOnly compatible)
// `Decoder<out T>` (`SchemaAst`), `Effect<out Ok, out Err>` (`EffectAst`), and `Sealed` predicates
// store internals inside module-private WeakMaps so `*.sound.ts` code can never break parametricity.

declare const SEALED_BRAND: unique symbol;
declare const OPAQUE_BRAND: unique symbol;
declare const RANGE_META: unique symbol;
declare const EXTERNAL_STAMP: unique symbol;
declare const DECODER_TAG: unique symbol;
declare const EFFECT_TAG: unique symbol;

// Nominal private marker prevents `{ ...sealedObj }` spread forgery on object/union types.
// `declare class` emits zero JS so it satisfies `erasableSyntaxOnly`.
declare class SealedNominalMarker {
  private readonly __soundts_nominal: never;
}

type BrandMap<Name extends string> = { readonly [SEALED_BRAND]: { readonly [K in Name]: true } };

// Non-distributive `[Extract<T, object>] extends [never]` keeps `SealedNominalMarker` on unions.
export type SealedValue<Name extends string, T> = T &
  ([Extract<T, object>] extends [never] ? T : SealedNominalMarker) &
  BrandMap<Name>;

export type IntRangeValue<Name extends string, Min extends number, Max extends number> = number &
  BrandMap<Name> & { readonly [RANGE_META]: readonly [Min, Max] };

export type External<Name extends string, Fn> = { readonly [EXTERNAL_STAMP]: readonly [Name, Fn] };

export interface SealedBrand<Name extends string, T> {
  readonly name: Name;
  readonly predicate: (value: T) => boolean;
  readonly trySeal: (value: T) => SealedValue<Name, T> | undefined;
}

export interface OpaqueBrand<Name extends string> {
  readonly name: Name;
  readonly [OPAQUE_BRAND]: true;
}

export type Result<Ok, Err> =
  | { readonly ok: true; readonly value: Ok }
  | { readonly ok: false; readonly error: Err };

export interface Decoder<out T> {
  readonly [DECODER_TAG]: T;
}

export interface IntRangeBrand<Name extends string, Min extends number, Max extends number>
  extends Decoder<IntRangeValue<Name, Min, Max>> {
  readonly name: Name;
  readonly min: Min;
  readonly max: Max;
  readonly trySeal: (value: number) => IntRangeValue<Name, Min, Max> | undefined;
}

export type Infer<S> = S extends Decoder<infer T>
  ? T
  : S extends SealedBrand<infer Name, infer T>
    ? SealedValue<Name, T>
    : never;

// --- Module-Private Helpers ---

const hasOwn = (obj: object, key: PropertyKey): boolean => Object.prototype.hasOwnProperty.call(obj, key);
const normZero = (n: number): number => (Object.is(n, -0) ? 0 : n);
const okRes = <T>(value: T): Result<T, never> => ({ ok: true, value });
const errRes = (error: string): Result<never, string> => ({ ok: false, error });

function normalizeError(err: unknown): { readonly message: string } {
  try {
    if (err instanceof Error && typeof err.message === "string") return { message: err.message };
    if (typeof err === "string") return { message: err };
    if (typeof err === "object" && err !== null && typeof (err as Record<string, unknown>)["message"] === "string") {
      return { message: (err as Record<string, unknown>)["message"] as string };
    }
    return { message: String(err) };
  } catch {
    return { message: "non-stringifiable error" };
  }
}

function defineFrozenProp(out: Record<string, unknown>, key: string, value: unknown): void {
  Object.defineProperty(out, key, { value, enumerable: true, writable: false, configurable: false });
}

function withActive<T>(active: WeakSet<object>, obj: object, fn: () => T): T {
  if (active.has(obj)) throw new TypeError("Cyclic object cannot cross SoundTS boundary");
  active.add(obj);
  try {
    return fn();
  } finally {
    active.delete(obj);
  }
}

// DAG-safe deep clone + freeze used directly by `Sealed.trySeal` / `.seal` (rejects true cycles).
function cloneAndFreeze(value: unknown, active = new WeakSet<object>()): unknown {
  if (value === null || value === undefined) return value;
  const t = typeof value;
  if (t === "boolean" || t === "string" || t === "bigint" || t === "function") return value;
  if (t === "number") return normZero(value as number);
  if (t !== "object") return undefined;
  if (
    effectVault.has(value as Effect<unknown, unknown>) ||
    schemaVault.has(value as Decoder<unknown>) ||
    sealedPredVault.has(value as object) ||
    opaqueBrandVault.has(value as object)
  ) {
    return value;
  }
  return withActive(active, value as object, () => {
    if (Array.isArray(value)) {
      const out: unknown[] = new Array(value.length);
      for (let i = 0; i < value.length; i += 1) {
        out[i] = cloneAndFreeze(hasOwn(value, i) ? value[i] : undefined, active);
      }
      return Object.freeze(out);
    }
    const out: Record<string, unknown> = {};
    for (const key of Object.keys(value)) {
      defineFrozenProp(out, key, cloneAndFreeze((value as Record<string, unknown>)[key], active));
    }
    return Object.freeze(out);
  });
}

// --- 1. Sealed (Unified Public Brand Non-Authority: `Sealed(name, pred?)` + module-local `Sealed.seal(brand, value)`) ---

const sealedPredVault = new WeakMap<object, (value: unknown) => boolean>();
const opaqueBrandVault = new WeakSet<object>();

function makeSealed<const Name extends string>(name: Name): OpaqueBrand<Name>;
function makeSealed<const Name extends string, T>(name: Name, predicate: (value: T) => boolean): SealedBrand<Name, T>;
function makeSealed<const Name extends string, T>(
  name: Name,
  predicate?: (value: T) => boolean,
): OpaqueBrand<Name> | SealedBrand<Name, T> {
  if (predicate === undefined) {
    const brand = Object.freeze({ name }) as unknown as OpaqueBrand<Name>;
    opaqueBrandVault.add(brand);
    return brand;
  }
  const brand: SealedBrand<Name, T> = Object.freeze({
    name,
    predicate,
    trySeal(value: T): SealedValue<Name, T> | undefined {
      const frozen = cloneAndFreeze(value) as T;
      return predicate(frozen) ? (frozen as SealedValue<Name, T>) : undefined;
    },
  });
  sealedPredVault.set(brand, predicate as (value: unknown) => boolean);
  return brand;
}

function sealWithBrand<Name extends string, T>(brand: SealedBrand<Name, T>, value: T): SealedValue<Name, T>;
function sealWithBrand<Name extends string, T>(brand: OpaqueBrand<Name>, value: T): SealedValue<Name, T>;
function sealWithBrand<Name extends string, T>(
  brand: SealedBrand<Name, T> | OpaqueBrand<Name>,
  value: T,
): SealedValue<Name, T> {
  if (!sealedPredVault.has(brand) && !opaqueBrandVault.has(brand)) {
    throw new TypeError("Sealed.seal requires a genuine SoundTS Sealed brand");
  }
  return cloneAndFreeze(value) as SealedValue<Name, T>;
}

export const Sealed: typeof makeSealed & { readonly seal: typeof sealWithBrand } =
  Object.assign(makeSealed, { seal: sealWithBrand });

// --- 2. WeakMap-Hidden `SchemaAst` Single-Pass `Decoder<out T>` & `IntRange`-as-`Decoder` ---

export type SchemaAst =
  | { readonly tag: "string" }
  | { readonly tag: "number" }
  | { readonly tag: "boolean" }
  | { readonly tag: "undefined" }
  | { readonly tag: "null" }
  | { readonly tag: "literal"; readonly value: string | number | boolean }
  | { readonly tag: "intRange"; readonly name: string; readonly min: number; readonly max: number }
  | { readonly tag: "array"; readonly elem: Decoder<unknown> }
  | { readonly tag: "object"; readonly fields: readonly (readonly [string, Decoder<unknown>])[] }
  | { readonly tag: "union"; readonly branches: readonly [Decoder<unknown>, ...Decoder<unknown>[]] }
  | {
      readonly tag: "sealed";
      readonly brand: { readonly name: string; readonly trySeal: (value: unknown) => unknown };
      readonly base: Decoder<unknown>;
    };

const schemaVault = new WeakMap<Decoder<unknown>, SchemaAst>();

function wrapSchema<T>(ast: SchemaAst): Decoder<T> {
  const token = Object.freeze({}) as Decoder<T>;
  schemaVault.set(token as Decoder<unknown>, Object.freeze(ast));
  return token;
}

/** Outer-`.ts`-only test/Phase-3 helper to inspect the WeakMap-hidden `SchemaAst` (forbidden inside `*.sound.ts`). */
export function inspectSchemaAst(decoder: Decoder<unknown>): SchemaAst | undefined {
  return schemaVault.get(decoder);
}

function isInIntRange(value: unknown, min: number, max: number): value is number {
  return typeof value === "number" && Number.isSafeInteger(value) && value >= min && value <= max;
}

function execSchema(ast: SchemaAst, raw: unknown, active: WeakSet<object>): Result<unknown, string> {
  switch (ast.tag) {
    case "string":    return typeof raw === "string" ? okRes(raw) : errRes("expected string");
    case "boolean":   return typeof raw === "boolean" ? okRes(raw) : errRes("expected boolean");
    case "undefined": return raw === undefined ? okRes(undefined) : errRes("expected undefined");
    case "null":      return raw === null ? okRes(null) : errRes("expected null");
    case "number":
      return typeof raw === "number" && Number.isFinite(raw) ? okRes(normZero(raw)) : errRes("expected finite number");
    case "literal":
      return raw === ast.value ? okRes(ast.value) : errRes(`expected literal ${JSON.stringify(ast.value)}`);
    case "intRange":
      return isInIntRange(raw, ast.min, ast.max) ? okRes(normZero(raw)) : errRes(`failed ${ast.name} invariant`);
    case "array": {
      if (!Array.isArray(raw)) return errRes("expected array");
      return withActive(active, raw, () => {
        const out: unknown[] = [];
        for (let i = 0; i < raw.length; i += 1) {
          const res = execDecoder(ast.elem, hasOwn(raw, i) ? raw[i] : undefined, active);
          if (!res.ok) return errRes(`[${i}]: ${res.error}`);
          out.push(res.value);
        }
        return okRes(Object.freeze(out));
      });
    }
    case "object": {
      if (typeof raw !== "object" || raw === null || Array.isArray(raw)) return errRes("expected plain object");
      return withActive(active, raw, () => {
        const rec = raw as Record<string, unknown>;
        const out: Record<string, unknown> = {};
        for (const [key, fieldDec] of ast.fields) {
          const res = execDecoder(fieldDec, hasOwn(rec, key) ? rec[key] : undefined, active);
          if (!res.ok) return errRes(`.${key}: ${res.error}`);
          defineFrozenProp(out, key, res.value);
        }
        return okRes(Object.freeze(out));
      });
    }
    case "union": {
      for (const branch of ast.branches) {
        const res = execDecoder(branch, raw, active);
        if (res.ok) return res;
      }
      return errRes("no union decoder branch matched");
    }
    case "sealed": {
      const baseRes = execDecoder(ast.base, raw, active);
      if (!baseRes.ok) return baseRes;
      const pred = sealedPredVault.get(ast.brand);
      if (pred !== undefined) {
        return pred(baseRes.value) ? okRes(baseRes.value) : errRes(`failed ${ast.brand.name} invariant`);
      }
      const rangeAst = schemaVault.get(ast.brand as unknown as Decoder<unknown>);
      if (rangeAst?.tag === "intRange") return execSchema(rangeAst, baseRes.value, active);
      const sealed = ast.brand.trySeal(baseRes.value);
      return sealed === undefined ? errRes(`failed ${ast.brand.name} invariant`) : okRes(cloneAndFreeze(sealed, active));
    }
  }
}

function execDecoder<T>(decoder: Decoder<T>, raw: unknown, active = new WeakSet<object>()): Result<T, string> {
  const ast = schemaVault.get(decoder as Decoder<unknown>);
  return ast ? (execSchema(ast, raw, active) as Result<T, string>) : errRes("invalid decoder token");
}

function makeIntRange<const Name extends string, const Min extends number, const Max extends number>(
  name: Name,
  min: Min,
  max: Max,
): IntRangeBrand<Name, Min, Max> {
  if (!Number.isSafeInteger(min) || !Number.isSafeInteger(max) || min > max) {
    throw new RangeError(`Invalid IntRange(${name}, ${min}, ${max})`);
  }
  const lo = normZero(min) as Min;
  const hi = normZero(max) as Max;
  const trySeal = (value: number): IntRangeValue<Name, Min, Max> | undefined =>
    isInIntRange(value, lo, hi) ? (normZero(value) as IntRangeValue<Name, Min, Max>) : undefined;
  const brand = Object.freeze({ name, min: lo, max: hi, trySeal }) as unknown as IntRangeBrand<Name, Min, Max>;
  schemaVault.set(brand, Object.freeze({ tag: "intRange", name, min: lo, max: hi }));
  return brand;
}

function sealIntRange<Name extends string, Min extends number, Max extends number>(
  brand: IntRangeBrand<Name, Min, Max>,
  value: number,
): IntRangeValue<Name, Min, Max> {
  const ast = schemaVault.get(brand as Decoder<unknown>);
  if (ast?.tag !== "intRange" || !isInIntRange(value, ast.min, ast.max)) {
    throw new RangeError(`IntRange.seal(${ast?.tag === "intRange" ? ast.name : "invalid"}) violation: ${String(value)}`);
  }
  return normZero(value) as IntRangeValue<Name, Min, Max>;
}

export const IntRange: typeof makeIntRange & { readonly seal: typeof sealIntRange } =
  Object.assign(makeIntRange, { seal: sealIntRange });

export const Decode = Object.freeze({
  string: wrapSchema<string>({ tag: "string" }),
  number: wrapSchema<number>({ tag: "number" }),
  boolean: wrapSchema<boolean>({ tag: "boolean" }),
  undefined: wrapSchema<undefined>({ tag: "undefined" }),
  null: wrapSchema<null>({ tag: "null" }),
  literal: <const V extends string | number | boolean>(expected: V): Decoder<V> =>
    wrapSchema<V>({ tag: "literal", value: typeof expected === "number" ? normZero(expected) : expected }),
  array: <T>(elem: Decoder<T>): Decoder<readonly T[]> =>
    wrapSchema<readonly T[]>({ tag: "array", elem: elem as Decoder<unknown> }),
  object: <const Shape extends Record<string, Decoder<unknown>>>(
    shape: Shape,
  ): Decoder<{ readonly [K in keyof Shape]: Shape[K] extends Decoder<infer V> ? V : never }> =>
    wrapSchema({
      tag: "object",
      fields: Object.freeze(Object.entries(shape).map(([k, v]) => Object.freeze([k, v] as const))),
    }),
  union: <const Ds extends readonly [Decoder<unknown>, ...Decoder<unknown>[]]>(
    ...decoders: Ds
  ): Decoder<Ds[number] extends Decoder<infer V> ? V : never> =>
    wrapSchema({ tag: "union", branches: Object.freeze([...decoders]) as unknown as readonly [Decoder<unknown>, ...Decoder<unknown>[]] }),
  sealed: <In, Out>(
    brand:
      | SealedBrand<string, In> & { readonly trySeal: (value: In) => Out | undefined }
      | IntRangeBrand<string, number, number> & { readonly trySeal: (value: In) => Out | undefined }
      | { readonly name: string; readonly trySeal: (value: In) => Out | undefined },
    base: Decoder<In>,
  ): Decoder<Out> => {
    const safeBrand = Object.isFrozen(brand) ? brand : Object.freeze({ name: brand.name, trySeal: brand.trySeal });
    return wrapSchema<Out>({
      tag: "sealed",
      brand: safeBrand as { readonly name: string; readonly trySeal: (value: unknown) => unknown },
      base: base as Decoder<unknown>,
    });
  },
  parseJson: <T>(decoder: Decoder<T>, input: string): Result<T, string> =>
    tryDecode(() => execDecoder(decoder, JSON.parse(input))),
});

function tryDecode<T>(fn: () => Result<T, string>): Result<T, string> {
  try {
    return fn();
  } catch (err: unknown) {
    return errRes(normalizeError(err).message);
  }
}

/** Outer-`.ts`-only decoder runner (forbidden inside `*.sound.ts`). */
export function runDecoder<T>(decoder: Decoder<T>, raw: unknown): Result<T, string> {
  return tryDecode(() => execDecoder(decoder, raw));
}

// --- 3. Sealed 5-Primitive Effect<out Ok, out Err> AST (WeakMap-Hidden) + Interpreter ---

export type ExitCase<Ok, Err> =
  | { readonly kind: "ok"; readonly value: Ok }
  | { readonly kind: "err"; readonly error: Err }
  | { readonly kind: "cancelled" };

type EffectAst =
  | { readonly tag: "pure"; readonly result: Result<unknown, unknown> }
  | {
      readonly tag: "external";
      readonly name: string;
      readonly runRaw: (signal: AbortSignal) => unknown | Promise<unknown>;
      readonly decode: Decoder<unknown>;
      readonly onError: (err: { readonly message: string }) => unknown;
    }
  | {
      readonly tag: "fold";
      readonly eff: Effect<unknown, unknown>;
      readonly onOk: (value: unknown) => Effect<unknown, unknown>;
      readonly onErr: (error: unknown) => Effect<unknown, unknown>;
    }
  | { readonly tag: "all"; readonly effs: readonly Effect<unknown, unknown>[] }
  | { readonly tag: "race"; readonly effs: readonly [Effect<unknown, unknown>, ...Effect<unknown, unknown>[]] }
  | {
      readonly tag: "bracket";
      readonly acquire: Effect<unknown, unknown>;
      readonly use: (resource: unknown) => Effect<unknown, unknown>;
      readonly release: (resource: unknown, exit: ExitCase<unknown, unknown>) => Effect<void, unknown>;
    }
  | { readonly tag: "gen"; readonly body: () => Generator<Effect<unknown, unknown>, unknown, unknown> };

export interface Effect<out Ok, out Err> {
  readonly [EFFECT_TAG]: readonly [Ok, Err];
  [Symbol.iterator](): Generator<Effect<unknown, Err>, Ok, unknown>;
}

const effectVault = new WeakMap<Effect<unknown, unknown>, EffectAst>();

function wrapEffect<Ok, Err>(ast: EffectAst): Effect<Ok, Err> {
  const token = Object.freeze({
    *[Symbol.iterator](): Generator<Effect<unknown, Err>, Ok, unknown> {
      return (yield token as unknown as Effect<unknown, Err>) as Ok;
    },
  }) as unknown as Effect<Ok, Err>;
  effectVault.set(token as Effect<unknown, unknown>, Object.freeze(ast));
  return token;
}

/** Outer-`.ts`-only test/debug helper to inspect the 5-primitive tag (forbidden inside `*.sound.ts`). */
export function inspectEffectTag(eff: Effect<unknown, unknown>): EffectAst["tag"] | undefined {
  return effectVault.get(eff)?.tag;
}

async function withChildScope<T>(parent: AbortSignal, fn: (ctrl: AbortController) => Promise<T>): Promise<T> {
  const ctrl = new AbortController();
  if (parent.aborted) {
    ctrl.abort(parent.reason);
    return fn(ctrl);
  }
  const onAbort = (): void => ctrl.abort(parent.reason);
  parent.addEventListener("abort", onAbort, { once: true });
  try {
    return await fn(ctrl);
  } finally {
    parent.removeEventListener("abort", onAbort);
  }
}

async function interpretEffect(eff: Effect<unknown, unknown>, signal: AbortSignal): Promise<ExitCase<unknown, unknown>> {
  const ast = effectVault.get(eff);
  if (!ast) throw new TypeError("Invalid Effect token");
  switch (ast.tag) {
    case "pure":
      if (signal.aborted) return { kind: "cancelled" };
      return ast.result.ok ? { kind: "ok", value: ast.result.value } : { kind: "err", error: ast.result.error };

    case "external": {
      if (signal.aborted) return { kind: "cancelled" };
      try {
        const raw = await Promise.resolve(ast.runRaw(signal));
        const decoded = execDecoder(ast.decode, raw);
        return decoded.ok
          ? { kind: "ok", value: decoded.value }
          : { kind: "err", error: ast.onError({ message: `decode failed in ${ast.name}: ${decoded.error}` }) };
      } catch (err: unknown) {
        return signal.aborted ? { kind: "cancelled" } : { kind: "err", error: ast.onError(normalizeError(err)) };
      }
    }

    case "fold": {
      const inner = await interpretEffect(ast.eff, signal);
      if (inner.kind === "cancelled" || signal.aborted) return { kind: "cancelled" };
      return interpretEffect(inner.kind === "ok" ? ast.onOk(inner.value) : ast.onErr(inner.error), signal);
    }

    case "all": {
      if (signal.aborted) return { kind: "cancelled" };
      return withChildScope(signal, async (groupCtrl) => {
        const settled = await Promise.allSettled(
          ast.effs.map(async (child) => {
            try {
              const out = await interpretEffect(child, groupCtrl.signal);
              if (out.kind === "err" && !groupCtrl.signal.aborted) groupCtrl.abort();
              return out;
            } catch (err: unknown) {
              if (!groupCtrl.signal.aborted) groupCtrl.abort();
              throw err;
            }
          }),
        );
        const firstRej = settled.find((s): s is PromiseRejectedResult => s.status === "rejected");
        if (firstRej !== undefined) throw firstRej.reason;
        const outcomes = settled.map((s) => (s as PromiseFulfilledResult<ExitCase<unknown, unknown>>).value);
        const firstErr = outcomes.find((o) => o.kind === "err");
        if (firstErr !== undefined) return firstErr;
        if (signal.aborted) return { kind: "cancelled" };
        const values: unknown[] = [];
        for (const out of outcomes) {
          if (out.kind !== "ok") return out;
          values.push(out.value);
        }
        return { kind: "ok", value: Object.freeze(values) };
      });
    }

    case "race": {
      if (signal.aborted) return { kind: "cancelled" };
      return withChildScope(signal, async (raceCtrl) => {
        let winner: ExitCase<unknown, unknown> | undefined;
        const settled = await Promise.allSettled(
          ast.effs.map(async (child) => {
            try {
              const out = await interpretEffect(child, raceCtrl.signal);
              if (winner === undefined && out.kind !== "cancelled" && !raceCtrl.signal.aborted) {
                winner = out;
                raceCtrl.abort();
              }
            } catch (err: unknown) {
              if (!raceCtrl.signal.aborted) raceCtrl.abort();
              throw err;
            }
          }),
        );
        const firstRej = settled.find((s): s is PromiseRejectedResult => s.status === "rejected");
        if (firstRej !== undefined) throw firstRej.reason;
        return winner ?? { kind: "cancelled" };
      });
    }

    case "bracket": {
      const acqOut = await interpretEffect(ast.acquire, signal);
      if (acqOut.kind !== "ok") return acqOut;
      let useOut: ExitCase<unknown, unknown> = { kind: "cancelled" };
      let syncUseError: { readonly thrown: unknown } | undefined;
      if (!signal.aborted) {
        try {
          useOut = await interpretEffect(ast.use(acqOut.value), signal);
        } catch (err: unknown) {
          syncUseError = { thrown: err };
          useOut = { kind: "err", error: err };
        }
      }
      const relOut = await interpretEffect(ast.release(acqOut.value, useOut), new AbortController().signal);
      if (syncUseError !== undefined) throw syncUseError.thrown;
      if (useOut.kind === "err") return useOut;
      if (relOut.kind === "err") return relOut;
      return signal.aborted ? { kind: "cancelled" } : useOut;
    }

    case "gen": {
      if (signal.aborted) return { kind: "cancelled" };
      const iter = ast.body();
      let step = iter.next();
      while (!step.done) {
        if (signal.aborted) return { kind: "cancelled" };
        const out = await interpretEffect(step.value, signal);
        if (out.kind !== "ok") return out;
        step = iter.next(out.value);
      }
      return { kind: "ok", value: step.value };
    }
  }
}

export interface ExternalConfig<Name extends string, Args extends readonly unknown[], Ok, Err> {
  readonly name: Name;
  readonly fn: (signal: AbortSignal, ...args: Args) => Ok | Promise<Ok>;
  readonly decode: Decoder<Ok>;
  readonly onError: (err: { readonly message: string }) => Err;
}

export function external<const Name extends string, const Args extends readonly unknown[], Ok, Err>(
  config: ExternalConfig<Name, Args, Ok, Err>,
): (...args: Args) => Effect<Ok, Err> {
  return (...args: Args): Effect<Ok, Err> =>
    wrapEffect({
      tag: "external",
      name: config.name,
      runRaw: (signal) => config.fn(signal, ...args),
      decode: config.decode as Decoder<unknown>,
      onError: config.onError,
    });
}

type EffectErrOf<E> = E extends Effect<unknown, infer Err> ? Err : never;

export const Effect = Object.freeze({
  pure: <Ok, Err = never>(result: Result<Ok, Err>): Effect<Ok, Err> =>
    wrapEffect({
      tag: "pure",
      result: Object.freeze(result.ok ? { ok: true, value: result.value } : { ok: false, error: result.error }),
    }),
  ok: <Ok>(value: Ok): Effect<Ok, never> => wrapEffect({ tag: "pure", result: Object.freeze({ ok: true, value }) }),
  err: <const Err>(error: Err): Effect<never, Err> => wrapEffect({ tag: "pure", result: Object.freeze({ ok: false, error }) }),
  fold: <Ok1, Err1, Ok2, Err2>(
    eff: Effect<Ok1, Err1>,
    onOk: (value: Ok1) => Effect<Ok2, Err2>,
    onErr: (error: Err1) => Effect<Ok2, Err2>,
  ): Effect<Ok2, Err2> =>
    wrapEffect({
      tag: "fold",
      eff: eff as Effect<unknown, unknown>,
      onOk: onOk as (v: unknown) => Effect<Ok2, Err2>,
      onErr: onErr as (e: unknown) => Effect<Ok2, Err2>,
    }),
  all: <Ok, Err>(effects: readonly Effect<Ok, Err>[]): Effect<readonly Ok[], Err> =>
    wrapEffect({ tag: "all", effs: Object.freeze([...effects]) as readonly Effect<unknown, Err>[] }),
  race: <Ok, Err>(effects: readonly [Effect<Ok, Err>, ...Effect<Ok, Err>[]]): Effect<Ok, Err> =>
    wrapEffect({
      tag: "race",
      effs: Object.freeze([...effects]) as unknown as readonly [Effect<unknown, unknown>, ...Effect<unknown, unknown>[]],
    }),
  bracket: <Res, Ok, Err>(
    acquire: Effect<Res, Err>,
    use: (resource: Res) => Effect<Ok, Err>,
    release: (resource: Res, exit: ExitCase<Ok, Err>) => Effect<void, Err>,
  ): Effect<Ok, Err> =>
    wrapEffect({
      tag: "bracket",
      acquire: acquire as Effect<unknown, Err>,
      use: use as (r: unknown) => Effect<Ok, Err>,
      release: release as (r: unknown, e: ExitCase<unknown, unknown>) => Effect<void, unknown>,
    }),
  gen: <Eff extends Effect<unknown, unknown>, A>(body: () => Generator<Eff, A, unknown>): Effect<A, EffectErrOf<Eff>> =>
    wrapEffect({ tag: "gen", body }),
});

export async function runEffectWithSignal<Ok, Err>(eff: Effect<Ok, Err>, signal: AbortSignal): Promise<ExitCase<Ok, Err>> {
  return (await interpretEffect(eff, signal)) as ExitCase<Ok, Err>;
}

export async function runEffect<Ok, Err>(eff: Effect<Ok, Err>): Promise<Result<Ok, Err>> {
  const out = await runEffectWithSignal(eff, new AbortController().signal);
  if (out.kind === "ok") return { ok: true, value: out.value };
  if (out.kind === "err") return { ok: false, error: out.error };
  throw new Error("Unreachable: top-level Effect returned cancelled without root abort");
}

// --- 4. Core Pure Primitives ---

export function law<Fn extends (...args: never[]) => boolean>(fn: Fn): Fn {
  return fn;
}

export function repeat<State>(count: number, init: State, step: (state: State, index: number) => State): State {
  const n = Number.isSafeInteger(count) && count > 0 ? count : 0;
  let acc = init;
  for (let i = 0; i < n; i += 1) acc = step(acc, i);
  return acc;
}

function deepEqualInner(a: unknown, b: unknown, activeA: WeakSet<object>): boolean {
  if (a === b) return true;
  if (typeof a === "number" && typeof b === "number") return Number.isNaN(a) && Number.isNaN(b);
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return false;
  if (activeA.has(a)) return false;
  activeA.add(a);
  try {
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
      for (let i = 0; i < a.length; i += 1) {
        const av = hasOwn(a, i) ? a[i] : undefined;
        const bv = hasOwn(b, i) ? b[i] : undefined;
        if (!deepEqualInner(av, bv, activeA)) return false;
      }
      return true;
    }
    const keysA = Object.keys(a);
    return (
      keysA.length === Object.keys(b).length &&
      keysA.every(
        (k) => hasOwn(b, k) && deepEqualInner((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k], activeA),
      )
    );
  } finally {
    activeA.delete(a);
  }
}

export const Arr = Object.freeze({
  concat: <T>(xs: readonly T[], ys: readonly T[]): readonly T[] => Object.freeze([...xs, ...ys]),
  flatMap: <T, U>(xs: readonly T[], fn: (value: T, index: number) => readonly U[]): readonly U[] => {
    const out: U[] = [];
    for (let i = 0; i < xs.length; i += 1) out.push(...fn(xs[i]!, i));
    return Object.freeze(out);
  },
  flat: <T>(xss: readonly (readonly T[])[]): readonly T[] => {
    const out: T[] = [];
    for (let i = 0; i < xss.length; i += 1) out.push(...xss[i]!);
    return Object.freeze(out);
  },
});

export function deepEqual(a: unknown, b: unknown): boolean {
  return deepEqualInner(a, b, new WeakSet<object>());
}
