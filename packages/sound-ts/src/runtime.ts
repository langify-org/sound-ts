// SoundTS Minimal V8 Runtime Core (zero dependencies, Node.js 26 erasableSyntaxOnly compatible)
// Both `Decoder<out T>` and `Effect<out Ok, out Err>` store their internals in module-private
// WeakMaps so `*.sound.ts` code can NEVER inspect `ast`, invoke `runRaw`, or break parametricity.

declare const SEALED_BRAND: unique symbol;
declare const RANGE_META: unique symbol;
declare const EXTERNAL_STAMP: unique symbol;
declare const DECODER_TAG: unique symbol;
declare const EFFECT_TAG: unique symbol;

// Nominal private marker prevents `{ ...sealedObj }` spread forgery on object types.
// `declare class` emits zero JS so it satisfies `erasableSyntaxOnly`.
declare class SealedNominalMarker {
  private readonly __soundts_nominal: never;
}

type BrandMap<Name extends string> = {
  readonly [SEALED_BRAND]: { readonly [K in Name]: true };
};

// Non-distributive `[Extract<T, object>] extends [never]` ensures unions like `{ readonly a: number } | undefined`
// retain `SealedNominalMarker` and cannot be forged via object spread.
export type SealedValue<Name extends string, T> = T &
  ([Extract<T, object>] extends [never] ? unknown : SealedNominalMarker) &
  BrandMap<Name>;

export type IntRangeValue<
  Name extends string,
  Min extends number,
  Max extends number,
> = number &
  BrandMap<Name> & {
    readonly [RANGE_META]: readonly [Min, Max];
  };

export type External<Name extends string, Fn> = {
  readonly [EXTERNAL_STAMP]: readonly [Name, Fn];
};

export interface SealedBrand<Name extends string, T> {
  readonly name: Name;
  readonly predicate: (value: T) => boolean;
  readonly trySeal: (value: T) => SealedValue<Name, T> | undefined;
}

export interface OpaqueSealer<Name extends string> {
  readonly name: Name;
  readonly seal: <T>(value: T) => SealedValue<Name, T>;
}

export interface IntRangeBrand<
  Name extends string,
  Min extends number,
  Max extends number,
> {
  readonly name: Name;
  readonly min: Min;
  readonly max: Max;
  readonly trySeal: (value: number) => IntRangeValue<Name, Min, Max> | undefined;
  readonly seal: (value: number) => IntRangeValue<Name, Min, Max>;
}

export type Infer<S> =
  S extends IntRangeBrand<infer Name, infer Min, infer Max>
    ? IntRangeValue<Name, Min, Max>
    : S extends SealedBrand<infer Name, infer T>
      ? SealedValue<Name, T>
      : never;

// --- Unified Deep-Clone & Freeze Helper (Supports Valid DAGs, Blocks True Cycles & Prototype Pollution) ---

function cloneAndFreeze(
  value: unknown,
  preserveFunctions: boolean,
  active = new WeakSet<object>(),
): unknown {
  if (
    value === null ||
    value === undefined ||
    typeof value === "boolean" ||
    typeof value === "string" ||
    typeof value === "bigint"
  ) {
    return value;
  }
  if (typeof value === "number") return Object.is(value, -0) ? 0 : value;
  if (typeof value === "function") return preserveFunctions ? value : undefined;
  if (typeof value !== "object") return undefined;
  if (active.has(value)) {
    throw new TypeError("Cyclic object cannot cross SoundTS boundary");
  }
  active.add(value);
  try {
    if (Array.isArray(value)) {
      return Object.freeze(value.map((el) => cloneAndFreeze(el, preserveFunctions, active)));
    }
    const out: Record<string, unknown> = {};
    for (const key of Object.keys(value)) {
      if (key === "__proto__") continue;
      Object.defineProperty(out, key, {
        value: cloneAndFreeze((value as Record<string, unknown>)[key], preserveFunctions, active),
        enumerable: true,
        writable: false,
        configurable: false,
      });
    }
    return Object.freeze(out);
  } finally {
    // Delete on exit so valid shared-reference DAGs (`{ a: x, b: x }`) succeed!
    active.delete(value);
  }
}

// --- 1. Sealed (3 capability-separated patterns) ---

function makeTryOnlySealed<const Name extends string, T>(
  name: Name,
  predicate: (value: T) => boolean,
): SealedBrand<Name, T> {
  return Object.freeze({
    name,
    predicate,
    trySeal(value: T): SealedValue<Name, T> | undefined {
      const frozen = cloneAndFreeze(value, true) as T;
      return predicate(frozen) ? (frozen as SealedValue<Name, T>) : undefined;
    },
  });
}

function makeOpaqueSealed<const Name extends string>(name: Name): OpaqueSealer<Name> {
  return Object.freeze({
    name,
    seal<T>(value: T): SealedValue<Name, T> {
      return cloneAndFreeze(value, true) as SealedValue<Name, T>;
    },
  });
}

function makeWithSeal<const Name extends string, T>(
  name: Name,
  predicate: (value: T) => boolean,
): { readonly brand: SealedBrand<Name, T>; readonly seal: (value: T) => SealedValue<Name, T> } {
  const brand = makeTryOnlySealed(name, predicate);
  return Object.freeze({
    brand,
    seal(value: T): SealedValue<Name, T> {
      return cloneAndFreeze(value, true) as SealedValue<Name, T>;
    },
  });
}

export const Sealed: typeof makeTryOnlySealed & {
  readonly opaque: typeof makeOpaqueSealed;
  readonly withSeal: typeof makeWithSeal;
} = Object.assign(makeTryOnlySealed, {
  opaque: makeOpaqueSealed,
  withSeal: makeWithSeal,
});

// --- 2. IntRange ---

const MAX_SAFE_INT = 9007199254740991;
const MIN_SAFE_INT = -9007199254740991;

export function IntRange<
  const Name extends string,
  const Min extends number,
  const Max extends number,
>(name: Name, min: Min, max: Max): IntRangeBrand<Name, Min, Max> {
  if (
    !Number.isSafeInteger(min) ||
    !Number.isSafeInteger(max) ||
    min < MIN_SAFE_INT ||
    max > MAX_SAFE_INT ||
    min > max
  ) {
    throw new RangeError(`Invalid IntRange(${name}, ${min}, ${max})`);
  }
  return Object.freeze({
    name,
    min,
    max,
    trySeal(value: number): IntRangeValue<Name, Min, Max> | undefined {
      if (Number.isSafeInteger(value) && value >= min && value <= max) {
        return (value === 0 ? 0 : value) as IntRangeValue<Name, Min, Max>;
      }
      return undefined;
    },
    seal(value: number): IntRangeValue<Name, Min, Max> {
      if (!Number.isSafeInteger(value) || value < min || value > max) {
        throw new RangeError(
          `IntRange.seal(${name}) violation: ${String(value)} not in [${min}, ${max}]`,
        );
      }
      return (value === 0 ? 0 : value) as IntRangeValue<Name, Min, Max>;
    },
  });
}

// --- 3. Result & Parametricity-Safe Opaque Decoder<out T> ---

export type Result<Ok, Err> =
  | { readonly ok: true; readonly value: Ok }
  | { readonly ok: false; readonly error: Err };

export interface Decoder<out T> {
  readonly [DECODER_TAG]: T;
}

type DecoderFn = (raw: unknown) => Result<unknown, string>;
const decoderRegistry = new WeakMap<Decoder<unknown>, DecoderFn>();

function makeDecoder<T>(fn: (raw: unknown) => Result<T, string>): Decoder<T> {
  const token = Object.freeze({}) as Decoder<T>;
  decoderRegistry.set(token, fn as DecoderFn);
  return token;
}

function execDecoder<T>(decoder: Decoder<T>, raw: unknown): Result<T, string> {
  const fn = decoderRegistry.get(decoder as Decoder<unknown>);
  if (!fn) return { ok: false, error: "invalid decoder token" };
  return fn(raw) as Result<T, string>;
}

export const Decode = Object.freeze({
  string: makeDecoder<string>((raw) =>
    typeof raw === "string" ? { ok: true, value: raw } : { ok: false, error: "expected string" },
  ),
  number: makeDecoder<number>((raw) =>
    typeof raw === "number" && Number.isFinite(raw)
      ? { ok: true, value: Object.is(raw, -0) ? 0 : raw }
      : { ok: false, error: "expected finite number" },
  ),
  boolean: makeDecoder<boolean>((raw) =>
    typeof raw === "boolean" ? { ok: true, value: raw } : { ok: false, error: "expected boolean" },
  ),
  undefined: makeDecoder<undefined>((raw) =>
    raw === undefined ? { ok: true, value: undefined } : { ok: false, error: "expected undefined" },
  ),
  null: makeDecoder<null>((raw) =>
    raw === null ? { ok: true, value: null } : { ok: false, error: "expected null" },
  ),
  literal<const V extends string | number | boolean>(expected: V): Decoder<V> {
    return makeDecoder<V>((raw) =>
      raw === expected
        ? { ok: true, value: expected }
        : { ok: false, error: `expected literal ${JSON.stringify(expected)}` },
    );
  },
  array<T>(elem: Decoder<T>): Decoder<readonly T[]> {
    return makeDecoder<readonly T[]>((raw) => {
      if (!Array.isArray(raw)) return { ok: false, error: "expected array" };
      const out: T[] = [];
      for (let i = 0; i < raw.length; i += 1) {
        const res = execDecoder(elem, raw[i]);
        if (!res.ok) return { ok: false, error: `[${i}]: ${res.error}` };
        out.push(res.value);
      }
      return { ok: true, value: Object.freeze(out) };
    });
  },
  object<const Shape extends Record<string, Decoder<unknown>>>(
    shape: Shape,
  ): Decoder<{ readonly [K in keyof Shape]: Shape[K] extends Decoder<infer V> ? V : never }> {
    const entries = Object.entries(shape);
    return makeDecoder((raw) => {
      if (typeof raw !== "object" || raw === null || Array.isArray(raw)) {
        return { ok: false, error: "expected plain object" };
      }
      const rec = raw as Record<string, unknown>;
      const out: Record<string, unknown> = {};
      for (const [key, fieldDec] of entries) {
        const res = execDecoder(fieldDec, Object.prototype.hasOwnProperty.call(rec, key) ? rec[key] : undefined);
        if (!res.ok) return { ok: false, error: `.${key}: ${res.error}` };
        Object.defineProperty(out, key, {
          value: res.value,
          enumerable: true,
          writable: false,
          configurable: false,
        });
      }
      return {
        ok: true,
        value: Object.freeze(out) as { readonly [K in keyof Shape]: Shape[K] extends Decoder<infer V> ? V : never },
      };
    });
  },
  union<const Ds extends readonly [Decoder<unknown>, ...Decoder<unknown>[]]>(
    ...decoders: Ds
  ): Decoder<Ds[number] extends Decoder<infer V> ? V : never> {
    return makeDecoder((raw) => {
      for (const d of decoders) {
        const res = execDecoder(d, raw);
        if (res.ok) return res as Result<Ds[number] extends Decoder<infer V> ? V : never, string>;
      }
      return { ok: false, error: "no union decoder branch matched" };
    });
  },
  sealed<In, Out>(
    brand: { readonly name: string; readonly trySeal: (value: In) => Out | undefined },
    base: Decoder<In>,
  ): Decoder<Out> {
    return makeDecoder<Out>((raw) => {
      const baseRes = execDecoder(base, raw);
      if (!baseRes.ok) return baseRes;
      const sealed = brand.trySeal(baseRes.value);
      if (sealed === undefined) {
        return { ok: false, error: `failed ${brand.name} invariant` };
      }
      return { ok: true, value: sealed };
    });
  },
  parseJson<T>(decoder: Decoder<T>, input: string): Result<T, string> {
    try {
      const parsed: unknown = JSON.parse(input);
      const clean = cloneAndFreeze(parsed, false);
      return execDecoder(decoder, clean);
    } catch (err: unknown) {
      return { ok: false, error: normalizeError(err).message };
    }
  },
});

/** Outer-`.ts`-only decoder runner (forbidden inside `*.sound.ts`). */
export function runDecoder<T>(decoder: Decoder<T>, raw: unknown): Result<T, string> {
  try {
    const clean = cloneAndFreeze(raw, false);
    return execDecoder(decoder, clean);
  } catch (err: unknown) {
    return { ok: false, error: normalizeError(err).message };
  }
}

// --- 4. Sealed 5-Primitive Effect<out Ok, out Err> AST (WeakMap-Hidden) + Single Interpreter ---

export type ExitCase<Ok, Err> =
  | { readonly kind: "ok"; readonly value: Ok }
  | { readonly kind: "err"; readonly error: Err }
  | { readonly kind: "cancelled" };

type InternalOutcome<Ok, Err> = ExitCase<Ok, Err>;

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

// Opaque `Effect` token: internals live strictly inside `effectRegistry` (WeakMap),
// so `*.sound.ts` can NEVER access `.ast`, `.body()`, or `.runRaw()`!
export interface Effect<out Ok, out Err> {
  readonly [EFFECT_TAG]: readonly [Ok, Err];
  [Symbol.iterator](): Generator<Effect<unknown, Err>, Ok, unknown>;
}

const effectRegistry = new WeakMap<Effect<unknown, unknown>, EffectAst>();

function wrapEffect<Ok, Err>(ast: EffectAst): Effect<Ok, Err> {
  const token = Object.freeze({
    *[Symbol.iterator](): Generator<Effect<unknown, Err>, Ok, unknown> {
      return (yield token as unknown as Effect<unknown, Err>) as Ok;
    },
  }) as unknown as Effect<Ok, Err>;
  effectRegistry.set(token as Effect<unknown, unknown>, Object.freeze(ast));
  return token;
}

/** Outer-`.ts`-only test/debug helper to inspect the 5-primitive tag (forbidden inside `*.sound.ts`). */
export function inspectEffectTag(eff: Effect<unknown, unknown>): EffectAst["tag"] | undefined {
  return effectRegistry.get(eff)?.tag;
}

function normalizeError(err: unknown): { readonly message: string } {
  try {
    if (err instanceof Error && typeof err.message === "string") return { message: err.message };
    if (typeof err === "string") return { message: err };
    if (typeof err === "object" && err !== null) {
      const m = (err as Record<string, unknown>)["message"];
      if (typeof m === "string") return { message: m };
    }
    return { message: String(err) };
  } catch {
    return { message: "non-stringifiable error" };
  }
}

function linkParentAbort(parent: AbortSignal, child: AbortController): () => void {
  if (parent.aborted) {
    child.abort(parent.reason);
    return () => {};
  }
  const onAbort = (): void => child.abort(parent.reason);
  parent.addEventListener("abort", onAbort, { once: true });
  return () => parent.removeEventListener("abort", onAbort);
}

/** Single interpreter for the 5-primitive Effect AST (exact match with formal/SoundTs/Effect.lean). */
async function interpretEffect(
  eff: Effect<unknown, unknown>,
  signal: AbortSignal,
): Promise<InternalOutcome<unknown, unknown>> {
  const ast = effectRegistry.get(eff);
  if (!ast) throw new TypeError("Invalid Effect token");
  switch (ast.tag) {
    case "pure":
      if (signal.aborted) return { kind: "cancelled" };
      return ast.result.ok
        ? { kind: "ok", value: ast.result.value }
        : { kind: "err", error: ast.result.error };

    case "external": {
      if (signal.aborted) return { kind: "cancelled" };
      try {
        const raw = await Promise.resolve(ast.runRaw(signal));
        if (signal.aborted) return { kind: "cancelled" };
        const clean = cloneAndFreeze(raw, false);
        const decoded = execDecoder(ast.decode, clean);
        if (!decoded.ok) {
          return {
            kind: "err",
            error: ast.onError({ message: `decode failed in ${ast.name}: ${decoded.error}` }),
          };
        }
        return { kind: "ok", value: decoded.value };
      } catch (err: unknown) {
        if (signal.aborted) return { kind: "cancelled" };
        return { kind: "err", error: ast.onError(normalizeError(err)) };
      }
    }

    case "fold": {
      const inner = await interpretEffect(ast.eff, signal);
      if (inner.kind === "cancelled") return inner;
      const nextEff = inner.kind === "ok" ? ast.onOk(inner.value) : ast.onErr(inner.error);
      return interpretEffect(nextEff, signal);
    }

    case "all": {
      if (signal.aborted) return { kind: "cancelled" };
      const groupCtrl = new AbortController();
      const unlink = linkParentAbort(signal, groupCtrl);
      try {
        const outcomes = await Promise.all(
          ast.effs.map(async (child) => {
            const out = await interpretEffect(child, groupCtrl.signal);
            if (out.kind === "err" && !groupCtrl.signal.aborted) groupCtrl.abort();
            return out;
          }),
        );
        for (const out of outcomes) {
          if (out.kind === "err") return out;
        }
        if (signal.aborted) return { kind: "cancelled" };
        const values: unknown[] = [];
        for (const out of outcomes) {
          if (out.kind !== "ok") return out;
          values.push(out.value);
        }
        return { kind: "ok", value: Object.freeze(values) };
      } finally {
        unlink();
      }
    }

    case "race": {
      if (signal.aborted) return { kind: "cancelled" };
      const raceCtrl = new AbortController();
      const unlink = linkParentAbort(signal, raceCtrl);
      let winner: InternalOutcome<unknown, unknown> | undefined;
      try {
        await Promise.all(
          ast.effs.map(async (child) => {
            const out = await interpretEffect(child, raceCtrl.signal);
            if (winner === undefined && out.kind !== "cancelled") {
              winner = out;
              if (!raceCtrl.signal.aborted) raceCtrl.abort();
            }
          }),
        );
        return winner ?? { kind: "cancelled" };
      } finally {
        unlink();
      }
    }

    case "bracket": {
      const acqOut = await interpretEffect(ast.acquire, signal);
      if (acqOut.kind !== "ok") return acqOut;
      // Match formal/SoundTs/Effect.lean:428-432 + guarantee `release` runs even if `use` throws synchronously!
      let useOut: InternalOutcome<unknown, unknown> = { kind: "cancelled" };
      let syncUseError: { readonly thrown: unknown } | undefined;
      if (!signal.aborted) {
        try {
          useOut = await interpretEffect(ast.use(acqOut.value), signal);
        } catch (err: unknown) {
          syncUseError = { thrown: err };
          useOut = { kind: "err", error: err };
        }
      }
      const releaseScope = new AbortController();
      const relOut = await interpretEffect(ast.release(acqOut.value, useOut), releaseScope.signal);
      if (syncUseError !== undefined) throw syncUseError.thrown;
      if (useOut.kind === "err") return useOut;
      if (relOut.kind === "err") return relOut;
      if (signal.aborted) return { kind: "cancelled" };
      return useOut;
    }

    case "gen": {
      if (signal.aborted) return { kind: "cancelled" };
      const iter = ast.body();
      let step = iter.next();
      while (!step.done) {
        if (signal.aborted) return { kind: "cancelled" };
        const out = await interpretEffect(step.value, signal);
        if (out.kind === "cancelled") return out;
        if (out.kind === "err") return { kind: "err", error: out.error };
        step = iter.next(out.value);
      }
      if (signal.aborted) return { kind: "cancelled" };
      return { kind: "ok", value: step.value };
    }
  }
}

export interface ExternalConfig<
  Name extends string,
  Args extends readonly unknown[],
  Ok,
  Err,
> {
  readonly name: Name;
  readonly fn: (signal: AbortSignal, ...args: Args) => Ok | Promise<Ok>;
  readonly decode: Decoder<Ok>;
  readonly onError: (err: { readonly message: string }) => Err;
}

export function external<
  const Name extends string,
  Args extends readonly unknown[],
  Ok,
  Err,
>(config: ExternalConfig<Name, Args, Ok, Err>): (...args: Args) => Effect<Ok, Err> {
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
  pure<Ok, Err = never>(result: Result<Ok, Err>): Effect<Ok, Err> {
    return wrapEffect({ tag: "pure", result });
  },
  ok<Ok>(value: Ok): Effect<Ok, never> {
    return wrapEffect({ tag: "pure", result: { ok: true, value } });
  },
  err<const Err>(error: Err): Effect<never, Err> {
    return wrapEffect({ tag: "pure", result: { ok: false, error } });
  },
  fold<Ok1, Err1, Ok2, Err2>(
    eff: Effect<Ok1, Err1>,
    onOk: (value: Ok1) => Effect<Ok2, Err2>,
    onErr: (error: Err1) => Effect<Ok2, Err2>,
  ): Effect<Ok2, Err2> {
    return wrapEffect({
      tag: "fold",
      eff: eff as Effect<unknown, unknown>,
      onOk: onOk as (v: unknown) => Effect<Ok2, Err2>,
      onErr: onErr as (e: unknown) => Effect<Ok2, Err2>,
    });
  },
  all<Ok, Err>(effects: readonly Effect<Ok, Err>[]): Effect<readonly Ok[], Err> {
    return wrapEffect({ tag: "all", effs: effects as readonly Effect<unknown, Err>[] });
  },
  race<Ok, Err>(effects: readonly [Effect<Ok, Err>, ...Effect<Ok, Err>[]]): Effect<Ok, Err> {
    return wrapEffect({ tag: "race", effs: effects });
  },
  bracket<Res, Ok, Err>(
    acquire: Effect<Res, Err>,
    use: (resource: Res) => Effect<Ok, Err>,
    release: (resource: Res, exit: ExitCase<Ok, Err>) => Effect<void, Err>,
  ): Effect<Ok, Err> {
    return wrapEffect({
      tag: "bracket",
      acquire: acquire as Effect<unknown, Err>,
      use: use as (r: unknown) => Effect<Ok, Err>,
      release: release as (r: unknown, e: ExitCase<unknown, unknown>) => Effect<void, unknown>,
    });
  },
  gen<Eff extends Effect<unknown, unknown>, A>(
    body: () => Generator<Eff, A, unknown>,
  ): Effect<A, EffectErrOf<Eff>> {
    return wrapEffect({ tag: "gen", body });
  },
});

export async function runEffect<Ok, Err>(eff: Effect<Ok, Err>): Promise<Result<Ok, Err>> {
  const rootCtrl = new AbortController();
  const out = await interpretEffect(eff, rootCtrl.signal);
  if (out.kind === "ok") return { ok: true, value: out.value as Ok };
  if (out.kind === "err") return { ok: false, error: out.error as Err };
  throw new Error("Unreachable: top-level Effect returned cancelled without root abort");
}

export async function runEffectWithSignal<Ok, Err>(
  eff: Effect<Ok, Err>,
  signal: AbortSignal,
): Promise<ExitCase<Ok, Err>> {
  const out = await interpretEffect(eff, signal);
  return out as ExitCase<Ok, Err>;
}

// --- 5. Core Pure Primitives ---

export function law<Fn extends (...args: never[]) => unknown>(fn: Fn): Fn {
  return fn;
}

export function repeat<State>(
  count: number,
  init: State,
  step: (state: State, index: number) => State,
): State {
  const n = Number.isSafeInteger(count) && count > 0 ? count : 0;
  let acc = init;
  for (let i = 0; i < n; i += 1) acc = step(acc, i);
  return acc;
}

export function deepEqual(a: unknown, b: unknown, activeA = new WeakSet<object>()): boolean {
  if (a === b) return true;
  if (typeof a === "number" && typeof b === "number") return Number.isNaN(a) && Number.isNaN(b);
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return false;
  if (activeA.has(a)) return false;
  activeA.add(a);
  try {
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
      return a.every((v, i) => deepEqual(v, b[i], activeA));
    }
    const keysA = Object.keys(a);
    const keysB = Object.keys(b);
    if (keysA.length !== keysB.length) return false;
    return keysA.every(
      (k) =>
        Object.prototype.hasOwnProperty.call(b, k) &&
        deepEqual((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k], activeA),
    );
  } finally {
    activeA.delete(a);
  }
}
