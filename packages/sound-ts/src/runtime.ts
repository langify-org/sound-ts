// SoundTS Minimal V8 Runtime Core (zero dependencies, Node.js 26 erasableSyntaxOnly compatible)
// Semantics of 5-primitive Effect mirror formal/SoundTs/Effect.lean and are differentially tested.

declare const SEALED_BRAND: unique symbol;
declare const RANGE_META: unique symbol;
declare const EXTERNAL_STAMP: unique symbol;

// Nominal private marker prevents `{ ...sealedObj }` spread forgery on object types.
// `declare class` emits zero JS so it satisfies `erasableSyntaxOnly`.
declare class SealedNominalMarker {
  private readonly __soundts_nominal: never;
}

type BrandMap<Name extends string> = {
  readonly [SEALED_BRAND]: { readonly [K in Name]: true };
};

export type SealedValue<Name extends string, T> = T &
  (T extends object ? SealedNominalMarker : unknown) &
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

export interface Sealer<Name extends string, T> {
  readonly name: Name;
  readonly seal: (value: T) => SealedValue<Name, T>;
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
      : S extends Sealer<infer Name, infer T>
        ? SealedValue<Name, T>
        : never;

// --- 1. Sealed (3 capability-separated patterns) ---

function makeTryOnlySealed<const Name extends string, T>(
  name: Name,
  predicate: (value: T) => boolean,
): SealedBrand<Name, T> {
  return Object.freeze({
    name,
    predicate,
    trySeal(value: T): SealedValue<Name, T> | undefined {
      return predicate(value) ? (value as SealedValue<Name, T>) : undefined;
    },
  });
}

function makeOpaqueSealed<T>(): <const Name extends string>(name: Name) => Sealer<Name, T> {
  return <const Name extends string>(name: Name): Sealer<Name, T> =>
    Object.freeze({
      name,
      seal(value: T): SealedValue<Name, T> {
        return value as SealedValue<Name, T>;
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
      return value as SealedValue<Name, T>;
    },
  });
}

export const Sealed: typeof makeTryOnlySealed & {
  readonly opaque: <T>() => <const Name extends string>(name: Name) => Sealer<Name, T>;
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
    // Defense-in-depth runtime guard (statically proved unreachable in *.sound.ts).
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

// --- 3. Result & 5-Primitive Effect<Ok, Err> ---

export type Result<Ok, Err> =
  | { readonly ok: true; readonly value: Ok }
  | { readonly ok: false; readonly error: Err };

export type ExitCase<Ok, Err> =
  | { readonly kind: "ok"; readonly value: Ok }
  | { readonly kind: "err"; readonly error: Err }
  | { readonly kind: "cancelled" };

type InternalOutcome<Ok, Err> =
  | { readonly kind: "ok"; readonly value: Ok }
  | { readonly kind: "err"; readonly error: Err }
  | { readonly kind: "cancelled" };

type EffectRunner<Ok, Err> = (signal: AbortSignal) => Promise<InternalOutcome<Ok, Err>>;

export interface Effect<Ok, Err> {
  readonly _run: EffectRunner<Ok, Err>;
  [Symbol.iterator](): Generator<Effect<unknown, Err>, Ok, unknown>;
}

function makeEffect<Ok, Err>(runner: EffectRunner<Ok, Err>): Effect<Ok, Err> {
  return {
    _run: runner,
    *[Symbol.iterator](): Generator<Effect<unknown, Err>, Ok, unknown> {
      return (yield this as unknown as Effect<unknown, Err>) as Ok;
    },
  };
}

function normalizeError(err: unknown): { readonly message: string } {
  try {
    if (err instanceof Error && typeof err.message === "string") {
      return { message: err.message };
    }
    if (typeof err === "string") {
      return { message: err };
    }
    if (typeof err === "object" && err !== null) {
      const maybeMsg = (err as Record<string, unknown>)["message"];
      if (typeof maybeMsg === "string") {
        return { message: maybeMsg };
      }
    }
    return { message: String(err) };
  } catch {
    return { message: "non-stringifiable error" };
  }
}

// Deep-copy into clean plain data to block hostile Proxies and getters at external boundary.
function sanitizePlain(value: unknown, seen = new WeakSet<object>()): unknown {
  if (
    value === null ||
    value === undefined ||
    typeof value === "boolean" ||
    typeof value === "string" ||
    typeof value === "bigint"
  ) {
    return value;
  }
  if (typeof value === "number") {
    return Object.is(value, -0) ? 0 : value;
  }
  if (typeof value !== "object") {
    return undefined;
  }
  if (seen.has(value)) {
    throw new TypeError("Cyclic object crossed external boundary");
  }
  seen.add(value);
  if (Array.isArray(value)) {
    const out: unknown[] = [];
    for (let i = 0; i < value.length; i += 1) {
      out.push(sanitizePlain(value[i], seen));
    }
    return Object.freeze(out);
  }
  const out: Record<string, unknown> = {};
  for (const key of Object.keys(value)) {
    if (key === "__proto__" || key === "constructor" || key === "prototype") {
      continue;
    }
    out[key] = sanitizePlain((value as Record<string, unknown>)[key], seen);
  }
  return Object.freeze(out);
}

export interface ExternalConfig<
  Name extends string,
  Args extends readonly unknown[],
  Ok,
  Err,
> {
  readonly name: Name;
  readonly fn: (signal: AbortSignal, ...args: Args) => Ok | Promise<Ok>;
  readonly decode: (raw: unknown) => Ok | undefined;
  readonly onError: (err: { readonly message: string }) => Err;
}

export function external<
  const Name extends string,
  Args extends readonly unknown[],
  Ok,
  Err,
>(
  config: ExternalConfig<Name, Args, Ok, Err>,
): (...args: Args) => Effect<Ok, Err> {
  return (...args: Args): Effect<Ok, Err> =>
    makeEffect<Ok, Err>(async (signal: AbortSignal): Promise<InternalOutcome<Ok, Err>> => {
      if (signal.aborted) {
        return { kind: "cancelled" };
      }
      try {
        const raw = await Promise.resolve(config.fn(signal, ...args));
        if (signal.aborted) {
          return { kind: "cancelled" };
        }
        const clean = sanitizePlain(raw);
        const decoded = config.decode(clean);
        if (decoded === undefined) {
          return { kind: "err", error: config.onError({ message: `decode failed in ${config.name}` }) };
        }
        return { kind: "ok", value: decoded };
      } catch (err: unknown) {
        if (signal.aborted) {
          return { kind: "cancelled" };
        }
        return { kind: "err", error: config.onError(normalizeError(err)) };
      }
    });
}

function effectPure<Ok, Err = never>(result: Result<Ok, Err>): Effect<Ok, Err> {
  return makeEffect<Ok, Err>(async (signal) => {
    if (signal.aborted) return { kind: "cancelled" };
    return result.ok
      ? { kind: "ok", value: result.value }
      : { kind: "err", error: result.error };
  });
}

function effectOk<Ok>(value: Ok): Effect<Ok, never> {
  return effectPure({ ok: true, value });
}

function effectErr<const Err>(error: Err): Effect<never, Err> {
  return effectPure({ ok: false, error });
}

function effectFold<Ok1, Err1, Ok2, Err2>(
  eff: Effect<Ok1, Err1>,
  onOk: (value: Ok1) => Effect<Ok2, Err2>,
  onErr: (error: Err1) => Effect<Ok2, Err2>,
): Effect<Ok2, Err2> {
  return makeEffect<Ok2, Err2>(async (signal) => {
    const res = await eff._run(signal);
    if (res.kind === "cancelled") return res;
    if (res.kind === "ok") return onOk(res.value)._run(signal);
    return onErr(res.error)._run(signal);
  });
}

function linkParentAbort(parent: AbortSignal, child: AbortController): () => void {
  if (parent.aborted) {
    child.abort(parent.reason);
    return () => {};
  }
  const onAbort = (): void => {
    child.abort(parent.reason);
  };
  parent.addEventListener("abort", onAbort, { once: true });
  return () => {
    parent.removeEventListener("abort", onAbort);
  };
}

function effectAll<Ok, Err>(effects: readonly Effect<Ok, Err>[]): Effect<readonly Ok[], Err> {
  return makeEffect<readonly Ok[], Err>(async (signal) => {
    if (signal.aborted) return { kind: "cancelled" };
    const groupCtrl = new AbortController();
    const unlink = linkParentAbort(signal, groupCtrl);
    try {
      const outcomes = await Promise.all(
        effects.map(async (eff) => {
          const out = await eff._run(groupCtrl.signal);
          if (out.kind === "err" && !groupCtrl.signal.aborted) {
            groupCtrl.abort();
          }
          return out;
        }),
      );
      // Deterministic resolution matching formal/SoundTs/Effect.lean (`collectAllOutcome`):
      // first error in index order wins over later errors / cancellations.
      for (const out of outcomes) {
        if (out.kind === "err") return out;
      }
      if (signal.aborted) return { kind: "cancelled" };
      const values: Ok[] = [];
      for (const out of outcomes) {
        if (out.kind !== "ok") return out;
        values.push(out.value);
      }
      return { kind: "ok", value: Object.freeze(values) };
    } finally {
      unlink();
    }
  });
}

function effectRace<Ok, Err>(
  effects: readonly [Effect<Ok, Err>, ...Effect<Ok, Err>[]],
): Effect<Ok, Err> {
  return makeEffect<Ok, Err>(async (signal) => {
    if (signal.aborted) return { kind: "cancelled" };
    const raceCtrl = new AbortController();
    const unlink = linkParentAbort(signal, raceCtrl);
    let winner: InternalOutcome<Ok, Err> | undefined;
    try {
      // Wait for ALL losers (including their bracket releases) to finish before returning winner!
      await Promise.all(
        effects.map(async (eff) => {
          const out = await eff._run(raceCtrl.signal);
          if (winner === undefined && out.kind !== "cancelled") {
            winner = out;
            if (!raceCtrl.signal.aborted) {
              raceCtrl.abort();
            }
          }
        }),
      );
      if (winner !== undefined) return winner;
      return { kind: "cancelled" };
    } finally {
      unlink();
    }
  });
}

function effectBracket<Res, Ok, Err>(
  acquire: Effect<Res, Err>,
  use: (resource: Res) => Effect<Ok, Err>,
  release: (resource: Res, exit: ExitCase<Ok, Err>) => Effect<void, Err>,
): Effect<Ok, Err> {
  return makeEffect<Ok, Err>(async (signal) => {
    const acqOut = await acquire._run(signal);
    if (acqOut.kind !== "ok") {
      // Failed or pre-aborted acquire: 0 releases!
      return acqOut;
    }
    const resource = acqOut.value;
    const useOut = await use(resource)._run(signal);
    // Scoped interruptibility shield (matching formal/SoundTs/Effect.lean `relFrame`):
    // release is shielded from outer `signal`, while receiving a fresh unlinked AbortController
    // so inner `race` / timeouts inside `release` can still cancel cleanly without deadlock!
    const releaseScope = new AbortController();
    const relOut = await release(resource, useOut)._run(releaseScope.signal);
    if (useOut.kind === "ok" && relOut.kind === "err") {
      return relOut;
    }
    return useOut;
  });
}

type EffectErrOf<E> = E extends Effect<unknown, infer Err> ? Err : never;

function effectGen<Eff extends Effect<unknown, unknown>, A>(
  body: () => Generator<Eff, A, unknown>,
): Effect<A, EffectErrOf<Eff>> {
  return makeEffect<A, EffectErrOf<Eff>>(async (signal) => {
    const iter = body();
    let step = iter.next();
    while (!step.done) {
      const yielded = step.value;
      const out = await yielded._run(signal);
      if (out.kind === "cancelled") return out;
      if (out.kind === "err") {
        return { kind: "err", error: out.error as EffectErrOf<Eff> };
      }
      step = iter.next(out.value);
    }
    return { kind: "ok", value: step.value };
  });
}

export const Effect = Object.freeze({
  pure: effectPure,
  ok: effectOk,
  err: effectErr,
  fold: effectFold,
  all: effectAll,
  race: effectRace,
  bracket: effectBracket,
  gen: effectGen,
});

export async function runEffect<Ok, Err>(eff: Effect<Ok, Err>): Promise<Result<Ok, Err>> {
  const rootCtrl = new AbortController();
  const out = await eff._run(rootCtrl.signal);
  if (out.kind === "ok") {
    return { ok: true, value: out.value };
  }
  if (out.kind === "err") {
    return { ok: false, error: out.error };
  }
  throw new Error("Unreachable: top-level Effect returned cancelled without root abort");
}

// --- 4. Core Verification & Pure Primitives ---

export function law<Fn extends (...args: never[]) => unknown>(fn: Fn): Fn {
  return fn;
}

export function defineRule<Fn extends (...args: never[]) => unknown>(fn: Fn): Fn {
  return fn;
}

export function repeat<State>(
  count: number,
  init: State,
  step: (state: State, index: number) => State,
): State {
  const n = Number.isSafeInteger(count) && count > 0 ? count : 0;
  let acc = init;
  for (let i = 0; i < n; i += 1) {
    acc = step(acc, i);
  }
  return acc;
}

// Structural equality treating +0 and -0 identically (matches Lean's Int model).
export function deepEqual(a: unknown, b: unknown): boolean {
  if (a === b) return true;
  if (typeof a === "number" && typeof b === "number") {
    return Number.isNaN(a) && Number.isNaN(b);
  }
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) {
    return false;
  }
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
    for (let i = 0; i < a.length; i += 1) {
      if (!deepEqual(a[i], b[i])) return false;
    }
    return true;
  }
  const keysA = Object.keys(a);
  const keysB = Object.keys(b);
  if (keysA.length !== keysB.length) return false;
  for (const key of keysA) {
    if (!Object.prototype.hasOwnProperty.call(b, key)) return false;
    if (!deepEqual((a as Record<string, unknown>)[key], (b as Record<string, unknown>)[key])) {
      return false;
    }
  }
  return true;
}
