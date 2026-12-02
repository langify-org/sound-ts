// SoundTS Minimal V8 Runtime Core (zero dependencies, Node.js 26 erasableSyntaxOnly compatible)
// `Effect<Ok, Err>` is a transparent 5-primitive AST (mirroring formal/SoundTs/Effect.lean)
// executed by a single interpreter (`interpretEffect`) so scheduling/virtual-time hooks plug in cleanly.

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

// --- 3. Result & Transparent 5-Primitive Effect<Ok, Err> AST + Single Interpreter ---

export type Result<Ok, Err> =
  | { readonly ok: true; readonly value: Ok }
  | { readonly ok: false; readonly error: Err };

export type ExitCase<Ok, Err> =
  | { readonly kind: "ok"; readonly value: Ok }
  | { readonly kind: "err"; readonly error: Err }
  | { readonly kind: "cancelled" };

type InternalOutcome<Ok, Err> = ExitCase<Ok, Err>;

export type EffectAst =
  | { readonly tag: "pure"; readonly result: Result<unknown, unknown> }
  | {
      readonly tag: "external";
      readonly name: string;
      readonly runRaw: (signal: AbortSignal) => unknown | Promise<unknown>;
      readonly decode: (raw: unknown) => unknown | undefined;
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
  readonly ast: EffectAst;
  [Symbol.iterator](): Generator<Effect<unknown, Err>, Ok, unknown>;
}

function wrapEffect<Ok, Err>(ast: EffectAst): Effect<Ok, Err> {
  return Object.freeze({
    ast: Object.freeze(ast),
    *[Symbol.iterator](): Generator<Effect<unknown, Err>, Ok, unknown> {
      return (yield this as unknown as Effect<unknown, Err>) as Ok;
    },
  });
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
  if (typeof value === "number") return Object.is(value, -0) ? 0 : value;
  if (typeof value !== "object") return undefined;
  if (seen.has(value)) throw new TypeError("Cyclic object crossed external boundary");
  seen.add(value);
  if (Array.isArray(value)) {
    return Object.freeze(value.map((el) => sanitizePlain(el, seen)));
  }
  const out: Record<string, unknown> = {};
  for (const key of Object.keys(value)) {
    if (key === "__proto__" || key === "constructor" || key === "prototype") continue;
    out[key] = sanitizePlain((value as Record<string, unknown>)[key], seen);
  }
  return Object.freeze(out);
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

/** Single interpreter for the 5-primitive Effect AST (1-to-1 with formal/SoundTs/Effect.lean). */
async function interpretEffect(
  eff: Effect<unknown, unknown>,
  signal: AbortSignal,
): Promise<InternalOutcome<unknown, unknown>> {
  const ast = eff.ast;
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
        const clean = sanitizePlain(raw);
        const decoded = ast.decode(clean);
        if (decoded === undefined) {
          return { kind: "err", error: ast.onError({ message: `decode failed in ${ast.name}` }) };
        }
        return { kind: "ok", value: decoded };
      } catch (err: unknown) {
        if (signal.aborted) return { kind: "cancelled" };
        return { kind: "err", error: ast.onError(normalizeError(err)) };
      }
    }

    case "fold": {
      const inner = await interpretEffect(ast.eff, signal);
      if (inner.kind === "cancelled") return inner;
      return inner.kind === "ok"
        ? interpretEffect(ast.onOk(inner.value), signal)
        : interpretEffect(ast.onErr(inner.error), signal);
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
      const useOut = await interpretEffect(ast.use(acqOut.value), signal);
      // Scoped interruptibility shield (`relFrame` in formal/SoundTs/Effect.lean):
      // shields release from outer signal while giving inner race/timeouts a fresh scope.
      const releaseScope = new AbortController();
      const relOut = await interpretEffect(ast.release(acqOut.value, useOut), releaseScope.signal);
      if (useOut.kind === "ok" && relOut.kind === "err") return relOut;
      return useOut;
    }

    case "gen": {
      const iter = ast.body();
      let step = iter.next();
      while (!step.done) {
        const out = await interpretEffect(step.value, signal);
        if (out.kind === "cancelled") return out;
        if (out.kind === "err") return { kind: "err", error: out.error };
        step = iter.next(out.value);
      }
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
  readonly decode: (raw: unknown) => Ok | undefined;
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
      decode: config.decode,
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

// --- 4. Core Pure Primitives ---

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

export function deepEqual(a: unknown, b: unknown): boolean {
  if (a === b) return true;
  if (typeof a === "number" && typeof b === "number") return Number.isNaN(a) && Number.isNaN(b);
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return false;
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
    return a.every((v, i) => deepEqual(v, b[i]));
  }
  const keysA = Object.keys(a);
  const keysB = Object.keys(b);
  if (keysA.length !== keysB.length) return false;
  return keysA.every(
    (k) =>
      Object.prototype.hasOwnProperty.call(b, k) &&
      deepEqual((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k]),
  );
}
