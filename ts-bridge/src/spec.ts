// Pure-TypeScript Spec DSL & Runner for the Conditional 100% Proof Gate (zero external dependencies)
// Combines concrete cross-checkable witnesses, finite-domain exhaustive sweeps,
// boundary-biased deterministic PBT with shrinking, hyperproperties, and differential oracles.
import { MAX_SAFE_INT, MIN_SAFE_INT } from "./runtime.ts";

export interface Rng {
  next(): number;
  int(min: number, max: number): number;
  bool(probTrue?: number): boolean;
  pick<T>(arr: readonly T[]): T;
}

/** Deterministic Mulberry32 PRNG keyed by a 32-bit unsigned seed. */
export function createRng(seed: number): Rng {
  let state = seed >>> 0;
  function next(): number {
    state = (state + 0x6d2b79f5) | 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }
  function int(min: number, max: number): number {
    if (min >= max) return min;
    const span = max - min + 1;
    return min + Math.floor(next() * span);
  }
  function bool(probTrue = 0.5): boolean {
    return next() < probTrue;
  }
  function pick<T>(arr: readonly T[]): T {
    if (arr.length === 0) {
      throw new Error("arb.pick called on empty array");
    }
    return arr[Math.floor(next() * arr.length)]!;
  }
  return { next, int, bool, pick };
}

function hashSeed(a: string, b: string): number {
  let h = 2166136261 >>> 0;
  const s = `${a}::${b}`;
  for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  return h === 0 ? 0x9e3779b9 : h;
}

/** Recursively freezes objects/arrays to catch accidental mutation inside Core/PBT checks. */
export function deepFreeze<T>(val: T, seen = new WeakSet<object>()): T {
  if (val === null || (typeof val !== "object" && typeof val !== "function")) {
    return val;
  }
  if (typeof val === "function") {
    return val;
  }
  const obj = val as object;
  if (seen.has(obj)) return val;
  seen.add(obj);
  if (Array.isArray(val)) {
    for (const item of val) {
      deepFreeze(item, seen);
    }
  } else {
    for (const key of Object.keys(obj)) {
      deepFreeze((obj as Record<string, unknown>)[key], seen);
    }
  }
  return Object.freeze(val);
}

/** Structural value equality across bigint, SafeInt (±0 treated identically), NaN, arrays, records, and undefined/null. */
export function deepEqual(a: unknown, b: unknown): boolean {
  if (a === b) return true;
  if (typeof a === "number" && typeof b === "number") {
    return Number.isNaN(a) && Number.isNaN(b);
  }
  if (typeof a !== typeof b || a === null || b === null) {
    return false;
  }
  if (typeof a !== "object" || typeof b !== "object") {
    return false;
  }
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if (!deepEqual(a[i], b[i])) return false;
    }
    return true;
  }
  const recA = a as Record<string, unknown>;
  const recB = b as Record<string, unknown>;
  const keysA = Object.keys(recA).sort();
  const keysB = Object.keys(recB).sort();
  if (keysA.length !== keysB.length) return false;
  for (let i = 0; i < keysA.length; i++) {
    const k = keysA[i]!;
    if (k !== keysB[i]!) return false;
    if (!deepEqual(recA[k], recB[k])) return false;
  }
  return true;
}

export function formatValue(v: unknown): string {
  if (typeof v === "bigint") return `${v.toString()}n`;
  if (v === undefined) return "undefined";
  if (typeof v === "function") return "<function>";
  if (Array.isArray(v)) return `[${v.map(formatValue).join(", ")}]`;
  if (typeof v === "object" && v !== null) {
    const entries = Object.entries(v as Record<string, unknown>).map(
      ([k, val]) => `${k}: ${formatValue(val)}`,
    );
    return `{ ${entries.join(", ")} }`;
  }
  return JSON.stringify(v);
}

export interface Arb<T> {
  readonly label: string;
  readonly boundaries: readonly T[];
  readonly enumerate?: () => readonly T[];
  sample(rng: Rng, size: number): T;
  shrink(val: T): readonly T[];
}

const MAX_EXHAUSTIVE_CARDINALITY = 50_000;

function dedupBy<T>(items: readonly T[]): T[] {
  const out: T[] = [];
  for (const x of items) {
    if (!out.some((y) => deepEqual(x, y))) {
      out.push(x);
    }
  }
  return out;
}

function shrinkIntTowardZero(n: number, min: number, max: number): number[] {
  const target = min <= 0 && max >= 0 ? 0 : min > 0 ? min : max;
  if (n === target) return [];
  const candidates: number[] = [target];
  const diff = n - target;
  const half = target + Math.trunc(diff / 2);
  if (half !== n && half >= min && half <= max) candidates.push(half);
  const step = n > target ? n - 1 : n + 1;
  if (step !== n && step >= min && step <= max) candidates.push(step);
  return dedupBy(candidates);
}

function shrinkBigIntTowardZero(n: bigint, min?: bigint, max?: bigint): bigint[] {
  const inBounds = (x: bigint) => (min === undefined || x >= min) && (max === undefined || x <= max);
  const target = inBounds(0n) ? 0n : min !== undefined ? min : (max ?? 0n);
  if (n === target) return [];
  const candidates: bigint[] = [];
  if (inBounds(target)) candidates.push(target);
  const half = target + (n - target) / 2n;
  if (half !== n && inBounds(half)) candidates.push(half);
  const step = n > target ? n - 1n : n + 1n;
  if (step !== n && inBounds(step)) candidates.push(step);
  return dedupBy(candidates);
}

export const arb = {
  bool(): Arb<boolean> {
    return {
      label: "bool",
      boundaries: [false, true],
      enumerate: () => [false, true],
      sample: (rng) => rng.bool(),
      shrink: (v) => (v ? [false] : []),
    };
  },

  oneOf<const T extends readonly unknown[]>(...vals: T): Arb<T[number]> {
    if (vals.length === 0) {
      throw new Error("arb.oneOf requires at least one value");
    }
    return {
      label: `oneOf(${vals.length})`,
      boundaries: vals,
      enumerate: () => vals,
      sample: (rng) => rng.pick(vals),
      shrink: (v) => (deepEqual(v, vals[0]) ? [] : [vals[0]!]),
    };
  },

  intRange(min: number, max: number): Arb<number> {
    if (!Number.isInteger(min) || !Number.isInteger(max) || min > max) {
      throw new Error(`Invalid intRange bounds: [${min}, ${max}]`);
    }
    const rawBounds = [min, max, min + 1, max - 1, 0, 1, -1, Math.trunc((min + max) / 2)].filter(
      (n) => n >= min && n <= max,
    );
    const count = max - min + 1;
    return {
      label: `intRange(${min}..${max})`,
      boundaries: dedupBy(rawBounds),
      enumerate:
        count <= MAX_EXHAUSTIVE_CARDINALITY
          ? () => {
              const out: number[] = [];
              for (let i = min; i <= max; i++) out.push(i);
              return out;
            }
          : undefined,
      sample: (rng) => rng.int(min, max),
      shrink: (n) => shrinkIntTowardZero(n, min, max),
    };
  },

  safeInt(opts?: {
    min?: number;
    max?: number;
    extraBoundaries?: readonly number[];
  }): Arb<number> {
    const min = opts?.min ?? MIN_SAFE_INT;
    const max = opts?.max ?? MAX_SAFE_INT;
    const adversarial = [
      0,
      1,
      -1,
      2,
      -2,
      10,
      -10,
      100,
      -100,
      999,
      1000,
      1001,
      -1000,
      min,
      max,
      MIN_SAFE_INT,
      MIN_SAFE_INT + 1,
      MAX_SAFE_INT - 1,
      MAX_SAFE_INT,
      ...(opts?.extraBoundaries ?? []),
    ].filter((n) => Number.isInteger(n) && n >= min && n <= max);
    const boundaries = dedupBy(adversarial);
    const count = max - min + 1;
    return {
      label: `safeInt(${min}..${max})`,
      boundaries,
      enumerate:
        count <= 2000
          ? () => {
              const out: number[] = [];
              for (let i = min; i <= max; i++) out.push(i);
              return out;
            }
          : undefined,
      sample: (rng, size) => {
        const mode = rng.next();
        if (mode < 0.25 && boundaries.length > 0) {
          return rng.pick(boundaries);
        }
        const span =
          mode < 0.60
            ? Math.max(10, size * 4)
            : mode < 0.82
              ? 1_000_000
              : 1_000_000_000_000;
        const lo = Math.max(min, -span);
        const hi = Math.min(max, span);
        if (lo > hi) return rng.int(min, max);
        return lo + Math.floor(rng.next() * (hi - lo + 1));
      },
      shrink: (n) => shrinkIntTowardZero(n, min, max),
    };
  },

  bigInt(opts?: {
    min?: bigint;
    max?: bigint;
    extraBoundaries?: readonly bigint[];
  }): Arb<bigint> {
    const min = opts?.min;
    const max = opts?.max;
    const inBounds = (x: bigint) => (min === undefined || x >= min) && (max === undefined || x <= max);
    const baseBounds: bigint[] = [
      0n,
      1n,
      -1n,
      2n,
      -2n,
      100n,
      -100n,
      9007199254740991n,
      9007199254740992n,
      -9007199254740991n,
      -9007199254740992n,
      -(2n ** 64n),
      2n ** 64n,
      2n ** 100n,
      -(2n ** 100n),
      ...(min !== undefined ? [min] : []),
      ...(max !== undefined ? [max] : []),
      ...(opts?.extraBoundaries ?? []),
    ].filter(inBounds);
    const boundaries = dedupBy(baseBounds);
    return {
      label: "bigint",
      boundaries,
      sample: (rng) => {
        const r = rng.next();
        if (r < 0.3 && boundaries.length > 0) {
          return rng.pick(boundaries);
        }
        const bits = r < 0.65 ? rng.int(1, 20) : r < 0.9 ? rng.int(21, 64) : rng.int(65, 110);
        const sign = rng.bool() ? 1n : -1n;
        let acc = 0n;
        for (let i = 0; i < Math.ceil(bits / 30); i++) {
          acc = (acc << 30n) | BigInt(rng.int(0, (1 << 30) - 1));
        }
        const mask = (1n << BigInt(bits)) - 1n;
        const candidate = sign * (acc & mask);
        if (min !== undefined && candidate < min) {
          return max !== undefined && min > max ? min : min + (acc & 0xffffn);
        }
        if (max !== undefined && candidate > max) {
          return min !== undefined ? min : max;
        }
        return inBounds(candidate) ? candidate : (boundaries[0] ?? 0n);
      },
      shrink: (n) => shrinkBigIntTowardZero(n, min, max),
    };
  },

  str(opts?: {
    minLen?: number;
    maxLen?: number;
    alphabet?: string;
    extraBoundaries?: readonly string[];
  }): Arb<string> {
    const minLen = opts?.minLen ?? 0;
    const maxLen = opts?.maxLen ?? 24;
    const alphabet =
      opts?.alphabet ?? "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_";
    const candidates = [
      "",
      "a",
      " ",
      "0",
      "A",
      "order-1",
      "sku_A",
      "unicode-テスト",
      "x".repeat(Math.min(16, maxLen)),
      ...(opts?.extraBoundaries ?? []),
    ].filter((s) => s.length >= minLen && s.length <= maxLen);
    return {
      label: `str(${minLen}..${maxLen})`,
      boundaries: dedupBy(candidates),
      sample: (rng, size) => {
        if (candidates.length > 0 && rng.next() < 0.2) {
          return rng.pick(candidates);
        }
        const hi = Math.min(maxLen, minLen + Math.max(4, size));
        const len = rng.int(minLen, hi);
        let out = "";
        for (let i = 0; i < len; i++) {
          out += alphabet[rng.int(0, alphabet.length - 1)]!;
        }
        return out;
      },
      shrink: (s) => {
        if (s.length <= minLen) return [];
        const out: string[] = [];
        if (minLen === 0) out.push("");
        const half = Math.max(minLen, Math.floor(s.length / 2));
        if (half < s.length) out.push(s.slice(0, half));
        if (s.length - 1 >= minLen) out.push(s.slice(0, s.length - 1));
        return dedupBy(out);
      },
    };
  },

  option<T>(inner: Arb<T>): Arb<T | undefined> {
    const boundaries: (T | undefined)[] = [undefined, ...inner.boundaries];
    let safeEnum: (() => readonly (T | undefined)[]) | undefined;
    if (inner.enumerate) {
      const sampleCount = inner.enumerate().length + 1;
      if (sampleCount <= MAX_EXHAUSTIVE_CARDINALITY) {
        safeEnum = () => [undefined, ...inner.enumerate!()];
      }
    }
    return {
      label: `option(${inner.label})`,
      boundaries: dedupBy(boundaries),
      enumerate: safeEnum,
      sample: (rng, size) => (rng.bool(0.25) ? undefined : inner.sample(rng, size)),
      shrink: (v) => (v === undefined ? [] : [undefined, ...inner.shrink(v)]),
    };
  },

  array<T>(inner: Arb<T>, opts?: { minLen?: number; maxLen?: number }): Arb<readonly T[]> {
    const minLen = opts?.minLen ?? 0;
    const maxLen = opts?.maxLen ?? 8;
    const b0 = inner.boundaries[0];
    const b1 = inner.boundaries[1] ?? b0;
    const b2 = inner.boundaries[2] ?? b0;
    const candidates: T[][] = [];
    if (minLen === 0) candidates.push([]);
    if (b0 !== undefined) {
      if (1 >= minLen && 1 <= maxLen) candidates.push([b0]);
      if (b1 !== undefined && 2 >= minLen && 2 <= maxLen) {
        candidates.push([b0, b1]);
        candidates.push([b1, b0]);
      }
      if (b1 !== undefined && b2 !== undefined && 3 >= minLen && 3 <= maxLen) {
        candidates.push([b0, b1, b2]);
      }
      if (minLen > 1 && candidates.length === 0) {
        candidates.push(Array.from({ length: minLen }, () => b0));
      }
    }
    return {
      label: `array(${inner.label})`,
      boundaries: dedupBy(candidates),
      sample: (rng, size) => {
        const hi = Math.min(maxLen, minLen + Math.max(3, Math.floor(size / 2)));
        const len = rng.int(minLen, hi);
        const out: T[] = [];
        for (let i = 0; i < len; i++) {
          out.push(inner.sample(rng, size));
        }
        return out;
      },
      shrink: (xs) => {
        if (xs.length <= minLen) return [];
        const out: (readonly T[])[] = [];
        if (minLen === 0) out.push([]);
        const half = Math.max(minLen, Math.floor(xs.length / 2));
        if (half < xs.length) {
          out.push(xs.slice(0, half));
          out.push(xs.slice(xs.length - half));
        }
        if (xs.length - 1 >= minLen) {
          for (let i = 0; i < Math.min(xs.length, 4); i++) {
            out.push([...xs.slice(0, i), ...xs.slice(i + 1)]);
          }
        }
        for (let i = 0; i < Math.min(xs.length, 3); i++) {
          for (const elShrink of inner.shrink(xs[i]!).slice(0, 2)) {
            const copy = xs.slice();
            copy[i] = elShrink;
            out.push(copy);
          }
        }
        return dedupBy(out);
      },
    };
  },

  record<T extends Record<string, unknown>>(
    shape: { readonly [K in keyof T]: Arb<T[K]> },
  ): Arb<{ readonly [K in keyof T]: T[K] }> {
    const keys = Object.keys(shape) as (keyof T & string)[];
    const baseObj = (): Record<string, unknown> => {
      const obj: Record<string, unknown> = {};
      for (const k of keys) {
        const g = shape[k]!;
        obj[k] = g.boundaries[0] ?? g.sample(createRng(1), 5);
      }
      return obj;
    };
    const bounds: Record<string, unknown>[] = [];
    if (keys.length === 0) {
      bounds.push({});
    } else {
      bounds.push(baseObj());
      for (const k of keys) {
        const g = shape[k]!;
        for (const bv of g.boundaries.slice(0, 3)) {
          const copy = baseObj();
          copy[k] = bv;
          bounds.push(copy);
        }
      }
    }
    const allEnum = keys.every((k) => shape[k]!.enumerate !== undefined);
    let enumerate: (() => readonly { readonly [K in keyof T]: T[K] }[]) | undefined;
    if (allEnum) {
      const lists = keys.map((k) => shape[k]!.enumerate!());
      let prod = 1;
      for (const l of lists) {
        prod *= l.length;
        if (prod > MAX_EXHAUSTIVE_CARDINALITY) break;
      }
      if (prod <= MAX_EXHAUSTIVE_CARDINALITY) {
        enumerate = () => {
          let acc: Record<string, unknown>[] = [{}];
          for (let idx = 0; idx < keys.length; idx++) {
            const k = keys[idx]!;
            const nextAcc: Record<string, unknown>[] = [];
            for (const cur of acc) {
              for (const val of lists[idx]!) {
                nextAcc.push({ ...cur, [k]: val });
              }
            }
            acc = nextAcc;
          }
          return acc as { readonly [K in keyof T]: T[K] }[];
        };
      }
    }
    return {
      label: `record(${keys.join(",")})`,
      boundaries: dedupBy(bounds) as { readonly [K in keyof T]: T[K] }[],
      enumerate,
      sample: (rng, size) => {
        const obj: Record<string, unknown> = {};
        for (const k of keys) {
          obj[k] = shape[k]!.sample(rng, size);
        }
        return obj as { readonly [K in keyof T]: T[K] };
      },
      shrink: (val) => {
        const out: Record<string, unknown>[] = [];
        for (const k of keys) {
          for (const sv of shape[k]!.shrink(val[k]).slice(0, 3)) {
            out.push({ ...val, [k]: sv });
          }
        }
        return dedupBy(out) as { readonly [K in keyof T]: T[K] }[];
      },
    };
  },

  tuple<T extends readonly unknown[]>(
    ...items: { readonly [K in keyof T]: Arb<T[K]> }
  ): Arb<T> {
    const arbs = items as unknown as readonly Arb<unknown>[];
    const baseTuple = (): unknown[] =>
      arbs.map((g) => g.boundaries[0] ?? g.sample(createRng(1), 5));
    const bounds: unknown[][] = [];
    if (arbs.length === 0) {
      bounds.push([]);
    } else {
      bounds.push(baseTuple());
      for (let i = 0; i < arbs.length; i++) {
        const g = arbs[i]!;
        for (const bv of g.boundaries.slice(0, 4)) {
          const copy = baseTuple();
          copy[i] = bv;
          bounds.push(copy);
        }
      }
    }
    let enumerate: (() => readonly T[]) | undefined;
    if (arbs.every((g) => g.enumerate !== undefined)) {
      const lists = arbs.map((g) => g.enumerate!());
      let prod = 1;
      for (const l of lists) {
        prod *= l.length;
        if (prod > MAX_EXHAUSTIVE_CARDINALITY) break;
      }
      if (prod <= MAX_EXHAUSTIVE_CARDINALITY) {
        enumerate = () => {
          let acc: unknown[][] = [[]];
          for (const list of lists) {
            const next: unknown[][] = [];
            for (const cur of acc) {
              for (const el of list) {
                next.push([...cur, el]);
              }
            }
            acc = next;
          }
          return acc as unknown as T[];
        };
      }
    }
    return {
      label: `tuple(${arbs.map((g) => g.label).join(", ")})`,
      boundaries: dedupBy(bounds) as unknown as T[],
      enumerate,
      sample: (rng, size) => arbs.map((g) => g.sample(rng, size)) as unknown as T,
      shrink: (val) => {
        const out: unknown[][] = [];
        for (let i = 0; i < arbs.length; i++) {
          for (const sv of arbs[i]!.shrink(val[i]).slice(0, 3)) {
            const copy = [...val];
            copy[i] = sv;
            out.push(copy);
          }
        }
        return dedupBy(out) as unknown as T[];
      },
    };
  },

  adt<M extends Record<string, unknown>>(
    variants: { readonly [K in keyof M]: Arb<M[K]> },
  ): Arb<{ readonly [K in keyof M & string]: { readonly tag: K; readonly value: M[K] } }[keyof M & string]> {
    type U = { readonly [K in keyof M & string]: { readonly tag: K; readonly value: M[K] } }[keyof M & string];
    const tags = Object.keys(variants) as (keyof M & string)[];
    const bounds: U[] = [];
    for (const tag of tags) {
      const g = variants[tag]!;
      const items = g.boundaries.length > 0 ? g.boundaries.slice(0, 3) : [g.sample(createRng(1), 5)];
      for (const value of items) {
        bounds.push({ tag, value } as U);
      }
    }
    let enumerate: (() => readonly U[]) | undefined;
    if (tags.every((t) => variants[t]!.enumerate !== undefined)) {
      const lists = tags.map((t) => ({ tag: t, vals: variants[t]!.enumerate!() }));
      const total = lists.reduce((acc, x) => acc + x.vals.length, 0);
      if (total <= MAX_EXHAUSTIVE_CARDINALITY) {
        enumerate = () => {
          const out: U[] = [];
          for (const { tag, vals } of lists) {
            for (const value of vals) {
              out.push({ tag, value } as U);
            }
          }
          return out;
        };
      }
    }
    return {
      label: `adt(${tags.join("|")})`,
      boundaries: dedupBy(bounds),
      enumerate,
      sample: (rng, size) => {
        const tag = rng.pick(tags);
        return { tag, value: variants[tag]!.sample(rng, size) } as U;
      },
      shrink: (val) => {
        const g = variants[val.tag]!;
        return g.shrink(val.value).map((sv) => ({ tag: val.tag, value: sv }) as U);
      },
    };
  },

  map<A, B>(inner: Arb<A>, fn: (a: A) => B, label?: string): Arb<B> {
    return {
      label: label ?? `map(${inner.label})`,
      boundaries: dedupBy(inner.boundaries.map(fn)),
      enumerate: inner.enumerate ? () => inner.enumerate!().map(fn) : undefined,
      sample: (rng, size) => fn(inner.sample(rng, size)),
      shrink: () => [],
    };
  },

  filter<T>(inner: Arb<T>, pred: (a: T) => boolean, label?: string): Arb<T> {
    const filteredBounds = inner.boundaries.filter(pred);
    return {
      label: label ?? `filter(${inner.label})`,
      boundaries: filteredBounds,
      enumerate: inner.enumerate ? () => inner.enumerate!().filter(pred) : undefined,
      sample: (rng, size) => {
        for (let i = 0; i < 200; i++) {
          const v = inner.sample(rng, size);
          if (pred(v)) return v;
        }
        if (filteredBounds.length > 0) return rng.pick(filteredBounds);
        throw new Error(`arb.filter(${inner.label}) failed to produce satisfying sample in 200 attempts`);
      },
      shrink: (v) => inner.shrink(v).filter(pred),
    };
  },
};

export interface WitnessCase<Args extends readonly unknown[], R> {
  readonly label: string;
  readonly args: Args;
  readonly expected?: R;
  readonly check?: (out: R) => boolean;
}

export interface ExhaustiveCase<Args extends readonly unknown[], R> {
  readonly label: string;
  readonly domain: Arb<Args>;
  readonly check: (out: R, ...args: Args) => boolean;
}

export interface PropertyCase<Args extends readonly unknown[], R> {
  readonly label: string;
  readonly arb: Arb<Args>;
  readonly numRuns?: number;
  readonly seed?: number;
  readonly check: (out: R, ...args: Args) => boolean;
}

export interface RelationalCase<Args extends readonly unknown[], R> {
  readonly label: string;
  readonly arb: Arb<readonly [Args, Args]>;
  readonly numRuns?: number;
  readonly seed?: number;
  readonly check: (out1: R, out2: R, args1: Args, args2: Args) => boolean;
}

export interface DifferentialOracleCase<Args extends readonly unknown[], R> {
  readonly label: string;
  readonly arb: Arb<Args>;
  readonly numRuns?: number;
  readonly seed?: number;
  readonly oracle: (...args: Args) => R;
}

export interface FunctionSpec<Args extends readonly unknown[], R> {
  readonly name: string;
  readonly targetFile: string;
  readonly targetExport: string;
  readonly fn: (...args: Args) => R;
  readonly witnesses: readonly {
    readonly label: string;
    readonly args: Args;
    readonly expected?: NoInfer<R>;
    readonly check?: (out: NoInfer<R>) => boolean;
  }[];
  readonly exhaustive?: readonly {
    readonly label: string;
    readonly domain: Arb<Args>;
    readonly check: (out: NoInfer<R>, ...args: Args) => boolean;
  }[];
  readonly properties?: readonly {
    readonly label: string;
    readonly arb: Arb<Args>;
    readonly numRuns?: number;
    readonly seed?: number;
    readonly check: (out: NoInfer<R>, ...args: Args) => boolean;
  }[];
  readonly relational?: readonly {
    readonly label: string;
    readonly arb: Arb<readonly [Args, Args]>;
    readonly numRuns?: number;
    readonly seed?: number;
    readonly check: (out1: NoInfer<R>, out2: NoInfer<R>, args1: Args, args2: Args) => boolean;
  }[];
  readonly differentialOracle?: {
    readonly label: string;
    readonly arb: Arb<Args>;
    readonly numRuns?: number;
    readonly seed?: number;
    readonly oracle: (...args: Args) => NoInfer<R>;
  };
}

/** Type-erased runtime representation produced by `defineSpec`, avoiding `any` in human `.spec.ts` files. */
export interface RunnableSpec {
  readonly name: string;
  readonly targetFile: string;
  readonly targetExport: string;
  readonly fn: (...args: readonly unknown[]) => unknown;
  readonly witnesses: readonly WitnessCase<readonly unknown[], unknown>[];
  readonly exhaustive: readonly ExhaustiveCase<readonly unknown[], unknown>[];
  readonly properties: readonly PropertyCase<readonly unknown[], unknown>[];
  readonly relational: readonly RelationalCase<readonly unknown[], unknown>[];
  readonly differentialOracle?: DifferentialOracleCase<readonly unknown[], unknown>;
}

export function defineSpec<Args extends readonly unknown[], R>(
  spec: FunctionSpec<Args, R>,
): RunnableSpec {
  return {
    name: spec.name,
    targetFile: spec.targetFile,
    targetExport: spec.targetExport,
    fn: spec.fn as (...args: readonly unknown[]) => unknown,
    witnesses: spec.witnesses as readonly WitnessCase<readonly unknown[], unknown>[],
    exhaustive: (spec.exhaustive ?? []) as unknown as readonly ExhaustiveCase<readonly unknown[], unknown>[],
    properties: (spec.properties ?? []) as unknown as readonly PropertyCase<readonly unknown[], unknown>[],
    relational: (spec.relational ?? []) as unknown as readonly RelationalCase<readonly unknown[], unknown>[],
    differentialOracle: spec.differentialOracle as unknown as
      | DifferentialOracleCase<readonly unknown[], unknown>
      | undefined,
  };
}

export interface SpecFailure {
  readonly phase: "witness" | "exhaustive" | "boundary" | "property" | "relational" | "oracle" | "determinism";
  readonly label: string;
  readonly message: string;
  readonly counterexample?: string;
}

export interface SpecRunResult {
  readonly name: string;
  readonly targetFile: string;
  readonly targetExport: string;
  readonly passed: boolean;
  readonly witnessCount: number;
  readonly exhaustivePointsProven: number;
  readonly boundaryRuns: number;
  readonly randomRuns: number;
  readonly relationalRuns: number;
  readonly oracleRuns: number;
  readonly failures: SpecFailure[];
}

export interface RunSpecOptions {
  readonly fnOverride?: (...args: readonly unknown[]) => unknown;
  readonly minPbtRuns?: number;
  readonly maxPbtRuns?: number;
  readonly failFast?: boolean;
}

function safeCall(fn: (...args: readonly unknown[]) => unknown, rawArgs: readonly unknown[]): {
  ok: true;
  val: unknown;
} | {
  ok: false;
  error: string;
} {
  try {
    const frozenArgs = rawArgs.map((a) => deepFreeze(structuredCloneSafe(a)));
    const val = fn(...frozenArgs);
    return { ok: true, val };
  } catch (err) {
    return { ok: false, error: err instanceof Error ? err.message : String(err) };
  }
}

function structuredCloneSafe<T>(v: T, seen = new WeakMap<object, unknown>()): T {
  if (v === null || typeof v !== "object") return v;
  const obj = v as object;
  if (seen.has(obj)) return seen.get(obj) as T;
  if (Array.isArray(v)) {
    const arr: unknown[] = [];
    seen.set(obj, arr);
    for (const item of v) arr.push(structuredCloneSafe(item, seen));
    return arr as unknown as T;
  }
  const out: Record<string, unknown> = {};
  seen.set(obj, out);
  for (const [k, fv] of Object.entries(v)) {
    out[k] = structuredCloneSafe(fv, seen);
  }
  return out as T;
}

export function runFunctionSpec(spec: RunnableSpec, opts?: RunSpecOptions): SpecRunResult {
  const activeFn = opts?.fnOverride ?? spec.fn;
  const failures: SpecFailure[] = [];
  let witnessCount = 0;
  let exhaustivePointsProven = 0;
  let boundaryRuns = 0;
  let randomRuns = 0;
  let relationalRuns = 0;
  let oracleRuns = 0;

  if (typeof activeFn !== "function") {
    failures.push({
      phase: "witness",
      label: spec.name,
      message: `Target function '${spec.targetExport}' is missing or not callable`,
    });
    return {
      name: spec.name,
      targetFile: spec.targetFile,
      targetExport: spec.targetExport,
      passed: false,
      witnessCount,
      exhaustivePointsProven,
      boundaryRuns,
      randomRuns,
      relationalRuns,
      oracleRuns,
      failures,
    };
  }

  const recordFail = (f: SpecFailure): boolean => {
    failures.push(f);
    return Boolean(opts?.failFast);
  };

  if (spec.witnesses.length === 0) {
    recordFail({
      phase: "witness",
      label: spec.name,
      message: "Spec must declare at least 1 concrete witness",
    });
  }

  // 1. Concrete Witnesses (+ determinism double-call)
  for (const w of spec.witnesses) {
    witnessCount++;
    const r1 = safeCall(activeFn, w.args);
    if (!r1.ok) {
      if (recordFail({ phase: "witness", label: w.label, message: `Threw error: ${r1.error}`, counterexample: formatValue(w.args) })) {
        break;
      }
      continue;
    }
    const r2 = safeCall(activeFn, w.args);
    if (!r2.ok || !deepEqual(r1.val, r2.val)) {
      if (recordFail({
        phase: "determinism",
        label: w.label,
        message: "Non-deterministic return value on identical witness input",
        counterexample: formatValue(w.args),
      })) {
        break;
      }
      continue;
    }
    if ("expected" in w && w.expected !== undefined && !deepEqual(r1.val, w.expected)) {
      if (recordFail({
        phase: "witness",
        label: w.label,
        message: `Expected ${formatValue(w.expected)}, got ${formatValue(r1.val)}`,
        counterexample: formatValue(w.args),
      })) {
        break;
      }
      continue;
    }
    if (w.check) {
      let ok = false;
      try {
        ok = w.check(r1.val);
      } catch {
        ok = false;
      }
      if (!ok) {
        if (recordFail({
          phase: "witness",
          label: w.label,
          message: `Witness predicate failed on output ${formatValue(r1.val)}`,
          counterexample: formatValue(w.args),
        })) {
          break;
        }
      }
    }
  }

  if (opts?.failFast && failures.length > 0) {
    return {
      name: spec.name,
      targetFile: spec.targetFile,
      targetExport: spec.targetExport,
      passed: false,
      witnessCount,
      exhaustivePointsProven,
      boundaryRuns,
      randomRuns,
      relationalRuns,
      oracleRuns,
      failures,
    };
  }

  // 2. Exhaustive finite-domain verification
  for (const ex of spec.exhaustive) {
    if (!ex.domain.enumerate) {
      if (recordFail({
        phase: "exhaustive",
        label: ex.label,
        message: `Domain '${ex.domain.label}' is not exhaustively enumerable`,
      })) {
        break;
      }
      continue;
    }
    const allPts = ex.domain.enumerate();
    for (const pt of allPts) {
      const r = safeCall(activeFn, pt);
      if (!r.ok) {
        if (recordFail({
          phase: "exhaustive",
          label: ex.label,
          message: `Threw error: ${r.error}`,
          counterexample: formatValue(pt),
        })) {
          break;
        }
        break;
      }
      let ok = false;
      try {
        ok = ex.check(r.val, ...pt);
      } catch {
        ok = false;
      }
      if (!ok) {
        if (recordFail({
          phase: "exhaustive",
          label: ex.label,
          message: `Exhaustive check failed with output ${formatValue(r.val)}`,
          counterexample: formatValue(pt),
        })) {
          break;
        }
        break;
      }
      exhaustivePointsProven++;
    }
    if (opts?.failFast && failures.length > 0) break;
  }

  if (opts?.failFast && failures.length > 0) {
    return {
      name: spec.name,
      targetFile: spec.targetFile,
      targetExport: spec.targetExport,
      passed: false,
      witnessCount,
      exhaustivePointsProven,
      boundaryRuns,
      randomRuns,
      relationalRuns,
      oracleRuns,
      failures,
    };
  }

  // 3. Adversarial Boundary Sweep + Seeded PBT with Shrinking
  for (const prop of spec.properties) {
    let propFailed = false;
    const evalProp = (args: readonly unknown[]): boolean => {
      const r = safeCall(activeFn, args);
      if (!r.ok) return false;
      try {
        return prop.check(r.val, ...args);
      } catch {
        return false;
      }
    };

    for (const bArgs of prop.arb.boundaries) {
      boundaryRuns++;
      if (!evalProp(bArgs)) {
        const r = safeCall(activeFn, bArgs);
        const msg = r.ok
          ? `Boundary property falsified (output: ${formatValue(r.val)})`
          : `Boundary run threw: ${r.error}`;
        recordFail({
          phase: "boundary",
          label: prop.label,
          message: msg,
          counterexample: formatValue(bArgs),
        });
        propFailed = true;
        break;
      }
    }
    if (propFailed) {
      if (opts?.failFast) break;
      continue;
    }

    const baseRuns = Math.max(prop.numRuns ?? 250, opts?.minPbtRuns ?? 0);
    const targetRuns = opts?.maxPbtRuns !== undefined ? Math.min(baseRuns, opts.maxPbtRuns) : baseRuns;
    const rng = createRng(prop.seed ?? hashSeed(spec.name, prop.label));
    for (let i = 0; i < targetRuns; i++) {
      randomRuns++;
      const size = Math.min(30, 2 + Math.floor((i * 28) / Math.max(1, targetRuns)));
      const sampleArgs = prop.arb.sample(rng, size);
      if (!evalProp(sampleArgs)) {
        let minimal = sampleArgs;
        for (let step = 0; step < 60; step++) {
          const candidates = prop.arb.shrink(minimal);
          const smaller = candidates.find((c) => !evalProp(c));
          if (!smaller) break;
          minimal = smaller;
        }
        const rMin = safeCall(activeFn, minimal);
        recordFail({
          phase: "property",
          label: prop.label,
          message: rMin.ok
            ? `Property falsified on shrunk input (output: ${formatValue(rMin.val)})`
            : `Property threw on shrunk input: ${rMin.error}`,
          counterexample: formatValue(minimal),
        });
        propFailed = true;
        break;
      }
    }
    if (propFailed && opts?.failFast) break;
  }

  // 4. Relational hyperproperties
  if (!(opts?.failFast && failures.length > 0)) {
    for (const rel of spec.relational) {
      const checkPair = (pair: readonly [readonly unknown[], readonly unknown[]]): boolean => {
        const r1 = safeCall(activeFn, pair[0]);
        const r2 = safeCall(activeFn, pair[1]);
        if (!r1.ok || !r2.ok) return false;
        try {
          return rel.check(r1.val, r2.val, pair[0], pair[1]);
        } catch {
          return false;
        }
      };

      let failedRel = false;
      for (const bPair of rel.arb.boundaries) {
        relationalRuns++;
        if (!checkPair(bPair)) {
          recordFail({
            phase: "relational",
            label: rel.label,
            message: "Relational boundary invariant falsified",
            counterexample: formatValue(bPair),
          });
          failedRel = true;
          break;
        }
      }
      if (failedRel) {
        if (opts?.failFast) break;
        continue;
      }

      const baseRuns = rel.numRuns ?? 150;
      const targetRuns = opts?.maxPbtRuns !== undefined ? Math.min(baseRuns, opts.maxPbtRuns) : baseRuns;
      const rng = createRng(rel.seed ?? hashSeed(spec.name, `rel:${rel.label}`));
      for (let i = 0; i < targetRuns; i++) {
        relationalRuns++;
        const pair = rel.arb.sample(rng, 10 + (i % 20));
        if (!checkPair(pair)) {
          recordFail({
            phase: "relational",
            label: rel.label,
            message: "Relational property falsified",
            counterexample: formatValue(pair),
          });
          failedRel = true;
          break;
        }
      }
      if (failedRel && opts?.failFast) break;
    }
  }

  // 5. Differential Oracle cross-check
  if (spec.differentialOracle && !(opts?.failFast && failures.length > 0)) {
    const dOracle = spec.differentialOracle;
    const checkOracle = (args: readonly unknown[]): boolean => {
      const rActual = safeCall(activeFn, args);
      const rRef = safeCall(dOracle.oracle, args);
      return rActual.ok && rRef.ok && deepEqual(rActual.val, rRef.val);
    };
    let oracleFailed = false;
    for (const bArgs of dOracle.arb.boundaries) {
      oracleRuns++;
      if (!checkOracle(bArgs)) {
        recordFail({
          phase: "oracle",
          label: dOracle.label,
          message: "Differential oracle mismatch on boundary input",
          counterexample: formatValue(bArgs),
        });
        oracleFailed = true;
        break;
      }
    }
    if (!oracleFailed) {
      const baseRuns = dOracle.numRuns ?? 200;
      const targetRuns = opts?.maxPbtRuns !== undefined ? Math.min(baseRuns, opts.maxPbtRuns) : baseRuns;
      const rng = createRng(dOracle.seed ?? hashSeed(spec.name, `oracle:${dOracle.label}`));
      for (let i = 0; i < targetRuns; i++) {
        oracleRuns++;
        const args = dOracle.arb.sample(rng, 8 + (i % 20));
        if (!checkOracle(args)) {
          recordFail({
            phase: "oracle",
            label: dOracle.label,
            message: "Differential oracle mismatch",
            counterexample: formatValue(args),
          });
          break;
        }
      }
    }
  }

  return {
    name: spec.name,
    targetFile: spec.targetFile,
    targetExport: spec.targetExport,
    passed: failures.length === 0,
    witnessCount,
    exhaustivePointsProven,
    boundaryRuns,
    randomRuns,
    relationalRuns,
    oracleRuns,
    failures,
  };
}
