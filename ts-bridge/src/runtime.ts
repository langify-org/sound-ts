// Runtime library for the SoundTs verified TypeScript subset (`ts_mini` + Effect/FFI + SafeInt/Option/Closures)
// Compatible with both `tsc --strict` and Node 24 native TypeScript execution.

export type Result<T, E> =
  | { readonly tag: "ok"; readonly value: T }
  | { readonly tag: "err"; readonly error: E };

export function ok<T, E = string>(value: T): Result<T, E> {
  return { tag: "ok", value };
}

export function err<T = never, E = string>(error: E): Result<T, E> {
  return { tag: "err", error };
}

export function matchResult<T, E, R>(
  res: Result<T, E>,
  onOk: (v: T) => R,
  onErr: (e: E) => R,
): R {
  return res.tag === "ok" ? onOk(res.value) : onErr(res.error);
}

export type Option<T> = T | undefined;

export function none<T = never>(): Option<T> {
  return undefined;
}

export function some<T>(value: T): Option<T> {
  return value;
}

export function matchOption<T, R>(
  opt: Option<T>,
  onSome: (v: T) => R,
  onNone: () => R,
): R {
  return opt !== undefined ? onSome(opt) : onNone();
}

declare const BRAND_SYMBOL: unique symbol;
export type Brand<Name extends string, Base> = Base & {
  readonly [BRAND_SYMBOL]?: Name;
};

export interface Schema<Name extends string, Base> {
  readonly name: Name;
  readonly predicate: (raw: Base) => boolean;
}

export function defineSchema<Name extends string, Base>(
  name: Name,
  predicate: (raw: Base) => boolean,
): Schema<Name, Base> {
  return { name, predicate };
}

export function schemaDecode<Name extends string, Base>(
  schema: Schema<Name, Base>,
  raw: Base,
): Result<Brand<Name, Base>, string> {
  return schema.predicate(raw)
    ? ok(raw as Brand<Name, Base>)
    : err(`schema_failed:${schema.name}`);
}

export function brandUnwrap<Name extends string, Base>(
  branded: Brand<Name, Base>,
): Base {
  return branded as Base;
}

export function forgeBrand<Name extends string, Base>(
  _schemaName: Name,
  raw: Base,
): Brand<Name, Base> {
  return raw as Brand<Name, Base>;
}

export type AdtVariant = { readonly tag: string; readonly value: unknown };

export type PartialAdtHandlers<U extends AdtVariant, R> = {
  readonly [K in U["tag"]]?: (
    payload: Extract<U, { readonly tag: K }>["value"],
  ) => R;
};

export function matchAdt<U extends AdtVariant, R>(
  scrut: U,
  cases: PartialAdtHandlers<U, R>,
): R {
  const fn = cases[scrut.tag as U["tag"]] as
    | ((payload: unknown) => R)
    | undefined;
  if (!fn) {
    throw new Error(`non-exhaustive matchAdt for tag '${scrut.tag}'`);
  }
  return fn(scrut.value);
}

export type EffectOutcome<A, E> =
  | { readonly tag: "effOk"; readonly value: A }
  | { readonly tag: "effFail"; readonly error: E };

export interface Effect<A, E> {
  readonly _effect: true;
  run(): EffectOutcome<A, E>;
}

export function effectSucceed<A, E = string>(value: A): Effect<A, E> {
  return { _effect: true, run: () => ({ tag: "effOk", value }) };
}

export function effectFail<A, E = string>(error: E): Effect<A, E> {
  return { _effect: true, run: () => ({ tag: "effFail", error }) };
}

export function effectBind<A, E, B>(
  eff: Effect<A, E>,
  cont: (a: A) => Effect<B, E>,
): Effect<B, E> {
  return {
    _effect: true,
    run: () => {
      const res = eff.run();
      return res.tag === "effOk" ? cont(res.value).run() : res;
    },
  };
}

export function effectCatch<A, E1, E2>(
  eff: Effect<A, E1>,
  handler: (e: E1) => Effect<A, E2>,
): Effect<A, E2> {
  return {
    _effect: true,
    run: () => {
      const res = eff.run();
      return res.tag === "effFail" ? handler(res.error).run() : res;
    },
  };
}

export interface FfiDecl<Args extends readonly unknown[], A, E> {
  readonly name: string;
  readonly impl: (...args: Args) => Effect<A, E>;
}

export function defineFfi<Args extends readonly unknown[], A, E>(
  name: string,
  impl: (...args: Args) => Effect<A, E>,
): FfiDecl<Args, A, E> {
  return { name, impl };
}

export function ffiCall<Args extends readonly unknown[], A, E>(
  ffi: FfiDecl<Args, A, E>,
  ...args: Args
): Effect<A, E> {
  return ffi.impl(...args);
}

export const MIN_SAFE_INT = -9007199254740991;
export const MAX_SAFE_INT = 9007199254740991;
const MIN_SAFE_BIG = -9007199254740991n;
const MAX_SAFE_BIG = 9007199254740991n;

export function inSafeIntRange(n: number): boolean {
  return Number.isInteger(n) && n >= MIN_SAFE_INT && n <= MAX_SAFE_INT;
}

function normNumZero(n: number): number {
  return n === 0 ? 0 : n;
}

function bigToSafeResult(r: bigint): Result<number, string> {
  if (r < MIN_SAFE_BIG || r > MAX_SAFE_BIG) {
    return err("safe_int_overflow");
  }
  return ok(normNumZero(Number(r)));
}

/** BigInt Euclidean division matching Lean 4 `Int.div` (`Int.ediv`). */
export function safeDivBig(a: bigint, b: bigint): Result<bigint, string> {
  if (b === 0n) return err("division_by_zero");
  const absB = b < 0n ? -b : b;
  const rem = ((a % absB) + absB) % absB;
  return ok((a - rem) / b);
}

export function safeAdd(a: number, b: number): Result<number, string> {
  if (!inSafeIntRange(a) || !inSafeIntRange(b)) return err("safe_int_overflow");
  return bigToSafeResult(BigInt(Math.trunc(a)) + BigInt(Math.trunc(b)));
}

export function safeSub(a: number, b: number): Result<number, string> {
  if (!inSafeIntRange(a) || !inSafeIntRange(b)) return err("safe_int_overflow");
  return bigToSafeResult(BigInt(Math.trunc(a)) - BigInt(Math.trunc(b)));
}

export function safeMul(a: number, b: number): Result<number, string> {
  if (!inSafeIntRange(a) || !inSafeIntRange(b)) return err("safe_int_overflow");
  return bigToSafeResult(BigInt(Math.trunc(a)) * BigInt(Math.trunc(b)));
}

export function safeDiv53(a: number, b: number): Result<number, string> {
  if (!inSafeIntRange(a) || !inSafeIntRange(b)) return err("safe_int_overflow");
  const denom = BigInt(Math.trunc(b));
  if (denom === 0n) return err("division_by_zero");
  const numer = BigInt(Math.trunc(a));
  const absB = denom < 0n ? -denom : denom;
  const rem = ((numer % absB) + absB) % absB;
  return bigToSafeResult((numer - rem) / denom);
}

export function safeDiv(a: number, b: number): Result<number, string> {
  return safeDiv53(a, b);
}

export function intToSafeInt(n: bigint): Result<number, string> {
  return bigToSafeResult(n);
}

export function safeIntToInt(n: number): bigint {
  return BigInt(Math.trunc(n));
}

export type SoundTy =
  | { tag: "int" }
  | { tag: "safeInt" }
  | { tag: "str" }
  | { tag: "bool" }
  | { tag: "unit" }
  | { tag: "list"; elem: SoundTy }
  | { tag: "option"; elem: SoundTy }
  | { tag: "record"; fields: [string, SoundTy][] }
  | { tag: "adt"; variants: [string, SoundTy][] }
  | { tag: "result"; ok: SoundTy; err: SoundTy }
  | { tag: "effect"; ok: SoundTy; err: SoundTy }
  | { tag: "fn"; isShell: boolean; params: SoundTy[]; retTy: SoundTy }
  | { tag: "brand"; name: string };

export type SoundVal =
  | { tag: "vInt"; val: string }
  | { tag: "vSafeInt"; val: number }
  | { tag: "vStr"; val: string }
  | { tag: "vBool"; val: boolean }
  | { tag: "vUnit" }
  | { tag: "vNone" }
  | { tag: "vSome"; val: SoundVal }
  | { tag: "vList"; elems: SoundVal[] }
  | { tag: "vRecord"; fields: [string, SoundVal][] }
  | { tag: "vAdt"; ctorTag: string; payload: SoundVal }
  | { tag: "vOk"; val: SoundVal }
  | { tag: "vErr"; val: SoundVal }
  | { tag: "vEffOk"; val: SoundVal }
  | { tag: "vEffFail"; val: SoundVal }
  | { tag: "vBrand"; name: string; raw: SoundVal }
  | { tag: "vClosure" };

function inferDynamicSoundVal(v: unknown): SoundVal {
  if (typeof v === "bigint") return { tag: "vInt", val: v.toString() };
  if (typeof v === "number") return { tag: "vSafeInt", val: normNumZero(Math.trunc(v)) };
  if (typeof v === "string") return { tag: "vStr", val: v };
  if (typeof v === "boolean") return { tag: "vBool", val: v };
  if (v === undefined) return { tag: "vUnit" };
  if (Array.isArray(v)) return { tag: "vList", elems: v.map(inferDynamicSoundVal) };
  if (typeof v === "object" && v !== null) {
    const fields: [string, SoundVal][] = Object.entries(v).map(([k, fv]) => [k, inferDynamicSoundVal(fv)]);
    return { tag: "vRecord", fields };
  }
  return { tag: "vUnit" };
}

/** Converts a runtime JS value into SoundTs canonical `Val` JSON guided by its Lean `SoundTy`. */
export function jsToSoundVal(ty: SoundTy, v: unknown): SoundVal {
  switch (ty.tag) {
    case "int": {
      const b = typeof v === "bigint" ? v : BigInt(Math.trunc(Number(v)));
      return { tag: "vInt", val: b.toString() };
    }
    case "safeInt": {
      const n = Number(v);
      return { tag: "vSafeInt", val: normNumZero(Math.trunc(n)) };
    }
    case "str":
      return { tag: "vStr", val: String(v) };
    case "bool":
      return { tag: "vBool", val: Boolean(v) };
    case "unit":
      return { tag: "vUnit" };
    case "option": {
      if (v === undefined || v === null) return { tag: "vNone" };
      return { tag: "vSome", val: jsToSoundVal(ty.elem, v) };
    }
    case "list": {
      if (!Array.isArray(v)) throw new Error(`Expected array for list, got ${typeof v}`);
      return { tag: "vList", elems: v.map((el) => jsToSoundVal(ty.elem, el)) };
    }
    case "record": {
      const obj = v as Record<string, unknown>;
      const typeMap = new Map(ty.fields);
      const outFields: [string, SoundVal][] = [];
      for (const k of Object.keys(obj)) {
        const fty = typeMap.get(k);
        outFields.push([k, fty ? jsToSoundVal(fty, obj[k]) : inferDynamicSoundVal(obj[k])]);
      }
      for (const [k, fty] of ty.fields) {
        if (!(k in obj)) {
          outFields.push([k, jsToSoundVal(fty, undefined)]);
        }
      }
      return { tag: "vRecord", fields: outFields };
    }
    case "adt": {
      const obj = v as { tag: string; value: unknown };
      const pair = ty.variants.find(([t]) => t === obj.tag);
      if (!pair) throw new Error(`Unknown ADT tag '${obj.tag}'`);
      return { tag: "vAdt", ctorTag: obj.tag, payload: jsToSoundVal(pair[1], obj.value) };
    }
    case "result": {
      const r = v as Result<unknown, unknown>;
      return r.tag === "ok"
        ? { tag: "vOk", val: jsToSoundVal(ty.ok, r.value) }
        : { tag: "vErr", val: jsToSoundVal(ty.err, r.error) };
    }
    case "effect": {
      const e = (typeof (v as Effect<unknown, unknown>)?.run === "function"
        ? (v as Effect<unknown, unknown>).run()
        : v) as EffectOutcome<unknown, unknown>;
      return e.tag === "effOk"
        ? { tag: "vEffOk", val: jsToSoundVal(ty.ok, e.value) }
        : { tag: "vEffFail", val: jsToSoundVal(ty.err, e.error) };
    }
    case "fn":
      return { tag: "vClosure" };
    case "brand": {
      if (typeof v === "bigint") return { tag: "vBrand", name: ty.name, raw: { tag: "vInt", val: v.toString() } };
      if (typeof v === "number") return { tag: "vBrand", name: ty.name, raw: { tag: "vSafeInt", val: normNumZero(Math.trunc(v)) } };
      if (typeof v === "string") return { tag: "vBrand", name: ty.name, raw: { tag: "vStr", val: v } };
      if (typeof v === "boolean") return { tag: "vBrand", name: ty.name, raw: { tag: "vBool", val: v } };
      throw new Error(`Unsupported branded runtime value for '${ty.name}': ${typeof v}`);
    }
  }
}
