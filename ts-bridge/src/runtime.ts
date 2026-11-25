// Runtime library for the SoundTs verified TypeScript subset (`ts_mini` + Effect/FFI)
// Compatible with both `tsc --strict` and Node 24 native TypeScript execution.

export type Result<T, E> =
  | { readonly tag: "ok"; readonly value: T }
  | { readonly tag: "err"; readonly error: E };

export function ok<T, E = string>(value: T): Result<T, E> {
  return { tag: "ok", value };
}

export function err<T, E = string>(error: E): Result<T, E> {
  return { tag: "err", error };
}

export function matchResult<T, E, R>(
  res: Result<T, E>,
  onOk: (v: T) => R,
  onErr: (e: E) => R,
): R {
  return res.tag === "ok" ? onOk(res.value) : onErr(res.error);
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

/** Integer Euclidean division matching Lean 4 `Int.div` (`Int.ediv`). */
export function safeDiv(a: number, b: number): Result<number, string> {
  if (b === 0) return err("division_by_zero");
  const absB = Math.abs(b);
  const rem = ((a % absB) + absB) % absB;
  const q = (a - rem) / b;
  return ok(q === 0 ? 0 : q);
}

export type SoundTy =
  | { tag: "int" }
  | { tag: "str" }
  | { tag: "bool" }
  | { tag: "unit" }
  | { tag: "list"; elem: SoundTy }
  | { tag: "record"; fields: [string, SoundTy][] }
  | { tag: "adt"; variants: [string, SoundTy][] }
  | { tag: "result"; ok: SoundTy; err: SoundTy }
  | { tag: "effect"; ok: SoundTy; err: SoundTy }
  | { tag: "brand"; name: string };

export type SoundVal =
  | { tag: "vInt"; val: number }
  | { tag: "vStr"; val: string }
  | { tag: "vBool"; val: boolean }
  | { tag: "vUnit" }
  | { tag: "vList"; elems: SoundVal[] }
  | { tag: "vRecord"; fields: [string, SoundVal][] }
  | { tag: "vAdt"; ctorTag: string; payload: SoundVal }
  | { tag: "vOk"; val: SoundVal }
  | { tag: "vErr"; val: SoundVal }
  | { tag: "vEffOk"; val: SoundVal }
  | { tag: "vEffFail"; val: SoundVal }
  | { tag: "vBrand"; name: string; raw: SoundVal };

/** Converts a runtime JS value into SoundTs canonical `Val` JSON guided by its Lean `SoundTy`. */
export function jsToSoundVal(ty: SoundTy, v: unknown): SoundVal {
  switch (ty.tag) {
    case "int": {
      const n = Number(v);
      return { tag: "vInt", val: n === 0 ? 0 : Math.trunc(n) };
    }
    case "str":
      return { tag: "vStr", val: String(v) };
    case "bool":
      return { tag: "vBool", val: Boolean(v) };
    case "unit":
      return { tag: "vUnit" };
    case "list": {
      if (!Array.isArray(v)) throw new Error(`Expected array for list, got ${typeof v}`);
      return { tag: "vList", elems: v.map((el) => jsToSoundVal(ty.elem, el)) };
    }
    case "record": {
      const obj = v as Record<string, unknown>;
      return {
        tag: "vRecord",
        fields: ty.fields.map(([k, fty]) => [k, jsToSoundVal(fty, obj[k])]),
      };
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
    case "brand": {
      if (typeof v === "number") return { tag: "vBrand", name: ty.name, raw: { tag: "vInt", val: v === 0 ? 0 : Math.trunc(v) } };
      if (typeof v === "string") return { tag: "vBrand", name: ty.name, raw: { tag: "vStr", val: v } };
      if (typeof v === "boolean") return { tag: "vBrand", name: ty.name, raw: { tag: "vBool", val: v } };
      throw new Error(`Unsupported branded runtime value for '${ty.name}': ${typeof v}`);
    }
  }
}
