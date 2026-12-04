// SoundTS v0.1 Stateless V8 Runtime Core
// Zero dependencies, Node.js 26 `erasableSyntaxOnly` compatible.
//
// Threat model: intact JS realm, unchecked (possibly untyped/cast-using) outer JS/TS callers.
// All runtime checks are 100% STATELESS (zero WeakSet caches, zero global tag registries):
// - `Shape`: structural descriptors (`str`, `big`, `bool`, `opt`, `record`, `brand`).
// - `Sealed(name, shape, pred)`: returns `{ name, shape, trySeal, seal }`.
//   Inside `*.sound.ts`, Lean restricts `.seal` to the owner module and tracks it in `Γ`.
//   At the JS boundary, `.seal` cannot forge past `boundary(...)` because `boundary` always
//   re-validates arguments from scratch via `validateAndFreeze` + each brand's real `pred`.
// - `boundary(argShapes, fn)`: validates + deep-clones + deep-freezes all incoming arguments
//   (throwing `TypeError` on contract violation) and deep-clones + deep-freezes the return value.

declare const SEALED_BRAND: unique symbol;
declare const SECRET_BRAND: unique symbol;
declare const SHAPE_TAG: unique symbol;

// Nominal private marker prevents `{ ...sealedObj }` spread forgery in TypeScript.
// `declare class` emits zero JS, satisfying `erasableSyntaxOnly`.
declare class SealedNominalMarker {
  private readonly __soundts_nominal: never;
}

export type SealedValue<Name extends string, T> = T &
  ([Extract<T, object>] extends [never] ? T : SealedNominalMarker) & {
    readonly [SEALED_BRAND]: { readonly [K in Name]: true };
  };

// Opaque phantom type for Reader-Free Negative Seals (Secrets):
// - Modeled as a branded `symbol` purely as a compile-time DX guard so `tsc` rejects carrier
//   assignment, `key + "x"`, template interpolation `` `${key}` ``, `key === "lit"`, and
//   cross-secret mixing. (Outer TS is unchecked; `String(key)`/`key.toString()`/`obj[key]` still
//   compile outside `*.sound.ts` and `typeof` at runtime is the erased primitive.)
// - NOT constructible from `T` without outer `Secret.conceal`.
// - Erased at runtime: the underlying JS value is the raw immutable primitive `T`.
export type SecretValue<Name extends string, T extends string | bigint | boolean> = symbol & {
  readonly [SECRET_BRAND]: { readonly name: Name; readonly carrier: T };
};

export interface Shape<out T> {
  readonly [SHAPE_TAG]: T;
}

export type InferShape<S> = S extends Shape<infer T> ? T : never;

export interface SealedBrand<Name extends string, T> {
  readonly name: Name;
  readonly shape: Shape<T>;
  readonly trySeal: (value: unknown) => SealedValue<Name, T> | undefined;
  readonly seal: (value: T) => SealedValue<Name, T>;
}

export interface SecretBrand<Name extends string, T extends string | bigint | boolean> {
  readonly name: Name;
  readonly shape: Shape<T>;
  readonly conceal: (value: T) => SecretValue<Name, T>;
  readonly reveal: (value: SecretValue<Name, T>) => T;
}

export type Infer<B> =
  B extends SealedBrand<infer Name, infer T>
    ? SealedValue<Name, T>
    : B extends SecretBrand<infer Name, infer T>
      ? SecretValue<Name, T>
      : never;

// --- Internal Immutable Descriptor Graphs (module-private) ---

type ShapeNode =
  | { readonly kind: "str" }
  | { readonly kind: "big" }
  | { readonly kind: "bool" }
  | { readonly kind: "opt"; readonly inner: ShapeNode }
  | { readonly kind: "record"; readonly fields: readonly (readonly [string, ShapeNode])[] }
  | { readonly kind: "brand"; readonly entry: BrandEntry };

interface BrandEntry {
  readonly name: string;
  readonly shape: ShapeNode;
  readonly pred: (v: unknown) => boolean;
}

const shapeVault = new WeakMap<object, ShapeNode>();
const brandVault = new WeakMap<object, BrandEntry>();
const secretVault = new WeakMap<object, ShapeNode>();
const FAIL = Symbol("SOUNDTS_VALIDATE_FAIL");

function registerShape<T>(node: ShapeNode): Shape<T> {
  const handle = Object.freeze({}) as Shape<T>;
  shapeVault.set(handle, node);
  return handle;
}

function getShapeNode(s: unknown, context: string): ShapeNode {
  if (typeof s !== "object" || s === null) {
    throw new TypeError(`${context}: expected a SoundTS Shape.`);
  }
  const node = shapeVault.get(s);
  if (!node) throw new TypeError(`${context}: unrecognized Shape descriptor.`);
  return node;
}

function isPlainObject(v: unknown): v is Record<string, unknown> {
  if (typeof v !== "object" || v === null || Array.isArray(v)) return false;
  const proto = Object.getPrototypeOf(v);
  return proto === Object.prototype || proto === null;
}

function defineFrozenProp(out: object, key: string, value: unknown): void {
  Object.defineProperty(out, key, {
    value,
    enumerable: true,
    writable: false,
    configurable: false,
  });
}

function validateAndFreeze(node: ShapeNode, input: unknown, active: WeakSet<object>): unknown {
  switch (node.kind) {
    case "str":
      return typeof input === "string" && input.isWellFormed() ? input : FAIL;
    case "big":
      return typeof input === "bigint" ? input : FAIL;
    case "bool":
      return typeof input === "boolean" ? input : FAIL;
    case "opt":
      return input === undefined ? undefined : validateAndFreeze(node.inner, input, active);
    case "record": {
      if (!isPlainObject(input) || active.has(input)) return FAIL;
      if (Object.getOwnPropertySymbols(input).length > 0) return FAIL;
      const ownNames = Object.getOwnPropertyNames(input);
      if (ownNames.length !== node.fields.length) return FAIL;
      active.add(input);
      try {
        const out: Record<string, unknown> = {};
        for (const [key, fieldNode] of node.fields) {
          const desc = Object.getOwnPropertyDescriptor(input, key);
          if (!desc || !("value" in desc) || !desc.enumerable) return FAIL;
          const v = validateAndFreeze(fieldNode, desc.value, active);
          if (v === FAIL) return FAIL;
          defineFrozenProp(out, key, v);
        }
        return Object.freeze(out);
      } finally {
        active.delete(input);
      }
    }
    case "brand": {
      const frozen = validateAndFreeze(node.entry.shape, input, active);
      if (frozen === FAIL) return FAIL;
      return node.entry.pred(frozen) === true ? frozen : FAIL;
    }
  }
}

function cloneAndFreezeValue(input: unknown, active: WeakSet<object>): unknown {
  if (input === undefined || typeof input === "boolean" || typeof input === "bigint") {
    return input;
  }
  if (typeof input === "string") {
    if (!input.isWellFormed()) {
      throw new TypeError("SoundTS runtime: string contains lone UTF-16 surrogates.");
    }
    return input;
  }
  if (isPlainObject(input)) {
    if (active.has(input)) {
      throw new TypeError("SoundTS runtime: cyclic object is not allowed.");
    }
    if (Object.getOwnPropertySymbols(input).length > 0) {
      throw new TypeError("SoundTS runtime: symbol properties are not allowed.");
    }
    active.add(input);
    try {
      const out: Record<string, unknown> = {};
      for (const key of Object.getOwnPropertyNames(input)) {
        if (key === "__proto__") {
          throw new TypeError("SoundTS runtime: '__proto__' field is forbidden.");
        }
        const desc = Object.getOwnPropertyDescriptor(input, key);
        if (!desc || !("value" in desc) || !desc.enumerable) {
          throw new TypeError(`SoundTS runtime: non-data or non-enumerable property '${key}'.`);
        }
        defineFrozenProp(out, key, cloneAndFreezeValue(desc.value, active));
      }
      return Object.freeze(out);
    } finally {
      active.delete(input);
    }
  }
  throw new TypeError("SoundTS runtime: unsupported value at SoundTS boundary.");
}

// --- Public API: Shape, Sealed, boundary ---

export const Shape = Object.freeze({
  str: registerShape<string>({ kind: "str" }),
  big: registerShape<bigint>({ kind: "big" }),
  bool: registerShape<boolean>({ kind: "bool" }),

  opt<T>(inner: Shape<T>): Shape<T | undefined> {
    const innerNode = getShapeNode(inner, "Shape.opt");
    if (innerNode.kind === "opt") {
      throw new TypeError("Shape.opt: nested Shape.opt(Shape.opt(...)) is not allowed.");
    }
    return registerShape<T | undefined>({ kind: "opt", inner: innerNode });
  },

  record<const Fields extends Record<string, Shape<any>>>(
    fields: Fields,
  ): Shape<{ readonly [K in keyof Fields]: InferShape<Fields[K]> }> {
    if (!isPlainObject(fields) || Object.getOwnPropertySymbols(fields).length > 0) {
      throw new TypeError("Shape.record: fields must be a plain object.");
    }
    const entries: [string, ShapeNode][] = [];
    for (const key of Object.getOwnPropertyNames(fields)) {
      if (key === "__proto__") {
        throw new TypeError("Shape.record: '__proto__' field is forbidden.");
      }
      const desc = Object.getOwnPropertyDescriptor(fields, key);
      if (!desc || !("value" in desc) || !desc.enumerable) {
        throw new TypeError(`Shape.record: field '${key}' must be an enumerable data property.`);
      }
      entries.push([key, getShapeNode(desc.value, `Shape.record.${key}`)]);
    }
    return registerShape({ kind: "record", fields: Object.freeze(entries) });
  },

  brand<Name extends string, T>(brand: SealedBrand<Name, T>): Shape<SealedValue<Name, T>> {
    if (typeof brand !== "object" || brand === null) {
      throw new TypeError("Shape.brand: expected a Sealed brand.");
    }
    const entry = brandVault.get(brand);
    if (!entry) throw new TypeError("Shape.brand: unrecognized brand object.");
    return registerShape<SealedValue<Name, T>>({ kind: "brand", entry });
  },

  secret<Name extends string, T extends string | bigint | boolean>(
    secret: SecretBrand<Name, T>,
  ): Shape<SecretValue<Name, T>> {
    if (typeof secret !== "object" || secret === null) {
      throw new TypeError("Shape.secret: expected a Secret descriptor.");
    }
    const node = secretVault.get(secret);
    if (!node) throw new TypeError("Shape.secret: unrecognized Secret object.");
    return registerShape<SecretValue<Name, T>>(node);
  },
});

export function Sealed<const Name extends string, T>(
  name: Name,
  shape: Shape<T>,
  pred: (value: T) => boolean,
): SealedBrand<Name, T> {
  if (typeof name !== "string" || name.length === 0 || !name.isWellFormed()) {
    throw new TypeError("Sealed: brand name must be a non-empty well-formed string.");
  }
  const shapeNode = getShapeNode(shape, `Sealed(${name})`);
  if (shapeNode.kind === "opt") {
    throw new TypeError(`Sealed(${name}): brand carrier cannot be optional (Shape.opt).`);
  }
  if (typeof pred !== "function") {
    throw new TypeError(`Sealed(${name}): predicate must be a function.`);
  }
  const entry: BrandEntry = Object.freeze({
    name,
    shape: shapeNode,
    pred: pred as (v: unknown) => boolean,
  });
  const brandNode: ShapeNode = Object.freeze({ kind: "brand", entry });
  const brand: SealedBrand<Name, T> = Object.freeze({
    name,
    shape,
    trySeal(value: unknown): SealedValue<Name, T> | undefined {
      const res = validateAndFreeze(brandNode, value, new WeakSet());
      return res === FAIL ? undefined : (res as SealedValue<Name, T>);
    },
    seal(value: T): SealedValue<Name, T> {
      return value as SealedValue<Name, T>;
    },
  });
  brandVault.set(brand, entry);
  return brand;
}

export function Secret<const Name extends string, T extends string | bigint | boolean>(
  name: Name,
  shape: Shape<T>,
): SecretBrand<Name, T> {
  if (typeof name !== "string" || name.length === 0 || !name.isWellFormed()) {
    throw new TypeError("Secret: secret name must be a non-empty well-formed string.");
  }
  const shapeNode = getShapeNode(shape, `Secret(${name})`);
  if (shapeNode.kind !== "str" && shapeNode.kind !== "big" && shapeNode.kind !== "bool") {
    throw new TypeError(`Secret(${name}): secret carrier must be a primitive Shape (str, big, or bool).`);
  }
  const secret: SecretBrand<Name, T> = Object.freeze({
    name,
    shape,
    conceal(value: T): SecretValue<Name, T> {
      const checked = validateAndFreeze(shapeNode, value, new WeakSet());
      if (checked === FAIL) {
        throw new TypeError(`Secret(${name}).conceal: value failed primitive carrier validation.`);
      }
      return checked as unknown as SecretValue<Name, T>;
    },
    reveal(value: SecretValue<Name, T>): T {
      return value as unknown as T;
    },
  });
  secretVault.set(secret, shapeNode);
  return secret;
}

export function boundary<const Shapes extends readonly Shape<any>[], R>(
  argShapes: Shapes,
  fn: (...args: { [K in keyof Shapes]: InferShape<Shapes[K]> }) => R,
): (...args: { [K in keyof Shapes]: InferShape<Shapes[K]> }) => R {
  if (!Array.isArray(argShapes)) {
    throw new TypeError("boundary: argShapes must be an array of Shape descriptors.");
  }
  if (typeof fn !== "function") {
    throw new TypeError("boundary: second argument must be a function.");
  }
  const nodes = argShapes.map((s, idx) => getShapeNode(s, `boundary.arg[${idx}]`));
  return ((...args: unknown[]): R => {
    if (args.length !== nodes.length) {
      throw new TypeError(
        `SoundTS boundary: expected ${nodes.length} argument(s), got ${args.length}.`,
      );
    }
    const validated: unknown[] = new Array(nodes.length);
    for (let i = 0; i < nodes.length; i++) {
      const v = validateAndFreeze(nodes[i]!, args[i], new WeakSet());
      if (v === FAIL) {
        throw new TypeError(`SoundTS boundary: argument ${i} failed runtime contract validation.`);
      }
      validated[i] = v;
    }
    const result = (fn as (...a: unknown[]) => R)(...validated);
    return cloneAndFreezeValue(result, new WeakSet()) as R;
  }) as (...args: { [K in keyof Shapes]: InferShape<Shapes[K]> }) => R;
}
