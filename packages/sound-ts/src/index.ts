// SoundTS Stateless V8 Runtime Core
// Zero dependencies, Node.js 26 `erasableSyntaxOnly` compatible.
//
// Threat model: intact JS realm, unchecked (possibly untyped/cast-using) outer JS/TS callers.
// All runtime checks are 100% STATELESS (zero WeakSet caches, zero global tag registries):
// - `Shape`: structural descriptors (`str`, `big`, `bool`, `enum`, `opt`, `record`, `union`, `secret`, `refined`).
// - `Brand(name, shape)`  `(owner, all)`:   transparent carrier + nominal marker; `wrap` returns `v` erased.
// - `Opaque(name, shape)` `(owner, owner)`: opaque phantom type; `wrap`/`unwrap` return `v` erased.
// - `Secret(name, shape)` `(none, none)`:   unowned secret; `conceal`/`reveal` only in outer JS/TS.
// - `Refined<T, _Ens, _Req?>`: 0-byte erasable type mark unifying value/record/Opaque refinements
//   (Σ-types) and function post/pre-conditions (Π-types, including `boundary` functions).
// - `Data<T>`: 0-byte recursive DeepReadonly type helper preserving `Brand`/`Opaque`/`Secret`
//   phantom markers and functions while deep-marking every plain record/union/array `readonly`.
// - `boundary(argShapes, fn)`: validates + deep-clones + deep-freezes all incoming arguments
//   (throwing `TypeError` on contract violation) and deep-clones + deep-freezes the return value.

declare const BRAND_TAG: unique symbol;
declare const OPAQUE_BRAND: unique symbol;
declare const SECRET_BRAND: unique symbol;
declare const SHAPE_TAG: unique symbol;

// Nominal private marker prevents `{ ...brandedObj }` spread forgery in TypeScript.
// `declare class` emits zero JS, satisfying `erasableSyntaxOnly`.
declare class BrandNominalMarker {
  private readonly __soundts_nominal: never;
}

export type BrandValue<Name extends string, T> = T &
  ([Extract<T, object>] extends [never] ? T : BrandNominalMarker) & {
    readonly [BRAND_TAG]: { readonly [K in Name]: true };
  };

// Opaque phantom type for Bi-Sealed ADTs (`Opaque`, `(owner, owner)`):
// - Modeled as a branded `symbol` so `tsc` blocks `userId + "x"`, `userId === orderId`,
//   `userId === "lit"`, template interpolation, record field access, and raw carrier assignment
//   without explicit `.unwrap(v)`.
// - Erased at runtime: `wrap` and `unwrap` return `v` unchanged.
export type OpaqueValue<Name extends string, T> = symbol & {
  readonly [OPAQUE_BRAND]: { readonly name: Name; readonly carrier: T };
};

// Opaque phantom type for Reader-Free Negative Seals (`Secret`, `(none, none)`):
// - NOT constructible or readable inside `*.sound.ts`; `conceal`/`reveal` live only in outer JS/TS.
// - Erased at runtime: the underlying JS value is the raw immutable primitive `T`.
export type SecretValue<Name extends string, T extends string | bigint | boolean> = symbol & {
  readonly [SECRET_BRAND]: { readonly name: Name; readonly carrier: T };
};

export interface Shape<out T> {
  readonly [SHAPE_TAG]: T;
}

export type InferShape<S> = S extends Shape<infer T> ? T : never;

export type UnionFromVariants<
  Disc extends string,
  V extends Record<string, Shape<Record<string, unknown>>>,
> = {
  [K in keyof V & string]: { readonly [D in Disc]: K } & InferShape<V[K]>;
}[keyof V & string];

export interface TransparentBrand<Name extends string, T> {
  readonly name: Name;
  readonly shape: Shape<T>;
  readonly wrap: (value: T) => BrandValue<Name, T>;
}

export interface OpaqueBrand<Name extends string, T> {
  readonly name: Name;
  readonly shape: Shape<T>;
  readonly wrap: (value: T) => OpaqueValue<Name, T>;
  readonly unwrap: (value: OpaqueValue<Name, T>) => T;
}

export interface SecretBrand<Name extends string, T extends string | bigint | boolean> {
  readonly name: Name;
  readonly shape: Shape<T>;
  readonly conceal: (value: T) => SecretValue<Name, T>;
  readonly reveal: (value: SecretValue<Name, T>) => T;
}

export type Infer<B> =
  B extends OpaqueBrand<infer Name, infer T>
    ? OpaqueValue<Name, T>
    : B extends TransparentBrand<infer Name, infer T>
      ? BrandValue<Name, T>
      : B extends SecretBrand<infer Name, infer T>
        ? SecretValue<Name, T>
        : never;

type PostPred<T> =
  [T] extends [(...args: infer A) => infer R]
    ? ((...args: [...A, R]) => boolean) | undefined
    : (value: T) => boolean;
type PrePred<T> =
  [T] extends [(...args: infer A) => unknown]
    ? (...args: A) => boolean
    : never;

export type Refined<
  T,
  _Ens extends PostPred<T>,
  _Req extends PrePred<T> = PrePred<T>,
> = T;

export type Data<T> =
  T extends
    | { readonly [BRAND_TAG]: unknown }
    | { readonly [OPAQUE_BRAND]: unknown }
    | { readonly [SECRET_BRAND]: unknown }
    ? T
    : T extends (...args: any[]) => any
      ? T
      : T extends readonly (infer E)[]
        ? readonly Data<E>[]
        : T extends object
          ? { readonly [K in keyof T]: Data<T[K]> }
          : T;

// --- Internal Immutable Descriptor Graphs (module-private) ---

type ShapeNode =
  | { readonly kind: "str" }
  | { readonly kind: "big" }
  | { readonly kind: "bool" }
  | { readonly kind: "enum"; readonly lits: ReadonlySet<string> }
  | { readonly kind: "opt"; readonly inner: ShapeNode }
  | { readonly kind: "record"; readonly fields: readonly (readonly [string, ShapeNode])[] }
  | {
      readonly kind: "union";
      readonly disc: string;
      readonly variants: ReadonlyMap<string, readonly (readonly [string, ShapeNode])[]>;
    }
  | { readonly kind: "refined"; readonly inner: ShapeNode; readonly pred: (v: unknown) => boolean };

const shapeVault = new WeakMap<object, ShapeNode>();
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
    case "enum":
      return typeof input === "string" && input.isWellFormed() && node.lits.has(input)
        ? input
        : FAIL;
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
    case "union": {
      if (!isPlainObject(input) || active.has(input)) return FAIL;
      if (Object.getOwnPropertySymbols(input).length > 0) return FAIL;
      const discDesc = Object.getOwnPropertyDescriptor(input, node.disc);
      if (!discDesc || !("value" in discDesc) || !discDesc.enumerable) return FAIL;
      const tag = discDesc.value;
      if (typeof tag !== "string" || !tag.isWellFormed()) return FAIL;
      const variantFields = node.variants.get(tag);
      if (!variantFields) return FAIL;
      const ownNames = Object.getOwnPropertyNames(input);
      if (ownNames.length !== variantFields.length + 1) return FAIL;
      active.add(input);
      try {
        const out: Record<string, unknown> = {};
        defineFrozenProp(out, node.disc, tag);
        for (const [key, fieldNode] of variantFields) {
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
    case "refined": {
      const frozen = validateAndFreeze(node.inner, input, active);
      if (frozen === FAIL) return FAIL;
      return node.pred(frozen) === true ? frozen : FAIL;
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

// --- Public API: Shape, Brand, Opaque, Secret, boundary ---

export const Shape = Object.freeze({
  str: registerShape<string>({ kind: "str" }),
  big: registerShape<bigint>({ kind: "big" }),
  bool: registerShape<boolean>({ kind: "bool" }),

  enum<const Lits extends readonly [string, string, ...string[]]>(
    lits: Lits,
  ): Shape<Lits[number]> {
    if (!Array.isArray(lits) || lits.length < 2) {
      throw new TypeError("Shape.enum: requires an array of at least 2 distinct string literals.");
    }
    const set = new Set<string>();
    for (let i = 0; i < lits.length; i++) {
      const desc = Object.getOwnPropertyDescriptor(lits, i);
      if (!desc || !("value" in desc) || !desc.enumerable) {
        throw new TypeError("Shape.enum: elements must be enumerable data properties.");
      }
      const lit = desc.value;
      if (typeof lit !== "string" || !lit.isWellFormed()) {
        throw new TypeError("Shape.enum: all literals must be well-formed strings.");
      }
      if (set.has(lit)) {
        throw new TypeError(`Shape.enum: duplicate literal '${lit}'.`);
      }
      set.add(lit);
    }
    return registerShape<Lits[number]>({ kind: "enum", lits: set });
  },

  opt<T>(inner: Shape<T>): Shape<T | undefined> {
    const innerNode = getShapeNode(inner, "Shape.opt");
    if (unwrapRefinedNode(innerNode).kind === "opt") {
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

  union<
    const Disc extends string,
    const V extends Record<string, Shape<Record<string, unknown>>>,
  >(discriminant: Disc, variants: V): Shape<UnionFromVariants<Disc, V>> {
    if (
      typeof discriminant !== "string" ||
      discriminant.length === 0 ||
      !discriminant.isWellFormed() ||
      discriminant === "__proto__"
    ) {
      throw new TypeError(
        "Shape.union: discriminant must be a non-empty well-formed string (and not '__proto__').",
      );
    }
    if (!isPlainObject(variants) || Object.getOwnPropertySymbols(variants).length > 0) {
      throw new TypeError("Shape.union: variants must be a plain object.");
    }
    const ownNames = Object.getOwnPropertyNames(variants);
    if (ownNames.length < 2) {
      throw new TypeError("Shape.union: requires at least 2 variants.");
    }
    const variantMap = new Map<string, readonly (readonly [string, ShapeNode])[]>();
    for (const tag of ownNames) {
      if (tag === "__proto__") {
        throw new TypeError("Shape.union: '__proto__' variant tag is forbidden.");
      }
      if (!tag.isWellFormed()) {
        throw new TypeError("Shape.union: variant tags must be well-formed strings.");
      }
      const desc = Object.getOwnPropertyDescriptor(variants, tag);
      if (!desc || !("value" in desc) || !desc.enumerable) {
        throw new TypeError(`Shape.union: variant '${tag}' must be an enumerable data property.`);
      }
      const vNode = getShapeNode(desc.value, `Shape.union.${tag}`);
      if (vNode.kind !== "record") {
        throw new TypeError(`Shape.union: variant '${tag}' must be a Shape.record descriptor.`);
      }
      for (const [fieldKey] of vNode.fields) {
        if (fieldKey === discriminant) {
          throw new TypeError(
            `Shape.union: variant '${tag}' payload cannot shadow discriminant '${discriminant}'.`,
          );
        }
      }
      variantMap.set(tag, vNode.fields);
    }
    return registerShape<UnionFromVariants<Disc, V>>({
      kind: "union",
      disc: discriminant,
      variants: variantMap,
    });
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

  refined<T>(inner: Shape<T>, pred: (value: T) => boolean): Shape<T> {
    const innerNode = getShapeNode(inner, "Shape.refined");
    if (typeof pred !== "function") {
      throw new TypeError("Shape.refined: predicate must be a function.");
    }
    return registerShape<T>({
      kind: "refined",
      inner: innerNode,
      pred: pred as (v: unknown) => boolean,
    });
  },
});

function unwrapRefinedNode(node: ShapeNode): ShapeNode {
  let cur = node;
  while (cur.kind === "refined") cur = cur.inner;
  return cur;
}

export function Brand<const Name extends string, T>(
  name: Name,
  shape: Shape<T>,
): TransparentBrand<Name, T> {
  if (typeof name !== "string" || name.length === 0 || !name.isWellFormed()) {
    throw new TypeError("Brand: name must be a non-empty well-formed string.");
  }
  const shapeNode = getShapeNode(shape, `Brand(${name})`);
  if (unwrapRefinedNode(shapeNode).kind === "opt") {
    throw new TypeError(`Brand(${name}): carrier cannot be optional (Shape.opt).`);
  }
  return Object.freeze({
    name,
    shape,
    wrap(value: T): BrandValue<Name, T> {
      return value as BrandValue<Name, T>;
    },
  });
}

export function Opaque<const Name extends string, T>(
  name: Name,
  shape: Shape<T>,
): OpaqueBrand<Name, T> {
  if (typeof name !== "string" || name.length === 0 || !name.isWellFormed()) {
    throw new TypeError("Opaque: name must be a non-empty well-formed string.");
  }
  const shapeNode = getShapeNode(shape, `Opaque(${name})`);
  if (unwrapRefinedNode(shapeNode).kind === "opt") {
    throw new TypeError(`Opaque(${name}): carrier cannot be optional (Shape.opt).`);
  }
  return Object.freeze({
    name,
    shape,
    wrap(value: T): OpaqueValue<Name, T> {
      return value as unknown as OpaqueValue<Name, T>;
    },
    unwrap(value: OpaqueValue<Name, T>): T {
      return value as unknown as T;
    },
  });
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
