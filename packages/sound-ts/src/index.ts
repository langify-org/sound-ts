// SoundTS Stateless V8 Runtime Core
// Zero dependencies, Node.js 26 `erasableSyntaxOnly` compatible.
//
// Threat model: intact JS realm, unchecked (possibly untyped/cast-using) outer JS/TS callers.
// All runtime checks are 100% STATELESS (zero WeakSet caches, zero global tag registries):
// - `Shape`: structural descriptors (`str`, `big`, `bool`, `enum`, `opt`, `list`, `record`, `union`, `secret`, `refined`).
// - `Brand(name, shape)`  `(owner, all)`:   transparent carrier + nominal marker; `wrap` returns `v` erased.
// - `Opaque(name, shape)` `(owner, owner)`: opaque phantom type; `wrap`/`unwrap` return `v` erased.
// - `Secret(name, shape)` `(none, none)`:   unowned secret; `conceal`/`reveal` only in outer JS/TS.
// - `Refined<T, _Ens, _Req?>`: 0-byte erasable type mark unifying value/record/Opaque refinements
//   (Σ-types) and function post/pre-conditions (Π-types, including `boundary` functions).
// - `Data<T>`: 0-byte recursive DeepReadonly type helper preserving `Brand`/`Opaque`/`Secret`
//   phantom markers and functions while deep-marking every plain record/union/array `readonly`.
// - `boundary(argShapes, fn)`: validates + deep-clones + deep-freezes all incoming arguments
//   (throwing `TypeError` on contract violation) and deep-clones + deep-freezes the return value.

// Duplicate-realm load guard: boolean sentinel ONLY (NEVER store any WeakMap vault on globalThis).
const RUNTIME_LOADED_FLAG = Symbol.for("sound-ts.runtime.loaded.v1");
const realmGlobal = globalThis as Record<PropertyKey, unknown>;
if (realmGlobal[RUNTIME_LOADED_FLAG] === true) {
  throw new Error(
    "SoundTS runtime loaded twice in the same JS realm (duplicate 'sound-ts' instance detected). Deduplicate 'sound-ts' so WeakMap vaults are never split.",
  );
}
Object.defineProperty(realmGlobal, RUNTIME_LOADED_FLAG, {
  value: true,
  writable: false,
  enumerable: false,
  configurable: false,
});

declare const BRAND_TAG: unique symbol;
declare const OPAQUE_BRAND: unique symbol;
declare const SECRET_BRAND: unique symbol;
declare const SHAPE_TAG: unique symbol;
declare const CAP_SHAPE_TAG: unique symbol;
declare const RES_SHAPE_TAG: unique symbol;
declare const CAP_RECORD_SHAPE_TAG: unique symbol;
declare const EFF_CAP: unique symbol;
declare const EFF_VAL: unique symbol;
declare const RES_NAME: unique symbol;
declare const RES_ARG: unique symbol;
declare const RES_HANDLE: unique symbol;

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

export interface CapShape<out Name extends string, out Res> {
  readonly [CAP_SHAPE_TAG]: { readonly name: Name; readonly res: Res };
}

export interface ResShape<out Name extends string, out Handle> {
  readonly [RES_SHAPE_TAG]: { readonly name: Name; readonly handle: Handle };
}

export type CapSlotShape =
  | CapShape<string, any>
  | ResShape<string, any>
  | CapRecordShape<any>;

export interface CapRecordShape<out Fields extends Record<string, CapSlotShape>> {
  readonly [CAP_RECORD_SHAPE_TAG]: Fields;
}

export type BoundaryShape = Shape<any> | CapSlotShape;

export type SafeParseResult<T> =
  | { readonly ok: true; readonly value: T }
  | { readonly ok: false; readonly error: string };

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

export type List<T> = readonly T[];

export type Data<T> =
  T extends
    | { readonly [BRAND_TAG]: unknown }
    | { readonly [OPAQUE_BRAND]: unknown }
    | { readonly [SECRET_BRAND]: unknown }
    | { readonly [EFF_CAP]: unknown }
    | { readonly [RES_NAME]: unknown }
    ? T
    : T extends (...args: any[]) => any
      ? T
      : T extends readonly (infer E)[]
        ? readonly Data<E>[]
        : T extends object
          ? { readonly [K in keyof T]: Data<T[K]> }
          : T;

// --- Phantom Algebraic Effect Types (0 runtime bytes, erasableSyntaxOnly) ---

export interface Eff<Cap extends string, A> {
  readonly [EFF_CAP]: Cap;
  readonly [EFF_VAL]: A;
  [Symbol.iterator](): Generator<Eff<Cap, A>, A, any>;
}

export type EffYield<Y> = Y extends Eff<infer C, any> ? C : never;

export type Capability<Cap extends string, Arg, Res> = (arg: Arg) => Eff<Cap, Res>;

export interface Resource<ResName extends string, Arg, Handle> {
  readonly [RES_NAME]: ResName;
  readonly [RES_ARG]: Arg;
  readonly [RES_HANDLE]: Handle;
}

export type CapArg =
  | Capability<string, any, any>
  | Resource<string, any, any>
  | { readonly [key: string]: CapArg };

export type EffRunResult<A> =
  | { readonly kind: "ok"; readonly value: A }
  | { readonly kind: "err"; readonly reason: string };

export type EffTraceEvent =
  | { readonly kind: "ext"; readonly name: string; readonly arg: unknown; readonly resp: unknown }
  | { readonly kind: "acquire"; readonly resource: string; readonly handle: unknown }
  | { readonly kind: "release"; readonly resource: string; readonly handle: unknown };

export interface EffTraceOptions {
  readonly mode?: "sequential" | "concurrent";
}

// --- Internal Immutable Descriptor Graphs (module-private) ---

type ShapeNode =
  | { readonly kind: "str" }
  | { readonly kind: "big" }
  | { readonly kind: "bool" }
  | { readonly kind: "enum"; readonly lits: ReadonlySet<string> }
  | { readonly kind: "opt"; readonly inner: ShapeNode }
  | { readonly kind: "list"; readonly elem: ShapeNode }
  | { readonly kind: "record"; readonly fields: readonly (readonly [string, ShapeNode])[] }
  | {
      readonly kind: "union";
      readonly disc: string;
      readonly variants: ReadonlyMap<string, readonly (readonly [string, ShapeNode])[]>;
    }
  | { readonly kind: "secret"; readonly name: string; readonly inner: ShapeNode }
  | { readonly kind: "refined"; readonly inner: ShapeNode; readonly pred: (v: unknown) => boolean };

type SecretShapeNode = Extract<ShapeNode, { readonly kind: "secret" }>;

type CapShapeNode =
  | { readonly kind: "cap"; readonly name: string; readonly resNode: ShapeNode }
  | { readonly kind: "res"; readonly name: string; readonly handleNode: ShapeNode }
  | { readonly kind: "capRecord"; readonly fields: readonly (readonly [string, CapShapeNode])[] };

interface CapMeta {
  readonly name: string;
  readonly resNode: ShapeNode;
}

interface ResNode {
  readonly name: string;
  readonly handleNode: ShapeNode;
  readonly acquire: (arg: unknown) => unknown | Promise<unknown>;
  readonly release: (handle: unknown) => void | Promise<void>;
}

type EffNode =
  | { readonly kind: "pure"; readonly value: unknown }
  | { readonly kind: "fail"; readonly reason: string }
  | {
      readonly kind: "ext";
      readonly name: string;
      readonly arg: unknown;
      readonly resNode: ShapeNode;
      readonly handler: (arg: unknown) => unknown | Promise<unknown>;
    }
  | { readonly kind: "bind"; readonly m: Eff<string, unknown>; readonly k: (v: unknown) => Eff<string, unknown> }
  | { readonly kind: "par"; readonly left: Eff<string, unknown>; readonly right: Eff<string, unknown> }
  | {
      readonly kind: "bracket";
      readonly res: ResNode;
      readonly arg: unknown;
      readonly use: (handle: unknown) => Eff<string, unknown>;
    }
  | { readonly kind: "gen"; readonly factory: () => Generator<Eff<string, unknown>, unknown, any> }
  | {
      readonly kind: "forEach";
      readonly items: readonly unknown[];
      readonly fn: (item: unknown) => Eff<string, unknown>;
    };

const shapeVault = new WeakMap<object, ShapeNode>();
const capShapeVault = new WeakMap<object, CapShapeNode>();
const secretVault = new WeakMap<object, SecretShapeNode>();
const capVault = new WeakMap<Function, CapMeta>();
const resVault = new WeakMap<object, ResNode>();
const effVault = new WeakMap<object, EffNode>();
const FAIL = Symbol("SOUNDTS_VALIDATE_FAIL");

interface ValidateFailBox {
  detail: string;
}

const IDENT_KEY_RE = /^[A-Za-z_$][A-Za-z0-9_$]*$/;

function formatFieldPath(base: string, key: string): string {
  return IDENT_KEY_RE.test(key) ? `${base}.${key}` : `${base}[${JSON.stringify(key)}]`;
}

function describeReceivedKind(v: unknown): string {
  if (v === null) return "null";
  if (v === undefined) return "undefined";
  if (Array.isArray(v)) return "array";
  return typeof v;
}

function describeStringSet(items: Iterable<string>): string {
  const arr = [...items];
  const shown = arr.slice(0, 6).map((s) => JSON.stringify(s));
  return arr.length > 6 ? `${shown.join(" | ")} | ...` : shown.join(" | ");
}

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

function registerCapShape<T extends object>(node: CapShapeNode): T {
  const handle = Object.freeze({}) as T;
  capShapeVault.set(handle, node);
  return handle;
}

function getCapShapeNode(s: unknown, context: string): CapShapeNode {
  if (typeof s !== "object" || s === null) {
    throw new TypeError(`${context}: expected a SoundTS CapShape, ResShape, or CapRecordShape.`);
  }
  const node = capShapeVault.get(s);
  if (!node) throw new TypeError(`${context}: unrecognized capability/resource Shape descriptor.`);
  return node;
}

function recordFieldsEqual(
  a: readonly (readonly [string, ShapeNode])[],
  b: readonly (readonly [string, ShapeNode])[],
): boolean {
  if (a.length !== b.length) return false;
  const mapB = new Map<string, ShapeNode>();
  for (const [k, v] of b) {
    mapB.set(k, v);
  }
  if (mapB.size !== a.length) return false;
  for (const [k, va] of a) {
    const vb = mapB.get(k);
    if (!vb || !shapeNodesEqual(va, vb)) return false;
  }
  return true;
}

function shapeNodesEqual(a: ShapeNode, b: ShapeNode): boolean {
  if (a === b) return true;
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "str":
    case "big":
    case "bool":
      return true;
    case "enum": {
      const bEnum = b as Extract<ShapeNode, { readonly kind: "enum" }>;
      if (a.lits.size !== bEnum.lits.size) return false;
      for (const lit of a.lits) {
        if (!bEnum.lits.has(lit)) return false;
      }
      return true;
    }
    case "opt": {
      const bOpt = b as Extract<ShapeNode, { readonly kind: "opt" }>;
      return shapeNodesEqual(a.inner, bOpt.inner);
    }
    case "list": {
      const bList = b as Extract<ShapeNode, { readonly kind: "list" }>;
      return shapeNodesEqual(a.elem, bList.elem);
    }
    case "record": {
      const bRec = b as Extract<ShapeNode, { readonly kind: "record" }>;
      return recordFieldsEqual(a.fields, bRec.fields);
    }
    case "union": {
      const bUnion = b as Extract<ShapeNode, { readonly kind: "union" }>;
      if (a.disc !== bUnion.disc || a.variants.size !== bUnion.variants.size) return false;
      for (const [tag, aFields] of a.variants) {
        const bFields = bUnion.variants.get(tag);
        if (!bFields || !recordFieldsEqual(aFields, bFields)) return false;
      }
      return true;
    }
    case "secret": {
      const bSec = b as Extract<ShapeNode, { readonly kind: "secret" }>;
      return a.name === bSec.name && shapeNodesEqual(a.inner, bSec.inner);
    }
    case "refined": {
      const bRef = b as Extract<ShapeNode, { readonly kind: "refined" }>;
      return a.pred === bRef.pred && shapeNodesEqual(a.inner, bRef.inner);
    }
  }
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

function validateAndFreeze(
  node: ShapeNode,
  input: unknown,
  path: string,
  active: WeakSet<object>,
  failBox: ValidateFailBox,
): unknown {
  switch (node.kind) {
    case "str":
      if (typeof input !== "string") {
        failBox.detail = `${path}: expected string, received ${describeReceivedKind(input)}`;
        return FAIL;
      }
      if (!input.isWellFormed()) {
        failBox.detail = `${path}: expected well-formed string, received ill-formed string`;
        return FAIL;
      }
      return input;
    case "big":
      if (typeof input !== "bigint") {
        failBox.detail = `${path}: expected bigint, received ${describeReceivedKind(input)}`;
        return FAIL;
      }
      return input;
    case "bool":
      if (typeof input !== "boolean") {
        failBox.detail = `${path}: expected boolean, received ${describeReceivedKind(input)}`;
        return FAIL;
      }
      return input;
    case "enum":
      if (typeof input !== "string") {
        failBox.detail = `${path}: expected enum(${describeStringSet(node.lits)}), received ${describeReceivedKind(input)}`;
        return FAIL;
      }
      if (!input.isWellFormed()) {
        failBox.detail = `${path}: expected enum(${describeStringSet(node.lits)}), received ill-formed string`;
        return FAIL;
      }
      if (!node.lits.has(input)) {
        failBox.detail = `${path}: expected enum(${describeStringSet(node.lits)}), received string`;
        return FAIL;
      }
      return input;
    case "secret": {
      const innerFail: ValidateFailBox = { detail: "" };
      const checked = validateAndFreeze(node.inner, input, path, active, innerFail);
      if (checked === FAIL) {
        failBox.detail = `${path}: expected Secret(${node.name}), received <redacted>`;
        return FAIL;
      }
      return checked;
    }
    case "opt":
      return input === undefined
        ? undefined
        : validateAndFreeze(node.inner, input, path, active, failBox);
    case "list": {
      if (!Array.isArray(input)) {
        failBox.detail = `${path}: expected list, received ${describeReceivedKind(input)}`;
        return FAIL;
      }
      if (Object.getPrototypeOf(input) !== Array.prototype) {
        failBox.detail = `${path}: expected plain array, received array subclass`;
        return FAIL;
      }
      if (active.has(input)) {
        failBox.detail = `${path}: cyclic array is not allowed`;
        return FAIL;
      }
      if (Object.getOwnPropertySymbols(input).length > 0) {
        failBox.detail = `${path}: symbol properties are not allowed on array`;
        return FAIL;
      }
      if (Object.getOwnPropertyNames(input).length !== input.length + 1) {
        failBox.detail = `${path}: sparse or extra-property array is not allowed`;
        return FAIL;
      }
      active.add(input);
      try {
        const out: unknown[] = [];
        for (let i = 0; i < input.length; i++) {
          const elemPath = `${path}[${i}]`;
          const desc = Object.getOwnPropertyDescriptor(input, i);
          if (!desc || !("value" in desc) || !desc.enumerable) {
            failBox.detail = `${elemPath}: expected enumerable data element`;
            return FAIL;
          }
          const v = validateAndFreeze(node.elem, desc.value, elemPath, active, failBox);
          if (v === FAIL) return FAIL;
          defineFrozenProp(out, String(i), v);
        }
        return Object.freeze(out);
      } finally {
        active.delete(input);
      }
    }
    case "record": {
      if (!isPlainObject(input)) {
        failBox.detail = `${path}: expected record, received ${describeReceivedKind(input)}`;
        return FAIL;
      }
      if (active.has(input)) {
        failBox.detail = `${path}: cyclic object is not allowed`;
        return FAIL;
      }
      if (Object.getOwnPropertySymbols(input).length > 0) {
        failBox.detail = `${path}: symbol properties are not allowed on record`;
        return FAIL;
      }
      const ownNames = Object.getOwnPropertyNames(input);
      for (const [key] of node.fields) {
        const fieldPath = formatFieldPath(path, key);
        const desc = Object.getOwnPropertyDescriptor(input, key);
        if (!desc) {
          failBox.detail = `${fieldPath}: missing required field`;
          return FAIL;
        }
        if (!("value" in desc) || !desc.enumerable) {
          failBox.detail = `${fieldPath}: field must be an enumerable data property`;
          return FAIL;
        }
      }
      if (ownNames.length !== node.fields.length) {
        failBox.detail = `${path}: unexpected extra field(s) in record`;
        return FAIL;
      }
      active.add(input);
      try {
        const out: Record<string, unknown> = {};
        for (const [key, fieldNode] of node.fields) {
          const fieldPath = formatFieldPath(path, key);
          const desc = Object.getOwnPropertyDescriptor(input, key)!;
          const v = validateAndFreeze(fieldNode, desc.value, fieldPath, active, failBox);
          if (v === FAIL) return FAIL;
          defineFrozenProp(out, key, v);
        }
        return Object.freeze(out);
      } finally {
        active.delete(input);
      }
    }
    case "union": {
      if (!isPlainObject(input)) {
        failBox.detail = `${path}: expected union(${node.disc}: ${describeStringSet(node.variants.keys())}), received ${describeReceivedKind(input)}`;
        return FAIL;
      }
      if (active.has(input)) {
        failBox.detail = `${path}: cyclic object is not allowed`;
        return FAIL;
      }
      if (Object.getOwnPropertySymbols(input).length > 0) {
        failBox.detail = `${path}: symbol properties are not allowed on union`;
        return FAIL;
      }
      const discPath = formatFieldPath(path, node.disc);
      const discDesc = Object.getOwnPropertyDescriptor(input, node.disc);
      if (!discDesc) {
        failBox.detail = `${discPath}: missing union discriminant`;
        return FAIL;
      }
      if (!("value" in discDesc) || !discDesc.enumerable) {
        failBox.detail = `${discPath}: discriminant must be an enumerable data property`;
        return FAIL;
      }
      const tag = discDesc.value;
      if (typeof tag !== "string") {
        failBox.detail = `${discPath}: expected union discriminant (${describeStringSet(node.variants.keys())}), received ${describeReceivedKind(tag)}`;
        return FAIL;
      }
      if (!tag.isWellFormed()) {
        failBox.detail = `${discPath}: expected union discriminant (${describeStringSet(node.variants.keys())}), received ill-formed string`;
        return FAIL;
      }
      const variantFields = node.variants.get(tag);
      if (!variantFields) {
        failBox.detail = `${discPath}: expected union discriminant (${describeStringSet(node.variants.keys())}), received string`;
        return FAIL;
      }
      const ownNames = Object.getOwnPropertyNames(input);
      for (const [key] of variantFields) {
        const fieldPath = formatFieldPath(path, key);
        const desc = Object.getOwnPropertyDescriptor(input, key);
        if (!desc) {
          failBox.detail = `${fieldPath}: missing required field`;
          return FAIL;
        }
        if (!("value" in desc) || !desc.enumerable) {
          failBox.detail = `${fieldPath}: field must be an enumerable data property`;
          return FAIL;
        }
      }
      if (ownNames.length !== variantFields.length + 1) {
        failBox.detail = `${path}: unexpected extra field(s) in union variant`;
        return FAIL;
      }
      active.add(input);
      try {
        const out: Record<string, unknown> = {};
        defineFrozenProp(out, node.disc, tag);
        for (const [key, fieldNode] of variantFields) {
          const fieldPath = formatFieldPath(path, key);
          const desc = Object.getOwnPropertyDescriptor(input, key)!;
          const v = validateAndFreeze(fieldNode, desc.value, fieldPath, active, failBox);
          if (v === FAIL) return FAIL;
          defineFrozenProp(out, key, v);
        }
        return Object.freeze(out);
      } finally {
        active.delete(input);
      }
    }
    case "refined": {
      const frozen = validateAndFreeze(node.inner, input, path, active, failBox);
      if (frozen === FAIL) return FAIL;
      let predOk = false;
      try {
        predOk = node.pred(frozen) === true;
      } catch {
        predOk = false;
      }
      if (!predOk) {
        failBox.detail = `${path}: failed refinement predicate`;
        return FAIL;
      }
      return frozen;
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
  if (Array.isArray(input)) {
    if (Object.getPrototypeOf(input) !== Array.prototype) {
      throw new TypeError("SoundTS runtime: array subclasses are not allowed.");
    }
    if (active.has(input)) {
      throw new TypeError("SoundTS runtime: cyclic array is not allowed.");
    }
    if (Object.getOwnPropertySymbols(input).length > 0) {
      throw new TypeError("SoundTS runtime: symbol properties are not allowed on arrays.");
    }
    if (Object.getOwnPropertyNames(input).length !== input.length + 1) {
      throw new TypeError("SoundTS runtime: sparse or extra-property arrays are not allowed.");
    }
    active.add(input);
    try {
      const out: unknown[] = [];
      for (let i = 0; i < input.length; i++) {
        const desc = Object.getOwnPropertyDescriptor(input, i);
        if (!desc || !("value" in desc) || !desc.enumerable) {
          throw new TypeError(`SoundTS runtime: non-data or non-enumerable array element [${i}].`);
        }
        defineFrozenProp(out, String(i), cloneAndFreezeValue(desc.value, active));
      }
      return Object.freeze(out);
    } finally {
      active.delete(input);
    }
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

  literal<const S extends string>(lit: S): Shape<S> {
    if (typeof lit !== "string" || lit.length === 0 || !lit.isWellFormed()) {
      throw new TypeError("Shape.literal: requires a non-empty well-formed string literal.");
    }
    return registerShape<S>({ kind: "enum", lits: new Set([lit]) });
  },

  enumUnion<
    const Shapes extends readonly [Shape<string>, Shape<string>, ...Shape<string>[]],
  >(...shapes: Shapes): Shape<InferShape<Shapes[number]>> {
    if (shapes.length < 2) {
      throw new TypeError("Shape.enumUnion: requires at least 2 enum or literal Shape arguments.");
    }
    const merged = new Set<string>();
    for (let i = 0; i < shapes.length; i++) {
      const node = getShapeNode(shapes[i], `Shape.enumUnion[${i}]`);
      if (node.kind !== "enum") {
        throw new TypeError(
          `Shape.enumUnion: argument ${i} must be an enum or literal Shape (not '${node.kind}').`,
        );
      }
      for (const lit of node.lits) {
        merged.add(lit);
      }
    }
    const sorted = [...merged].sort();
    return registerShape<InferShape<Shapes[number]>>({ kind: "enum", lits: new Set(sorted) });
  },

  flags<E extends string>(enumShape: Shape<E>): Shape<{ readonly [K in E]: boolean }> {
    const node = getShapeNode(enumShape, "Shape.flags");
    if (node.kind !== "enum") {
      throw new TypeError(
        `Shape.flags: expected an enum or literal Shape (not '${node.kind}').`,
      );
    }
    const entries: [string, ShapeNode][] = [];
    for (const key of [...node.lits].sort()) {
      if (key === "__proto__") {
        throw new TypeError("Shape.flags: '__proto__' field is forbidden.");
      }
      entries.push([key, { kind: "bool" }]);
    }
    return registerShape<{ readonly [K in E]: boolean }>({
      kind: "record",
      fields: Object.freeze(entries),
    });
  },

  opt<T>(inner: Shape<T>): Shape<T | undefined> {
    const innerNode = getShapeNode(inner, "Shape.opt");
    if (unwrapRefinedNode(innerNode).kind === "opt") {
      throw new TypeError("Shape.opt: nested Shape.opt(Shape.opt(...)) is not allowed.");
    }
    return registerShape<T | undefined>({ kind: "opt", inner: innerNode });
  },

  list<T>(elem: Shape<T>): Shape<readonly T[]> {
    const elemNode = getShapeNode(elem, "Shape.list");
    return registerShape<readonly T[]>({ kind: "list", elem: elemNode });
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

  cap<const Name extends string, Res>(
    name: Name,
    resShape: Shape<Res>,
  ): CapShape<Name, Res> {
    if (typeof name !== "string" || name.length === 0 || !name.isWellFormed()) {
      throw new TypeError("Shape.cap: name must be a non-empty well-formed string.");
    }
    const resNode = getShapeNode(resShape, `Shape.cap(${name})`);
    return registerCapShape<CapShape<Name, Res>>({ kind: "cap", name, resNode });
  },

  res<const Name extends string, Handle>(
    name: Name,
    handleShape: Shape<Handle>,
  ): ResShape<Name, Handle> {
    if (typeof name !== "string" || name.length === 0 || !name.isWellFormed()) {
      throw new TypeError("Shape.res: name must be a non-empty well-formed string.");
    }
    const handleNode = getShapeNode(handleShape, `Shape.res(${name})`);
    return registerCapShape<ResShape<Name, Handle>>({ kind: "res", name, handleNode });
  },

  capRecord<const Fields extends Record<string, CapSlotShape>>(
    fields: Fields,
  ): CapRecordShape<Fields> {
    if (!isPlainObject(fields) || Object.getOwnPropertySymbols(fields).length > 0) {
      throw new TypeError("Shape.capRecord: fields must be a plain object.");
    }
    const ownNames = Object.getOwnPropertyNames(fields);
    if (ownNames.length === 0) {
      throw new TypeError("Shape.capRecord: fields cannot be empty.");
    }
    const entries: [string, CapShapeNode][] = [];
    for (const key of ownNames) {
      if (key === "__proto__") {
        throw new TypeError("Shape.capRecord: '__proto__' field is forbidden.");
      }
      const desc = Object.getOwnPropertyDescriptor(fields, key);
      if (!desc || !("value" in desc) || !desc.enumerable) {
        throw new TypeError(
          `Shape.capRecord: field '${key}' must be an enumerable data property.`,
        );
      }
      entries.push([key, getCapShapeNode(desc.value, `Shape.capRecord.${key}`)]);
    }
    return registerCapShape<CapRecordShape<Fields>>({
      kind: "capRecord",
      fields: Object.freeze(entries),
    });
  },

  // Outer-TS safe validator (forbidden inside *.sound.ts)
  safeParse<T>(shape: Shape<T>, input: unknown): SafeParseResult<T> {
    const node = getShapeNode(shape, "Shape.safeParse");
    const failBox: ValidateFailBox = { detail: "" };
    const frozen = validateAndFreeze(node, input, "value", new WeakSet(), failBox);
    if (frozen === FAIL) {
      return Object.freeze({ ok: false, error: failBox.detail } as const);
    }
    return Object.freeze({ ok: true, value: frozen as T } as const);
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
  const secretNode: SecretShapeNode = {
    kind: "secret",
    name,
    inner: shapeNode,
  };
  const secret: SecretBrand<Name, T> = Object.freeze({
    name,
    shape,
    conceal(value: T): SecretValue<Name, T> {
      const failBox: ValidateFailBox = { detail: "" };
      const checked = validateAndFreeze(secretNode, value, "value", new WeakSet(), failBox);
      if (checked === FAIL) {
        throw new TypeError(`Secret(${name}).conceal: ${failBox.detail}`);
      }
      return checked as unknown as SecretValue<Name, T>;
    },
    reveal(value: SecretValue<Name, T>): T {
      return value as unknown as T;
    },
  });
  secretVault.set(secret, secretNode);
  return secret;
}

type ShapeTupleValues<Shapes extends readonly Shape<any>[]> = {
  [K in keyof Shapes]: InferShape<Shapes[K]>;
};

type ContextualBoundaryParam<S> =
  S extends Shape<infer T>
    ? T
    : S extends CapShape<infer Name, infer Res>
      ? Capability<Name, never, Res>
      : S extends ResShape<infer Name, infer Handle>
        ? Resource<Name, unknown, Handle>
        : S extends CapRecordShape<infer Fields>
          ? { readonly [K in keyof Fields]: ContextualBoundaryParam<Fields[K]> }
          : never;

type ContextualBoundaryParams<Shapes extends readonly BoundaryShape[]> = {
  [K in keyof Shapes]: ContextualBoundaryParam<Shapes[K]>;
};

type IsDataThenCap<
  Shapes extends readonly BoundaryShape[],
  SeenCap extends boolean = false,
> = Shapes extends readonly [infer H, ...infer T extends readonly BoundaryShape[]]
  ? H extends Shape<any>
    ? SeenCap extends true
      ? false
      : IsDataThenCap<T, false>
    : H extends CapSlotShape
      ? IsDataThenCap<T, true>
      : false
  : SeenCap;

type ExactKeyMatch<A, B> =
  [keyof A] extends [keyof B]
    ? [keyof B] extends [keyof A]
      ? true
      : false
    : false;

type MatchCapSlot<S, P> =
  S extends CapShape<infer Name, infer Res>
    ? P extends Capability<infer PName, never, infer PRes>
      ? [PName] extends [Name]
        ? [Name] extends [PName]
          ? [PRes] extends [Res]
            ? [Res] extends [PRes]
              ? true
              : false
            : false
          : false
        : false
      : false
    : S extends ResShape<infer Name, infer H>
      ? P extends Resource<infer PName, any, infer PH>
        ? [PName] extends [Name]
          ? [Name] extends [PName]
            ? [PH] extends [H]
              ? [H] extends [PH]
                ? true
                : false
              : false
            : false
          : false
        : false
      : S extends CapRecordShape<infer Fields>
        ? P extends Record<string, any>
          ? ExactKeyMatch<Fields, P> extends true
            ? ({
                [K in keyof Fields]: K extends keyof P ? MatchCapSlot<Fields[K], P[K]> : false;
              }[keyof Fields] extends true
                ? true
                : false)
            : false
          : false
        : false;

type MatchBoundarySlots<
  Shapes extends readonly BoundaryShape[],
  All extends readonly unknown[],
> = Shapes extends readonly [infer SH, ...infer ST extends readonly BoundaryShape[]]
  ? All extends readonly [infer AH, ...infer AT]
    ? SH extends Shape<infer T>
      ? [T] extends [AH]
        ? MatchBoundarySlots<ST, AT>
        : false
      : MatchCapSlot<SH, AH> extends true
        ? MatchBoundarySlots<ST, AT>
        : false
    : false
  : All extends readonly []
    ? true
    : false;

type ValidBoundaryEff<
  Shapes extends readonly BoundaryShape[],
  All extends readonly unknown[],
> = IsDataThenCap<Shapes> extends true
  ? MatchBoundarySlots<Shapes, All>
  : false;

function validateCapSlot(
  expected: CapShapeNode,
  input: unknown,
  path: string,
  active: WeakSet<object>,
): unknown {
  switch (expected.kind) {
    case "cap": {
      if (typeof input !== "function") {
        throw new TypeError(
          `${path}: expected Capability '${expected.name}', received ${describeReceivedKind(input)}.`,
        );
      }
      const meta = capVault.get(input);
      if (!meta) {
        throw new TypeError(
          `${path}: unrecognized or raw capability function for '${expected.name}' (must be created with Eff.capability).`,
        );
      }
      if (meta.name !== expected.name) {
        throw new TypeError(
          `${path}: capability name mismatch (expected '${expected.name}', received '${meta.name}').`,
        );
      }
      if (!shapeNodesEqual(meta.resNode, expected.resNode)) {
        throw new TypeError(
          `${path}: capability '${expected.name}' response Shape does not match expected Shape.`,
        );
      }
      return input;
    }
    case "res": {
      if (typeof input !== "object" || input === null) {
        throw new TypeError(
          `${path}: expected Resource '${expected.name}', received ${describeReceivedKind(input)}.`,
        );
      }
      const node = resVault.get(input);
      if (!node) {
        throw new TypeError(
          `${path}: unrecognized Resource for '${expected.name}' (must be created with Eff.resource).`,
        );
      }
      if (node.name !== expected.name) {
        throw new TypeError(
          `${path}: resource name mismatch (expected '${expected.name}', received '${node.name}').`,
        );
      }
      if (!shapeNodesEqual(node.handleNode, expected.handleNode)) {
        throw new TypeError(
          `${path}: resource '${expected.name}' handle Shape does not match expected Shape.`,
        );
      }
      return input;
    }
    case "capRecord": {
      if (!isPlainObject(input)) {
        throw new TypeError(
          `${path}: expected capability record, received ${describeReceivedKind(input)}.`,
        );
      }
      if (resVault.has(input)) {
        throw new TypeError(`${path}: expected capability record, received Resource.`);
      }
      if (active.has(input)) {
        throw new TypeError(`${path}: cyclic capability record is not allowed.`);
      }
      if (Object.getOwnPropertySymbols(input).length > 0) {
        throw new TypeError(`${path}: symbol properties are not allowed on capability records.`);
      }
      const ownNames = Object.getOwnPropertyNames(input);
      for (const [key] of expected.fields) {
        const fieldPath = formatFieldPath(path, key);
        const desc = Object.getOwnPropertyDescriptor(input, key);
        if (!desc) {
          throw new TypeError(`${fieldPath}: missing required capability/resource field.`);
        }
        if (!("value" in desc) || !desc.enumerable) {
          throw new TypeError(
            `${fieldPath}: capability record field must be an enumerable data property.`,
          );
        }
      }
      if (ownNames.length !== expected.fields.length) {
        throw new TypeError(`${path}: unexpected extra field(s) in capability record.`);
      }
      active.add(input);
      try {
        const out: Record<string, unknown> = {};
        for (const [key, fieldExpected] of expected.fields) {
          const fieldPath = formatFieldPath(path, key);
          const desc = Object.getOwnPropertyDescriptor(input, key)!;
          defineFrozenProp(out, key, validateCapSlot(fieldExpected, desc.value, fieldPath, active));
        }
        return Object.freeze(out);
      } finally {
        active.delete(input);
      }
    }
  }
}

export function boundary<const Shapes extends readonly Shape<any>[], R>(
  argShapes: Shapes,
  fn: (...args: ShapeTupleValues<Shapes>) => R,
): (...args: ShapeTupleValues<Shapes>) => R;
export function boundary<
  const Shapes extends readonly BoundaryShape[],
  All extends ContextualBoundaryParams<Shapes>,
  Cap extends string,
  A,
>(
  argShapes: Shapes,
  fn: (...args: All) => Eff<Cap, A>,
  ..._check: ValidBoundaryEff<Shapes, All> extends true ? [] : [never]
): (...args: All) => Eff<Cap, A>;
export function boundary(
  argShapes: readonly BoundaryShape[],
  fn: (...args: any[]) => unknown,
  ..._check: never[]
): (...args: any[]) => unknown {
  if (!Array.isArray(argShapes)) {
    throw new TypeError("boundary: argShapes must be an array of Shape descriptors.");
  }
  if (typeof fn !== "function") {
    throw new TypeError("boundary: second argument must be a function.");
  }
  const dataNodes: ShapeNode[] = [];
  const capNodes: CapShapeNode[] = [];
  let seenCap = false;
  for (let idx = 0; idx < argShapes.length; idx++) {
    const s = argShapes[idx];
    if (typeof s !== "object" || s === null) {
      throw new TypeError(`boundary.arg[${idx}]: expected a SoundTS Shape descriptor.`);
    }
    const dataNode = shapeVault.get(s);
    if (dataNode) {
      if (seenCap) {
        throw new TypeError(
          `boundary.arg[${idx}]: data Shape cannot follow a capability/resource Shape.`,
        );
      }
      dataNodes.push(dataNode);
      continue;
    }
    const capNode = capShapeVault.get(s);
    if (capNode) {
      seenCap = true;
      capNodes.push(capNode);
      continue;
    }
    throw new TypeError(`boundary.arg[${idx}]: unrecognized Shape descriptor.`);
  }
  const totalArity = dataNodes.length + capNodes.length;
  if (fn.length !== totalArity) {
    throw new TypeError(
      `boundary: expected function with ${totalArity} parameter(s) matching argShapes, got ${fn.length}.`,
    );
  }
  const hasCapParams = capNodes.length > 0;
  return (...args: unknown[]): unknown => {
    if (args.length !== totalArity) {
      throw new TypeError(
        `SoundTS boundary: expected ${totalArity} argument(s), got ${args.length}.`,
      );
    }
    const validated: unknown[] = new Array(totalArity);
    for (let i = 0; i < dataNodes.length; i++) {
      const failBox: ValidateFailBox = { detail: "" };
      const v = validateAndFreeze(dataNodes[i]!, args[i], `arg[${i}]`, new WeakSet(), failBox);
      if (v === FAIL) {
        throw new TypeError(`SoundTS boundary: ${failBox.detail}`);
      }
      validated[i] = v;
    }
    for (let j = 0; j < capNodes.length; j++) {
      const idx = dataNodes.length + j;
      validated[idx] = validateCapSlot(
        capNodes[j]!,
        args[idx],
        `SoundTS boundary: arg[${idx}]`,
        new WeakSet(),
      );
    }
    const result = fn(...validated);
    if (hasCapParams) {
      getEffNode(result, "SoundTS boundary");
      return result;
    }
    if (typeof result === "object" && result !== null && effVault.has(result)) {
      return result;
    }
    return cloneAndFreezeValue(result, new WeakSet());
  };
}

// --- Cold Algebraic Effect Descriptor Vault & V8 Runners ---

function makeEff<Cap extends string, A>(node: EffNode): Eff<Cap, A> {
  const eff = Object.freeze({
    [Symbol.iterator]: function* (): Generator<Eff<Cap, A>, A, any> {
      return (yield eff) as A;
    },
  }) as unknown as Eff<Cap, A>;
  effVault.set(eff, node);
  return eff;
}

function getEffNode(eff: unknown, context: string): EffNode {
  if (typeof eff !== "object" || eff === null) {
    throw new TypeError(`${context}: expected a SoundTS Eff descriptor.`);
  }
  const node = effVault.get(eff);
  if (!node) throw new TypeError(`${context}: unrecognized Eff descriptor.`);
  return node;
}

function getResNode(res: unknown, context: string): ResNode {
  if (typeof res !== "object" || res === null) {
    throw new TypeError(`${context}: expected a SoundTS Resource descriptor.`);
  }
  const node = resVault.get(res);
  if (!node) throw new TypeError(`${context}: unrecognized Resource descriptor.`);
  return node;
}

function errorReason(err: unknown): string {
  return err instanceof Error ? err.message : String(err);
}

async function execEff(
  eff: Eff<string, unknown>,
  trace: EffTraceEvent[] | undefined,
  mode: "sequential" | "concurrent",
): Promise<EffRunResult<unknown>> {
  let node: EffNode;
  try {
    node = getEffNode(eff, "Eff.run");
  } catch (err) {
    return { kind: "err", reason: errorReason(err) };
  }

  switch (node.kind) {
    case "pure":
      return { kind: "ok", value: node.value };
    case "fail":
      return { kind: "err", reason: node.reason };
    case "ext": {
      let rawResp: unknown;
      try {
        rawResp = await node.handler(node.arg);
      } catch (err) {
        return { kind: "err", reason: errorReason(err) };
      }
      let validated: unknown;
      const failBox: ValidateFailBox = { detail: "" };
      try {
        validated = validateAndFreeze(node.resNode, rawResp, "response", new WeakSet(), failBox);
      } catch (err) {
        return { kind: "err", reason: errorReason(err) };
      }
      if (validated === FAIL) {
        return {
          kind: "err",
          reason: `SoundTS runtime: capability '${node.name}' returned invalid value (${failBox.detail}).`,
        };
      }
      if (trace) {
        trace.push(Object.freeze({ kind: "ext", name: node.name, arg: node.arg, resp: validated }));
      }
      return { kind: "ok", value: validated };
    }
    case "bind": {
      const first = await execEff(node.m, trace, mode);
      if (first.kind === "err") return first;
      let nextEff: Eff<string, unknown>;
      try {
        nextEff = node.k(first.value);
      } catch (err) {
        return { kind: "err", reason: errorReason(err) };
      }
      return execEff(nextEff, trace, mode);
    }
    case "par": {
      let r1: EffRunResult<unknown>;
      let r2: EffRunResult<unknown>;
      if (mode === "sequential") {
        r1 = await execEff(node.left, trace, mode);
        r2 = await execEff(node.right, trace, mode);
      } else {
        [r1, r2] = await Promise.all([
          execEff(node.left, trace, mode),
          execEff(node.right, trace, mode),
        ]);
      }
      if (r1.kind === "ok" && r2.kind === "ok") {
        return { kind: "ok", value: Object.freeze({ left: r1.value, right: r2.value }) };
      }
      return r1.kind === "err" ? r1 : r2;
    }
    case "bracket": {
      let rawHandle: unknown;
      try {
        rawHandle = await node.res.acquire(node.arg);
      } catch (err) {
        return { kind: "err", reason: errorReason(err) };
      }
      let validatedHandle: unknown;
      const failBox: ValidateFailBox = { detail: "" };
      try {
        validatedHandle = validateAndFreeze(
          node.res.handleNode,
          rawHandle,
          "handle",
          new WeakSet(),
          failBox,
        );
      } catch (err) {
        return { kind: "err", reason: errorReason(err) };
      }
      if (validatedHandle === FAIL) {
        return {
          kind: "err",
          reason: `SoundTS runtime: resource '${node.res.name}' acquired invalid handle (${failBox.detail}).`,
        };
      }
      if (trace) {
        trace.push(
          Object.freeze({ kind: "acquire", resource: node.res.name, handle: validatedHandle }),
        );
      }
      try {
        const innerEff = node.use(validatedHandle);
        return await execEff(innerEff, trace, mode);
      } catch (err) {
        return { kind: "err", reason: errorReason(err) };
      } finally {
        await node.res.release(validatedHandle);
        if (trace) {
          trace.push(
            Object.freeze({ kind: "release", resource: node.res.name, handle: validatedHandle }),
          );
        }
      }
    }
    case "gen": {
      let gen: Generator<Eff<string, unknown>, unknown, any>;
      try {
        gen = node.factory();
      } catch (err) {
        return { kind: "err", reason: errorReason(err) };
      }
      let step: IteratorResult<Eff<string, unknown>, unknown>;
      try {
        step = gen.next();
      } catch (err) {
        return { kind: "err", reason: errorReason(err) };
      }
      while (!step.done) {
        const res = await execEff(step.value, trace, mode);
        if (res.kind === "err") return res;
        try {
          step = gen.next(res.value);
        } catch (err) {
          return { kind: "err", reason: errorReason(err) };
        }
      }
      return { kind: "ok", value: step.value };
    }
    case "forEach": {
      const results: unknown[] = [];
      for (let i = 0; i < node.items.length; i++) {
        let stepEff: Eff<string, unknown>;
        try {
          stepEff = node.fn(node.items[i]);
        } catch (err) {
          return { kind: "err", reason: errorReason(err) };
        }
        const res = await execEff(stepEff, trace, mode);
        if (res.kind === "err") return res;
        defineFrozenProp(results, String(i), res.value);
      }
      return { kind: "ok", value: Object.freeze(results) };
    }
  }
}

function finalizeEffOutcome<A>(res: EffRunResult<unknown>): EffRunResult<A> {
  if (res.kind === "err") {
    return Object.freeze({ kind: "err", reason: res.reason });
  }
  try {
    const frozen = cloneAndFreezeValue(res.value, new WeakSet()) as A;
    return Object.freeze({ kind: "ok", value: frozen });
  } catch (err) {
    return Object.freeze({ kind: "err", reason: errorReason(err) });
  }
}

export const Eff = Object.freeze({
  pure<const A>(value: A): Eff<never, A> {
    return makeEff<never, A>({ kind: "pure", value });
  },

  fail<A = never>(reason: string): Eff<never, A> {
    if (typeof reason !== "string" || !reason.isWellFormed()) {
      throw new TypeError("Eff.fail: reason must be a well-formed string.");
    }
    return makeEff<never, A>({ kind: "fail", reason });
  },

  bind<C1 extends string, A, C2 extends string, const B>(
    m: Eff<C1, A>,
    k: (a: A) => Eff<C2, B>,
  ): Eff<C1 | C2, B> {
    getEffNode(m, "Eff.bind");
    if (typeof k !== "function") {
      throw new TypeError("Eff.bind: continuation must be a function.");
    }
    return makeEff<C1 | C2, B>({
      kind: "bind",
      m: m as Eff<string, unknown>,
      k: k as (v: unknown) => Eff<string, unknown>,
    });
  },

  par<C1 extends string, A, C2 extends string, B>(
    e1: Eff<C1, A>,
    e2: Eff<C2, B>,
  ): Eff<C1 | C2, { readonly left: A; readonly right: B }> {
    getEffNode(e1, "Eff.par(left)");
    getEffNode(e2, "Eff.par(right)");
    return makeEff<C1 | C2, { readonly left: A; readonly right: B }>({
      kind: "par",
      left: e1 as Eff<string, unknown>,
      right: e2 as Eff<string, unknown>,
    });
  },

  bracket<R extends string, Arg, H, C extends string, const A>(
    res: Resource<R, Arg, H>,
    arg: Arg,
    use: (handle: H) => Eff<C, A>,
  ): Eff<R | C, A> {
    const resNode = getResNode(res, "Eff.bracket");
    if (typeof use !== "function") {
      throw new TypeError("Eff.bracket: use callback must be a function.");
    }
    return makeEff<R | C, A>({
      kind: "bracket",
      res: resNode,
      arg,
      use: use as (h: unknown) => Eff<string, unknown>,
    });
  },

  do<Y extends Eff<string, any>, const R>(
    fn: () => Generator<Y, R, any>,
  ): Eff<EffYield<Y>, R> {
    if (typeof fn !== "function") {
      throw new TypeError("Eff.do: argument must be a generator function.");
    }
    return makeEff<EffYield<Y>, R>({
      kind: "gen",
      factory: fn as () => Generator<Eff<string, unknown>, unknown, any>,
    });
  },

  forEach<A, C extends string, const B>(
    xs: readonly A[],
    fn: (item: A) => Eff<C, B>,
  ): Eff<C, readonly B[]> {
    if (
      !Array.isArray(xs) ||
      Object.getPrototypeOf(xs) !== Array.prototype ||
      Object.getOwnPropertySymbols(xs).length > 0 ||
      Object.getOwnPropertyNames(xs).length !== xs.length + 1
    ) {
      throw new TypeError("Eff.forEach: first argument must be a dense plain array.");
    }
    if (typeof fn !== "function") {
      throw new TypeError("Eff.forEach: second argument must be a function.");
    }
    const snapshot: unknown[] = [];
    for (let i = 0; i < xs.length; i++) {
      const desc = Object.getOwnPropertyDescriptor(xs, i);
      if (!desc || !("value" in desc) || !desc.enumerable) {
        throw new TypeError(`Eff.forEach: element ${i} must be an enumerable data property.`);
      }
      defineFrozenProp(snapshot, String(i), desc.value);
    }
    return makeEff<C, readonly B[]>({
      kind: "forEach",
      items: Object.freeze(snapshot),
      fn: fn as (item: unknown) => Eff<string, unknown>,
    });
  },

  // Outer-TS capability & resource builders (forbidden inside *.sound.ts)
  capability<const Cap extends string, Arg, Res>(
    name: Cap,
    resShape: Shape<Res>,
    handler: (arg: Arg) => Res | Promise<Res>,
  ): Capability<Cap, Arg, Res> {
    if (typeof name !== "string" || name.length === 0 || !name.isWellFormed()) {
      throw new TypeError("Eff.capability: name must be a non-empty well-formed string.");
    }
    const resNode = getShapeNode(resShape, `Eff.capability(${name})`);
    if (typeof handler !== "function") {
      throw new TypeError(`Eff.capability(${name}): handler must be a function.`);
    }
    const capFn: Capability<Cap, Arg, Res> = (arg: Arg): Eff<Cap, Res> =>
      makeEff<Cap, Res>({
        kind: "ext",
        name,
        arg,
        resNode,
        handler: handler as (a: unknown) => unknown | Promise<unknown>,
      });
    capVault.set(capFn, { name, resNode });
    return Object.freeze(capFn);
  },

  resource<const R extends string, Arg, H>(
    name: R,
    handleShape: Shape<H>,
    acquire: (arg: Arg) => H | Promise<H>,
    release: (handle: H) => void | Promise<void>,
  ): Resource<R, Arg, H> {
    if (typeof name !== "string" || name.length === 0 || !name.isWellFormed()) {
      throw new TypeError("Eff.resource: name must be a non-empty well-formed string.");
    }
    const handleNode = getShapeNode(handleShape, `Eff.resource(${name})`);
    if (typeof acquire !== "function" || typeof release !== "function") {
      throw new TypeError(`Eff.resource(${name}): acquire and release must be functions.`);
    }
    const handle = Object.freeze({}) as Resource<R, Arg, H>;
    resVault.set(handle, {
      name,
      handleNode,
      acquire: acquire as (a: unknown) => unknown | Promise<unknown>,
      release: release as (h: unknown) => void | Promise<void>,
    });
    return handle;
  },

  // Outer-TS runners (forbidden inside *.sound.ts)
  async run<Cap extends string, A>(eff: Eff<Cap, A>): Promise<EffRunResult<A>> {
    return finalizeEffOutcome<A>(await execEff(eff as Eff<string, unknown>, undefined, "concurrent"));
  },

  async runTraced<Cap extends string, A>(
    eff: Eff<Cap, A>,
    options?: EffTraceOptions,
  ): Promise<{ readonly outcome: EffRunResult<A>; readonly trace: readonly EffTraceEvent[] }> {
    const trace: EffTraceEvent[] = [];
    const mode = options?.mode ?? "sequential";
    const outcome = finalizeEffOutcome<A>(await execEff(eff as Eff<string, unknown>, trace, mode));
    return Object.freeze({ outcome, trace: Object.freeze(trace) });
  },
});
