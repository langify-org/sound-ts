/-!
# SoundTs.Kernel.MiniTsSpec

Single declarative source of truth for the Mini-TS whitelist grammar.
Both the Lean whitelist elaborator (`Elaborate.lean`) and `sound-ts grammar`
read directly from the tables in this module, so adding a safe construct
requires updating ONE place (plus its elaboration case and test).
-/

namespace SoundTs.Kernel

/-- Allowed pure binary operators in Mini-TS (`ts.SyntaxKind` name → symbol).
    Operators NOT in this list (`/`, `%`, `**`, bitwise, `==`, `!=`, `=`, `in`, etc.)
    are automatically rejected (fail-closed). -/
def allowedBinaryOps : List (String × String) :=
  [ ("PlusToken", "+")
  , ("MinusToken", "-")
  , ("AsteriskToken", "*")
  , ("EqualsEqualsEqualsToken", "===")
  , ("ExclamationEqualsEqualsToken", "!==")
  , ("LessThanToken", "<")
  , ("LessThanEqualsToken", "<=")
  , ("GreaterThanToken", ">")
  , ("GreaterThanEqualsToken", ">=")
  , ("AmpersandAmpersandToken", "&&")
  , ("BarBarToken", "||")
  ]

/-- Allowed pure prefix unary operators (`ts.SyntaxKind` name → symbol).
    `++`, `--`, `typeof`, `delete`, `~`, unary `+` are automatically rejected. -/
def allowedUnaryOps : List (String × String) :=
  [ ("MinusToken", "-")
  , ("ExclamationToken", "!")
  ]

/-- Allowed pure methods on `readonly T[]` / `ReadonlyArray<T>`. -/
def allowedArrayMethods : List String :=
  [ "map", "filter", "reduce", "reduceRight", "every", "some", "find"
  , "findIndex", "includes", "indexOf", "slice", "concat", "flatMap", "flat"
  , "join", "at", "toSorted", "toReversed", "with"
  ]

/-- Allowed pure methods on `string`. -/
def allowedStringMethods : List String :=
  [ "slice", "startsWith", "endsWith", "includes", "trim", "split", "toLowerCase", "toUpperCase" ]

/-- Allowed pure properties on `readonly T[]` and `string`. -/
def allowedBuiltinProps : List String :=
  [ "length" ]

/-- Prototype / reflection member names ALWAYS forbidden on property access (defense-in-depth
    on top of `ownProps` whitelist, blocking `fn.constructor.call(...)` RCE and `Object.prototype` leaks). -/
def forbiddenProtoProps : List String :=
  [ "constructor", "prototype", "__proto__", "call", "apply", "bind"
  , "toString", "valueOf", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable"
  ]

/-- Allowed ambient global value identifiers in `*.sound.ts`.
    EVERYTHING ELSE (`Object`, `Array`, `JSON`, `Math`, `Date`, `Proxy`, `Reflect`,
    `eval`, `fetch`, `globalThis`, `console`, `process`, etc.) is rejected automatically
    as unbound unless explicitly imported! -/
def allowedAmbientValues : List String :=
  [ "undefined" ]

/-- Allowed ambient global type identifiers in `*.sound.ts` (immutable types only).
    `Array<T>`, `Map<K,V>`, `Set<T>`, `ReadonlyMap`, `ReadonlySet`, `Object`, `Function`,
    `Record<K,V>` are NOT listed and are rejected automatically. -/
def allowedAmbientTypes : List String :=
  [ "ReadonlyArray", "Readonly", "AbortSignal" ]

/-- Allowed `Effect.*` namespace members (5 core primitives + `ok`/`err`/`gen`). -/
def allowedEffectMembers : List String :=
  [ "pure", "ok", "err", "fold", "all", "race", "bracket", "gen" ]

/-- Allowed `Decode.*` namespace members (parametricity-safe declarative decoders).
    Notice `runDecoder` is intentionally EXCLUDED (outer `.ts` entrypoints only). -/
def allowedDecodeMembers : List String :=
  [ "string", "number", "boolean", "undefined", "null", "literal"
  , "array", "object", "union", "sealed", "parseJson"
  ]

/-- Allowed `sound-ts` runtime imports inside `*.sound.ts`.
    Notice `runEffect`, `runEffectWithSignal`, and `runDecoder` are intentionally EXCLUDED
    (allowed only in outer `.ts` entrypoints). -/
def allowedSoundTsValueImports : List String :=
  [ "Sealed", "IntRange", "Effect", "Decode", "external", "law", "deepEqual", "repeat" ]

/-- Allowed `sound-ts` type imports inside `*.sound.ts`. -/
def allowedSoundTsTypeImports : List String :=
  [ "Infer", "Effect", "Result", "ExitCase", "Decoder", "SealedValue", "IntRangeValue", "External" ]

/-- Human- and AI-readable Mini-TS grammar report emitted by `sound-ts grammar`. -/
def renderGrammarReport : String :=
  let binOps := String.intercalate "  " (allowedBinaryOps.map (·.2))
  let unOps := String.intercalate "  " (allowedUnaryOps.map (·.2))
  let arrM := String.intercalate ", " allowedArrayMethods
  let strM := String.intercalate ", " allowedStringMethods
  let effM := String.intercalate ", " (allowedEffectMembers.map (fun m => s!"Effect.{m}"))
  let decM := String.intercalate ", " (allowedDecodeMembers.map (fun m => s!"Decode.{m}"))
  let valImp := String.intercalate ", " allowedSoundTsValueImports
  let tyImp := String.intercalate ", " allowedSoundTsTypeImports
  let ambTy := String.intercalate ", " allowedAmbientTypes
  String.intercalate "\n"
    [ "SoundTS Mini-TS Whitelist Grammar (generated from formal/SoundTs/Kernel/MiniTsSpec.lean):"
    , ""
    , "  Imports (strict boundary whitelist):"
    , "    value imports: ONLY `sound-ts`, `*.sound.ts`, or `*.raw.ts` (usable ONLY inside `external({ fn })`)"
    , "    type imports:  `import type { ... }` from `sound-ts`, `*.sound.ts`, `*.sig.ts`, or `*.raw.ts`"
    , "    (named imports only; arbitrary npm / `node:*` imports are forbidden in `*.sound.ts`)"
    , ""
    , "  Top-level declarations:"
    , "    export type / type (acyclic — no recursive types), export interface / interface (readonly, no `?`),"
    , "    function / export function (no overloads, no recursion, no optional/default params),"
    , "    const / export const, export { ... },"
    , "    Sealed(name, pred), Sealed.opaque(name), Sealed.withSeal(name, pred) (unique top-level names),"
    , "    IntRange(name, min, max), external({ name, fn, decode, onError }), law(fn)"
    , ""
    , "  Statements (inside functions & Effect.gen):"
    , "    const x = expr (or simple object/array destructuring, no defaults),"
    , "    if (...) { ... } else { ... }, switch (...) { case ... }, return expr"
    , "    (ALL loops, let/var, reassignment, throw, try/catch/finally, unused Effect rejected)"
    , ""
    , "  Expressions:"
    , "    literals (int/string/bool/template/null/undefined), identifiers (scoped whitelist),"
    , "    readonly object literals, array literals, declared property access (no prototype/reflection),"
    , "    tuple/array numeric index, pure calls, arrow functions, ternary ?:, parenthesized expressions,"
    , "    yield* (inside Effect.gen only)"
    , s!"    binary ops: {binOps} (`===`/`!==` forbidden on type parameters & objects)"
    , s!"    unary ops:  {unOps}"
    , ""
    , "  Types (fail-closed acyclic whitelist):"
    , "    boolean, string, number, bigint, undefined, void, never, unknown, literals,"
    , "    unions (|), intersections (&), readonly T[], readonly [...], { readonly k: T } (no `?`),"
    , "    function types (x: A) => B (no method syntax, no `?`), typeof X, type references"
    , s!"    ambient types: {ambTy}"
    , ""
    , "  Builtins & pure methods:"
    , s!"    sound-ts values: {valImp} (runEffect / runDecoder forbidden in *.sound.ts)"
    , s!"    sound-ts types:  {tyImp}"
    , s!"    Effect members:  {effM}"
    , s!"    Decode members:  {decM}"
    , s!"    array methods:   {arrM}"
    , s!"    string methods:  {strM}"
    ]

end SoundTs.Kernel
