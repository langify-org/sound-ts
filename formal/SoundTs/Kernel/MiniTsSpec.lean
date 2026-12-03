/-!
# SoundTs.Kernel.MiniTsSpec

Single declarative source of truth for the Mini-TS whitelist grammar and typed operator/method
specifications. Both `Elaborate.lean` and `sound-ts grammar` read directly from these tables.
-/

namespace SoundTs.Kernel

/-! ### 1. Typed Operator & Method Whitelist Specifications -/

inductive BinOpRule where
  | numStrOrBigInt -- `+`: both num, both str, or both bigint (blocks `"" + T` / `"" + obj`!)
  | numOrBigInt    -- `-`, `*`, `<`, `<=`, `>`, `>=`: both num or both bigint
  | boolOnly       -- `&&`, `||`: strict boolean on both sides
  | eqRule         -- `===`, `!==`: no type params; both primEq or either nullish
  deriving Repr, DecidableEq

structure BinOpSpec where
  syntaxKind : String
  sym        : String
  rule       : BinOpRule
  deriving Repr, DecidableEq

inductive UnOpRule where
  | numOrBigInt -- unary `-`
  | boolOnly    -- unary `!`
  deriving Repr, DecidableEq

structure UnOpSpec where
  syntaxKind : String
  sym        : String
  rule       : UnOpRule
  deriving Repr, DecidableEq

structure MethodSpec where
  name    : String
  minArgs : Nat
  maxArgs : Nat
  boolRet : Bool := false -- Axiom 4: predicate callback must return strict `boolean`
  deriving Repr, DecidableEq

/-- Allowed pure binary operators in Mini-TS with mandatory type rules (drift impossible!). -/
def allowedBinaryOps : List BinOpSpec :=
  [ { syntaxKind := "PlusToken",                    sym := "+",   rule := .numStrOrBigInt }
  , { syntaxKind := "MinusToken",                   sym := "-",   rule := .numOrBigInt }
  , { syntaxKind := "AsteriskToken",                sym := "*",   rule := .numOrBigInt }
  , { syntaxKind := "LessThanToken",                sym := "<",   rule := .numOrBigInt }
  , { syntaxKind := "LessThanEqualsToken",          sym := "<=",  rule := .numOrBigInt }
  , { syntaxKind := "GreaterThanToken",             sym := ">",   rule := .numOrBigInt }
  , { syntaxKind := "GreaterThanEqualsToken",       sym := ">=",  rule := .numOrBigInt }
  , { syntaxKind := "AmpersandAmpersandToken",      sym := "&&",  rule := .boolOnly }
  , { syntaxKind := "BarBarToken",                  sym := "||",  rule := .boolOnly }
  , { syntaxKind := "EqualsEqualsEqualsToken",      sym := "===", rule := .eqRule }
  , { syntaxKind := "ExclamationEqualsEqualsToken", sym := "!==", rule := .eqRule }
  ]

/-- Allowed pure prefix unary operators with mandatory type rules. -/
def allowedUnaryOps : List UnOpSpec :=
  [ { syntaxKind := "MinusToken",       sym := "-", rule := .numOrBigInt }
  , { syntaxKind := "ExclamationToken", sym := "!", rule := .boolOnly }
  ]

/-- Purely parametric, total methods on `readonly T[]` (direct call position ONLY).
    `Array.isArray`-inspecting methods (`concat`, `flat`, `flatMap`) live in `Arr.*` pure helpers
    (see `SoundTs.Layered.isArray_impossible_in_layer0`); partial/value-inspecting methods are excluded. -/
def allowedArrayMethods : List MethodSpec :=
  [ { name := "map",        minArgs := 1, maxArgs := 1 }
  , { name := "filter",     minArgs := 1, maxArgs := 1, boolRet := true }
  , { name := "every",      minArgs := 1, maxArgs := 1, boolRet := true }
  , { name := "some",       minArgs := 1, maxArgs := 1, boolRet := true }
  , { name := "find",       minArgs := 1, maxArgs := 1, boolRet := true }
  , { name := "findIndex",  minArgs := 1, maxArgs := 1, boolRet := true }
  , { name := "reduce",     minArgs := 2, maxArgs := 2 }
  , { name := "slice",      minArgs := 0, maxArgs := 2 }
  , { name := "at",         minArgs := 1, maxArgs := 1 }
  , { name := "toReversed", minArgs := 0, maxArgs := 0 }
  ]

/-- Pure total methods on `string` (direct call position ONLY). -/
def allowedStringMethods : List MethodSpec :=
  [ { name := "slice",       minArgs := 0, maxArgs := 2 }
  , { name := "startsWith",  minArgs := 1, maxArgs := 2 }
  , { name := "endsWith",    minArgs := 1, maxArgs := 2 }
  , { name := "includes",    minArgs := 1, maxArgs := 2 }
  , { name := "trim",        minArgs := 0, maxArgs := 0 }
  , { name := "split",       minArgs := 1, maxArgs := 2 }
  , { name := "toLowerCase", minArgs := 0, maxArgs := 0 }
  , { name := "toUpperCase", minArgs := 0, maxArgs := 0 }
  ]

def allowedBuiltinProps : List String := ["length"]

def forbiddenProtoProps : List String :=
  [ "constructor", "prototype", "__proto__", "call", "apply", "bind"
  , "toString", "valueOf", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable"
  ]

def allowedAmbientValues : List String := ["undefined"]
def allowedAmbientTypes  : List String := ["ReadonlyArray", "Readonly"]

def allowedPrimTypeKeywords : List String :=
  ["StringKeyword", "NumberKeyword", "BooleanKeyword", "BigIntKeyword",
   "UndefinedKeyword", "NullKeyword", "VoidKeyword", "NeverKeyword"]

def allowedEffectMembers : List String :=
  ["pure", "ok", "err", "fold", "all", "race", "bracket", "gen"]

def allowedDecodeMembers : List String :=
  ["string", "number", "boolean", "undefined", "null", "literal", "array", "object", "union", "sealed", "parseJson"]

def allowedArrMembers : List String :=
  ["concat", "flatMap", "flat"]

def allowedSoundTsValueImports : List String :=
  ["Sealed", "IntRange", "Effect", "Decode", "Arr", "external", "law", "deepEqual", "repeat"]

def allowedSoundTsTypeImports : List String :=
  ["Infer", "Effect", "Result", "ExitCase", "Decoder", "SealedValue", "OpaqueBrand", "IntRangeValue", "External"]

/-- Maximum Cartesian-product cardinality for exhaustive finite-domain `law` verification (zero `[T]`). -/
def finiteCardinalityLimit : Nat := 1024

/-- Human- and AI-readable Mini-TS grammar report emitted by `sound-ts grammar`. -/
def renderGrammarReport : String :=
  let binOps := String.intercalate "  " (allowedBinaryOps.map (·.sym))
  let unOps  := String.intercalate "  " (allowedUnaryOps.map (·.sym))
  let arrM   := String.intercalate ", " (allowedArrayMethods.map (·.name))
  let strM   := String.intercalate ", " (allowedStringMethods.map (·.name))
  let effM   := String.intercalate ", " (allowedEffectMembers.map (fun m => s!"Effect.{m}"))
  let decM   := String.intercalate ", " (allowedDecodeMembers.map (fun m => s!"Decode.{m}"))
  let valImp := String.intercalate ", " allowedSoundTsValueImports
  let tyImp  := String.intercalate ", " allowedSoundTsTypeImports
  let ambTy  := String.intercalate ", " allowedAmbientTypes
  String.intercalate "\n"
    [ "SoundTS Mini-TS Whitelist Grammar (generated from formal/SoundTs/Kernel/MiniTsSpec.lean):"
    , ""
    , "  Imports (strict one-way boundary whitelist):"
    , "    value imports: ONLY `sound-ts`, `*.sound.ts`, or `*.raw.ts` (usable ONLY as `external({ fn })`)"
    , "    type imports:  ONLY `sound-ts` or `*.sound.ts` (never `*.raw.ts` or `*.sig.ts`)"
    , "    (named imports only; `export ... from`, npm, and `node:*` imports are forbidden)"
    , ""
    , "  Top-level declarations (strict define-before-use lexical DAG — no recursion, cyclic types, or TDZ):"
    , "    type / export type (no `interface`, no recursive types),"
    , "    function / export function (no overloads, no recursion, no optional/default/rest params),"
    , "    const / export const (simple identifier binding only; no `export { ... }`),"
    , "    Sealed(name, pred?) (+ module-local `Sealed.seal(Brand, expr)`),"
    , "    IntRange(name, min, max) (+ `IntRange.seal(Brand, expr)`), external({ name, fn, decode, onError }), law(fn)"
    , ""
    , "  Statements (inside functions & Effect.gen):"
    , "    const x = expr (simple identifier only; no destructuring), if (bool) { ... } else { ... }, return expr"
    , "    (ALL loops, switch/break, let/var, reassignment, throw, try/catch/finally, unused Effect rejected)"
    , ""
    , "  Expressions:"
    , "    literals (no template literals `${...}`), identifiers (define-before-use scope),"
    , "    readonly object/array literals, declared property access (no prototype/reflection or method tear-off),"
    , "    array numeric index or fixed-tuple literal index, pure calls, arrow functions, ternary (bool ? t : f),"
    , "    yield* (inside Effect.gen only)"
    , s!"    binary ops: {binOps} (`+` strictly same-type num/str/bigint; `===`/`!==` forbidden on type params & objects; `&&`/`||`/`!` require boolean)"
    , s!"    unary ops:  {unOps}"
    , ""
    , "  Types (fail-closed define-before-use whitelist):"
    , "    boolean, string, number, bigint, undefined, void, never, null, literals,"
    , "    unions (|), intersections (&), readonly T[], readonly [...], { readonly k: T } (no `?`),"
    , "    function types (x: A) => B (no method syntax, no `?`), typeof X, type references"
    , s!"    ambient types: {ambTy}"
    , ""
    , "  Builtins & pure methods (direct call position only for array/string methods):"
    , s!"    sound-ts values: {valImp} (runEffect / runDecoder forbidden in *.sound.ts)"
    , s!"    sound-ts types:  {tyImp}"
    , s!"    Effect members:  {effM}"
    , s!"    Decode members:  {decM}"
    , s!"    array methods:   {arrM} (purely parametric total subset only)"
    , s!"    string methods:  {strM}"
    ]

end SoundTs.Kernel
