import Lean.Data.Json

/-!
# SoundTs.Kernel.RawAst

Minimal JSON wire schema and field accessors for TypeScript's mechanically dumped AST (`dumpNode`)
and interned `typeTable` (`internType`) from `packages/sound-ts/src/bridge.ts`.

`Elaborate.lean` walks raw `Json` AST nodes directly in ONE pass into 7-ctor `CoreTerm` /
`CoreModule` — ZERO intermediate `Surf*` AST duplication!
-/

namespace SoundTs.Kernel

open Lean (Json ToJson FromJson fromJson?)

/-- Source location for diagnostics and mutant span targeting. -/
structure SpanIR where
  line : Nat := 1
  col  : Nat := 1
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Raw property fact mechanically extracted from a `ts.Type` object property (zero SoundTS policy). -/
structure RawTsProp where
  name           : String
  tyId           : Nat
  isMutable      : Bool := false
  fromRuntime    : Bool := false
  fromDefaultLib : Bool := false
  deriving Repr, DecidableEq, FromJson

/-- Mechanically interned `ts.Type` node stored once per unique `ts.Type` in `CheckRequestIR.typeTable`.
    Decoded once into unified `MiniTy` in `TsType.lean`. -/
inductive RawTsType where
  | prim    (kind : String)
  | numLit  (text : String)
  | strLit  (text : String)
  | boolLit (val : Bool)
  | tparam  (baseId : Option Nat := none)
  | union   (members : List Nat)
  | inter   (members : List Nat)
  | tuple   (isReadonly : Bool) (isFixed : Bool) (elems : List Nat)
  | array   (isReadonly : Bool) (elemId : Nat)
  | fn      (sigs : List (List Nat × Nat))
  | record  (origin : String) (symName : String) (typeArgs : List Nat) (props : List RawTsProp)
  | other
  deriving Repr, DecidableEq, FromJson

instance : Inhabited RawTsType := ⟨.other⟩

/-- Minimal per-node `TypeChecker` reference pointing into `CheckRequestIR.typeTable`. -/
structure RawTypeMeta where
  tyId          : Nat := 0
  ctxTyId       : Option Nat := none
  typeText      : String := ""
  soundTsSymbol : String := ""
  callArgPairs  : List (Nat × Nat) := []
  deriving Repr, DecidableEq, FromJson

/-- Raw JSON AST accessors shared directly by `Elaborate.lean`. -/
def jField? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v     => some v
  | .error _  => none

def jStr (j : Json) (k : String) : String :=
  match jField? j k with | some (.str s) => s | _ => ""

def jBool (j : Json) (k : String) : Bool :=
  match jField? j k with | some (.bool b) => b | _ => false

def jArr (j : Json) (k : String) : List Json :=
  match jField? j k with | some (.arr xs) => xs.toList | _ => []

def jHas (j : Json) (k : String) : Bool := (jField? j k).isSome
def jKind (j : Json) : String := jStr j "kind"

def jSpan (j : Json) : SpanIR :=
  match jField? j "span" with
  | some sj => match fromJson? (α := SpanIR) sj with | .ok sp => sp | .error _ => {}
  | none    => {}

def jMeta (j : Json) : Option RawTypeMeta :=
  (jField? j "tm").bind fun mj => match fromJson? (α := RawTypeMeta) mj with | .ok m => some m | .error _ => none

def jMods (j : Json) : List String :=
  (jArr j "modifiers").map fun m =>
    let k := jKind m
    let base := if k.endsWith "Keyword" then (k.dropEnd 7).toString else k
    base.toLower

def jStrArr (j : Json) (k : String) : List String :=
  (jArr j k).filterMap fun | .str s => some s | _ => none

def jInstPairs (j : Json) : List (Nat × Nat) :=
  match jField? j "instPairs" with
  | some pj => match fromJson? (α := List (Nat × Nat)) pj with | .ok ps => ps | .error _ => []
  | none    => []

def jIdentText? (j : Json) : Option String :=
  if jKind j == "Identifier" then some (jStr j "text") else none

def jStaticKey? (n : Json) : Option String :=
  match jKind n with
  | "Identifier" | "StringLiteral" | "NumericLiteral" | "NoSubstitutionTemplateLiteral" => some (jStr n "text")
  | _ => none

structure RawTsFile where
  filePath     : String
  isSoundFile  : Bool
  isTargetFile : Bool := true
  waivers      : List String := []
  items        : List Json

instance : FromJson RawTsFile where
  fromJson? j := do
    let filePath     ← j.getObjValAs? String "filePath"
    let isSoundFile  ← j.getObjValAs? Bool "isSoundFile"
    let isTargetFile := match j.getObjValAs? Bool "isTargetFile" with | .ok b => b | .error _ => true
    let waivers      := jStrArr j "waivers"
    let rawItems     ← j.getObjValAs? (Array Json) "items"
    pure { filePath, isSoundFile, isTargetFile, waivers, items := rawItems.toList }

end SoundTs.Kernel
