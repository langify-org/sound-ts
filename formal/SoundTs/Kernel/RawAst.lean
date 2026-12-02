import Lean.Data.Json

/-!
# SoundTs.Kernel.RawAst

Generic, SoundTS-agnostic TypeScript AST + TypeChecker summary JSON schema dumped by
the ultra-thin `packages/sound-ts/src/bridge.ts` adapter (~180 lines).

The TypeScript bridge performs ZERO SoundTS classification or policy decisions: it walks
every `ts.Node` uniformly with `ts.forEachChild` and emits `RawTsNode`. All syntax
whitelisting, scope resolution, `Sealed`/`IntRange`/`law`/`external` recognition,
`*.sig.ts` emission, and `axioms` computation happen in Lean (`Elaborate.lean`).
-/

namespace SoundTs.Kernel

open Lean (Json ToJson FromJson toJson fromJson?)

/-- Source location for diagnostics. -/
structure SpanIR where
  line : Nat := 1
  col  : Nat := 1
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Minimal TypeChecker metadata attached mechanically by `bridge.ts`. -/
structure RawTypeMeta where
  typeText    : String := ""
  isArray     : Bool := false
  isString    : Bool := false
  isNumber    : Bool := false
  isEffect    : Bool := false
  isFinite    : Bool := false
  rangeBounds : Option (Int × Int) := none   -- from `IntRangeValue` `[RANGE_META]`
  brandBounds : Option (Int × Int) := none   -- from `IntRangeBrand` `{ min, max }`
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Generic TypeScript AST node dumped mechanically by `ts.forEachChild`. -/
inductive RawTsNode where
  | mk
      (kind           : String)
      (text           : String)
      (line           : Nat)
      (col            : Nat)
      (flags          : List String)
      (op             : String)
      (resolvedImport : String)
      (typeMeta       : Option RawTypeMeta)
      (children       : List RawTsNode)
  deriving Repr

def RawTsNode.kind : RawTsNode → String | .mk k _ _ _ _ _ _ _ _ => k
def RawTsNode.text : RawTsNode → String | .mk _ t _ _ _ _ _ _ _ => t
def RawTsNode.line : RawTsNode → Nat | .mk _ _ l _ _ _ _ _ _ => l
def RawTsNode.col : RawTsNode → Nat | .mk _ _ _ c _ _ _ _ _ => c
def RawTsNode.flags : RawTsNode → List String | .mk _ _ _ _ fl _ _ _ _ => fl
def RawTsNode.op : RawTsNode → String | .mk _ _ _ _ _ op _ _ _ => op
def RawTsNode.resolvedImport : RawTsNode → String | .mk _ _ _ _ _ _ ri _ _ => ri
def RawTsNode.typeMeta : RawTsNode → Option RawTypeMeta | .mk _ _ _ _ _ _ _ tm _ => tm
def RawTsNode.children : RawTsNode → List RawTsNode | .mk _ _ _ _ _ _ _ _ ch => ch
def RawTsNode.span (n : RawTsNode) : SpanIR := { line := n.line, col := n.col }
def RawTsNode.hasFlag (n : RawTsNode) (f : String) : Bool := n.flags.any (· == f)

mutual
  def encodeRawTsNode : RawTsNode → Json
    | .mk k t l c fl op ri tm ch =>
        Json.mkObj
          [ ("kind", Lean.toJson k)
          , ("text", Lean.toJson t)
          , ("line", Lean.toJson l)
          , ("col", Lean.toJson c)
          , ("flags", Lean.toJson fl)
          , ("op", Lean.toJson op)
          , ("resolvedImport", Lean.toJson ri)
          , ("typeMeta", Lean.toJson tm)
          , ("children", Json.arr (encodeRawTsNodeList ch).toArray)
          ]

  def encodeRawTsNodeList : List RawTsNode → List Json
    | [] => []
    | x :: xs => encodeRawTsNode x :: encodeRawTsNodeList xs
end

instance : ToJson RawTsNode := ⟨encodeRawTsNode⟩

private partial def decodeRawTsNode (j : Json) : Except String RawTsNode := do
  let kind ← j.getObjValAs? String "kind"
  let text := (j.getObjValAs? String "text").toOption.getD ""
  let line := (j.getObjValAs? Nat "line").toOption.getD 1
  let col := (j.getObjValAs? Nat "col").toOption.getD 1
  let flags := (j.getObjValAs? (List String) "flags").toOption.getD []
  let op := (j.getObjValAs? String "op").toOption.getD ""
  let ri := (j.getObjValAs? String "resolvedImport").toOption.getD ""
  let tm : Option RawTypeMeta :=
    match j.getObjVal? "typeMeta" with
    | .ok Json.null => none
    | .ok tj => (fromJson? (α := RawTypeMeta) tj).toOption
    | .error _ => none
  let ch ← match j.getObjValAs? (Array Json) "children" with
    | .ok arr => arr.toList.mapM decodeRawTsNode
    | .error _ => pure []
  return .mk kind text line col flags op ri tm ch

instance : FromJson RawTsNode := ⟨decodeRawTsNode⟩

/-- Single TypeScript source file dumped by `bridge.ts`. -/
structure RawTsFile where
  filePath    : String
  sigFilePath : String := ""
  isSoundFile : Bool
  waivers     : List String := []
  root        : RawTsNode
  deriving Repr, ToJson, FromJson

end SoundTs.Kernel
