import Lean.Data.Json

/-!
  SoundTs/Ts/Cst.lean
  ====================
  100% domain-agnostic TypeScript Concrete Syntax Tree (CST) data types, total
  fuel-bounded JSON decoder, and pure UTF-8-safe leaf spell-check against raw source.

  Imports ONLY `Lean.Data.Json`. ZERO `partial def`, ZERO `sorry`, ZERO `IO`.
-/

namespace SoundTs

open Lean (Json FromJson)

structure TsSpan where
  line : Nat := 0
  col  : Nat := 0
  deriving Repr, DecidableEq, FromJson

inductive TsCstNode where
  | leaf (kind : String) (span : TsSpan) (raw : String)
         (cooked? : Option String := none) (illFormed : Bool := false)
  | branch (kind : String) (span : TsSpan) (children : List TsCstNode)
  deriving Repr

def TsCstNode.kind : TsCstNode → String
  | .leaf k .. | .branch k .. => k

def TsCstNode.span : TsCstNode → TsSpan
  | .leaf _ sp .. | .branch _ sp .. => sp

structure TsParseError where
  message : String
  span    : TsSpan := {}
  deriving Repr, DecidableEq, FromJson

structure TsFileSnapshot where
  filePath        : String
  source          : String
  illFormedSource : Bool := false
  parseErrors     : List TsParseError := []
  root?           : Option TsCstNode := none
  deriving Repr

structure TsProjectSnapshot where
  files : List TsFileSnapshot
  deriving Repr

/-! ### Total Fuel-Bounded JSON Decoder -/

private def getOptField (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v     => some v
  | .error _  => none

private def getStr (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .ok v    => v.getStr?
  | .error e => .error s!"missing '{k}': {e}"

private def getSpan (j : Json) (k : String) : Except String TsSpan :=
  match j.getObjVal? k with
  | .ok v    => Lean.fromJson? (α := TsSpan) v
  | .error e => .error s!"missing '{k}': {e}"

private def getArr (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjVal? k with
  | .ok v    => return (← v.getArr?).toList
  | .error e => .error s!"missing array '{k}': {e}"

def decodeTsCstNode : Nat → Json → Except String TsCstNode
  | 0, _ => .error "TsCstNode nesting exceeded fuel limit"
  | fuel + 1, j => do
      let kind ← getStr j "kind"
      let span ← getSpan j "span"
      match getOptField j "raw", getOptField j "children" with
      | some rawJ, none =>
          let raw ← rawJ.getStr?
          let cooked? ← match getOptField j "cooked" with
            | none    => pure none
            | some cj => pure (some (← cj.getStr?))
          let illFormed ← match getOptField j "illFormed" with
            | none    => pure false
            | some bj => bj.getBool?
          pure (.leaf kind span raw cooked? illFormed)
      | none, some kidsJ =>
          if (getOptField j "cooked").isSome || (getOptField j "illFormed").isSome then
            .error s!"branch TsCstNode '{kind}' cannot carry leaf fields"
          else
            let kids ← (← kidsJ.getArr?).toList.mapM (decodeTsCstNode fuel)
            pure (.branch kind span kids)
      | _, _ =>
          .error s!"TsCstNode '{kind}' must have exactly one of 'raw' or 'children'"

def decodeTsFileSnapshot (fuel : Nat) (j : Json) : Except String TsFileSnapshot := do
  let filePath ← getStr j "filePath"
  let source ← getStr j "source"
  let illFormedSource ← match getOptField j "illFormedSource" with
    | none    => pure false
    | some bj => bj.getBool?
  let parseErrors ← (← getArr j "parseErrors").mapM (Lean.fromJson? (α := TsParseError))
  let root? ← match getOptField j "root" with
    | none    => pure none
    | some rj => pure (some (← decodeTsCstNode fuel rj))
  pure { filePath, source, illFormedSource, parseErrors, root? }

def decodeTsProjectSnapshot (j : Json) (fuel : Nat := 512) : Except String TsProjectSnapshot := do
  pure { files := ← (← getArr j "files").mapM (decodeTsFileSnapshot fuel) }

/-! ### Pure UTF-8-Safe Leaf Spell-Check -/

private def isJsLineTerm (c : Char) : Bool :=
  let n := c.toNat
  n == 0x0A || n == 0x0D || n == 0x2028 || n == 0x2029

private def isJsWhitespace (c : Char) : Bool :=
  let n := c.toNat
  n == 0x09 || n == 0x0A || n == 0x0B || n == 0x0C || n == 0x0D ||
  n == 0x20 || n == 0xA0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200A) ||
  n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
  n == 0x3000 || n == 0xFEFF

private def skipLineComment : List Char → List Char
  | [] => []
  | c :: cs => if isJsLineTerm c then cs else skipLineComment cs

private theorem skipLineComment_length_le (cs : List Char) :
    (skipLineComment cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [skipLineComment]
  | cons c tl ih =>
      simp only [skipLineComment]
      split <;> simp <;> omega

private def skipBlockComment : List Char → Option (List Char)
  | [] => none
  | c :: cs =>
      match c, cs with
      | '*', '/' :: rest => some rest
      | _, _ => skipBlockComment cs

private theorem skipBlockComment_length_le (cs r : List Char)
    (h : skipBlockComment cs = some r) : r.length ≤ cs.length := by
  induction cs generalizing r with
  | nil => simp [skipBlockComment] at h
  | cons c tl ih =>
      simp only [skipBlockComment] at h
      split at h
      · cases h; simp; omega
      · have := ih r h; simp; omega

private def skipTrivia (cs : List Char) : Except String (List Char) :=
  match cs with
  | [] => .ok []
  | '/' :: '/' :: rest =>
      have : (skipLineComment rest).length < ('/' :: '/' :: rest).length := by
        have := skipLineComment_length_le rest; simp; omega
      skipTrivia (skipLineComment rest)
  | '/' :: '*' :: rest =>
      match h : skipBlockComment rest with
      | none => .error "Unterminated block comment in source."
      | some rest' =>
          have : rest'.length < ('/' :: '*' :: rest).length := by
            have := skipBlockComment_length_le rest rest' h; simp; omega
          skipTrivia rest'
  | c :: rest =>
      if isJsWhitespace c then skipTrivia rest
      else .ok (c :: rest)
termination_by cs.length

private def consumeExact : List Char → List Char → Option (List Char)
  | [], src => some src
  | c :: cs, s :: ss => if c == s then consumeExact cs ss else none
  | _ :: _, [] => none

mutual
  private def checkLeafSpell : TsCstNode → List Char → Except String (List Char)
    | .leaf kind sp raw _ illFormed, src => do
        if illFormed then
          .error s!"Ill-formed UTF-16 token ({kind}) at {sp.line}:{sp.col}."
        else if raw.isEmpty then
          if kind == "EndOfFileToken" || kind == "SyntaxList" || kind == "OmittedExpression" then
            .ok src
          else
            .error s!"Unexpected empty leaf token '{kind}' at {sp.line}:{sp.col}."
        else
          let src1 ← skipTrivia src
          match consumeExact raw.toList src1 with
          | some rest => .ok rest
          | none =>
              .error s!"CST leaf mismatch at {sp.line}:{sp.col} ({kind}): expected '{raw}'."
    | .branch _ _ children, src => checkLeavesSpell children src

  private def checkLeavesSpell : List TsCstNode → List Char → Except String (List Char)
    | [], src => .ok src
    | n :: ns, src => do
        let src' ← checkLeafSpell n src
        checkLeavesSpell ns src'
end

/-- Verify that the CST leaves spell the exact raw source text (modulo JS whitespace and comments)
    and contain no ill-formed UTF-16 surrogates. -/
def verifyLeavesSpellSource (f : TsFileSnapshot) : Except String Unit := do
  if f.illFormedSource then
    .error s!"Source file '{f.filePath}' contains lone UTF-16 surrogate."
  else if !f.parseErrors.isEmpty then
    .error s!"Source file '{f.filePath}' has TypeScript parse errors."
  else
    match f.root? with
    | none => .error s!"Missing CST root for '{f.filePath}'."
    | some root =>
        let rem ← checkLeafSpell root f.source.toList
        let tail ← skipTrivia rem
        if tail.isEmpty then .ok ()
        else .error s!"Trailing unparsed source text in '{f.filePath}' after CST leaves."

end SoundTs
