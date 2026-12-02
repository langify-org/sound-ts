import Lean.Data.Json
import SoundTs.Syntax
import SoundTs.Kernel.RawAst

/-!
# SoundTs.Kernel.CoreAst

The closed-world Mini-TS core IR (`CoreType`, `CoreExpr`, `CoreStmt`, `CoreModule`)
produced ONLY by Lean's whitelist elaborator (`Elaborate.lean`), plus the JSON
request/response envelopes for `sound-ts-kernel`.

Any `*.sound.ts` file that successfully elaborates into a `CoreModule` is guaranteed to
use ONLY whitelisted syntax, whitelisted immutable types, whitelisted scopes, whitelisted
imports, and capability-safe `Sealed` / `IntRange` calls. All downstream analyses
(type-cycle DAG, recursion DAG, 53-bit `SoundTs.inferInterval`, unused-Effect checks,
global brand uniqueness, transitive `sound-ts axioms`, `*.sig.ts` emission, and Phase 3
mutation/equivalence checking) run directly on `CoreModule`.
-/

namespace SoundTs.Kernel

open Lean (Json ToJson FromJson toJson fromJson?)

/-! ### 1. Certified Interval & Equivalence Expression IRs -/

/-- Integer expression IR extracted from `CoreExpr` and fed to Phase 1 `SoundTs.inferInterval`. -/
inductive IntervalExprIR where
  | var         (name : String)
  | intLit      (value : Int)
  | add         (lhs rhs : IntervalExprIR)
  | sub         (lhs rhs : IntervalExprIR)
  | mul         (lhs rhs : IntervalExprIR)
  | neg         (arg : IntervalExprIR)
  | seal        (lo hi : Int) (arg : IntervalExprIR)
  | letE        (name : String) (bound body : IntervalExprIR)
  | unsupported (reason : String)
  deriving Repr, DecidableEq, ToJson, FromJson

instance : Inhabited IntervalExprIR := ⟨.unsupported ""⟩

structure IntervalVarIR where
  name : String
  lo   : Int
  hi   : Int
  deriving Repr, DecidableEq, ToJson, FromJson

structure CoreIntRangeCheck where
  fnName : String
  env    : List IntervalVarIR
  expr   : IntervalExprIR
  span   : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Pure Mini-TS expression subset IR for `SoundTs.isProvablyEquiv` checks. -/
inductive EquivExprIR where
  | var       (idx : Nat)
  | intLit    (value : Int)
  | boolLit   (value : Bool)
  | intLt     (a b : EquivExprIR)
  | intLe     (a b : EquivExprIR)
  | intEq     (a b : EquivExprIR)
  | bNot      (a : EquivExprIR)
  | bAnd      (a b : EquivExprIR)
  | bOr       (a b : EquivExprIR)
  | ite       (c t f : EquivExprIR)
  | isEmpty   (xs : EquivExprIR)
  | listNil
  | listMap   (fn xs : EquivExprIR)
  | listFoldl (step init xs : EquivExprIR)
  deriving Repr, DecidableEq, ToJson, FromJson

def EquivExprIR.toExpr : EquivExprIR → SoundTs.Expr
  | .var i            => .var i
  | .intLit n         => .intLit n
  | .boolLit b        => .boolLit b
  | .intLt a b        => .intLt a.toExpr b.toExpr
  | .intLe a b        => .intLe a.toExpr b.toExpr
  | .intEq a b        => .intEq a.toExpr b.toExpr
  | .bNot a           => .bNot a.toExpr
  | .bAnd a b         => .bAnd a.toExpr b.toExpr
  | .bOr a b          => .bOr a.toExpr b.toExpr
  | .ite c t f        => .ite c.toExpr t.toExpr f.toExpr
  | .isEmpty xs       => .isEmpty xs.toExpr
  | .listNil          => .listNil .unit
  | .listMap fn xs    => .listMap fn.toExpr xs.toExpr
  | .listFoldl s i xs => .listFoldl s.toExpr i.toExpr xs.toExpr

/-! ### 2. Unified Mini-TS Core IR (`CoreType`, `CoreExpr`, `CoreStmt`, `CoreModule`) -/

inductive CoreType where
  | prim        (name : String)
  | lit         (text : String)
  | union       (members : List CoreType)
  | inter       (members : List CoreType)
  | readonlyArr (elem : CoreType)
  | readonlyTup (elems : List CoreType)
  | record      (fields : List (String × CoreType))
  | fn          (tparams : List String) (params : List (String × CoreType)) (ret : CoreType)
  | typeOf      (ident : String)
  | ref         (name : String) (args : List CoreType)
  | invalid
  deriving Repr

instance : Inhabited CoreType := ⟨.invalid⟩

inductive CorePattern where
  | ident    (name : String)
  | objDestr (fields : List (String × String)) -- (propName, localName)
  | arrDestr (names : List String)
  deriving Repr

def CorePattern.boundNames : CorePattern → List String
  | .ident n      => [n]
  | .objDestr fs  => fs.map (·.2)
  | .arrDestr ns  => ns

structure CoreParam where
  name        : String
  rangeBounds : Option (Int × Int) := none
  deriving Repr

mutual
  inductive CoreExpr where
    | intLit    (val : Int)
    | numLit    (text : String)
    | strLit    (text : String)
    | boolLit   (val : Bool)
    | nullLit
    | var       (name : String) (span : SpanIR := {})
    | template  (parts : List CoreExpr)
    | unary     (op : String) (arg : CoreExpr)
    | binary    (op : String) (lhs rhs : CoreExpr)
    | ternary   (cond thn els : CoreExpr)
    | arrayLit  (elems : List CoreExpr)
    | objLit    (fields : List (String × CoreExpr))
    | propGet   (obj : CoreExpr) (prop : String)
    | indexGet  (obj idx : CoreExpr)
    | call      (callee : CoreExpr) (args : List CoreExpr) (span : SpanIR := {})
    | sealCall  (sealKind : String) (sealerName : String) (arg : CoreExpr)
    | intSeal   (lo hi : Int) (arg : CoreExpr) (span : SpanIR := {})
    | arrow     (params : List CoreParam) (body : CoreFnBody)
    | effectGen (body : List CoreStmt)
    | yieldStar (eff : CoreExpr)
    | invalid
    deriving Repr

  inductive CoreStmt where
    | constDecl  (pat : CorePattern) (init : CoreExpr) (rangeBounds : Option (Int × Int)) (isEffect : Bool) (span : SpanIR := {})
    | ifStmt     (cond : CoreExpr) (thn : List CoreStmt) (els : List CoreStmt)
    | switchStmt (scrut : CoreExpr) (cases : List (Option CoreExpr × List CoreStmt))
    | returnStmt (expr : Option CoreExpr)
    | yieldStmt  (eff : CoreExpr)
    | breakStmt
    | block      (stmts : List CoreStmt)
    deriving Repr

  inductive CoreFnBody where
    | expr  (e : CoreExpr)
    | block (stmts : List CoreStmt)
    deriving Repr
end

instance : Inhabited CoreExpr := ⟨.invalid⟩
instance : Inhabited CoreStmt := ⟨.breakStmt⟩
instance : Inhabited CoreFnBody := ⟨.expr .invalid⟩

structure CoreImport where
  specifier          : String
  resolvedFile       : String
  resolvedKind       : String -- "sound-ts" | "sound-file" | "sig-file" | "raw-file" | "other"
  isTypeOnly         : Bool
  clauseText         : String
  typeOnlyClauseText : String := ""
  importedSoundTsTys : List String := []
  span               : SpanIR := {}
  deriving Repr

inductive SealedKind where
  | tryOnly
  | opaque
  | withSeal
  deriving Repr, DecidableEq

structure CoreSealed where
  kind       : SealedKind
  name       : String
  brandId    : String
  sealId     : String
  predBody   : Option CoreExpr := none
  isExported : Bool := false
  sigText    : String
  span       : SpanIR := {}
  deriving Repr

structure CoreIntRange where
  name       : String
  localName  : String
  lo         : Int
  hi         : Int
  isExported : Bool := false
  sigText    : String
  span       : SpanIR := {}
  deriving Repr

structure CoreExternal where
  externalName : String
  localName    : String
  typeText     : String
  isExported   : Bool
  span         : SpanIR := {}
  deriving Repr

structure CoreLaw where
  name           : String
  isFiniteDomain : Bool
  body           : CoreExpr
  isExported     : Bool := false
  sigText        : String
  span           : SpanIR := {}
  deriving Repr

structure CoreTypeDecl where
  name          : String
  tparams       : List String
  typeParamDecl : String := "" -- e.g. "<Id, Owner>"
  typeParamArgs : String := "" -- e.g. "<Id, Owner>"
  ty            : CoreType
  isExported    : Bool
  sigText       : String
  span          : SpanIR := {}
  deriving Repr

structure CoreFnDecl where
  name       : String
  params     : List CoreParam
  body       : CoreFnBody
  isExported : Bool
  sigText    : String
  span       : SpanIR := {}
  deriving Repr

structure CoreValDecl where
  name       : String
  init       : CoreExpr
  isExported : Bool
  sigText    : String
  span       : SpanIR := {}
  deriving Repr

structure CoreModule where
  filePath      : String
  sigFilePath   : String
  isTargetFile  : Bool := true
  imports       : List CoreImport
  typeDecls     : List CoreTypeDecl
  fnDecls       : List CoreFnDecl
  valDecls      : List CoreValDecl
  sealedDecls   : List CoreSealed
  intRangeDecls : List CoreIntRange
  externalDecls : List CoreExternal
  lawDecls      : List CoreLaw
  waivers       : List String
  deriving Repr

/-! ### 3. Effect Differential-Testing Oracle IR -/

inductive EffectProgIR where
  | pureOk  (val : String)
  | pureErr (err : String)
  | ext     (extId : String) (arg : String)
  | fold    (eff : EffectProgIR) (onOkPrefix : String) (onErrPrefix : String)
  | all     (effs : List EffectProgIR)
  | race    (head : EffectProgIR) (tail : List EffectProgIR)
  | bracket (rid : Nat) (acquire use release : EffectProgIR)
  deriving Repr

mutual
  def encodeEffectProgIR : EffectProgIR → Json
    | .pureOk v => Json.mkObj [("kind", "pureOk"), ("val", Lean.toJson v)]
    | .pureErr e => Json.mkObj [("kind", "pureErr"), ("err", Lean.toJson e)]
    | .ext id arg => Json.mkObj [("kind", "ext"), ("extId", Lean.toJson id), ("arg", Lean.toJson arg)]
    | .fold eff okP errP =>
        Json.mkObj [("kind", "fold"), ("eff", encodeEffectProgIR eff),
                    ("onOkPrefix", Lean.toJson okP), ("onErrPrefix", Lean.toJson errP)]
    | .all effs => Json.mkObj [("kind", "all"), ("effs", Json.arr (encodeEffectProgIRList effs).toArray)]
    | .race h t =>
        Json.mkObj [("kind", "race"), ("head", encodeEffectProgIR h),
                    ("tail", Json.arr (encodeEffectProgIRList t).toArray)]
    | .bracket rid a u r =>
        Json.mkObj [("kind", "bracket"), ("rid", Lean.toJson rid),
                    ("acquire", encodeEffectProgIR a), ("use", encodeEffectProgIR u), ("release", encodeEffectProgIR r)]

  def encodeEffectProgIRList : List EffectProgIR → List Json
    | [] => []
    | x :: xs => encodeEffectProgIR x :: encodeEffectProgIRList xs
end

instance : ToJson EffectProgIR := ⟨encodeEffectProgIR⟩

private partial def effectProgIRFromJson (j : Json) : Except String EffectProgIR := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "pureOk"  => return .pureOk (← j.getObjValAs? String "val")
  | "pureErr" => return .pureErr (← j.getObjValAs? String "err")
  | "ext"     => return .ext (← j.getObjValAs? String "extId") (← j.getObjValAs? String "arg")
  | "fold" =>
      let eff ← effectProgIRFromJson (← j.getObjVal? "eff")
      return .fold eff (← j.getObjValAs? String "onOkPrefix") (← j.getObjValAs? String "onErrPrefix")
  | "all" =>
      let arr ← j.getObjValAs? (Array Json) "effs"
      return .all (← arr.toList.mapM effectProgIRFromJson)
  | "race" =>
      let h ← effectProgIRFromJson (← j.getObjVal? "head")
      let arr ← j.getObjValAs? (Array Json) "tail"
      return .race h (← arr.toList.mapM effectProgIRFromJson)
  | "bracket" =>
      return .bracket (← j.getObjValAs? Nat "rid")
        (← effectProgIRFromJson (← j.getObjVal? "acquire"))
        (← effectProgIRFromJson (← j.getObjVal? "use"))
        (← effectProgIRFromJson (← j.getObjVal? "release"))
  | other => throw s!"Unknown EffectProgIR kind: {other}"

instance : FromJson EffectProgIR := ⟨effectProgIRFromJson⟩

structure ExtWorldEntryIR where
  extId         : String
  normalLatency : Nat := 1
  abortLatency  : Nat := 1
  throwsError   : Bool := false
  payload       : String := "ok"
  abortMessage  : String := "aborted"
  deriving Repr, DecidableEq, ToJson, FromJson

structure EffectOracleReqIR where
  prog     : EffectProgIR
  world    : List ExtWorldEntryIR
  schedule : List Nat
  maxSteps : Nat := 200
  deriving Repr, ToJson, FromJson

structure EffectOracleResIR where
  converged    : Bool
  outcomeKind  : String
  outcomeValue : String
  acquireCount : List (Nat × Nat)
  releaseCount : List (Nat × Nat)
  balanced     : Bool
  traceLength  : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

/-! ### 4. Diagnostics, `*.sig.ts`, `TrustAxioms`, and Top-Level RPC Envelope -/

structure DiagnosticIR where
  filePath : String
  code     : String
  message  : String
  span     : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

structure ExportedTypeSigIR where
  name          : String
  typeParamDecl : String := ""
  typeParamArgs : String := ""
  deriving Repr, DecidableEq, ToJson, FromJson

structure GeneratedSigIR where
  sourceFilePath : String
  sigFilePath    : String
  content        : String
  isTargetFile   : Bool := true
  exportedTypes  : List ExportedTypeSigIR := []
  deriving Repr, DecidableEq, ToJson, FromJson

structure ModuleAxiomsIR where
  filePath       : String
  platform       : String := "Mini-TS + tsc --strict + Node.js 26 (V8)"
  testingAxioms  : List String
  externalAxioms : List String
  mutantWaivers  : List String
  deriving Repr, DecidableEq, ToJson, FromJson

structure CheckRequestIR where
  files : List RawTsFile
  deriving Repr, ToJson, FromJson

structure CheckResponseIR where
  ok          : Bool
  diagnostics : List DiagnosticIR
  sigFiles    : List GeneratedSigIR
  axioms      : List ModuleAxiomsIR
  deriving Repr, DecidableEq, ToJson, FromJson

structure EquivRequestIR where
  lhs : EquivExprIR
  rhs : EquivExprIR
  deriving Repr, DecidableEq, ToJson, FromJson

structure EquivResponseIR where
  provablyEquiv : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

structure GrammarResponseIR where
  report : String
  deriving Repr, DecidableEq, ToJson, FromJson

inductive KernelRequest where
  | check        (req : CheckRequestIR)
  | grammar
  | equiv        (req : EquivRequestIR)
  | effectOracle (req : EffectOracleReqIR)
  deriving Repr, ToJson, FromJson

inductive KernelResponse where
  | check        (res : CheckResponseIR)
  | grammar      (res : GrammarResponseIR)
  | equiv        (res : EquivResponseIR)
  | effectOracle (res : EffectOracleResIR)
  | error        (message : String)
  deriving Repr, ToJson, FromJson

end SoundTs.Kernel
