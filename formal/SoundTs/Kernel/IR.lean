import Lean.Data.Json
import SoundTs.Interval
import SoundTs.Syntax
import SoundTs.Effect

/-!
# SoundTs.Kernel.IR

Typed JSON Intermediate Representation (IR) exchanged between the thin TypeScript
Compiler API bridge (`packages/sound-ts/src/bridge.ts`) and the certified Lean 4
kernel binary (`sound-ts-kernel`).

Design principle:
- The TypeScript bridge performs ZERO semantic policy decisions; it only dumps
  parsed syntax facts and `tsc` symbol/type metadata into this JSON IR.
- Every Mini-TS subset decision, 53-bit interval proof (`SoundTs.inferInterval`),
  `*.sig.ts` extraction rule, `sound-ts axioms` calculation, equivalent-mutant check
  (`SoundTs.isProvablyEquiv`), and `Effect` differential oracle (`SoundTs.runSteps`)
  lives in Lean 4.
-/

namespace SoundTs.Kernel

open Lean (Json ToJson FromJson toJson fromJson?)

/-- Source location for diagnostics. -/
structure SpanIR where
  line : Nat := 1
  col  : Nat := 1
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Integer expression IR passed from TS AST to Lean's proved `SoundTs.inferInterval`. -/
inductive IntervalExprIR where
  | var    (name : String)
  | intLit (value : Int)
  | add    (lhs rhs : IntervalExprIR)
  | sub    (lhs rhs : IntervalExprIR)
  | mul    (lhs rhs : IntervalExprIR)
  | neg    (arg : IntervalExprIR)
  | seal   (lo hi : Int) (arg : IntervalExprIR)
  | letE   (name : String) (bound body : IntervalExprIR)
  | unsupported (reason : String)
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Named interval variable binding `(name, lo, hi)` for `inferInterval`. -/
structure IntervalVarIR where
  name : String
  lo   : Int
  hi   : Int
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One `IntRange.seal` check site extracted from a `*.sound.ts` function. -/
structure IntRangeCheckIR where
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

/-- Convert `EquivExprIR` directly into Phase 1's `SoundTs.Expr`. -/
def EquivExprIR.toExpr : EquivExprIR → SoundTs.Expr
  | .var i          => .var i
  | .intLit n       => .intLit n
  | .boolLit b      => .boolLit b
  | .intLt a b      => .intLt a.toExpr b.toExpr
  | .intLe a b      => .intLe a.toExpr b.toExpr
  | .intEq a b      => .intEq a.toExpr b.toExpr
  | .bNot a         => .bNot a.toExpr
  | .bAnd a b       => .bAnd a.toExpr b.toExpr
  | .bOr a b        => .bOr a.toExpr b.toExpr
  | .ite c t f      => .ite c.toExpr t.toExpr f.toExpr
  | .isEmpty xs     => .isEmpty xs.toExpr
  | .listNil        => .listNil .unit
  | .listMap fn xs  => .listMap fn.toExpr xs.toExpr
  | .listFoldl s i xs => .listFoldl s.toExpr i.toExpr xs.toExpr

/-- A raw syntactic construct observed in a file by the thin TS bridge.
    Lean's `Checker.lean` decides whether the construct is forbidden in Mini-TS. -/
structure SyntaxFactIR where
  kind   : String
  detail : String := ""
  span   : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- A call site observed in a file (for `lib.d.ts`, `IntRange.seal`, `runEffect`,
    `readonly T[]` method whitelist, and `Sealed` capability checks). -/
structure CallFactIR where
  calleeKind : String   -- "globalApi" | "arrayMethod" | "intRangeSeal" | "runEffect" | "sealFn" | "other"
  calleeName : String
  callerFn   : String := "<top>"
  span       : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- An import statement in a module. -/
structure ImportIR where
  specifier    : String
  resolvedFile : String := ""
  isTypeOnly   : Bool := false
  clauseText   : String
  span         : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Reference to a same-module symbol from inside a `Sealed` predicate, `law`, or `defineRule`. -/
structure SymbolRefIR where
  name          : String
  isSameModule  : Bool
  isExported    : Bool
  span          : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- `Sealed` / `Sealed.opaque` / `Sealed.withSeal` declaration fact. -/
structure SealedDeclIR where
  kind          : String  -- "tryOnly" | "opaque" | "withSeal"
  name          : String  -- brand name (e.g. "AuthorizedTask", "Saved", "SortedList")
  sealIdent     : String := "" -- local identifier of the private `seal` capability, if any
  sealExported  : Bool := false
  sealEscaped   : Bool := false
  sealCallers   : List String := [] -- functions inside this module calling `sealIdent`
  predicateRefs : List SymbolRefIR := []
  sigText       : String
  span          : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- `IntRange(name, lo, hi)` declaration fact. -/
structure IntRangeDeclIR where
  name    : String
  lo      : Int
  hi      : Int
  sigText : String
  span    : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- `external({ name, ... })` declaration fact (including non-exported internal calls!). -/
structure ExternalDeclIR where
  externalName : String
  localName    : String
  typeText     : String
  isExported   : Bool
  span         : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- `law(...)` declaration fact. -/
structure LawDeclIR where
  name           : String
  isFiniteDomain : Bool
  refs           : List SymbolRefIR := []
  sigText        : String
  span           : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- `defineRule(...)` declaration fact. -/
structure DefineRuleDeclIR where
  name         : String
  astNodeCount : Nat
  refs         : List SymbolRefIR := []
  sigText      : String
  span         : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Exported declaration snippet ready for Lean's `*.sig.ts` emitter. -/
structure ExportDeclIR where
  kind    : String  -- "type" | "function" | "const"
  name    : String
  sigText : String
  span    : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Intra-module call edge `(caller, callee)` for Lean's recursion cycle detector. -/
structure CallEdgeIR where
  caller : String
  callee : String
  span   : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Complete raw fact dump for a single TypeScript file (`.sound.ts` or regular `.ts`). -/
structure ModuleIR where
  filePath       : String
  sigFilePath    : String := ""
  isSoundFile    : Bool
  imports        : List ImportIR := []
  syntaxFacts    : List SyntaxFactIR := []
  callFacts      : List CallFactIR := []
  sealedDecls    : List SealedDeclIR := []
  intRangeDecls  : List IntRangeDeclIR := []
  intRangeChecks : List IntRangeCheckIR := []
  externalDecls  : List ExternalDeclIR := []
  lawDecls       : List LawDeclIR := []
  defineRules    : List DefineRuleDeclIR := []
  exportedDecls  : List ExportDeclIR := []
  callEdges      : List CallEdgeIR := []
  waivers        : List String := []
  deriving Repr, DecidableEq, ToJson, FromJson

/-! ### Effect Differential-Testing Oracle IR -/

/-- JSON encoding of an `Effect` test program for differential testing against Lean's `runSteps`. -/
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
  | "pureOk" =>
      return .pureOk (← j.getObjValAs? String "val")
  | "pureErr" =>
      return .pureErr (← j.getObjValAs? String "err")
  | "ext" =>
      return .ext (← j.getObjValAs? String "extId") (← j.getObjValAs? String "arg")
  | "fold" =>
      let eff ← effectProgIRFromJson (← j.getObjVal? "eff")
      let okP ← j.getObjValAs? String "onOkPrefix"
      let errP ← j.getObjValAs? String "onErrPrefix"
      return .fold eff okP errP
  | "all" =>
      let arr ← j.getObjValAs? (Array Json) "effs"
      let effs ← arr.toList.mapM effectProgIRFromJson
      return .all effs
  | "race" =>
      let h ← effectProgIRFromJson (← j.getObjVal? "head")
      let arr ← j.getObjValAs? (Array Json) "tail"
      let t ← arr.toList.mapM effectProgIRFromJson
      return .race h t
  | "bracket" =>
      let rid ← j.getObjValAs? Nat "rid"
      let a ← effectProgIRFromJson (← j.getObjVal? "acquire")
      let u ← effectProgIRFromJson (← j.getObjVal? "use")
      let r ← effectProgIRFromJson (← j.getObjVal? "release")
      return .bracket rid a u r
  | other => throw s!"Unknown EffectProgIR kind: {other}"

instance : FromJson EffectProgIR := ⟨effectProgIRFromJson⟩

/-- Per-external behavior entry in a finite adversarial test world. -/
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
  outcomeKind  : String   -- "ok" | "err" | "cancelled" | "running"
  outcomeValue : String
  acquireCount : List (Nat × Nat)
  releaseCount : List (Nat × Nat)
  balanced     : Bool
  traceLength  : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

/-! ### Diagnostics, `*.sig.ts` Output, `TrustAxioms`, and Top-Level RPC Envelope -/

structure DiagnosticIR where
  filePath : String
  code     : String
  message  : String
  span     : SpanIR := {}
  deriving Repr, DecidableEq, ToJson, FromJson

structure GeneratedSigIR where
  sourceFilePath : String
  sigFilePath    : String
  content        : String
  deriving Repr, DecidableEq, ToJson, FromJson

structure ModuleAxiomsIR where
  filePath       : String
  platform       : String := "Mini-TS + tsc --strict + Node.js 26 (V8)"
  testingAxioms  : List String
  externalAxioms : List String
  mutantWaivers  : List String
  deriving Repr, DecidableEq, ToJson, FromJson

structure CheckRequestIR where
  modules : List ModuleIR
  deriving Repr, DecidableEq, ToJson, FromJson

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

/-- Top-level tagged JSON request sent to `sound-ts-kernel` on stdin. -/
inductive KernelRequest where
  | check        (req : CheckRequestIR)
  | equiv        (req : EquivRequestIR)
  | effectOracle (req : EffectOracleReqIR)
  deriving Repr, ToJson, FromJson

/-- Top-level tagged JSON response printed by `sound-ts-kernel` on stdout. -/
inductive KernelResponse where
  | check        (res : CheckResponseIR)
  | equiv        (res : EquivResponseIR)
  | effectOracle (res : EffectOracleResIR)
  | error        (message : String)
  deriving Repr, ToJson, FromJson

end SoundTs.Kernel
