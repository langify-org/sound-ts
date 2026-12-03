import Lean.Data.Json
import SoundTs.Syntax
import SoundTs.Kernel.RawAst
import SoundTs.Kernel.TsType

/-!
# SoundTs.Kernel.CoreAst

Unified closed-world Mini-TS core IR produced ONLY by Lean's whitelist elaborator (`Elaborate.lean`):
- 7-constructor direct-style `CoreTerm` (`deriving FromJson` — zero hand-written JSON parsers!)
- Single `MiniTy` (from `TsType.lean`) shared across elaboration and Phase 2/3 `FiniteDomain`
- Zero Layer-2 `*.sig.ts` string emission in the TCB (Lean certifies `[T]/[E]/[W]` + `externalStamps` only)
- Minimal JSON IPC envelopes (`FromJson` on requests, `ToJson` on responses — zero dead codecs!)
-/

namespace SoundTs.Kernel

open Lean (ToJson FromJson)

/-! ### 1. 7-Constructor Direct-Style `CoreTerm` -/

structure CoreParam where
  name        : String
  rangeBounds : Option (Int × Int) := none
  deriving Repr, FromJson

inductive CoreLit where
  | int  (val : Int)
  | num  (text : String)
  | str  (val : String)
  | bool (val : Bool)
  | null
  | unit
  deriving Repr, DecidableEq, FromJson

inductive CoreOp where
  | bin       (op : String)
  | un        (op : String)
  | call
  | method    (name : String)
  | arrMethod (name : String)
  | prop      (name : String)
  | arrLen
  | index
  | array
  | obj       (keys : List String)
  | seal      (kind name : String)
  | yieldStar
  | ret
  | seq
  deriving Repr, DecidableEq, FromJson

/-- 7-constructor direct-style core term unifying expressions, statements, interval checks, and mutant equivalence. -/
inductive CoreTerm where
  | lit     (v : CoreLit) (span : SpanIR := {})
  | var     (name : String) (span : SpanIR := {})
  | letBind (name : String) (init body : CoreTerm)
            (rangeBounds : Option (Int × Int) := none) (isEffect : Bool := false) (span : SpanIR := {})
  | branch  (cond thn els : CoreTerm) (span : SpanIR := {})
  | lam     (params : List CoreParam) (body : CoreTerm) (span : SpanIR := {})
  | app     (op : CoreOp) (args : List CoreTerm) (span : SpanIR := {})
  | intSeal (lo hi : Int) (arg : CoreTerm) (span : SpanIR := {})
  deriving Repr, FromJson

instance : Inhabited CoreTerm := ⟨.lit .unit⟩

/-! ### 2. Core Module Declarations (Define-Before-Use, ZERO Layer-2 `*.sig.ts` String Emission!) -/

structure CoreImport where
  resolvedFile : String
  resolvedKind : String -- "sound-ts" | "sound-file" | "raw-file" | "other"
  deriving Repr

structure CoreSealed where
  name              : String
  hasPred           : Bool
  usedUncheckedSeal : Bool := false
  span              : SpanIR := {}
  deriving Repr

structure CoreIntRange where
  name : String
  lo   : Int
  hi   : Int
  span : SpanIR := {}
  deriving Repr

structure CoreLaw where
  name : String
  fnTy : Option MiniTy := none
  deriving Repr

structure CoreBody where
  name : String
  term : CoreTerm
  deriving Repr

structure ExternalStampIR where
  localName    : String
  externalName : String
  deriving Repr, DecidableEq, ToJson

structure CoreModule where
  filePath       : String
  isTargetFile   : Bool := true
  imports        : List CoreImport
  bodies         : List CoreBody
  sealedDecls    : List CoreSealed
  intRangeDecls  : List CoreIntRange
  externalNames  : List String
  externalStamps : List ExternalStampIR := []
  lawDecls       : List CoreLaw
  waivers        : List String
  deriving Repr

/-! ### 3. Effect Differential-Testing Oracle IR (`deriving FromJson` Only!) -/

inductive EffectProgIR where
  | pureOk  (val : String)
  | pureErr (err : String)
  | ext     (extId : String) (arg : String)
  | fold    (eff : EffectProgIR) (onOkPrefix : String) (onErrPrefix : String)
  | all     (effs : List EffectProgIR)
  | race    (head : EffectProgIR) (tail : List EffectProgIR)
  | bracket (rid : Nat) (acquire use release : EffectProgIR)
  deriving Repr, FromJson

structure ExtWorldEntryIR where
  extId         : String
  normalLatency : Nat := 1
  abortLatency  : Nat := 1
  throwsError   : Bool := false
  payload       : String := "ok"
  abortMessage  : String := "aborted"
  deriving Repr, DecidableEq, FromJson

structure EffectOracleReqIR where
  prog     : EffectProgIR
  world    : List ExtWorldEntryIR
  schedule : List Nat
  maxSteps : Nat := 200
  deriving Repr, FromJson

structure EffectOracleResIR where
  converged    : Bool
  outcomeKind  : String
  outcomeValue : String
  acquireCount : List (Nat × Nat)
  releaseCount : List (Nat × Nat)
  balanced     : Bool
  traceLength  : Nat
  deriving Repr, DecidableEq, ToJson

/-! ### 4. Diagnostics, `*.sig.ts`, `TrustAxioms`, and Top-Level RPC Envelope -/

structure DiagnosticIR where
  filePath : String
  code     : String
  message  : String
  span     : SpanIR := {}
  deriving Repr, DecidableEq, ToJson

structure ModuleAxiomsIR where
  filePath       : String
  isTargetFile   : Bool := true
  platform       : String := "Mini-TS + tsc --strict + Node.js 26 (V8)"
  testingAxioms  : List String
  externalAxioms : List String
  mutantWaivers  : List String
  externalStamps : List ExternalStampIR := []
  deriving Repr, DecidableEq, ToJson

structure CheckRequestIR where
  files     : List RawTsFile
  typeTable : Array RawTsType := #[]
  deriving FromJson

structure CheckResponseIR where
  ok          : Bool
  diagnostics : List DiagnosticIR
  axioms      : List ModuleAxiomsIR
  deriving Repr, DecidableEq, ToJson

structure EquivRequestIR where
  lhs : CoreTerm
  rhs : CoreTerm
  deriving Repr, FromJson

structure EquivResponseIR where
  provablyEquiv : Bool
  deriving Repr, DecidableEq, ToJson

structure GrammarResponseIR where
  report : String
  deriving Repr, DecidableEq, ToJson

inductive KernelRequest where
  | check        (req : CheckRequestIR)
  | grammar
  | equiv        (req : EquivRequestIR)
  | effectOracle (req : EffectOracleReqIR)
  deriving FromJson

inductive KernelResponse where
  | check        (res : CheckResponseIR)
  | grammar      (res : GrammarResponseIR)
  | equiv        (res : EquivResponseIR)
  | effectOracle (res : EffectOracleResIR)
  | error        (message : String)
  deriving Repr, ToJson

end SoundTs.Kernel
