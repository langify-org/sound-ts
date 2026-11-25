/-
  SoundTs.TrustModelAudit — Formal Consistency & Strict Necessity Audit of A2–A8 (Theorems 25–33)
  Zero `sorry` / Zero Custom Axioms

  Theorem 25 (`trust_model_consistent`): Non-vacuous inhabited model where `checkGate = true` and ALL
    assumptions (`A2`, `A3`, `A4`, `A5`, `A6`, `A7`, `A8`) hold simultaneously.
  Theorems 26–33 (`necessity_of_A2_extractor` .. `necessity_of_A8_caller_well_typed`):
    Constructive counterexamples proving dropping any individual assumption breaks its guarantee.
-/
import SoundTs.TrustModel
import SoundTs.Examples

namespace SoundTs

open SoundTs.Examples

private theorem lookupFunc_eq_some_of_mem {fs : List FuncDecl} {f : FuncDecl}
    (hnd : noDupFuncs fs = true) (hf : f ∈ fs) :
    lookupFunc fs f.name = some f := by
  induction fs with
  | nil => cases hf
  | cons hd tl ih =>
      simp only [noDupFuncs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      rw [List.mem_cons] at hf
      rcases hf with rfl | hmem
      · simp [lookupFunc, lookupFuncWithRest]
      · have ihRes := ih hnd.2 hmem
        by_cases heq : hd.name = f.name
        · have hnone : lookupFunc tl f.name = none :=
            hasFuncName_false_iff.mp (heq ▸ hnd.1)
          rw [hnone] at ihRes
          cases ihRes
        · rw [lookupFunc_cons_ne heq]
          exact ihRes

theorem evalShellFuncTo_det {prog : Program} {ffi : FfiImpl} {w : ExtWorld} {h0 : Heap}
    {f : FuncDecl} {vs : List Val} {v1 v2 : Val} {h1 h2 : Heap}
    (s1 : EvalShellFuncTo prog ffi w h0 f vs v1 h1)
    (s2 : EvalShellFuncTo prog ffi w h0 f vs v2 h2) : v1 = v2 ∧ h1 = h2 := by
  rcases s1 with ⟨env1, f1, hb1, he1⟩
  rcases s2 with ⟨env2, f2, hb2, he2⟩
  rw [hb1] at hb2
  cases hb2
  have hk1 := he1 (max f1 f2) (Nat.le_max_left f1 f2)
  have hk2 := he2 (max f1 f2) (Nat.le_max_right f1 f2)
  rw [hk1] at hk2
  cases hk2
  exact ⟨rfl, rfl⟩

/-! ## Theorem 25: Consistency (Non-Vacuity) of the Conditional 100% Trust Model -/

section ConsistencyModel

open Classical

/-- Canonical inhabited `ExternalTsWorld` whose Core and Shell denotations match Lean semantics. -/
noncomputable def canonicalWorld (ffi : FfiImpl) (w : ExtWorld) (hLean : Heap) : ExternalTsWorld where
  TsSource := Program
  TsVal := Val
  TsHeap := Heap
  extract := fun src => some src
  encodeVal := id
  abstractTsSpec := fun src fnName vs v =>
    ∃ f, lookupFunc src.funcs fnName = some f ∧ f.layer = .core ∧ EvalFuncTo src f vs v
  runTs := fun src fnName vs h =>
    if hex : ∃ v, ∃ f, lookupFunc src.funcs fnName = some f ∧ f.layer = .core ∧ EvalFuncTo src f vs v
    then some (Classical.choose hex, h)
    else none
  tsNoThrow := fun src fnName vs _ =>
    ∃ v f, lookupFunc src.funcs fnName = some f ∧ f.layer = .core ∧ EvalFuncTo src f vs v
  tsTerminates := fun src fnName vs _ =>
    ∃ v f, lookupFunc src.funcs fnName = some f ∧ f.layer = .core ∧ EvalFuncTo src f vs v
  abstractTsShellSpec := fun src fnName vs v =>
    ∃ f h1, lookupFunc src.funcs fnName = some f ∧ f.layer = .shell ∧
      EvalShellFuncTo src ffi w hLean f vs v h1
  runTsShell := fun src fnName vs h =>
    if hex : ∃ v, ∃ f h1, lookupFunc src.funcs fnName = some f ∧ f.layer = .shell ∧
      EvalShellFuncTo src ffi w hLean f vs v h1
    then some (Classical.choose hex, h)
    else none
  tsShellNoThrow := fun src fnName vs _ =>
    ∃ v f h1, lookupFunc src.funcs fnName = some f ∧ f.layer = .shell ∧
      EvalShellFuncTo src ffi w hLean f vs v h1
  tsShellTerminates := fun src fnName vs _ =>
    ∃ v f h1, lookupFunc src.funcs fnName = some f ∧ f.layer = .shell ∧
      EvalShellFuncTo src ffi w hLean f vs v h1

private theorem evalFuncTo_spec_det {src : Program} {fnName : String} {vs : List Val} {v1 v2 : Val}
    (h1 : ∃ f, lookupFunc src.funcs fnName = some f ∧ f.layer = .core ∧ EvalFuncTo src f vs v1)
    (h2 : ∃ f, lookupFunc src.funcs fnName = some f ∧ f.layer = .core ∧ EvalFuncTo src f vs v2) :
    v1 = v2 := by
  rcases h1 with ⟨f1, hl1, _, he1⟩
  rcases h2 with ⟨f2, hl2, _, he2⟩
  rw [hl1] at hl2
  cases hl2
  exact evalFuncTo_det he1 he2

private theorem evalShellFuncTo_spec_det {src : Program} {ffi : FfiImpl} {w : ExtWorld} {hLean : Heap}
    {fnName : String} {vs : List Val} {v1 v2 : Val}
    (h1 : ∃ f h1', lookupFunc src.funcs fnName = some f ∧ f.layer = .shell ∧
      EvalShellFuncTo src ffi w hLean f vs v1 h1')
    (h2 : ∃ f h2', lookupFunc src.funcs fnName = some f ∧ f.layer = .shell ∧
      EvalShellFuncTo src ffi w hLean f vs v2 h2') :
    v1 = v2 := by
  rcases h1 with ⟨f1, _, hl1, _, he1⟩
  rcases h2 with ⟨f2, _, hl2, _, he2⟩
  rw [hl1] at hl2
  cases hl2
  exact (evalShellFuncTo_det he1 he2).1

theorem canonical_A2_of_checked (ffi : FfiImpl) (w : ExtWorld) (hLean : Heap)
    {prog : Program} (hchk : checkProgram prog = true) :
    A2_ExtractorFaithful (canonicalWorld ffi w hLean) prog prog := by
  have hnd := (checkProgram_sound hchk).2.2.1
  refine ⟨rfl, ?_⟩
  intro f hf hcore vs v _ hev
  exact ⟨f, lookupFunc_eq_some_of_mem hnd hf, hcore, hev⟩

theorem canonical_A2_shell_of_checked (ffi : FfiImpl) (w : ExtWorld) (hLean : Heap)
    {prog : Program} (hchk : checkProgram prog = true) :
    A2_ShellExtractorFaithful (canonicalWorld ffi w hLean) prog prog ffi w hLean := by
  have hnd := (checkProgram_sound hchk).2.2.1
  refine ⟨rfl, ?_⟩
  intro f hf hshell vs v h1 _ hev
  exact ⟨f, h1, lookupFunc_eq_some_of_mem hnd hf, hshell, hev⟩

theorem canonical_A3 (ffi : FfiImpl) (w : ExtWorld) (hLean : Heap) (prog : Program) :
    A3_RuntimeEquiv (canonicalWorld ffi w hLean) prog prog := by
  refine ⟨?_, ?_⟩
  · intro f _ _ vs v h hSpec
    simp only [canonicalWorld] at hSpec
    have hEx : ∃ v', ∃ f', lookupFunc prog.funcs f.name = some f' ∧
        f'.layer = .core ∧ EvalFuncTo prog f' vs v' := ⟨v, hSpec⟩
    simp only [canonicalWorld, id_eq, List.map_id]
    refine ⟨⟨v, hSpec⟩, ⟨v, hSpec⟩, ?_⟩
    rw [dif_pos hEx]
    congr 2
    exact evalFuncTo_spec_det (Classical.choose_spec hEx) hSpec
  · intro _ _ _ v1 v2 _ _ henc
    exact henc

theorem canonical_A3_shell (ffi : FfiImpl) (w : ExtWorld) (hLean : Heap) (prog : Program) :
    A3_ShellRuntimeEquiv (canonicalWorld ffi w hLean) prog prog := by
  intro f _ _ vs v h hSpec
  simp only [canonicalWorld] at hSpec
  have hEx : ∃ v', ∃ f' h1', lookupFunc prog.funcs f.name = some f' ∧
      f'.layer = .shell ∧ EvalShellFuncTo prog ffi w hLean f' vs v' h1' := ⟨v, hSpec⟩
  simp only [canonicalWorld, id_eq, List.map_id]
  refine ⟨h, ⟨v, hSpec⟩, ⟨v, hSpec⟩, ?_⟩
  rw [dif_pos hEx]
  congr 2
  exact evalShellFuncTo_spec_det (Classical.choose_spec hEx) hSpec

def auditGateReport : GateReport :=
  { prog := okProgram
    suite := okPbtSuite
    specs :=
      [{ specId := "okProgram.spec"
         specDigest := "okProgram.spec"
         lockedDigest := "okProgram.spec"
         targetFunc := "safeRatio"
         hasWitness := true
         usesMock := false
         numRuns := 10 }] }

theorem auditGateReport_ok : checkGate auditGateReport = true := by rfl

/--
  Theorem 25 (Consistency / Non-Vacuity of Conditional 100% Trust Model):
  There exists a concrete `ExternalTsWorld`, verified program (`okProgram`), passing GateReport,
  and function (`safeRatioFn`) where ALL assumptions (`A2`, `A3`, `A4`, `A5`, `A6`, `A7`, `A8`)
  hold simultaneously without contradiction.
-/
theorem trust_model_consistent :
    ∃ (world : ExternalTsWorld) (src : world.TsSource),
      checkGate auditGateReport = true ∧
      A2_ExtractorFaithful world src okProgram ∧
      A3_RuntimeEquiv world src okProgram ∧
      A2_ShellExtractorFaithful world src okProgram emptyFfi emptyWorld [] ∧
      A3_ShellRuntimeEquiv world src okProgram ∧
      A4_FfiContract okProgram emptyFfi ∧
      A5_SpecLockAssumptions auditGateReport.specs id (fun s => s.specId) ∧
      (∀ (φ : List Val → Val → Prop), A6_SpecAdequacy φ φ) ∧
      A7_FaultCouplingHypothesis okProgram safeRatioFn
        (fun vs => ArgsHaveType okProgram okProgram.schemas vs safeRatioFn.params)
        safeRatioInputs [mutatedSafeRatioProg]
        (fun _ v => ValHasType okProgram okProgram.schemas v safeRatioFn.retTy) ∧
      A8_CallerInputWellTyped okProgram safeRatioFn [.vInt 10, .vInt 2] := by
  refine ⟨canonicalWorld emptyFfi emptyWorld [], okProgram,
    auditGateReport_ok,
    canonical_A2_of_checked emptyFfi emptyWorld [] okProgram_checked,
    canonical_A3 emptyFfi emptyWorld [] okProgram,
    canonical_A2_shell_of_checked emptyFfi emptyWorld [] okProgram_checked,
    canonical_A3_shell emptyFfi emptyWorld [] okProgram,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro name decl vs w h hlu
    simp [okProgram, lookupFfi] at hlu
  · refine ⟨fun _ _ h => h, ?_⟩
    intro s hs
    simp [auditGateReport] at hs
    subst hs
    exact ⟨rfl, rfl⟩
  · intro φ _ _ hp; exact hp
  · intro _ _ vs hD
    have hlu : lookupFunc okProgram.funcs safeRatioFn.name = some safeRatioFn := rfl
    rcases checked_func_sound okProgram_checked hlu rfl hD with ⟨env, v, f0, hb, hvTy, hev⟩
    exact ⟨v, ⟨env, f0, hb, hev⟩, hvTy⟩
  · simp [A8_CallerInputWellTyped, ArgsHaveType, ValHasType, safeRatioFn]

end ConsistencyModel

/-! ## Theorems 26–33: Strict Necessity Counterexamples for Assumptions A2–A8 -/

/-- Broken-extractor counterexample world: V8 throws (`tsNoThrow = False`) while `extract` returns `okProgram`. -/
def brokenExtractorWorld : ExternalTsWorld where
  TsSource := Program
  TsVal := Val
  TsHeap := Unit
  extract := fun _ => some okProgram
  encodeVal := id
  abstractTsSpec := fun _ _ _ _ => False
  runTs := fun _ _ _ _ => none
  tsNoThrow := fun _ _ _ _ => False
  tsTerminates := fun _ _ _ _ => False
  abstractTsShellSpec := fun _ _ _ _ => False
  runTsShell := fun _ _ _ _ => none
  tsShellNoThrow := fun _ _ _ _ => False
  tsShellTerminates := fun _ _ _ _ => False

/--
  Theorem 26 (Necessity of Assumption A2 — Extractor Faithfulness):
  Even when `diagnoseProgram okProgram = []`, `A3` holds vacuously, and caller inputs obey `A8`,
  dropping `A2` permits real TS/V8 failure (`¬ tsNoThrow`).
-/
theorem necessity_of_A2_extractor :
    diagnoseProgram okProgram = [] ∧
    A3_RuntimeEquiv brokenExtractorWorld okProgram okProgram ∧
    A8_CallerInputWellTyped okProgram doubleIfPositiveFn [.vInt 6] ∧
    ¬ A2_ExtractorFaithful brokenExtractorWorld okProgram okProgram ∧
    ¬ brokenExtractorWorld.tsNoThrow okProgram "doubleIfPositive"
        ([.vInt 6].map brokenExtractorWorld.encodeVal) () := by
  have hA8 : A8_CallerInputWellTyped okProgram doubleIfPositiveFn [.vInt 6] := by
    simp [A8_CallerInputWellTyped, ArgsHaveType, ValHasType, doubleIfPositiveFn]
  refine ⟨by decide, ⟨?_, ?_⟩, hA8, ?_, ?_⟩
  · intro _ _ _ _ _ _ hSpec; cases hSpec
  · intro _ _ _ v1 v2 _ _ henc; exact henc
  · intro hA2
    have hlu : lookupFunc okProgram.funcs doubleIfPositiveFn.name = some doubleIfPositiveFn := rfl
    rcases checked_func_sound okProgram_checked hlu rfl hA8 with ⟨fnEnv, v, f0, hb, _, hev⟩
    have hfMem : doubleIfPositiveFn ∈ okProgram.funcs := by simp [okProgram]
    exact hA2.2 doubleIfPositiveFn hfMem rfl [.vInt 6] v hA8 ⟨fnEnv, f0, hb, hev⟩
  · intro h; cases h

/-- Divergent-runtime counterexample world: extractor obeys `A2` on `okProgram`, yet real TS runtime throws (`¬ tsNoThrow`). -/
def divergentRuntimeWorld : ExternalTsWorld where
  TsSource := Program
  TsVal := Val
  TsHeap := Unit
  extract := fun src => some src
  encodeVal := id
  abstractTsSpec := fun _ _ _ _ => True
  runTs := fun _ _ _ _ => none
  tsNoThrow := fun _ _ _ _ => False
  tsTerminates := fun _ _ _ _ => False
  abstractTsShellSpec := fun _ _ _ _ => True
  runTsShell := fun _ _ _ _ => none
  tsShellNoThrow := fun _ _ _ _ => False
  tsShellTerminates := fun _ _ _ _ => False

/--
  Theorem 27 (Necessity of Assumption A3 — V8 Runtime Semantic Equivalence):
  Even when `diagnoseProgram okProgram = []`, `A2` holds, and `A8` holds,
  dropping `A3` permits V8 runtime throw (`¬ tsNoThrow`).
-/
theorem necessity_of_A3_runtime_equiv :
    diagnoseProgram okProgram = [] ∧
    A2_ExtractorFaithful divergentRuntimeWorld okProgram okProgram ∧
    A8_CallerInputWellTyped okProgram doubleIfPositiveFn [.vInt 6] ∧
    ¬ A3_RuntimeEquiv divergentRuntimeWorld okProgram okProgram ∧
    ¬ divergentRuntimeWorld.tsNoThrow okProgram "doubleIfPositive"
        ([.vInt 6].map divergentRuntimeWorld.encodeVal) () := by
  have hA8 : A8_CallerInputWellTyped okProgram doubleIfPositiveFn [.vInt 6] := by
    simp [A8_CallerInputWellTyped, ArgsHaveType, ValHasType, doubleIfPositiveFn]
  refine ⟨by decide, ⟨rfl, fun _ _ _ _ _ _ _ => trivial⟩, hA8, ?_, ?_⟩
  · intro hA3
    have hfMem : doubleIfPositiveFn ∈ okProgram.funcs := by simp [okProgram]
    exact (hA3.1 doubleIfPositiveFn hfMem rfl [.vInt 6] (.vSafeInt 0) () trivial).1
  · intro h; cases h

/-- JS lossy encoding collapsing `.vSome .vNone` to `.vNone` (modelling `T | undefined | undefined`). -/
def collapsedEncode : Val → Val
  | .vSome .vNone => .vNone
  | other => other

def collapsedOptionWorld : ExternalTsWorld where
  TsSource := Program
  TsVal := Val
  TsHeap := Unit
  extract := fun src => some src
  encodeVal := collapsedEncode
  abstractTsSpec := fun _ _ _ _ => True
  runTs := fun _ _ _ _ => none
  tsNoThrow := fun _ _ _ _ => False
  tsTerminates := fun _ _ _ _ => False
  abstractTsShellSpec := fun _ _ _ _ => True
  runTsShell := fun _ _ _ _ => none
  tsShellNoThrow := fun _ _ _ _ => False
  tsShellTerminates := fun _ _ _ _ => False

/--
  Theorem 28 (Necessity of Output Encoding Injectivity `EncodeInjectiveOn` in A3):
  A JS-style representation flattening nested `Option<Option<SafeInt>>` destroys injectivity,
  preventing V8 return observations from lifting unambiguously back to Lean `Val`.
-/
theorem necessity_of_A3_encode_injective :
    ¬ EncodeInjectiveOn collapsedOptionWorld okProgram (.option (.option .safeInt)) := by
  intro hinj
  have h1 : ValHasType okProgram okProgram.schemas .vNone (.option (.option .safeInt)) := by
    simp [ValHasType]
  have h2 : ValHasType okProgram okProgram.schemas (.vSome .vNone) (.option (.option .safeInt)) := by
    simp [ValHasType]
  have henc : collapsedOptionWorld.encodeVal .vNone =
      collapsedOptionWorld.encodeVal (.vSome .vNone) := rfl
  have hcon := hinj .vNone (.vSome .vNone) h1 h2 henc
  cases hcon

/-- Hostile external FFI implementation throwing an uncaught exception. -/
def auditEvilFfi : FfiImpl :=
  fun _ _ h _ => .thrown "uncaught_ffi_boom" h

/--
  Theorem 29 (Necessity of Assumption A4 — External FFI Contract):
  Even on verified `okLayeredProgram` (`diagnoseProgram = []`), a Shell FFI handler violating `A4`
  causes uncaught runtime exceptions (`.thrown "uncaught_ffi_boom"`).
-/
theorem necessity_of_A4_ffi_contract :
    diagnoseProgram okLayeredProgram = [] ∧
    ¬ A4_FfiContract okLayeredProgram auditEvilFfi ∧
    evalFuncCall 30 okLayeredProgram auditEvilFfi emptyWorld [] "syncPositiveCount" [.vStr "valid"] =
      .thrown "uncaught_ffi_boom" [] := by
  refine ⟨by decide, ?_, rfl⟩
  intro hA4
  have hlu : lookupFfi okLayeredProgram.ffis "fetchCount" = some fetchCountFfi := rfl
  have hargs : FfiArgsDataHaveType okLayeredProgram okLayeredProgram.schemas [.vStr "valid"] fetchCountFfi.params := by
    simp [FfiArgsDataHaveType, FfiDataHasType, fetchCountFfi]
  rcases hA4 "fetchCount" fetchCountFfi [.vStr "valid"] emptyWorld [] hlu hargs with ⟨v, h', hv, hev⟩
  simp [auditEvilFfi] at hev

/-- Colliding digest violating `A5` injectivity (`badDigest _ = "same"`). -/
def badDigest (_ : String) : String := "same"

def auditTamperedCommitment : SpecCommitment :=
  { specId := "weak"
    specDigest := badDigest "weak"
    lockedDigest := badDigest "strong"
    targetFunc := "f"
    hasWitness := true
    usesMock := false
    numRuns := 10 }

def auditLockSpecPred (specId : String) (_vs : List Val) (v : Val) : Prop :=
  if specId == "weak" then v = .vSafeInt 0 else v = .vSafeInt 42

/--
  Theorem 30 (Necessity of Assumption A5 — SHA-256 Spec-Lock Integrity):
  If digest collision is possible (`¬ A5`), `checkSpecLock` passes a tampered `"weak"` spec whose
  commitment matches `"strong"`, allowing constant `0` to violate the approved `"strong"` requirement.
-/
theorem necessity_of_A5_spec_lock :
    checkSpecLock [auditTamperedCommitment] = true ∧
    auditTamperedCommitment.specDigest = badDigest auditTamperedCommitment.specId ∧
    auditTamperedCommitment.lockedDigest = badDigest "strong" ∧
    ¬ (∀ a b, badDigest a = badDigest b → a = b) ∧
    auditLockSpecPred auditTamperedCommitment.specId [] (.vSafeInt 0) ∧
    ¬ auditLockSpecPred "strong" [] (.vSafeInt 0) := by
  refine ⟨by decide, rfl, rfl, ?_, by simp [auditLockSpecPred, auditTamperedCommitment],
    by simp [auditLockSpecPred]⟩
  intro hinj
  exact absurd (hinj "weak" "strong" rfl) (by decide)

def constZeroFn : FuncDecl :=
  { name := "f"
    params := []
    retTy := .safeInt
    body := .safeIntLit 0
    layer := .core
    exported := true }

def constZeroProg : Program :=
  { schemas := [], ffis := [], funcs := [constZeroFn] }

def constZeroCommitment : SpecCommitment :=
  { specId := "zero.spec"
    specDigest := "zero.spec"
    lockedDigest := "zero.spec"
    targetFunc := "f"
    hasWitness := true
    usesMock := false
    numRuns := 1 }

def constZeroGate : GateReport :=
  { prog := constZeroProg
    suite := [{ targetFunc := "f", seed := 1, usesMock := false, numRuns := 1, inputs := [[]] }]
    specs := [constZeroCommitment] }

/--
  Theorem 31 (Necessity of Assumption A6 — Human Spec Adequacy):
  Even when `checkGate = true` and `constZeroFn` exhaustively satisfies `v = 0` (`φ_spec`),
  omitting the intended requirement (`v = 100`, violating `A6`) lets a wrong implementation pass all gates.
-/
theorem necessity_of_A6_spec_adequacy :
    checkGate constZeroGate = true ∧
    (∀ vs ∈ [[]], ∃ v, EvalFuncTo constZeroProg constZeroFn vs v ∧ v = .vSafeInt 0) ∧
    ¬ A6_SpecAdequacy (fun _ v => v = .vSafeInt 0) (fun _ v => v = .vSafeInt 100) ∧
    ∃ v, EvalFuncTo constZeroProg constZeroFn [] v ∧ v ≠ .vSafeInt 100 := by
  have hchk : checkProgram constZeroProg = true := by decide
  have hlu : lookupFunc constZeroProg.funcs "f" = some constZeroFn := rfl
  have hargs : ArgsHaveType constZeroProg [] [] constZeroFn.params := by simp [ArgsHaveType, constZeroFn]
  have hb0 : bindParams constZeroFn.params [] = some [] := rfl
  have heval0 : evalFuncCall 10 constZeroProg emptyFfi emptyWorld [] "f" [] = .ok (.vSafeInt 0) [] := rfl
  have hevTo0 : EvalFuncTo constZeroProg constZeroFn [] (.vSafeInt 0) :=
    evalFuncTo_of_checked_run hchk hlu rfl hargs hb0 heval0
  refine ⟨by decide, ?_, ?_, .vSafeInt 0, hevTo0, by simp⟩
  · intro vs hmem
    simp at hmem
    subst hmem
    exact ⟨.vSafeInt 0, hevTo0, rfl⟩
  · intro hA6
    have hcon := hA6 [] (.vSafeInt 0) rfl
    cases hcon

/-- Checked Core program implementing a point-hidden backdoor (`x == 777777 -> 999999 else x`). -/
def backdoorFn : FuncDecl :=
  { name := "f"
    params := [("x", .safeInt)]
    retTy := .safeInt
    layer := .core
    exported := true
    body := .ifElse (.binOp .eqSafeInt (.var "x") (.safeIntLit 777777))
              (.safeIntLit 999999)
              (.var "x") }

def backdoorProg : Program :=
  { schemas := [], ffis := [], funcs := [backdoorFn] }

def mutatedBackdoorFn : FuncDecl :=
  { backdoorFn with
    body := .ifElse (.binOp .eqSafeInt (.var "x") (.safeIntLit 777777))
              (.safeIntLit 999999)
              (.safeIntLit 0) }

def mutatedBackdoorProg : Program :=
  { schemas := [], ffis := [], funcs := [mutatedBackdoorFn] }

def auditBackdoorInputs : List (List Val) :=
  [[.vSafeInt 1], [.vSafeInt 2]]

/--
  Theorem 32 (Necessity of Assumption A7 — Fault-Coupling Hypothesis for Infinite Domains):
  Concrete checked Core program `backdoorProg` passes `diagnoseProgram = []`, satisfies `f(x) = x`
  on `auditBackdoorInputs`, AND kills `mutatedBackdoorProg` via `allMutantsKilled = true` —
  yet on valid `SafeInt` input `777777` it returns `999999 ≠ 777777`.
  This constructively proves `A7` is strictly required for infinite-domain generalization.
-/
theorem necessity_of_A7_fault_coupling :
    diagnoseProgram backdoorProg = [] ∧
    (∀ vs ∈ auditBackdoorInputs, ∃ v, EvalFuncTo backdoorProg backdoorFn vs v ∧ vs = [v]) ∧
    allMutantsKilled 20 backdoorProg [mutatedBackdoorProg] "f" emptyFfi emptyWorld [] auditBackdoorInputs = true ∧
    ArgsHaveType backdoorProg backdoorProg.schemas [.vSafeInt 777777] backdoorFn.params ∧
    (∃ v, EvalFuncTo backdoorProg backdoorFn [.vSafeInt 777777] v ∧ [.vSafeInt 777777] ≠ [v]) := by
  have hchk : checkProgram backdoorProg = true := by decide
  have hlu : lookupFunc backdoorProg.funcs "f" = some backdoorFn := rfl
  have hA1 : ArgsHaveType backdoorProg [] [.vSafeInt 1] backdoorFn.params := by
    simp [ArgsHaveType, ValHasType, backdoorFn]; decide
  have hA2 : ArgsHaveType backdoorProg [] [.vSafeInt 2] backdoorFn.params := by
    simp [ArgsHaveType, ValHasType, backdoorFn]; decide
  have hA777 : ArgsHaveType backdoorProg [] [.vSafeInt 777777] backdoorFn.params := by
    simp [ArgsHaveType, ValHasType, backdoorFn]; decide
  have hb1 : bindParams backdoorFn.params [.vSafeInt 1] = some [("x", .vSafeInt 1)] := rfl
  have hb2 : bindParams backdoorFn.params [.vSafeInt 2] = some [("x", .vSafeInt 2)] := rfl
  have hb777 : bindParams backdoorFn.params [.vSafeInt 777777] = some [("x", .vSafeInt 777777)] := rfl
  have heval1 : evalFuel 20 backdoorProg emptyFfi emptyWorld [] [("x", .vSafeInt 1)] backdoorFn.body =
      .ok (.vSafeInt 1) [] := rfl
  have heval2 : evalFuel 20 backdoorProg emptyFfi emptyWorld [] [("x", .vSafeInt 2)] backdoorFn.body =
      .ok (.vSafeInt 2) [] := rfl
  have heval777 : evalFuel 20 backdoorProg emptyFfi emptyWorld [] [("x", .vSafeInt 777777)] backdoorFn.body =
      .ok (.vSafeInt 999999) [] := rfl
  have hev1 : EvalFuncTo backdoorProg backdoorFn [.vSafeInt 1] (.vSafeInt 1) :=
    evalFuncTo_of_checked_run hchk hlu rfl hA1 hb1 heval1
  have hev2 : EvalFuncTo backdoorProg backdoorFn [.vSafeInt 2] (.vSafeInt 2) :=
    evalFuncTo_of_checked_run hchk hlu rfl hA2 hb2 heval2
  have hev777 : EvalFuncTo backdoorProg backdoorFn [.vSafeInt 777777] (.vSafeInt 999999) :=
    evalFuncTo_of_checked_run hchk hlu rfl hA777 hb777 heval777
  refine ⟨by decide, ?_, by decide, hA777, .vSafeInt 999999, hev777, by simp⟩
  intro vs hmem
  simp only [auditBackdoorInputs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨.vSafeInt 1, hev1, rfl⟩
  · exact ⟨.vSafeInt 2, hev2, rfl⟩

/--
  Theorem 33 (Necessity of Assumption A8 — Caller Input Well-Typedness):
  Even when `diagnoseProgram okProgram = []`, passing an ill-typed caller argument (`.vStr` instead
  of `.brand "PositiveInt"`) causes Core execution to hit `.stuck` (`evalFuncCall ... = .stuck`).
-/
theorem necessity_of_A8_caller_well_typed :
    diagnoseProgram okProgram = [] ∧
    ¬ A8_CallerInputWellTyped okProgram unwrapDoublePosFn [.vStr "not_a_brand"] ∧
    evalFuncCall 20 okProgram emptyFfi emptyWorld [] "unwrapDoublePos" [.vStr "not_a_brand"] = .stuck := by
  refine ⟨by decide, ?_, rfl⟩
  intro hA8
  simp [A8_CallerInputWellTyped, ArgsHaveType, ValHasType, unwrapDoublePosFn] at hA8
  split at hA8 <;> cases hA8

end SoundTs
