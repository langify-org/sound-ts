/-
  SoundTs.TrustModel — Conditional 100% Proof Theorems under Explicit Trust Assumptions (A1–A8)
  Zero `sorry` / Zero Custom Axioms

  Audited v1.2 formalization:
  - Adds A8 (`A8_CallerInputWellTyped`) across ALL 4 guarantee tiers.
  - Connects Shell verification all the way to `ExternalTsWorld` (`A2_ShellExtractorFaithful`, `A3_ShellRuntimeEquiv`).
  - Requires `EncodeInjectiveOn` in `A3_RuntimeEquiv` so V8 test runs deductively lift back into Lean
    (Theorem 24: `v8_test_lifts_to_lean`), formally explaining why nested `Option` collapse is forbidden.
  - Binds SHA-256 locked `s ∈ r.specs` directly to `specPred (expectedId s)` via `gate_tamper_resistance`.
-/
import SoundTs.VerificationGate

namespace SoundTs

/-- Canonical identifiers of all 8 explicit trust assumptions in SoundTs (A1–A8). -/
inductive AssumptionId where
  | A1_LeanKernel
  | A2_ExtractorFaithful
  | A3_RuntimeEquiv
  | A4_FfiBoundary
  | A5_SpecLockIntegrity
  | A6_SpecAdequacy
  | A7_FaultCoupling
  | A8_CallerInputWellTyped
  deriving Repr, BEq, DecidableEq

/-- Four guarantee tiers exposed by SoundTs, ordered by required trust assumptions. -/
inductive GuaranteeTier where
  | coreSafety
  | shellSafety
  | finiteSpec
  | infiniteSpec
  deriving Repr, BEq, DecidableEq

/-- Exact set of assumptions upon which each guarantee tier depends. -/
def requiredAssumptions : GuaranteeTier → List AssumptionId
  | .coreSafety =>
      [.A1_LeanKernel, .A2_ExtractorFaithful, .A3_RuntimeEquiv, .A8_CallerInputWellTyped]
  | .shellSafety =>
      [.A1_LeanKernel, .A2_ExtractorFaithful, .A3_RuntimeEquiv,
       .A4_FfiBoundary, .A8_CallerInputWellTyped]
  | .finiteSpec =>
      [.A1_LeanKernel, .A2_ExtractorFaithful, .A3_RuntimeEquiv,
       .A5_SpecLockIntegrity, .A6_SpecAdequacy, .A8_CallerInputWellTyped]
  | .infiniteSpec =>
      [.A1_LeanKernel, .A2_ExtractorFaithful, .A3_RuntimeEquiv,
       .A5_SpecLockIntegrity, .A6_SpecAdequacy, .A7_FaultCoupling,
       .A8_CallerInputWellTyped]

/-- Big-step evaluated Shell function judgment under concrete `(ffi, w, h0)`. -/
def EvalShellFuncTo (prog : Program) (ffi : FfiImpl) (w : ExtWorld) (h0 : Heap)
    (f : FuncDecl) (vs : List Val) (v : Val) (h1 : Heap) : Prop :=
  ∃ fnEnv f0,
    bindParams f.params vs = some fnEnv ∧
    ∀ fuel ≥ f0, evalFuel fuel prog ffi w h0 fnEnv f.body = .ok v h1

/--
  Parameterized abstract model of an external TypeScript compiler + runtime (`tsc` + Node.js V8),
  covering both pure Core functions and effectful Shell functions.
  This is a regular data parameter (NOT a global `axiom`), keeping every trust dependency explicit.
-/
structure ExternalTsWorld where
  TsSource            : Type
  TsVal               : Type
  TsHeap              : Type
  extract             : TsSource → Option Program
  encodeVal           : Val → TsVal
  abstractTsSpec      : TsSource → String → List Val → Val → Prop
  runTs               : TsSource → String → List TsVal → TsHeap → Option (TsVal × TsHeap)
  tsNoThrow           : TsSource → String → List TsVal → TsHeap → Prop
  tsTerminates        : TsSource → String → List TsVal → TsHeap → Prop
  abstractTsShellSpec : TsSource → String → List Val → Val → Prop
  runTsShell          : TsSource → String → List TsVal → TsHeap → Option (TsVal × TsHeap)
  tsShellNoThrow      : TsSource → String → List TsVal → TsHeap → Prop
  tsShellTerminates   : TsSource → String → List TsVal → TsHeap → Prop

/-- Injectivity of value encoding on well-typed values of type `τ` (prevents JS lossy collapse). -/
def EncodeInjectiveOn (world : ExternalTsWorld) (prog : Program) (τ : Ty) : Prop :=
  ∀ v1 v2,
    ValHasType prog prog.schemas v1 τ →
    ValHasType prog prog.schemas v2 τ →
    world.encodeVal v1 = world.encodeVal v2 →
    v1 = v2

/--
  Assumption A2 (Core Extractor & Static-Audit Faithfulness):
  `extract.ts` + `audit.ts` faithfully translate TS Core functions into Lean `Program`.
-/
def A2_ExtractorFaithful (world : ExternalTsWorld) (src : world.TsSource) (prog : Program) : Prop :=
  world.extract src = some prog ∧
  ∀ f ∈ prog.funcs, f.layer = .core →
    ∀ vs v, ArgsHaveType prog prog.schemas vs f.params →
      EvalFuncTo prog f vs v → world.abstractTsSpec src f.name vs v

/-- Shell counterpart of Assumption A2 under fixed external FFI/world state `(ffi, w, h0)`. -/
def A2_ShellExtractorFaithful (world : ExternalTsWorld) (src : world.TsSource)
    (prog : Program) (ffi : FfiImpl) (w : ExtWorld) (h0 : Heap) : Prop :=
  world.extract src = some prog ∧
  ∀ f ∈ prog.funcs, f.layer = .shell →
    ∀ vs v h1, ArgsHaveType prog prog.schemas vs f.params →
      EvalShellFuncTo prog ffi w h0 f vs v h1 → world.abstractTsShellSpec src f.name vs v

/--
  Assumption A3 (Lean ↔ Node.js V8 Core Equivalence + Output Encoding Injectivity):
  V8 execution matches Core denotation and `encodeVal` preserves well-typed return values injectively.
-/
def A3_RuntimeEquiv (world : ExternalTsWorld) (src : world.TsSource) (prog : Program) : Prop :=
  (∀ f ∈ prog.funcs, f.layer = .core →
    ∀ vs v h, world.abstractTsSpec src f.name vs v →
      world.tsTerminates src f.name (vs.map world.encodeVal) h ∧
      world.tsNoThrow src f.name (vs.map world.encodeVal) h ∧
      world.runTs src f.name (vs.map world.encodeVal) h = some (world.encodeVal v, h)) ∧
  (∀ f ∈ prog.funcs, f.layer = .core → EncodeInjectiveOn world prog f.retTy)

/-- Shell counterpart of Assumption A3 on `ExternalTsWorld`. -/
def A3_ShellRuntimeEquiv (world : ExternalTsWorld) (src : world.TsSource) (prog : Program) : Prop :=
  ∀ f ∈ prog.funcs, f.layer = .shell →
    ∀ vs v h, world.abstractTsShellSpec src f.name vs v →
      ∃ h',
        world.tsShellTerminates src f.name (vs.map world.encodeVal) h ∧
        world.tsShellNoThrow src f.name (vs.map world.encodeVal) h ∧
        world.runTsShell src f.name (vs.map world.encodeVal) h = some (world.encodeVal v, h')

/-- Assumption A4 (External FFI / Trusted Import Boundary Contract): handlers satisfy `FfiWellTyped`. -/
def A4_FfiContract (prog : Program) (ffi : FfiImpl) : Prop :=
  FfiWellTyped prog ffi

/--
  Assumption A5 (Cryptographic Spec-Lock & Spec Hygiene Integrity):
  Injective SHA-256 digest binds approved baseline spec IDs/digests to the executed lock records.
-/
def A5_SpecLockAssumptions (specs : List SpecCommitment)
    (digest : String → String) (expectedId : SpecCommitment → String) : Prop :=
  (∀ a b, digest a = digest b → a = b) ∧
  (∀ s ∈ specs, s.specDigest = digest s.specId ∧ s.lockedDigest = digest (expectedId s))

/--
  Assumption A6 (Human Spec Business Adequacy):
  The human-reviewed spec `φ_spec` implies the intended real-world business requirement `φ_business`.
-/
def A6_SpecAdequacy (φ_spec φ_business : List Val → Val → Prop) : Prop :=
  ∀ vs v, φ_spec vs v → φ_business vs v

/--
  Assumption A7 (Empirical Fault-Coupling Hypothesis for Infinite Domains):
  Passing boundary-biased PBT AND distinguishing all single-order AST mutants implies universal validity.
-/
def A7_FaultCouplingHypothesis (prog : Program) (f : FuncDecl) (D : List Val → Prop)
    (inputs : List (List Val)) (mutants : List Program) (φ_spec : List Val → Val → Prop) : Prop :=
  (∀ vs ∈ inputs, ∃ v, EvalFuncTo prog f vs v ∧ φ_spec vs v) →
  (∀ m ∈ mutants, ∃ fm, lookupFunc m.funcs f.name = some fm ∧
    KillsMutant prog m f fm inputs ∧ ¬ SemEquivFunc prog m f fm) →
  ∀ vs, D vs → ∃ v, EvalFuncTo prog f vs v ∧ φ_spec vs v

/--
  Assumption A8 (Caller Input Well-Typedness):
  External TS/JS callers pass arguments conforming to `f.params` (valid `SafeInt`, frozen values,
  and Schema-validated `Brand` instances). Proven strictly necessary by Theorem 33.
-/
def A8_CallerInputWellTyped (prog : Program) (f : FuncDecl) (vs : List Val) : Prop :=
  ArgsHaveType prog prog.schemas vs f.params

theorem mem_of_lookupFunc {fs : List FuncDecl} {name : String} {f : FuncDecl}
    (h : lookupFunc fs name = some f) : f ∈ fs := by
  induction fs with
  | nil => simp [lookupFunc, lookupFuncWithRest] at h
  | cons hd tl ih =>
      simp only [lookupFunc, lookupFuncWithRest] at h
      split at h
      · simp at h
        cases h
        exact List.Mem.head _
      · exact List.Mem.tail _ (ih h)

private theorem checkSpecLock_of_checkGate {r : GateReport} (hgate : checkGate r = true) :
    checkSpecLock r.specs = true := by
  simp only [checkGate, Bool.and_eq_true] at hgate
  exact hgate.2

/--
  Theorem 24 (Deductive V8-Test to Lean Lifting):
  A well-typed output observed by executing TS/V8 on well-typed inputs lifts deductively
  to `EvalFuncTo` in Lean 4 under [A1, A2, A3 (incl. EncodeInjectiveOn), A8].
-/
theorem v8_test_lifts_to_lean
    {world : ExternalTsWorld} {src : world.TsSource} {prog : Program}
    {f : FuncDecl} {vs : List Val} {v_obs : Val} {h : world.TsHeap}
    {φ : List Val → Val → Prop}
    (hchk : checkProgram prog = true)
    (hlu : lookupFunc prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    (hA8 : A8_CallerInputWellTyped prog f vs)
    (hA2 : A2_ExtractorFaithful world src prog)
    (hA3 : A3_RuntimeEquiv world src prog)
    (hvObsTy : ValHasType prog prog.schemas v_obs f.retTy)
    (hV8Obs : world.runTs src f.name (vs.map world.encodeVal) h = some (world.encodeVal v_obs, h) ∧
              φ vs v_obs) :
    EvalFuncTo prog f vs v_obs ∧ φ vs v_obs := by
  rcases checked_func_sound hchk hlu hcore hA8 with ⟨fnEnv, v_lean, f0, hb, hvLeanTy, hev⟩
  have hevTo : EvalFuncTo prog f vs v_lean := ⟨fnEnv, f0, hb, hev⟩
  have hfMem : f ∈ prog.funcs := mem_of_lookupFunc hlu
  have hSpec : world.abstractTsSpec src f.name vs v_lean :=
    hA2.2 f hfMem hcore vs v_lean hA8 hevTo
  have hRunLean := (hA3.1 f hfMem hcore vs v_lean h hSpec).2.2
  rw [hV8Obs.1] at hRunLean
  injection hRunLean with hPair
  have hEncEq : world.encodeVal v_lean = world.encodeVal v_obs := (Prod.ext_iff.mp hPair).1.symm
  have hvEq : v_lean = v_obs :=
    hA3.2 f hfMem hcore v_lean v_obs hvLeanTy hvObsTy hEncEq
  subst hvEq
  exact ⟨hevTo, hV8Obs.2⟩

/--
  Theorem 20 (Conditional 100% Core Type Safety, Termination & Purity):
  100% guaranteed on real TS runtime assuming [A1_LeanKernel, A2_ExtractorFaithful, A3_RuntimeEquiv, A8_CallerInputWellTyped].
-/
theorem conditional_100_core_safety
    {world : ExternalTsWorld} {src : world.TsSource} {prog : Program}
    {f : FuncDecl} {vs : List Val}
    (hdiag : diagnoseProgram prog = [])
    (hA2 : A2_ExtractorFaithful world src prog)
    (hA3 : A3_RuntimeEquiv world src prog)
    (hA8 : A8_CallerInputWellTyped prog f vs)
    (hlu : lookupFunc prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    (h : world.TsHeap) :
    ∃ v, ValHasType prog prog.schemas v f.retTy ∧
      world.tsTerminates src f.name (vs.map world.encodeVal) h ∧
      world.tsNoThrow src f.name (vs.map world.encodeVal) h ∧
      world.runTs src f.name (vs.map world.encodeVal) h = some (world.encodeVal v, h) := by
  have hchk : checkProgram prog = true := (diagnoseProgram_empty_iff prog).mp hdiag
  rcases checked_func_sound hchk hlu hcore hA8 with ⟨fnEnv, v, f0, hb, hvTy, hev⟩
  have hevTo : EvalFuncTo prog f vs v := ⟨fnEnv, f0, hb, hev⟩
  have hfMem : f ∈ prog.funcs := mem_of_lookupFunc hlu
  have hSpec : world.abstractTsSpec src f.name vs v := hA2.2 f hfMem hcore vs v hA8 hevTo
  rcases hA3.1 f hfMem hcore vs v h hSpec with ⟨hterm, hnoThrow, hrun⟩
  exact ⟨v, hvTy, hterm, hnoThrow, hrun⟩

/--
  Theorem 21 (Conditional 100% Finite-Domain Functional Correctness):
  Ties locked spec `s ∈ r.specs` via `A5` (`gate_tamper_resistance`) directly to the V8 exhaustive
  observations lifted via `v8_test_lifts_to_lean`, proving 100% correctness under
  [A1, A2, A3, A5_SpecLockIntegrity, A6_SpecAdequacy, A8_CallerInputWellTyped] — strictly WITHOUT A7.
-/
theorem conditional_100_finite_spec
    {world : ExternalTsWorld} {src : world.TsSource} {r : GateReport}
    {f : FuncDecl} {D : List Val → Prop} {Ds : List (List Val → Prop)}
    {inputSets : List (List (List Val))}
    (specPred : String → List Val → Val → Prop)
    (φ_business : List Val → Val → Prop)
    (digest : String → String) (expectedId : SpecCommitment → String)
    (s : SpecCommitment) (hsMem : s ∈ r.specs)
    (hgate : checkGate r = true)
    (hA2 : A2_ExtractorFaithful world src r.prog)
    (hA3 : A3_RuntimeEquiv world src r.prog)
    (hA5 : A5_SpecLockAssumptions r.specs digest expectedId)
    (hA6 : A6_SpecAdequacy (specPred (expectedId s)) φ_business)
    (hArgsD : ∀ vs, D vs → A8_CallerInputWellTyped r.prog f vs)
    (hlu : lookupFunc r.prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    (hcover : ∀ vs, D vs → ∃ d ∈ Ds, d vs)
    (hpair : ListForall₂ (fun d xs => ∀ vs, d vs → vs ∈ xs) Ds inputSets)
    (hV8All : ∀ xs ∈ inputSets, ∀ vs ∈ xs,
      ∃ v_obs h_test,
        ValHasType r.prog r.prog.schemas v_obs f.retTy ∧
        A8_CallerInputWellTyped r.prog f vs ∧
        world.runTs src f.name (vs.map world.encodeVal) h_test = some (world.encodeVal v_obs, h_test) ∧
        specPred s.specId vs v_obs) :
    s.specId = expectedId s ∧
    (∀ vs, D vs → ∀ h, ∃ v,
      world.tsTerminates src f.name (vs.map world.encodeVal) h ∧
      world.tsNoThrow src f.name (vs.map world.encodeVal) h ∧
      world.runTs src f.name (vs.map world.encodeVal) h = some (world.encodeVal v, h) ∧
      φ_business vs v) := by
  have hchk : checkProgram r.prog = true := (verified_gate_soundness hgate).1
  have hLockOk : checkSpecLock r.specs = true := checkSpecLock_of_checkGate hgate
  have hTamper : ∀ x ∈ r.specs, x.specId = expectedId x :=
    gate_tamper_resistance digest hA5.1 expectedId hLockOk
      (fun x hx => (hA5.2 x hx).1) (fun x hx => (hA5.2 x hx).2)
  have hIdEq : s.specId = expectedId s := hTamper s hsMem
  have hall : ∀ xs ∈ inputSets, ∀ vs ∈ xs,
      ∃ v, EvalFuncTo r.prog f vs v ∧ specPred (expectedId s) vs v := by
    intro xs hxs vs hvs
    rcases hV8All xs hxs vs hvs with ⟨v_obs, h_test, hvTy, hA8vs, hRun, hPred⟩
    rw [hIdEq] at hPred
    exact ⟨v_obs, v8_test_lifts_to_lean hchk hlu hcore hA8vs hA2 hA3 hvTy ⟨hRun, hPred⟩⟩
  have hUniversal :=
    exhaustive_partition_complete D Ds inputSets (specPred (expectedId s)) hcover hpair hall
  have hfMem : f ∈ r.prog.funcs := mem_of_lookupFunc hlu
  refine ⟨hIdEq, ?_⟩
  intro vs hD h
  rcases hUniversal vs hD with ⟨v, hevTo, hspec⟩
  have hSpec : world.abstractTsSpec src f.name vs v :=
    hA2.2 f hfMem hcore vs v (hArgsD vs hD) hevTo
  rcases hA3.1 f hfMem hcore vs v h hSpec with ⟨hterm, hnoThrow, hrun⟩
  exact ⟨v, hterm, hnoThrow, hrun, hA6 vs v hspec⟩

/--
  Theorem 22 (Conditional 100% Infinite-Domain Functional Correctness):
  Ties locked spec `s ∈ r.specs`, lifted V8 inputs, all-mutants killed (`Gate 4`), and `A7` together
  under [A1, A2, A3, A5, A6, A7_FaultCoupling, A8_CallerInputWellTyped].
-/
theorem conditional_100_infinite_spec
    {world : ExternalTsWorld} {src : world.TsSource} {r : GateReport}
    {f : FuncDecl} {D : List Val → Prop}
    {inputs : List (List Val)} {mutants : List Program}
    (specPred : String → List Val → Val → Prop)
    (φ_business : List Val → Val → Prop)
    (digest : String → String) (expectedId : SpecCommitment → String)
    (s : SpecCommitment) (hsMem : s ∈ r.specs)
    {fuel : Nat} {ffi : FfiImpl} {w : ExtWorld} {hp : Heap}
    (hgate : checkGate r = true)
    (hA2 : A2_ExtractorFaithful world src r.prog)
    (hA3 : A3_RuntimeEquiv world src r.prog)
    (hA5 : A5_SpecLockAssumptions r.specs digest expectedId)
    (hA6 : A6_SpecAdequacy (specPred (expectedId s)) φ_business)
    (hA7 : A7_FaultCouplingHypothesis r.prog f D inputs mutants (specPred (expectedId s)))
    (hArgsD : ∀ vs, D vs → A8_CallerInputWellTyped r.prog f vs)
    (hlu : lookupFunc r.prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    (hV8Inputs : ∀ vs ∈ inputs,
      ∃ v_obs h_test,
        ValHasType r.prog r.prog.schemas v_obs f.retTy ∧
        A8_CallerInputWellTyped r.prog f vs ∧
        world.runTs src f.name (vs.map world.encodeVal) h_test = some (world.encodeVal v_obs, h_test) ∧
        specPred s.specId vs v_obs)
    (hmuts : ∀ m ∈ mutants, checkProgram m = true ∧
      ∃ fm, lookupFunc m.funcs f.name = some fm ∧ fm.layer = .core ∧
        (∀ vs ∈ inputs, ArgsHaveType r.prog r.prog.schemas vs f.params ∧
                        ArgsHaveType m m.schemas vs fm.params))
    (hallKilled : allMutantsKilled fuel r.prog mutants f.name ffi w hp inputs = true) :
    s.specId = expectedId s ∧
    (∀ vs, D vs → ∀ h, ∃ v,
      world.tsTerminates src f.name (vs.map world.encodeVal) h ∧
      world.tsNoThrow src f.name (vs.map world.encodeVal) h ∧
      world.runTs src f.name (vs.map world.encodeVal) h = some (world.encodeVal v, h) ∧
      φ_business vs v) := by
  have hchkP : checkProgram r.prog = true := (verified_gate_soundness hgate).1
  have hLockOk : checkSpecLock r.specs = true := checkSpecLock_of_checkGate hgate
  have hTamper : ∀ x ∈ r.specs, x.specId = expectedId x :=
    gate_tamper_resistance digest hA5.1 expectedId hLockOk
      (fun x hx => (hA5.2 x hx).1) (fun x hx => (hA5.2 x hx).2)
  have hIdEq : s.specId = expectedId s := hTamper s hsMem
  have hinputsPass : ∀ vs ∈ inputs, ∃ v, EvalFuncTo r.prog f vs v ∧ specPred (expectedId s) vs v := by
    intro vs hvs
    rcases hV8Inputs vs hvs with ⟨v_obs, h_test, hvTy, hA8vs, hRun, hPred⟩
    rw [hIdEq] at hPred
    exact ⟨v_obs, v8_test_lifts_to_lean hchkP hlu hcore hA8vs hA2 hA3 hvTy ⟨hRun, hPred⟩⟩
  have hMutKilled :=
    mutation_suite_distinguishes_all hchkP hlu hcore hmuts hallKilled
  have hUniversal := hA7 hinputsPass hMutKilled
  have hfMem : f ∈ r.prog.funcs := mem_of_lookupFunc hlu
  refine ⟨hIdEq, ?_⟩
  intro vs hD h
  rcases hUniversal vs hD with ⟨v, hevTo, hspec⟩
  have hSpec : world.abstractTsSpec src f.name vs v :=
    hA2.2 f hfMem hcore vs v (hArgsD vs hD) hevTo
  rcases hA3.1 f hfMem hcore vs v h hSpec with ⟨hterm, hnoThrow, hrun⟩
  exact ⟨v, hterm, hnoThrow, hrun, hA6 vs v hspec⟩

/--
  Theorem 23 (Conditional 100% Shell Effect & FFI Safety on ExternalTsWorld):
  100% guaranteed on real TS/V8 Shell execution assuming [A1, A2_Shell, A3_Shell, A4_FfiContract, A8].
-/
theorem conditional_100_shell_safety
    {world : ExternalTsWorld} {src : world.TsSource} {prog : Program}
    {f : FuncDecl} {okTy errTy : Ty} {vs : List Val}
    {ffi : FfiImpl} (w : ExtWorld) (hLean : Heap) (hTs : world.TsHeap)
    (hdiag : diagnoseProgram prog = [])
    (hA2Shell : A2_ShellExtractorFaithful world src prog ffi w hLean)
    (hA3Shell : A3_ShellRuntimeEquiv world src prog)
    (hA4 : A4_FfiContract prog ffi)
    (hA8 : A8_CallerInputWellTyped prog f vs)
    (hlu : lookupFunc prog.funcs f.name = some f)
    (hshell : f.layer = .shell)
    (hret : f.retTy = .effect okTy errTy) :
    ∃ v hTs',
      ((∃ x, v = .vEffOk x ∧ ValHasType prog prog.schemas x okTy) ∨
       (∃ ev, v = .vEffFail ev ∧ ValHasType prog prog.schemas ev errTy)) ∧
      world.tsShellTerminates src f.name (vs.map world.encodeVal) hTs ∧
      world.tsShellNoThrow src f.name (vs.map world.encodeVal) hTs ∧
      world.runTsShell src f.name (vs.map world.encodeVal) hTs = some (world.encodeVal v, hTs') := by
  have hchk : checkProgram prog = true := (diagnoseProgram_empty_iff prog).mp hdiag
  rcases checked_shell_func_sound hchk hlu hshell hA4 hA8 w hLean with
    ⟨fnEnv, v, hLean', f0, hb, hvTy, hev⟩
  have hevTo : EvalShellFuncTo prog ffi w hLean f vs v hLean' := ⟨fnEnv, f0, hb, hev⟩
  have hfMem : f ∈ prog.funcs := mem_of_lookupFunc hlu
  have hSpec := hA2Shell.2 f hfMem hshell vs v hLean' hA8 hevTo
  rcases hA3Shell f hfMem hshell vs v hTs hSpec with ⟨hTs', hterm, hnoThrow, hrun⟩
  rw [hret, valHasType_effect_iff] at hvTy
  exact ⟨v, hTs', hvTy, hterm, hnoThrow, hrun⟩

/-- Expression-level Shell safety inside Lean evaluator `evalFuel`. -/
theorem conditional_100_shell_expr_safety {prog : Program}
    {Γ : TyEnv} {env : Env} {e : Expr} {okTy errTy : Ty}
    {ffi : FfiImpl} (w : ExtWorld) (h : Heap)
    (hdiag : diagnoseProgram prog = [])
    (hA4 : A4_FfiContract prog ffi)
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .shell prog Γ e = some (.effect okTy errTy)) :
    ∃ v h' f0,
      ((∃ x, v = .vEffOk x ∧ ValHasType prog prog.schemas x okTy) ∨
       (∃ ev, v = .vEffFail ev ∧ ValHasType prog prog.schemas ev errTy)) ∧
      ∀ fuel ≥ f0, evalFuel fuel prog ffi w h env e = .ok v h' := by
  have hchk : checkProgram prog = true := (diagnoseProgram_empty_iff prog).mp hdiag
  exact soundness_shell_effect_safety hchk henv he hA4 w h

end SoundTs
