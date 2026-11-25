/-
  SoundTs.TrustModel — Conditional 100% Proof Theorems under Explicit Trust Assumptions (A1–A7)
  Zero `sorry` / Zero Custom Axioms

  Every soundness and specification claim in SoundTs is stated as a 100% Lean-verified theorem
  explicitly parameterized by the assumptions required for that guarantee tier:

  - Theorem 20 (`conditional_100_core_safety`):
      Under Assumptions A1 (Lean kernel), A2 (extractor faithfulness), A3 (TS/V8 equivalence),
      checked Core functions never crash, throw, hang, or mutate heap in the real TS runtime.
  - Theorem 21 (`conditional_100_finite_spec`):
      Under Assumptions A1, A2, A3, A5 (SHA-256 lock integrity), A6 (spec adequacy) — WITHOUT A7 —
      finite-domain exhaustive specs hold universally (100%) on the real TS runtime.
  - Theorem 22 (`conditional_100_infinite_spec`):
      Under Assumptions A1, A2, A3, A5, A6, plus A7 (fault-coupling hypothesis backed by PBT + Mutation),
      infinite-domain specs hold universally (100%) on the real TS runtime.
  - Theorem 23 (`conditional_100_shell_safety`):
      Under Assumptions A1 + A4 (external FFI contract `FfiWellTyped`), checked Shell Effect code
      terminates cleanly without stuck/uncaught exceptions and preserves `Effect okTy errTy`.
-/
import SoundTs.VerificationGate

namespace SoundTs

/-- Canonical identifiers of the 7 explicit trust assumptions in SoundTs. -/
inductive AssumptionId where
  | A1_LeanKernel
  | A2_ExtractorFaithful
  | A3_RuntimeEquiv
  | A4_FfiBoundary
  | A5_SpecLockIntegrity
  | A6_SpecAdequacy
  | A7_FaultCoupling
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
  | .coreSafety => [.A1_LeanKernel, .A2_ExtractorFaithful, .A3_RuntimeEquiv]
  | .shellSafety => [.A1_LeanKernel, .A2_ExtractorFaithful, .A3_RuntimeEquiv, .A4_FfiBoundary]
  | .finiteSpec =>
      [.A1_LeanKernel, .A2_ExtractorFaithful, .A3_RuntimeEquiv,
       .A5_SpecLockIntegrity, .A6_SpecAdequacy]
  | .infiniteSpec =>
      [.A1_LeanKernel, .A2_ExtractorFaithful, .A3_RuntimeEquiv,
       .A5_SpecLockIntegrity, .A6_SpecAdequacy, .A7_FaultCoupling]

/--
  Parameterized abstract model of an external TypeScript compiler + runtime (`tsc` + Node.js V8).
  This is a regular data parameter (NOT a global `axiom`), keeping the trust boundary 100% explicit
  in theorem hypotheses and `#print axioms` clean.
-/
structure ExternalTsWorld where
  TsSource       : Type
  TsVal          : Type
  TsHeap         : Type
  extract        : TsSource → Option Program
  encodeVal      : Val → TsVal
  abstractTsSpec : TsSource → String → List Val → Val → Prop
  runTs          : TsSource → String → List TsVal → TsHeap → Option (TsVal × TsHeap)
  tsNoThrow      : TsSource → String → List TsVal → TsHeap → Prop
  tsTerminates   : TsSource → String → List TsVal → TsHeap → Prop

/--
  Assumption A2 (Extractor & Static-Audit Faithfulness):
  `extract.ts` + `audit.ts` faithfully translate TypeScript Core functions into Lean `Program`
  without smuggling type-escapes or semantic divergences.
-/
def A2_ExtractorFaithful (world : ExternalTsWorld) (src : world.TsSource) (prog : Program) : Prop :=
  world.extract src = some prog ∧
  ∀ f ∈ prog.funcs, f.layer = .core →
    ∀ vs v, ArgsHaveType prog prog.schemas vs f.params →
      EvalFuncTo prog f vs v → world.abstractTsSpec src f.name vs v

/--
  Assumption A3 (Lean ↔ Node.js V8 Runtime Semantic Equivalence):
  Real TypeScript/V8 execution preserves the pure Core denotation `abstractTsSpec`:
  terminates cleanly, never throws, leaves runtime heap intact, and returns `encodeVal v`.
-/
def A3_RuntimeEquiv (world : ExternalTsWorld) (src : world.TsSource) (prog : Program) : Prop :=
  ∀ f ∈ prog.funcs, f.layer = .core →
    ∀ vs v h, world.abstractTsSpec src f.name vs v →
      world.tsTerminates src f.name (vs.map world.encodeVal) h ∧
      world.tsNoThrow src f.name (vs.map world.encodeVal) h ∧
      world.runTs src f.name (vs.map world.encodeVal) h = some (world.encodeVal v, h)

/-- Assumption A4 (External FFI / Trusted Import Boundary Contract): external handlers obey `FfiWellTyped`. -/
def A4_FfiContract (prog : Program) (ffi : FfiImpl) : Prop :=
  FfiWellTyped prog ffi

/--
  Assumption A5 (Cryptographic Spec-Lock & Host Filesystem Integrity):
  The SHA-256 digest function is collision-free on specs and the verified digests match approved baseline IDs.
-/
def A5_SpecLockAssumptions (specs : List SpecCommitment)
    (digest : String → String) (expectedId : SpecCommitment → String) : Prop :=
  (∀ a b, digest a = digest b → a = b) ∧
  (∀ s ∈ specs, s.specDigest = digest s.specId ∧ s.lockedDigest = digest (expectedId s))

/--
  Assumption A6 (Human Spec Business Adequacy):
  The human-reviewed specification `φ_spec` implies the intended real-world requirement `φ_business`.
-/
def A6_SpecAdequacy (φ_spec φ_business : List Val → Val → Prop) : Prop :=
  ∀ vs v, φ_spec vs v → φ_business vs v

/--
  Assumption A7 (Empirical Fault-Coupling Hypothesis for Infinite Domains):
  Passing the concrete/PBT input suite AND distinguishing all single-order AST mutants implies the
  specification `φ_spec` holds across the full infinite domain `D` (eliminates undetected coupled bugs).
-/
def A7_FaultCouplingHypothesis (prog : Program) (f : FuncDecl) (D : List Val → Prop)
    (inputs : List (List Val)) (mutants : List Program) (φ_spec : List Val → Val → Prop) : Prop :=
  (∀ vs ∈ inputs, ∃ v, EvalFuncTo prog f vs v ∧ φ_spec vs v) →
  (∀ m ∈ mutants, ∃ fm, lookupFunc m.funcs f.name = some fm ∧
    KillsMutant prog m f fm inputs ∧ ¬ SemEquivFunc prog m f fm) →
  ∀ vs, D vs → ∃ v, EvalFuncTo prog f vs v ∧ φ_spec vs v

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
  Theorem 20 (Conditional 100% Core Type Safety, Termination & Purity):
  100% guaranteed on real TS runtime assuming [A1_LeanKernel, A2_ExtractorFaithful, A3_RuntimeEquiv].
-/
theorem conditional_100_core_safety
    {world : ExternalTsWorld} {src : world.TsSource} {prog : Program}
    {f : FuncDecl} {vs : List Val}
    (hdiag : diagnoseProgram prog = [])
    (hA2 : A2_ExtractorFaithful world src prog)
    (hA3 : A3_RuntimeEquiv world src prog)
    (hlu : lookupFunc prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    (hargs : ArgsHaveType prog prog.schemas vs f.params)
    (h : world.TsHeap) :
    ∃ v, ValHasType prog prog.schemas v f.retTy ∧
      world.tsTerminates src f.name (vs.map world.encodeVal) h ∧
      world.tsNoThrow src f.name (vs.map world.encodeVal) h ∧
      world.runTs src f.name (vs.map world.encodeVal) h = some (world.encodeVal v, h) := by
  have hchk : checkProgram prog = true := (diagnoseProgram_empty_iff prog).mp hdiag
  rcases checked_func_sound hchk hlu hcore hargs with ⟨fnEnv, v, f0, hb, hvTy, hev⟩
  have hevTo : EvalFuncTo prog f vs v := ⟨fnEnv, f0, hb, hev⟩
  have hfMem : f ∈ prog.funcs := mem_of_lookupFunc hlu
  have hSpec : world.abstractTsSpec src f.name vs v := hA2.2 f hfMem hcore vs v hargs hevTo
  rcases hA3 f hfMem hcore vs v h hSpec with ⟨hterm, hnoThrow, hrun⟩
  exact ⟨v, hvTy, hterm, hnoThrow, hrun⟩

/--
  Theorem 21 (Conditional 100% Finite-Domain Functional Correctness):
  100% guaranteed on real TS runtime assuming [A1, A2, A3, A5_SpecLockIntegrity, A6_SpecAdequacy]
  — strictly WITHOUT Assumption A7 (Fault Coupling).
-/
theorem conditional_100_finite_spec
    {world : ExternalTsWorld} {src : world.TsSource} {r : GateReport}
    {f : FuncDecl} {D : List Val → Prop} {Ds : List (List Val → Prop)}
    {inputSets : List (List (List Val))} {φ_spec φ_business : List Val → Val → Prop}
    (digest : String → String) (expectedId : SpecCommitment → String)
    (hgate : checkGate r = true)
    (hA2 : A2_ExtractorFaithful world src r.prog)
    (hA3 : A3_RuntimeEquiv world src r.prog)
    (hA5 : A5_SpecLockAssumptions r.specs digest expectedId)
    (hA6 : A6_SpecAdequacy φ_spec φ_business)
    (hlu : lookupFunc r.prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    (hcover : ∀ vs, D vs → ∃ d ∈ Ds, d vs)
    (hpair : ListForall₂ (fun d xs => ∀ vs, d vs → vs ∈ xs) Ds inputSets)
    (hall : ∀ xs ∈ inputSets, ∀ vs ∈ xs, ∃ v, EvalFuncTo r.prog f vs v ∧ φ_spec vs v)
    (hArgsD : ∀ vs, D vs → ArgsHaveType r.prog r.prog.schemas vs f.params) :
    (∀ s ∈ r.specs, s.specId = expectedId s) ∧
    (∀ vs, D vs → ∀ h, ∃ v,
      world.tsTerminates src f.name (vs.map world.encodeVal) h ∧
      world.tsNoThrow src f.name (vs.map world.encodeVal) h ∧
      world.runTs src f.name (vs.map world.encodeVal) h = some (world.encodeVal v, h) ∧
      φ_business vs v) := by
  have hLockOk : checkSpecLock r.specs = true := checkSpecLock_of_checkGate hgate
  have hTamper : ∀ s ∈ r.specs, s.specId = expectedId s :=
    gate_tamper_resistance digest hA5.1 expectedId hLockOk
      (fun s hs => (hA5.2 s hs).1) (fun s hs => (hA5.2 s hs).2)
  have hUniversal := exhaustive_partition_complete D Ds inputSets φ_spec hcover hpair hall
  have hfMem : f ∈ r.prog.funcs := mem_of_lookupFunc hlu
  refine ⟨hTamper, ?_⟩
  intro vs hD h
  rcases hUniversal vs hD with ⟨v, hevTo, hspec⟩
  have hSpec : world.abstractTsSpec src f.name vs v :=
    hA2.2 f hfMem hcore vs v (hArgsD vs hD) hevTo
  rcases hA3 f hfMem hcore vs v h hSpec with ⟨hterm, hnoThrow, hrun⟩
  exact ⟨v, hterm, hnoThrow, hrun, hA6 vs v hspec⟩

/--
  Theorem 22 (Conditional 100% Infinite-Domain Functional Correctness):
  100% guaranteed on real TS runtime assuming [A1, A2, A3, A5, A6, A7_FaultCoupling].
-/
theorem conditional_100_infinite_spec
    {world : ExternalTsWorld} {src : world.TsSource} {r : GateReport}
    {f : FuncDecl} {D : List Val → Prop}
    {inputs : List (List Val)} {mutants : List Program}
    {φ_spec φ_business : List Val → Val → Prop}
    (digest : String → String) (expectedId : SpecCommitment → String)
    {fuel : Nat} {ffi : FfiImpl} {w : ExtWorld} {hp : Heap}
    (hgate : checkGate r = true)
    (hA2 : A2_ExtractorFaithful world src r.prog)
    (hA3 : A3_RuntimeEquiv world src r.prog)
    (hA5 : A5_SpecLockAssumptions r.specs digest expectedId)
    (hA6 : A6_SpecAdequacy φ_spec φ_business)
    (hA7 : A7_FaultCouplingHypothesis r.prog f D inputs mutants φ_spec)
    (hlu : lookupFunc r.prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    (hArgsD : ∀ vs, D vs → ArgsHaveType r.prog r.prog.schemas vs f.params)
    (hinputsPass : ∀ vs ∈ inputs, ∃ v, EvalFuncTo r.prog f vs v ∧ φ_spec vs v)
    (hmuts : ∀ m ∈ mutants, checkProgram m = true ∧
      ∃ fm, lookupFunc m.funcs f.name = some fm ∧ fm.layer = .core ∧
        (∀ vs ∈ inputs, ArgsHaveType r.prog r.prog.schemas vs f.params ∧
                        ArgsHaveType m m.schemas vs fm.params))
    (hallKilled : allMutantsKilled fuel r.prog mutants f.name ffi w hp inputs = true) :
    (∀ s ∈ r.specs, s.specId = expectedId s) ∧
    (∀ vs, D vs → ∀ h, ∃ v,
      world.tsTerminates src f.name (vs.map world.encodeVal) h ∧
      world.tsNoThrow src f.name (vs.map world.encodeVal) h ∧
      world.runTs src f.name (vs.map world.encodeVal) h = some (world.encodeVal v, h) ∧
      φ_business vs v) := by
  have hchkP : checkProgram r.prog = true := (verified_gate_soundness hgate).1
  have hLockOk : checkSpecLock r.specs = true := checkSpecLock_of_checkGate hgate
  have hTamper : ∀ s ∈ r.specs, s.specId = expectedId s :=
    gate_tamper_resistance digest hA5.1 expectedId hLockOk
      (fun s hs => (hA5.2 s hs).1) (fun s hs => (hA5.2 s hs).2)
  have hMutKilled :=
    mutation_suite_distinguishes_all hchkP hlu hcore hmuts hallKilled
  have hUniversal := hA7 hinputsPass hMutKilled
  have hfMem : f ∈ r.prog.funcs := mem_of_lookupFunc hlu
  refine ⟨hTamper, ?_⟩
  intro vs hD h
  rcases hUniversal vs hD with ⟨v, hevTo, hspec⟩
  have hSpec : world.abstractTsSpec src f.name vs v :=
    hA2.2 f hfMem hcore vs v (hArgsD vs hD) hevTo
  rcases hA3 f hfMem hcore vs v h hSpec with ⟨hterm, hnoThrow, hrun⟩
  exact ⟨v, hterm, hnoThrow, hrun, hA6 vs v hspec⟩

/--
  Theorem 23 (Conditional 100% Shell Effect & FFI Safety):
  100% guaranteed in SoundTs Shell semantics assuming [A1_LeanKernel, A4_FfiBoundary].
-/
theorem conditional_100_shell_safety {prog : Program}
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
