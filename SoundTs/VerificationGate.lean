/-
  SoundTs.VerificationGate — Meta-Theorems for the Conditional 100% Proof Gate (Theorems 16–19)
  Zero `sorry` / Zero Custom Axioms

  Theorem 16 (`verified_gate_soundness`): Passing `checkGate` certifies Lean soundness + 100% PBT export coverage + spec lock integrity
  Theorem 17 (`exhaustive_partition_complete`): Partitioned finite-domain exhaustive checks lift to universal validity (`∀ vs, D vs → ...`)
  Theorem 18 (`mutation_suite_distinguishes_all`): Killing every mutant in a suite proves semantic non-equivalence for all mutants
  Theorem 19 (`gate_tamper_resistance`): Any tamper against a digest-locked spec breaks `checkSpecLock`
-/
import SoundTs.Diagnostics
import SoundTs.MetaTheory

namespace SoundTs

/-- Inductive pointwise relation over two lists (`ListForall₂ P as bs`). -/
inductive ListForall₂ {α : Type u} {β : Type v} (P : α → β → Prop) : List α → List β → Prop where
  | nil : ListForall₂ P [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      P a b → ListForall₂ P as bs → ListForall₂ P (a :: as) (b :: bs)

private theorem exists_mem_of_forall₂ {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β}
    (h : ListForall₂ P as bs) {a : α} (ha : a ∈ as) :
    ∃ b ∈ bs, P a b := by
  induction h with
  | nil => cases ha
  | cons hp htl ih =>
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact ⟨_, List.Mem.head _, hp⟩
      · rcases ih ha' with ⟨b, hb, hpb⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hpb⟩

/-- Hash commitment record tying a human-reviewed Spec file to an immutable lockfile entry. -/
structure SpecCommitment where
  specId       : String
  specDigest   : String
  lockedDigest : String
  targetFunc   : String
  hasWitness   : Bool
  usesMock     : Bool
  numRuns      : Nat
  deriving Repr, BEq, DecidableEq

/-- Decidable check verifying every spec matches its lock digest, has concrete witnesses, uses no mocks, and runs > 0 PBT trials. -/
def checkSpecLock (specs : List SpecCommitment) : Bool :=
  specs.all fun s =>
    (s.specDigest == s.lockedDigest) && s.hasWitness && !s.usesMock && decide (0 < s.numRuns)

/-- Decidable check verifying all mutants in a mutation suite are killed on `inputs`. -/
def allMutantsKilled (fuel : Nat) (prog : Program) (mutants : List Program) (fnName : String)
    (ffi : FfiImpl) (w : ExtWorld) (h : Heap) (inputs : List (List Val)) : Bool :=
  mutants.all fun m => killsMutantFuel fuel prog m fnName ffi w h inputs

/-- Combined verification gate certificate bundle across Lean diagnostics, PBT coverage, and spec locks. -/
structure GateReport where
  prog  : Program
  suite : PbtSuite
  specs : List SpecCommitment
  deriving Repr

/-- Top-level decidable verification gate predicate. -/
def checkGate (r : GateReport) : Bool :=
  (diagnoseProgram r.prog).isEmpty && checkPbtCoverage r.prog r.suite && checkSpecLock r.specs

/--
  Theorem 16 (Verified Gate Soundness):
  If `checkGate r = true`, then:
  1. `r.prog` passes Lean 4's formal checker (`checkProgram r.prog = true`, yielding Theorems 1–15),
  2. every exported function in `r.prog` has a mock-free positive-run PBT entry in `r.suite`, and
  3. every spec commitment matches its locked digest, includes witnesses, uses no mocks, and runs > 0 times.
-/
theorem verified_gate_soundness {r : GateReport} (hgate : checkGate r = true) :
    checkProgram r.prog = true ∧
    (∀ f ∈ r.prog.funcs, f.exported = true →
      ∃ entry ∈ r.suite, entry.targetFunc = f.name ∧ entry.usesMock = false ∧ 0 < entry.numRuns) ∧
    (∀ s ∈ r.specs,
      s.specDigest = s.lockedDigest ∧ s.hasWitness = true ∧ s.usesMock = false ∧ 0 < s.numRuns) := by
  simp only [checkGate, Bool.and_eq_true, List.isEmpty_iff] at hgate
  rcases hgate with ⟨⟨hdiag, hcov⟩, hlock⟩
  refine ⟨(diagnoseProgram_empty_iff r.prog).mp hdiag, pbt_coverage_checker_sound hcov, ?_⟩
  intro s hs
  simp only [checkSpecLock, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hlock
  have hs' := hlock s hs
  exact ⟨hs'.1.1.1, hs'.1.1.2, hs'.1.2, hs'.2⟩

/--
  Theorem 17 (Exhaustive Partition Completeness):
  If an infinite or large domain `D` is partitioned into sub-domains `Ds` each enumerated exhaustively
  by finite input sets `inputSets`, and every enumerated input satisfies `φ`, then `φ` holds universally for `D`.
-/
theorem exhaustive_partition_complete {prog : Program} {f : FuncDecl}
    (D : List Val → Prop) (Ds : List (List Val → Prop))
    (inputSets : List (List (List Val))) (φ : List Val → Val → Prop)
    (hcover : ∀ vs, D vs → ∃ d ∈ Ds, d vs)
    (hpair : ListForall₂ (fun d xs => ∀ vs, d vs → vs ∈ xs) Ds inputSets)
    (hall : ∀ xs ∈ inputSets, ∀ vs ∈ xs, ∃ v, EvalFuncTo prog f vs v ∧ φ vs v) :
    ∀ vs, D vs → ∃ v, EvalFuncTo prog f vs v ∧ φ vs v := by
  intro vs hD
  rcases hcover vs hD with ⟨d, hdMem, hdvs⟩
  rcases exists_mem_of_forall₂ hpair hdMem with ⟨xs, hxsMem, hsub⟩
  exact hall xs hxsMem vs (hsub vs hdvs)

/--
  Theorem 18 (Mutation Suite Distinguishes All Mutants):
  If `allMutantsKilled` returns `true` for a Core function `f` and well-typed mutant suite `mutants`,
  every mutant `m ∈ mutants` is genuinely killed (`KillsMutant`) and strictly non-equivalent to `f`.
-/
theorem mutation_suite_distinguishes_all {fuel : Nat} {prog : Program} {mutants : List Program}
    {fnName : String} {f : FuncDecl} {ffi : FfiImpl} {w : ExtWorld} {h : Heap}
    {inputs : List (List Val)}
    (hchkP : checkProgram prog = true)
    (hlP : lookupFunc prog.funcs fnName = some f)
    (hcP : f.layer = .core)
    (hmuts : ∀ m ∈ mutants, checkProgram m = true ∧
      ∃ fm, lookupFunc m.funcs fnName = some fm ∧ fm.layer = .core ∧
        (∀ vs ∈ inputs, ArgsHaveType prog prog.schemas vs f.params ∧
                        ArgsHaveType m m.schemas vs fm.params))
    (hall : allMutantsKilled fuel prog mutants fnName ffi w h inputs = true) :
    ∀ m ∈ mutants, ∃ fm, lookupFunc m.funcs fnName = some fm ∧
      KillsMutant prog m f fm inputs ∧ ¬ SemEquivFunc prog m f fm := by
  intro m hm
  simp only [allMutantsKilled, List.all_eq_true] at hall
  have hkillFuel := hall m hm
  rcases hmuts m hm with ⟨hchkM, fm, hlM, hcM, hargs⟩
  have hres := killsMutantFuel_sound hchkP hchkM hlP hlM hcP hcM hargs hkillFuel
  exact ⟨fm, hlM, hres.1, hres.2⟩

/--
  Theorem 19 (Spec-Lock Tamper Resistance):
  Under an injective cryptographic digest function `digest`, passing `checkSpecLock` guarantees
  that no locked specification ID/content has been altered from its approved baseline.
-/
theorem gate_tamper_resistance {specs : List SpecCommitment}
    (digest : String → String) (hinj : ∀ a b, digest a = digest b → a = b)
    (expectedId : SpecCommitment → String)
    (hlock : checkSpecLock specs = true)
    (hactual : ∀ s ∈ specs, s.specDigest = digest s.specId)
    (hlocked : ∀ s ∈ specs, s.lockedDigest = digest (expectedId s)) :
    ∀ s ∈ specs, s.specId = expectedId s := by
  intro s hs
  simp only [checkSpecLock, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hlock
  have hdg := (hlock s hs).1.1.1
  rw [hactual s hs, hlocked s hs] at hdg
  exact hinj s.specId (expectedId s) hdg

end SoundTs
