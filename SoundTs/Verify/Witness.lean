import Residual.Algebra.Tool
import SoundTs.Model.Cert

/-!
  SoundTs/Verify/Witness.lean
  ============================
  Layer 2 trusted theorem-backed concrete & abstract counterexample witness verifier
  (imports ONLY `Residual.Algebra.Tool` and `SoundTs.Model.Cert` — ZERO `Frontend`, `Ts`,
  `Cli`, `Lean`, or `Std`):
  - `checkScopedWitness` / `checkScopedWitness_sound` / `checkScopedWitness_refutes_holdsUnder`:
    computable witness verification under a caller-supplied `(resolveEnv, depEnv)` (for
    Abstract-mode Assume–Guarantee callee mutation in `Cli/Pbt.lean`).
  - `checkProjectWitness` / `checkProjectWitness_sound`: computable witness verification over
    a module's `ModObl` bound to `p.resolvePredEnv i` and `p.evalDepEnv i`.
  - `checkScopedCallWitness` / `checkScopedCallWitness_sound` &
    `checkCallWitness` / `checkCallWitness_sound`: computable witness verification for
    unified `CallObl` (`callRequires` & `refinement`, both same-module and cross-module).
  - `checkProjectOblWitness` / `projectWitnessTool` / `projectWitnessTool_isExact` /
    `projectWitnessTool_refuted_iff` / `projectWitnessTool_sound_refute`: genuine
    `Residual.Tool (ProjectObl.holds p)` turning any untrusted witness proposer into a
    theorem-backed refutation pass over BOTH `ensures` and `callRequires`/`refinement` obligations.

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Project-Linked & Scoped `ModObl` Witness Verification -/

/-- Computable counterexample witness checker for a module's `ModObl` evaluated under a
    caller-supplied `(resolveEnv, depEnv)` (enables Abstract-mode callee mutation). -/
def checkScopedWitness (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (resolveEnv : PredEnvResolver)
    (depEnv : SemEnv (fun _ => Unit) (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)) : Bool :=
  mobl.evalAt resolveEnv depEnv γ == some false

theorem checkScopedWitness_sound (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (resolveEnv : PredEnvResolver)
    (depEnv : SemEnv (fun _ => Unit) (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkScopedWitness p i mobl resolveEnv depEnv γ = true) :
    ¬ mobl.holdsAt resolveEnv depEnv := by
  intro hAt
  have hFalse : mobl.evalAt resolveEnv depEnv γ = some false := beq_iff_eq.mp h
  have hγ := hAt γ
  rw [hFalse] at hγ
  cases hγ

theorem checkScopedWitness_refutes_holdsUnder (p : VerifiedProject) (i : Fin p.numMods)
    (resolveEnv : PredEnvResolver)
    (P_dep : SemEnv (fun _ => Unit) (p.dag.impl i).impTys → Prop)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (depEnv : SemEnv (fun _ => Unit) (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (hDep : P_dep depEnv)
    (h : checkScopedWitness p i mobl resolveEnv depEnv γ = true) :
    ¬ mobl.holdsUnder resolveEnv P_dep :=
  fun hUnder => checkScopedWitness_sound p i mobl resolveEnv depEnv γ h (hUnder depEnv hDep)

/-- Computable counterexample witness checker for a module's `ModObl` bound to its linked
    predicate resolver `p.resolvePredEnv i` and dependency environment `p.evalDepEnv i`. -/
def checkProjectWitness (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)) : Bool :=
  checkScopedWitness p i mobl (p.resolvePredEnv i) (p.evalDepEnv i) γ

/-- Soundness of `checkProjectWitness`: a verified counterexample witness refutes
    `mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i)`. -/
theorem checkProjectWitness_sound (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkProjectWitness p i mobl γ = true) :
    ¬ mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) :=
  checkScopedWitness_sound p i mobl (p.resolvePredEnv i) (p.evalDepEnv i) γ h

/-! ## 2. Unified `CallObl` (`callRequires` & `refinement`) Witness Verification -/

/-- Computable counterexample witness checker for a `CallObl` evaluated under a caller-supplied
    `(resolveEnv, callerDepEnv, calleeDepEnv)` (enables Abstract-mode callee mutation). -/
def checkScopedCallWitness {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CallObl pol callerImpTys)
    (resolveEnv : PredEnvResolver)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys)
    (γ : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy)) : Bool :=
  cobl.evalAt resolveEnv callerDepEnv calleeDepEnv γ == some false

/-- Soundness of `checkScopedCallWitness`: returning `true` proves `¬ cobl.holdsAt`. -/
theorem checkScopedCallWitness_sound {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CallObl pol callerImpTys)
    (resolveEnv : PredEnvResolver)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys)
    (γ : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy))
    (h : checkScopedCallWitness cobl resolveEnv callerDepEnv calleeDepEnv γ = true) :
    ¬ cobl.holdsAt resolveEnv callerDepEnv calleeDepEnv := by
  intro hHolds
  have hEval := (cobl.holdsAt_iff_eval resolveEnv callerDepEnv calleeDepEnv).mp hHolds γ
  have hFalse : cobl.evalAt resolveEnv callerDepEnv calleeDepEnv γ = some false := beq_iff_eq.mp h
  rw [hFalse] at hEval
  cases hEval

/-- Computable counterexample witness checker for a project-linked unified `CallObl` in module `i`
    (covering both same-module and cross-module `callRequires` & `refinement` obligations). -/
def checkCallWitness (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy)) : Bool :=
  match p.resolveCalleeDepEnv? i cobl with
  | some calleeDepEnv => checkScopedCallWitness cobl (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv γ
  | none => false

/-- Soundness of `checkCallWitness`: returning `true` proves `¬ p.callOblHolds i cobl`. -/
theorem checkCallWitness_sound (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy))
    (h : checkCallWitness p i cobl γ = true) :
    ¬ p.callOblHolds i cobl := by
  intro ⟨calleeDepEnv, hRes, hHolds⟩
  dsimp [checkCallWitness] at h
  rw [hRes] at h
  exact checkScopedCallWitness_sound cobl (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv γ h hHolds

/-! ## 3. Unified `ProjectObl` Witness Checker & `Residual.Tool` (`projectWitnessTool`) -/

/-- Unified computable witness checker over `ProjectObl p` (`ensures` and `callRequires`/`refinement`). -/
def checkProjectOblWitness (p : VerifiedProject) :
    (o : ProjectObl p) → SemEnv (fun _ => Unit) (o.paramTys.map DataTy.toRTy) → Bool
  | .ensures i mobl, γ => checkProjectWitness p i mobl γ
  | .call    i cobl, γ => checkCallWitness p i cobl γ

theorem checkProjectOblWitness_sound (p : VerifiedProject) (o : ProjectObl p)
    (γ : SemEnv (fun _ => Unit) (o.paramTys.map DataTy.toRTy))
    (h : checkProjectOblWitness p o γ = true) :
    ¬ ProjectObl.holds p o := by
  cases o with
  | ensures i mobl => exact checkProjectWitness_sound p i mobl γ h
  | call    i cobl => exact checkCallWitness_sound p i cobl γ h

/-- Untrusted counterexample witness proposer for `projectWitnessTool`. -/
abbrev ProjectWitnessProposer (p : VerifiedProject) :=
  (o : ProjectObl p) → List (SemEnv (fun _ => Unit) (o.paramTys.map DataTy.toRTy))

/-- Find the first candidate witness verified by `checkProjectOblWitness`. -/
def findProjectOblWitness? (p : VerifiedProject) (o : ProjectObl p)
    (cs : List (SemEnv (fun _ => Unit) (o.paramTys.map DataTy.toRTy))) :
    Option (SemEnv (fun _ => Unit) (o.paramTys.map DataTy.toRTy)) :=
  cs.find? (checkProjectOblWitness p o)

theorem findProjectOblWitness?_sound (p : VerifiedProject) (o : ProjectObl p)
    (cs : List (SemEnv (fun _ => Unit) (o.paramTys.map DataTy.toRTy)))
    (γ : SemEnv (fun _ => Unit) (o.paramTys.map DataTy.toRTy))
    (h : findProjectOblWitness? p o cs = some γ) :
    checkProjectOblWitness p o γ = true ∧ ¬ ProjectObl.holds p o := by
  have hChk := List.find?_some h
  exact ⟨hChk, checkProjectOblWitness_sound p o γ hChk⟩

/-- Genuine `Residual.Tool (ProjectObl.holds p)` turning any untrusted witness proposer into a
    theorem-backed concrete refutation pass over BOTH `ensures` and `callRequires`/`refinement`
    obligations. Returns `.refuted` iff some proposed witness passes `checkProjectOblWitness`,
    and `.exact [o]` otherwise. -/
def projectWitnessTool (p : VerifiedProject) (propose : ProjectWitnessProposer p) :
    Tool (ProjectObl.holds p) where
  run o :=
    match findProjectOblWitness? p o (propose o) with
    | some _ => .refuted
    | none   => .exact [o]
  sound_exact o Δ h := by
    cases hf : findProjectOblWitness? p o (propose o) with
    | some _ => simp [hf] at h
    | none =>
        simp only [hf, Verdict.exact.injEq] at h
        subst h
        exact ⟨fun hΔ => hΔ o (List.mem_cons_self ..),
               fun ha x hx => by have : x = o := List.mem_singleton.mp hx; simpa [this] using ha⟩
  sound_approx o _ h := by
    cases hf : findProjectOblWitness? p o (propose o) <;> simp [hf] at h
  sound_refute o h := by
    cases hf : findProjectOblWitness? p o (propose o) with
    | none => simp [hf] at h
    | some γ => exact (findProjectOblWitness?_sound p o (propose o) γ hf).2

theorem projectWitnessTool_isExact (p : VerifiedProject) (propose : ProjectWitnessProposer p) :
    (projectWitnessTool p propose).IsExact := by
  intro o Δ h
  dsimp [projectWitnessTool] at h
  cases hf : findProjectOblWitness? p o (propose o) <;> simp [hf] at h

/-- `projectWitnessTool` returns `.refuted` iff some proposed witness passes `checkProjectOblWitness`. -/
theorem projectWitnessTool_refuted_iff (p : VerifiedProject) (propose : ProjectWitnessProposer p)
    (o : ProjectObl p) :
    (projectWitnessTool p propose).run o = .refuted ↔
      ∃ γ ∈ propose o, checkProjectOblWitness p o γ = true := by
  dsimp [projectWitnessTool, findProjectOblWitness?]
  cases hf : (propose o).find? (checkProjectOblWitness p o) with
  | none =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro γ hMem hChk
      have := List.find?_eq_none.mp hf γ hMem
      rw [hChk] at this
      exact this rfl
  | some γ =>
      simp only [true_iff]
      exact ⟨γ, List.mem_of_find?_eq_some hf, List.find?_some hf⟩

theorem projectWitnessTool_sound_refute (p : VerifiedProject) (propose : ProjectWitnessProposer p)
    (o : ProjectObl p)
    (h : (projectWitnessTool p propose).run o = .refuted) :
    ¬ ProjectObl.holds p o :=
  (projectWitnessTool p propose).sound_refute o h

end SoundTs
