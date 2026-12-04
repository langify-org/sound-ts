import Residual.Algebra.Tool
import SoundTs.Model.Cert

/-!
  SoundTs/Verify/Witness.lean
  ============================
  Layer 2 trusted theorem-backed concrete & abstract counterexample witness verifier
  (imports ONLY `Residual.Algebra.Tool` and `SoundTs.Model.Cert` — ZERO `Frontend`, `Ts`,
  `Cli`, `Lean`, or `Std`):
  - `checkFixedWitness` / `checkFixedWitness_sound`: computable witness verification over
    `LinkedModObl`.
  - `checkProjectWitness` / `checkProjectWitness_sound` / `checkProjectWitness_refutes_fixed`:
    computable witness verification over a module's `ModObl` bound to `p.resolvePredEnv i` and `p.evalDepEnv i`.
  - `checkScopedWitness` / `checkScopedWitness_sound` / `checkScopedWitness_refutes_holdsUnder`:
    computable witness verification under a caller-supplied `(resolveEnv, depEnv)` (for
    Abstract-mode Assume–Guarantee callee mutation in `Cli/Pbt.lean`).
  - `checkScopedCallWitness` / `checkScopedCallWitness_sound` &
    `checkCallWitness` / `checkCallWitness_sound`: computable witness verification for
    unified `CallObl` (`callRequires` & `refinement`, both same-module and cross-module).
  - `projectWitnessTool` / `projectWitnessTool_isExact` / `projectWitnessTool_refuted_iff` /
    `projectWitnessTool_sound_refute`: genuine `Residual.Tool (LinkedModObl.holds)` turning any
    untrusted parameter proposer into a theorem-backed refutation pass.

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Linked-Obligation Witness Verification (`checkFixedWitness`) -/

/-- Computable counterexample witness checker for a linked `LinkedModObl`. -/
def checkFixedWitness (p : VerifiedProject)
    (l : LinkedModObl p.pol)
    (γ : SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy)) : Bool :=
  l.eval γ == some false

/-- Soundness of `checkFixedWitness`: returning `true` proves `¬ l.holds`. -/
theorem checkFixedWitness_sound (p : VerifiedProject)
    (l : LinkedModObl p.pol)
    (γ : SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy))
    (h : checkFixedWitness p l γ = true) :
    ¬ l.holds := by
  intro hHolds
  have hFalse : l.mobl.evalAt l.resolveEnv l.depEnv γ = some false := beq_iff_eq.mp h
  have hγ := hHolds γ
  rw [hFalse] at hγ
  cases hγ

/-! ## 2. Project-Linked & Scoped Witness Verification (`checkProjectWitness`, `checkScopedWitness`) -/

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
  checkFixedWitness p (mobl.toLinked (p.resolvePredEnv i) (p.evalDepEnv i)) γ

/-- Soundness of `checkProjectWitness`: a verified counterexample witness refutes
    `mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i)`. -/
theorem checkProjectWitness_sound (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkProjectWitness p i mobl γ = true) :
    ¬ mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) :=
  checkFixedWitness_sound p (mobl.toLinked (p.resolvePredEnv i) (p.evalDepEnv i)) γ h

/-- Corollary: `checkProjectWitness = true` refutes `(mobl.toLinked ...).holds`. -/
theorem checkProjectWitness_refutes_fixed (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkProjectWitness p i mobl γ = true) :
    ¬ (mobl.toLinked (p.resolvePredEnv i) (p.evalDepEnv i)).holds :=
  checkProjectWitness_sound p i mobl γ h

/-- A verified witness on any `mobl ∈ (p.dag.impl i).contracts.localObls` refutes `p.localFixedObls i`. -/
theorem checkProjectWitness_refutes_localObls (p : VerifiedProject) (i : Fin p.numMods)
    {mobl : ModObl p.pol (p.dag.impl i).impTys}
    (hMem : mobl ∈ (p.dag.impl i).contracts.localObls)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkProjectWitness p i mobl γ = true) :
    ¬ AllHold (LinkedModObl.holds (pol := p.pol)) (p.localFixedObls i) :=
  fun hAll =>
    checkProjectWitness_sound p i mobl γ h
      (hAll (mobl.toLinked (p.resolvePredEnv i) (p.evalDepEnv i)) (List.mem_map_of_mem hMem))

/-- A verified witness on any reachable module's `ModObl` refutes `p.transitiveFixedObls root`. -/
theorem checkProjectWitness_refutes_transitiveObls (p : VerifiedProject) (root dst : Fin p.numMods)
    (hReach : Reachable p.dag root dst)
    {mobl : ModObl p.pol (p.dag.impl dst).impTys}
    (hMem : mobl ∈ (p.dag.impl dst).contracts.localObls)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkProjectWitness p dst mobl γ = true) :
    ¬ AllHold (LinkedModObl.holds (pol := p.pol)) (p.transitiveFixedObls root) :=
  fun hAll =>
    checkProjectWitness_sound p dst mobl γ h
      (hAll (mobl.toLinked (p.resolvePredEnv dst) (p.evalDepEnv dst))
        (p.reachable_localFixedObls_in_transitive hReach (List.mem_map_of_mem hMem)))

/-! ## 2b. Unified `CallObl` (`callRequires` & `refinement`) Witness Verification -/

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

/-! ## 3. Theorem-Backed Witness Refutation Tool (`projectWitnessTool`) -/

private def findLinkedWitness? (p : VerifiedProject) (l : LinkedModObl p.pol) :
    List (SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy)) →
    Option (SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy))
  | []      => none
  | c :: cs => if checkFixedWitness p l c then some c else findLinkedWitness? p l cs

private theorem findLinkedWitness?_sound (p : VerifiedProject) (l : LinkedModObl p.pol) :
    ∀ (cs : List (SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy)))
      (γ : SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy)),
      findLinkedWitness? p l cs = some γ →
      checkFixedWitness p l γ = true ∧ ¬ l.holds
  | [], _, h => by cases h
  | c :: cs, γ, h => by
      dsimp [findLinkedWitness?] at h
      cases hc : checkFixedWitness p l c with
      | true =>
          simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨hc, checkFixedWitness_sound p l c hc⟩
      | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          exact findLinkedWitness?_sound p l cs γ h

private theorem findLinkedWitness?_isSome_iff (p : VerifiedProject) (l : LinkedModObl p.pol) :
    ∀ (cs : List (SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy))),
      (∃ γ, findLinkedWitness? p l cs = some γ) ↔ ∃ γ ∈ cs, checkFixedWitness p l γ = true
  | [] => by
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro ⟨_, h, _⟩; cases h
  | c :: cs => by
      dsimp [findLinkedWitness?]
      cases hc : checkFixedWitness p l c with
      | true =>
          simp only [↓reduceIte]
          exact ⟨fun _ => ⟨c, List.mem_cons_self .., hc⟩, fun _ => ⟨c, rfl⟩⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [findLinkedWitness?_isSome_iff p l cs]
          constructor
          · rintro ⟨γ, hmem, hchk⟩; exact ⟨γ, List.mem_cons_of_mem c hmem, hchk⟩
          · rintro ⟨γ, hmem, hchk⟩
            rcases List.mem_cons.mp hmem with rfl | htl
            · rw [hc] at hchk; cases hchk
            · exact ⟨γ, htl, hchk⟩

/-- Genuine `Residual.Tool (LinkedModObl.holds)` turning any untrusted parameter proposer into
    a theorem-backed concrete witness refutation pass. Returns `.refuted` iff some proposed
    witness passes `checkFixedWitness`, and `.exact [l]` otherwise. -/
def projectWitnessTool (p : VerifiedProject)
    (propose : (l : LinkedModObl p.pol) →
      List (SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy))) :
    Tool (LinkedModObl.holds (pol := p.pol)) where
  run l :=
    match findLinkedWitness? p l (propose l) with
    | some _ => .refuted
    | none   => .exact [l]
  sound_exact l Δ h := by
    cases hf : findLinkedWitness? p l (propose l) with
    | some _ => simp [hf] at h
    | none =>
        simp only [hf, Verdict.exact.injEq] at h
        subst h
        exact ⟨fun hΔ => hΔ l (List.mem_cons_self ..),
               fun ha x hx => by have : x = l := List.mem_singleton.mp hx; simpa [this] using ha⟩
  sound_approx l _ h := by
    cases hf : findLinkedWitness? p l (propose l) <;> simp [hf] at h
  sound_refute l h := by
    cases hf : findLinkedWitness? p l (propose l) with
    | none => simp [hf] at h
    | some γ => exact (findLinkedWitness?_sound p l (propose l) γ hf).2

theorem projectWitnessTool_isExact (p : VerifiedProject)
    (propose : (l : LinkedModObl p.pol) →
      List (SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy))) :
    (projectWitnessTool p propose).IsExact := by
  intro l Δ h
  dsimp [projectWitnessTool] at h
  cases hf : findLinkedWitness? p l (propose l) <;> simp [hf] at h

/-- `projectWitnessTool` returns `.refuted` iff some proposed witness passes `checkFixedWitness`. -/
theorem projectWitnessTool_refuted_iff (p : VerifiedProject)
    (propose : (l : LinkedModObl p.pol) →
      List (SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy)))
    (l : LinkedModObl p.pol) :
    (projectWitnessTool p propose).run l = .refuted ↔
      ∃ γ ∈ propose l, checkFixedWitness p l γ = true := by
  dsimp [projectWitnessTool]
  rw [← findLinkedWitness?_isSome_iff p l (propose l)]
  cases findLinkedWitness? p l (propose l) with
  | none =>
      constructor
      · intro hr; cases hr
      · rintro ⟨_, hs⟩; cases hs
  | some γ =>
      exact ⟨fun _ => ⟨γ, rfl⟩, fun _ => rfl⟩

theorem projectWitnessTool_sound_refute (p : VerifiedProject)
    (propose : (l : LinkedModObl p.pol) →
      List (SemEnv (fun _ => Unit) (l.mobl.paramTys.map DataTy.toRTy)))
    (l : LinkedModObl p.pol)
    (h : (projectWitnessTool p propose).run l = .refuted) :
    ¬ l.holds :=
  (projectWitnessTool p propose).sound_refute l h

end SoundTs
