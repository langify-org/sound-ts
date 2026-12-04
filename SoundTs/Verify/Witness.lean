import Residual.Algebra.Tool
import SoundTs.Model.Cert

/-!
  SoundTs/Verify/Witness.lean
  ============================
  Layer 2 trusted theorem-backed concrete & abstract counterexample witness verifier
  (imports ONLY `Residual.Algebra.Tool` and `SoundTs.Model.Cert` — ZERO `Frontend`, `Ts`,
  `Cli`, `Lean`, or `Std`):
  - `checkFixedWitness` / `checkFixedWitness_sound`: computable witness verification over
    `FixedEnvObl` delegating to `Residual.FixedEnvObl.checkWitness`.
  - `checkProjectWitness` / `checkProjectWitness_sound` / `checkProjectWitness_refutes_fixed`:
    computable witness verification over a module's `ModObl` bound to `p.evalDepEnv i`.
  - `checkScopedWitness` / `checkScopedWitness_sound` / `checkScopedWitness_refutes_holdsUnder`:
    computable witness verification under a caller-supplied dependency environment (for
    Abstract-mode Assume–Guarantee callee mutation in `Cli/Pbt.lean`).
  - `checkScopedCrossCallWitness` / `checkScopedCrossCallWitness_sound` &
    `checkCrossCallWitness` / `checkCrossCallWitness_sound`: computable witness verification for
    cross-module `CrossCallObl` (`callRequires`) obligations over total semantics.
  - `projectWitnessTool` / `projectWitnessTool_isExact` / `projectWitnessTool_refuted_iff` /
    `projectWitnessTool_sound_refute`: genuine `Residual.Tool (FixedEnvObl.holds)` turning any
    untrusted parameter proposer into a theorem-backed refutation pass.

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Fixed-Environment Witness Verification (`checkFixedWitness`) -/

/-- Computable counterexample witness checker for a linked `FixedEnvObl`. -/
def checkFixedWitness (p : VerifiedProject)
    (fobl : FixedEnvObl tsPrimSig p.pol (fun _ => Unit))
    (γ : SemEnv (fun _ => Unit) fobl.obl.paramΓ) : Bool :=
  fobl.checkWitness γ

/-- Soundness of `checkFixedWitness`: returning `true` proves `¬ fobl.holds`. -/
theorem checkFixedWitness_sound (p : VerifiedProject)
    (fobl : FixedEnvObl tsPrimSig p.pol (fun _ => Unit))
    (γ : SemEnv (fun _ => Unit) fobl.obl.paramΓ)
    (h : checkFixedWitness p fobl γ = true) :
    ¬ fobl.holds :=
  fobl.checkWitness_sound γ h

/-! ## 2. Project-Linked & Scoped Witness Verification (`checkProjectWitness`, `checkScopedWitness`) -/

/-- Computable counterexample witness checker for a module's `ModObl` evaluated under a
    caller-supplied dependency environment `depEnv` (enables Abstract-mode callee mutation). -/
def checkScopedWitness (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (depEnv : SemEnv (fun _ => Unit) (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)) : Bool :=
  mobl.obl.checkWitness (fun _ => Unit) depEnv (mobl.hParamΓ.symm ▸ γ)

theorem checkScopedWitness_sound (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (depEnv : SemEnv (fun _ => Unit) (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkScopedWitness p i mobl depEnv γ = true) :
    ¬ mobl.obl.holdsAt (fun _ => Unit) depEnv :=
  mobl.obl.checkWitness_sound depEnv (mobl.hParamΓ.symm ▸ γ) h

theorem checkScopedWitness_refutes_holdsUnder (p : VerifiedProject) (i : Fin p.numMods)
    (P_dep : SemEnv (fun _ => Unit) (p.dag.impl i).impTys → Prop)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (depEnv : SemEnv (fun _ => Unit) (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (hDep : P_dep depEnv)
    (h : checkScopedWitness p i mobl depEnv γ = true) :
    ¬ mobl.obl.holdsUnder (fun _ => Unit) P_dep :=
  mobl.obl.checkWitness_refutes_holdsUnder P_dep depEnv (mobl.hParamΓ.symm ▸ γ) hDep h

/-- Computable counterexample witness checker for a module's `ModObl` bound to its linked
    dependency environment `p.evalDepEnv i`. -/
def checkProjectWitness (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)) : Bool :=
  checkFixedWitness p (mobl.toFixedEnvObl (p.evalDepEnv i)) (mobl.hParamΓ.symm ▸ γ)

/-- Soundness of `checkProjectWitness`: a verified counterexample witness refutes `mobl.obl.holdsAt (p.evalDepEnv i)`. -/
theorem checkProjectWitness_sound (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkProjectWitness p i mobl γ = true) :
    ¬ mobl.obl.holdsAt (fun _ => Unit) (p.evalDepEnv i) :=
  checkFixedWitness_sound p (mobl.toFixedEnvObl (p.evalDepEnv i)) (mobl.hParamΓ.symm ▸ γ) h

/-- Corollary: `checkProjectWitness = true` refutes `(FixedEnvObl.mk _ (p.evalDepEnv i) mobl.obl).holds`. -/
theorem checkProjectWitness_refutes_fixed (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkProjectWitness p i mobl γ = true) :
    ¬ (FixedEnvObl.mk (p.dag.impl i).impTys (p.evalDepEnv i) mobl.obl).holds :=
  checkProjectWitness_sound p i mobl γ h

/-- A verified witness on any `mobl ∈ (p.dag.impl i).contracts.localObls` refutes `p.localFixedObls i`. -/
theorem checkProjectWitness_refutes_localObls (p : VerifiedProject) (i : Fin p.numMods)
    {mobl : ModObl p.pol (p.dag.impl i).impTys}
    (hMem : mobl ∈ (p.dag.impl i).contracts.localObls)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkProjectWitness p i mobl γ = true) :
    ¬ AllHold (FixedEnvObl.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit))
        (p.localFixedObls i) :=
  fun hAll =>
    checkProjectWitness_sound p i mobl γ h
      (hAll (mobl.toFixedEnvObl (p.evalDepEnv i)) (List.mem_map_of_mem hMem))

/-- A verified witness on any reachable module's `ModObl` refutes `p.transitiveFixedObls root`. -/
theorem checkProjectWitness_refutes_transitiveObls (p : VerifiedProject) (root dst : Fin p.numMods)
    (hReach : Reachable p.dag root dst)
    {mobl : ModObl p.pol (p.dag.impl dst).impTys}
    (hMem : mobl ∈ (p.dag.impl dst).contracts.localObls)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))
    (h : checkProjectWitness p dst mobl γ = true) :
    ¬ AllHold (FixedEnvObl.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit))
        (p.transitiveFixedObls root) :=
  fun hAll =>
    checkProjectWitness_sound p dst mobl γ h
      (hAll (mobl.toFixedEnvObl (p.evalDepEnv dst))
        (p.reachable_localFixedObls_in_transitive hReach (List.mem_map_of_mem hMem)))

/-! ## 2b. Cross-Module `CrossCallObl` Witness Verification -/

/-- Computable counterexample witness checker for a `CrossCallObl` evaluated under a caller-supplied
    `callerDepEnv` and resolved `calleeDepEnv` (enables Abstract-mode callee mutation). -/
def checkScopedCrossCallWitness {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CrossCallObl pol callerImpTys)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys)
    (γ : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy)) : Bool :=
  match evalPath (ρ := fun _ => Unit) cobl.path (appendEnv γ callerDepEnv) with
  | some δ =>
      let argVals := denote (ρ := fun _ => Unit) cobl.argsTerm δ
      !(denote (ρ := fun _ => Unit) cobl.calleeReq
        (appendEnv (tupleToEnv cobl.calleeParams argVals) calleeDepEnv))
  | none => false

/-- Soundness of `checkScopedCrossCallWitness`: returning `true` proves `¬ cobl.holdsAt`. -/
theorem checkScopedCrossCallWitness_sound {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CrossCallObl pol callerImpTys)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys)
    (γ : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy))
    (h : checkScopedCrossCallWitness cobl callerDepEnv calleeDepEnv γ = true) :
    ¬ cobl.holdsAt callerDepEnv calleeDepEnv := by
  intro hHolds
  dsimp [checkScopedCrossCallWitness] at h
  cases hp : evalPath (ρ := fun _ => Unit) cobl.path (appendEnv γ callerDepEnv) with
  | none => rw [hp] at h; cases h
  | some δ =>
      have hc := hHolds γ δ hp
      simp [hp, hc] at h

/-- Computable counterexample witness checker for a project-linked `CrossCallObl` in module `i`,
    evaluating caller path/arguments in `(γ, p.evalDepEnv i)` and callee `requires` natively in
    `(tupleToEnv argVals, p.evalDepEnv calleeIdx)`. -/
def checkCrossCallWitness (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CrossCallObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy)) : Bool :=
  match p.resolveCalleeDepEnv? cobl with
  | some calleeDepEnv => checkScopedCrossCallWitness cobl (p.evalDepEnv i) calleeDepEnv γ
  | none => false

/-- Soundness of `checkCrossCallWitness`: returning `true` proves `¬ p.crossCallHolds i cobl`. -/
theorem checkCrossCallWitness_sound (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CrossCallObl p.pol (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy))
    (h : checkCrossCallWitness p i cobl γ = true) :
    ¬ p.crossCallHolds i cobl := by
  intro ⟨calleeDepEnv, hRes, hHolds⟩
  dsimp [checkCrossCallWitness] at h
  rw [hRes] at h
  exact checkScopedCrossCallWitness_sound cobl (p.evalDepEnv i) calleeDepEnv γ h hHolds

/-! ## 3. Theorem-Backed Witness Refutation Tool (`projectWitnessTool`) -/

private theorem findWitness?_isSome_iff {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (fobl : FixedEnvObl sig pol ρ) :
    ∀ (cs : List (SemEnv ρ fobl.obl.paramΓ)),
      (∃ γ, fobl.findWitness? cs = some γ) ↔ ∃ γ ∈ cs, fobl.checkWitness γ = true
  | [] => by
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro ⟨_, h, _⟩; cases h
  | c :: cs => by
      dsimp [FixedEnvObl.findWitness?]
      cases hc : fobl.checkWitness c with
      | true =>
          simp only [↓reduceIte]
          exact ⟨fun _ => ⟨c, List.mem_cons_self .., hc⟩, fun _ => ⟨c, rfl⟩⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [findWitness?_isSome_iff fobl cs]
          constructor
          · rintro ⟨γ, hmem, hchk⟩; exact ⟨γ, List.mem_cons_of_mem c hmem, hchk⟩
          · rintro ⟨γ, hmem, hchk⟩
            rcases List.mem_cons.mp hmem with rfl | htl
            · rw [hc] at hchk; cases hchk
            · exact ⟨γ, htl, hchk⟩

/-- Genuine `Residual.Tool (FixedEnvObl.holds)` turning any untrusted parameter proposer into
    a theorem-backed concrete witness refutation pass (reusing `Residual.FixedEnvObl.findWitness?`
    and `Residual.FixedEnvObl.findWitness?_sound`). Returns `.refuted` iff some proposed witness
    passes `checkFixedWitness`, and `.exact [fobl]` otherwise. -/
def projectWitnessTool (p : VerifiedProject)
    (propose : (fobl : FixedEnvObl tsPrimSig p.pol (fun _ => Unit)) →
      List (SemEnv (fun _ => Unit) fobl.obl.paramΓ)) :
    Tool (FixedEnvObl.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit)) where
  run fobl :=
    match fobl.findWitness? (propose fobl) with
    | some _ => .refuted
    | none   => .exact [fobl]
  sound_exact fobl Δ h := by
    cases hf : fobl.findWitness? (propose fobl) with
    | some _ => simp [hf] at h
    | none =>
        simp only [hf, Verdict.exact.injEq] at h
        subst h
        exact ⟨fun hΔ => hΔ fobl (List.mem_cons_self ..),
               fun ha x hx => by have : x = fobl := List.mem_singleton.mp hx; simpa [this] using ha⟩
  sound_approx fobl _ h := by
    cases hf : fobl.findWitness? (propose fobl) <;> simp [hf] at h
  sound_refute fobl h := by
    cases hf : fobl.findWitness? (propose fobl) with
    | none => simp [hf] at h
    | some γ => exact (fobl.findWitness?_sound (propose fobl) γ hf).2

theorem projectWitnessTool_isExact (p : VerifiedProject)
    (propose : (fobl : FixedEnvObl tsPrimSig p.pol (fun _ => Unit)) →
      List (SemEnv (fun _ => Unit) fobl.obl.paramΓ)) :
    (projectWitnessTool p propose).IsExact := by
  intro fobl Δ h
  dsimp [projectWitnessTool] at h
  cases hf : fobl.findWitness? (propose fobl) <;> simp [hf] at h

/-- `projectWitnessTool` returns `.refuted` iff some proposed witness passes `checkFixedWitness`. -/
theorem projectWitnessTool_refuted_iff (p : VerifiedProject)
    (propose : (fobl : FixedEnvObl tsPrimSig p.pol (fun _ => Unit)) →
      List (SemEnv (fun _ => Unit) fobl.obl.paramΓ))
    (fobl : FixedEnvObl tsPrimSig p.pol (fun _ => Unit)) :
    (projectWitnessTool p propose).run fobl = .refuted ↔
      ∃ γ ∈ propose fobl, checkFixedWitness p fobl γ = true := by
  dsimp [projectWitnessTool, checkFixedWitness]
  rw [← findWitness?_isSome_iff fobl (propose fobl)]
  cases fobl.findWitness? (propose fobl) with
  | none =>
      constructor
      · intro hr; cases hr
      · rintro ⟨_, hs⟩; cases hs
  | some γ =>
      exact ⟨fun _ => ⟨γ, rfl⟩, fun _ => rfl⟩

theorem projectWitnessTool_sound_refute (p : VerifiedProject)
    (propose : (fobl : FixedEnvObl tsPrimSig p.pol (fun _ => Unit)) →
      List (SemEnv (fun _ => Unit) fobl.obl.paramΓ))
    (fobl : FixedEnvObl tsPrimSig p.pol (fun _ => Unit))
    (h : (projectWitnessTool p propose).run fobl = .refuted) :
    ¬ fobl.holds :=
  (projectWitnessTool p propose).sound_refute fobl h

end SoundTs
