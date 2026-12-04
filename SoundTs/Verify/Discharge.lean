import Residual.Algebra.Tool
import SoundTs.Model.Cert

/-!
  SoundTs/Verify/Discharge.lean
  ==============================
  Layer 2 trusted exact discharger over `VerifiedProject` linked contract obligations
  (imports ONLY `Residual.Algebra.Tool` and `SoundTs.Model.Cert` — ZERO `Frontend`, `Ts`,
  `Cli`, `Lean`, or `Std`):
  - `dischargeTool`: exact `[P]` `Residual.Tool` wrapping `Residual.fixedTrivialDischargeTool`
    (discharges syntactic `.litBool true` checks, statically unreachable paths, and closed
    obligations; refutes open obligations only with a verified default witness).
  - `dischargeTool_isExact`, `dischargeTool_sound_discharged`, `dischargeTool_sound_refuted`,
    `dischargeTool_apply_contracts_cert`, and `dischargeTool_all_discharged_contracts_hold`.
  - `dischargeCrossCall`, `dischargeCrossCall_sound_true`, `dischargeCrossCall_sound_false`:
    exact `[P]` discharger/refuter for trivial, statically unreachable, and closed 0-arg
    `CrossCallObl`s.

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-- Exact `[P]` trivial discharge tool for `FixedEnvObl`s in a `VerifiedProject`,
    wrapping `Residual.fixedTrivialDischargeTool`. -/
def dischargeTool (p : VerifiedProject) :
    Tool (FixedEnvObl.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit)) :=
  fixedTrivialDischargeTool (sig := tsPrimSig) (pol := p.pol) (fun _ => Unit)

/-- `dischargeTool` never over-approximates (always returns `.exact Δ` or `.refuted`). -/
theorem dischargeTool_isExact (p : VerifiedProject) :
    (dischargeTool p).IsExact :=
  fixedTrivialDischargeTool_isExact (sig := tsPrimSig) (pol := p.pol) (fun _ => Unit)

/-- Soundness of `[P]` discharge: returning `.exact []` proves `f.holds`. -/
theorem dischargeTool_sound_discharged (p : VerifiedProject)
    (f : FixedEnvObl tsPrimSig p.pol (fun _ => Unit))
    (h : (dischargeTool p).run f = .exact []) :
    f.holds :=
  ((dischargeTool p).sound_exact f [] h).mp (fun _ hm => by cases hm)

/-- Soundness of `[P]` refutation: returning `.refuted` proves `¬ f.holds`. -/
theorem dischargeTool_sound_refuted (p : VerifiedProject)
    (f : FixedEnvObl tsPrimSig p.pol (fun _ => Unit))
    (h : (dischargeTool p).run f = .refuted) :
    ¬ f.holds :=
  (dischargeTool p).sound_refute f h

/-- Running `dischargeTool` over `p.localFixedObls root` reduces the residual checklist while
    preserving the end-to-end export-contract certificate for `root`. -/
theorem dischargeTool_apply_contracts_cert (p : VerifiedProject) (root : Fin p.numMods)
    {res : List (FixedEnvObl tsPrimSig p.pol (fun _ => Unit))}
    (hRun : (runAll (dischargeTool p).run (p.localFixedObls root)).residual? = some res) :
    Cert (FixedEnvObl.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit))
         res
         ((p.dag.impl root).contracts.allExportContractsHold (p.evalDepEnv root) (p.eval root)) :=
  (dischargeTool p).applyCert (verifiedProject_contracts_cert p root) hRun

/-- When `dischargeTool` discharges every local obligation of `root` (`runAll ... = .exact []`),
    all export contracts of `root` hold unconditionally at `[P]`. -/
theorem dischargeTool_all_discharged_contracts_hold (p : VerifiedProject) (root : Fin p.numMods)
    (hRun : runAll (dischargeTool p).run (p.localFixedObls root) = .exact []) :
    (p.dag.impl root).contracts.allExportContractsHold (p.evalDepEnv root) (p.eval root) :=
  (dischargeTool_apply_contracts_cert p root (res := []) (by simp [hRun, Verdict.residual?])).sound
    (fun _ h => by cases h)

/-! ## 2. Exact `[P]` Discharger for Cross-Module `CrossCallObl` -/

private def dischargeCrossCallCore {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CrossCallObl pol callerImpTys)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys) : Option Bool :=
  if cobl.calleeReq.isLitTrue || cobl.path.isStaticallyUnreachable then
    some true
  else
    match cobl, calleeDepEnv with
    | .mk _ _ _ [] _ path _ _ _ calleeParams _ argsTerm calleeReq, cDep =>
        match evalPath (ρ := fun _ => Unit) path callerDepEnv with
        | none => some true
        | some δ =>
            some (denote (ρ := fun _ => Unit) calleeReq
              (appendEnv (tupleToEnv calleeParams (denote (ρ := fun _ => Unit) argsTerm δ)) cDep))
    | .mk _ _ _ (_ :: _) _ _ _ _ _ _ _ _ _, _ => none

private theorem dischargeCrossCallCore_true {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CrossCallObl pol callerImpTys)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys)
    (h : dischargeCrossCallCore cobl callerDepEnv calleeDepEnv = some true) :
    cobl.holdsAt callerDepEnv calleeDepEnv := by
  dsimp [dischargeCrossCallCore] at h
  cases ht : (cobl.calleeReq.isLitTrue || cobl.path.isStaticallyUnreachable) with
  | true =>
      intro γ δ hp
      rcases (Bool.or_eq_true _ _).mp ht with hLit | hU
      · exact cobl.calleeReq.denote_of_isLitTrue hLit _
      · rw [PathFrame.evalPath_eq_none_of_unreachable cobl.path (appendEnv γ callerDepEnv) hU] at hp
        cases hp
  | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      cases cobl with
      | mk callerMod fnName paramNames paramTys gateΓ path calleeMod calleeModIdx calleeName
          calleeParams calleeImpTys argsTerm calleeReq =>
        cases paramTys with
        | cons _ _ => cases h
        | nil =>
            cases hp : evalPath (ρ := fun _ => Unit) path callerDepEnv with
            | none =>
                intro γ δ hpe
                cases γ
                change evalPath (ρ := fun _ => Unit) path callerDepEnv = some δ at hpe
                rw [hp] at hpe; cases hpe
            | some δ =>
                simp only [hp, Option.some.injEq] at h
                intro γ δ' hpe
                cases γ
                change evalPath (ρ := fun _ => Unit) path callerDepEnv = some δ' at hpe
                rw [hp] at hpe
                cases Option.some.inj hpe
                exact h

private theorem dischargeCrossCallCore_false {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CrossCallObl pol callerImpTys)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys)
    (h : dischargeCrossCallCore cobl callerDepEnv calleeDepEnv = some false) :
    ¬ cobl.holdsAt callerDepEnv calleeDepEnv := by
  dsimp [dischargeCrossCallCore] at h
  cases ht : (cobl.calleeReq.isLitTrue || cobl.path.isStaticallyUnreachable) with
  | true => simp [ht] at h
  | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      cases cobl with
      | mk callerMod fnName paramNames paramTys gateΓ path calleeMod calleeModIdx calleeName
          calleeParams calleeImpTys argsTerm calleeReq =>
        cases paramTys with
        | cons _ _ => cases h
        | nil =>
            cases hp : evalPath (ρ := fun _ => Unit) path callerDepEnv with
            | none => simp [hp] at h
            | some δ =>
                simp only [hp, Option.some.injEq] at h
                intro hHolds
                have hc := hHolds () δ hp
                rw [h] at hc; cases hc

/-- Exact `[P]` discharger/refuter for project-linked `CrossCallObl`s:
    - returns `some true` only when `p.crossCallHolds i cobl` holds unconditionally;
    - returns `some false` only when `¬ p.crossCallHolds i cobl` (failed resolution or 0-arg counterexample);
    - returns `none` when residual (requiring witness search / PBT). -/
def dischargeCrossCall (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CrossCallObl p.pol (p.dag.impl i).impTys) : Option Bool :=
  match p.resolveCalleeDepEnv? cobl with
  | none => some false
  | some calleeDepEnv => dischargeCrossCallCore cobl (p.evalDepEnv i) calleeDepEnv

theorem dischargeCrossCall_sound_true (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CrossCallObl p.pol (p.dag.impl i).impTys)
    (h : dischargeCrossCall p i cobl = some true) :
    p.crossCallHolds i cobl := by
  dsimp [dischargeCrossCall] at h
  cases hRes : p.resolveCalleeDepEnv? cobl with
  | none => simp [hRes] at h
  | some calleeDepEnv =>
      rw [hRes] at h
      exact ⟨calleeDepEnv, hRes, dischargeCrossCallCore_true cobl (p.evalDepEnv i) calleeDepEnv h⟩

theorem dischargeCrossCall_sound_false (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CrossCallObl p.pol (p.dag.impl i).impTys)
    (h : dischargeCrossCall p i cobl = some false) :
    ¬ p.crossCallHolds i cobl := by
  intro ⟨calleeDepEnv, hRes, hHolds⟩
  dsimp [dischargeCrossCall] at h
  rw [hRes] at h
  exact dischargeCrossCallCore_false cobl (p.evalDepEnv i) calleeDepEnv h hHolds

end SoundTs
