import Residual.Algebra.Tool
import SoundTs.Model.Cert

/-!
  SoundTs/Verify/Discharge.lean
  ==============================
  Layer 2 trusted exact `[P]` finite-domain & syntactic discharger over `VerifiedProject`
  obligations (imports ONLY `Residual.Algebra.Tool` and `SoundTs.Model.Cert` — ZERO `Frontend`,
  `Ts`, `Cli`, `Lean`, or `Std`):
  - `tsBaseEnum?` / `tsBaseEnum?_complete`: complete finite-domain enumerator for `tsPrimSig`
    base types (`unit ↦ some [()]`, `str | big ↦ none`).
  - `dischargeTool`: exact `[P]` `Residual.Tool` wrapping `Residual.fixedFiniteDischargeTool`
    (subsuming syntactic `.litBool true`, 0-arg, and finite-domain exhaustive checks while
    refusing to launder vacuous obligations into `[P]`).
  - `DischargeOutcome` (`proved | refuted witness | vacuous | unknown`), `dischargeEnsures`
    (`ensures`: vacuity stays `.vacuous` `[E]`), and `dischargeCall` (`callRequires`:
    unreachable/dead-code call sites discharge to `.proved` `[P]`) with exact soundness proofs.

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Complete Finite-Domain Base Enumerator & Exact `[P]` Tool (`dischargeTool`) -/

/-- Finite-domain enumerator for `tsPrimSig` base types (`unit` is singleton `[()]`;
    `str` and `big` are infinite and return `none`). -/
def tsBaseEnum? : (b : TsBase) → Option (List (tsPrimSig.Sem b))
  | .unit => some [()]
  | .str  => none
  | .big  => none

/-- Completeness of `tsBaseEnum?`: every semantic value of an enumerated base type appears in the list. -/
theorem tsBaseEnum?_complete :
    ∀ (b : TsBase) (xs : List (tsPrimSig.Sem b)),
      tsBaseEnum? b = some xs → ∀ (v : tsPrimSig.Sem b), v ∈ xs
  | .unit, xs, h, () => by
      dsimp [tsBaseEnum?] at h
      cases Option.some.inj h
      exact List.mem_cons_self ..
  | .str, _, h, _ => by cases h
  | .big, _, h, _ => by cases h

/-- Exhaustive state-space enumeration cap for finite-domain `[P]` discharge. -/
def finiteDomainCap : Nat := 64

/-- Exact `[P]` vacuity-guarded finite-domain discharge tool for `FixedEnvObl`s in a
    `VerifiedProject`, wrapping `Residual.fixedFiniteDischargeTool`. -/
def dischargeTool (p : VerifiedProject) :
    Tool (FixedEnvObl.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit)) :=
  fixedFiniteDischargeTool (sig := tsPrimSig) (pol := p.pol) (fun _ => Unit)
    tsBaseEnum? finiteDomainCap tsBaseEnum?_complete

/-- `dischargeTool` never over-approximates (always returns `.exact Δ` or `.refuted`). -/
theorem dischargeTool_isExact (p : VerifiedProject) :
    (dischargeTool p).IsExact :=
  fixedFiniteDischargeTool_isExact (sig := tsPrimSig) (pol := p.pol) (fun _ => Unit)
    tsBaseEnum? finiteDomainCap tsBaseEnum?_complete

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

/-! ## 2. Unified Vacuity-Guarded `[P]` Discharge (`DischargeOutcome`, `dischargeEnsures`, `dischargeCall`) -/

/-- Outcome of exact `[P]` syntactic + finite-domain checking over parameter context `paramΓ`:
    - `proved`: obligation holds universally (syntactic `.litBool true` or non-vacuous exhaustive finite domain);
    - `refuted witness`: concrete input `witness` reaches and falsifies the obligation (`[P]`);
    - `vacuous`: finite parameter domain exhaustively checked with zero reaching inputs (`[E]`, never `[P]`);
    - `unknown`: infinite, over-cap, or unresolved obligation (hand off to witness search / PBT). -/
inductive DischargeOutcome (paramΓ : List (RTy tsPrimSig)) where
  | proved
  | refuted (witness : SemEnv (fun _ => Unit) paramΓ)
  | vacuous
  | unknown

private def dischargeWithEval {pol : BoundaryPolicy} {m : Mod} {paramΓ gateΓ : List (RTy tsPrimSig)}
    (check : Term tsPrimSig pol m gateΓ .bool)
    (eval : SemEnv (fun _ => Unit) paramΓ → Option Bool) : DischargeOutcome paramΓ :=
  if check.isLitTrue then
    .proved
  else
    match checkFiniteDomain tsBaseEnum? finiteDomainCap eval with
    | .proved    => .proved
    | .refuted w => .refuted w
    | .vacuous   => .vacuous
    | .notFinite => .unknown

private theorem dischargeWithEval_proved {pol : BoundaryPolicy} {m : Mod}
    {paramΓ gateΓ : List (RTy tsPrimSig)}
    {check : Term tsPrimSig pol m gateΓ .bool}
    {eval : SemEnv (fun _ => Unit) paramΓ → Option Bool}
    (hLit : check.isLitTrue = true → EvalHolds eval)
    (h : dischargeWithEval check eval = .proved) :
    EvalHolds eval := by
  dsimp [dischargeWithEval] at h
  cases hl : check.isLitTrue with
  | true  => exact hLit hl
  | false =>
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : checkFiniteDomain tsBaseEnum? finiteDomainCap eval with
      | proved    => exact (checkFiniteDomain_proved tsBaseEnum?_complete hc).1
      | refuted _ => rw [hc] at h; cases h
      | vacuous   => rw [hc] at h; cases h
      | notFinite => rw [hc] at h; cases h

private theorem dischargeWithEval_refuted {pol : BoundaryPolicy} {m : Mod}
    {paramΓ gateΓ : List (RTy tsPrimSig)}
    {check : Term tsPrimSig pol m gateΓ .bool}
    {eval : SemEnv (fun _ => Unit) paramΓ → Option Bool}
    {w : SemEnv (fun _ => Unit) paramΓ}
    (h : dischargeWithEval check eval = .refuted w) :
    eval w = some false ∧ ¬ EvalHolds eval := by
  dsimp [dischargeWithEval] at h
  cases hl : check.isLitTrue with
  | true  => simp [hl] at h
  | false =>
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : checkFiniteDomain tsBaseEnum? finiteDomainCap eval with
      | proved    => rw [hc] at h; cases h
      | refuted w0 =>
          rw [hc] at h
          cases DischargeOutcome.refuted.inj h
          exact checkFiniteDomain_refuted hc
      | vacuous   => rw [hc] at h; cases h
      | notFinite => rw [hc] at h; cases h

private theorem dischargeWithEval_vacuous {pol : BoundaryPolicy} {m : Mod}
    {paramΓ gateΓ : List (RTy tsPrimSig)}
    {check : Term tsPrimSig pol m gateΓ .bool}
    {eval : SemEnv (fun _ => Unit) paramΓ → Option Bool}
    (h : dischargeWithEval check eval = .vacuous) :
    ∀ γ : SemEnv (fun _ => Unit) paramΓ, eval γ = none := by
  dsimp [dischargeWithEval] at h
  cases hl : check.isLitTrue with
  | true  => simp [hl] at h
  | false =>
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : checkFiniteDomain tsBaseEnum? finiteDomainCap eval with
      | proved    => rw [hc] at h; cases h
      | refuted _ => rw [hc] at h; cases h
      | vacuous   => exact checkFiniteDomain_vacuous tsBaseEnum?_complete hc
      | notFinite => rw [hc] at h; cases h

private theorem eq_rec_cancel {α : Sort u} {P : α → Sort v} {a b : α} (h : a = b) (x : P a) :
    h.symm ▸ (h ▸ x) = x := by
  cases h; rfl

/-- Computable exact `[P]` discharger for a project-linked `ensures` `ModObl` in module `i`. -/
def dischargeEnsures (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys) :
    DischargeOutcome (mobl.paramTys.map DataTy.toRTy) :=
  let fobl := mobl.toFixedEnvObl (p.evalDepEnv i)
  match dischargeWithEval fobl.obl.check (evalFixedObl fobl) with
  | .proved    => .proved
  | .refuted w => .refuted (mobl.hParamΓ ▸ w)
  | .vacuous   => .vacuous
  | .unknown   => .unknown

theorem dischargeEnsures_proved (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (h : dischargeEnsures p i mobl = .proved) :
    mobl.obl.holdsAt (fun _ => Unit) (p.evalDepEnv i) := by
  let fobl := mobl.toFixedEnvObl (p.evalDepEnv i)
  have hCore : dischargeWithEval fobl.obl.check (evalFixedObl fobl) = .proved := by
    dsimp [dischargeEnsures] at h
    cases hc : dischargeWithEval fobl.obl.check (evalFixedObl fobl) with
    | proved => rfl
    | refuted _ | vacuous | unknown => rw [hc] at h; cases h
  exact (FixedEnvObl.holds_iff_eval fobl).mpr
    (dischargeWithEval_proved
      (fun hl => (FixedEnvObl.holds_iff_eval fobl).mp
        (fun _ δ _ => fobl.obl.check.denote_of_isLitTrue hl δ))
      hCore)

theorem dischargeEnsures_refuted (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    {w : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)}
    (h : dischargeEnsures p i mobl = .refuted w) :
    evalFixedObl (mobl.toFixedEnvObl (p.evalDepEnv i)) (mobl.hParamΓ.symm ▸ w) = some false ∧
    ¬ mobl.obl.holdsAt (fun _ => Unit) (p.evalDepEnv i) := by
  let fobl := mobl.toFixedEnvObl (p.evalDepEnv i)
  dsimp [dischargeEnsures] at h
  cases hc : dischargeWithEval fobl.obl.check (evalFixedObl fobl) with
  | proved | vacuous | unknown => rw [hc] at h; cases h
  | refuted w0 =>
      rw [hc] at h
      have hw : mobl.hParamΓ ▸ w0 = w := DischargeOutcome.refuted.inj h
      subst hw
      rcases dischargeWithEval_refuted hc with ⟨hFalse, hNotEval⟩
      refine ⟨?_, fun hHolds => hNotEval ((FixedEnvObl.holds_iff_eval fobl).mp hHolds)⟩
      rw [eq_rec_cancel mobl.hParamΓ w0]
      exact hFalse

theorem dischargeEnsures_vacuous (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (h : dischargeEnsures p i mobl = .vacuous) :
    ∀ γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy),
      evalFixedObl (mobl.toFixedEnvObl (p.evalDepEnv i)) (mobl.hParamΓ.symm ▸ γ) = none := by
  let fobl := mobl.toFixedEnvObl (p.evalDepEnv i)
  have hCore : dischargeWithEval fobl.obl.check (evalFixedObl fobl) = .vacuous := by
    dsimp [dischargeEnsures] at h
    cases hc : dischargeWithEval fobl.obl.check (evalFixedObl fobl) with
    | vacuous => rfl
    | proved | refuted _ | unknown => rw [hc] at h; cases h
  exact fun γ => dischargeWithEval_vacuous hCore (mobl.hParamΓ.symm ▸ γ)

/-- Computable exact `[P]` discharger for a project-linked unified `CallObl` (`callRequires`,
    covering both same-module and cross-module calls) in module `i`.
    Unlike `ensures` (where zero reaching inputs indicates a vacuous function `requires`),
    a `callRequires` site that is statically unreachable (`cobl.path.isStaticallyUnreachable`)
    or exhaustively unreachable over its finite parameter domain (`checkFiniteDomain = .vacuous`)
    is dead code that can never violate the callee precondition, proving `p.callOblHolds i cobl`
    directly at `[P]`. -/
def dischargeCall (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    DischargeOutcome (cobl.paramTys.map DataTy.toRTy) :=
  match p.resolveCalleeDepEnv? i cobl with
  | none => .unknown
  | some calleeDepEnv =>
      if cobl.path.isStaticallyUnreachable then
        .proved
      else
        match dischargeWithEval cobl.calleeReq (cobl.evalAt (p.evalDepEnv i) calleeDepEnv) with
        | .proved    => .proved
        | .vacuous   => .proved
        | .refuted w => .refuted w
        | .unknown   => .unknown

theorem dischargeCall_proved (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (h : dischargeCall p i cobl = .proved) :
    p.callOblHolds i cobl := by
  dsimp [dischargeCall] at h
  cases hRes : p.resolveCalleeDepEnv? i cobl with
  | none => rw [hRes] at h; cases h
  | some calleeDepEnv =>
      rw [hRes] at h
      cases hUnreach : cobl.path.isStaticallyUnreachable with
      | true =>
          refine (p.callOblHolds_of_resolve i cobl hRes).mpr (fun γ => ?_)
          dsimp [CallObl.evalAt]
          rw [PathFrame.evalPath_eq_none_of_unreachable cobl.path
            (appendEnv γ (p.evalDepEnv i)) hUnreach]
          trivial
      | false =>
          simp only [hUnreach, Bool.false_eq_true, ↓reduceIte] at h
          cases hc : dischargeWithEval cobl.calleeReq (cobl.evalAt (p.evalDepEnv i) calleeDepEnv) with
          | proved =>
              exact (p.callOblHolds_of_resolve i cobl hRes).mpr
                (dischargeWithEval_proved
                  (fun hl => (cobl.holdsAt_iff_eval (p.evalDepEnv i) calleeDepEnv).mp
                    (fun _ _ _ => cobl.calleeReq.denote_of_isLitTrue hl _))
                  hc)
          | vacuous =>
              refine (p.callOblHolds_of_resolve i cobl hRes).mpr (fun γ => ?_)
              rw [dischargeWithEval_vacuous hc γ]
              trivial
          | refuted _ | unknown =>
              rw [hc] at h; cases h

theorem dischargeCall_refuted (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    {w : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy)}
    (h : dischargeCall p i cobl = .refuted w) :
    p.callOblEval i cobl w = some false ∧ ¬ p.callOblHolds i cobl := by
  dsimp [dischargeCall] at h
  cases hRes : p.resolveCalleeDepEnv? i cobl with
  | none => rw [hRes] at h; cases h
  | some calleeDepEnv =>
      rw [hRes] at h
      cases hUnreach : cobl.path.isStaticallyUnreachable with
      | true => simp [hUnreach] at h
      | false =>
          simp only [hUnreach, Bool.false_eq_true, ↓reduceIte] at h
          cases hc : dischargeWithEval cobl.calleeReq (cobl.evalAt (p.evalDepEnv i) calleeDepEnv) with
          | proved | vacuous | unknown => rw [hc] at h; cases h
          | refuted w0 =>
              rw [hc] at h
              cases DischargeOutcome.refuted.inj h
              rcases dischargeWithEval_refuted hc with ⟨hFalse, hNotEval⟩
              refine ⟨?_, fun hHolds => hNotEval ((p.callOblHolds_of_resolve i cobl hRes).mp hHolds)⟩
              dsimp [VerifiedProject.callOblEval]
              rw [hRes]
              exact hFalse

theorem dischargeCall_ne_vacuous (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    dischargeCall p i cobl ≠ .vacuous := by
  intro h
  dsimp [dischargeCall] at h
  cases hRes : p.resolveCalleeDepEnv? i cobl with
  | none => rw [hRes] at h; cases h
  | some calleeDepEnv =>
      rw [hRes] at h
      cases hUnreach : cobl.path.isStaticallyUnreachable with
      | true => simp [hUnreach] at h
      | false =>
          simp only [hUnreach, Bool.false_eq_true, ↓reduceIte] at h
          cases hc : dischargeWithEval cobl.calleeReq (cobl.evalAt (p.evalDepEnv i) calleeDepEnv) <;>
            rw [hc] at h <;> cases h

end SoundTs
