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
  - `DischargeOutcome` (`proved | refuted witness | vacuous | unknown`), `dischargeTool`,
    `dischargeEnsures` (`ensures`: vacuity stays `.vacuous` `[E]`), and `dischargeCall`
    (`callRequires` & `refinement`: unreachable/dead-code sites discharge to `.proved` `[P]`)
    with exact soundness proofs over parameter-refined obligations.

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Complete Finite-Domain Base Enumerator & Core Evaluator Discharger -/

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

private theorem modObl_evalAt_of_isLitTrue {pol : BoundaryPolicy} {impTys : List (RTy tsPrimSig)}
    (mobl : ModObl pol impTys) (resolveEnv : PredEnvResolver)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (hl : mobl.obl.check.isLitTrue = true) :
    EvalHolds (mobl.evalAt resolveEnv depEnv) := by
  intro γ
  dsimp [ModObl.evalAt]
  cases mobl.paramRefs.allValidAt resolveEnv γ with
  | false => trivial
  | true =>
    simp only [↓reduceIte]
    cases evalPath (ρ := fun _ => Unit) mobl.obl.path (appendEnv (mobl.hParamΓ.symm ▸ γ) depEnv) with
    | none => trivial
    | some δ => exact mobl.obl.check.denote_of_isLitTrue hl δ

/-! ## 2. Exact `[P]` Tool (`dischargeTool`) over `LinkedModObl` -/

/-- Exact `[P]` vacuity-guarded finite-domain discharge tool for `LinkedModObl`s in a
    `VerifiedProject`, subsuming syntactic `.litBool true`, 0-arg, and finite-domain exhaustive
    checks while refusing to launder vacuous obligations into `[P]`. -/
def dischargeTool (p : VerifiedProject) :
    Tool (LinkedModObl.holds (pol := p.pol)) where
  run l :=
    match dischargeWithEval l.mobl.obl.check l.eval with
    | .proved    => .exact []
    | .refuted _ => .refuted
    | .vacuous   => .exact [l]
    | .unknown   => .exact [l]
  sound_exact l Δ h := by
    cases hd : dischargeWithEval l.mobl.obl.check l.eval with
    | proved =>
        simp only [hd, Verdict.exact.injEq] at h
        subst h
        exact ⟨fun _ => dischargeWithEval_proved
            (modObl_evalAt_of_isLitTrue l.mobl l.resolveEnv l.depEnv) hd,
          fun _ _ hm => by cases hm⟩
    | refuted _ => simp [hd] at h
    | vacuous =>
        simp only [hd, Verdict.exact.injEq] at h
        subst h
        exact ⟨fun hΔ => hΔ l (List.mem_cons_self ..),
          fun hl x hx => by have : x = l := List.mem_singleton.mp hx; simpa [this] using hl⟩
    | unknown =>
        simp only [hd, Verdict.exact.injEq] at h
        subst h
        exact ⟨fun hΔ => hΔ l (List.mem_cons_self ..),
          fun hl x hx => by have : x = l := List.mem_singleton.mp hx; simpa [this] using hl⟩
  sound_approx l _ h := by
    cases hd : dischargeWithEval l.mobl.obl.check l.eval <;> simp [hd] at h
  sound_refute l h := by
    cases hd : dischargeWithEval l.mobl.obl.check l.eval with
    | proved | vacuous | unknown => simp [hd] at h
    | refuted _ => exact (dischargeWithEval_refuted hd).2

/-- `dischargeTool` never over-approximates (always returns `.exact Δ` or `.refuted`). -/
theorem dischargeTool_isExact (p : VerifiedProject) :
    (dischargeTool p).IsExact := by
  intro l Δ h
  dsimp [dischargeTool] at h
  cases hd : dischargeWithEval l.mobl.obl.check l.eval <;> simp [hd] at h

/-- Soundness of `[P]` discharge: returning `.exact []` proves `l.holds`. -/
theorem dischargeTool_sound_discharged (p : VerifiedProject)
    (l : LinkedModObl p.pol)
    (h : (dischargeTool p).run l = .exact []) :
    l.holds :=
  ((dischargeTool p).sound_exact l [] h).mp (fun _ hm => by cases hm)

/-- Soundness of `[P]` refutation: returning `.refuted` proves `¬ l.holds`. -/
theorem dischargeTool_sound_refuted (p : VerifiedProject)
    (l : LinkedModObl p.pol)
    (h : (dischargeTool p).run l = .refuted) :
    ¬ l.holds :=
  (dischargeTool p).sound_refute l h

/-- Running `dischargeTool` over `p.localFixedObls root` reduces the residual checklist while
    preserving the end-to-end export-contract certificate for `root`. -/
theorem dischargeTool_apply_contracts_cert (p : VerifiedProject) (root : Fin p.numMods)
    {res : List (LinkedModObl p.pol)}
    (hRun : (runAll (dischargeTool p).run (p.localFixedObls root)).residual? = some res) :
    Cert (LinkedModObl.holds (pol := p.pol))
         res
         ((p.dag.impl root).contracts.allExportContractsHold
           (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root)) :=
  (dischargeTool p).applyCert (verifiedProject_contracts_cert p root) hRun

/-- When `dischargeTool` discharges every local obligation of `root` (`runAll ... = .exact []`),
    all export contracts of `root` hold unconditionally at `[P]`. -/
theorem dischargeTool_all_discharged_contracts_hold (p : VerifiedProject) (root : Fin p.numMods)
    (hRun : runAll (dischargeTool p).run (p.localFixedObls root) = .exact []) :
    (p.dag.impl root).contracts.allExportContractsHold
      (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root) :=
  (dischargeTool_apply_contracts_cert p root (res := []) (by simp [hRun, Verdict.residual?])).sound
    (fun _ h => by cases h)

/-! ## 3. Unified Vacuity-Guarded `[P]` Discharge (`dischargeEnsures`, `dischargeCall`) -/

/-- Computable exact `[P]` discharger for a project-linked `ensures` `ModObl` in module `i`. -/
def dischargeEnsures (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys) :
    DischargeOutcome (mobl.paramTys.map DataTy.toRTy) :=
  dischargeWithEval mobl.obl.check (mobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i))

theorem dischargeEnsures_proved (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (h : dischargeEnsures p i mobl = .proved) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) :=
  dischargeWithEval_proved
    (modObl_evalAt_of_isLitTrue mobl (p.resolvePredEnv i) (p.evalDepEnv i)) h

theorem dischargeEnsures_refuted (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    {w : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)}
    (h : dischargeEnsures p i mobl = .refuted w) :
    mobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) w = some false ∧
    ¬ mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) :=
  dischargeWithEval_refuted h

theorem dischargeEnsures_vacuous (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (h : dischargeEnsures p i mobl = .vacuous) :
    ∀ γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy),
      mobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) γ = none :=
  dischargeWithEval_vacuous h

/-- Computable exact `[P]` discharger for a project-linked unified `CallObl` (`callRequires`
    and `refinement`, covering both same-module and cross-module sites) in module `i`.
    A call/refinement site that is statically unreachable (`cobl.path.isStaticallyUnreachable`)
    or exhaustively unreachable over its finite parameter domain (`checkFiniteDomain = .vacuous`)
    is dead code that can never violate the obligation, proving `p.callOblHolds i cobl` at `[P]`. -/
def dischargeCall (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    DischargeOutcome (cobl.paramTys.map DataTy.toRTy) :=
  match p.resolveCalleeDepEnv? i cobl with
  | none => .unknown
  | some calleeDepEnv =>
      if cobl.path.isStaticallyUnreachable then
        .proved
      else
        match dischargeWithEval cobl.calleeReq
            (cobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv) with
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
          cases cobl.paramRefs.allValidAt (p.resolvePredEnv i) γ with
          | false => trivial
          | true =>
              simp only [↓reduceIte]
              rw [PathFrame.evalPath_eq_none_of_unreachable cobl.path
                (appendEnv γ (p.evalDepEnv i)) hUnreach]
              trivial
      | false =>
          simp only [hUnreach, Bool.false_eq_true, ↓reduceIte] at h
          cases hc : dischargeWithEval cobl.calleeReq
              (cobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv) with
          | proved =>
              exact (p.callOblHolds_of_resolve i cobl hRes).mpr
                (dischargeWithEval_proved
                  (fun hl => (cobl.holdsAt_iff_eval (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv).mp
                    (fun _ _ _ _ => cobl.calleeReq.denote_of_isLitTrue hl _))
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
          cases hc : dischargeWithEval cobl.calleeReq
              (cobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv) with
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
          cases hc : dischargeWithEval cobl.calleeReq
              (cobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv) <;>
            rw [hc] at h <;> cases h

end SoundTs
