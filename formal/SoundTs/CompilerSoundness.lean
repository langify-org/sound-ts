import SoundTs.Parametricity
import SoundTs.IntervalSoundness
import SoundTs.Effect
import SoundTs.EquivMutant
import SoundTs.FiniteExhaustive

/-!
# SoundTs.CompilerSoundness

Layer 2: Top-level composition theorem (`soundts_compiler_soundness`), zero-assumption
specialization (`soundts_pure_type_closed_zero_T`), and `TrustAxioms` (`sound-ts axioms`).

Minimal 4-obligation architecture (ZERO custom axioms, ZERO `sorry`):
1. `PureExport` (`tsc` or Pillar 2 `inferInterval`) → Pillar 1 & Pillar 2 (0 `[T]`, 0 `[E]`)
2. `SpecObligation` (`.finite` → Pillar 5, 0 `[T]`; `.tested` → Pillar 4 + scoped `[T]`)
3. `EffectExport` → Pillar 3 (`effect_structured_concurrency`)
4. `ExternalDriverDecl` → scoped `[E]` (`AtomicExternalDriversValid`)
-/

namespace SoundTs

/-! ### Minimal Atomic Hypotheses (Plain `Prop` Definitions — NEVER Global `axiom`s!) -/

/-- Oracle modeling `tsc --strict` + Mini-TS subset checker on a module expression. -/
abbrev TscOracle := ModuleId → TyCtx → Expr → Ty → Bool

/-- Atomic hypothesis P (type-checker bridge). -/
def TscConformsToMiniTS (tsc : TscOracle) : Prop :=
  ∀ (curMod : ModuleId) (Γ : TyCtx) (e : Expr) (τ : Ty),
    tsc curMod Γ e τ = true → HasType curMod 0 Γ e τ

/-- Observable semantic equivalence of two single-argument pure expressions on domain `τ`. -/
def ObsEquiv1 (τ : Ty) (f₁ f₂ : Expr) : Prop :=
  ∀ x : Val, ValHasType x τ → ∃ v : Val, EvalTo [x] f₁ v ∧ EvalTo [x] f₂ v

/-- Single-site AST mutant generator for pure Mini-TS expressions. -/
def singleMutants : Expr → List Expr
  | .lit (.bool b) => [.boolLit (!b)]
  | .binOp op a b =>
      let opMut := match op with
        | .arith .add => .binOp (.arith .sub) a b
        | .arith .sub => .binOp (.arith .add) a b
        | .arith .mul => .binOp (.arith .add) a b
        | .cmp .lt    => .binOp (.cmp .le) a b
        | .cmp .le    => .binOp (.cmp .lt) a b
        | .cmp .eq    => .bNot (.binOp (.cmp .eq) a b)
        | .bool .and  => .binOp (.bool .or) a b
        | .bool .or   => .binOp (.bool .and) a b
      opMut ::
      (singleMutants a).map (fun a' => .binOp op a' b) ++
      (singleMutants b).map (fun b' => .binOp op a b')
  | .unOp .bNot (.binOp (.bool .and) a b) =>
      .bOr (.bNot a) (.bNot b) :: .bAnd a b ::
      (singleMutants a).map (fun a' => .bNot (.bAnd a' b)) ++
      (singleMutants b).map (fun b' => .bNot (.bAnd a b'))
  | .unOp .bNot (.binOp (.bool .or) a b) =>
      .bAnd (.bNot a) (.bNot b) :: .bOr a b ::
      (singleMutants a).map (fun a' => .bNot (.bOr a' b)) ++
      (singleMutants b).map (fun b' => .bNot (.bOr a b'))
  | .unOp .bNot (.unOp .bNot a) =>
      a :: (singleMutants a).map (fun a' => .bNot (.bNot a'))
  | .unOp op a =>
      a :: (singleMutants a).map (.unOp op)
  | .ite (.isEmpty xs) (.listNil τ) (.listMap fn xs') =>
      .listMap fn xs' :: .listNil τ ::
      (singleMutants fn).map (fun fn' => .ite (.isEmpty xs) (.listNil τ) (.listMap fn' xs'))
  | .ite (.isEmpty xs) init (.listFoldl step init' xs') =>
      .listFoldl step init' xs' :: init ::
      (singleMutants init).map (fun i' => .ite (.isEmpty xs) i' (.listFoldl step init' xs'))
  | .ite c t f =>
      t :: f ::
      (singleMutants c).map (fun c' => .ite c' t f) ++
      (singleMutants t).map (fun t' => .ite c t' f) ++
      (singleMutants f).map (fun f' => .ite c t f')
  | .letE e₁ e₂ =>
      (singleMutants e₁).map (fun e₁' => .letE e₁' e₂) ++
      (singleMutants e₂).map (fun e₂' => .letE e₁ e₂')
  | .pair e₁ e₂ =>
      (singleMutants e₁).map (fun e₁' => .pair e₁' e₂) ++
      (singleMutants e₂).map (fun e₂' => .pair e₁ e₂')
  | _ => []

/-- Per-obligation empirical testing hypothesis `[T]` (`TestingObligationAdequate`). -/
def TestingObligationAdequate
    (curMod : ModuleId) (τ outTy : Ty) (f : Expr) (P : Val → Bool) (S : List Val) : Prop :=
  HasType curMod 0 [τ] f outTy →
  (∀ x ∈ S, ∃ v, EvalTo [x] f v ∧ P v = true) →
  (∀ f' ∈ singleMutants f, ¬ ObsEquiv1 τ f f' →
    ∃ x ∈ S, ∃ v', EvalTo [x] f' v' ∧ P v' = false) →
  ∀ x : Val, ValHasType x τ → ∃ v, EvalTo [x] f v ∧ P v = true

/-- Anti-cheating theorem: for ANY finite type `τ`, `TestingObligationAdequate` holds
    unconditionally with ZERO assumptions via Pillar 5 (`enumFinite_complete`). -/
theorem testingObligation_holds_for_finite_without_assumption
    {curMod : ModuleId} {τ outTy : Ty} (w : FiniteTyWitness τ)
    {f : Expr} {P : Val → Bool} :
    TestingObligationAdequate curMod τ outTy f P (enumFinite w) :=
  fun _ hpass _ x hx => hpass x (enumFinite_complete w hx)

/-! ### 4 Orthogonal Program Obligations & `TrustAxioms` (`sound-ts axioms`) -/

/-- 1. Pure static export (covers plain functions, polymorphic free theorems, `IntRange`
    expressions certified by Pillar 2 `inferInterval`, and derived `.trySealE`). -/
structure PureExport where
  name         : String
  curMod       : ModuleId
  paramCtx     : TyCtx
  body         : Expr
  retTy        : Ty
  intervalCert : Option Interval := none

/-- Domain classification for a value-dependent specification obligation. -/
inductive DomainKind (argTy : Ty) where
  | finite (w : FiniteTyWitness argTy) : DomainKind argTy
  | tested (suite : List Val)          : DomainKind argTy

/-- 2. Value-dependent specification obligation (unifies finite laws [0 `h_T`],
    infinite laws `[T]`, and unchecked `.seal` builders `[T]`). -/
structure SpecObligation where
  name   : String
  curMod : ModuleId
  argTy  : Ty
  outTy  : Ty
  body   : Expr
  pred   : Val → Bool
  domain : DomainKind argTy

def SpecObligation.needsTesting (o : SpecObligation) : Bool :=
  match o.domain with
  | .tested _ => true
  | .finite _ => false

/-- 3. 5-primitive `Effect<Ok, Err>` workflow export (verified by Pillar 3). -/
structure EffectExport where
  name  : String
  okTy  : Ty
  errTy : Ty
  prog  : EffectProg

/-- 4. External raw JS driver declaration and per-driver contract (`[E]`). -/
structure ExternalDriverDecl where
  name : String
  spec : ExtOutcome → Prop

/-- A SoundTS program assembled across modules. -/
structure Program where
  pureExports     : List PureExport
  specObligations : List SpecObligation
  effectExports   : List EffectExport
  mutantWaivers   : List String

/-- The extracted `*.sig.ts` public trust signature for a SoundTS program. -/
structure Signature where
  externalDrivers : List ExternalDriverDecl

/-- Scoped per-obligation `[T]` hypothesis bundle, matching `testingAxioms` 1-to-1. -/
def ProgramTestingAdequate (prog : Program) : Prop :=
  ∀ o ∈ prog.specObligations, match o.domain with
    | .finite _     => True
    | .tested suite => TestingObligationAdequate o.curMod o.argTy o.outTy o.body o.pred suite

/-- Atomic hypothesis `[E]`: runtime world satisfies each declared `External` driver's contract. -/
def AtomicExternalDriversValid (world : ResponsiveAdversarialWorld) (sig : Signature) : Prop :=
  ∀ d ∈ sig.externalDrivers, ∀ arg : Val, d.spec (world.outcome d.name arg)

/-- Exact trust-assumption report corresponding to `sound-ts axioms`. -/
structure TrustAxioms where
  platform       : String := "Mini-TS + tsc --strict + Node.js (V8)"
  testingAxioms  : List String
  externalAxioms : List String
  mutantWaivers  : List String
  deriving Repr, DecidableEq

def computeTrustAxioms (prog : Program) (sig : Signature) : TrustAxioms :=
  { testingAxioms  := (prog.specObligations.filter (·.needsTesting)).map (·.name)
    externalAxioms := sig.externalDrivers.map (·.name)
    mutantWaivers  := prog.mutantWaivers }

/-! ### Static Check (`sound-ts check`) & Mutation/PBT Verification (`sound-ts verify`) -/

/-- Proof certificate that mutant `f'` of `f` was auto-skipped by Pillar 4 `isProvablyEquiv`
    inside a typed pure context `C` (using unified hole-indexed `HasTypeH` & `Expr.plug`). -/
def MutantAutoSkippedByLean (curMod : ModuleId) (τ outTy : Ty) (f f' : Expr) : Prop :=
  ∃ (k₀ : Nat) (Γ₀ : TyCtx) (τ₀ : Ty) (C sub₁ sub₂ : Expr),
    C.plug sub₁ = f ∧
    C.plug sub₂ = f' ∧
    HasTypeH curMod (some (k₀, Γ₀, τ₀)) 0 [τ] C outTy ∧
    HasType curMod k₀ Γ₀ sub₁ τ₀ ∧
    isProvablyEquiv sub₁ sub₂ = true

theorem mutantAutoSkipped_implies_obsEquiv1
    {curMod : ModuleId} {τ outTy : Ty} {f f' : Expr}
    (hobs  : IsObservableTy outTy)
    (hskip : MutantAutoSkippedByLean curMod τ outTy f f') :
    ObsEquiv1 τ f f' := by
  rcases hskip with ⟨_, _, _, C, sub₁, sub₂, h1, h2, hC, hsub₁, heq⟩
  have hctx := equiv_mutant_contextual_sound hsub₁ heq
  intro x hx
  rcases hctx.2 C hC hobs [x] ⟨hx, trivial⟩ with ⟨v, hv1, hv2⟩
  rw [h1] at hv1; rw [h2] at hv2
  exact ⟨v, hv1, hv2⟩

/-- Static external-driver scoping: every `.ext extId` in `EffectProg` must be declared in `allowed`. -/
inductive EffectUsesOnlyDeclaredExternals (allowed : List String) : EffectProg → Prop where
  | pure {out : FiberOutcome} : EffectUsesOnlyDeclaredExternals allowed (.pure out)
  | ext {extId : ExternalId} {arg : Val} {dec : Val → Option Val} {onErr : String → Val} :
      extId ∈ allowed → EffectUsesOnlyDeclaredExternals allowed (.ext extId arg dec onErr)
  | fold {eff : EffectProg} {onOk onErr : Val → EffectProg} :
      EffectUsesOnlyDeclaredExternals allowed eff →
      (∀ v, EffectUsesOnlyDeclaredExternals allowed (onOk v)) →
      (∀ e, EffectUsesOnlyDeclaredExternals allowed (onErr e)) →
      EffectUsesOnlyDeclaredExternals allowed (.fold eff onOk onErr)
  | all {effs : List EffectProg} :
      (∀ eff ∈ effs, EffectUsesOnlyDeclaredExternals allowed eff) →
      EffectUsesOnlyDeclaredExternals allowed (.all effs)
  | race {head : EffectProg} {tail : List EffectProg} :
      EffectUsesOnlyDeclaredExternals allowed head →
      (∀ eff ∈ tail, EffectUsesOnlyDeclaredExternals allowed eff) →
      EffectUsesOnlyDeclaredExternals allowed (.race head tail)
  | bracket {rid : ResourceId} {acq : EffectProg}
      {use : Val → EffectProg} {rel : Val → ExitCase → EffectProg} :
      EffectUsesOnlyDeclaredExternals allowed acq →
      (∀ r, EffectUsesOnlyDeclaredExternals allowed (use r)) →
      (∀ r ec, EffectUsesOnlyDeclaredExternals allowed (rel r ec)) →
      EffectUsesOnlyDeclaredExternals allowed (.bracket rid acq use rel)

/-- Runtime trace confinement: every `.extCalled id` event in `tr` must be in `allowed`. -/
def AllExternalCallsDeclared (allowed : List ExternalId) (tr : ExecTrace) : Prop :=
  ∀ id, TraceEvent.extCalled id ∈ tr → id ∈ allowed

private theorem allExtDeclared_nil {allowed} : AllExternalCallsDeclared allowed [] :=
  fun _ h => by cases h

private theorem allExtDeclared_append {allowed tr₁ tr₂}
    (h₁ : AllExternalCallsDeclared allowed tr₁) (h₂ : AllExternalCallsDeclared allowed tr₂) :
    AllExternalCallsDeclared allowed (tr₁ ++ tr₂) := by
  intro id hmem
  rcases List.mem_append.mp hmem with h | h
  · exact h₁ id h
  · exact h₂ id h

private theorem allExtDeclared_nonExt {allowed} {ev : TraceEvent}
    (hne : ∀ id, ev ≠ .extCalled id) : AllExternalCallsDeclared allowed [ev] := by
  intro id hmem
  rcases List.mem_singleton.mp hmem with rfl
  exact False.elim (hne id rfl)

/-- Fiber-level lifting of `EffectUsesOnlyDeclaredExternals`. -/
private inductive FiberUsesOnlyDeclaredExternals (allowed : List ExternalId) : Fiber → Prop where
  | done {out tr} :
      AllExternalCallsDeclared allowed tr →
      FiberUsesOnlyDeclaredExternals allowed (.done out tr)
  | withTrace {tr c} :
      AllExternalCallsDeclared allowed tr →
      FiberUsesOnlyDeclaredExternals allowed c →
      FiberUsesOnlyDeclaredExternals allowed (.withTrace tr c)
  | runningExt {extId arg dec onErr ticks aborted} :
      extId ∈ allowed →
      FiberUsesOnlyDeclaredExternals allowed (.runningExt extId arg dec onErr ticks aborted)
  | foldFrame {c onOk onErr cancelled} :
      FiberUsesOnlyDeclaredExternals allowed c →
      (∀ v, EffectUsesOnlyDeclaredExternals allowed (onOk v)) →
      (∀ e, EffectUsesOnlyDeclaredExternals allowed (onErr e)) →
      FiberUsesOnlyDeclaredExternals allowed (.foldFrame c onOk onErr cancelled)
  | allFrame {cs cancelled} :
      (∀ c ∈ cs, FiberUsesOnlyDeclaredExternals allowed c) →
      FiberUsesOnlyDeclaredExternals allowed (.allFrame cs cancelled)
  | raceFrame {w cs cancelled} :
      (∀ c ∈ cs, FiberUsesOnlyDeclaredExternals allowed c) →
      FiberUsesOnlyDeclaredExternals allowed (.raceFrame w cs cancelled)
  | acqFrame {rid c use rel cancelled} :
      FiberUsesOnlyDeclaredExternals allowed c →
      (∀ r, EffectUsesOnlyDeclaredExternals allowed (use r)) →
      (∀ r ec, EffectUsesOnlyDeclaredExternals allowed (rel r ec)) →
      FiberUsesOnlyDeclaredExternals allowed (.acqFrame rid c use rel cancelled)
  | useFrame {rid r c rel cancelled tr} :
      AllExternalCallsDeclared allowed tr →
      FiberUsesOnlyDeclaredExternals allowed c →
      (∀ r' ec, EffectUsesOnlyDeclaredExternals allowed (rel r' ec)) →
      FiberUsesOnlyDeclaredExternals allowed (.useFrame rid r c rel cancelled tr)
  | relFrame {rid ec useOut c outerCancelled tr} :
      AllExternalCallsDeclared allowed tr →
      FiberUsesOnlyDeclaredExternals allowed c →
      FiberUsesOnlyDeclaredExternals allowed (.relFrame rid ec useOut c outerCancelled tr)

private theorem initFibers_onlyDeclared (world : ResponsiveAdversarialWorld) {allowed : List ExternalId}
    {es : List EffectProg} (ih : ∀ e ∈ es, FiberUsesOnlyDeclaredExternals allowed (initFiber world e)) :
    ∀ c ∈ initFibers world es, FiberUsesOnlyDeclaredExternals allowed c := by
  induction es with
  | nil => intro c h; cases h
  | cons hd tl ihtl =>
      intro c h
      rcases List.mem_cons.mp h with rfl | htl
      · exact ih hd (by simp)
      · exact ihtl (fun x hx => ih x (by simp [hx])) c htl

private theorem initFiber_onlyDeclared (world : ResponsiveAdversarialWorld) {allowed : List ExternalId}
    {e : EffectProg} (h : EffectUsesOnlyDeclaredExternals allowed e) :
    FiberUsesOnlyDeclaredExternals allowed (initFiber world e) := by
  induction h with
  | pure => exact .done allExtDeclared_nil
  | ext hmem => exact .runningExt hmem
  | fold _ hOk hErr ih => exact .foldFrame ih hOk hErr
  | all _ ih => exact .allFrame (initFibers_onlyDeclared world ih)
  | race _ _ ihH ihT =>
      refine .raceFrame fun c hc => ?_
      rcases List.mem_cons.mp hc with rfl | htl
      · exact ihH
      · exact initFibers_onlyDeclared world ihT c htl
  | bracket _ hU hR ihA => exact .acqFrame ihA hU hR

private theorem cancelFibers_onlyDeclared (world : ResponsiveAdversarialWorld) {allowed : List ExternalId}
    {cs : List Fiber} (hcs : ∀ c ∈ cs, FiberUsesOnlyDeclaredExternals allowed c)
    (hc : ∀ c ∈ cs, FiberUsesOnlyDeclaredExternals allowed (cancelFiber world c)) :
    ∀ c ∈ cancelFibers world cs, FiberUsesOnlyDeclaredExternals allowed c := by
  induction cs with
  | nil => intro c h; cases h
  | cons hd tl ih =>
      intro c h
      rcases List.mem_cons.mp h with rfl | htl
      · exact hc hd (by simp)
      · exact ih (fun x hx => hcs x (by simp [hx])) (fun x hx => hc x (by simp [hx])) c htl

private theorem cancelFiber_onlyDeclared (world : ResponsiveAdversarialWorld) {allowed : List ExternalId}
    {f : Fiber} (h : FiberUsesOnlyDeclaredExternals allowed f) :
    FiberUsesOnlyDeclaredExternals allowed (cancelFiber world f) := by
  induction h with
  | done htr => exact .done htr
  | withTrace htr _ ih => exact .withTrace htr ih
  | runningExt hmem => dsimp only [cancelFiber]; split <;> exact .runningExt hmem
  | foldFrame _ hOk hErr ih => dsimp only [cancelFiber]; split; exact .foldFrame ‹_› hOk hErr; exact .foldFrame ih hOk hErr
  | allFrame hcs ih => dsimp only [cancelFiber]; split; exact .allFrame hcs; exact .allFrame (cancelFibers_onlyDeclared world hcs ih)
  | raceFrame hcs ih => dsimp only [cancelFiber]; split; exact .raceFrame hcs; exact .raceFrame (cancelFibers_onlyDeclared world hcs ih)
  | acqFrame _ hU hR ih => dsimp only [cancelFiber]; split; exact .acqFrame ‹_› hU hR; exact .acqFrame ih hU hR
  | useFrame htr _ hR ih => dsimp only [cancelFiber]; split; exact .useFrame htr ‹_› hR; exact .useFrame htr ih hR
  | relFrame htr _ _ => exact .relFrame htr ‹_›

private theorem stepNth_onlyDeclared (world : ResponsiveAdversarialWorld) {allowed : List ExternalId}
    {ch idx : Nat} {cs : List Fiber}
    (hcs : ∀ c ∈ cs, FiberUsesOnlyDeclaredExternals allowed c)
    (ih : ∀ c ∈ cs, ∀ n, FiberUsesOnlyDeclaredExternals allowed (stepFiber world n c)) :
    ∀ c ∈ stepNthActiveFiber world ch idx cs, FiberUsesOnlyDeclaredExternals allowed c := by
  induction cs generalizing idx with
  | nil => intro c h; cases h
  | cons hd tl ihtl =>
      intro c h
      dsimp only [stepNthActiveFiber] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | htl
        · exact hcs c (by simp)
        · exact ihtl (fun x hx => hcs x (by simp [hx])) (fun x hx => ih x (by simp [hx])) c htl
      · split at h
        · rcases List.mem_cons.mp h with rfl | htl
          · exact ih hd (by simp) ch
          · exact hcs c (by simp [htl])
        · rcases List.mem_cons.mp h with rfl | htl
          · exact hcs c (by simp)
          · exact ihtl (fun x hx => hcs x (by simp [hx])) (fun x hx => ih x (by simp [hx])) c htl

private theorem collectTraces_onlyDeclared {allowed : List ExternalId} {cs : List Fiber}
    (hcs : ∀ c ∈ cs, FiberUsesOnlyDeclaredExternals allowed c) :
    AllExternalCallsDeclared allowed (collectTraces cs) := by
  induction cs with
  | nil => exact allExtDeclared_nil
  | cons hd tl ih =>
      have htl := ih (fun c hc => hcs c (by simp [hc]))
      cases hd with
      | done out tr => cases hcs (.done out tr) (by simp) with | done htr => exact allExtDeclared_append htr htl
      | _ => exact htl

private theorem stepFiber_onlyDeclared (world : ResponsiveAdversarialWorld) {allowed : List ExternalId} :
    ∀ (choice : Nat) (f : Fiber),
      FiberUsesOnlyDeclaredExternals allowed f →
      FiberUsesOnlyDeclaredExternals allowed (stepFiber world choice f) := by
  intro choice f hf
  induction hf generalizing choice with
  | done htr => exact .done htr
  | @withTrace tr c htr hc ih =>
      cases c with
      | done _ _ => cases hc with | done htrC => exact .done (allExtDeclared_append htr htrC)
      | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
      | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
      | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ => exact .withTrace htr (ih choice)
  | @runningExt extId arg dec onErr ticks aborted hmem =>
      have hsing : AllExternalCallsDeclared allowed [.extCalled extId] := by
        intro id h; rcases List.mem_singleton.mp h with heq; cases heq; exact hmem
      cases ticks with
      | succ _ => exact .runningExt hmem
      | zero =>
          cases aborted with
          | true => exact .done hsing
          | false =>
              dsimp only [stepFiber]
              cases world.outcome extId arg with
              | hostileThrow _ => exact .done hsing
              | rawReturn raw => dsimp only; cases dec raw <;> exact .done hsing
  | @foldFrame c onOk onErr _ hc hOk hErr ih =>
      cases c with
      | done out _ =>
          cases hc with | done htr =>
            dsimp only [stepFiber]; split
            · exact .done htr
            · cases out with
              | ok v => exact .withTrace htr (initFiber_onlyDeclared world (hOk v))
              | err e => exact .withTrace htr (initFiber_onlyDeclared world (hErr e))
              | cancelled => exact .done htr
      | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
      | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
      | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ => exact .foldFrame (ih choice) hOk hErr
  | @allFrame cs _ hcs ih =>
      dsimp only [stepFiber]; split
      · exact .done (collectTraces_onlyDeclared hcs)
      · have hstep := stepNth_onlyDeclared world (ch := choice / countActive cs) (idx := choice % countActive cs) hcs ih
        split
        · exact .allFrame (cancelFibers_onlyDeclared world hstep (fun c hc => cancelFiber_onlyDeclared world (hstep c hc)))
        · exact .allFrame hstep
  | @raceFrame _ cs _ hcs ih =>
      have ite_prop : ∀ {P : Fiber → Prop} {c : Prop} [Decidable c] {a b : Fiber},
          P a → P b → P (if c then a else b) := fun ha hb => by split <;> assumption
      simp only [stepFiber]
      refine ite_prop (.done (collectTraces_onlyDeclared hcs)) ?_
      have hstep := stepNth_onlyDeclared world (ch := choice / countActive cs) (idx := choice % countActive cs) hcs ih
      exact ite_prop
        (.raceFrame (cancelFibers_onlyDeclared world hcs fun c hc => cancelFiber_onlyDeclared world (hcs c hc)))
        (ite_prop
          (.raceFrame (cancelFibers_onlyDeclared world hstep fun c hc => cancelFiber_onlyDeclared world (hstep c hc)))
          (.raceFrame hstep))
  | @acqFrame rid c _ _ _ hc hU hR ih =>
      cases c with
      | done out _ =>
          cases hc with | done htr =>
            cases out with
            | ok r =>
                have htr' := allExtDeclared_append htr (allExtDeclared_nonExt (ev := .acquireOk rid) (fun _ h => by cases h))
                dsimp only [stepFiber]; split
                · exact .relFrame htr' (initFiber_onlyDeclared world (hR r .cancelled))
                · exact .useFrame htr' (initFiber_onlyDeclared world (hU r)) hR
            | err _ => exact .done (allExtDeclared_append htr (allExtDeclared_nonExt (ev := .acquireErr rid) (fun _ h => by cases h)))
            | cancelled => exact .done (allExtDeclared_append htr (allExtDeclared_nonExt (ev := .acquireCancelled rid) (fun _ h => by cases h)))
      | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
      | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
      | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ => exact .acqFrame (ih choice) hU hR
  | @useFrame _ r c _ _ _ htr hc hR ih =>
      cases c with
      | done _ _ => cases hc with | done htrUse => exact .relFrame (allExtDeclared_append htr htrUse) (initFiber_onlyDeclared world (hR r _))
      | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
      | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
      | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ => exact .useFrame htr (ih choice) hR
  | @relFrame rid ec _ c _ _ htr hc ih =>
      cases c with
      | done _ _ =>
          cases hc with | done htrRel =>
            exact .done (allExtDeclared_append (allExtDeclared_append htr htrRel)
              (allExtDeclared_nonExt (ev := .releaseDone rid ec) (fun _ h => by cases h)))
      | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
      | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
      | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ => exact .relFrame htr (ih choice)

theorem effect_allExternalCallsDeclared
    {allowed : List ExternalId} {eff : EffectProg}
    (hdecl : EffectUsesOnlyDeclaredExternals allowed eff)
    (world : ResponsiveAdversarialWorld) (sched : Nat → Nat)
    {steps : Nat} {out : FiberOutcome} {tr : ExecTrace}
    (hrun : runSteps world sched 0 steps (initFiber world eff) = .done out tr) :
    AllExternalCallsDeclared allowed tr := by
  have hpres : ∀ n idx f,
      FiberUsesOnlyDeclaredExternals allowed f →
      FiberUsesOnlyDeclaredExternals allowed (runSteps world sched idx n f) := by
    intro n
    induction n with
    | zero => intro _ _ hf; exact hf
    | succ k ih =>
        intro idx f hf
        exact ih (idx + 1) _ (stepFiber_onlyDeclared world (sched idx) f hf)
  have hfin := hpres steps 0 (initFiber world eff) (initFiber_onlyDeclared world hdecl)
  rw [hrun] at hfin
  cases hfin with | done htr => exact htr

/-- `sound-ts check` static verification obligations. -/
structure SoundTsStaticCheck (tsc : TscOracle) (prog : Program) (sig : Signature) : Prop where
  pureChecked :
    ∀ p ∈ prog.pureExports, match p.intervalCert with
      | some iv => p.retTy = .intRange iv.lo iv.hi ∧ inferInterval p.paramCtx p.body = some iv
      | none    => tsc p.curMod p.paramCtx p.body p.retTy = true
  specChecked :
    ∀ o ∈ prog.specObligations,
      tsc o.curMod [o.argTy] o.body o.outTy = true ∧
      match o.domain with
      | .finite _ => True
      | .tested _ => IsObservableTy o.outTy
  effectChecked :
    ∀ e ∈ prog.effectExports,
      EffectWellFormed e.okTy e.errTy e.prog ∧
      EffectUsesOnlyDeclaredExternals (sig.externalDrivers.map (·.name)) e.prog

/-- Exhaustive verification for finite-domain obligations ONLY (ZERO `[T]`). -/
def SoundTsFiniteVerify (prog : Program) : Prop :=
  ∀ o ∈ prog.specObligations, match o.domain with
    | .finite w => ∀ x ∈ enumFinite w, ∃ v, EvalTo [x] o.body v ∧ o.pred v = true
    | .tested _ => True

/-- `sound-ts verify`: finite exhaustive check + PBT & Mutation strictly scoped to `.tested` (`[T]`). -/
structure SoundTsVerify (prog : Program) (_sig : Signature) : Prop where
  finiteVerified : SoundTsFiniteVerify prog
  testedVerified :
    ∀ o ∈ prog.specObligations, match o.domain with
      | .finite _ => True
      | .tested suite =>
          (∀ x ∈ suite, ∃ v, EvalTo [x] o.body v ∧ o.pred v = true) ∧
          (∀ f' ∈ singleMutants o.body,
            MutantAutoSkippedByLean o.curMod o.argTy o.outTy o.body f' ∨
            ∃ x ∈ suite, ∃ v', EvalTo [x] f' v' ∧ o.pred v' = false)

/-! ### Target Specification & Top-Level Master Theorems -/

structure ProgramSatisfiesSignature
    (world : ResponsiveAdversarialWorld) (prog : Program) (sig : Signature) : Prop where
  pureTyped :
    ∀ p ∈ prog.pureExports, HasType p.curMod 0 p.paramCtx p.body p.retTy
  pureSound :
    ∀ p ∈ prog.pureExports, ∀ ρ : ValEnv, EnvMatches ρ p.paramCtx →
      ∃ (fuel : Nat) (v : Val), eval fuel ρ p.body = .ok v ∧ ValHasType v p.retTy
  sealedUnforgeable :
    ∀ {extMod owner : ModuleId} {name : String} {inner : Ty} {Γ : TyCtx} {e : Expr} {ρ : ValEnv},
      extMod ≠ owner →
      HasType extMod 0 Γ e (.sealed owner name inner) →
      EnvMatchesVis (fun m => m ≠ owner) ρ Γ →
      False
  specObligationsHold :
    ∀ o ∈ prog.specObligations, ∀ x : Val, ValHasType x o.argTy →
      ∃ v : Val, EvalTo [x] o.body v ∧ o.pred v = true
  effectsStructuredSafe :
    ∀ e ∈ prog.effectExports, ∀ sched : Nat → Nat,
      ∃ (steps : Nat) (out : FiberOutcome) (tr : ExecTrace),
        runSteps world sched 0 steps (initFiber world e.prog) = .done out tr ∧
        ResultHasType out e.okTy e.errTy ∧
        AllSucceededAcquiresReleasedExactlyOnce tr ∧
        NoOrphanFibers (.done out tr) ∧
        AllExternalCallsDeclared (sig.externalDrivers.map (·.name)) tr
  externalDriversValid :
    ∀ d ∈ sig.externalDrivers, ∀ arg : Val, d.spec (world.outcome d.name arg)

/-- Layer 2 Master Composition Theorem (`soundts_compiler_soundness`):
    Takes ONLY the 3 minimal atomic hypotheses `(h_tsc, h_T, h_E)` and composes all 5
    unconditional foundation pillars (`relational_parametricity`, `interval53_soundness`,
    `effect_structured_concurrency`, `equiv_mutant_contextual_sound`, `finite_domain_exhaustive_sound`). -/
theorem soundts_compiler_soundness
    {tsc : TscOracle} {world : ResponsiveAdversarialWorld}
    (prog : Program) (sig : Signature)
    (h_tsc    : TscConformsToMiniTS tsc)
    (h_T      : ProgramTestingAdequate prog)
    (h_E      : AtomicExternalDriversValid world sig)
    (h_check  : SoundTsStaticCheck tsc prog sig)
    (h_verify : SoundTsVerify prog sig) :
    ProgramSatisfiesSignature world prog sig := by
  have hPureTyped : ∀ p ∈ prog.pureExports, HasType p.curMod 0 p.paramCtx p.body p.retTy := by
    intro p hp
    have hpc := h_check.pureChecked p hp
    cases hcert : p.intervalCert with
    | some iv =>
        rw [hcert] at hpc
        rw [hpc.1]
        exact inferInterval_hasType hpc.2
    | none =>
        rw [hcert] at hpc
        exact h_tsc _ _ _ _ hpc
  refine
    { pureTyped := hPureTyped
      pureSound := fun p hp ρ henv => pure_total_soundness (hPureTyped p hp) henv
      sealedUnforgeable := fun hne ht henv => sealed_unforgeability hne ht henv
      specObligationsHold := ?_
      effectsStructuredSafe := fun e he sched => by
        rcases effect_structured_concurrency (h_check.effectChecked e he).1 world sched with
          ⟨steps, out, tr, hrun, hres, hbal, hnorph⟩
        exact ⟨steps, out, tr, hrun, hres, hbal, hnorph,
               effect_allExternalCallsDeclared (h_check.effectChecked e he).2 world sched hrun⟩
      externalDriversValid := h_E }
  intro o ho
  have hsc := h_check.specChecked o ho
  have ht := h_tsc _ _ _ _ hsc.1
  have hT := h_T o ho
  have hfin := h_verify.finiteVerified o ho
  have htest := h_verify.testedVerified o ho
  cases hdom : o.domain with
  | finite w =>
      rw [hdom] at hfin
      exact fun x hx => hfin x (enumFinite_complete w hx)
  | tested suite =>
      rw [hdom] at hsc hT htest
      refine hT ht htest.1 ?_
      intro f' hmem hnotEquiv
      rcases htest.2 f' hmem with hskip | hkilled
      · exact False.elim (hnotEquiv (mutantAutoSkipped_implies_obsEquiv1 hsc.2 hskip))
      · exact hkilled

private theorem no_tested_of_empty_testingAxioms {prog : Program} {sig : Signature}
    (h_noT : (computeTrustAxioms prog sig).testingAxioms = [])
    {o : SpecObligation} (ho : o ∈ prog.specObligations) :
    o.needsTesting = false := by
  simp only [computeTrustAxioms, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h_noT
  cases hnt : o.needsTesting with
  | false => rfl
  | true  => exact False.elim (h_noT o ho hnt)

/-- Zero-`h_T`, Zero-`h_E` specialization (`soundts_pure_type_closed_zero_T`):
    Delegates directly to `soundts_compiler_soundness` when `[T]` and `[E]` are empty! -/
theorem soundts_pure_type_closed_zero_T
    {tsc : TscOracle} {world : ResponsiveAdversarialWorld}
    (prog : Program) (sig : Signature)
    (h_tsc   : TscConformsToMiniTS tsc)
    (h_noT   : (computeTrustAxioms prog sig).testingAxioms = [])
    (h_noE   : (computeTrustAxioms prog sig).externalAxioms = [])
    (h_check : SoundTsStaticCheck tsc prog sig)
    (h_fin   : SoundTsFiniteVerify prog) :
    ProgramSatisfiesSignature world prog sig := by
  have hT : ProgramTestingAdequate prog := fun o ho => by
    have hnt := no_tested_of_empty_testingAxioms h_noT ho
    cases hdom : o.domain with
    | finite _ => trivial
    | tested _ => simp [SpecObligation.needsTesting, hdom] at hnt
  have hE : AtomicExternalDriversValid world sig := fun d hd => by
    simp only [computeTrustAxioms, List.map_eq_nil_iff] at h_noE
    rw [h_noE] at hd; cases hd
  have hVer : SoundTsVerify prog sig :=
    { finiteVerified := h_fin
      testedVerified := fun o ho => by
        have hnt := no_tested_of_empty_testingAxioms h_noT ho
        cases hdom : o.domain with
        | finite _ => trivial
        | tested _ => simp [SpecObligation.needsTesting, hdom] at hnt }
  exact soundts_compiler_soundness prog sig h_tsc hT hE h_check hVer

end SoundTs
