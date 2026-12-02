import SoundTs.Parametricity
import SoundTs.IntervalSoundness
import SoundTs.Effect
import SoundTs.EquivMutant
import SoundTs.FiniteExhaustive

/-!
# SoundTs.CompilerSoundness

Layer 2: Top-level composition theorem (`soundts_compiler_soundness`) and `TrustAxioms`
(corresponding to `sound-ts axioms`).

This module strictly obeys the 2-layer proof architecture of `DESIGN.md`:
- ZERO custom `axiom` declarations, ZERO `sorry`, ZERO `admit`.
- The 5 foundation theorems (`relational_parametricity`, `interval53_soundness`,
  `effect_structured_concurrency`, `equiv_mutant_contextual_sound`,
  `finite_domain_exhaustive_sound`) are proved unconditionally in Pillars 1–5 with ZERO
  testing or external-driver hypotheses.
- Only the top-level theorem `soundts_compiler_soundness` takes the 3 minimal atomic
  hypotheses (`h_tsc`, per-obligation `h_T : ProgramTestingAdequate prog`, `h_E`) as explicit
  theorem parameters, and genuinely invokes all 5 foundation pillars to establish
  `ProgramSatisfiesSignature`.
- Furthermore, `soundts_pure_type_closed_zero_T` proves that modules with empty `[T]` and `[E]`
  in `computeTrustAxioms` (such as `DESIGN.md`'s `task.sound.ts`) satisfy their entire
  signature WITHOUT passing `h_T` or `h_E` at all!
- Finally, `testingObligation_holds_for_finite_without_assumption` shows that finite domains
  require ZERO `[T]` hypotheses via Pillar 5, and `codecModule_testingHypotheses_consistent`
  proves mechanically in Lean that `ProgramTestingAdequate codecModuleProgram` is satisfiable
  (strictly consistent — NOT equivalent to `False`!).
-/

namespace SoundTs

/-! ### Minimal Atomic Hypotheses (Plain `Prop` Definitions — NEVER Global `axiom`s!) -/

/-- Oracle modeling `tsc --strict` + Mini-TS subset checker on a module expression. -/
abbrev TscOracle := ModuleId → TyCtx → Expr → Ty → Bool

/-- Minimal atomic hypothesis P (type-checker bridge):
    Whenever `tsc --strict` + the Mini-TS subset checker accepts `e : τ` in module `curMod`
    under context `Γ`, the Mini-TS typing judgment `HasType curMod 0 Γ e τ` holds. -/
def TscConformsToMiniTS (tsc : TscOracle) : Prop :=
  ∀ (curMod : ModuleId) (Γ : TyCtx) (e : Expr) (τ : Ty),
    tsc curMod Γ e τ = true → HasType curMod 0 Γ e τ

/-- Observable semantic equivalence of two single-argument pure expressions on domain `τ`:
    for every well-typed input `x : τ`, both evaluate to the exact same value `v`. -/
def ObsEquiv1 (τ : Ty) (f₁ f₂ : Expr) : Prop :=
  ∀ x : Val, ValHasType x τ → ∃ v : Val, EvalTo [x] f₁ v ∧ EvalTo [x] f₂ v

/-- Concrete single-site AST mutant generator for pure Mini-TS expressions.
    Mutates comparison boundaries (`< ↔ <=`), logical connectives (De Morgan, double negation),
    empty-list fast-path guards, conditional branches (catches hidden backdoors like
    `if (x === 777777) 0 else x`), boolean literals, and arithmetic operators. -/
def singleMutants : Expr → List Expr
  | .boolLit b => [.boolLit (!b)]
  | .intAdd a b =>
      .intSub a b ::
      (singleMutants a).map (fun a' => .intAdd a' b) ++
      (singleMutants b).map (fun b' => .intAdd a b')
  | .intSub a b =>
      .intAdd a b ::
      (singleMutants a).map (fun a' => .intSub a' b) ++
      (singleMutants b).map (fun b' => .intSub a b')
  | .intMul a b =>
      .intAdd a b ::
      (singleMutants a).map (fun a' => .intMul a' b) ++
      (singleMutants b).map (fun b' => .intMul a b')
  | .intNeg a =>
      a :: (singleMutants a).map .intNeg
  | .intLt a b =>
      .intLe a b ::
      (singleMutants a).map (fun a' => .intLt a' b) ++
      (singleMutants b).map (fun b' => .intLt a b')
  | .intLe a b =>
      .intLt a b ::
      (singleMutants a).map (fun a' => .intLe a' b) ++
      (singleMutants b).map (fun b' => .intLe a b')
  | .intEq a b =>
      .bNot (.intEq a b) ::
      (singleMutants a).map (fun a' => .intEq a' b) ++
      (singleMutants b).map (fun b' => .intEq a b')
  | .bAnd a b =>
      .bOr a b ::
      (singleMutants a).map (fun a' => .bAnd a' b) ++
      (singleMutants b).map (fun b' => .bAnd a b')
  | .bOr a b =>
      .bAnd a b ::
      (singleMutants a).map (fun a' => .bOr a' b) ++
      (singleMutants b).map (fun b' => .bOr a b')
  | .bNot (.bAnd a b) =>
      .bOr (.bNot a) (.bNot b) :: .bAnd a b ::
      (singleMutants a).map (fun a' => .bNot (.bAnd a' b)) ++
      (singleMutants b).map (fun b' => .bNot (.bAnd a b'))
  | .bNot (.bOr a b) =>
      .bAnd (.bNot a) (.bNot b) :: .bOr a b ::
      (singleMutants a).map (fun a' => .bNot (.bOr a' b)) ++
      (singleMutants b).map (fun b' => .bNot (.bOr a b'))
  | .bNot (.bNot a) =>
      a :: (singleMutants a).map (fun a' => .bNot (.bNot a'))
  | .bNot a =>
      a :: (singleMutants a).map .bNot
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

/-- Per-obligation empirical testing hypothesis `[T]` (`TestingObligationAdequate`):
    For ONE concrete pure, terminating Mini-TS function `f` (`[τ] ⊢ outTy`) and ONE concrete
    Boolean predicate `P : Val → Bool` tested on finite suite `S`:
    1. `f` is well-typed & total in Mini-TS (`HasType curMod 0 [τ] f outTy`),
    2. `P` passes on every `x ∈ S`,
    3. Every single-site mutant `f' ∈ singleMutants f` that is NOT observably equivalent to `f`
       (`¬ ObsEquiv1 τ f f'`) is killed by some `x ∈ S` (`∃ v', EvalTo [x] f' v' ∧ P v' = false`).
    THEN `P` holds on ALL values `x` of type `τ`.

    Why per-obligation (NOT universally quantified over all `f, P, S`)?
    A universally quantified `∀ f P S, ...` mutation hypothesis is mathematically inconsistent
    (`→ False`) for arbitrary Lean predicates `P : Val → Bool`, because an adversarial `P` can
    hide a point-hole at an untested `x₀ ∉ S` while `S` still kills all finitely many mutants.
    Scoping `[T]` per concrete obligation matches `sound-ts axioms` 1-to-1 AND is provably
    consistent (see `codecModule_testingHypotheses_consistent`).

    Crucially, this hypothesis CANNOT be invoked for skipped equivalent mutants unless the caller
    proves `ObsEquiv1 τ f f'` via Pillar 4 (`equiv_mutant_contextual_sound`), and CANNOT establish
    termination, `Sealed` unforgeability, 53-bit non-overflow, or `Effect` structured concurrency! -/
def TestingObligationAdequate
    (curMod : ModuleId) (τ outTy : Ty) (f : Expr) (P : Val → Bool) (S : List Val) : Prop :=
  HasType curMod 0 [τ] f outTy →
  (∀ x ∈ S, ∃ v, EvalTo [x] f v ∧ P v = true) →
  (∀ f' ∈ singleMutants f, ¬ ObsEquiv1 τ f f' →
    ∃ x ∈ S, ∃ v', EvalTo [x] f' v' ∧ P v' = false) →
  ∀ x : Val, ValHasType x τ → ∃ v, EvalTo [x] f v ∧ P v = true

/-- Anti-cheating theorem:
    When `τ` is a FINITE type (`w : FiniteTyWitness τ`) and `S = enumFinite w`,
    `TestingObligationAdequate` holds unconditionally with ZERO assumptions via Pillar 5
    (`finite_domain_exhaustive_sound` / `enumFinite_complete`)!
    This makes mathematically explicit that `[T]` covers ONLY the gap from finite enumeration
    to infinite domains. -/
theorem testingObligation_holds_for_finite_without_assumption
    {curMod : ModuleId} {τ outTy : Ty} (w : FiniteTyWitness τ)
    {f : Expr} {P : Val → Bool} :
    TestingObligationAdequate curMod τ outTy f P (enumFinite w) := by
  intro _ht hpass _hmut x hx
  exact hpass x (enumFinite_complete w hx)

/-! ### Multi-Module Program, Signature, and `TrustAxioms` (`sound-ts axioms`) -/

/-- A pure function exported from a Mini-TS module. -/
structure PureExport where
  name     : String
  curMod   : ModuleId
  paramCtx : TyCtx
  body     : Expr
  retTy    : Ty

/-- A polymorphic `renameTask<Id, Owner>`-shaped export (verified by Pillar 1 free theorem). -/
structure PolyRenameExport where
  name   : String
  curMod : ModuleId
  body   : Expr

/-- An `IntRange`-typed numeric export (verified by Pillar 2 arbitrary-precision checker). -/
structure IntRangeExport where
  name     : String
  curMod   : ModuleId
  paramCtx : TyCtx
  body     : Expr
  lo       : Int
  hi       : Int

/-- A runtime-checked `Sealed.trySeal` constructor (ZERO `[T]` — verified by Pillar 1). -/
structure SealedTryExport where
  name     : String
  owner    : ModuleId
  sealName : String
  paramCtx : TyCtx
  innerTy  : Ty
  predExpr : Expr
  argExpr  : Expr

/-- An unchecked `Sealed.seal` constructor (emits `[T]` — verified by PBT + Mutation + Pillar 1 & 4). -/
structure SealedUncheckedExport where
  name          : String
  owner         : ModuleId
  sealName      : String
  argTy         : Ty
  innerTy       : Ty
  builderBody   : Expr
  invariantPred : Val → Bool
  testSuite     : List Val

/-- A finite-domain `law` (ZERO `[T]` — verified exhaustively by Pillar 5). -/
structure FiniteLawExport where
  name    : String
  curMod  : ModuleId
  argTy   : Ty
  witness : FiniteTyWitness argTy
  lawBody : Expr

/-- An infinite-domain `law` (emits `[T]` — verified by PBT + Mutation + Pillar 4). -/
structure InfiniteLawExport where
  name      : String
  curMod    : ModuleId
  argTy     : Ty
  outTy     : Ty
  lawBody   : Expr
  propPred  : Val → Bool
  testSuite : List Val

/-- A 5-primitive `Effect<Ok, Err>` workflow export (verified by Pillar 3). -/
structure EffectExport where
  name  : String
  okTy  : Ty
  errTy : Ty
  prog  : EffectProg

/-- Declaration of an `External` raw JS driver and its single-driver behavioral contract (`[E]`). -/
structure ExternalDriverDecl where
  name : String
  spec : ExtOutcome → Prop

/-- A SoundTS program assembled across modules. -/
structure Program where
  pureExports      : List PureExport
  polyRenameExports : List PolyRenameExport
  intRangeExports  : List IntRangeExport
  sealedTryExports : List SealedTryExport
  uncheckedSeals   : List SealedUncheckedExport
  finiteLaws       : List FiniteLawExport
  infiniteLaws     : List InfiniteLawExport
  effectExports    : List EffectExport
  mutantWaivers    : List String

/-- The extracted `*.sig.ts` public specification for a SoundTS program. -/
structure Signature where
  externalDrivers : List ExternalDriverDecl

/-- Scoped per-obligation `[T]` hypothesis bundle (`ProgramTestingAdequate`):
    Contains ONE `TestingObligationAdequate` assumption per concrete `uncheckedSeals` entry
    and ONE per concrete `infiniteLaws` entry — matching `(computeTrustAxioms prog sig).testingAxioms`
    1-to-1! For any module with empty `[T]`, this bundle is trivially provable without axioms. -/
def ProgramTestingAdequate (prog : Program) : Prop :=
  (∀ s ∈ prog.uncheckedSeals,
    TestingObligationAdequate s.owner s.argTy s.innerTy s.builderBody s.invariantPred s.testSuite) ∧
  (∀ l ∈ prog.infiniteLaws,
    TestingObligationAdequate l.curMod l.argTy l.outTy l.lawBody l.propPred l.testSuite)

/-- Minimal atomic hypothesis E (`AtomicExternalDriversValid`):
    The runtime execution world implements each declared `External` raw JS driver according
    to its per-driver contract (on top of `ResponsiveAdversarialWorld`). -/
def AtomicExternalDriversValid (world : ResponsiveAdversarialWorld) (sig : Signature) : Prop :=
  ∀ d ∈ sig.externalDrivers, ∀ arg : Val, d.spec (world.outcome d.name arg)

/-- Exact trust-assumption report corresponding to `sound-ts axioms` in `DESIGN.md`. -/
structure TrustAxioms where
  platform       : String := "Mini-TS + tsc --strict + Node.js (V8)"
  testingAxioms  : List String
  externalAxioms : List String
  mutantWaivers  : List String
  deriving Repr, DecidableEq

/-- Computes the exact list of minimal atomic assumptions (`[T]`, `[E]`, `[W]`) relied upon
    by a SoundTS program and signature — directly mirroring `sound-ts axioms`.
    Notice that `pureExports`, `polyRenameExports`, `intRangeExports`, `sealedTryExports`,
    `finiteLaws`, and pure-DI `effectExports` add ZERO entries to `testingAxioms`! -/
def computeTrustAxioms (prog : Program) (sig : Signature) : TrustAxioms :=
  { testingAxioms  := prog.uncheckedSeals.map (·.name) ++ prog.infiniteLaws.map (·.name)
    externalAxioms := sig.externalDrivers.map (·.name)
    mutantWaivers  := prog.mutantWaivers }

/-! ### Static Check (`sound-ts check`) & Mutation/PBT Verification (`sound-ts verify`) -/

/-- Proof certificate that a mutant `f'` of `f` was legitimately auto-skipped by Lean's
    Pillar 4 local equivalence checker `isProvablyEquiv` inside a typed pure context `C`. -/
def MutantAutoSkippedByLean (curMod : ModuleId) (τ outTy : Ty) (f f' : Expr) : Prop :=
  ∃ (k₀ : Nat) (Γ₀ : TyCtx) (τ₀ : Ty) (C : ExprCtx) (sub₁ sub₂ : Expr),
    C.fill sub₁ = f ∧
    C.fill sub₂ = f' ∧
    CtxHasType curMod k₀ Γ₀ τ₀ 0 [τ] C outTy ∧
    HasType curMod k₀ Γ₀ sub₁ τ₀ ∧
    isProvablyEquiv sub₁ sub₂ = true

/-- Helper connecting Pillar 4 (`equiv_mutant_contextual_sound`) directly to `ObsEquiv1`:
    any mutant accepted by `MutantAutoSkippedByLean` at an observable output type `outTy`
    is GUARANTEED to satisfy `ObsEquiv1 τ f f'`! -/
theorem mutantAutoSkipped_implies_obsEquiv1
    {curMod : ModuleId} {τ outTy : Ty} {f f' : Expr}
    (hobs  : IsObservableTy outTy)
    (hskip : MutantAutoSkippedByLean curMod τ outTy f f') :
    ObsEquiv1 τ f f' := by
  rcases hskip with ⟨k₀, Γ₀, τ₀, C, sub₁, sub₂, hfill1, hfill2, hC, hsub₁, heq⟩
  have hctx := equiv_mutant_contextual_sound hsub₁ heq
  intro x hx
  have henv : EnvMatches [x] [τ] := ⟨hx, trivial⟩
  rcases hctx.2 C hC hobs [x] henv with ⟨v, hv1, hv2⟩
  rw [hfill1] at hv1
  rw [hfill2] at hv2
  exact ⟨v, hv1, hv2⟩

/-- Static external-driver scoping predicate: every `.ext extId` node reachable inside
    `EffectProg` MUST be declared in `allowed` (matching `Signature.externalDrivers` / `[E]`).
    This guarantees that a zero-`[E]` module (`externalDrivers = []`) CANNOT smuggle any
    undeclared external raw JS driver inside its `Effect` workflows! -/
inductive EffectUsesOnlyDeclaredExternals (allowed : List String) : EffectProg → Prop where
  | pure {out : FiberOutcome} :
      EffectUsesOnlyDeclaredExternals allowed (.pure out)
  | ext {extId : ExternalId} {arg : Val} {dec : Val → Option Val} {onErr : String → Val} :
      extId ∈ allowed →
      EffectUsesOnlyDeclaredExternals allowed (.ext extId arg dec onErr)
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

/-- `sound-ts check` (Static Verification Phase — fast, zero PBT/mutation):
    1. Every pure export passes `tsc --strict` under Mini-TS rules;
    2. Every polymorphic `renameTask`-typed export passes `tsc --strict`;
    3. Every `IntRange` export passes Lean's arbitrary-precision `inferInterval` checker;
    4. Every `.trySeal` constructor passes `tsc --strict`;
    5. Every unchecked `.seal` constructor passes `tsc --strict` with observable inner type;
    6. Every finite `law` passes `tsc --strict` as a `Bool` expression;
    7. Every infinite `law` passes `tsc --strict` with observable output type;
    8. Every `Effect` workflow satisfies 5-primitive `EffectWellFormed` AND uses ONLY
       external drivers declared in `sig.externalDrivers` (`[E]`). -/
structure SoundTsStaticCheck (tsc : TscOracle) (prog : Program) (sig : Signature) : Prop where
  pureChecked :
    ∀ p ∈ prog.pureExports,
      tsc p.curMod p.paramCtx p.body p.retTy = true
  polyRenameChecked :
    ∀ p ∈ prog.polyRenameExports,
      tsc p.curMod [] p.body renameTaskTy = true
  intRangeChecked :
    ∀ r ∈ prog.intRangeExports,
      inferInterval r.paramCtx r.body = some ⟨r.lo, r.hi⟩
  sealedTryChecked :
    ∀ s ∈ prog.sealedTryExports,
      tsc s.owner s.paramCtx (.trySealE s.owner s.sealName s.predExpr s.argExpr)
          (.sum .unit (.sealed s.owner s.sealName s.innerTy)) = true
  uncheckedSealChecked :
    ∀ s ∈ prog.uncheckedSeals,
      tsc s.owner [s.argTy] s.builderBody s.innerTy = true ∧
      IsObservableTy s.innerTy
  finiteLawChecked :
    ∀ l ∈ prog.finiteLaws,
      tsc l.curMod [l.argTy] l.lawBody .bool = true
  infiniteLawChecked :
    ∀ l ∈ prog.infiniteLaws,
      tsc l.curMod [l.argTy] l.lawBody l.outTy = true ∧
      IsObservableTy l.outTy
  effectChecked :
    ∀ e ∈ prog.effectExports,
      EffectWellFormed e.okTy e.errTy e.prog ∧
      EffectUsesOnlyDeclaredExternals (sig.externalDrivers.map (·.name)) e.prog

/-- Exhaustive verification for finite-domain laws ONLY (ZERO `[T]` testing assumption!). -/
def SoundTsFiniteVerify (prog : Program) : Prop :=
  ∀ l ∈ prog.finiteLaws,
    ∀ v ∈ enumFinite l.witness, EvalTo [v] l.lawBody (.bool true)

/-- `sound-ts verify` (Full Verification Phase: finite exhaustive check + PBT & Mutation
    strictly scoped to `[T]` functions — unchecked `.seal` and infinite-domain `law`s). -/
structure SoundTsVerify (prog : Program) (_sig : Signature) : Prop where
  finiteLawsExhaustive : SoundTsFiniteVerify prog
  uncheckedSealsVerified :
    ∀ s ∈ prog.uncheckedSeals,
      (∀ x ∈ s.testSuite, ∃ v, EvalTo [x] s.builderBody v ∧ s.invariantPred v = true) ∧
      (∀ f' ∈ singleMutants s.builderBody,
        MutantAutoSkippedByLean s.owner s.argTy s.innerTy s.builderBody f' ∨
        ∃ x ∈ s.testSuite, ∃ v', EvalTo [x] f' v' ∧ s.invariantPred v' = false)
  infiniteLawsVerified :
    ∀ l ∈ prog.infiniteLaws,
      (∀ x ∈ l.testSuite, ∃ v, EvalTo [x] l.lawBody v ∧ l.propPred v = true) ∧
      (∀ f' ∈ singleMutants l.lawBody,
        MutantAutoSkippedByLean l.curMod l.argTy l.outTy l.lawBody f' ∨
        ∃ x ∈ l.testSuite, ∃ v', EvalTo [x] f' v' ∧ l.propPred v' = false)

/-! ### Target Specification: `ProgramSatisfiesSignature` -/

/-- Complete semantic specification proved for a compiled SoundTS program:
    1. Every pure export terminates cleanly with typed output and zero overflow (Pillar 1);
    2. Every polymorphic `renameTask`-typed export preserves `id` and `ownerId` for ALL values
       without any tests (Pillar 1 free theorem);
    3. Every `IntRange` export evaluates with zero intermediate 53-bit overflow and stays inside
       `[lo, hi]` (Pillar 2);
    4. Every `.trySeal` constructor terminates, enforces its runtime predicate unconditionally
       (ZERO `h_T`), and cannot be forged outside its owning module (Pillar 1);
    5. Every unchecked `.seal` constructor satisfies its invariant on ALL inputs and cannot be
       forged outside its owning module (Pillar 1 + Pillar 4 + `h_T`);
    6. Every finite `law` holds universally for ALL values of its type with ZERO `h_T` (Pillar 5);
    7. Every infinite `law` holds universally for ALL values of its type (Pillar 4 + `h_T`);
    8. Every `Effect` workflow converges to a typed `Result` with exact resource release balance
       and 0 orphan fibers under EVERY adversarial interleaving schedule `sched` (Pillar 3);
    9. Every declared `External` driver meets its contract in `world` (`h_E`). -/
structure ProgramSatisfiesSignature
    (world : ResponsiveAdversarialWorld) (prog : Program) (sig : Signature) : Prop where
  pureSound :
    ∀ p ∈ prog.pureExports, ∀ ρ : ValEnv, EnvMatches ρ p.paramCtx →
      ∃ (fuel : Nat) (v : Val), eval fuel ρ p.body = .ok v ∧ ValHasType v p.retTy
  polyRenameFreeTheorem :
    ∀ p ∈ prog.polyRenameExports, ∀ (idVal ownerVal : Val) (oldTitle newTitle : String),
      ∃ (cEnv : ValEnv) (cBody : Expr) (outTitle : String),
        EvalTo [] (.tapp (.tapp p.body .str) .str) (.clos cEnv cBody) ∧
        EvalTo (.pair (.pair idVal (.pair ownerVal (.str oldTitle))) (.str newTitle) :: cEnv)
               cBody (.pair idVal (.pair ownerVal (.str outTitle)))
  intRangeSound :
    ∀ r ∈ prog.intRangeExports, ∀ ρ : ValEnv, EnvMatches ρ r.paramCtx →
      ∃ (fuel : Nat) (n : Int),
        eval fuel ρ r.body = .ok (.int n) ∧ r.lo ≤ n ∧ n ≤ r.hi ∧ isSafeInt53 n
  sealedTrySound :
    ∀ s ∈ prog.sealedTryExports,
      (∀ ρ : ValEnv, EnvMatches ρ s.paramCtx →
        ∃ (fuel : Nat) (v : Val),
          eval fuel ρ (.trySealE s.owner s.sealName s.predExpr s.argExpr) = .ok v ∧
          ValHasType v (.sum .unit (.sealed s.owner s.sealName s.innerTy)) ∧
          (∀ inner : Val, v = .inr (.sealedVal s.owner s.sealName inner) →
            ∃ pEnv pBody,
              EvalTo ρ s.predExpr (.clos pEnv pBody) ∧
              EvalTo ρ s.argExpr inner ∧
              EvalTo (inner :: pEnv) pBody (.bool true))) ∧
      (∀ (extMod : ModuleId) (Γ : TyCtx) (e : Expr) (ρ : ValEnv),
        extMod ≠ s.owner →
        HasType extMod 0 Γ e (.sealed s.owner s.sealName s.innerTy) →
        EnvMatchesVis (fun m => m ≠ s.owner) ρ Γ →
        False)
  uncheckedSealSound :
    ∀ s ∈ prog.uncheckedSeals,
      (∀ x : Val, ValHasType x s.argTy →
        ∃ v : Val, EvalTo [x] s.builderBody v ∧ s.invariantPred v = true) ∧
      (∀ (extMod : ModuleId) (Γ : TyCtx) (e : Expr) (ρ : ValEnv),
        extMod ≠ s.owner →
        HasType extMod 0 Γ e (.sealed s.owner s.sealName s.innerTy) →
        EnvMatchesVis (fun m => m ≠ s.owner) ρ Γ →
        False)
  finiteLawsHold :
    ∀ l ∈ prog.finiteLaws, ∀ v : Val, ValHasType v l.argTy →
      EvalTo [v] l.lawBody (.bool true)
  infiniteLawsHold :
    ∀ l ∈ prog.infiniteLaws, ∀ x : Val, ValHasType x l.argTy →
      ∃ v : Val, EvalTo [x] l.lawBody v ∧ l.propPred v = true
  effectsStructuredSafe :
    ∀ e ∈ prog.effectExports, ∀ sched : Nat → Nat,
      ∃ (steps : Nat) (out : FiberOutcome) (tr : ExecTrace),
        runSteps world sched 0 steps (initFiber world e.prog) = .done out tr ∧
        ResultHasType out e.okTy e.errTy ∧
        AllSucceededAcquiresReleasedExactlyOnce tr ∧
        NoOrphanFibers (.done out tr)
  externalDriversValid :
    ∀ d ∈ sig.externalDrivers, ∀ arg : Val, d.spec (world.outcome d.name arg)

/-! ### Top-Level Master Composition Theorem (`soundts_compiler_soundness`) -/

/-- Layer 2 Top-Level Theorem (`soundts_compiler_soundness`):
    Takes ONLY the 3 minimal atomic hypotheses `(h_tsc, h_T, h_E)` as explicit parameters
    (ZERO global axioms, ZERO `sorry`) and genuinely composes all 5 unconditional foundation
    theorems (`relational_parametricity`, `interval53_soundness`, `effect_structured_concurrency`,
    `equiv_mutant_contextual_sound`, `finite_domain_exhaustive_sound`) to prove that any
    program passing `sound-ts check` and `sound-ts verify` satisfies its complete signature! -/
theorem soundts_compiler_soundness
    {tsc : TscOracle} {world : ResponsiveAdversarialWorld}
    (prog : Program) (sig : Signature)
    (h_tsc    : TscConformsToMiniTS tsc)
    (h_T      : ProgramTestingAdequate prog)
    (h_E      : AtomicExternalDriversValid world sig)
    (h_check  : SoundTsStaticCheck tsc prog sig)
    (h_verify : SoundTsVerify prog sig) :
    ProgramSatisfiesSignature world prog sig := by
  refine
    { pureSound := ?_
      polyRenameFreeTheorem := ?_
      intRangeSound := ?_
      sealedTrySound := ?_
      uncheckedSealSound := ?_
      finiteLawsHold := ?_
      infiniteLawsHold := ?_
      effectsStructuredSafe := ?_
      externalDriversValid := ?_ }
  · -- 1. Pure exports: `h_tsc` + Pillar 1 (`pure_total_soundness`)
    intro p hp ρ henv
    exact pure_total_soundness (h_tsc _ _ _ _ (h_check.pureChecked p hp)) henv
  · -- 2. Polymorphic `renameTask`: `h_tsc` + Pillar 1 (`renameTask_preserves_id_and_owner`)
    intro p hp idVal ownerVal oldTitle newTitle
    exact renameTask_preserves_id_and_owner
      (h_tsc _ _ _ _ (h_check.polyRenameChecked p hp)) idVal ownerVal oldTitle newTitle
  · -- 3. `IntRange` exports: Pillar 2 (`inferInterval_sound` → `interval53_soundness`)
    intro r hr ρ henv
    exact inferInterval_sound (h_check.intRangeChecked r hr) henv
  · -- 4. `.trySeal` constructors: `h_tsc` + Pillar 1 (`pure_total_soundness` + `trySeal_runtime_invariant` + `sealed_unforgeability`)
    intro s hs
    refine ⟨?_, ?_⟩
    · intro ρ henv
      have ht := h_tsc _ _ _ _ (h_check.sealedTryChecked s hs)
      rcases pure_total_soundness ht henv with ⟨fuel, v, hev, hv⟩
      refine ⟨fuel, v, hev, hv, ?_⟩
      intro inner hveq
      subst hveq
      exact trySeal_runtime_invariant hev
    · intro extMod Γ e ρ hne ht henv
      exact sealed_unforgeability hne ht henv
  · -- 5. Unchecked `.seal` constructors: `h_tsc` + Pillar 4 (`equiv_mutant_contextual_sound`) + scoped `h_T.1` + Pillar 1 (`sealed_unforgeability`)
    intro s hs
    rcases h_check.uncheckedSealChecked s hs with ⟨htsc, hobs⟩
    rcases h_verify.uncheckedSealsVerified s hs with ⟨hpbt, hmut⟩
    have ht := h_tsc _ _ _ _ htsc
    refine ⟨?_, ?_⟩
    · refine h_T.1 s hs ht hpbt ?_
      intro f' hmem hnotEquiv
      rcases hmut f' hmem with hskip | hkilled
      · exact False.elim (hnotEquiv (mutantAutoSkipped_implies_obsEquiv1 hobs hskip))
      · exact hkilled
    · intro extMod Γ e ρ hne htExt henv
      exact sealed_unforgeability hne htExt henv
  · -- 6. Finite-domain laws: `h_tsc` + Pillar 5 (`finite_law_exhaustive_sound`, ZERO `h_T`!)
    intro l hl
    have ht := h_tsc _ _ _ _ (h_check.finiteLawChecked l hl)
    exact finite_law_exhaustive_sound l.witness ht (h_verify.finiteLawsExhaustive l hl)
  · -- 7. Infinite-domain laws: `h_tsc` + Pillar 4 (`equiv_mutant_contextual_sound`) + scoped `h_T.2`
    intro l hl
    rcases h_check.infiniteLawChecked l hl with ⟨htsc, hobs⟩
    rcases h_verify.infiniteLawsVerified l hl with ⟨hpbt, hmut⟩
    have ht := h_tsc _ _ _ _ htsc
    refine h_T.2 l hl ht hpbt ?_
    intro f' hmem hnotEquiv
    rcases hmut f' hmem with hskip | hkilled
    · exact False.elim (hnotEquiv (mutantAutoSkipped_implies_obsEquiv1 hobs hskip))
    · exact hkilled
  · -- 8. `Effect` workflows: Pillar 3 (`effect_structured_concurrency`)
    intro e he sched
    exact effect_structured_concurrency (h_check.effectChecked e he).1 world sched
  · -- 9. Declared `External` drivers: `h_E`
    exact h_E

/-- Zero-`h_T`, Zero-`h_E` specialization (`soundts_pure_type_closed_zero_T`):
    For any program whose `computeTrustAxioms` reports empty `[T]` and empty `[E]`
    (like `DESIGN.md`'s `task.sound.ts`, using only types, `IntRange`, `.trySeal`,
    finite laws, and pure-DI `Effect` workflows), `ProgramSatisfiesSignature` is proved
    WITHOUT passing `h_T` OR `h_E` OR running mutation testing at all! -/
theorem soundts_pure_type_closed_zero_T
    {tsc : TscOracle} {world : ResponsiveAdversarialWorld}
    (prog : Program) (sig : Signature)
    (h_tsc   : TscConformsToMiniTS tsc)
    (h_noT   : (computeTrustAxioms prog sig).testingAxioms = [])
    (h_noE   : (computeTrustAxioms prog sig).externalAxioms = [])
    (h_check : SoundTsStaticCheck tsc prog sig)
    (h_fin   : SoundTsFiniteVerify prog) :
    ProgramSatisfiesSignature world prog sig := by
  have hNoSeal : prog.uncheckedSeals = [] := by
    simp only [computeTrustAxioms, List.append_eq_nil_iff, List.map_eq_nil_iff] at h_noT
    exact h_noT.1
  have hNoInf : prog.infiniteLaws = [] := by
    simp only [computeTrustAxioms, List.append_eq_nil_iff, List.map_eq_nil_iff] at h_noT
    exact h_noT.2
  have hNoExt : sig.externalDrivers = [] := by
    simp only [computeTrustAxioms, List.map_eq_nil_iff] at h_noE
    exact h_noE
  refine
    { pureSound := fun p hp ρ henv =>
        pure_total_soundness (h_tsc _ _ _ _ (h_check.pureChecked p hp)) henv
      polyRenameFreeTheorem := fun p hp idVal ownerVal oldTitle newTitle =>
        renameTask_preserves_id_and_owner
          (h_tsc _ _ _ _ (h_check.polyRenameChecked p hp)) idVal ownerVal oldTitle newTitle
      intRangeSound := fun r hr ρ henv =>
        inferInterval_sound (h_check.intRangeChecked r hr) henv
      sealedTrySound := fun s hs =>
        ⟨fun ρ henv => by
            have ht := h_tsc _ _ _ _ (h_check.sealedTryChecked s hs)
            rcases pure_total_soundness ht henv with ⟨fuel, v, hev, hv⟩
            refine ⟨fuel, v, hev, hv, fun inner hveq => ?_⟩
            subst hveq
            exact trySeal_runtime_invariant hev,
         fun _ _ _ _ hne ht henv => sealed_unforgeability hne ht henv⟩
      uncheckedSealSound := fun s hs => by rw [hNoSeal] at hs; cases hs
      finiteLawsHold := fun l hl =>
        finite_law_exhaustive_sound l.witness
          (h_tsc _ _ _ _ (h_check.finiteLawChecked l hl)) (h_fin l hl)
      infiniteLawsHold := fun l hl => by rw [hNoInf] at hl; cases hl
      effectsStructuredSafe := fun e he sched =>
        effect_structured_concurrency (h_check.effectChecked e he).1 world sched
      externalDriversValid := fun d hd => by rw [hNoExt] at hd; cases hd }

/-! ### Concrete `DESIGN.md` Examples: `task.sound.ts` (0 `[T]`) vs `codec.sound.ts` (scoped `[T]`) -/

/-- Genuinely zero-`.ext` pure-DI `Effect` workflow (uses `bracket`, `race`, `fold`, `pure` ONLY)
    for `taskModuleProgram`, so `taskModuleSig.externalDrivers = []` holds honestly! -/
def pureArchiveWorkflow : EffectProg :=
  .bracket 1
    (.pure (.ok (.str "handle")))
    (fun _ => .fold (.pure (.ok (.str "archived"))) (fun v => .pure (.ok v)) (fun e => .pure (.err e)))
    (fun _ _ => .pure (.ok .unit))

theorem pureArchiveWorkflow_wellFormed :
    EffectWellFormed .str .str pureArchiveWorkflow ∧
    EffectUsesOnlyDeclaredExternals [] pureArchiveWorkflow := by
  refine ⟨?_, ?_⟩
  · exact EffectWellFormed.bracket (resTy := .str)
      (EffectWellFormed.pureOk (okTy := .str) (by simp [ValHasType, ValRel]))
      (fun _ _ => EffectWellFormed.fold (ok₁ := .str) (err₁ := .str)
        (EffectWellFormed.pureOk (okTy := .str) (by simp [ValHasType, ValRel]))
        (fun _ hv => EffectWellFormed.pureOk hv)
        (fun _ he => EffectWellFormed.pureErr he))
      (fun _ _ _ => EffectWellFormed.pureOk (okTy := .unit) trivial)
  · exact .bracket .pure (fun _ => .fold .pure (fun _ => .pure) (fun _ => .pure)) (fun _ _ => .pure)

/-- `src/task.sound.ts`-style program from `DESIGN.md`:
    - `renameTask<Id, Owner>` (polymorphic free theorem)
    - `calcTotal(p, q, fee)` (`IntRange` 53-bit arithmetic)
    - `AuthorizedTask.trySeal` (runtime predicate check, zero `[T]`)
    - finite `bool` law (exhaustive check, zero `[T]`)
    - pure zero-`.ext` `Effect` workflow (`pureArchiveWorkflow`)
    Zero unchecked `.seal`, zero infinite `law`, zero external drivers! -/
def taskModuleProgram : Program :=
  { pureExports := []
    polyRenameExports :=
      [{ name := "renameTask", curMod := "task.sound.ts", body := renameTaskImpl }]
    intRangeExports :=
      [{ name := "calcTotal", curMod := "task.sound.ts",
         paramCtx := calcTotalCtx, body := calcTotalBody, lo := 0, hi := 1000000000 }]
    sealedTryExports :=
      [{ name := "AuthorizedTask.trySeal"
         owner := "task.sound.ts"
         sealName := "AuthorizedTask"
         paramCtx := [.intRange 0 1000]
         innerTy := .intRange 0 1000
         predExpr := .lam (.intRange 0 1000) (.intLe (.intLit 1) (.var 0))
         argExpr := .var 0 }]
    uncheckedSeals := []
    finiteLaws :=
      [{ name := "boolDoubleNegLaw"
         curMod := "task.sound.ts"
         argTy := .bool
         witness := .bool
         lawBody := .ite (.bNot (.bNot (.var 0))) (.var 0) (.bNot (.var 0)) }]
    infiniteLaws := []
    effectExports :=
      [{ name := "archiveWorkflow"
         okTy := .str
         errTy := .str
         prog := pureArchiveWorkflow }]
    mutantWaivers := [] }

def taskModuleSig : Signature := { externalDrivers := [] }

/-- `sound-ts axioms src/task.sound.ts` reports ZERO `[T]`, ZERO `[E]`, ZERO `[W]`! -/
theorem taskModule_zero_axioms :
    computeTrustAxioms taskModuleProgram taskModuleSig =
      { testingAxioms := [], externalAxioms := [], mutantWaivers := [] } := rfl

/-- Literal `10` sealed into `IntRange(0, 1_000_000)` (just like `DESIGN.md`'s literal `.seal`). -/
def litTenInRange : Expr :=
  .intSeal 0 1000000 (.intLit 10)

/-- `min(x, 10)` expression used in `codecModuleProgram` to demonstrate Pillar 4 equivalent-mutant
    auto-skipping (`<` → `<=`) inside a surrounding context `C = pair(x, □)`. -/
def clampMax10Expr : Expr :=
  .ite (.intLt (.var 0) litTenInRange) (.var 0) litTenInRange

/-- Returns `(x, min(x, 10))` so the law predicate verifies BOTH `y ≤ 10` and `y ≤ x`
    (demonstrating why mutation testing catches weak specs and forces strong ones!). -/
def clampSpecExpr : Expr :=
  .pair (.var 0) clampMax10Expr

/-- Postcondition for `clampSpecExpr`: `y ≤ 10 ∧ y ≤ x`. -/
def clampSpecPred : Val → Bool
  | .pair (.int x) (.int y) => decide (y ≤ 10) && decide (y ≤ x)
  | _                       => false

/-- `src/codec.sound.ts`-style program from `DESIGN.md`:
    declares an unchecked `SortedList.seal` and an infinite-domain `roundTripLaw`,
    so `sound-ts axioms` accurately pinpoints ONLY those two functions under `[T]`. -/
def codecModuleProgram : Program :=
  { pureExports := []
    polyRenameExports := []
    intRangeExports := []
    sealedTryExports := []
    uncheckedSeals :=
      [{ name := "SortedList.seal"
         owner := "codec.sound.ts"
         sealName := "SortedList"
         argTy := .intRange 0 1000000
         innerTy := .prod (.intRange 0 1000000) (.intRange 0 1000000)
         builderBody := clampSpecExpr
         invariantPred := clampSpecPred
         testSuite := [.int 0, .int 20] }]
    finiteLaws := []
    infiniteLaws :=
      [{ name := "roundTripLaw"
         curMod := "codec.sound.ts"
         argTy := .intRange 0 1000000
         outTy := .prod (.intRange 0 1000000) (.intRange 0 1000000)
         lawBody := clampSpecExpr
         propPred := clampSpecPred
         testSuite := [.int 0, .int 20] }]
    effectExports := []
    mutantWaivers := [] }

def codecModuleSig : Signature := { externalDrivers := [] }

/-- `sound-ts axioms src/codec.sound.ts` reports ONLY the unchecked `.seal` and infinite `law`! -/
theorem codecModule_scoped_axioms :
    computeTrustAxioms codecModuleProgram codecModuleSig =
      { testingAxioms := ["SortedList.seal", "roundTripLaw"]
        externalAxioms := []
        mutantWaivers := [] } := rfl

theorem clampMax10_typed (m : ModuleId) :
    HasType m 0 [.intRange 0 1000000] clampMax10Expr (.intRange 0 1000000) := by
  unfold clampMax10Expr litTenInRange
  have h10 : isSafeInt53 10 := by unfold isSafeInt53 MAX_SAFE_INT MIN_SAFE_INT; omega
  have hsub : Interval.sub ⟨10, 10⟩ ⟨0, 1000000⟩ := by simp only [Interval.sub]; omega
  have hval : Interval.isValid53 ⟨0, 1000000⟩ := by
    simp only [Interval.isValid53, MIN_SAFE_INT, MAX_SAFE_INT]; omega
  have hten : HasType m 0 [.intRange 0 1000000] (.intSeal 0 1000000 (.intLit 10)) (.intRange 0 1000000) :=
    .intSeal (.intLit h10) hval hsub
  exact .ite (.intLt (.var rfl) hten) (.var rfl) hten

/-- Mechanical proof that `clampSpecExpr` (`(x, min(x, 10))`) genuinely passes `SoundTsVerify`:
    - Mutant 1 (`(x, x)`) is KILLED by `x = 20` (`20 ≤ 10` is `false`);
    - Mutant 2 (`(x, 10)`) is KILLED by `x = 0` (`10 ≤ 0` is `false`);
    - Mutant 3 (`(x, if x <= 10 then x else 10)`) is AUTO-SKIPPED by Pillar 4
      (`isProvablyEquiv`) inside non-trivial surrounding context `C = ExprCtx.pairR (.var 0) .hole`! -/
theorem clampSpec_verify_passes (m : ModuleId) :
    let S : List Val := [.int 0, .int 20]
    let outTy : Ty := .prod (.intRange 0 1000000) (.intRange 0 1000000)
    (∀ x ∈ S, ∃ v, EvalTo [x] clampSpecExpr v ∧ clampSpecPred v = true) ∧
    (∀ f' ∈ singleMutants clampSpecExpr,
      MutantAutoSkippedByLean m (.intRange 0 1000000) outTy clampSpecExpr f' ∨
      ∃ x ∈ S, ∃ v', EvalTo [x] f' v' ∧ clampSpecPred v' = false) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨.pair (.int 0) (.int 0), ⟨6, rfl⟩, rfl⟩
    · exact ⟨.pair (.int 20) (.int 10), ⟨6, rfl⟩, rfl⟩
  · intro f' hf'
    simp only [clampSpecExpr, clampMax10Expr, litTenInRange, singleMutants, List.map,
               List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl | rfl
    · -- Mutant 1: `(x, x)` → killed by `x = 20`
      right
      exact ⟨.int 20, by simp, .pair (.int 20) (.int 20), ⟨4, rfl⟩, rfl⟩
    · -- Mutant 2: `(x, 10)` → killed by `x = 0`
      right
      exact ⟨.int 0, by simp, .pair (.int 0) (.int 10), ⟨4, rfl⟩, rfl⟩
    · -- Mutant 3: `(x, if x <= 10 then x else 10)` → auto-skipped by Pillar 4 in `pairR (.var 0) .hole`!
      left
      exact ⟨0, [.intRange 0 1000000], .intRange 0 1000000,
             .pairR (.var 0) .hole,
             clampMax10Expr,
             .ite (.intLe (.var 0) litTenInRange) (.var 0) litTenInRange,
             rfl, rfl,
             .pairR (.var rfl) .hole,
             clampMax10_typed m,
             rfl⟩

/-- Mechanical proof that `codecModuleProgram` satisfies `SoundTsVerify` completely! -/
theorem codecModule_verify_passes : SoundTsVerify codecModuleProgram codecModuleSig := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl; cases hl
  · intro s hs
    simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact clampSpec_verify_passes "codec.sound.ts"
  · intro l hl
    simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    exact clampSpec_verify_passes "codec.sound.ts"

/-- Machine-checked universal soundness of `clampSpecExpr` (`(x, min(x, 10))`):
    for EVERY `x ∈ [0, 1_000_000]`, `clampSpecExpr` evaluates cleanly and satisfies `clampSpecPred`. -/
theorem clampSpec_holds_universally :
    ∀ x : Val, ValHasType x (.intRange 0 1000000) →
      ∃ v : Val, EvalTo [x] clampSpecExpr v ∧ clampSpecPred v = true := by
  intro x hx
  cases x with
  | int n =>
    simp only [ValHasType, ValRel] at hx
    rcases hx with ⟨_, hlo, hhi, _⟩
    by_cases hlt : n < 10
    · refine ⟨.pair (.int n) (.int n), ⟨6, ?_⟩, ?_⟩
      · have hltB : decide (n < 10) = true := decide_eq_true hlt
        simp only [clampSpecExpr, clampMax10Expr, litTenInRange, eval,
                   EvalResult.andThen, checkInt53, isSafeInt53Bool, MIN_SAFE_INT, MAX_SAFE_INT]
        simp [hltB]
      · simp only [clampSpecPred, Bool.and_eq_true, decide_eq_true_eq]
        omega
    · refine ⟨.pair (.int n) (.int 10), ⟨6, ?_⟩, ?_⟩
      · have hltB : decide (n < 10) = false := decide_eq_false hlt
        simp only [clampSpecExpr, clampMax10Expr, litTenInRange, eval,
                   EvalResult.andThen, checkInt53, isSafeInt53Bool, MIN_SAFE_INT, MAX_SAFE_INT]
        simp [hltB]
      · simp only [clampSpecPred, Bool.and_eq_true, decide_eq_true_eq]
        omega
  | _ => simp [ValHasType, ValRel] at hx

/-- Machine-checked consistency (satisfiability) theorem for `ProgramTestingAdequate`:
    `codecModuleProgram`'s scoped `[T]` hypothesis bundle is genuinely PROVABLE in Lean
    with ZERO assumptions — proving mathematically that our `ProgramTestingAdequate` formulation
    is non-vacuous and NOT inconsistent (`¬ (ProgramTestingAdequate codecModuleProgram → False)`). -/
theorem codecModule_testingHypotheses_consistent :
    ProgramTestingAdequate codecModuleProgram := by
  refine ⟨?_, ?_⟩
  · intro s hs _ _ _
    simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact clampSpec_holds_universally
  · intro l hl _ _ _
    simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    exact clampSpec_holds_universally

/-- Negative counterexample: hidden backdoor `if x === 777777 then 0 else x` produces a mutant
    (`.var 0`) that is NOT provably equivalent AND SURVIVES test suite `[0, 1, 20]`! -/
def backdoorExpr : Expr :=
  .ite (.intEq (.var 0) (.intLit 777777)) (.intLit 0) (.var 0)

theorem backdoor_mutant_survives_and_not_skipped :
    .var 0 ∈ singleMutants backdoorExpr ∧
    isProvablyEquiv backdoorExpr (.var 0) = false ∧
    ∀ x ∈ ([.int 0, .int 1, .int 20] : List Val),
      eval 5 [x] (.var 0) = eval 5 [x] backdoorExpr := by
  refine ⟨by simp [backdoorExpr, singleMutants], rfl, ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

end SoundTs
