import SoundTs

/-!
# SoundTsTest — Mechanical Verification Suite & `#print axioms` Audit

This executable test module verifies:
1. `#print axioms` on ALL 5 unconditional foundation theorems, BOTH top-level composition
   theorems (`soundts_compiler_soundness`, `soundts_pure_type_closed_zero_T`), and Phase 2
   kernel soundness bridges (`checkIntervalTerm_sound`, `EffectProgIR.toEffectProg_wellFormed`) —
   confirming ONLY Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) appear
   (ZERO `sorryAx`, ZERO custom axioms!).
2. Concrete end-to-end machine-checked proofs for BOTH positive cases (zero-`[T]` `taskModuleProgram`,
   scoped-`[T]` `codecModuleProgram`) and negative counterexamples (too-tight `IntRange`,
   intermediate 53-bit overflow, external `Sealed` forgery, hidden backdoor mutant,
   non-equivalent `< vs <=`, failing finite predicate).
3. Executable runtime tests (`main`) running `inferInterval`, `eval`, `runSteps` under multiple
   adversarial schedules and hostile worlds (including failing `acquire` and nested `race` inside
   `bracket` `release`), `isProvablyEquiv`, `enumFinite`, `FiniteDomain.enumerate`, and
   `computeTrustAxioms`.
-/

open SoundTs

/-! ### 1. Compile-Time `#print axioms` Audit (Core Pillars + Layer 2 + Kernel Bridges) -/

-- Pillar 1: Relational Parametricity & Corollaries
#print axioms SoundTs.hasType_unique
#print axioms SoundTs.relational_parametricity_ctx
#print axioms SoundTs.relational_parametricity
#print axioms SoundTs.pure_total_soundness
#print axioms SoundTs.sealed_unforgeability
#print axioms SoundTs.trySeal_runtime_invariant
#print axioms SoundTs.free_theorem_polymorphic_id

-- Pillar 2: 53-bit Arbitrary-Precision Interval Arithmetic
#print axioms SoundTs.interval53_soundness
#print axioms SoundTs.inferBool_and_interval_hasType
#print axioms SoundTs.inferInterval_sound

-- Pillar 3: 5-Primitive Effect Structured Concurrency & Bracket Resource Safety
#print axioms SoundTs.effect_structured_concurrency
#print axioms SoundTs.effect_allExternalCallsDeclared

-- Pillar 4: Equivalent-Mutant Local Checker & Contextual Congruence
#print axioms SoundTs.equiv_mutant_contextual_sound

-- Pillar 5: Finite-Domain Exhaustive Verification (ZERO `h_T`)
#print axioms SoundTs.finite_domain_exhaustive_sound
#print axioms SoundTs.finite_law_exhaustive_sound

-- Layer 2: Top-Level Composition & Anti-Cheating Theorems
#print axioms SoundTs.testingObligation_holds_for_finite_without_assumption
#print axioms SoundTs.soundts_compiler_soundness
#print axioms SoundTs.soundts_pure_type_closed_zero_T

-- Phase 2 Kernel Soundness Bridges
#print axioms SoundTs.Kernel.checkIntervalTerm_sound
#print axioms SoundTs.Kernel.EffectProgIR.toEffectProg_wellFormed

-- 3-Layer Architecture Hypothesis Proofs & Counterexamples
#print axioms SoundTs.Layered.adding_solver_monotonically_reduces_T
#print axioms SoundTs.Layered.unsound_layer1_breaks_soundness
#print axioms SoundTs.Layered.layered_soundness
#print axioms SoundTs.Layered.layer0_standalone_sound
#print axioms SoundTs.Layered.layer1_full_discharge_zero_T
#print axioms SoundTs.Layered.adversarial_layer2_blocked_by_gate
#print axioms SoundTs.Layered.unified_sealed_isolation_and_zero_T_opaque
#print axioms SoundTs.Layered.free_theorem_polymorphic_bool
#print axioms SoundTs.Layered.isArray_impossible_in_layer0
#print axioms SoundTs.Layered.effect_gen_desugars_to_fold

/-! ### 2. Concrete Flagship Examples & End-to-End Positive / Negative Proofs -/

namespace SoundTsTest

/-! #### Pillar 1 Example: `renameTask<Id, Owner>` Free Theorem -/

/-- `∀ Id, Owner. ((Id × (Owner × Str)) × Str) → (Id × (Owner × Str))`. -/
def renameTaskTy : Ty :=
  .forallT (.forallT
    (.arrow
      (.prod (.prod (.tvar 1) (.prod (.tvar 0) .str)) .str)
      (.prod (.tvar 1) (.prod (.tvar 0) .str))))

def renameTaskImpl : Expr :=
  .tlam (.tlam
    (.lam (.prod (.prod (.tvar 1) (.prod (.tvar 0) .str)) .str)
      (.pair (.fst (.fst (.var 0)))
        (.pair (.fst (.snd (.fst (.var 0)))) (.snd (.var 0))))))

theorem renameTaskImpl_typed (curMod : ModuleId) :
    HasType curMod 0 [] renameTaskImpl renameTaskTy :=
  .tlam (.tlam (.lam (by simp only [TyWF]; trivial)
    (.pair (.fst (.fst (.var rfl)))
      (.pair (.fst (.snd (.fst (.var rfl)))) (.snd (.var rfl))))))

/-- Flagship Free Theorem: ANY Mini-TS function of type `renameTaskTy` MUST return the exact
    input `id` and `ownerId` unchanged! -/
theorem renameTask_preserves_id_and_owner
    {curMod : ModuleId} {f : Expr}
    (ht : HasType curMod 0 [] f renameTaskTy)
    (idVal ownerVal : Val) (oldTitle newTitle : String) :
    ∃ (cEnv : ValEnv) (cBody : Expr) (outTitle : String),
      EvalTo [] (.tapp (.tapp f .str) .str) (.clos cEnv cBody) ∧
      EvalTo
        (.pair (.pair idVal (.pair ownerVal (.str oldTitle))) (.str newTitle) :: cEnv)
        cBody
        (.pair idVal (.pair ownerVal (.str outTitle))) := by
  let RId : Rel := fun v₁ v₂ => v₁ = idVal ∧ v₂ = idVal
  let ROwner : Rel := fun v₁ v₂ => v₁ = ownerVal ∧ v₂ = ownerVal
  have henvEmpty : EnvRel (fun _ => True) emptyRelEnv [] [] [] := trivial
  rcases relational_parametricity (vis := fun _ => True) trivial ht henvEmpty with
    ⟨f₁, _, v₁, v₂, hf₁, hf₂, hrel⟩
  have heq : v₁ = v₂ := eval_deterministic hf₁ hf₂
  subst heq
  cases v₁ with
  | tclos tEnv₁ tBody₁ =>
      rcases hrel RId with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      have heqw : w₁ = w₂ := eval_deterministic hg₁ hg₂
      subst heqw
      cases w₁ with
      | tclos tEnv₂ tBody₂ =>
          rcases hw ROwner with ⟨k₁, k₂, u₁, u₂, hk₁, hk₂, hu⟩
          have hequ : u₁ = u₂ := eval_deterministic hk₁ hk₂
          subst hequ
          cases u₁ with
          | clos cEnv cBody =>
              let arg := Val.pair (.pair idVal (.pair ownerVal (.str oldTitle))) (.str newTitle)
              have harg : ValRel (fun _ => True) (consRel ROwner (consRel RId emptyRelEnv))
                  (.prod (.prod (.tvar 1) (.prod (.tvar 0) .str)) .str) arg arg := by
                refine ⟨⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩, rfl⟩
              rcases hu arg arg harg with ⟨r₁f, r₂f, res₁, res₂, hr₁f, hr₂f, hres⟩
              have heqres : res₁ = res₂ := eval_deterministic hr₁f hr₂f
              subst heqres
              cases res₁ with
              | pair outId rest =>
                  cases rest with
                  | pair outOwner outT =>
                      cases outT with
                      | str outTitle =>
                          rcases hres with ⟨⟨hid, _⟩, ⟨⟨hown, _⟩, _⟩⟩
                          subst hid; subst hown
                          have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
                          have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
                          have ht1 : eval (max f₁ g₁ + 1) [] (.tapp f .str) =
                              .ok (.tclos tEnv₂ tBody₂) := by
                            simp [eval, hm1a, hm1b, EvalResult.andThen]
                          have hm2a := eval_mono (Nat.le_max_left (max f₁ g₁ + 1) k₁) ht1
                          have hm2b := eval_mono (Nat.le_max_right (max f₁ g₁ + 1) k₁) hk₁
                          refine ⟨cEnv, cBody, outTitle, ⟨max (max f₁ g₁ + 1) k₁ + 1, ?_⟩, ⟨r₁f, hr₁f⟩⟩
                          simp [eval, hm2a, hm2b, EvalResult.andThen]
                      | _ => cases hres.2.2
                  | _ => cases hres.2
              | _ => cases hres
          | _ => cases hu
      | _ => cases hw
  | _ => cases hrel

/-! #### Pillar 2 Examples: `calcTotal` & Intermediate 53-bit Overflow -/

def tyPrice : Ty := .intRange 0 100000
def tyQty : Ty := .intRange 0 1000
def tyShipping : Ty := .intRange 0 10000
def tyOrderTotal : Ty := .intRange 0 1000000000

def calcTotalCtx : TyCtx := [tyShipping, tyQty, tyPrice]

def calcTotalBody : Expr :=
  .intSeal 0 1000000000 (.intAdd (.intMul (.var 2) (.var 1)) (.var 0))

theorem calcTotal_accepted :
    inferInterval calcTotalCtx calcTotalBody = some ⟨0, 1000000000⟩ := by
  decide

theorem calcTotal_sound (price qty shipping : Int)
    (hp : 0 ≤ price ∧ price ≤ 100000)
    (hq : 0 ≤ qty ∧ qty ≤ 1000)
    (hs : 0 ≤ shipping ∧ shipping ≤ 10000) :
    ∃ (fuel : Nat) (n : Int),
      eval fuel [.int shipping, .int qty, .int price] calcTotalBody = .ok (.int n) ∧
      0 ≤ n ∧ n ≤ 1000000000 := by
  have henv : EnvMatches [.int shipping, .int qty, .int price] calcTotalCtx := by
    refine ⟨⟨rfl, hs.1, hs.2, ?_⟩, ⟨rfl, hq.1, hq.2, ?_⟩, ⟨rfl, hp.1, hp.2, ?_⟩, trivial⟩ <;>
    (simp only [isSafeInt53, MIN_SAFE_INT, MAX_SAFE_INT]; omega)
  rcases inferInterval_sound calcTotal_accepted henv with ⟨fuel, n, hev, hlo, hhi, _⟩
  exact ⟨fuel, n, hev, hlo, hhi⟩

def calcTotalTooTight : Expr :=
  .intSeal 0 100000000 (.intAdd (.intMul (.var 2) (.var 1)) (.var 0))

theorem calcTotalTooTight_rejected :
    inferInterval calcTotalCtx calcTotalTooTight = none := by
  decide

def intermediateOverflowExpr : Expr :=
  .intSub (.intMul (.var 0) (.var 0)) (.intMul (.var 0) (.var 0))

theorem intermediateOverflow_rejected :
    inferInterval [.intRange 0 1000000000] intermediateOverflowExpr = none := by
  decide

/-! #### Pillar 3 Example: Nested `race` Inside `bracket` `release` -/

def nestedRaceInReleaseExample : EffectProg :=
  let okStrDec : Val → Option Val := fun v => match v with | .str s => some (.str s) | _ => none
  let unitDec : Val → Option Val := fun _ => some .unit
  let errStr : String → Val := fun msg => .str msg
  let fastBranch := EffectProg.ext "fast.op" .unit okStrDec errStr
  let releaseWithTimeout : Val → ExitCase → EffectProg := fun _ _ =>
    EffectProg.race
      (EffectProg.ext "close.timeout" .unit unitDec errStr)
      [EffectProg.ext "close.slowConn" .unit unitDec errStr]
  let bracketBranch :=
    EffectProg.bracket 42
      (EffectProg.ext "db.open" .unit okStrDec errStr)
      (fun _ => EffectProg.ext "db.slowQuery" .unit okStrDec errStr)
      releaseWithTimeout
  EffectProg.race fastBranch [bracketBranch]

theorem nestedRaceInRelease_wellFormed :
    EffectWellFormed .str .str nestedRaceInReleaseExample := by
  unfold nestedRaceInReleaseExample
  refine .race (.ext ?_ ?_) ?_
  · intro raw v h; cases raw <;> simp at h; subst h; exact rfl
  · intro msg; exact rfl
  · intro eff hm
    simp at hm; subst hm
    refine .bracket (resTy := .str) (.ext ?_ ?_) (fun _ _ => .ext ?_ ?_) (fun _ _ _ => .race (.ext ?_ ?_) ?_)
    · intro raw v h; cases raw <;> simp at h; subst h; exact rfl
    · intro msg; exact rfl
    · intro raw v h; cases raw <;> simp at h; subst h; exact rfl
    · intro msg; exact rfl
    · intro raw v h; simp at h; subst h; trivial
    · intro msg; exact rfl
    · intro e' hm'; simp at hm'; subst hm'
      exact .ext (fun _ v h => by simp at h; subst h; trivial) (fun _ => rfl)

theorem nestedRaceInRelease_always_safe
    (world : ResponsiveAdversarialWorld) (sched : Nat → Nat) :
    ∃ (steps : Nat) (out : FiberOutcome) (tr : ExecTrace),
      runSteps world sched 0 steps (initFiber world nestedRaceInReleaseExample) = .done out tr ∧
      ResultHasType out .str .str ∧
      AllSucceededAcquiresReleasedExactlyOnce tr ∧
      NoOrphanFibers (.done out tr) :=
  effect_structured_concurrency nestedRaceInRelease_wellFormed world sched

/-! #### Pillar 4 Examples: Equivalent vs Non-Equivalent Mutants -/

theorem min_lt_le_equiv :
    isProvablyEquiv
      (.ite (.intLt (.var 0) (.var 1)) (.var 0) (.var 1))
      (.ite (.intLe (.var 0) (.var 1)) (.var 0) (.var 1)) = true := rfl

theorem non_equiv_lt_le_rejected :
    isProvablyEquiv
      (.ite (.intLt (.var 0) (.var 1)) (.intLit 1) (.intLit 2))
      (.ite (.intLe (.var 0) (.var 1)) (.intLit 1) (.intLit 2)) = false := rfl

def backdoorExpr : Expr :=
  .ite (.intEq (.var 0) (.intLit 777777)) (.intLit 0) (.var 0)

theorem hidden_backdoor_not_equiv :
    isProvablyEquiv backdoorExpr (.var 0) = false := rfl

/-! #### Layer 2 Flagship Programs: `taskModuleProgram` (ZERO `[T]`) & `codecModuleProgram` (Scoped `[T]`) -/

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
      (EffectWellFormed.pureOk (okTy := .str) rfl)
      (fun _ _ => EffectWellFormed.fold (ok₁ := .str) (err₁ := .str)
        (EffectWellFormed.pureOk (okTy := .str) rfl)
        (fun _ hv => EffectWellFormed.pureOk hv)
        (fun _ he => EffectWellFormed.pureErr he))
      (fun _ _ _ => EffectWellFormed.pureOk (okTy := .unit) trivial)
  · exact .bracket .pure (fun _ => .fold .pure (fun _ => .pure) (fun _ => .pure)) (fun _ _ => .pure)

/-- `task.sound.ts`: ZERO `[T]`, ZERO `[E]`, ZERO `[W]`. -/
def taskModuleProgram : Program :=
  { pureExports :=
      [ { name := "renameTask", curMod := "task.sound.ts", paramCtx := [],
          body := renameTaskImpl, retTy := renameTaskTy }
      , { name := "calcTotal", curMod := "task.sound.ts", paramCtx := calcTotalCtx,
          body := calcTotalBody, retTy := tyOrderTotal,
          intervalCert := some ⟨0, 1000000000⟩ }
      , { name := "AuthorizedTask.trySeal", curMod := "task.sound.ts",
          paramCtx := [.intRange 0 1000],
          body := .trySealE "task.sound.ts" "AuthorizedTask" (.intRange 0 1000)
                    (.lam (.intRange 0 1000) (.intLe (.intLit 1) (.var 0))) (.var 0),
          retTy := .sum .unit (.sealed "task.sound.ts" "AuthorizedTask" (.intRange 0 1000)) } ]
    specObligations :=
      [ { name := "boolDoubleNegLaw", curMod := "task.sound.ts",
          argTy := .bool, outTy := .bool,
          body := .ite (.bNot (.bNot (.var 0))) (.var 0) (.bNot (.var 0)),
          pred := fun v => match v with | .bool true => true | _ => false,
          domain := .finite .bool } ]
    effectExports :=
      [ { name := "archiveWorkflow", okTy := .str, errTy := .str, prog := pureArchiveWorkflow } ]
    mutantWaivers := [] }

def taskModuleSig : Signature := { externalDrivers := [] }

theorem taskModule_zero_axioms :
    computeTrustAxioms taskModuleProgram taskModuleSig =
      { testingAxioms := [], externalAxioms := [], mutantWaivers := [] } := rfl

def litTenInRange : Expr :=
  .intSeal 0 1000000 (.intLit 10)

def clampMax10Expr : Expr :=
  .ite (.intLt (.var 0) litTenInRange) (.var 0) litTenInRange

def clampSpecExpr : Expr := .pair (.var 0) clampMax10Expr

def clampSpecPred : Val → Bool
  | .pair (.int x) (.int y) => decide (y ≤ 10) && decide (y ≤ x)
  | _ => false

theorem clampMax10_typed (curMod : ModuleId) :
    HasType curMod 0 [.intRange 0 1000000] clampMax10Expr (.intRange 0 1000000) := by
  have h10 : isSafeInt53 10 := by unfold isSafeInt53 MIN_SAFE_INT MAX_SAFE_INT; omega
  have h10range : HasType curMod 0 [.intRange 0 1000000] litTenInRange (.intRange 0 1000000) :=
    .intSeal (.intLit h10)
      (by simp only [Interval.isValid53, MIN_SAFE_INT, MAX_SAFE_INT]; omega)
      (by simp only [Interval.sub]; omega)
  exact .ite (.cmpBin (.var rfl) h10range) (.var rfl) h10range

/-- `codec.sound.ts`: scoped `[T]` on `SortedList.seal` & `roundTripLaw` (`suite = [0, 10, 100]`). -/
def codecModuleProgram : Program :=
  { pureExports := []
    specObligations :=
      [ { name := "SortedList.seal", curMod := "codec.sound.ts",
          argTy := .intRange 0 1000000, outTy := .prod (.intRange 0 1000000) (.intRange 0 1000000),
          body := clampSpecExpr, pred := clampSpecPred,
          domain := .tested [.int 0, .int 10, .int 100] }
      , { name := "roundTripLaw", curMod := "codec.sound.ts",
          argTy := .intRange 0 1000000, outTy := .prod (.intRange 0 1000000) (.intRange 0 1000000),
          body := clampSpecExpr, pred := clampSpecPred,
          domain := .tested [.int 0, .int 10, .int 100] } ]
    effectExports := []
    mutantWaivers := [] }

def codecModuleSig : Signature := { externalDrivers := [] }

theorem codecModule_scoped_axioms :
    computeTrustAxioms codecModuleProgram codecModuleSig =
      { testingAxioms := ["SortedList.seal", "roundTripLaw"],
        externalAxioms := [], mutantWaivers := [] } := rfl

theorem clampSpec_verify_passes :
    (∀ x ∈ ([.int 0, .int 10, .int 100] : List Val),
      ∃ v, EvalTo [x] clampSpecExpr v ∧ clampSpecPred v = true) ∧
    (∀ f' ∈ singleMutants clampSpecExpr,
      MutantAutoSkippedByLean "codec.sound.ts" (.intRange 0 1000000)
        (.prod (.intRange 0 1000000) (.intRange 0 1000000)) clampSpecExpr f' ∨
      ∃ x ∈ ([.int 0, .int 10, .int 100] : List Val),
        ∃ v', EvalTo [x] f' v' ∧ clampSpecPred v' = false) := by
  constructor
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨.pair (.int 0) (.int 0), ⟨5, rfl⟩, rfl⟩
    · exact ⟨.pair (.int 10) (.int 10), ⟨5, rfl⟩, rfl⟩
    · exact ⟨.pair (.int 100) (.int 10), ⟨5, rfl⟩, rfl⟩
  · intro f' hf'
    simp only [clampSpecExpr, clampMax10Expr, litTenInRange, singleMutants, List.map, List.append_nil,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl | rfl
    · right; exact ⟨.int 100, by simp, .pair (.int 100) (.int 100), ⟨5, rfl⟩, rfl⟩
    · right; exact ⟨.int 0, by simp, .pair (.int 0) (.int 10), ⟨5, rfl⟩, rfl⟩
    · left
      refine ⟨0, [.intRange 0 1000000], .intRange 0 1000000,
        .pair (.var 0) .hole, clampMax10Expr,
        .ite (.intLe (.var 0) litTenInRange) (.var 0) litTenInRange,
        rfl, rfl, ?_, clampMax10_typed "codec.sound.ts", rfl⟩
      exact .pair (.var rfl) (.hole rfl)

theorem codecModule_verify_passes : SoundTsVerify codecModuleProgram codecModuleSig :=
  { finiteVerified := fun o ho => by
      simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> trivial
    testedVerified := fun o ho => by
      simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> exact clampSpec_verify_passes }

theorem codecModule_testingHypotheses_consistent :
    ProgramTestingAdequate codecModuleProgram := by
  intro o ho
  simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;>
  · intro _ _ _ x hx
    cases x with
    | int n =>
        by_cases hlt : n < 10
        · refine ⟨.pair (.int n) (.int n), ⟨5, ?_⟩, ?_⟩
          · simp [clampSpecExpr, clampMax10Expr, litTenInRange, eval, evalLit, checkInt53, evalBinOp,
              EvalResult.andThen, CmpOp.eval, isSafeInt53Bool, MIN_SAFE_INT, MAX_SAFE_INT, hlt]
          · simp [clampSpecPred]; omega
        · refine ⟨.pair (.int n) (.int 10), ⟨5, ?_⟩, ?_⟩
          · simp [clampSpecExpr, clampMax10Expr, litTenInRange, eval, evalLit, checkInt53, evalBinOp,
              EvalResult.andThen, CmpOp.eval, isSafeInt53Bool, MIN_SAFE_INT, MAX_SAFE_INT, hlt]
          · simp [clampSpecPred]; omega
    | _ => cases hx

theorem backdoor_mutant_survives_and_not_skipped :
    ¬ isProvablyEquiv backdoorExpr (.var 0) = true ∧
    ∀ x ∈ ([.int 0, .int 10, .int 100] : List Val),
      ∃ v, EvalTo [x] backdoorExpr v ∧ EvalTo [x] (.var 0) v := by
  refine ⟨by decide, fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨.int 0, ⟨5, rfl⟩, ⟨5, rfl⟩⟩
  · exact ⟨.int 10, ⟨5, rfl⟩, ⟨5, rfl⟩⟩
  · exact ⟨.int 100, ⟨5, rfl⟩, ⟨5, rfl⟩⟩

/-! #### End-to-End Composition Proofs (`taskModuleProgram` & `codecModuleProgram`) -/

theorem authorizedTaskTrySeal_typed :
    HasType "task.sound.ts" 0 [.intRange 0 1000]
      (.trySealE "task.sound.ts" "AuthorizedTask" (.intRange 0 1000)
        (.lam (.intRange 0 1000) (.intLe (.intLit 1) (.var 0)))
        (.var 0))
      (.sum .unit (.sealed "task.sound.ts" "AuthorizedTask" (.intRange 0 1000))) := by
  have h1 : isSafeInt53 1 := by unfold isSafeInt53 MIN_SAFE_INT MAX_SAFE_INT; omega
  have hwf : TyWF 0 (.intRange 0 1000) := by
    simp only [TyWF, Interval.isValid53, MIN_SAFE_INT, MAX_SAFE_INT]; omega
  exact HasType.trySealE rfl hwf
    (.lam hwf (.cmpBin (.intLit h1) (.var rfl)))
    (.var rfl)

theorem boolDoubleNegLaw_typed :
    HasType "task.sound.ts" 0 [.bool]
      (.ite (.bNot (.bNot (.var 0))) (.var 0) (.bNot (.var 0)))
      .bool :=
  .ite (.bNot (.bNot (.var rfl))) (.var rfl) (.bNot (.var rfl))

def taskOracle : TscOracle := fun m Γ e τ =>
  (m == "task.sound.ts" && Γ == [] && e == renameTaskImpl && τ == renameTaskTy) ||
  (m == "task.sound.ts" && Γ == [.intRange 0 1000] &&
    e == (.trySealE "task.sound.ts" "AuthorizedTask" (.intRange 0 1000)
            (.lam (.intRange 0 1000) (.intLe (.intLit 1) (.var 0)))
            (.var 0)) &&
    τ == (.sum .unit (.sealed "task.sound.ts" "AuthorizedTask" (.intRange 0 1000)))) ||
  (m == "task.sound.ts" && Γ == [.bool] &&
    e == (.ite (.bNot (.bNot (.var 0))) (.var 0) (.bNot (.var 0))) &&
    τ == .bool)

theorem taskOracle_conforms : TscConformsToMiniTS taskOracle := by
  intro curMod Γ e τ h
  unfold taskOracle at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · exact renameTaskImpl_typed "task.sound.ts"
  · exact authorizedTaskTrySeal_typed
  · exact boolDoubleNegLaw_typed

theorem taskModule_end_to_end_zero_T (world : ResponsiveAdversarialWorld) :
    ProgramSatisfiesSignature world taskModuleProgram taskModuleSig := by
  have hcheck : SoundTsStaticCheck taskOracle taskModuleProgram taskModuleSig :=
    { pureChecked := fun p hp => by
        simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · rfl
        · exact ⟨rfl, calcTotal_accepted⟩
        · rfl
      specChecked := fun o ho => by
        simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; exact ⟨rfl, trivial⟩
      effectChecked := fun e he => by
        simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact pureArchiveWorkflow_wellFormed }
  have hfin : SoundTsFiniteVerify taskModuleProgram := by
    intro o ho
    simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho
    intro v hv
    simp only [enumFinite, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨.bool true, ⟨5, rfl⟩, rfl⟩
    · exact ⟨.bool true, ⟨5, rfl⟩, rfl⟩
  exact soundts_pure_type_closed_zero_T
    taskModuleProgram taskModuleSig
    taskOracle_conforms rfl rfl hcheck hfin

def codecOracle : TscOracle := fun m Γ e τ =>
  m == "codec.sound.ts" &&
  Γ == [.intRange 0 1000000] &&
  e == clampSpecExpr &&
  τ == .prod (.intRange 0 1000000) (.intRange 0 1000000)

theorem codecOracle_conforms : TscConformsToMiniTS codecOracle := by
  intro curMod Γ e τ h
  unfold codecOracle at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  exact .pair (.var rfl) (clampMax10_typed "codec.sound.ts")

theorem codecModule_end_to_end
    (world : ResponsiveAdversarialWorld)
    (h_T : ProgramTestingAdequate codecModuleProgram) :
    ProgramSatisfiesSignature world codecModuleProgram codecModuleSig := by
  have hE : AtomicExternalDriversValid world codecModuleSig := fun _ h => by cases h
  have hcheck : SoundTsStaticCheck codecOracle codecModuleProgram codecModuleSig :=
    { pureChecked := fun _ h => by cases h
      specChecked := fun o ho => by
        simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> exact ⟨rfl, .prod (.intRange _ _) (.intRange _ _)⟩
      effectChecked := fun _ h => by cases h }
  exact soundts_compiler_soundness
    codecModuleProgram codecModuleSig
    codecOracle_conforms h_T hE hcheck codecModule_verify_passes

theorem codecModule_end_to_end_concrete (world : ResponsiveAdversarialWorld) :
    ProgramSatisfiesSignature world codecModuleProgram codecModuleSig :=
  codecModule_end_to_end world codecModule_testingHypotheses_consistent

/-! #### Negative Counterexample Proofs -/

theorem negative_intermediate_overflow_runtime :
    inferInterval [.intRange 0 1000000000] intermediateOverflowExpr = none ∧
    eval 5 [.int 1000000000] intermediateOverflowExpr = .overflow :=
  ⟨intermediateOverflow_rejected, rfl⟩

theorem negative_external_sealed_forgery_impossible
    (e : Expr)
    (ht : HasType "attacker.sound.ts" 0 [] e (.sealed "task.sound.ts" "AuthorizedTask" (.intRange 0 1000))) :
    False :=
  sealed_unforgeability (ρ := []) (by decide) ht trivial

theorem negative_non_equiv_lt_le_diverges :
    let e₁ := Expr.ite (.intLt (.var 0) (.var 1)) (.intLit 1) (.intLit 2)
    let e₂ := Expr.ite (.intLe (.var 0) (.var 1)) (.intLit 1) (.intLit 2)
    isProvablyEquiv e₁ e₂ = false ∧
    eval 5 [.int 5, .int 5] e₁ = .ok (.int 2) ∧
    eval 5 [.int 5, .int 5] e₂ = .ok (.int 1) :=
  ⟨non_equiv_lt_le_rejected, rfl, rfl⟩

def finiteRange03Witness : FiniteTyWitness (.intRange 0 3) :=
  .intRange 0 3 (by simp only [Interval.isValid53, MIN_SAFE_INT, MAX_SAFE_INT]; omega)

theorem negative_finite_counterexample_caught :
    let buggyPred : Val → Bool := fun v => match v with | .int n => decide (n < 3) | _ => false
    (enumFinite finiteRange03Witness).all buggyPred = false := rfl

end SoundTsTest

-- Additional `#print axioms` checks on flagship example theorems
#print axioms SoundTsTest.renameTask_preserves_id_and_owner
#print axioms SoundTsTest.nestedRaceInRelease_always_safe
#print axioms SoundTsTest.codecModule_testingHypotheses_consistent
#print axioms SoundTsTest.taskModule_end_to_end_zero_T
#print axioms SoundTsTest.codecModule_end_to_end_concrete

/-! ### 3. Executable Runtime Self-Tests (`sound-ts-test`) -/

private def check (label : String) (cond : Bool) : IO Unit := do
  if cond then
    IO.println s!"[PASS] {label}"
  else
    throw (IO.userError s!"[FAIL] {label}")

private def hostileWorldFastRace : ResponsiveAdversarialWorld :=
  { normalLatency := fun id _ =>
      if id == "fast.op" then 1
      else if id == "db.open" then 1
      else if id == "close.timeout" then 1
      else 5
    abortLatency := fun _ _ => 1
    outcome := fun id _ =>
      if id == "fast.op" then .rawReturn (.str "fast_winner")
      else if id == "db.open" then .rawReturn (.str "conn_handle")
      else if id == "db.slowQuery" then .hostileThrow "unexpected_raw_js_crash"
      else .rawReturn .unit
    abortMessage := fun id _ => s!"aborted:{id}" }

private def hostileWorldFailedAcquire : ResponsiveAdversarialWorld :=
  { normalLatency := fun _ _ => 1
    abortLatency := fun _ _ => 1
    outcome := fun id _ =>
      if id == "db.open" then .hostileThrow "ECONNREFUSED"
      else .rawReturn (.str "ok")
    abortMessage := fun id _ => s!"aborted:{id}" }

private def verifyEffectRun
    (label : String)
    (world : ResponsiveAdversarialWorld)
    (eff : EffectProg)
    (sched : Nat → Nat)
    (maxSteps : Nat)
    (expectZeroAcquires : Bool := false) : IO Unit := do
  let finalFiber := runSteps world sched 0 maxSteps (initFiber world eff)
  match finalFiber with
  | .done out tr =>
      let acq := countAcquireOk 42 tr
      let rel := countReleaseDone 42 tr
      let notCancelled := match out with | .cancelled => false | _ => true
      let zeroOk := !expectZeroAcquires || (acq == 0 && rel == 0)
      check s!"{label} (acq={acq}, rel={rel}, events={tr.length})"
        (notCancelled && rel == acq && zeroOk)
  | _ =>
      check s!"{label} (did not converge in {maxSteps} steps)" false

def main : IO Unit := do
  IO.println "=== SoundTS Phase 1 Mechanical Verification Suite ==="

  -- 1. Pillar 1: renameTask runtime check & derived trySeal runtime predicate
  let taskArg := Val.pair (.pair (.str "task-123") (.pair (.str "owner-42") (.str "Old"))) (.str "New")
  let renameApp :=
    match eval 10 [] (.tapp (.tapp SoundTsTest.renameTaskImpl .str) .str) with
    | .ok (.clos cEnv cBody) => eval 10 (taskArg :: cEnv) cBody
    | other => other
  let renameOk :=
    match renameApp with
    | .ok (.pair (.str "task-123") (.pair (.str "owner-42") (.str "New"))) => true
    | _ => false
  check "Pillar 1: renameTask preserves id & ownerId while updating title" renameOk

  let trySealExpr :=
    Expr.trySealE "task.sound.ts" "AuthorizedTask" (.intRange 0 1000)
      (.lam (.intRange 0 1000) (.intLe (.intLit 1) (.var 0)))
      (.var 0)
  let trySealValid :=
    match eval 10 [.int 10] trySealExpr with
    | .ok (.inr (.sealedVal "task.sound.ts" "AuthorizedTask" (.int 10))) => true
    | _ => false
  let trySealInvalid :=
    match eval 10 [.int 0] trySealExpr with
    | .ok (.inl .unit) => true
    | _ => false
  check "Pillar 1: derived trySealE accepts valid input & rejects invalid input at runtime"
    (trySealValid && trySealInvalid)

  -- 2. Pillar 2: 53-bit Interval Arithmetic (positive + negative)
  check "Pillar 2: calcTotal statically accepted in [0, 1_000_000_000]"
    (inferInterval SoundTsTest.calcTotalCtx SoundTsTest.calcTotalBody == some ⟨0, 1000000000⟩)
  let calcValOk :=
    match eval 10 [.int 500, .int 3, .int 1200] SoundTsTest.calcTotalBody with
    | .ok (.int 4100) => true
    | _ => false
  check "Pillar 2: calcTotal(1200, 3, 500) evaluates to 4100 without overflow" calcValOk
  check "Pillar 2 (negative): calcTotalTooTight statically rejected"
    (inferInterval SoundTsTest.calcTotalCtx SoundTsTest.calcTotalTooTight == none)
  check "Pillar 2 (negative): intermediate 53-bit overflow statically rejected"
    (inferInterval [.intRange 0 1000000000] SoundTsTest.intermediateOverflowExpr == none)
  let overflowRuntimeOk :=
    match eval 10 [.int 1000000000] SoundTsTest.intermediateOverflowExpr with
    | .overflow => true
    | _ => false
  check "Pillar 2 (negative): (10^9 * 10^9) - (10^9 * 10^9) hits EvalResult.overflow at runtime"
    overflowRuntimeOk

  -- 3. Pillar 3: Effect structured concurrency under multiple adversarial schedules
  verifyEffectRun "Pillar 3: nestedRaceInRelease (sched t => 0)"
    hostileWorldFastRace SoundTsTest.nestedRaceInReleaseExample (fun _ => 0) 100
  verifyEffectRun "Pillar 3: nestedRaceInRelease (sched t => 1)"
    hostileWorldFastRace SoundTsTest.nestedRaceInReleaseExample (fun _ => 1) 100
  verifyEffectRun "Pillar 3: nestedRaceInRelease (sched t => t)"
    hostileWorldFastRace SoundTsTest.nestedRaceInReleaseExample (fun t => t) 100
  verifyEffectRun "Pillar 3: nestedRaceInRelease (sched t => t * 7 + 3)"
    hostileWorldFastRace SoundTsTest.nestedRaceInReleaseExample (fun t => t * 7 + 3) 100

  let failedAcquireBracket : EffectProg :=
    EffectProg.bracket 42
      (EffectProg.ext "db.open" .unit (fun v => match v with | .str s => some (.str s) | _ => none) (fun m => .str m))
      (fun _ => EffectProg.pure (.ok (.str "used")))
      (fun _ _ => EffectProg.pure (.ok .unit))
  verifyEffectRun "Pillar 3: failed acquire runs release 0 times"
    hostileWorldFailedAcquire failedAcquireBracket (fun t => t) 50 (expectZeroAcquires := true)

  -- 4. Pillar 4: Equivalent-mutant local checker (positive + negative)
  check "Pillar 4: min(a, b) `<` vs `<=` accepted as provably equivalent"
    (isProvablyEquiv
      (.ite (.intLt (.var 0) (.var 1)) (.var 0) (.var 1))
      (.ite (.intLe (.var 0) (.var 1)) (.var 0) (.var 1)))
  check "Pillar 4: De Morgan `!(a && b)` vs `!a || !b` accepted"
    (isProvablyEquiv
      (.bNot (.bAnd (.var 0) (.var 1)))
      (.bOr (.bNot (.var 0)) (.bNot (.var 1))))
  check "Pillar 4: empty-list `listMap` fast-path removal accepted"
    (isProvablyEquiv
      (.ite (.isEmpty (.var 0)) (.listNil .bool) (.listMap (.var 1) (.var 0)))
      (.listMap (.var 1) (.var 0)))
  check "Pillar 4 (negative): hidden backdoor `if x === 777777 then 0 else x` NOT skipped"
    (!isProvablyEquiv SoundTsTest.backdoorExpr (.var 0))
  check "Pillar 4 (negative): non-equivalent `if a < b then 1 else 2` vs `<=` NOT skipped"
    (!isProvablyEquiv
      (.ite (.intLt (.var 0) (.var 1)) (.intLit 1) (.intLit 2))
      (.ite (.intLe (.var 0) (.var 1)) (.intLit 1) (.intLit 2)))

  -- 5. Pillar 5 + Unified Kernel `FiniteDomain.enumerate`
  let compWitness : FiniteTyWitness (.prod .bool (.intRange 0 2)) :=
    .prod .bool (.intRange 0 2 (by simp only [Interval.isValid53, MIN_SAFE_INT, MAX_SAFE_INT]; omega))
  let allVals := enumFinite compWitness
  check s!"Pillar 5: enumFinite (Bool × IntRange(0,2)) has exact cardinality 6 (got {allVals.length})"
    (allVals.length == 6)
  let kernelDom : SoundTs.Kernel.FiniteDomain :=
    .product [.bool, .intRange 0 2 (by simp only [Interval.isValid53, MIN_SAFE_INT, MAX_SAFE_INT]; omega)]
  check s!"Kernel FiniteDomain.enumerate produces exact 6 tuples (got {kernelDom.enumerate.length})"
    (kernelDom.enumerate.length == 6 && kernelDom.cardinality == 6)
  let unionDom : SoundTs.Kernel.FiniteDomain :=
    .union [.empty, .singleton (.str "open"), .singleton (.int 1), .bool]
  check s!"Kernel FiniteDomain.enumerate on union/empty/singleton/bool has exact cardinality 4 (got {unionDom.enumerate.length})"
    (unionDom.enumerate.length == 4 && unionDom.cardinality == 4)
  let sampleLaw : SoundTs.Kernel.CoreLaw :=
    { name := "modeLaw",
      fnTy := some (.fn [([.union [.strLit "a", .strLit "b"], .prim "boolean"], .prim "boolean")]) }
  let builtDom := SoundTs.Kernel.buildLawFiniteDomain [] sampleLaw
  let builtOk := match builtDom with
    | some d => d.cardinality == 4 && d.enumerate.length == 4
    | none   => false
  check "Kernel buildLawFiniteDomain -> FiniteDomain.enumerate on Mode x Boolean produces 4 tuples" builtOk

  -- Zero-arg fn, generic type-param, opaque vs predicate-bearing Sealed, empty-factor checkCappedProd
  let zeroFnLaw : SoundTs.Kernel.CoreLaw :=
    { name := "zeroFnLaw", fnTy := some (.fn [([], .prim "boolean")]) }
  let nonFnLaw : SoundTs.Kernel.CoreLaw :=
    { name := "nonFnLaw", fnTy := some (.prim "string") }
  let polyFnLaw : SoundTs.Kernel.CoreLaw :=
    { name := "polyFnLaw", fnTy := some (.fn [([.tparam none], .prim "boolean")]) }
  let opaqueBrandMod : SoundTs.Kernel.CoreModule :=
    { filePath := "b.sound.ts", imports := [], bodies := [],
      sealedDecls := [{ name := "SavedFlag", hasPred := false }, { name := "OnlyTrue", hasPred := true }],
      intRangeDecls := [], externalNames := [], lawDecls := [], waivers := [] }
  let opaqueSealedLaw : SoundTs.Kernel.CoreLaw :=
    { name := "opaqueSealedLaw",
      fnTy := some (.fn [([.sealed ["SavedFlag"] (.prim "boolean")], .prim "boolean")]) }
  let predSealedLaw : SoundTs.Kernel.CoreLaw :=
    { name := "predSealedLaw",
      fnTy := some (.fn [([.sealed ["OnlyTrue"] (.prim "boolean")], .prim "boolean")]) }
  let emptyAfterLargeLaw : SoundTs.Kernel.CoreLaw :=
    { name := "emptyAfterLargeLaw",
      fnTy := some (.fn [([.intRange ["R"] 0 99, .intRange ["R"] 0 99, .never], .prim "boolean")]) }
  let zeroFnOk := match SoundTs.Kernel.buildLawFiniteDomain [] zeroFnLaw with
    | some d => d.cardinality == 1 && d.enumerate.length == 1
    | none   => false
  check "Kernel buildLawFiniteDomain resolves zero-arg fn to finite cardinality 1" zeroFnOk
  check "Kernel buildLawFiniteDomain fails closed (none) on non-fn value"
    (SoundTs.Kernel.buildLawFiniteDomain [] nonFnLaw).isNone
  check "Kernel buildLawFiniteDomain fails closed (none) on generic type parameter"
    (SoundTs.Kernel.buildLawFiniteDomain [] polyFnLaw).isNone
  check "Kernel buildLawFiniteDomain unwraps predicate-free opaque Sealed(name) brand"
    ((SoundTs.Kernel.buildLawFiniteDomain [opaqueBrandMod] opaqueSealedLaw).map (·.cardinality) == some 2)
  check "Kernel buildLawFiniteDomain fails closed (none) on predicate-bearing Sealed brand"
    (SoundTs.Kernel.buildLawFiniteDomain [opaqueBrandMod] predSealedLaw).isNone
  let emptyFactorOk := match SoundTs.Kernel.buildLawFiniteDomain [] emptyAfterLargeLaw with
    | some d => d.cardinality == 0 && d.enumerate.isEmpty
    | none   => false
  check "Kernel checkCappedProd short-circuits 0-cardinality never factor after 100x100 product" emptyFactorOk
  let validProp : Val → Bool := fun v =>
    match v with
    | .pair (.bool _) (.int n) => decide (0 ≤ n && n ≤ 2)
    | _ => false
  let buggyProp : Val → Bool := fun v =>
    match v with
    | .pair (.bool _) (.int n) => decide (n < 2)
    | _ => false
  check "Pillar 5: valid predicate passes all 6 enumerated values" (allVals.all validProp)
  check "Pillar 5 (negative): buggy predicate `n < 2` caught by enumeration" (!allVals.all buggyProp)

  -- 6. Layer 2: `computeTrustAxioms` (`sound-ts axioms`) contrast
  let taskAx := computeTrustAxioms SoundTsTest.taskModuleProgram SoundTsTest.taskModuleSig
  let codecAx := computeTrustAxioms SoundTsTest.codecModuleProgram SoundTsTest.codecModuleSig
  check "Layer 2: task.sound.ts reports ZERO [T], ZERO [E], ZERO [W]"
    (taskAx.testingAxioms.isEmpty && taskAx.externalAxioms.isEmpty && taskAx.mutantWaivers.isEmpty)
  check "Layer 2: codec.sound.ts reports scoped [T] = [SortedList.seal, roundTripLaw]"
    (codecAx.testingAxioms == ["SortedList.seal", "roundTripLaw"] && codecAx.externalAxioms.isEmpty)

  -- 7. Formal Tightening & Phase 3 Readiness Checks (`.ite` interval join, named FiniteVal records, C7 BFS dedup)
  let iteIv := inferInterval [.intRange 0 100, .intRange 50 200]
    (.ite (.binOp (.cmp .lt) (.var 0) (.var 1)) (.var 0) (.var 1))
  check "Pillar 2: inferInterval joins `.ite` branches to exact [0, 200]"
    (iteIv == some ⟨0, 200⟩)
  let recDom : SoundTs.Kernel.FiniteDomain :=
    .record [("a", .bool), ("b", .union [.singleton .null, .singleton .undef])]
  check "Phase 3 FiniteDomain.record preserves field names & distinguishes null vs undef"
    (recDom.cardinality == 4 && recDom.enumerate.length == 4 &&
     recDom.enumerate.any (· == .record [("a", .bool true), ("b", .null)]) &&
     recDom.enumerate.any (· == .record [("a", .bool false), ("b", .undef)]))
  let dupImpModC : SoundTs.Kernel.CoreModule :=
    { filePath := "c.sound.ts", imports := [], bodies := [],
      sealedDecls := [], intRangeDecls := [], externalNames := ["db.query"], lawDecls := [], waivers := [] }
  let dupImpModB : SoundTs.Kernel.CoreModule :=
    { filePath := "b.sound.ts",
      imports := [{ resolvedFile := "c.sound.ts", resolvedKind := "sound-file" }],
      bodies := [], sealedDecls := [], intRangeDecls := [], externalNames := [], lawDecls := [], waivers := [] }
  let dupImpModA : SoundTs.Kernel.CoreModule :=
    { filePath := "a.sound.ts",
      imports :=
        [ { resolvedFile := "b.sound.ts", resolvedKind := "sound-file" }
        , { resolvedFile := "b.sound.ts", resolvedKind := "sound-file" }
        , { resolvedFile := "b.sound.ts", resolvedKind := "sound-file" }
        , { resolvedFile := "b.sound.ts", resolvedKind := "sound-file" } ],
      bodies := [], sealedDecls := [], intRangeDecls := [], externalNames := [], lawDecls := [], waivers := [] }
  let dupAx := SoundTs.Kernel.computeTransitiveAxioms [dupImpModA, dupImpModB, dupImpModC] dupImpModA
  check "C7: duplicate imports never exhaust BFS fuel or drop transitive [E] axioms"
    (dupAx.externalAxioms == ["db.query"])

  IO.println "=== ALL SOUNDTS PHASE 1 TESTS PASSED ==="
