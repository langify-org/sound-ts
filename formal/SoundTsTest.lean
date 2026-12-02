import SoundTs

/-!
# SoundTsTest — Mechanical Verification Suite & `#print axioms` Audit

This executable test module verifies:
1. `#print axioms` on ALL 5 unconditional foundation theorems and BOTH top-level composition
   theorems (`soundts_compiler_soundness`, `soundts_pure_type_closed_zero_T`) — confirming ONLY
   Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) appear (ZERO `sorryAx`,
   ZERO custom axioms!).
2. Concrete end-to-end machine-checked proofs for BOTH positive cases (zero-`[T]` `taskModuleProgram`,
   scoped-`[T]` `codecModuleProgram`) and negative counterexamples (too-tight `IntRange`,
   intermediate 53-bit overflow, external `Sealed` forgery, hidden backdoor mutant,
   non-equivalent `< vs <=`, failing finite predicate).
3. Executable runtime tests (`main`) running `inferInterval`, `eval`, `runSteps` under multiple
   adversarial schedules and hostile worlds (including failing `acquire` and nested `race` inside
   `bracket` `release`), `isProvablyEquiv`, `enumFinite`, and `computeTrustAxioms`.
-/

open SoundTs

/-! ### 1. Compile-Time `#print axioms` Audit (All 5 Pillars + Top-Level Theorems) -/

-- Pillar 1: Relational Parametricity & Corollaries
#print axioms SoundTs.relational_parametricity
#print axioms SoundTs.pure_total_soundness
#print axioms SoundTs.sealed_unforgeability
#print axioms SoundTs.trySeal_runtime_invariant
#print axioms SoundTs.free_theorem_polymorphic_id
#print axioms SoundTs.renameTask_preserves_id_and_owner

-- Pillar 2: 53-bit Arbitrary-Precision Interval Arithmetic
#print axioms SoundTs.interval53_soundness
#print axioms SoundTs.inferInterval_sound

-- Pillar 3: 5-Primitive Effect Structured Concurrency & Bracket Resource Safety
#print axioms SoundTs.effect_structured_concurrency
#print axioms SoundTs.nestedRaceInRelease_always_safe

-- Pillar 4: Equivalent-Mutant Local Checker & Contextual Congruence
#print axioms SoundTs.equiv_mutant_contextual_sound

-- Pillar 5: Finite-Domain Exhaustive Verification (ZERO `h_T`)
#print axioms SoundTs.finite_domain_exhaustive_sound
#print axioms SoundTs.finite_law_exhaustive_sound

-- Layer 2: Top-Level Composition & Consistency Theorems
#print axioms SoundTs.testingObligation_holds_for_finite_without_assumption
#print axioms SoundTs.codecModule_testingHypotheses_consistent
#print axioms SoundTs.soundts_compiler_soundness
#print axioms SoundTs.soundts_pure_type_closed_zero_T

-- Phase 2 Kernel Soundness Bridges
#print axioms SoundTs.Kernel.checkIntervalIR_sound
#print axioms SoundTs.Kernel.EffectProgIR.toEffectProg_wellFormed

/-! ### 2. Concrete End-to-End Positive & Negative Mechanical Theorems -/

namespace SoundTsTest

/-- Exact `HasType` proof for `AuthorizedTask.trySeal` in `taskModuleProgram`. -/
theorem authorizedTaskTrySeal_typed :
    HasType "task.sound.ts" 0 [.intRange 0 1000]
      (.trySealE "task.sound.ts" "AuthorizedTask"
        (.lam (.intRange 0 1000) (.intLe (.intLit 1) (.var 0)))
        (.var 0))
      (.sum .unit (.sealed "task.sound.ts" "AuthorizedTask" (.intRange 0 1000))) := by
  have h1 : isSafeInt53 1 := by unfold isSafeInt53 MIN_SAFE_INT MAX_SAFE_INT; omega
  exact .trySealE rfl
    (.lam (by simp only [TyWF, Interval.isValid53, MIN_SAFE_INT, MAX_SAFE_INT]; omega)
      (.intLe (.intLit h1) (.var rfl)))
    (.var rfl)

/-- Exact `HasType` proof for `boolDoubleNegLaw` in `taskModuleProgram`. -/
theorem boolDoubleNegLaw_typed :
    HasType "task.sound.ts" 0 [.bool]
      (.ite (.bNot (.bNot (.var 0))) (.var 0) (.bNot (.var 0)))
      .bool :=
  .ite (.bNot (.bNot (.var rfl))) (.var rfl) (.bNot (.var rfl))

/-- Concrete computable `TscOracle` for `taskModuleProgram`. -/
def taskOracle : TscOracle := fun m Γ e τ =>
  (m == "task.sound.ts" && Γ == [] && e == renameTaskImpl && τ == renameTaskTy) ||
  (m == "task.sound.ts" && Γ == [.intRange 0 1000] &&
    e == (.trySealE "task.sound.ts" "AuthorizedTask"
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

/-- End-to-end zero-`h_T`, zero-`h_E` proof that `taskModuleProgram` satisfies its ENTIRE
    signature under ANY `ResponsiveAdversarialWorld`, using `soundts_pure_type_closed_zero_T`! -/
theorem taskModule_end_to_end_zero_T (world : ResponsiveAdversarialWorld) :
    ProgramSatisfiesSignature world taskModuleProgram taskModuleSig := by
  have hcheck : SoundTsStaticCheck taskOracle taskModuleProgram taskModuleSig := by
    refine
      { pureChecked := fun _ h => by cases h
        polyRenameChecked := fun p hp => by
          simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; rfl
        intRangeChecked := fun r hr => by
          simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr; exact calcTotal_accepted
        sealedTryChecked := fun s hs => by
          simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hs
          subst hs; rfl
        uncheckedSealChecked := fun _ h => by cases h
        finiteLawChecked := fun l hl => by
          simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hl
          subst hl; rfl
        infiniteLawChecked := fun _ h => by cases h
        effectChecked := fun e he => by
          simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at he
          subst he; exact nestedRaceInRelease_wellFormed }
  have hfin : SoundTsFiniteVerify taskModuleProgram := by
    intro l hl v hv
    simp only [taskModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    simp only [enumFinite, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨5, rfl⟩
    · exact ⟨5, rfl⟩
  exact soundts_pure_type_closed_zero_T
    taskModuleProgram taskModuleSig
    taskOracle_conforms
    rfl rfl
    hcheck hfin

/-- Concrete computable `TscOracle` for `codecModuleProgram`. -/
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

/-- End-to-end proof that `codecModuleProgram` satisfies its signature via
    `soundts_compiler_soundness` (requiring ONLY scoped `ProgramTestingAdequate codecModuleProgram`
    for its `[T]` functions, with Pillar 4 automatically proving the `< → <=` mutant equivalent inside `pairR`)! -/
theorem codecModule_end_to_end
    (world : ResponsiveAdversarialWorld)
    (h_T : ProgramTestingAdequate codecModuleProgram) :
    ProgramSatisfiesSignature world codecModuleProgram codecModuleSig := by
  have hE : AtomicExternalDriversValid world codecModuleSig := fun _ h => by cases h
  have hcheck : SoundTsStaticCheck codecOracle codecModuleProgram codecModuleSig := by
    refine
      { pureChecked := fun _ h => by cases h
        polyRenameChecked := fun _ h => by cases h
        intRangeChecked := fun _ h => by cases h
        sealedTryChecked := fun _ h => by cases h
        uncheckedSealChecked := fun s hs => by
          simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hs
          subst hs
          exact ⟨rfl, .prod (.intRange _ _) (.intRange _ _)⟩
        finiteLawChecked := fun _ h => by cases h
        infiniteLawChecked := fun l hl => by
          simp only [codecModuleProgram, List.mem_cons, List.not_mem_nil, or_false] at hl
          subst hl
          exact ⟨rfl, .prod (.intRange _ _) (.intRange _ _)⟩
        effectChecked := fun _ h => by cases h }
  exact soundts_compiler_soundness
    codecModuleProgram codecModuleSig
    codecOracle_conforms h_T hE
    hcheck codecModule_verify_passes

/-- Concrete consistency check: instantiating `codecModule_end_to_end` with the unconditionally
    proved `codecModule_testingHypotheses_consistent` discharges all hypotheses! -/
theorem codecModule_end_to_end_concrete (world : ResponsiveAdversarialWorld) :
    ProgramSatisfiesSignature world codecModuleProgram codecModuleSig :=
  codecModule_end_to_end world codecModule_testingHypotheses_consistent

/-- Negative test 1: Intermediate 53-bit overflow `(10^9 * 10^9) - (10^9 * 10^9)` is rejected
    statically AND produces `EvalResult.overflow` at runtime! -/
theorem negative_intermediate_overflow_runtime :
    inferInterval [.intRange 0 1000000000] intermediateOverflowExpr = none ∧
    eval 5 [.int 1000000000] intermediateOverflowExpr = .overflow :=
  ⟨intermediateOverflow_rejected, rfl⟩

/-- Negative test 2: External attacker module `"attacker.sound.ts"` CANNOT forge a
    `"task.sound.ts"`-owned `AuthorizedTask` value from scratch. -/
theorem negative_external_sealed_forgery_impossible
    (e : Expr)
    (ht : HasType "attacker.sound.ts" 0 [] e (.sealed "task.sound.ts" "AuthorizedTask" (.intRange 0 1000))) :
    False :=
  sealed_unforgeability (ρ := []) (by decide) ht trivial

/-- Negative test 3: Non-equivalent `<` vs `<=` (`if a < b then 1 else 2` vs `if a <= b then 1 else 2`)
    is rejected by `isProvablyEquiv` AND concretely diverges at `a = 5, b = 5`! -/
theorem negative_non_equiv_lt_le_diverges :
    let e₁ := Expr.ite (.intLt (.var 0) (.var 1)) (.intLit 1) (.intLit 2)
    let e₂ := Expr.ite (.intLe (.var 0) (.var 1)) (.intLit 1) (.intLit 2)
    isProvablyEquiv e₁ e₂ = false ∧
    eval 5 [.int 5, .int 5] e₁ = .ok (.int 2) ∧
    eval 5 [.int 5, .int 5] e₂ = .ok (.int 1) :=
  ⟨non_equiv_lt_le_rejected, rfl, rfl⟩

/-- Negative test 4: Buggy predicate `n < 3` on finite `IntRange(0, 3)` FAILS exhaustive enumeration! -/
def finiteRange03Witness : FiniteTyWitness (.intRange 0 3) :=
  .intRange 0 3 (by simp only [Interval.isValid53, MIN_SAFE_INT, MAX_SAFE_INT]; omega)

theorem negative_finite_counterexample_caught :
    let buggyPred : Val → Bool := fun v => match v with | .int n => decide (n < 3) | _ => false
    (enumFinite finiteRange03Witness).all buggyPred = false := rfl

end SoundTsTest

/-! ### 3. Executable Runtime Self-Tests (`sound-ts-test`) -/

private def check (label : String) (cond : Bool) : IO Unit := do
  if cond then
    IO.println s!"[PASS] {label}"
  else
    throw (IO.userError s!"[FAIL] {label}")

/-- Hostile world 1: fast branch returns `"fast"`, `db.open` succeeds, `db.slowQuery` takes 5 steps,
    `close.slowConn` takes 6 steps while `close.timeout` fires in 1 step (tests nested `race` inside `release`). -/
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

/-- Hostile world 2: `db.open` (`acquire`) throws a hostile JS exception — `release` MUST run 0 times! -/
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

  -- 1. Pillar 1: renameTask runtime check & trySeal runtime predicate
  let taskArg := Val.pair (.pair (.str "task-123") (.pair (.str "owner-42") (.str "Old"))) (.str "New")
  let renameRes := eval 10 [] (.app (.tapp (.tapp renameTaskImpl .str) .str) (.strLit "ignored"))
  let _ := renameRes -- closure sanity
  let renameApp :=
    match eval 10 [] (.tapp (.tapp renameTaskImpl .str) .str) with
    | .ok (.clos cEnv cBody) => eval 10 (taskArg :: cEnv) cBody
    | other => other
  let renameOk :=
    match renameApp with
    | .ok (.pair (.str "task-123") (.pair (.str "owner-42") (.str "New"))) => true
    | _ => false
  check "Pillar 1: renameTask preserves id & ownerId while updating title" renameOk

  let trySealExpr :=
    Expr.trySealE "task.sound.ts" "AuthorizedTask"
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
  check "Pillar 1: trySeal accepts valid input & rejects invalid input at runtime"
    (trySealValid && trySealInvalid)

  -- 2. Pillar 2: 53-bit Interval Arithmetic (positive + negative)
  check "Pillar 2: calcTotal statically accepted in [0, 1_000_000_000]"
    (inferInterval calcTotalCtx calcTotalBody == some ⟨0, 1000000000⟩)
  let calcValOk :=
    match eval 10 [.int 500, .int 3, .int 1200] calcTotalBody with
    | .ok (.int 4100) => true
    | _ => false
  check "Pillar 2: calcTotal(1200, 3, 500) evaluates to 4100 without overflow" calcValOk
  check "Pillar 2 (negative): calcTotalTooTight statically rejected"
    (inferInterval calcTotalCtx calcTotalTooTight == none)
  check "Pillar 2 (negative): intermediate 53-bit overflow statically rejected"
    (inferInterval [.intRange 0 1000000000] intermediateOverflowExpr == none)
  let overflowRuntimeOk :=
    match eval 10 [.int 1000000000] intermediateOverflowExpr with
    | .overflow => true
    | _ => false
  check "Pillar 2 (negative): (10^9 * 10^9) - (10^9 * 10^9) hits EvalResult.overflow at runtime"
    overflowRuntimeOk

  -- 3. Pillar 3: Effect structured concurrency under multiple adversarial schedules
  verifyEffectRun "Pillar 3: nestedRaceInRelease (sched t => 0)"
    hostileWorldFastRace nestedRaceInReleaseExample (fun _ => 0) 100
  verifyEffectRun "Pillar 3: nestedRaceInRelease (sched t => 1)"
    hostileWorldFastRace nestedRaceInReleaseExample (fun _ => 1) 100
  verifyEffectRun "Pillar 3: nestedRaceInRelease (sched t => t)"
    hostileWorldFastRace nestedRaceInReleaseExample (fun t => t) 100
  verifyEffectRun "Pillar 3: nestedRaceInRelease (sched t => t * 7 + 3)"
    hostileWorldFastRace nestedRaceInReleaseExample (fun t => t * 7 + 3) 100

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
    (!isProvablyEquiv backdoorExpr (.var 0))
  check "Pillar 4 (negative): non-equivalent `if a < b then 1 else 2` vs `<=` NOT skipped"
    (!isProvablyEquiv
      (.ite (.intLt (.var 0) (.var 1)) (.intLit 1) (.intLit 2))
      (.ite (.intLe (.var 0) (.var 1)) (.intLit 1) (.intLit 2)))

  -- 5. Pillar 5: Finite-domain exhaustive enumeration (positive + negative)
  let compWitness : FiniteTyWitness (.prod .bool (.intRange 0 2)) :=
    .prod .bool (.intRange 0 2 (by simp only [Interval.isValid53, MIN_SAFE_INT, MAX_SAFE_INT]; omega))
  let allVals := enumFinite compWitness
  check s!"Pillar 5: enumFinite (Bool × IntRange(0,2)) has exact cardinality 6 (got {allVals.length})"
    (allVals.length == 6)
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
  let taskAx := computeTrustAxioms taskModuleProgram taskModuleSig
  let codecAx := computeTrustAxioms codecModuleProgram codecModuleSig
  check "Layer 2: task.sound.ts reports ZERO [T], ZERO [E], ZERO [W]"
    (taskAx.testingAxioms.isEmpty && taskAx.externalAxioms.isEmpty && taskAx.mutantWaivers.isEmpty)
  check "Layer 2: codec.sound.ts reports scoped [T] = [SortedList.seal, roundTripLaw]"
    (codecAx.testingAxioms == ["SortedList.seal", "roundTripLaw"] && codecAx.externalAxioms.isEmpty)

  IO.println "=== ALL SOUNDTS PHASE 1 TESTS PASSED ==="
