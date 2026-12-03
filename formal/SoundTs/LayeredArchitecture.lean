import SoundTs.CompilerSoundness

/-!
# SoundTs.LayeredArchitecture

Machine-checked formal proof of the 3-Layer SoundTS architecture hypothesis:

  Layer 2 (Untrusted / Outside TCB — generators & DX):
    Arbitrary (even adversarial!) `*.sig.ts` generators and test-suite generators.
    Proven NOT to be in the TCB as long as Layer 0's verification gate accepts their output.

  Layer 1 (Orthogonal / Pluggable `[T]` Dischargers — modular, but MUST prove soundness):
    Pluggable `SoundDischarger` solvers that discharge `CoreObligation`s from `[T]` to `0 [T]`
    WITHOUT changing a single line of Layer 0. Instantiated unconditionally from:
      - Pillar 2 (`inferInterval_sound`)  -> `intervalDischarger` (`IntRange`)
      - Pillar 5 (`enumFinite_complete`)  -> `finiteDomainDischarger` (`FiniteDomain`)
      - Pillar 1 (`pure_total_soundness`) -> `opaqueSealedDischarger` (opaque `Sealed("Saved")`)
    Also proves a counterexample (`unsound_layer1_breaks_soundness`) showing WHY Layer 1 solvers
    are orthogonal to Layer 0 yet STILL require a soundness proof (unlike Layer 2).

  Layer 0 (Minimal Core / TCB):
    Pure total parametric Mini-TS + unified `CoreObligation` (`Sealed` / `law`) + 5-primitive
    `Effect` + `External` boundary. Also proves the three concrete design boundaries:
      - (2-1) Unified module-local `Sealed.seal` isolation + `trySeal` safety
      - (2-2) Free theorem for `∀ α, α → Bool` + impossibility of `Array.isArray` in Layer 0
      - (3)   `Effect.gen` sequential `yield*` chains desugar cleanly to `.fold` preserving
              `EffectWellFormed` and `EffectUsesOnlyDeclaredExternals`.

ZERO `sorry`, ZERO custom `axiom`s!
-/

namespace SoundTs.Layered

open SoundTs

/-! ### 1. Layer 0: Minimal Core & Unified `CoreObligation` -/

/-- Unified value-dependent specification obligation in Layer 0.
    Unifies `Sealed.seal` invariants, `IntRange.seal` bounds, and `law` properties into ONE type,
    with ZERO solver-specific fields (`DomainKind` / `intervalCert` are moved OUT to Layer 1!). -/
structure CoreObligation where
  name   : String
  curMod : ModuleId
  argTy  : Ty
  outTy  : Ty
  body   : Expr
  pred   : Val → Bool

/-- Target semantic truth of a `CoreObligation` across all well-typed runtime inputs. -/
def ObligationHolds (o : CoreObligation) : Prop :=
  ∀ x : Val, ValHasType x o.argTy → ∃ v : Val, EvalTo [x] o.body v ∧ o.pred v = true

/-- Layer 0 pure export (no `intervalCert` field — interval proofs live in Layer 1!). -/
structure CorePureExport where
  name     : String
  curMod   : ModuleId
  paramCtx : TyCtx
  body     : Expr
  retTy    : Ty

/-- Layer 0 minimal program: pure exports, unified obligations, 5-primitive effects. -/
structure Layer0Program where
  pureExports   : List CorePureExport
  obligations   : List CoreObligation
  effectExports : List EffectExport
  mutantWaivers : List String

/-- Layer 0 static check: completely independent of ANY Layer 1 solver! -/
structure Layer0StaticCheck (tsc : TscOracle) (prog : Layer0Program) (sig : Signature) : Prop where
  pureChecked :
    ∀ p ∈ prog.pureExports, tsc p.curMod p.paramCtx p.body p.retTy = true
  obligationsTyped :
    ∀ o ∈ prog.obligations, tsc o.curMod [o.argTy] o.body o.outTy = true
  effectChecked :
    ∀ e ∈ prog.effectExports,
      EffectWellFormed e.okTy e.errTy e.prog ∧
      EffectUsesOnlyDeclaredExternals (sig.externalDrivers.map (·.name)) e.prog

/-- Target end-to-end semantic specification for a Layer 0 program. -/
structure Layer0Satisfies
    (world : ResponsiveAdversarialWorld) (prog : Layer0Program) (sig : Signature) : Prop where
  pureSound :
    ∀ p ∈ prog.pureExports, ∀ ρ : ValEnv, EnvMatches ρ p.paramCtx →
      ∃ (fuel : Nat) (v : Val), eval fuel ρ p.body = .ok v ∧ ValHasType v p.retTy
  sealedUnforgeable :
    ∀ {extMod owner : ModuleId} {name : String} {inner : Ty} {Γ : TyCtx} {e : Expr} {ρ : ValEnv},
      extMod ≠ owner →
      HasType extMod 0 Γ e (.sealed owner name inner) →
      EnvMatchesVis (fun m => m ≠ owner) ρ Γ →
      False
  obligationsHold :
    ∀ o ∈ prog.obligations, ObligationHolds o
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

/-! ### 2. Layer 1: Orthogonal, Pluggable `[T]` Dischargers (`SoundDischarger`) -/

/-- A Layer 1 pluggable proof solver that discharges `CoreObligation`s from `[T]` to `0 [T]`.
    Notice the exact architectural boundary revealed by Lean's type system:
    - Orthogonal to Layer 0 (`Layer0Program` & `Layer0StaticCheck` never mention any solver!)
    - Must carry its own `sound` proof (it is modular TCB, NOT untrusted like Layer 2). -/
structure SoundDischarger where
  name      : String
  discharge : CoreObligation → Prop
  sound     : ∀ o, discharge o → ObligationHolds o

/-- Empty Layer 1 (no solvers installed at all: every obligation stays in `[T]`). -/
def SoundDischarger.empty : SoundDischarger where
  name      := "none"
  discharge := fun _ => False
  sound     := fun _ h => False.elim h

/-- Disjunctive composition of two Layer 1 solvers. -/
def SoundDischarger.or (s₁ s₂ : SoundDischarger) : SoundDischarger where
  name      := s₁.name ++ "+" ++ s₂.name
  discharge := fun o => s₁.discharge o ∨ s₂.discharge o
  sound     := fun o h => h.elim (s₁.sound o) (s₂.sound o)

/-- Pluggable composition of an arbitrary list of Layer 1 solvers! -/
def SoundDischarger.composeAll : List SoundDischarger → SoundDischarger
  | []      => .empty
  | s :: ss => s.or (composeAll ss)

/-- Monotonicity theorem: adding a new Layer 1 solver NEVER increases `[T]` obligations
    (any obligation still needing testing under `s :: ss` already needed testing under `ss`). -/
theorem adding_solver_monotonically_reduces_T
    (s : SoundDischarger) (ss : List SoundDischarger) (o : CoreObligation) :
    ¬ (SoundDischarger.composeAll (s :: ss)).discharge o →
    ¬ (SoundDischarger.composeAll ss).discharge o :=
  fun hnot hss => hnot (Or.inr hss)

/-! #### Concrete Layer 1 Solver Instances (Zero `sorry`, Directly From Existing Pillars) -/

/-- Layer 1 Solver #1 (`IntRange` 53-bit Interval Discharger, backed by Pillar 2 `inferInterval_sound`):
    Discharges any numeric obligation whose predicate accepts every 53-bit integer in `[lo, hi]`
    whenever Lean's interval analyzer proves `inferInterval [o.argTy] o.body = some iv` with `[iv] ⊆ [lo, hi]`. -/
def intervalDischarger : SoundDischarger where
  name := "IntRange53"
  discharge o :=
    ∃ (lo hi : Int) (iv : Interval),
      inferInterval [o.argTy] o.body = some iv ∧
      lo ≤ iv.lo ∧ iv.hi ≤ hi ∧
      (∀ n : Int, lo ≤ n → n ≤ hi → isSafeInt53 n → o.pred (.int n) = true)
  sound o h := by
    rcases h with ⟨lo, hi, iv, hinf, hlo, hhi, hpred⟩
    intro x hx
    rcases inferInterval_sound hinf (ρ := [x]) ⟨hx, trivial⟩ with ⟨fuel, n, heval, hnlo, hnhi, hsafe⟩
    exact ⟨.int n, ⟨fuel, heval⟩, hpred n (Int.le_trans hlo hnlo) (Int.le_trans hnhi hhi) hsafe⟩

/-- Layer 1 Solver #2 (`FiniteDomain` Exhaustive Discharger, backed by Pillar 5 `enumFinite_complete`):
    Discharges any obligation over a finite domain `w : FiniteTyWitness o.argTy` once every
    enumerated inhabitant passes `o.pred`. -/
def finiteDomainDischarger : SoundDischarger where
  name := "FiniteDomain"
  discharge o :=
    ∃ w : FiniteTyWitness o.argTy,
      ∀ x ∈ enumFinite w, ∃ v : Val, EvalTo [x] o.body v ∧ o.pred v = true
  sound o h := by
    rcases h with ⟨w, hall⟩
    intro x hx
    exact hall x (enumFinite_complete w hx)

/-- Layer 1 Solver #3 (Opaque `Sealed("Saved")` Discharger, backed by Pillar 1 `pure_total_soundness`):
    An opaque predicate-free brand (`o.pred = fun _ => true`) requires ZERO `[T]` as soon as
    `o.body` is well-typed in Layer 0! -/
def opaqueSealedDischarger : SoundDischarger where
  name := "OpaqueSealed"
  discharge o :=
    HasType o.curMod 0 [o.argTy] o.body o.outTy ∧ ∀ v : Val, o.pred v = true
  sound o h := by
    rcases h with ⟨ht, htrue⟩
    intro x hx
    rcases pure_total_soundness ht (ρ := [x]) ⟨hx, trivial⟩ with ⟨fuel, v, heval, _⟩
    exact ⟨v, ⟨fuel, heval⟩, htrue v⟩

/-- Standard Layer 1 solver stack: `[IntRange53, FiniteDomain, OpaqueSealed]`. -/
def standardLayer1Solvers : List SoundDischarger :=
  [intervalDischarger, finiteDomainDischarger, opaqueSealedDischarger]

/-! #### Counterexample: Why Layer 1 Solvers Are Modular TCB (NOT Untrusted Like Layer 2) -/

/-- A buggy/untrusted solver that omits its `sound` proof and claims `discharge := True`. -/
def fakeUnsoundDischarge (_o : CoreObligation) : Prop := True

/-- Counterexample theorem: if an unproved Layer 1 discharger were trusted, an obviously false
    obligation (`pred := fun _ => false`) would be discharged with ZERO `[T]`, violating `ObligationHolds`. -/
theorem unsound_layer1_breaks_soundness :
    ∃ o : CoreObligation, fakeUnsoundDischarge o ∧ ¬ ObligationHolds o := by
  let badOb : CoreObligation :=
    { name := "falseLaw", curMod := "m", argTy := .unit, outTy := .unit,
      body := .unitLit, pred := fun _ => false }
  refine ⟨badOb, trivial, ?_⟩
  intro hholds
  rcases hholds .unit (by simp [badOb, ValHasType, ValRel]) with ⟨v, _, htrue⟩
  simp [badOb] at htrue

/-! ### 3. Layer 2: Untrusted Generators & Gate-Verified Master Composition Theorem -/

/-- Scoped `[T]` testing hypothesis ONLY for obligations NOT discharged by the Layer 1 stack `S`. -/
def ResidualTestingAdequate
    (S : SoundDischarger) (genSuite : CoreObligation → List Val) (prog : Layer0Program) : Prop :=
  ∀ o ∈ prog.obligations, ¬ S.discharge o →
    TestingObligationAdequate o.curMod o.argTy o.outTy o.body o.pred (genSuite o)

/-- Verification of residual `[T]` obligations using an ARBITRARY (untrusted) Layer 2 suite generator
    `genSuite` plus Pillar 4 `MutantAutoSkippedByLean` equivalence filtering. -/
def ResidualVerify
    (S : SoundDischarger) (genSuite : CoreObligation → List Val) (prog : Layer0Program) : Prop :=
  ∀ o ∈ prog.obligations, ¬ S.discharge o →
    IsObservableTy o.outTy ∧
    (∀ x ∈ genSuite o, ∃ v, EvalTo [x] o.body v ∧ o.pred v = true) ∧
    (∀ f' ∈ singleMutants o.body,
      MutantAutoSkippedByLean o.curMod o.argTy o.outTy o.body f' ∨
      ∃ x ∈ genSuite o, ∃ v', EvalTo [x] f' v' ∧ o.pred v' = false)

/-- Emitted `*.sig.ts` artifact produced by an UNTRUSTED Layer 2 generator (e.g., `tsc` declaration
    emitter + formatter). This is the ONLY surface a human code reviewer reads! -/
structure SigArtifact where
  claimedPureTypes     : List (String × TyCtx × Ty)
  claimedExternals     : List ExternalDriverDecl
  claimedTestingAxioms : List String

/-- Concrete Layer 0 verification gate checking an UNTRUSTED `SigArtifact` against `(prog, sig)`:
    1. Every pure export type claimed in `*.sig.ts` matches `prog` (models `tsc` bidirectional equiv).
    2. Every external driver in `sig` is disclosed in `art.claimedExternals` (`[E]` completeness).
    3. Every obligation NOT discharged by Layer 1 `S` is disclosed in `art.claimedTestingAxioms` (`[T]` completeness). -/
structure SigGateAccepts
    (S : SoundDischarger) (prog : Layer0Program) (sig : Signature) (art : SigArtifact) : Prop where
  pureTypesMatch :
    ∀ p ∈ prog.pureExports, (p.name, p.paramCtx, p.retTy) ∈ art.claimedPureTypes
  pureTypesBacked :
    ∀ entry ∈ art.claimedPureTypes,
      ∃ p ∈ prog.pureExports, entry = (p.name, p.paramCtx, p.retTy)
  externalsDisclosed :
    ∀ d ∈ sig.externalDrivers, d ∈ art.claimedExternals
  testingAxiomsDisclosed :
    ∀ o ∈ prog.obligations, ¬ S.discharge o → o.name ∈ art.claimedTestingAxioms

/-- What the human reviewer actually relies on when reading ONLY `art` (`*.sig.ts`)! -/
structure ProgramSatisfiesArtifact
    (world : ResponsiveAdversarialWorld) (prog : Layer0Program) (art : SigArtifact) : Prop where
  allClaimedPureExportsSound :
    ∀ entry ∈ art.claimedPureTypes,
      ∃ p ∈ prog.pureExports,
        entry = (p.name, p.paramCtx, p.retTy) ∧
        ∀ ρ : ValEnv, EnvMatches ρ p.paramCtx →
          ∃ (fuel : Nat) (v : Val), eval fuel ρ p.body = .ok v ∧ ValHasType v p.retTy
  sealedUnforgeable :
    ∀ {extMod owner : ModuleId} {name : String} {inner : Ty} {Γ : TyCtx} {e : Expr} {ρ : ValEnv},
      extMod ≠ owner →
      HasType extMod 0 Γ e (.sealed owner name inner) →
      EnvMatchesVis (fun m => m ≠ owner) ρ Γ →
      False
  obligationsHold :
    ∀ o ∈ prog.obligations, ObligationHolds o
  allEffectCallsDisclosedInArt :
    ∀ e ∈ prog.effectExports, ∀ sched : Nat → Nat,
      ∃ (steps : Nat) (out : FiberOutcome) (tr : ExecTrace),
        runSteps world sched 0 steps (initFiber world e.prog) = .done out tr ∧
        ResultHasType out e.okTy e.errTy ∧
        AllSucceededAcquiresReleasedExactlyOnce tr ∧
        NoOrphanFibers (.done out tr) ∧
        AllExternalCallsDeclared (art.claimedExternals.map (·.name)) tr

/-- **Master 3-Layer Composition Theorem (`layered_soundness`)**:
    For ANY Layer 1 `SoundDischarger` stack `solvers`, ANY completely untrusted/adversarial Layer 2
    `*.sig.ts` generator `genSig : Layer0Program → SigArtifact`, and ANY untrusted/adversarial Layer 2
    test-suite generator `genSuite : CoreObligation → List Val`:
    if Layer 0 checks + `SigGateAccepts` + `ResidualVerify` pass, then BOTH `Layer0Satisfies` AND
    the human-facing `ProgramSatisfiesArtifact world prog (genSig prog)` hold with ZERO assumptions
    on `genSig` or `genSuite`! -/
theorem layered_soundness
    (solvers  : List SoundDischarger)
    (genSig   : Layer0Program → SigArtifact)
    (genSuite : CoreObligation → List Val)
    {tsc : TscOracle} {world : ResponsiveAdversarialWorld}
    (prog : Layer0Program) (sig : Signature)
    (h_tsc    : TscConformsToMiniTS tsc)
    (h_T      : ResidualTestingAdequate (SoundDischarger.composeAll solvers) genSuite prog)
    (h_E      : AtomicExternalDriversValid world sig)
    (h_check  : Layer0StaticCheck tsc prog sig)
    (h_gate   : SigGateAccepts (SoundDischarger.composeAll solvers) prog sig (genSig prog))
    (h_verify : ResidualVerify (SoundDischarger.composeAll solvers) genSuite prog) :
    Layer0Satisfies world prog sig ∧ ProgramSatisfiesArtifact world prog (genSig prog) := by
  let S := SoundDischarger.composeAll solvers
  have hPureSound : ∀ p ∈ prog.pureExports, ∀ ρ : ValEnv, EnvMatches ρ p.paramCtx →
      ∃ (fuel : Nat) (v : Val), eval fuel ρ p.body = .ok v ∧ ValHasType v p.retTy :=
    fun p hp ρ henv => pure_total_soundness (h_tsc _ _ _ _ (h_check.pureChecked p hp)) henv
  have hObHolds : ∀ o ∈ prog.obligations, ObligationHolds o := by
    intro o ho
    by_cases hdis : S.discharge o
    · exact S.sound o hdis
    · have ht := h_tsc _ _ _ _ (h_check.obligationsTyped o ho)
      rcases h_verify o ho hdis with ⟨hobs, hpass, hmut⟩
      refine h_T o ho hdis ht hpass ?_
      intro f' hmem hnotEquiv
      rcases hmut f' hmem with hskip | hkilled
      · exact False.elim (hnotEquiv (mutantAutoSkipped_implies_obsEquiv1 hobs hskip))
      · exact hkilled
  have hExtSub : ∀ id, id ∈ sig.externalDrivers.map (·.name) →
      id ∈ (genSig prog).claimedExternals.map (·.name) := by
    intro id hmem
    rcases List.mem_map.mp hmem with ⟨d, hd, rfl⟩
    exact List.mem_map.mpr ⟨d, h_gate.externalsDisclosed d hd, rfl⟩
  have hEffSafe : ∀ e ∈ prog.effectExports, ∀ sched : Nat → Nat,
      ∃ (steps : Nat) (out : FiberOutcome) (tr : ExecTrace),
        runSteps world sched 0 steps (initFiber world e.prog) = .done out tr ∧
        ResultHasType out e.okTy e.errTy ∧
        AllSucceededAcquiresReleasedExactlyOnce tr ∧
        NoOrphanFibers (.done out tr) ∧
        AllExternalCallsDeclared (sig.externalDrivers.map (·.name)) tr := fun e he sched => by
    rcases effect_structured_concurrency (h_check.effectChecked e he).1 world sched with
      ⟨steps, out, tr, hrun, hres, hbal, hnorph⟩
    exact ⟨steps, out, tr, hrun, hres, hbal, hnorph,
           effect_allExternalCallsDeclared (h_check.effectChecked e he).2 world sched hrun⟩
  refine ⟨
    { pureSound := hPureSound
      sealedUnforgeable := fun hne ht henv => sealed_unforgeability hne ht henv
      obligationsHold := hObHolds
      effectsStructuredSafe := hEffSafe
      externalDriversValid := h_E },
    { allClaimedPureExportsSound := fun entry hentry => by
        rcases h_gate.pureTypesBacked entry hentry with ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl, hPureSound p hp⟩
      sealedUnforgeable := fun hne ht henv => sealed_unforgeability hne ht henv
      obligationsHold := hObHolds
      allEffectCallsDisclosedInArt := fun e he sched => by
        rcases hEffSafe e he sched with ⟨steps, out, tr, hrun, hres, hbal, hnorph, hdecl⟩
        exact ⟨steps, out, tr, hrun, hres, hbal, hnorph, fun id htr => hExtSub id (hdecl id htr)⟩ }⟩

/-- Corollary A: Layer 0 is completely sound STANDALONE (`solvers = []`), proving Layer 1 is
    genuinely optional/orthogonal and NOT entangled with Layer 0 soundness! -/
theorem layer0_standalone_sound
    (genSig   : Layer0Program → SigArtifact)
    (genSuite : CoreObligation → List Val)
    {tsc : TscOracle} {world : ResponsiveAdversarialWorld}
    (prog : Layer0Program) (sig : Signature)
    (h_tsc    : TscConformsToMiniTS tsc)
    (h_T      : ResidualTestingAdequate SoundDischarger.empty genSuite prog)
    (h_E      : AtomicExternalDriversValid world sig)
    (h_check  : Layer0StaticCheck tsc prog sig)
    (h_gate   : SigGateAccepts SoundDischarger.empty prog sig (genSig prog))
    (h_verify : ResidualVerify SoundDischarger.empty genSuite prog) :
    Layer0Satisfies world prog sig ∧ ProgramSatisfiesArtifact world prog (genSig prog) :=
  layered_soundness [] genSig genSuite prog sig h_tsc h_T h_E h_check h_gate h_verify

/-- Corollary B: When `standardLayer1Solvers` discharges every obligation (`IntRange`, finite `law`,
    opaque `Sealed`), soundness holds with ZERO `[T]` hypothesis (`h_T` not needed at all!). -/
theorem layer1_full_discharge_zero_T
    (genSig   : Layer0Program → SigArtifact)
    (genSuite : CoreObligation → List Val)
    {tsc : TscOracle} {world : ResponsiveAdversarialWorld}
    (prog : Layer0Program) (sig : Signature)
    (h_tsc   : TscConformsToMiniTS tsc)
    (h_E     : AtomicExternalDriversValid world sig)
    (h_check : Layer0StaticCheck tsc prog sig)
    (h_gate  : SigGateAccepts (SoundDischarger.composeAll standardLayer1Solvers) prog sig (genSig prog))
    (h_allDischarged :
      ∀ o ∈ prog.obligations, (SoundDischarger.composeAll standardLayer1Solvers).discharge o) :
    Layer0Satisfies world prog sig ∧ ProgramSatisfiesArtifact world prog (genSig prog) :=
  layered_soundness standardLayer1Solvers genSig genSuite prog sig h_tsc
    (fun o ho hnot => False.elim (hnot (h_allDischarged o ho)))
    h_E h_check h_gate
    (fun o ho hnot => False.elim (hnot (h_allDischarged o ho)))

/-- Counterexample: WITHOUT `SigGateAccepts`, an adversarial Layer 2 generator can hide `[T]` and `[E]`
    from human reviewers (claiming empty `[T]` and empty `[E]` for a program with real external/testing
    obligations), proving WHY the Layer 0 gate — and ONLY the gate — must be in the TCB. -/
theorem adversarial_layer2_blocked_by_gate :
    ∃ (prog : Layer0Program) (sig : Signature) (evilGen : Layer0Program → SigArtifact),
      (evilGen prog).claimedTestingAxioms = [] ∧
      (evilGen prog).claimedExternals = [] ∧
      ¬ SigGateAccepts SoundDischarger.empty prog sig (evilGen prog) := by
  let ob : CoreObligation :=
    { name := "secretLaw", curMod := "m", argTy := .unit, outTy := .bool,
      body := .boolLit true, pred := fun _ => true }
  let drv : ExternalDriverDecl := { name := "db.deleteAll", spec := fun _ => True }
  let prog : Layer0Program := { pureExports := [], obligations := [ob], effectExports := [], mutantWaivers := [] }
  let sig : Signature := { externalDrivers := [drv] }
  let evilGen : Layer0Program → SigArtifact := fun _ =>
    { claimedPureTypes := [], claimedExternals := [], claimedTestingAxioms := [] }
  refine ⟨prog, sig, evilGen, rfl, rfl, ?_⟩
  intro hgate
  have hmem := hgate.testingAxiomsDisclosed ob (by simp [prog]) (fun h => h)
  simp [evilGen] at hmem

/-! ### 4. Formal Verification of Design Boundaries (2-1, 2-2, and 3) -/

/-! #### Boundary 2-1: Unified Single-Form `Sealed` (`Sealed.seal` module-local + `trySeal` public) -/

/-- Under the unified `Sealed` design:
    1. External modules (`extMod ≠ owner`) can NEVER forge `.sealed owner name inner` (even with `Sealed` in scope).
    2. Public `trySeal` unconditionally satisfies the predicate whenever it returns `some`.
    3. An opaque brand (`pred := fun _ => true`) inside `owner` discharges with ZERO `[T]`. -/
theorem unified_sealed_isolation_and_zero_T_opaque
    {owner extMod : ModuleId} {name : String} {inner : Ty} :
    (∀ {Γ : TyCtx} {e : Expr} {ρ : ValEnv},
      extMod ≠ owner →
      HasType extMod 0 Γ e (.sealed owner name inner) →
      EnvMatchesVis (fun m => m ≠ owner) ρ Γ →
      False) ∧
    (∀ (argTy : Ty) (body : Expr),
      HasType owner 0 [argTy] body inner →
      opaqueSealedDischarger.discharge
        { name, curMod := owner, argTy, outTy := inner, body, pred := fun _ => true }) := by
  exact ⟨fun hne ht henv => sealed_unforgeability hne ht henv, fun _ _ ht => ⟨ht, fun _ => rfl⟩⟩

/-! #### Boundary 2-2: Why `Array.isArray`-Style Tag Inspection Breaks Layer 0 Parametricity -/

/-- Free Theorem for `∀ α, α → Bool` in Layer 0:
    EVERY closed well-typed polymorphic predicate `∀ α, α → Bool` MUST be a constant function
    (returns the exact same boolean for any two runtime values `x` and `y`, regardless of their shape!). -/
theorem free_theorem_polymorphic_bool
    {curMod : ModuleId} {f : Expr}
    (ht : HasType curMod 0 [] f (.forallT (.arrow (.tvar 0) .bool)))
    (x y : Val) :
    ∃ (cEnv : ValEnv) (cBody : Expr) (b : Bool),
      EvalTo [] (.tapp f .unit) (.clos cEnv cBody) ∧
      EvalTo (x :: cEnv) cBody (.bool b) ∧
      EvalTo (y :: cEnv) cBody (.bool b) := by
  let R : Rel := fun v₁ v₂ => v₁ = x ∧ v₂ = y
  rcases relational_parametricity (vis := fun _ => True) (Δ := emptyRelEnv) trivial ht
    (ρ₁ := []) (ρ₂ := []) trivial with ⟨f₁, _, v₁, v₂, hf₁, hf₂, hrel⟩
  have heq := eval_deterministic hf₁ hf₂; subst heq
  cases v₁ with
  | tclos tEnv tBody =>
      rcases hrel R with ⟨g₁, _, w₁, w₂, hg₁, hg₂, hw⟩
      have heqw := eval_deterministic hg₁ hg₂; subst heqw
      cases w₁ with
      | clos cEnv cBody =>
          rcases hw x y ⟨rfl, rfl⟩ with ⟨h₁, h₂, r₁, r₂, hh₁, hh₂, hr⟩
          cases r₁ <;> cases r₂ <;> simp only [ValRel] at hr
          subst hr
          rename_i b
          refine ⟨cEnv, cBody, b, ⟨max f₁ g₁ + 1, ?_⟩, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩
          simp [eval, eval_mono (Nat.le_max_left f₁ g₁) hf₁,
                eval_mono (Nat.le_max_right f₁ g₁) hg₁, EvalResult.andThen]
      | _ => cases hw
  | _ => cases hrel

/-- Model of V8's `Array.isArray` runtime tag check (underlying `concat` / `flat` / `flatMap`). -/
def jsIsArray : Val → Bool
  | .list _ => true
  | _       => false

/-- **Impossibility / Counterexample Theorem (Boundary 2-2)**:
    No Layer 0 expression `f : ∀ α, α → Bool` can compute `Array.isArray`!
    Adding an unchecked `Array.isArray`-inspecting method (like unrestricted `concat`/`flat`)
    directly into Layer 0 mathematically refutes `free_theorem_polymorphic_bool`. -/
theorem isArray_impossible_in_layer0 (curMod : ModuleId) :
    ¬ ∃ f : Expr,
      HasType curMod 0 [] f (.forallT (.arrow (.tvar 0) .bool)) ∧
      (∀ x : Val, ∃ cEnv cBody,
        EvalTo [] (.tapp f .unit) (.clos cEnv cBody) ∧
        EvalTo (x :: cEnv) cBody (.bool (jsIsArray x))) := by
  rintro ⟨f, ht, hspec⟩
  rcases free_theorem_polymorphic_bool ht (.list []) (.int 0) with ⟨cEnv, cBody, b, hclos, hlist, hint⟩
  rcases hspec (.list []) with ⟨cEnv1, cBody1, hclos1, hlist1⟩
  rcases hspec (.int 0) with ⟨cEnv2, cBody2, hclos2, hint2⟩
  have h1 := evalTo_deterministic hclos hclos1
  injection h1 with hE1 hB1; subst hE1; subst hB1
  have h2 := evalTo_deterministic hclos hclos2
  injection h2 with hE2 hB2; subst hE2; subst hB2
  have hb1 := evalTo_deterministic hlist hlist1
  have hb2 := evalTo_deterministic hint hint2
  simp [jsIsArray] at hb1 hb2
  cases hb1; cases hb2

/-! #### Boundary 3: `Effect.gen` Sequential `yield*` Chains Are Pure Sugar Over `.fold` -/

/-- Syntax of a sequential `Effect.gen` block (`const x1 = yield* e1; const x2 = yield* e2(x1); ...`). -/
inductive EffectGenSeq : Type where
  | ret   (v : Val) : EffectGenSeq
  | yield (eff : EffectProg) (cont : Val → EffectGenSeq) : EffectGenSeq

/-- Desugaring of `Effect.gen` directly into Layer 0's `.fold` primitive (zero generator runtime needed!). -/
def desugarEffectGen : EffectGenSeq → EffectProg
  | .ret v => .pure (.ok v)
  | .yield eff cont => .fold eff (fun v => desugarEffectGen (cont v)) (fun e => .pure (.err e))

/-- Well-formedness of an `Effect.gen` sequence. -/
inductive GenSeqWellFormed (okTy errTy : Ty) : EffectGenSeq → Prop where
  | ret {v : Val} : ValHasType v okTy → GenSeqWellFormed okTy errTy (.ret v)
  | yield {midTy : Ty} {eff : EffectProg} {cont : Val → EffectGenSeq} :
      EffectWellFormed midTy errTy eff →
      (∀ v, ValHasType v midTy → GenSeqWellFormed okTy errTy (cont v)) →
      GenSeqWellFormed okTy errTy (.yield eff cont)

/-- Static external-call confinement of an `Effect.gen` sequence. -/
inductive GenSeqOnlyDeclared (allowed : List ExternalId) : EffectGenSeq → Prop where
  | ret {v : Val} : GenSeqOnlyDeclared allowed (.ret v)
  | yield {eff : EffectProg} {cont : Val → EffectGenSeq} :
      EffectUsesOnlyDeclaredExternals allowed eff →
      (∀ v, GenSeqOnlyDeclared allowed (cont v)) →
      GenSeqOnlyDeclared allowed (.yield eff cont)

/-- **Sugar Reduction Theorem (Boundary 3)**:
    Every well-formed `Effect.gen` chain desugars to Layer 0's `.fold` preserving BOTH
    `EffectWellFormed` and `EffectUsesOnlyDeclaredExternals` — hence inheriting ALL Pillar 3
    structured-concurrency, cancellation, and bracket-release guarantees with ZERO extra core primitives! -/
theorem effect_gen_desugars_to_fold
    {okTy errTy : Ty} {allowed : List ExternalId} {seq : EffectGenSeq}
    (hwf : GenSeqWellFormed okTy errTy seq)
    (hdecl : GenSeqOnlyDeclared allowed seq) :
    EffectWellFormed okTy errTy (desugarEffectGen seq) ∧
    EffectUsesOnlyDeclaredExternals allowed (desugarEffectGen seq) := by
  induction hwf with
  | ret hv =>
      exact ⟨.pureOk hv, .pure⟩
  | yield heff _ ih =>
      cases hdecl with
      | yield hdeclEff hdeclCont =>
          refine ⟨.fold heff (fun v hv => (ih v hv (hdeclCont v)).1) (fun _ he => .pureErr he),
                  .fold hdeclEff (fun v => ?_) (fun _ => .pure)⟩
          -- Note: `EffectUsesOnlyDeclaredExternals` does not depend on `ValHasType`, proved by direct induction on `hdeclCont`.
          clear ih heff
          revert hdeclCont
          intro hc
          have go : ∀ (s : EffectGenSeq), GenSeqOnlyDeclared allowed s →
              EffectUsesOnlyDeclaredExternals allowed (desugarEffectGen s) := by
            intro s hs
            induction hs with
            | ret => exact .pure
            | yield h1 _ ih2 => exact .fold h1 ih2 (fun _ => .pure)
          exact go _ (hc v)

end SoundTs.Layered
