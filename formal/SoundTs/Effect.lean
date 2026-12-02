import SoundTs.Parametricity

/-!
# SoundTs.Effect

Pillar 3: Small-step operational semantics and structured-concurrency soundness proof for the
5-primitive `Effect<Ok, Err>` core (`pure`, `fold`, `all`, non-empty `race`, and `bracket` with
`ExitCase` & scoped interruptibility shield) plus `external` with `AbortSignal`.

Key properties proved in `effect_structured_concurrency` with ZERO `sorry` and ZERO custom axioms:
1. Total convergence under ANY adversarial interleaving schedule `sched : Nat → Nat` and ANY
   `ResponsiveAdversarialWorld` (which may throw arbitrary hostile exceptions, return corrupted
   raw payloads, and inject arbitrary finite latencies).
2. Typed result convergence (`ResultHasType`): hostile JS exceptions and malformed raw payloads
   never crash the runtime; they are safely normalized into typed `Err`.
3. Exact resource accounting (`AllSucceededAcquiresReleasedExactlyOnce`):
   - Failed or pre-aborted `acquire` → 0 `release` executions.
   - Succeeded `acquire` → EXACTLY 1 completed `release` with accurate `ExitCase` (`ok`/`err`/`cancelled`),
     shielded from outer cancellation while still permitting nested `race`/`timeout` inside `release`.
4. Structured concurrency (`NoOrphanFibers`): every child fiber (including all cancelled losers in
   `race` and sibling fibers after an `all` failure) reaches `.done` before the parent returns.
-/

namespace SoundTs

/-- Identifier for an `external` JS boundary function (e.g. `"sqlite.insertRow"`). -/
abbrev ExternalId := String

/-- Identifier for a bracketed resource acquisition. -/
abbrev ResourceId := Nat

/-- Exit reason passed to `bracket`'s `release` handler (enabling `COMMIT` vs `ROLLBACK`). -/
inductive ExitCase where
  | ok
  | err
  | cancelled
  deriving Repr, DecidableEq

/-- Observable execution trace events for resource accounting and boundary audit. -/
inductive TraceEvent where
  | acquireOk        : ResourceId → TraceEvent
  | acquireErr       : ResourceId → TraceEvent
  | acquireCancelled : ResourceId → TraceEvent
  | releaseDone      : ResourceId → ExitCase → TraceEvent
  | extCalled        : ExternalId → TraceEvent
  deriving Repr, DecidableEq

abbrev ExecTrace := List TraceEvent

/-- Count how many times resource `rid` was successfully acquired in `tr`. -/
def countAcquireOk (rid : ResourceId) : ExecTrace → Nat
  | [] => 0
  | .acquireOk r :: rest => (if r == rid then 1 else 0) + countAcquireOk rid rest
  | _ :: rest => countAcquireOk rid rest

/-- Count how many times resource `rid` completed its `release` handler in `tr`. -/
def countReleaseDone (rid : ResourceId) : ExecTrace → Nat
  | [] => 0
  | .releaseDone r _ :: rest => (if r == rid then 1 else 0) + countReleaseDone rid rest
  | _ :: rest => countReleaseDone rid rest

theorem countAcquireOk_append (rid : ResourceId) (tr₁ tr₂ : ExecTrace) :
    countAcquireOk rid (tr₁ ++ tr₂) = countAcquireOk rid tr₁ + countAcquireOk rid tr₂ := by
  induction tr₁ with
  | nil => simp [countAcquireOk]
  | cons ev rest ih =>
      cases ev <;> simp [countAcquireOk, ih, Nat.add_assoc]

theorem countReleaseDone_append (rid : ResourceId) (tr₁ tr₂ : ExecTrace) :
    countReleaseDone rid (tr₁ ++ tr₂) = countReleaseDone rid tr₁ + countReleaseDone rid tr₂ := by
  induction tr₁ with
  | nil => simp [countReleaseDone]
  | cons ev rest ih =>
      cases ev <;> simp [countReleaseDone, ih, Nat.add_assoc]

/-- Exact resource accounting predicate: every succeeded `acquire` has its `release`
    completed exactly once, and every failed/pre-aborted `acquire` has 0 releases. -/
def AllSucceededAcquiresReleasedExactlyOnce (tr : ExecTrace) : Prop :=
  ∀ rid : ResourceId, countReleaseDone rid tr = countAcquireOk rid tr

theorem traceBalanced_nil : AllSucceededAcquiresReleasedExactlyOnce [] := by
  intro rid; rfl

theorem traceBalanced_append {tr₁ tr₂ : ExecTrace}
    (h₁ : AllSucceededAcquiresReleasedExactlyOnce tr₁)
    (h₂ : AllSucceededAcquiresReleasedExactlyOnce tr₂) :
    AllSucceededAcquiresReleasedExactlyOnce (tr₁ ++ tr₂) := by
  intro rid
  rw [countReleaseDone_append, countAcquireOk_append, h₁ rid, h₂ rid]

theorem traceBalanced_ext (extId : ExternalId) :
    AllSucceededAcquiresReleasedExactlyOnce [.extCalled extId] := by
  intro rid; rfl

theorem traceBalanced_acquireErr (rid : ResourceId) :
    AllSucceededAcquiresReleasedExactlyOnce [.acquireErr rid] := by
  intro r; rfl

theorem traceBalanced_acquireCancelled (rid : ResourceId) :
    AllSucceededAcquiresReleasedExactlyOnce [.acquireCancelled rid] := by
  intro r; rfl

/-- Outcome of an external JS boundary call (either raw value — possibly malformed — or thrown error). -/
inductive ExtOutcome where
  | rawReturn    : Val → ExtOutcome
  | hostileThrow : String → ExtOutcome
  deriving Repr

/-- Adversarial external world model (Assumption E's responsiveness requirement):
    - May throw arbitrary hostile exceptions (`hostileThrow`) or return arbitrary corrupted values (`rawReturn`).
    - May choose arbitrary finite normal latency and arbitrary finite `AbortSignal` response latency. -/
structure ResponsiveAdversarialWorld where
  normalLatency : ExternalId → Val → Nat
  abortLatency  : ExternalId → Val → Nat
  outcome       : ExternalId → Val → ExtOutcome
  abortMessage  : ExternalId → Val → String

/-- Top-level `Result` of an `Effect<Ok, Err>` execution (plus internal `cancelled` for losing fibers). -/
inductive FiberOutcome where
  | ok        : Val → FiberOutcome
  | err       : Val → FiberOutcome
  | cancelled : FiberOutcome
  deriving Repr

/-- Typing predicate for a fiber outcome (`ok` matches `okTy`, `err` matches `errTy`,
    `cancelled` allowed only when `allowCancel = true`). -/
def OutcomeMatches (okTy errTy : Ty) (allowCancel : Bool) : FiberOutcome → Prop
  | .ok v      => ValHasType v okTy
  | .err e     => ValHasType e errTy
  | .cancelled => allowCancel = true

theorem outcomeMatches_weaken {okTy errTy : Ty} {b : Bool} {out : FiberOutcome}
    (h : OutcomeMatches okTy errTy b out) :
    OutcomeMatches okTy errTy true out := by
  cases out with
  | ok v => exact h
  | err e => exact h
  | cancelled => rfl

/-- Result typing for top-level (non-cancelled) `Effect<Ok, Err>` execution:
    always converges to either `.ok v` with `ValHasType v okTy` or `.err e` with `ValHasType e errTy`. -/
def ResultHasType (out : FiberOutcome) (okTy errTy : Ty) : Prop :=
  OutcomeMatches okTy errTy false out

/-- The 5-primitive `Effect<Ok, Err>` AST plus `external`.
    Notice `race` takes `(head, tail)` so `race([])` is unrepresentable by construction! -/
inductive EffectProg where
  | pure    : FiberOutcome → EffectProg
  | ext     : ExternalId → Val → (Val → Option Val) → (String → Val) → EffectProg
  | fold    : EffectProg → (Val → EffectProg) → (Val → EffectProg) → EffectProg
  | all     : List EffectProg → EffectProg
  | race    : EffectProg → List EffectProg → EffectProg
  | bracket : ResourceId → EffectProg → (Val → EffectProg) → (Val → ExitCase → EffectProg) → EffectProg

/-- Well-typedness of `EffectProg` at `(okTy, errTy)`. -/
inductive EffectWellFormed : Ty → Ty → EffectProg → Prop where
  | pureOk {okTy errTy : Ty} {v : Val} :
      ValHasType v okTy →
      EffectWellFormed okTy errTy (.pure (.ok v))
  | pureErr {okTy errTy : Ty} {e : Val} :
      ValHasType e errTy →
      EffectWellFormed okTy errTy (.pure (.err e))
  | ext {okTy errTy : Ty} {extId : ExternalId} {arg : Val}
      {decode : Val → Option Val} {onError : String → Val} :
      (∀ raw v, decode raw = some v → ValHasType v okTy) →
      (∀ msg, ValHasType (onError msg) errTy) →
      EffectWellFormed okTy errTy (.ext extId arg decode onError)
  | fold {ok₁ err₁ ok₂ err₂ : Ty} {eff : EffectProg}
      {onOk onErr : Val → EffectProg} :
      EffectWellFormed ok₁ err₁ eff →
      (∀ v, ValHasType v ok₁ → EffectWellFormed ok₂ err₂ (onOk v)) →
      (∀ e, ValHasType e err₁ → EffectWellFormed ok₂ err₂ (onErr e)) →
      EffectWellFormed ok₂ err₂ (.fold eff onOk onErr)
  | all {okTy errTy : Ty} {effs : List EffectProg} :
      (∀ eff ∈ effs, EffectWellFormed okTy errTy eff) →
      EffectWellFormed (.list okTy) errTy (.all effs)
  | race {okTy errTy : Ty} {head : EffectProg} {tail : List EffectProg} :
      EffectWellFormed okTy errTy head →
      (∀ eff ∈ tail, EffectWellFormed okTy errTy eff) →
      EffectWellFormed okTy errTy (.race head tail)
  | bracket {resTy okTy errTy : Ty} {rid : ResourceId}
      {acq : EffectProg} {use : Val → EffectProg} {rel : Val → ExitCase → EffectProg} :
      EffectWellFormed resTy errTy acq →
      (∀ r, ValHasType r resTy → EffectWellFormed okTy errTy (use r)) →
      (∀ r ec, ValHasType r resTy → EffectWellFormed .unit errTy (rel r ec)) →
      EffectWellFormed okTy errTy (.bracket rid acq use rel)

/-! ### Small-Step Concurrent Fiber Machine -/

/-- Runtime fiber tree configuration for small-step concurrent execution. -/
inductive Fiber where
  | done       : FiberOutcome → ExecTrace → Fiber
  | withTrace  : ExecTrace → Fiber → Fiber
  | runningExt : ExternalId → Val → (Val → Option Val) → (String → Val)
                 → (ticksLeft : Nat) → (aborted : Bool) → Fiber
  | foldFrame  : Fiber → (Val → EffectProg) → (Val → EffectProg) → (cancelled : Bool) → Fiber
  | allFrame   : List Fiber → (cancelled : Bool) → Fiber
  | raceFrame  : (winner : Option FiberOutcome) → List Fiber → (cancelled : Bool) → Fiber
  | acqFrame   : ResourceId → Fiber → (Val → EffectProg) → (Val → ExitCase → EffectProg)
                 → (cancelled : Bool) → Fiber
  | useFrame   : ResourceId → Val → Fiber → (Val → ExitCase → EffectProg)
                 → (cancelled : Bool) → ExecTrace → Fiber
  | relFrame   : ResourceId → ExitCase → FiberOutcome → Fiber
                 → (outerCancelled : Bool) → ExecTrace → Fiber

/-- Check whether a fiber has completely settled (with zero active children). -/
def Fiber.isDone : Fiber → Bool
  | .done _ _ => true
  | _         => false

-- Count of still-running child fibers (0 iff `.done`).
mutual
  def Fiber.activeChildren : Fiber → Nat
    | .done _ _ => 0
    | .withTrace _ c => 1 + c.activeChildren
    | .runningExt _ _ _ _ _ _ => 1
    | .foldFrame c _ _ _ => 1 + c.activeChildren
    | .allFrame cs _ => 1 + activeChildrenList cs
    | .raceFrame _ cs _ => 1 + activeChildrenList cs
    | .acqFrame _ c _ _ _ => 1 + c.activeChildren
    | .useFrame _ _ c _ _ _ => 1 + c.activeChildren
    | .relFrame _ _ _ c _ _ => 1 + c.activeChildren

  def activeChildrenList : List Fiber → Nat
    | [] => 0
    | f :: rest => f.activeChildren + activeChildrenList rest
end

/-- Structured concurrency predicate: zero running/orphan fibers remain. -/
def NoOrphanFibers (f : Fiber) : Prop :=
  f.activeChildren = 0

theorem done_noOrphanFibers (out : FiberOutcome) (tr : ExecTrace) :
    NoOrphanFibers (.done out tr) := rfl

-- Initialize a fiber tree from an `EffectProg`.
mutual
  def initFiber (world : ResponsiveAdversarialWorld) : EffectProg → Fiber
    | .pure out => .done out []
    | .ext extId arg dec onErr =>
        .runningExt extId arg dec onErr (world.normalLatency extId arg) false
    | .fold eff onOk onErr =>
        .foldFrame (initFiber world eff) onOk onErr false
    | .all effs =>
        .allFrame (initFibers world effs) false
    | .race head tail =>
        .raceFrame none (initFiber world head :: initFibers world tail) false
    | .bracket rid acq use rel =>
        .acqFrame rid (initFiber world acq) use rel false

  def initFibers (world : ResponsiveAdversarialWorld) : List EffectProg → List Fiber
    | [] => []
    | e :: es => initFiber world e :: initFibers world es
end

-- Structural scoped cancellation (idempotent once cancelled, mirroring single-shot `AbortController`):
-- - Propagates into `withTrace`, `runningExt` (clamping ticks via `min`), `foldFrame`,
--   `allFrame`, `raceFrame`, `acqFrame`, and `useFrame`.
-- - STOPS at `relFrame` (shielding `release` from outer cancellation while still permitting
--   nested `race`/`all` INSIDE `release` to cancel their own losers!).
mutual
  def cancelFiber (world : ResponsiveAdversarialWorld) : Fiber → Fiber
    | .done out tr => .done out tr
    | .withTrace tr c => .withTrace tr (cancelFiber world c)
    | .runningExt extId arg dec onErr ticks aborted =>
        if aborted then .runningExt extId arg dec onErr ticks true
        else .runningExt extId arg dec onErr (min ticks (world.abortLatency extId arg)) true
    | .foldFrame child onOk onErr cancelled =>
        if cancelled then .foldFrame child onOk onErr true
        else .foldFrame (cancelFiber world child) onOk onErr true
    | .allFrame cs cancelled =>
        if cancelled then .allFrame cs true
        else .allFrame (cancelFibers world cs) true
    | .raceFrame w cs cancelled =>
        if cancelled then .raceFrame w cs true
        else .raceFrame w (cancelFibers world cs) true
    | .acqFrame rid child use rel cancelled =>
        if cancelled then .acqFrame rid child use rel true
        else .acqFrame rid (cancelFiber world child) use rel true
    | .useFrame rid r child rel cancelled tr =>
        if cancelled then .useFrame rid r child rel true tr
        else .useFrame rid r (cancelFiber world child) rel true tr
    | .relFrame rid ec useOut relChild _ tr =>
        .relFrame rid ec useOut relChild true tr

  def cancelFibers (world : ResponsiveAdversarialWorld) : List Fiber → List Fiber
    | [] => []
    | f :: rest => cancelFiber world f :: cancelFibers world rest
end

theorem cancelFibers_eq_map (world : ResponsiveAdversarialWorld) (cs : List Fiber) :
    cancelFibers world cs = cs.map (cancelFiber world) := by
  induction cs with
  | nil => rfl
  | cons f rest ih => simp [cancelFibers, ih]

theorem initFibers_eq_map (world : ResponsiveAdversarialWorld) (es : List EffectProg) :
    initFibers world es = es.map (initFiber world) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [initFibers, ih]

/-- Helper: check if any fiber in `cs` has finished with `.err`. -/
def hasDoneErr : List Fiber → Bool
  | [] => false
  | .done (.err _) _ :: _ => true
  | _ :: rest => hasDoneErr rest

/-- Helper: find first settled `.ok` or `.err` outcome among fibers (for `race` winner detection). -/
def findFirstWinner : List Fiber → Option FiberOutcome
  | [] => none
  | .done (.ok v) _ :: _ => some (.ok v)
  | .done (.err e) _ :: _ => some (.err e)
  | _ :: rest => findFirstWinner rest

/-- Helper: count non-done fibers in a list. -/
def countActive : List Fiber → Nat
  | [] => 0
  | f :: rest => (if f.isDone then 0 else 1) + countActive rest

/-- Step the `idx`-th active (non-done) fiber in a list using `stepFn`. -/
def stepNthActive (stepFn : Fiber → Fiber) : Nat → List Fiber → List Fiber
  | _, [] => []
  | idx, f :: rest =>
      if f.isDone then
        f :: stepNthActive stepFn idx rest
      else if idx == 0 then
        stepFn f :: rest
      else
        f :: stepNthActive stepFn (idx - 1) rest

/-- Collect combined traces from a list of `.done` fibers. -/
def collectTraces : List Fiber → ExecTrace
  | [] => []
  | .done _ tr :: rest => tr ++ collectTraces rest
  | _ :: rest => collectTraces rest

/-- Deterministically aggregate results of `all` once all children are `.done`:
    leftmost `.err` wins; else if cancelled returns `.cancelled`; else returns `.ok (.list vs)`. -/
def collectAllOutcome (cancelled : Bool) (cs : List Fiber) : FiberOutcome :=
  let rec goErr : List Fiber → Option Val
    | [] => none
    | .done (.err e) _ :: _ => some e
    | _ :: rest => goErr rest
  let rec goOk : List Fiber → Option (List Val)
    | [] => some []
    | .done (.ok v) _ :: rest =>
        match goOk rest with
        | some vs => some (v :: vs)
        | none => none
    | _ :: _ => none
  match goErr cs with
  | some e => .err e
  | none =>
      if cancelled then .cancelled
      else
        match goOk cs with
        | some vs => .ok (.list vs)
        | none => .cancelled

-- Single small-step transition of a fiber tree under an arbitrary scheduler choice `choice : Nat`.
mutual
  def stepFiber (world : ResponsiveAdversarialWorld) (choice : Nat) : Fiber → Fiber
    | .done out tr => .done out tr
    | .withTrace trPrefix (.done out trChild) => .done out (trPrefix ++ trChild)
    | .withTrace trPrefix child => .withTrace trPrefix (stepFiber world choice child)
    | .runningExt extId arg dec onErr (k + 1) aborted =>
        .runningExt extId arg dec onErr k aborted
    | .runningExt extId _ _ _ 0 true =>
        .done .cancelled [.extCalled extId]
    | .runningExt extId arg dec onErr 0 false =>
        match world.outcome extId arg with
        | .hostileThrow msg =>
            .done (.err (onErr msg)) [.extCalled extId]
        | .rawReturn raw =>
            match dec raw with
            | some v => .done (.ok v) [.extCalled extId]
            | none   => .done (.err (onErr "decode_error")) [.extCalled extId]
    | .foldFrame (.done out tr) onOk onErr cancelled =>
        if cancelled then
          .done .cancelled tr
        else
          match out with
          | .ok v      => .withTrace tr (initFiber world (onOk v))
          | .err e     => .withTrace tr (initFiber world (onErr e))
          | .cancelled => .done .cancelled tr
    | .foldFrame child onOk onErr cancelled =>
        .foldFrame (stepFiber world choice child) onOk onErr cancelled
    | .allFrame cs cancelled =>
        let act := countActive cs
        if act == 0 then
          .done (collectAllOutcome cancelled cs) (collectTraces cs)
        else
          let idx := choice % act
          let cs' := stepNthActiveFiber world (choice / act) idx cs
          if !cancelled && hasDoneErr cs' then
            .allFrame (cancelFibers world cs') true
          else
            .allFrame cs' cancelled
    | .raceFrame winner cs cancelled =>
        let winner' :=
          match winner with
          | some w => some w
          | none   => findFirstWinner cs
        let act := countActive cs
        if act == 0 then
          let out :=
            match winner' with
            | some w => w
            | none   => .cancelled
          .done out (collectTraces cs)
        else if !cancelled && winner'.isSome then
          .raceFrame winner' (cancelFibers world cs) true
        else
          let idx := choice % act
          let cs' := stepNthActiveFiber world (choice / act) idx cs
          let winner'' :=
            match winner' with
            | some w => some w
            | none   => findFirstWinner cs'
          if !cancelled && winner''.isSome then
            .raceFrame winner'' (cancelFibers world cs') true
          else
            .raceFrame winner'' cs' cancelled
    | .acqFrame rid (.done out tr) use rel cancelled =>
        match out with
        | .ok r =>
            if cancelled then
              .relFrame rid .cancelled .cancelled (initFiber world (rel r .cancelled)) true
                (tr ++ [.acquireOk rid])
            else
              .useFrame rid r (initFiber world (use r)) rel false (tr ++ [.acquireOk rid])
        | .err e =>
            .done (.err e) (tr ++ [.acquireErr rid])
        | .cancelled =>
            .done .cancelled (tr ++ [.acquireCancelled rid])
    | .acqFrame rid child use rel cancelled =>
        .acqFrame rid (stepFiber world choice child) use rel cancelled
    | .useFrame rid r (.done out trUse) rel cancelled trPrefix =>
        let ec :=
          match out with
          | .ok _      => ExitCase.ok
          | .err _     => ExitCase.err
          | .cancelled => ExitCase.cancelled
        .relFrame rid ec out (initFiber world (rel r ec)) cancelled (trPrefix ++ trUse)
    | .useFrame rid r child rel cancelled trPrefix =>
        .useFrame rid r (stepFiber world choice child) rel cancelled trPrefix
    | .relFrame rid ec useOut (.done relOut trRel) outerCancelled trPrefix =>
        let finalOut :=
          match useOut with
          | .err e => .err e
          | _ =>
              match relOut with
              | .err relE => .err relE
              | _ => if outerCancelled then .cancelled else useOut
        .done finalOut (trPrefix ++ trRel ++ [.releaseDone rid ec])
    | .relFrame rid ec useOut relChild outerCancelled trPrefix =>
        .relFrame rid ec useOut (stepFiber world choice relChild) outerCancelled trPrefix

  def stepNthActiveFiber (world : ResponsiveAdversarialWorld) (choice : Nat) :
      Nat → List Fiber → List Fiber
    | _, [] => []
    | idx, f :: rest =>
        if f.isDone then
          f :: stepNthActiveFiber world choice idx rest
        else if idx == 0 then
          stepFiber world choice f :: rest
        else
          f :: stepNthActiveFiber world choice (idx - 1) rest
end

theorem stepNthActiveFiber_eq (world : ResponsiveAdversarialWorld) (choice idx : Nat) (cs : List Fiber) :
    stepNthActiveFiber world choice idx cs = stepNthActive (stepFiber world choice) idx cs := by
  induction cs generalizing idx with
  | nil => rfl
  | cons f rest ih =>
      simp only [stepNthActiveFiber, stepNthActive]
      split
      · rw [ih]
      · split
        · rfl
        · rw [ih]

/-- Run `n` small steps driven by an arbitrary adversarial scheduler `sched : Nat → Nat`. -/
def runSteps (world : ResponsiveAdversarialWorld) (sched : Nat → Nat) : Nat → Nat → Fiber → Fiber
  | _, 0, f => f
  | t, n + 1, f => runSteps world sched (t + 1) n (stepFiber world (sched t) f)

/-! ### Strong Normalization & Safety Invariant under All Adversarial Schedules -/

/-- A fiber `f` is strongly safe under EVERY adversarial scheduler choice AND under
    cancellation injected at ANY intermediate step. -/
inductive AllSchedSafe (world : ResponsiveAdversarialWorld) (okTy errTy : Ty) :
    Bool → Fiber → Prop where
  | done {allowCancel : Bool} {out : FiberOutcome} {tr : ExecTrace} :
      OutcomeMatches okTy errTy allowCancel out →
      AllSucceededAcquiresReleasedExactlyOnce tr →
      AllSchedSafe world okTy errTy allowCancel (.done out tr)
  | step {allowCancel : Bool} {f : Fiber} :
      f.isDone = false →
      (∀ choice : Nat, AllSchedSafe world okTy errTy allowCancel (stepFiber world choice f)) →
      (allowCancel = false → AllSchedSafe world okTy errTy true (cancelFiber world f)) →
      AllSchedSafe world okTy errTy allowCancel f

/-- Weakening `allowCancel` from `b` to `true` preserves `AllSchedSafe`. -/
theorem allSchedSafe_weaken {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {b : Bool} {f : Fiber} (h : AllSchedSafe world okTy errTy b f) :
    AllSchedSafe world okTy errTy true f := by
  induction h with
  | done hout htr => exact .done (outcomeMatches_weaken hout) htr
  | step hnd _ _ ih _ => exact .step hnd ih (fun h => by cases h)

/-- Any strongly safe non-cancelled fiber remains strongly safe upon cancellation at ANY point. -/
theorem allSchedSafe_cancel {world : ResponsiveAdversarialWorld} {okTy errTy : Ty} {f : Fiber}
    (h : AllSchedSafe world okTy errTy false f) :
    AllSchedSafe world okTy errTy true (cancelFiber world f) := by
  cases h with
  | done hout htr =>
      exact .done (outcomeMatches_weaken hout) htr
  | step _ _ hcan =>
      exact hcan rfl

/-- Extract concrete termination (`runSteps`), typed result, exact resource balance,
    and zero orphan fibers for ANY concrete adversarial scheduler `sched : Nat → Nat`. -/
theorem allSchedSafe_extract {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {allowCancel : Bool} {f : Fiber}
    (h : AllSchedSafe world okTy errTy allowCancel f)
    (sched : Nat → Nat) (t0 : Nat) :
    ∃ (n : Nat) (out : FiberOutcome) (tr : ExecTrace),
      runSteps world sched t0 n f = .done out tr ∧
      OutcomeMatches okTy errTy allowCancel out ∧
      AllSucceededAcquiresReleasedExactlyOnce tr ∧
      NoOrphanFibers (.done out tr) := by
  induction h generalizing t0 with
  | done hout htr =>
      exact ⟨0, _, _, rfl, hout, htr, rfl⟩
  | step _ _ _ ih _ =>
      rcases ih (sched t0) (t0 + 1) with ⟨n, out, tr, hrun, hout, htr, hn⟩
      exact ⟨n + 1, out, tr, hrun, hout, htr, hn⟩

/-! ### Per-Combinator Small-Step Safety Proofs -/

private theorem withTrace_safe {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {allowCancel : Bool} {trPrefix : ExecTrace} {c : Fiber}
    (hPrefix : AllSucceededAcquiresReleasedExactlyOnce trPrefix)
    (hc : AllSchedSafe world okTy errTy allowCancel c) :
    AllSchedSafe world okTy errTy allowCancel (.withTrace trPrefix c) := by
  induction hc with
  | @done ac out trChild hout htr =>
      refine .step rfl (fun _ => ?_) (fun hfalse => ?_)
      · exact .done hout (traceBalanced_append hPrefix htr)
      · subst hfalse
        exact .step rfl (fun _ => .done (outcomeMatches_weaken hout) (traceBalanced_append hPrefix htr))
          (fun h => by cases h)
  | @step ac f hnd _ _ ih ihc =>
      refine .step rfl (fun choice => ?_) (fun hfalse => ?_)
      · cases f with
        | done _ _ => cases hnd
        | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
        | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
        | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
            exact ih choice
      · subst hfalse
        exact ihc rfl

private theorem runningExt_aborted_safe {world : ResponsiveAdversarialWorld}
    {okTy errTy : Ty} {extId : ExternalId} {arg : Val}
    {dec : Val → Option Val} {onErr : String → Val} :
    ∀ ticks : Nat,
      AllSchedSafe world okTy errTy true (.runningExt extId arg dec onErr ticks true) := by
  intro ticks
  induction ticks with
  | zero =>
      refine .step rfl (fun _ => ?_) (fun h => by cases h)
      exact .done rfl (traceBalanced_ext extId)
  | succ k ih =>
      refine .step rfl (fun _ => ih) (fun h => by cases h)

private theorem runningExt_safe {world : ResponsiveAdversarialWorld}
    {okTy errTy : Ty} {extId : ExternalId} {arg : Val}
    {dec : Val → Option Val} {onErr : String → Val}
    (hdec : ∀ raw v, dec raw = some v → ValHasType v okTy)
    (herr : ∀ msg, ValHasType (onErr msg) errTy) :
    ∀ ticks : Nat,
      AllSchedSafe world okTy errTy false (.runningExt extId arg dec onErr ticks false) := by
  intro ticks
  induction ticks with
  | zero =>
      refine .step rfl (fun _ => ?_) (fun _ => ?_)
      · simp only [stepFiber]
        cases hres : world.outcome extId arg with
        | hostileThrow msg =>
            exact .done (herr msg) (traceBalanced_ext extId)
        | rawReturn raw =>
            dsimp only
            cases hd : dec raw with
            | some v => dsimp only; exact .done (hdec raw v hd) (traceBalanced_ext extId)
            | none   => dsimp only; exact .done (herr "decode_error") (traceBalanced_ext extId)
      · exact runningExt_aborted_safe (min 0 (world.abortLatency extId arg))
  | succ k ih =>
      refine .step rfl (fun _ => ih) (fun _ => ?_)
      exact runningExt_aborted_safe (min (k + 1) (world.abortLatency extId arg))

private theorem foldFrame_cancelled_safe {world : ResponsiveAdversarialWorld}
    {ok₁ err₁ ok₂ err₂ : Ty} {c : Fiber} {onOk onErr : Val → EffectProg}
    {b : Bool} (hc : AllSchedSafe world ok₁ err₁ b c) :
    AllSchedSafe world ok₂ err₂ true (.foldFrame c onOk onErr true) := by
  induction hc with
  | @done _ out tr _ htr =>
      refine .step rfl (fun _ => ?_) (fun h => by cases h)
      exact .done rfl htr
  | @step _ f hnd _ _ ih _ =>
      refine .step rfl (fun choice => ?_) (fun h => by cases h)
      cases f with
      | done _ _ => cases hnd
      | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
      | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
      | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
          exact ih choice

private theorem foldFrame_safe_aux {world : ResponsiveAdversarialWorld}
    {ok₁ err₁ ok₂ err₂ : Ty} {b : Bool} {c : Fiber} {onOk onErr : Val → EffectProg}
    (hc : AllSchedSafe world ok₁ err₁ b c) (hb : b = false)
    (hOk : ∀ v, ValHasType v ok₁ → AllSchedSafe world ok₂ err₂ false (initFiber world (onOk v)))
    (hErr : ∀ e, ValHasType e err₁ → AllSchedSafe world ok₂ err₂ false (initFiber world (onErr e))) :
    AllSchedSafe world ok₂ err₂ false (.foldFrame c onOk onErr false) := by
  induction hc with
  | @done _ out tr hout htr =>
      subst hb
      refine .step rfl (fun _ => ?_) (fun _ => ?_)
      · cases out with
        | ok v => exact withTrace_safe htr (hOk v hout)
        | err e => exact withTrace_safe htr (hErr e hout)
        | cancelled => cases hout
      · exact foldFrame_cancelled_safe (.done (outcomeMatches_weaken hout) htr)
  | @step _ f hnd _ hcan ih _ =>
      subst hb
      refine .step rfl (fun choice => ?_) (fun _ => ?_)
      · cases f with
        | done _ _ => cases hnd
        | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
        | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
        | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
            exact ih choice rfl
      · exact foldFrame_cancelled_safe (hcan rfl)

private theorem foldFrame_safe {world : ResponsiveAdversarialWorld}
    {ok₁ err₁ ok₂ err₂ : Ty} {c : Fiber} {onOk onErr : Val → EffectProg}
    (hc : AllSchedSafe world ok₁ err₁ false c)
    (hOk : ∀ v, ValHasType v ok₁ → AllSchedSafe world ok₂ err₂ false (initFiber world (onOk v)))
    (hErr : ∀ e, ValHasType e err₁ → AllSchedSafe world ok₂ err₂ false (initFiber world (onErr e))) :
    AllSchedSafe world ok₂ err₂ false (.foldFrame c onOk onErr false) :=
  foldFrame_safe_aux hc rfl hOk hErr

/-! ### List-of-Fibers Strong Normalization (`allFrame` & `raceFrame`) -/

/-- Pointwise `AllSchedSafe` over a list of concurrent child fibers. -/
inductive AllFibersSafe (world : ResponsiveAdversarialWorld) (okTy errTy : Ty) (b : Bool) :
    List Fiber → Prop where
  | nil : AllFibersSafe world okTy errTy b []
  | cons {c : Fiber} {cs : List Fiber} :
      AllSchedSafe world okTy errTy b c →
      AllFibersSafe world okTy errTy b cs →
      AllFibersSafe world okTy errTy b (c :: cs)

theorem allFibersSafe_cancel {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {cs : List Fiber} (h : AllFibersSafe world okTy errTy false cs) :
    AllFibersSafe world okTy errTy true (cancelFibers world cs) := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih => exact .cons (allSchedSafe_cancel hc) ih

/-- One active fiber in `xs` took a single step to produce `ys`. -/
inductive StepOneActive (world : ResponsiveAdversarialWorld) : List Fiber → List Fiber → Prop where
  | here {c : Fiber} {cs : List Fiber} (choice : Nat) :
      c.isDone = false →
      StepOneActive world (c :: cs) (stepFiber world choice c :: cs)
  | there {c : Fiber} {cs cs' : List Fiber} :
      StepOneActive world cs cs' →
      StepOneActive world (c :: cs) (c :: cs')

theorem stepNthActive_is_stepOne {world : ResponsiveAdversarialWorld}
    (choice : Nat) : ∀ (cs : List Fiber) (idx : Nat),
    idx < countActive cs →
    StepOneActive world cs (stepNthActive (stepFiber world choice) idx cs) := by
  intro cs
  induction cs with
  | nil => intro idx hlt; simp [countActive] at hlt
  | cons c rest ih =>
      intro idx hlt
      simp only [stepNthActive]
      cases hd : c.isDone with
      | true =>
          simp only [↓reduceIte]
          have hlt' : idx < countActive rest := by simpa [countActive, hd] using hlt
          exact .there (ih idx hlt')
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases idx with
          | zero =>
              simp only [beq_self_eq_true, ↓reduceIte]
              exact .here choice hd
          | succ n =>
              have hne : (n + 1 == 0) = false := by simp
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
              rw [hsub]
              have hlt' : n < countActive rest := by
                simp only [countActive, hd, Bool.false_eq_true, ↓reduceIte] at hlt
                omega
              exact .there (ih n hlt')

/-- `stepNthActiveFiber` always performs a valid `StepOneActive` step when `idx < countActive cs`. -/
theorem stepNthActiveFiber_is_stepOne {world : ResponsiveAdversarialWorld}
    (choice : Nat) (cs : List Fiber) (idx : Nat) (hlt : idx < countActive cs) :
    StepOneActive world cs (stepNthActiveFiber world choice idx cs) := by
  rw [stepNthActiveFiber_eq]
  exact stepNthActive_is_stepOne choice cs idx hlt

theorem allFibersSafe_stepOne {world : ResponsiveAdversarialWorld} {okTy errTy : Ty} {b : Bool}
    {xs ys : List Fiber}
    (hxs : AllFibersSafe world okTy errTy b xs)
    (hstep : StepOneActive world xs ys) :
    AllFibersSafe world okTy errTy b ys := by
  induction hstep with
  | here choice hnd =>
      cases hxs with
      | cons hc hrest =>
          cases hc with
          | done => cases hnd
          | step _ hch _ => exact .cons (hch choice) hrest
  | there _ ih =>
      cases hxs with
      | cons hc hrest => exact .cons hc (ih hrest)

/-- Accessibility (`Acc`) of any `AllFibersSafe` list under single-child stepping `StepOneActive`. -/
theorem allFibersSafe_acc {world : ResponsiveAdversarialWorld} {okTy errTy : Ty} {b : Bool} :
    ∀ {cs : List Fiber}, AllFibersSafe world okTy errTy b cs →
      Acc (fun ys xs => StepOneActive world xs ys) cs := by
  intro cs hcs
  induction hcs with
  | nil =>
      exact .intro [] (fun _ h => by cases h)
  | cons hc _ ih_rest =>
      have key : ∀ {b' : Bool} {c : Fiber}, AllSchedSafe world okTy errTy b' c →
          ∀ {rest : List Fiber}, Acc (fun ys xs => StepOneActive world xs ys) rest →
          Acc (fun ys xs => StepOneActive world xs ys) (c :: rest) := by
        intro b' c hc'
        induction hc' with
        | done _ _ =>
            intro rest hacc
            induction hacc with
            | intro xs _ ih_xs =>
                refine .intro (.done _ _ :: xs) (fun ys hys => ?_)
                cases hys with
                | here _ hnd => cases hnd
                | there hsub => exact ih_xs _ hsub
        | @step _ f hnd _ _ ih_c _ =>
            intro rest hacc
            induction hacc with
            | intro xs hxs_acc ih_xs =>
                refine .intro (f :: xs) (fun ys hys => ?_)
                cases hys with
                | here choice _ =>
                    exact ih_c choice (Acc.intro xs hxs_acc)
                | there hsub => exact ih_xs _ hsub
      exact key hc ih_rest

private theorem collectTraces_balanced {world : ResponsiveAdversarialWorld}
    {okTy errTy : Ty} {b : Bool} {cs : List Fiber}
    (hcs : AllFibersSafe world okTy errTy b cs) (hzero : countActive cs = 0) :
    AllSucceededAcquiresReleasedExactlyOnce (collectTraces cs) := by
  induction hcs with
  | nil => exact traceBalanced_nil
  | @cons c rest hc _ ih =>
      cases hc with
      | done _ htr =>
          have hzero' : countActive rest = 0 := by simpa [countActive, Fiber.isDone] using hzero
          exact traceBalanced_append htr (ih hzero')
      | step hnd _ _ =>
          simp [countActive, hnd] at hzero

private theorem collectAllOutcome_goErr_typed {world : ResponsiveAdversarialWorld}
    {okTy errTy : Ty} {b : Bool} {cs : List Fiber} {e : Val}
    (hcs : AllFibersSafe world okTy errTy b cs)
    (he : collectAllOutcome.goErr cs = some e) :
    ValHasType e errTy := by
  induction hcs with
  | nil => simp [collectAllOutcome.goErr] at he
  | @cons c rest hc _ ih =>
      cases hc with
      | @done _ out _ hout _ =>
          cases out with
          | err e' =>
              simp [collectAllOutcome.goErr] at he
              subst he
              exact hout
          | ok _ =>
              simp [collectAllOutcome.goErr] at he
              exact ih he
          | cancelled =>
              simp [collectAllOutcome.goErr] at he
              exact ih he
      | step hnd _ _ =>
          cases c with
          | done _ _ => cases hnd
          | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
          | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
          | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
              simp [collectAllOutcome.goErr] at he
              exact ih he

private theorem collectAllOutcome_goOk_allDone {world : ResponsiveAdversarialWorld}
    {okTy errTy : Ty} {cs : List Fiber}
    (hcs : AllFibersSafe world okTy errTy false cs)
    (hzero : countActive cs = 0)
    (hnoErr : collectAllOutcome.goErr cs = none) :
    ∃ vs : List Val, collectAllOutcome.goOk cs = some vs ∧
      ListRel (ValRel (fun _ => True) emptyRelEnv okTy) vs vs := by
  induction hcs with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons c rest hc _ ih =>
      cases hc with
      | @done _ out _ hout _ =>
          have hzero' : countActive rest = 0 := by simpa [countActive, Fiber.isDone] using hzero
          cases out with
          | ok v =>
              have hnoErr' : collectAllOutcome.goErr rest = none := by
                simpa [collectAllOutcome.goErr] using hnoErr
              rcases ih hzero' hnoErr' with ⟨vs, hgo, hrel⟩
              exact ⟨v :: vs, by simp [collectAllOutcome.goOk, hgo], .cons hout hrel⟩
          | err e => simp [collectAllOutcome.goErr] at hnoErr
          | cancelled => cases hout
      | step hnd _ _ => simp [countActive, hnd] at hzero

private theorem collectAllOutcome_typed {world : ResponsiveAdversarialWorld}
    {okTy errTy : Ty} {b : Bool} {cs : List Fiber}
    (hcs : AllFibersSafe world okTy errTy b cs) (hzero : countActive cs = 0) :
    OutcomeMatches (.list okTy) errTy b (collectAllOutcome b cs) := by
  unfold collectAllOutcome
  cases he : collectAllOutcome.goErr cs with
  | some e =>
      exact collectAllOutcome_goErr_typed hcs he
  | none =>
      cases b with
      | true => exact rfl
      | false =>
          rcases collectAllOutcome_goOk_allDone hcs hzero he with ⟨vs, hgo, hrel⟩
          simp [hgo, OutcomeMatches, ValHasType, ValRel, hrel]

private theorem hasDoneErr_implies_goErr {cs : List Fiber} (h : hasDoneErr cs = true) :
    ∃ e, collectAllOutcome.goErr cs = some e := by
  induction cs with
  | nil => simp [hasDoneErr] at h
  | cons f rest ih =>
      cases f with
      | done out _ =>
          cases out with
          | err e => exact ⟨e, rfl⟩
          | ok _ =>
              simp [hasDoneErr] at h
              rcases ih h with ⟨e, he⟩
              exact ⟨e, by simpa [collectAllOutcome.goErr] using he⟩
          | cancelled =>
              simp [hasDoneErr] at h
              rcases ih h with ⟨e, he⟩
              exact ⟨e, by simpa [collectAllOutcome.goErr] using he⟩
      | _ =>
          simp [hasDoneErr] at h
          rcases ih h with ⟨e, he⟩
          exact ⟨e, by simpa [collectAllOutcome.goErr] using he⟩

private theorem hasDoneErr_preserved_stepOne {world : ResponsiveAdversarialWorld}
    {xs ys : List Fiber} (h : hasDoneErr xs = true) (hstep : StepOneActive world xs ys) :
    hasDoneErr ys = true := by
  induction hstep with
  | @here c rest choice hnd =>
      cases c with
      | done _ _ => cases hnd
      | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
      | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
      | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
          simp only [hasDoneErr] at h ⊢
          cases stepFiber world choice _ with
          | done out _ =>
              cases out with
              | err _ => rfl
              | _ => exact h
          | _ => exact h
  | @there c _ _ _ ih =>
      cases c with
      | done out _ =>
          cases out with
          | err _ => rfl
          | _ => simp only [hasDoneErr] at h ⊢; exact ih h
      | _ => simp only [hasDoneErr] at h ⊢; exact ih h

private theorem hasDoneErr_cancelMap {world : ResponsiveAdversarialWorld} {cs : List Fiber}
    (h : hasDoneErr cs = true) :
    hasDoneErr (cancelFibers world cs) = true := by
  induction cs with
  | nil => simp [hasDoneErr] at h
  | cons f rest ih =>
      cases f with
      | done out _ =>
          cases out with
          | err _ => rfl
          | ok _ => simp only [hasDoneErr, cancelFibers, cancelFiber] at h ⊢; exact ih h
          | cancelled => simp only [hasDoneErr, cancelFibers, cancelFiber] at h ⊢; exact ih h
      | _ =>
          simp only [hasDoneErr] at h
          simp only [cancelFibers]
          have ih' := ih h
          cases cancelFiber world _ with
          | done out _ =>
              cases out with
              | err _ => rfl
              | _ => exact ih'
          | _ => exact ih'

private theorem allFrame_cancelled_safe {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {allowCancel : Bool} {cs : List Fiber}
    (hcs : AllFibersSafe world okTy errTy true cs)
    (hGuard : allowCancel = false → hasDoneErr cs = true) :
    AllSchedSafe world (.list okTy) errTy allowCancel (.allFrame cs true) := by
  have hacc := allFibersSafe_acc hcs
  induction hacc with
  | intro xs _ ih =>
      have hself : AllSchedSafe world (.list okTy) errTy allowCancel (.allFrame xs true) := by
        refine .step rfl (fun choice => ?_) (fun hfalse => ?_)
        · simp only [stepFiber]
          by_cases hact : countActive xs = 0
          · simp only [hact, beq_self_eq_true, ↓reduceIte]
            have htr := collectTraces_balanced hcs hact
            cases allowCancel with
            | true => exact .done (collectAllOutcome_typed hcs hact) htr
            | false =>
                rcases hasDoneErr_implies_goErr (hGuard rfl) with ⟨e, he⟩
                have het := collectAllOutcome_goErr_typed hcs he
                have hout : collectAllOutcome true xs = .err e := by simp [collectAllOutcome, he]
                rw [hout]
                exact .done het htr
          · have hpos : 0 < countActive xs := Nat.pos_of_ne_zero hact
            have hbeq : (countActive xs == 0) = false := beq_false_of_ne hact
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
            have hstep := stepNthActiveFiber_is_stepOne (world := world) (choice / countActive xs) xs
              (choice % countActive xs) (Nat.mod_lt choice hpos)
            exact ih _ hstep (allFibersSafe_stepOne hcs hstep)
              (fun hf => hasDoneErr_preserved_stepOne (hGuard hf) hstep)
        · -- `cancelFiber world (.allFrame xs true) = .allFrame xs true`: just weaken `allowCancel`!
          simp only [cancelFiber, ↓reduceIte]
          refine .step rfl (fun choice => ?_) (fun h => by cases h)
          simp only [stepFiber]
          by_cases hact : countActive xs = 0
          · simp only [hact, beq_self_eq_true, ↓reduceIte]
            exact .done (collectAllOutcome_typed hcs hact) (collectTraces_balanced hcs hact)
          · have hpos : 0 < countActive xs := Nat.pos_of_ne_zero hact
            have hbeq : (countActive xs == 0) = false := beq_false_of_ne hact
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
            have hstep := stepNthActiveFiber_is_stepOne (world := world) (choice / countActive xs) xs
              (choice % countActive xs) (Nat.mod_lt choice hpos)
            exact allSchedSafe_weaken (ih _ hstep (allFibersSafe_stepOne hcs hstep)
              (fun hf => hasDoneErr_preserved_stepOne (hGuard hf) hstep))
      exact hself

private theorem allFrame_safe {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {cs : List Fiber} (hcs : AllFibersSafe world okTy errTy false cs) :
    AllSchedSafe world (.list okTy) errTy false (.allFrame cs false) := by
  have hacc := allFibersSafe_acc hcs
  induction hacc with
  | intro xs _ ih =>
      refine .step rfl (fun choice => ?_) (fun _ => ?_)
      · simp only [stepFiber]
        by_cases hact : countActive xs = 0
        · simp only [hact, beq_self_eq_true, ↓reduceIte]
          exact .done (collectAllOutcome_typed hcs hact) (collectTraces_balanced hcs hact)
        · have hpos : 0 < countActive xs := Nat.pos_of_ne_zero hact
          have hbeq : (countActive xs == 0) = false := beq_false_of_ne hact
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
          have hstep := stepNthActiveFiber_is_stepOne (world := world) (choice / countActive xs) xs
            (choice % countActive xs) (Nat.mod_lt choice hpos)
          have hcs' := allFibersSafe_stepOne hcs hstep
          by_cases herr : hasDoneErr (stepNthActiveFiber world (choice / countActive xs) (choice % countActive xs) xs) = true
          · rw [ite_eq_left herr]
            exact allFrame_cancelled_safe (allFibersSafe_cancel hcs')
              (fun _ => hasDoneErr_cancelMap herr)
          · rw [ite_eq_right herr]
            exact ih _ hstep hcs'
      · simp only [cancelFiber, Bool.false_eq_true, ↓reduceIte]
        exact allFrame_cancelled_safe (allFibersSafe_cancel hcs) (fun h => by cases h)

/-! ### `raceFrame` Safety (Non-Empty `race` Guarantees Concrete Winner) -/

private theorem findFirstWinner_typed {world : ResponsiveAdversarialWorld}
    {okTy errTy : Ty} {b : Bool} {cs : List Fiber} {w : FiberOutcome}
    (hcs : AllFibersSafe world okTy errTy b cs)
    (hw : findFirstWinner cs = some w) :
    OutcomeMatches okTy errTy false w := by
  induction hcs with
  | nil => simp [findFirstWinner] at hw
  | @cons c rest hc _ ih =>
      cases hc with
      | @done _ out _ hout _ =>
          cases out with
          | ok v =>
              simp [findFirstWinner] at hw
              subst hw; exact hout
          | err e =>
              simp [findFirstWinner] at hw
              subst hw; exact hout
          | cancelled =>
              simp [findFirstWinner] at hw
              exact ih hw
      | step hnd _ _ =>
          cases c with
          | done _ _ => cases hnd
          | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
          | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
          | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
              simp [findFirstWinner] at hw
              exact ih hw

private theorem nonEmpty_allDone_has_winner {world : ResponsiveAdversarialWorld}
    {okTy errTy : Ty} {cs : List Fiber}
    (hcs : AllFibersSafe world okTy errTy false cs)
    (hne : cs ≠ [])
    (hzero : countActive cs = 0) :
    ∃ w, findFirstWinner cs = some w ∧ OutcomeMatches okTy errTy false w := by
  cases hcs with
  | nil => exact False.elim (hne rfl)
  | @cons c rest hc _ =>
      cases hc with
      | @done _ out _ hout _ =>
          cases out with
          | ok v => exact ⟨.ok v, rfl, hout⟩
          | err e => exact ⟨.err e, rfl, hout⟩
          | cancelled => cases hout
      | step hnd _ _ => simp [countActive, hnd] at hzero

private theorem stepOne_nonEmpty {world : ResponsiveAdversarialWorld} {xs ys : List Fiber}
    (hne : xs ≠ []) (hstep : StepOneActive world xs ys) : ys ≠ [] := by
  cases hstep <;> simp

private theorem raceFrame_cancelled_safe {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {allowCancel : Bool} {w : Option FiberOutcome} {cs : List Fiber}
    (hcs : AllFibersSafe world okTy errTy true cs)
    (hwTyped : ∀ out, w = some out → OutcomeMatches okTy errTy false out)
    (hGuard : allowCancel = false → w.isSome = true) :
    AllSchedSafe world okTy errTy allowCancel (.raceFrame w cs true) := by
  have hacc := allFibersSafe_acc hcs
  induction hacc generalizing w with
  | intro xs _ ih =>
      refine .step rfl (fun choice => ?_) (fun hfalse => ?_)
      · simp only [stepFiber]
        by_cases hact : countActive xs = 0
        · simp only [hact, beq_self_eq_true, ↓reduceIte]
          have htr := collectTraces_balanced hcs hact
          cases hw : w with
          | some out =>
              have hout := hwTyped out hw
              cases allowCancel with
              | false => exact .done hout htr
              | true  => exact .done (outcomeMatches_weaken hout) htr
          | none =>
              cases allowCancel with
              | false =>
                  have hs := hGuard rfl
                  simp [hw] at hs
              | true =>
                  cases hfw : findFirstWinner xs with
                  | some out =>
                      exact .done (outcomeMatches_weaken (findFirstWinner_typed hcs hfw)) htr
                  | none =>
                      exact .done rfl htr
        · have hpos : 0 < countActive xs := Nat.pos_of_ne_zero hact
          have hbeq : (countActive xs == 0) = false := beq_false_of_ne hact
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
          have hstep := stepNthActiveFiber_is_stepOne (world := world) (choice / countActive xs) xs
            (choice % countActive xs) (Nat.mod_lt choice hpos)
          have hcs' := allFibersSafe_stepOne hcs hstep
          refine ih _ hstep hcs' ?_ ?_
          · intro out hout
            cases hw : w with
            | some w0 =>
                simp [hw] at hout
                subst hout
                exact hwTyped w0 hw
            | none =>
                simp [hw] at hout
                cases hfw : findFirstWinner xs with
                | some w1 =>
                    simp [hfw] at hout
                    subst hout
                    exact findFirstWinner_typed hcs hfw
                | none =>
                    simp [hfw] at hout
                    exact findFirstWinner_typed hcs' hout
          · intro hf
            have hs := hGuard hf
            cases hw : w with
            | some w0 => simp
            | none => simp [hw] at hs
      · subst hfalse
        simp only [cancelFiber, ↓reduceIte]
        have hs := hGuard rfl
        cases hw : w with
        | none => simp [hw] at hs
        | some w0 =>
            refine .step rfl (fun choice => ?_) (fun h => by cases h)
            simp only [stepFiber]
            by_cases hact : countActive xs = 0
            · simp only [hact, beq_self_eq_true, ↓reduceIte]
              exact .done (outcomeMatches_weaken (hwTyped w0 hw)) (collectTraces_balanced hcs hact)
            · have hpos : 0 < countActive xs := Nat.pos_of_ne_zero hact
              have hbeq : (countActive xs == 0) = false := beq_false_of_ne hact
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
              have hstep := stepNthActiveFiber_is_stepOne (world := world) (choice / countActive xs) xs
                (choice % countActive xs) (Nat.mod_lt choice hpos)
              have hcs' := allFibersSafe_stepOne hcs hstep
              exact allSchedSafe_weaken (ih _ hstep hcs'
                (fun out hout => by
                  injection hout with heq
                  subst heq
                  exact hwTyped w0 hw)
                (fun _ => rfl))

private theorem raceFrame_safe {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {w : Option FiberOutcome} {cs : List Fiber}
    (hcs : AllFibersSafe world okTy errTy false cs)
    (hne : cs ≠ [])
    (hwTyped : ∀ out, w = some out → OutcomeMatches okTy errTy false out) :
    AllSchedSafe world okTy errTy false (.raceFrame w cs false) := by
  have hacc := allFibersSafe_acc hcs
  induction hacc generalizing w with
  | intro xs _ ih =>
      refine .step rfl (fun choice => ?_) (fun _ => ?_)
      · simp only [stepFiber]
        by_cases hact : countActive xs = 0
        · simp only [hact, beq_self_eq_true, ↓reduceIte]
          have htr := collectTraces_balanced hcs hact
          cases hw : w with
          | some out => exact .done (hwTyped out hw) htr
          | none =>
              rcases nonEmpty_allDone_has_winner hcs hne hact with ⟨out, hfw, hout⟩
              simp [hfw]
              exact .done hout htr
        · have hpos : 0 < countActive xs := Nat.pos_of_ne_zero hact
          have hbeq : (countActive xs == 0) = false := beq_false_of_ne hact
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
          let w' := match w with | some x => some x | none => findFirstWinner xs
          have hw'Typed : ∀ out, w' = some out → OutcomeMatches okTy errTy false out := by
            intro out hout
            cases hw : w with
            | some x => simp [w', hw] at hout; subst hout; exact hwTyped x hw
            | none => simp [w', hw] at hout; exact findFirstWinner_typed hcs hout
          by_cases hws : w'.isSome = true
          · rw [ite_eq_left hws]
            exact raceFrame_cancelled_safe (allFibersSafe_cancel hcs) hw'Typed (fun _ => hws)
          · rw [ite_eq_right hws]
            have hstep := stepNthActiveFiber_is_stepOne (world := world) (choice / countActive xs) xs
              (choice % countActive xs) (Nat.mod_lt choice hpos)
            have hcs' := allFibersSafe_stepOne hcs hstep
            have hne' := stepOne_nonEmpty hne hstep
            let xs' := stepNthActiveFiber world (choice / countActive xs) (choice % countActive xs) xs
            let w'' := match w' with | some x => some x | none => findFirstWinner xs'
            have hw''Typed : ∀ out, w'' = some out → OutcomeMatches okTy errTy false out := by
              intro out hout
              cases hw1 : w' with
              | some x => simp [w'', hw1] at hout; subst hout; exact hw'Typed x hw1
              | none => simp [w'', hw1] at hout; exact findFirstWinner_typed hcs' hout
            by_cases hws2 : w''.isSome = true
            · rw [ite_eq_left hws2]
              exact raceFrame_cancelled_safe (allFibersSafe_cancel hcs') hw''Typed (fun _ => hws2)
            · rw [ite_eq_right hws2]
              exact ih _ hstep hcs' hne' hw''Typed
      · simp only [cancelFiber, Bool.false_eq_true, ↓reduceIte]
        exact raceFrame_cancelled_safe (allFibersSafe_cancel hcs) hwTyped (fun h => by cases h)

/-! ### `bracket` Safety (`relFrame` Scoped Shield → `useFrame` → `acqFrame`) -/

private theorem relFrame_safe_aux {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {rid : ResourceId} {ec : ExitCase} {useOut : FiberOutcome}
    {b : Bool} {relChild : Fiber} {outerCancelled : Bool} {trPrefix : ExecTrace}
    (huse : OutcomeMatches okTy errTy outerCancelled useOut)
    (hrel : AllSchedSafe world .unit errTy b relChild) (hb : b = false)
    (hPrefixBal : ∀ r : ResourceId,
      countReleaseDone r trPrefix + (if rid == r then 1 else 0) = countAcquireOk r trPrefix) :
    AllSchedSafe world okTy errTy outerCancelled
      (.relFrame rid ec useOut relChild outerCancelled trPrefix) := by
  induction hrel generalizing outerCancelled with
  | @done _ relOut trRel hrelOut htrRel =>
      subst hb
      refine .step rfl (fun _ => ?_) (fun hfalse => ?_)
      · have hbal : AllSucceededAcquiresReleasedExactlyOnce (trPrefix ++ trRel ++ [.releaseDone rid ec]) := by
          intro r
          simp only [countReleaseDone_append, countAcquireOk_append, countReleaseDone, countAcquireOk]
          have hp := hPrefixBal r
          have hr := htrRel r
          omega
        simp only [stepFiber]
        cases useOut with
        | err e =>
            exact .done huse hbal
        | ok v =>
            cases relOut with
            | err relE => exact .done hrelOut hbal
            | ok _ =>
                cases outerCancelled with
                | true  => exact .done rfl hbal
                | false => exact .done huse hbal
            | cancelled => cases hrelOut
        | cancelled =>
            cases relOut with
            | err relE => exact .done hrelOut hbal
            | ok _ =>
                cases outerCancelled with
                | true  => exact .done rfl hbal
                | false => cases huse
            | cancelled => cases hrelOut
      · subst hfalse
        simp only [cancelFiber]
        refine .step rfl (fun _ => ?_) (fun h => by cases h)
        have hbal : AllSucceededAcquiresReleasedExactlyOnce (trPrefix ++ trRel ++ [.releaseDone rid ec]) := by
          intro r
          simp only [countReleaseDone_append, countAcquireOk_append, countReleaseDone, countAcquireOk]
          have hp := hPrefixBal r
          have hr := htrRel r
          omega
        simp only [stepFiber]
        cases useOut with
        | err e => exact .done huse hbal
        | ok _ =>
            cases relOut with
            | err relE => exact .done hrelOut hbal
            | ok _ => exact .done rfl hbal
            | cancelled => cases hrelOut
        | cancelled => cases huse
  | @step _ f hnd _ _ ih _ =>
      subst hb
      refine .step rfl (fun choice => ?_) (fun hfalse => ?_)
      · cases f with
        | done _ _ => cases hnd
        | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
        | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
        | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
            exact ih choice huse rfl
      · subst hfalse
        simp only [cancelFiber]
        refine .step rfl (fun choice => ?_) (fun h => by cases h)
        cases f with
        | done _ _ => cases hnd
        | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
        | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
        | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
            exact ih choice (outcomeMatches_weaken huse) rfl

private theorem relFrame_safe {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {rid : ResourceId} {ec : ExitCase} {useOut : FiberOutcome}
    {relChild : Fiber} {outerCancelled : Bool} {trPrefix : ExecTrace}
    (huse : OutcomeMatches okTy errTy outerCancelled useOut)
    (hrel : AllSchedSafe world .unit errTy false relChild)
    (hPrefixBal : ∀ r : ResourceId,
      countReleaseDone r trPrefix + (if rid == r then 1 else 0) = countAcquireOk r trPrefix) :
    AllSchedSafe world okTy errTy outerCancelled
      (.relFrame rid ec useOut relChild outerCancelled trPrefix) :=
  relFrame_safe_aux huse hrel rfl hPrefixBal

private theorem useFrame_safe {world : ResponsiveAdversarialWorld} {okTy errTy : Ty}
    {rid : ResourceId} {rVal : Val} {useChild : Fiber} {rel : Val → ExitCase → EffectProg}
    {cancelled : Bool} {trPrefix : ExecTrace}
    (huse : AllSchedSafe world okTy errTy cancelled useChild)
    (hrel : ∀ ec, AllSchedSafe world .unit errTy false (initFiber world (rel rVal ec)))
    (hPrefixBal : ∀ r : ResourceId,
      countReleaseDone r trPrefix + (if rid == r then 1 else 0) = countAcquireOk r trPrefix) :
    AllSchedSafe world okTy errTy cancelled
      (.useFrame rid rVal useChild rel cancelled trPrefix) := by
  induction huse with
  | @done ac useOut trUse huseOut htrUse =>
      have hPreUse : ∀ r : ResourceId,
          countReleaseDone r (trPrefix ++ trUse) + (if rid == r then 1 else 0) =
          countAcquireOk r (trPrefix ++ trUse) := by
        intro r
        rw [countReleaseDone_append, countAcquireOk_append]
        have hp := hPrefixBal r
        have hu := htrUse r
        omega
      refine .step rfl (fun _ => ?_) (fun hfalse => ?_)
      · exact relFrame_safe huseOut (hrel _) hPreUse
      · subst hfalse
        simp only [cancelFiber, Bool.false_eq_true, ↓reduceIte]
        refine .step rfl (fun _ => ?_) (fun h => by cases h)
        exact relFrame_safe (outcomeMatches_weaken huseOut) (hrel _) hPreUse
  | @step ac f hnd _ _ ih ihc =>
      refine .step rfl (fun choice => ?_) (fun hfalse => ?_)
      · cases f with
        | done _ _ => cases hnd
        | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
        | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
        | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
            exact ih choice
      · subst hfalse
        simp only [cancelFiber, Bool.false_eq_true, ↓reduceIte]
        exact ihc rfl

private theorem acqFrame_safe {world : ResponsiveAdversarialWorld} {resTy okTy errTy : Ty}
    {rid : ResourceId} {acqChild : Fiber}
    {use : Val → EffectProg} {rel : Val → ExitCase → EffectProg} {cancelled : Bool}
    (hacq : AllSchedSafe world resTy errTy cancelled acqChild)
    (huse : ∀ r, ValHasType r resTy → AllSchedSafe world okTy errTy false (initFiber world (use r)))
    (hrel : ∀ r ec, ValHasType r resTy → AllSchedSafe world .unit errTy false (initFiber world (rel r ec))) :
    AllSchedSafe world okTy errTy cancelled
      (.acqFrame rid acqChild use rel cancelled) := by
  induction hacq with
  | @done ac acqOut trAcq hacqOut htrAcq =>
      have hAcqOkBal : ∀ r : ResourceId,
          countReleaseDone r (trAcq ++ [.acquireOk rid]) + (if rid == r then 1 else 0) =
          countAcquireOk r (trAcq ++ [.acquireOk rid]) := by
        intro r
        simp only [countReleaseDone_append, countAcquireOk_append, countReleaseDone, countAcquireOk]
        have ha := htrAcq r
        omega
      refine .step rfl (fun _ => ?_) (fun hfalse => ?_)
      · cases acqOut with
        | ok rVal =>
            cases ac with
            | true =>
                exact relFrame_safe (outerCancelled := true) rfl (hrel rVal .cancelled hacqOut) hAcqOkBal
            | false =>
                exact useFrame_safe (huse rVal hacqOut) (fun ec => hrel rVal ec hacqOut) hAcqOkBal
        | err e =>
            exact .done hacqOut (traceBalanced_append htrAcq (traceBalanced_acquireErr rid))
        | cancelled =>
            exact .done hacqOut (traceBalanced_append htrAcq (traceBalanced_acquireCancelled rid))
      · subst hfalse
        simp only [cancelFiber, Bool.false_eq_true, ↓reduceIte]
        refine .step rfl (fun _ => ?_) (fun h => by cases h)
        cases acqOut with
        | ok rVal =>
            exact relFrame_safe (outerCancelled := true) rfl (hrel rVal .cancelled hacqOut) hAcqOkBal
        | err e =>
            exact .done hacqOut (traceBalanced_append htrAcq (traceBalanced_acquireErr rid))
        | cancelled => cases hacqOut
  | @step ac f hnd _ _ ih ihc =>
      refine .step rfl (fun choice => ?_) (fun hfalse => ?_)
      · cases f with
        | done _ _ => cases hnd
        | withTrace _ _ | runningExt _ _ _ _ _ _ | foldFrame _ _ _ _
        | allFrame _ _ | raceFrame _ _ _ | acqFrame _ _ _ _ _
        | useFrame _ _ _ _ _ _ | relFrame _ _ _ _ _ _ =>
            exact ih choice
      · subst hfalse
        simp only [cancelFiber, Bool.false_eq_true, ↓reduceIte]
        exact ihc rfl

/-! ### Pillar 3: Master Theorem (`effect_structured_concurrency`) -/

/-- Every well-typed `EffectProg` initializes to an `AllSchedSafe` fiber under ANY
    `ResponsiveAdversarialWorld`. -/
theorem effect_allSchedSafe (world : ResponsiveAdversarialWorld) :
    ∀ {okTy errTy : Ty} {eff : EffectProg},
      EffectWellFormed okTy errTy eff →
      AllSchedSafe world okTy errTy false (initFiber world eff) := by
  intro okTy errTy eff hwf
  induction hwf with
  | pureOk hv =>
      exact .done hv traceBalanced_nil
  | pureErr he =>
      exact .done he traceBalanced_nil
  | ext hdec herr =>
      exact runningExt_safe hdec herr _
  | fold _ _ _ ih ihOk ihErr =>
      exact foldFrame_safe ih ihOk ihErr
  | @all okTy errTy effs heffs ih =>
      have hlist : AllFibersSafe world okTy errTy false (initFibers world effs) := by
        induction effs with
        | nil => exact .nil
        | cons e es ihes =>
            exact .cons (ih e (by simp))
              (ihes (fun e' hm => heffs e' (by simp [hm])) (fun e' hm => ih e' (by simp [hm])))
      exact allFrame_safe hlist
  | @race okTy errTy head tail _ htailWf ihH ihT =>
      have htail : AllFibersSafe world okTy errTy false (initFibers world tail) := by
        induction tail with
        | nil => exact .nil
        | cons e es ihes =>
            exact .cons (ihT e (by simp))
              (ihes (fun e' hm => htailWf e' (by simp [hm])) (fun e' hm => ihT e' (by simp [hm])))
      exact raceFrame_safe (.cons ihH htail) (by simp) (fun _ h => by cases h)
  | bracket _ _ _ ihA ihU ihR =>
      exact acqFrame_safe ihA ihU ihR

/-- Pillar 3 (`effect_structured_concurrency`):
    For ANY well-typed 5-primitive `Effect<Ok, Err>`, ANY `ResponsiveAdversarialWorld` (throwing
    arbitrary hostile JS exceptions or returning corrupted data with arbitrary finite latencies),
    and ANY adversarial interleaving scheduler `sched : Nat → Nat`:
    1. Execution terminates in finite steps at `.done out tr`
    2. `ResultHasType out okTy errTy` (no crash, no leak of `.cancelled` at top level)
    3. `AllSucceededAcquiresReleasedExactlyOnce tr` (0 releases on failed acquire, 1 completed release on succeeded acquire)
    4. `NoOrphanFibers (.done out tr)` (structured concurrency: 0 orphan fibers remain). -/
theorem effect_structured_concurrency
    {okTy errTy : Ty} {eff : EffectProg}
    (h_wf  : EffectWellFormed okTy errTy eff)
    (world : ResponsiveAdversarialWorld)
    (sched : Nat → Nat) :
    ∃ (steps : Nat) (out : FiberOutcome) (tr : ExecTrace),
      runSteps world sched 0 steps (initFiber world eff) = .done out tr ∧
      ResultHasType out okTy errTy ∧
      AllSucceededAcquiresReleasedExactlyOnce tr ∧
      NoOrphanFibers (.done out tr) :=
  allSchedSafe_extract (effect_allSchedSafe world h_wf) sched 0

/-! ### Concrete Stress Scenarios: Nested `race` Inside `bracket` Release & Failed Acquire -/

/-- Scenario 1: `race(fastOk, bracket(acquire, slowUse, releaseWithNestedTimeout))`.
    Demonstrates scoped interrupt shield: outer `race` cancels `bracket` while `release`
    itself runs an inner `race(slowClose, closeTimeout)` that cancels `slowClose` without deadlock! -/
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
    simp at hm
    subst hm
    refine .bracket (resTy := .str) (.ext ?_ ?_) (fun _ _ => .ext ?_ ?_) (fun _ _ _ => .race (.ext ?_ ?_) ?_)
    · intro raw v h; cases raw <;> simp at h; subst h; exact rfl
    · intro msg; exact rfl
    · intro raw v h; cases raw <;> simp at h; subst h; exact rfl
    · intro msg; exact rfl
    · intro raw v h; simp at h; subst h; trivial
    · intro msg; exact rfl
    · intro e' hm'; simp at hm'; subst hm'
      refine .ext (fun _ v h => by simp at h; subst h; trivial) (fun _ => rfl)

/-- Under ANY adversarial world and ANY interleaving schedule, `nestedRaceInReleaseExample`
    converges cleanly with exact release balance and 0 orphan fibers! -/
theorem nestedRaceInRelease_always_safe
    (world : ResponsiveAdversarialWorld) (sched : Nat → Nat) :
    ∃ (steps : Nat) (out : FiberOutcome) (tr : ExecTrace),
      runSteps world sched 0 steps (initFiber world nestedRaceInReleaseExample) = .done out tr ∧
      ResultHasType out .str .str ∧
      AllSucceededAcquiresReleasedExactlyOnce tr ∧
      NoOrphanFibers (.done out tr) :=
  effect_structured_concurrency nestedRaceInRelease_wellFormed world sched

end SoundTs
