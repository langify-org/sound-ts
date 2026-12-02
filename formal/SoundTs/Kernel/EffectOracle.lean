import SoundTs.Effect
import SoundTs.Kernel.CoreAst

/-!
# SoundTs.Kernel.EffectOracle

Differential-testing oracle exposing Phase 1's formally verified 5-primitive `Effect`
small-step state machine (`SoundTs.runSteps`, proved by `effect_structured_concurrency`)
over JSON IPC.

The Node.js/V8 runtime test suite sends concrete 5-primitive `Effect` programs, adversarial
external worlds, and interleaving schedules to `sound-ts-kernel effectOracle` and compares
V8's runtime behavior against Lean's proved state machine.
-/

namespace SoundTs.Kernel

-- Convert `EffectProgIR` to Phase 1's `SoundTs.EffectProg` (at `okTy = .str`, `errTy = .str`).
-- Using `mutual` structural recursion ensures definitional unfolding in `toEffectProg_wellFormed`.
mutual
  def EffectProgIR.toEffectProg : EffectProgIR → SoundTs.EffectProg
    | .pureOk s  => .pure (.ok (.str s))
    | .pureErr e => .pure (.err (.str e))
    | .ext extId arg =>
        .ext extId (.str arg)
          (fun raw => match raw with | .str s => some (.str s) | _ => none)
          (fun msg => .str msg)
    | .fold eff okPfx errPfx =>
        .fold eff.toEffectProg
          (fun v => match v with
            | .str s => .pure (.ok (.str (okPfx ++ s)))
            | _      => .pure (.ok (.str okPfx)))
          (fun e => match e with
            | .str s => .pure (.err (.str (errPfx ++ s)))
            | _      => .pure (.err (.str errPfx)))
    | .all effs =>
        .fold (.all (EffectProgIR.listToEffectProg effs))
          (fun v => match v with
            | .list vs =>
                let strs := vs.map fun x => match x with | .str s => s | _ => "?"
                .pure (.ok (.str (String.intercalate "," strs)))
            | _ => .pure (.ok (.str "")))
          (fun e => .pure (.err e))
    | .race head tail =>
        .race head.toEffectProg (EffectProgIR.listToEffectProg tail)
    | .bracket rid acq use rel =>
        .bracket rid acq.toEffectProg
          (fun _ => use.toEffectProg)
          (fun _ _ => .fold rel.toEffectProg
            (fun _ => .pure (.ok .unit))
            (fun e => .pure (.err e)))

  def EffectProgIR.listToEffectProg : List EffectProgIR → List SoundTs.EffectProg
    | [] => []
    | x :: xs => x.toEffectProg :: EffectProgIR.listToEffectProg xs
end

-- Every `EffectProgIR` compiles to a well-formed `SoundTs.EffectProg` at `(.str, .str)`,
-- so Pillar 3 (`effect_structured_concurrency`) applies unconditionally!
mutual
  theorem EffectProgIR.toEffectProg_wellFormed :
      ∀ p : EffectProgIR, SoundTs.EffectWellFormed .str .str p.toEffectProg
    | .pureOk _ => .pureOk rfl
    | .pureErr _ => .pureErr rfl
    | .ext _ _ =>
        .ext (fun raw v h => by cases raw <;> simp at h; subst h; rfl) (fun _ => rfl)
    | .fold eff _ _ =>
        .fold eff.toEffectProg_wellFormed
          (fun v _ => by cases v <;> exact .pureOk rfl)
          (fun e _ => by cases e <;> exact .pureErr rfl)
    | .all effs =>
        .fold (.all (EffectProgIR.listToEffectProg_wellFormed effs))
          (fun v _ => by cases v <;> exact .pureOk rfl)
          (fun _ he => .pureErr he)
    | .race head tail =>
        .race head.toEffectProg_wellFormed (EffectProgIR.listToEffectProg_wellFormed tail)
    | .bracket _ acq use rel =>
        .bracket acq.toEffectProg_wellFormed
          (fun _ _ => use.toEffectProg_wellFormed)
          (fun _ _ _ => .fold rel.toEffectProg_wellFormed
            (fun _ _ => .pureOk trivial)
            (fun _ he => .pureErr he))

  theorem EffectProgIR.listToEffectProg_wellFormed :
      ∀ ps : List EffectProgIR,
        ∀ e ∈ EffectProgIR.listToEffectProg ps, SoundTs.EffectWellFormed .str .str e
    | [], _, h => by cases h
    | p :: ps, e, h => by
        simp only [EffectProgIR.listToEffectProg, List.mem_cons] at h
        rcases h with rfl | hrest
        · exact p.toEffectProg_wellFormed
        · exact EffectProgIR.listToEffectProg_wellFormed ps e hrest
end

-- Collect all resource IDs declared inside an `EffectProgIR`.
mutual
  def EffectProgIR.resourceIds : EffectProgIR → List Nat
    | .pureOk _ | .pureErr _ | .ext _ _ => []
    | .fold eff _ _ => eff.resourceIds
    | .all effs => (EffectProgIR.listResourceIds effs).eraseDups
    | .race head tail => (head.resourceIds ++ EffectProgIR.listResourceIds tail).eraseDups
    | .bracket rid acq use rel =>
        (rid :: acq.resourceIds ++ use.resourceIds ++ rel.resourceIds).eraseDups

  def EffectProgIR.listResourceIds : List EffectProgIR → List Nat
    | [] => []
    | x :: xs => x.resourceIds ++ EffectProgIR.listResourceIds xs
end

/-- Build a `SoundTs.ResponsiveAdversarialWorld` from JSON world entries. -/
def buildWorld (entries : List ExtWorldEntryIR) : SoundTs.ResponsiveAdversarialWorld :=
  let find (id : String) : Option ExtWorldEntryIR := entries.find? (fun e => e.extId == id)
  { normalLatency := fun id _ => match find id with | some e => e.normalLatency | none => 1
    abortLatency  := fun id _ => match find id with | some e => e.abortLatency  | none => 1
    outcome       := fun id _ =>
      match find id with
      | some e => if e.throwsError then .hostileThrow e.payload else .rawReturn (.str e.payload)
      | none   => .rawReturn (.str "ok")
    abortMessage  := fun id _ => match find id with | some e => e.abortMessage | none => "aborted" }

/-- Run Phase 1's proved `SoundTs.runSteps` on an `EffectOracleReqIR`. -/
def runEffectOracle (req : EffectOracleReqIR) : EffectOracleResIR :=
  let world := buildWorld req.world
  let prog := req.prog.toEffectProg
  let sched : Nat → Nat := fun t =>
    if req.schedule.isEmpty then 0
    else req.schedule[t % req.schedule.length]?.getD 0
  let finalFiber := SoundTs.runSteps world sched 0 req.maxSteps (SoundTs.initFiber world prog)
  let rids := req.prog.resourceIds
  match finalFiber with
  | .done out tr =>
      let (kind, valStr) := match out with
        | .ok (.str s)  => ("ok", s)
        | .ok _         => ("ok", "<val>")
        | .err (.str s) => ("err", s)
        | .err _        => ("err", "<err>")
        | .cancelled    => ("cancelled", "")
      let acqCounts := rids.map fun r => (r, SoundTs.countAcquireOk r tr)
      let relCounts := rids.map fun r => (r, SoundTs.countReleaseDone r tr)
      let balanced := rids.all fun r => SoundTs.countReleaseDone r tr == SoundTs.countAcquireOk r tr
      { converged := true
        outcomeKind := kind
        outcomeValue := valStr
        acquireCount := acqCounts
        releaseCount := relCounts
        balanced := balanced
        traceLength := tr.length }
  | _ =>
      { converged := false
        outcomeKind := "running"
        outcomeValue := ""
        acquireCount := []
        releaseCount := []
        balanced := false
        traceLength := 0 }

end SoundTs.Kernel
