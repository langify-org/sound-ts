import Std.Data.HashSet
import Std.Data.HashMap
import SoundTs.Model.Cert
import SoundTs.Verify.Discharge
import SoundTs.Verify.Frame
import SoundTs.Verify.Witness
import SoundTs.Cli.Pbt

/-!
  SoundTs/Cli/Check.lean
  ======================
  Layer 3 project contract verification driver & per-claim DAG grading ledger:
  directly invokes Layer 2's O(n) `Verify.Frame.runFrameProject` (proved equal to `frameTool`),
  falls back to `Cli.Pbt` strictly on `.residual` obligations, and computes per-claim grades.
-/

namespace SoundTs

open Residual

/-! ## 6. Per-Obligation Pipeline & DAG Graded Evidence Propagation -/

private def runConcretePhase {tys : List DataTy}
    (evalReach : SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → Bool)
    (checkWitness : SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → Bool)
    (paramNames : List String)
    (sampleCap : Nat)
    (trials valid : Nat)
    (seen : Std.HashSet String)
    (samplesRev : List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy))) :
    List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy)) →
    Except (Nat × Nat × String)
      (Nat × Nat × Std.HashSet String × List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy)))
  | [] => .ok (trials, valid, seen, samplesRev)
  | γ :: rest =>
      let trials' := trials + 1
      if !evalReach γ then
        runConcretePhase evalReach checkWitness paramNames sampleCap trials' valid seen samplesRev rest
      else
        let key := paramEnvKey tys γ
        let isNew := !seen.contains key
        let seen' := if isNew then seen.insert key else seen
        let valid' := if isNew then valid + 1 else valid
        if checkWitness γ then
          .error (trials', valid', prettyParamEnv paramNames tys γ)
        else
          let samplesRev' :=
            if isNew && samplesRev.length < sampleCap then γ :: samplesRev else samplesRev
          runConcretePhase evalReach checkWitness paramNames sampleCap trials' valid' seen' samplesRev' rest

private structure OblMeta where
  kind        : String
  fnName      : String
  calleeMod?  : Option String := none
  calleeName? : Option String := none
  spanLine    : Nat := 0
  spanCol     : Nat := 0

private def runConcreteAndAbstract (p : LinkedProject) (i : Fin p.numMods) (oblIdx : Nat)
    (ometa : OblMeta)
    (paramNames : List String) (paramTys : List DataTy)
    (paramRefs : RefParams p.pol paramTys)
    (calleeDepIdx? : Option (Nat × String))
    (oblPools projectPools : ScrapedPools)
    (evalReach : SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (checkConcrete : SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (checkScoped : SemEnv (fun _ => Unit) (p.dag.impl i).impTys →
      SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (maxRandTrials : Nat := 256) (minValid : Nat := 16) : OblCheckResult :=
  let resolveEnv := p.resolvePredEnv i
  let genPools := buildGenPools oblPools projectPools
  let rng := seedOf (p.dag.impl i).surface.modName ometa.fnName oblIdx
  let (boundaryCands, randCands) :=
    buildRefParamCands resolveEnv genPools 64 maxRandTrials paramRefs rng
  let concreteRes := do
    -- Phase A: up to 16 distinct boundary valid samples (checking all boundary candidates)
    let (t1, v1, seen1, bSamplesRev) ←
      runConcretePhase evalReach checkConcrete paramNames 16 0 0 {} [] boundaryCands
    -- Phase B: at least 16 distinct random valid samples (never starved by boundary candidates)
    let randCap := 32 - bSamplesRev.length
    let (t2, v2, _, rSamplesRev) ←
      runConcretePhase evalReach checkConcrete paramNames randCap t1 v1 seen1 [] randCands
    pure (t2, v2, bSamplesRev.reverse ++ rSamplesRev.reverse)
  match concreteRes with
  | .error (trials, valid, cex) =>
      -- Certified by `Verify.Witness.checkProjectOblWitness` (`¬ ProjectObl.holds`): `[P]`
      { kind := ometa.kind, fnName := ometa.fnName,
        calleeMod := ometa.calleeMod?, calleeName := ometa.calleeName?,
        verdict := .refuted, stratum := .platform,
        trials := trials, valid := valid, counterexample := some cex }
  | .ok (trials, valid, validSamples) =>
      if valid < minValid then
        -- Empirical PBT coverage starvation (< minValid distinct reaching inputs): `[T]` SPARSE
        -- (NOT a proved spec defect — proved unsatisfiability is `FrameOutcome.vacuous` → `VACUOUS [S]`)
        { kind := ometa.kind, fnName := ometa.fnName,
          calleeMod := ometa.calleeMod?, calleeName := ometa.calleeName?,
          verdict := .sparse, stratum := .testing,
          trials := trials, valid := valid }
      else
        -- Abstract Mode (undocumented implementation dependency detector)
        match runAbstractMode p i paramNames paramTys calleeDepIdx? checkScoped (oblPools.append projectPools) validSamples with
        | some (cex, detail) =>
            { kind := ometa.kind, fnName := ometa.fnName,
              calleeMod := ometa.calleeMod?, calleeName := ometa.calleeName?,
              verdict := .abstractFail, stratum := .testing,
              trials := trials, valid := valid,
              counterexample := some cex, abstractDetail := some detail }
        | none =>
            -- Passed Concrete + Abstract PBT → `[T]` TESTED
            { kind := ometa.kind, fnName := ometa.fnName,
              calleeMod := ometa.calleeMod?, calleeName := ometa.calleeName?,
              verdict := .tested, stratum := .testing,
              trials := trials, valid := valid }

private def quickRefBoundaryEnvs {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
    (pools : GenPools) (perParam maxCombos : Nat) :
    ∀ {ps : List DataTy}, RefParams pol ps →
    List (SemEnv (fun _ => Unit) (ps.map DataTy.toRTy))
  | [], .nil => [()]
  | [d], .cons pRef .nil =>
      let bVals := (validBoundaryOptVals resolveEnv pools (max 16 perParam) d.opt pRef.base pRef.optRefs).filter
        (pRef.validAt resolveEnv)
      (bVals.take maxCombos).map fun v => (v, ())
  | d :: _ :: _, .cons pRef rest =>
      let bVals := (validBoundaryOptVals resolveEnv pools (max 16 perParam) d.opt pRef.base pRef.optRefs).filter
        (pRef.validAt resolveEnv)
      let rs := quickRefBoundaryEnvs resolveEnv pools perParam maxCombos rest
      cartesianCap maxCombos Prod.mk (bVals.take perParam) rs

/-- Fast single-witness search for `ensures` non-vacuity certification — stops at the very first
    concrete reaching candidate. -/
private def findReachWitness {tys : List DataTy} (p : LinkedProject) (i : Fin p.numMods)
    (oblIdx : Nat) (fnName : String) (paramRefs : RefParams p.pol tys)
    (oblPools projectPools : ScrapedPools)
    (evalReach : SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → Bool)
    (maxRandTrials : Nat) :
    Option (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy)) :=
  let resolveEnv := p.resolvePredEnv i
  let genPools := buildGenPools oblPools projectPools
  let rng := seedOf (p.dag.impl i).surface.modName fnName oblIdx
  let perParam := perParamCap tys.length 64
  if !paramRefs.hasRefs then
    let (bCands, rCands) := buildRefParamCands resolveEnv genPools 64 maxRandTrials paramRefs rng
    match bCands.find? evalReach with
    | some w => some w
    | none   => rCands.find? evalReach
  else
    match (quickRefBoundaryEnvs resolveEnv genPools perParam 64 paramRefs).find? evalReach with
    | some w => some w
    | none =>
        let (bCands, rCands) := buildRefParamCands resolveEnv genPools 64 maxRandTrials paramRefs rng
        match bCands.find? evalReach with
        | some w => some w
        | none   => rCands.find? evalReach

/-- Unified Layer-3 outcome finalizer driven strictly by Layer-2 `FrameOutcome p o`:
    ONLY `FrameOutcome.proved` can produce `verdict := .proved, stratum := .platform,
    frameCertified := true`! Stage-2 conditional A–G (`stage2Try`) is structurally locked to
    `TESTED [T]` (`frameCertified := false`), and concrete counterexample witnesses are verified
    by `Verify.Witness.checkProjectOblWitness`. -/
private def finishFrameOutcome (p : LinkedProject) (i : Fin p.numMods) (oblIdx : Nat)
    (ometa : OblMeta) (o : ProjectObl p)
    (paramNames : List String)
    (paramRefs : RefParams p.pol o.paramTys)
    (calleeHint? : Option (Nat × String))
    (outcome : FrameOutcome p o)
    (stage2Try : Unit → Bool)
    (oblPools : Unit → ScrapedPools)
    (projectPools : ScrapedPools)
    (evalReach : SemEnv (fun _ => Unit) (o.paramTys.map DataTy.toRTy) → Bool)
    (checkScoped : SemEnv (fun _ => Unit) (p.dag.impl i).impTys →
      SemEnv (fun _ => Unit) (o.paramTys.map DataTy.toRTy) → Bool)
    (maxRandTrials : Nat := 256) (minValid : Nat := 16) : OblCheckResult :=
  let res : OblCheckResult :=
    match outcome with
    | .proved =>
        { kind := ometa.kind, fnName := ometa.fnName,
          calleeMod := ometa.calleeMod?, calleeName := ometa.calleeName?,
          verdict := .proved, stratum := .platform, frameCertified := true,
          trials := 0, valid := 0 }
    | .refuted w? =>
        let cex := match w? with
          | some w => prettyParamEnv paramNames o.paramTys w
          | none   => "<unresolved callee dependency>"
        { kind := ometa.kind, fnName := ometa.fnName,
          calleeMod := ometa.calleeMod?, calleeName := ometa.calleeName?,
          verdict := .refuted, stratum := .platform, trials := 1, valid := 1,
          counterexample := some cex }
    | .vacuous =>
        { kind := ometa.kind, fnName := ometa.fnName,
          calleeMod := ometa.calleeMod?, calleeName := ometa.calleeName?,
          verdict := .vacuous, stratum := .spec, trials := 0, valid := 0 }
    | .residual =>
        if stage2Try () then
          -- Stage 2 (conditional Assume–Guarantee over upstream `[T]` contracts, NEVER `[E]`/`REFUTED`):
          -- structurally locked to `.tested` / `.testing` / `frameCertified := false`!
          { kind := ometa.kind, fnName := ometa.fnName,
            calleeMod := ometa.calleeMod?, calleeName := ometa.calleeName?,
            verdict := .tested, stratum := .testing, frameCertified := false,
            trials := 0, valid := 0 }
        else
          runConcreteAndAbstract p i oblIdx ometa paramNames o.paramTys paramRefs calleeHint?
            (oblPools ()) projectPools evalReach (checkProjectOblWitness p o) checkScoped
            maxRandTrials minValid
  { res with spanLine := ometa.spanLine, spanCol := ometa.spanCol }

private def finishModObl (p : LinkedProject) (i : Fin p.numMods) (oblIdx : Nat)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (outcome : FrameOutcome p (.ensures i mobl))
    (proposeReach : ReachProposer p)
    (projectPools : ScrapedPools)
    (agTbl? : Option (ProjectSymTable p))
    (maxRandTrials : Nat := 256) (minValid : Nat := 16) : OblCheckResult :=
  let depEnv := p.evalDepEnv i
  let resolveEnv := p.resolvePredEnv i
  let oblPoolsThunk : Unit → ScrapedPools := fun () =>
    ((scrapePath mobl.obl.path).append (scrapeTerm mobl.obl.check)).append
      (scrapeRefParams mobl.paramRefs)
  let evalReach : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy) → Bool :=
    fun γ => mobl.paramRefs.allValidAt resolveEnv γ &&
      (evalPath (ρ := fun _ => Unit) mobl.obl.path
        (appendEnv (mobl.hParamΓ.symm ▸ γ) depEnv)).isSome
  let checkScoped mutDepEnv γ :=
    checkScopedWitness p i mobl (p.resolvePredEnvWithSelf i mutDepEnv) mutDepEnv γ
  let stage2Try : Unit → Bool := fun () =>
    match agTbl? with
    | none => false
    | some agTbl =>
        match arithCertifyEnsuresWithTable p agTbl i mobl (fun () => proposeReach i mobl) with
        | .proved => true
        | _       => false
  finishFrameOutcome p i oblIdx
    { kind := "ensures", fnName := mobl.fnName, spanLine := mobl.spanLine, spanCol := mobl.spanCol }
    (.ensures i mobl) mobl.paramNames mobl.paramRefs none
    outcome stage2Try oblPoolsThunk projectPools evalReach checkScoped maxRandTrials minValid

private def finishCallObl (p : LinkedProject) (i : Fin p.numMods) (oblIdx : Nat)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (outcome : FrameOutcome p (.call i cobl))
    (projectPools : ScrapedPools)
    (agTbl? : Option (ProjectSymTable p))
    (maxRandTrials : Nat := 256) (minValid : Nat := 1) : OblCheckResult :=
  let depEnv := p.evalDepEnv i
  let resolveEnv := p.resolvePredEnv i
  let calleeHint? := cobl.calleeDepIdx?.map (fun idx => (idx, cobl.calleeName))
  let oblPoolsThunk : Unit → ScrapedPools := fun () =>
    (((scrapePath cobl.path).append (scrapeTerm cobl.argsTerm)).append
      (scrapeTerm cobl.calleeReq)).append (scrapeRefParams cobl.paramRefs)
  let evalReach : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy) → Bool :=
    fun γ => cobl.paramRefs.allValidAt resolveEnv γ &&
      (evalPath (ρ := fun _ => Unit) cobl.path (appendEnv γ depEnv)).isSome
  let checkScoped mutDepEnv γ :=
    let mutResolve := p.resolvePredEnvWithSelf i mutDepEnv
    match cobl.calleeDepIdx? with
    | none =>
        if hImp : (p.dag.impl i).impTys = cobl.calleeImpTys then
          checkScopedCallWitness cobl mutResolve mutDepEnv (hImp ▸ mutDepEnv) γ
        else false
    | some _ =>
        match p.resolveCalleeDepEnv? i cobl with
        | some calleeDepEnv => checkScopedCallWitness cobl mutResolve mutDepEnv calleeDepEnv γ
        | none              => false
  let stage2Try : Unit → Bool := fun () =>
    match agTbl? with
    | none => false
    | some agTbl => arithDischargeCallWithTable p agTbl i cobl
  finishFrameOutcome p i oblIdx
    { kind := cobl.kind, fnName := cobl.fnName,
      calleeMod? := some cobl.calleeMod, calleeName? := some cobl.calleeName,
      spanLine := cobl.spanLine, spanCol := cobl.spanCol }
    (.call i cobl) cobl.paramNames cobl.paramRefs calleeHint?
    outcome stage2Try oblPoolsThunk projectPools evalReach checkScoped maxRandTrials minValid

private structure SymId where
  modName : String
  fnName  : String
  deriving BEq, Hashable, DecidableEq

private def pushUnvisitedSyms (xs : List SymId)
    (visited : Std.HashSet SymId) (work acc : List SymId) :
    Std.HashSet SymId × List SymId × List SymId :=
  xs.foldl (fun (vis, w, a) sid =>
    if vis.contains sid then (vis, w, a)
    else (vis.insert sid, sid :: w, sid :: a)) (visited, work, acc)

private def reachSymsAux
    (edges : Std.HashMap SymId (List SymId)) :
    Nat → List SymId → Std.HashSet SymId → List SymId → List SymId × Bool
  | 0, [], _, acc => (acc, false)
  | 0, _ :: _, _, acc => (acc, true)
  | _ + 1, [], _, acc => (acc, false)
  | fuel + 1, sid :: rest, visited, acc =>
      let (visited', work', acc') := pushUnvisitedSyms (edges.getD sid []) visited rest acc
      reachSymsAux edges fuel work' visited' acc'

private def reachSyms
    (edges : Std.HashMap SymId (List SymId))
    (fuel : Nat) (root : SymId) : List SymId × Bool :=
  let visited0 : Std.HashSet SymId := ({} : Std.HashSet SymId).insert root
  let (visited1, work1, acc1) := pushUnvisitedSyms (edges.getD root []) visited0 [] []
  reachSymsAux edges fuel work1 visited1 acc1

private def insertSortedClaimDep {α : Type} (item : SymId × α) :
    List (SymId × α) → List (SymId × α)
  | [] => [item]
  | hd :: tl =>
      let lt := item.1.modName < hd.1.modName ||
        (item.1.modName == hd.1.modName && item.1.fnName < hd.1.fnName)
      if lt then item :: hd :: tl
      else hd :: insertSortedClaimDep item tl

private def sortClaimDepEntries {α : Type} :
    List (SymId × α) → List (SymId × α)
  | [] => []
  | hd :: tl => insertSortedClaimDep hd (sortClaimDepEntries tl)

private structure SymLocalInfo where
  isEffect   : Bool
  isClaim    : Bool
  hasRecord  : Bool
  localGrade : OblVerdict
  localStrat : Stratum

/-- Verify all contract obligations (`ensures` `ModObl` + unified `callRequires`/`refinement` `CallObl`)
    across `p.dag` in topological order by **directly invoking Layer 2's O(n) certified
    `Verify.Frame.runFrameProject`** (proved equal to `frameTool` by
    `runFrameProject_getElem?_eq_evalFrameObl` & `runFrameProject_proved_sound`) and
    `Verify.Witness.checkProjectOblWitness` (`projectWitnessTool`), then running Layer-3
    Stage-2 `[T]` fallback / Concrete+Abstract PBT strictly over `.residual` items while
    propagating weakest-link graded trust strata across runtime `deps` and `specDepNames`. -/
def verifyProjectContracts (p : LinkedProject) : Array ModCheckResult := Id.run do
  let poolsByMod : Array ScrapedPools :=
    (Array.range p.numMods).mapIdx fun idx _ =>
      if h : idx < p.numMods then scrapeTransitiveMods p ⟨idx, h⟩ else {}
  let proposeReach : ReachProposer p := fun j mobl =>
    let jPools := poolsByMod.getD j.val {}
    let oblPools := ((scrapePath mobl.obl.path).append (scrapeTerm mobl.obl.check)).append
      (scrapeRefParams mobl.paramRefs)
    let depEnv := p.evalDepEnv j
    let resolveEnv := p.resolvePredEnv j
    let evalReach : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy) → Bool :=
      fun γ => mobl.paramRefs.allValidAt resolveEnv γ &&
        (evalPath (ρ := fun _ => Unit) mobl.obl.path
          (appendEnv (mobl.hParamΓ.symm ▸ γ) depEnv)).isSome
    findReachWitness p j (mobl.spanLine * 1009 + mobl.spanCol) mobl.fnName mobl.paramRefs
      oblPools jPools evalReach 256
  -- Single O(n) certified Layer-2 pass: ALL `[P]`, `REFUTED [P]`, and `VACUOUS [S]` outcomes
  -- originate unconditionally here; Layer 3 never builds a `[P]` symbolic table!
  let frameResults := runFrameProject p proposeReach arithMaxBranches
  -- Layer-3 `[T]`-only Stage-2 conditional A-G table (strictly locked to `.tested` / `.testing`)
  let mut agTbl : ProjectSymTable p := ⟨#[], [], 0⟩
  let mut hasTestedUpstream : Bool := false
  let mut results : Array ModCheckResult := Array.mkEmpty p.numMods
  let mut symLocals : Std.HashMap SymId SymLocalInfo := {}
  let mut directEdges : Std.HashMap SymId (List SymId) := {}
  let mut effCache : Std.HashMap SymId (OblVerdict × Stratum) := {}
  let mut graphFuel : Nat := 1
  for hIdx : idx in [0:p.numMods] do
    let i : Fin p.numMods := ⟨idx, hIdx.upper⟩
    let cm := p.dag.impl i
    let sm := cm.surface
    let modName := sm.modName
    let projectPools := poolsByMod.getD idx {}
    let agOpt : Option (ProjectSymTable p) := if hasTestedUpstream then some agTbl else none
    let (ensOutcomes, callOutcomes) :
        List (Σ mobl : ModObl p.pol (p.dag.impl i).impTys, FrameOutcome p (.ensures i mobl)) ×
        List (Σ cobl : CallObl p.pol (p.dag.impl i).impTys, FrameOutcome p (.call i cobl)) :=
      match frameResults[idx]? with
      | some ⟨j, outcomes⟩ =>
          if hEq : j = i then
            (hEq ▸ outcomes.ensures, hEq ▸ outcomes.calls)
          else ([], [])
      | none => ([], [])
    let localOblResults := (ensOutcomes.zipIdx).map fun (⟨mobl, fOut⟩, oIdx) =>
      finishModObl p i oIdx mobl fOut proposeReach projectPools agOpt
    let callOffset := cm.contracts.localObls.length
    let callOblResults := (callOutcomes.zipIdx).map fun (⟨cobl, fOut⟩, cIdx) =>
      finishCallObl p i (callOffset + cIdx) cobl fOut projectPools agOpt
    let oblResults := localOblResults ++ callOblResults
    let localGrade := oblResults.foldl (fun g r => g.join r.verdict) .proved
    let localStratum := Residual.checklistStratum (·.stratum) oblResults
    let runtimeDeps := p.dag.deps i
    let specDepIndices : List (Fin p.numMods) :=
      (List.finRange p.numMods).filter fun j =>
        j.val < i.val && cm.contracts.specDepNames.contains (p.dag.impl j).surface.modName
    let allDepIndices := (runtimeDeps ++ specDepIndices).foldl (fun acc j =>
      if acc.contains j then acc else j :: acc) []
    let depResults := allDepIndices.filterMap fun dep => results[dep.val]?
    let modGrade := depResults.foldl (fun g d => g.join d.grade) localGrade
    let modStratum := localStratum.join (Residual.checklistStratum (·.stratum) depResults)

    -- Collect direct per-symbol edges for this module (`fnDeps` + `callObls` fallback)
    let exportedPureFns : List String := sm.exports.filterMap fun (n, s) =>
      match s with | .fn _ => some n | .val _ => none
    let effFnNames : List String := cm.effFns.map (·.fnName)
    let exportedEffFnNames : List String := (cm.effFns.filter (·.isExported)).map (·.fnName)
    let modSymOrder : List String := dedupKeepFirst
      (sm.fnDeps.map (·.1) ++ exportedPureFns ++ effFnNames ++ oblResults.map (·.fnName))
    for fnName in modSymOrder do
      let fromSurface := (sm.fnDeps.find? (fun e => e.1 == fnName)).map (·.2) |>.getD []
      let fromCallObls := (cm.contracts.callObls.filter (fun c => c.fnName == fnName)).map fun c =>
        (c.calleeMod, c.calleeName)
      let merged : List SymId := (dedupKeepFirst ((fromSurface ++ fromCallObls).filter fun pair =>
        !(pair.1 == modName && pair.2 == fnName))).map fun (dm, ds) => ⟨dm, ds⟩
      directEdges := directEdges.insert ⟨modName, fnName⟩ merged
      graphFuel := graphFuel + 1 + merged.length
    graphFuel := graphFuel + 1

    -- Record local grade/stratum for every symbol declared in this module
    for fnName in modSymOrder do
      let fnObls := oblResults.filter (fun o => o.fnName == fnName)
      let fnLocalGrade := fnObls.foldl (fun g r => g.join r.verdict) .proved
      let fnLocalStrat := Residual.checklistStratum (·.stratum) fnObls
      let isEff := effFnNames.contains fnName
      let isExpPure := exportedPureFns.contains fnName
      let hasExplicitContract := cm.contracts.exportContracts.any fun (n, ⟨_, ec⟩) =>
        n == fnName && (!ec.req.isLitTrue || !ec.ens.isLitTrue || ec.retRef.hasRefs)
      let isExpPureClaim := isExpPure && (!fnObls.isEmpty || hasExplicitContract)
      let isExpEffClaim := exportedEffFnNames.contains fnName
      let isClaim := isExpPureClaim || isExpEffClaim
      let hasRecord := isClaim || !fnObls.isEmpty || isEff
      symLocals := symLocals.insert ⟨modName, fnName⟩ {
        isEffect   := isEff
        isClaim    := isClaim
        hasRecord  := hasRecord
        localGrade := fnLocalGrade
        localStrat := fnLocalStrat
      }

    -- Compute memoized effective (verdict, stratum) for every symbol declared in this module
    for fnName in modSymOrder do
      let sid : SymId := ⟨modName, fnName⟩
      let (lg, ls) := match symLocals.get? sid with
        | some info => (info.localGrade, info.localStrat)
        | none      => (.proved, .platform)
      let (reached, exhausted) := reachSyms directEdges graphFuel sid
      let (g0, st0) := if exhausted then (lg.join .tested, ls.join .testing) else (lg, ls)
      let eff := reached.foldl (fun (g, st) rsid =>
        match symLocals.get? rsid with
        | some info => (g.join info.localGrade, st.join info.localStrat)
        | none      => (g, st)) (g0, st0)
      effCache := effCache.insert sid eff

    -- Compute per-claim ledger for every exported pure claim and exported Eff function in declaration order
    let mut modClaims : List ClaimCheckResult := []
    for fnName in modSymOrder do
      let sid : SymId := ⟨modName, fnName⟩
      match symLocals.get? sid with
      | some info =>
          if info.isClaim then
            let fnObls := oblResults.filter (fun o => o.fnName == fnName)
            let (reached, exhausted) := reachSyms directEdges graphFuel sid
            let recordedDeps := reached.filterMap fun dsid =>
              match symLocals.get? dsid with
              | some dInfo =>
                  if dInfo.hasRecord then
                    let eff := effCache.getD dsid (dInfo.localGrade, dInfo.localStrat)
                    some (dsid, eff)
                  else none
              | none => none
            let sortedDeps := sortClaimDepEntries recordedDeps
            let depReports : List ClaimDepReport := sortedDeps.map fun (dsid, (_, dStrat)) => {
              modName := dsid.modName
              fnName  := dsid.fnName
              stratum := dStrat
            }
            let allOblsFrameCert := fnObls.all (fun o => o.frameCertified)
            let baseGrade := if exhausted then info.localGrade.join .tested else info.localGrade
            let baseStrat := if exhausted then info.localStrat.join .testing else info.localStrat
            let rawGrade := sortedDeps.foldl (fun g (_, (dg, _)) => g.join dg) baseGrade
            let rawStratum := baseStrat.join
              (Residual.checklistStratum (fun e => e.2.2) sortedDeps)
            -- Hard selective-frame non-laundering gate (ZERO trust in Frontend `fnDeps`!):
            -- Any claim with a non-frame-certified obligation (`!allOblsFrameCert`) can NEVER
            -- yield a claim-level `[P]` verdict, while preserving `[S]` vacuity defects honestly.
            let claimGrade := if allOblsFrameCert then rawGrade else rawGrade.join .tested
            let claimStratum :=
              if allOblsFrameCert then rawStratum
              else if rawStratum == .platform then .testing
              else rawStratum
            let frameCert := allOblsFrameCert && claimGrade == .proved && claimStratum == .platform
            modClaims := modClaims ++ [{
              fnName         := fnName
              isEffect       := info.isEffect
              localGrade     := info.localGrade
              localStratum   := info.localStrat
              deps           := depReports
              grade          := claimGrade
              stratum        := claimStratum
              frameCertified := frameCert
              oblCount       := fnObls.length
            }]
      | none => pure ()

    let modTested : List String := modClaims.filterMap fun c =>
      if !c.isEffect && !c.frameCertified && c.grade == .tested && c.stratum == .testing then
        some c.fnName
      else none
    if idx + 1 < p.numMods then
      -- Layer-3 `[T]`-only Stage-2 conditional A-G table step (NEVER used for `[P]`)
      let allowCutP := modCutAllowOfOutcomes ensOutcomes
      let allowCutPT := fun name => allowCutP name || modTested.contains name
      agTbl := buildSelectiveSymTableStep p allowCutPT i agTbl
      if !modTested.isEmpty then
        hasTestedUpstream := true

    let claimCounts : ClaimCounts := modClaims.foldl (fun acc c =>
      match c.grade with
      | .proved                    => { acc with proved  := acc.proved + 1 }
      | .tested                    => { acc with tested  := acc.tested + 1 }
      | .sparse                    => { acc with sparse  := acc.sparse + 1 }
      | .vacuous                   => { acc with vacuous := acc.vacuous + 1 }
      | .abstractFail | .refuted   => { acc with refuted := acc.refuted + 1 }) {}

    results := results.push {
      modIdx      := idx
      grade       := modGrade
      stratum     := modStratum
      obligations := oblResults
      claims      := modClaims
      claimCounts := claimCounts
    }
  return results

end SoundTs
