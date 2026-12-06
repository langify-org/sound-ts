import Lean

/-!
  scripts/audit_model.lean
  =========================
  Machine-checked `.olean` layer-isolation, axiom, and computability audit run by `pnpm run test:formal`:
  1. Verifies all 8 strict one-way architectural layer rule groups (17 module closures) over transitive
     `.olean` closures loaded with `trustLevel := 0`:
     - Rule 1a: `SoundTs.Model.Cert` isolated (`Init` + `Residual` + `SoundTs.Model` only)
     - Rule 1b: `SoundTs.Model.Types` MUST NOT import `SoundTs.Model.Contract` or `SoundTs.Model.Effect`
     - Rule 1c: `SoundTs.Model.Effect` isolated (`Init` + `Residual` + `SoundTs.Model`, below `Project`/`Cert`)
     - Rule 2a/2b/2c: `SoundTs.Verify.Discharge`, `SoundTs.Verify.Witness`, & `SoundTs.Verify.Arith` isolated
       (`Init` + `Residual` + `SoundTs.Model` + `SoundTs.Verify` only)
     - Rule 3: `SoundTs.Ts.Cst` SoundTS-agnostic
     - Rule 4: `SoundTs.Frontend.Ir` Init-only
     - Rule 5: `SoundTs.Frontend.Extract` pure CST → Ir extractor (NO Model/TypeRes/Narrow/ElabExpr/ElabEff/Elaborate)
     - Rule 6a: `SoundTs.Frontend.TypeRes` Model + Ir ONLY
     - Rule 6b: `SoundTs.Frontend.Narrow` Model + Ir + TypeRes ONLY
     - Rule 6c: `SoundTs.Frontend.ElabExpr` Model + Ir + TypeRes + Narrow ONLY (isolated from `ElabEff`)
     - Rule 6d: `SoundTs.Frontend.ElabEff` Model + Ir + TypeRes + Narrow + ElabExpr ONLY
     - Rule 6e: `SoundTs.Frontend.Elaborate` pure Ir → VerifiedProject driver (NO Ts/Extract/Verify/Cli)
     - Rule 7/7c/8: `SoundTs.Cli.Manifest`, `SoundTs.Cli.Pbt`, & `SoundTs.Cli.Oracle` isolated from `Frontend` / `Ts`
  2. Runs `Lean.collectAxioms` on every core `SoundTs.Model` and `SoundTs.Verify` theorem & key
     executable definition, asserting axioms ⊆ `{propext, Quot.sound, Classical.choice}`
     (zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms).
  3. Asserts all executable `Model` and `Verify` entrypoints (`VerifiedProject.eval`,
     `VerifiedProject.evalDepEnv`, `VerifiedProject.resolveCalleeDepEnv?`,
     `VerifiedProject.resolveCalleeDepEnvEff?`, `VerifiedProject.callOblEval`, `CallObl.evalAt`,
     `tsBaseEnum?`, `dischargeEnsures`, `dischargeCall`, `checkProjectWitness`,
     `checkScopedWitness`, `checkScopedCallWitness`, `checkCallWitness`, `checkProjectOblWitness`,
     `projectWitnessTool`, `arithProveUnsatEnsuresWithTable`, `runFrameProject`, `frameTool`, and
     `verifiedPipelineTool`) are computable (`!Lean.isNoncomputable`).
-/

open Lean

private def inPrefix (s pfx : String) : Bool :=
  s == pfx || s.startsWith (pfx ++ ".")

private def loadClosure (modName : Name) : IO Environment :=
  importModules #[{ module := modName }] {} (trustLevel := 0)

private def checkRule (label : String) (modName : Name) (allowed : String → Bool) : IO Environment := do
  let env ← loadClosure modName
  let mods := env.header.moduleNames.toList
  let bad := mods.filter fun m => !allowed m.toString
  if !bad.isEmpty then
    throw <| IO.userError s!"[FAIL] {label} ({modName}): forbidden transitive imports: {bad}"
  IO.println s!"[OK] {label} ({modName}): {mods.length} transitive modules verified"
  pure env

private def checkComputable (env : Environment) (decl : Name) : IO Unit := do
  if !env.contains decl then
    throw <| IO.userError s!"[FAIL] Computability target missing: {decl}"
  if isNoncomputable env decl then
    throw <| IO.userError s!"[FAIL] {decl} is noncomputable!"
  IO.println s!"[OK] Computability: {decl} is computable"

private def allowedAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

private def checkAxioms (env : Environment) (label : String) (decls : List Name) : IO Nat := do
  let ctx : Core.Context := { fileName := "<audit_model>", fileMap := default }
  for decl in decls do
    if !env.contains decl then
      throw <| IO.userError s!"[FAIL] Audited declaration missing from {label}: {decl}"
    let (axioms, _) ← (collectAxioms (m := CoreM) decl).toIO ctx { env := env }
    let badAx := axioms.toList.filter fun ax => !allowedAxioms.contains ax
    if !badAx.isEmpty then
      throw <| IO.userError s!"[FAIL] {decl} depends on disallowed axioms: {badAx}"
    IO.println s!"[OK] Axioms {decl}: {axioms.toList}"
  pure decls.length

private def auditedModelDecls : List Name := [
  `SoundTs.projectPol_intro_owner,
  `SoundTs.projectPol_elim_opaque_owner,
  `SoundTs.projectPol_elim_unowned,
  `SoundTs.paramsToRTy_eq_arrs,
  `SoundTs.FnSig.toRTy_eq_arrs,
  `SoundTs.PredRef.evalAt,
  `SoundTs.PredRef.allValidAt,
  `SoundTs.RefBaseTy.validAt,
  `SoundTs.RefOf.validAt,
  `SoundTs.RefDataTy.validAt,
  `SoundTs.RefParams.allValidAt,
  `SoundTs.RefBaseTy.hasRefTy_top_iff,
  `SoundTs.RefBaseTy.top_subtyping_orthogonal,
  `SoundTs.ModObl.evalAt,
  `SoundTs.ExportContract.ensuresObl_holdsAt_iff,
  `SoundTs.ModContractInfo.empty_soundPerExport,
  `SoundTs.CallObl.evalAt,
  `SoundTs.CallObl.holdsAt_iff_eval,
  `SoundTs.VerifiedProject.evalMod,
  `SoundTs.VerifiedProject.evalDAG_eq_evalMod,
  `SoundTs.VerifiedProject.eval,
  `SoundTs.VerifiedProject.evalDAG_eq_eval,
  `SoundTs.VerifiedProject.depEnvOf,
  `SoundTs.VerifiedProject.evalDepEnvMod,
  `SoundTs.VerifiedProject.evalMod_transport,
  `SoundTs.VerifiedProject.evalEffMod_eq_transport_eval,
  `SoundTs.VerifiedProject.impTys_noVar,
  `SoundTs.VerifiedProject.evalDepEnv_transport,
  `SoundTs.VerifiedProject.evalDepEnvEff_eq_transport_evalDepEnv,
  `SoundTs.VerifiedProject.evalEffMod_export_fn_eq,
  `SoundTs.VerifiedProject.resolveCalleeDepEnvEff?,
  `SoundTs.VerifiedProject.callOblHolds_eff,
  `SoundTs.VerifiedProject.findBrandMeta_of_mem,
  `SoundTs.verifiedProject_non_owner_zero_wrap_gates,
  `SoundTs.verifiedProject_noninterference,
  `SoundTs.verifiedProject_rel_eq_of_no_secret,
  `SoundTs.verifiedProject_export_fn_rel,
  `SoundTs.verifiedProject_export_fn_noninterference,
  `SoundTs.verifiedProject_opaque_noninterference_non_owner,
  `SoundTs.verifiedProject_opaque_export_fn_noninterference,
  `SoundTs.verifiedProject_opaque_non_owner_rep_independence,
  `SoundTs.VerifiedProject.evalDepEnv,
  `SoundTs.VerifiedProject.resolvePredEnvWithSelf,
  `SoundTs.VerifiedProject.resolvePredEnv,
  `SoundTs.VerifiedProject.buildSemEnv_eq_evalDepEnv,
  `SoundTs.VerifiedProject.eval_eq_denote_evalDepEnv,
  `SoundTs.VerifiedProject.resolveCalleeDepEnv?,
  `SoundTs.VerifiedProject.callOblEval,
  `SoundTs.VerifiedProject.callOblHolds_of_resolve,
  `SoundTs.ProjectObl.holds,
  `SoundTs.VerifiedProject.localEnsuresObls,
  `SoundTs.VerifiedProject.localCallObls,
  `SoundTs.VerifiedProject.localProjectObls,
  `SoundTs.VerifiedProject.transitiveEnsuresObls,
  `SoundTs.VerifiedProject.allProjectObls,
  `SoundTs.verifiedProject_selective_contracts_of_localObls,
  `SoundTs.verifiedProject_selective_contracts_cert,
  `SoundTs.verifiedProject_contracts_cert,
  `SoundTs.verifiedProject_transitive_contracts_cert,
  `SoundTs.verifiedProject_all_project_cert,
  `SoundTs.verifiedProject_non_contracted_zero_obls,
  `SoundTs.verifiedProject_contracts_gradedCert,
  `SoundTs.verifiedProject_transitive_contracts_gradedCert,
  `SoundTs.verifiedProject_all_project_gradedCert,
  `SoundTs.verifiedProject_graded_no_launder,
  `SoundTs.verifiedProject_graded_no_launder_external,
  `SoundTs.verifiedProject_combine_platform_and_testing_no_launder,
  `SoundTs.encodeDataVal,
  `SoundTs.decodeDataVal,
  `SoundTs.decodeDataVal_encodeDataVal,
  `SoundTs.lowerSemData_liftSemData,
  `SoundTs.liftSemData_lowerSemData,
  `SoundTs.EffFnDecl.evalEff,
  `SoundTs.EffFnDecl.runScripted,
  `SoundTs.valEffForEach,
  `SoundTs.valEffForEach_usesOnly,
  `SoundTs.valEffForEach_valEffRel,
  `SoundTs.effFn_usesOnly,
  `SoundTs.effFn_exec_sound,
  `SoundTs.effFn_runScripted_exec,
  `SoundTs.VerifiedProject.evalDepEnvEff_valCapPreserves,
  `SoundTs.VerifiedProject.evalDepEnvEff_secretRel,
  `SoundTs.VerifiedProject.effFn_usesOnly,
  `SoundTs.VerifiedProject.effFn_exec_sound,
  `SoundTs.effFn_secret_noninterference
]

private def auditedDischargeDecls : List Name := [
  `SoundTs.tsBaseEnum?,
  `SoundTs.tsBaseEnum?_complete,
  `SoundTs.dischargeEnsures,
  `SoundTs.dischargeEnsures_proved,
  `SoundTs.dischargeEnsures_refuted,
  `SoundTs.dischargeEnsures_vacuous,
  `SoundTs.dischargeCall,
  `SoundTs.dischargeCall_proved,
  `SoundTs.dischargeCall_refuted,
  `SoundTs.dischargeCall_ne_vacuous
]

private def auditedWitnessDecls : List Name := [
  `SoundTs.checkScopedWitness,
  `SoundTs.checkScopedWitness_sound,
  `SoundTs.checkScopedWitness_refutes_holdsUnder,
  `SoundTs.checkProjectWitness,
  `SoundTs.checkProjectWitness_sound,
  `SoundTs.checkScopedCallWitness,
  `SoundTs.checkScopedCallWitness_sound,
  `SoundTs.checkCallWitness,
  `SoundTs.checkCallWitness_sound,
  `SoundTs.checkProjectOblWitness,
  `SoundTs.checkProjectOblWitness_sound,
  `SoundTs.findProjectOblWitness?,
  `SoundTs.findProjectOblWitness?_sound,
  `SoundTs.projectWitnessTool,
  `SoundTs.projectWitnessTool_isExact,
  `SoundTs.projectWitnessTool_refuted_iff,
  `SoundTs.projectWitnessTool_sound_refute
]

private def auditedArithDecls : List Name := [
  `SoundTs.eval_leLin,
  `SoundTs.eval_eqSymStr,
  `SoundTs.tsSymPrimSig,
  `SoundTs.symFreshVal_dataTy_isSome,
  `SoundTs.symFreshDataVal,
  `SoundTs.symValidParams_sound,
  `SoundTs.cutSymFn,
  `SoundTs.abstractExports,
  `SoundTs.buildSelectiveSymTableStep,
  `SoundTs.buildSelectiveSymTablePrefix,
  `SoundTs.buildSelectiveSymTablePrefix_sound_general,
  `SoundTs.symTupleToEnv_rel,
  `SoundTs.arithDischargeEnsuresPrefix_selective_general,
  `SoundTs.arithDischargeEnsuresPrefix_selective_sound,
  `SoundTs.arithProveUnsatEnsuresWithTable,
  `SoundTs.arithProveUnsatEnsuresPrefix_selective_vacuous,
  `SoundTs.arithCertifyEnsuresPrefix_selective_proved,
  `SoundTs.arithCertifyEnsuresPrefix_selective_vacuous,
  `SoundTs.arithDischargeCallPrefix_selective_general,
  `SoundTs.arithDischargeCallPrefix_selective_sound,
  `SoundTs.arithSelectivePrefix_contracts_hold,
  `SoundTs.arithSelectivePrefix_call_sound,
  `SoundTs.arithAllTransitive_contracts_hold,
  `SoundTs.evalFrameEnsures,
  `SoundTs.evalFrameEnsures_proved,
  `SoundTs.evalFrameEnsures_refuted,
  `SoundTs.evalFrameEnsures_vacuous,
  `SoundTs.evalFrameCall,
  `SoundTs.evalFrameCall_proved,
  `SoundTs.evalFrameCall_refuted,
  `SoundTs.buildFramePrefix,
  `SoundTs.buildFramePrefix_inv,
  `SoundTs.evalFrameObl,
  `SoundTs.evalFrameObl_proved,
  `SoundTs.evalFrameObl_refuted,
  `SoundTs.evalFrameObl_vacuous,
  `SoundTs.runFrameProject,
  `SoundTs.runFrameProject_size,
  `SoundTs.runFrameProject_getElem?_eq_evalFrameObl,
  `SoundTs.runFrameProject_proved_sound,
  `SoundTs.frameTool,
  `SoundTs.frameTool_isExact,
  `SoundTs.frameTool_sound_discharged,
  `SoundTs.frameTool_callObl_eff_sound,
  `SoundTs.frameTool_sound_refuted,
  `SoundTs.frameTool_apply_transitive_cert,
  `SoundTs.frameTool_apply_all_cert,
  `SoundTs.verifiedPipelineTool,
  `SoundTs.verifiedPipelineTool_isExact,
  `SoundTs.verifiedPipelineTool_apply_all_cert,
  `SoundTs.verifiedPipelineTool_gradedCert
]

def main : IO Unit := do
  initSearchPath (← findSysroot)

  -- Rule 0: Toolkit.* — language-agnostic verification toolkit (Init + Residual + Toolkit ONLY; ZERO SoundTs/Lean/Std)
  let _ ← checkRule "Rule 0a (Toolkit.Grade algebra-only)" `Toolkit.Grade fun s =>
    inPrefix s "Init" || inPrefix s "Residual.Algebra" || s == "Toolkit.Grade"
  let _ ← checkRule "Rule 0b (Toolkit.Transport effect-free)" `Toolkit.Transport fun s =>
    (inPrefix s "Init" || inPrefix s "Residual" || s == "Toolkit.Transport") &&
    !inPrefix s "Residual.Kernel.Effect" && !inPrefix s "Residual.Bridge.EffectBridge"
  let _ ← checkRule "Rule 0c (Toolkit TS-agnostic)" `Toolkit fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit"

  -- Rule 1a: SoundTs.Model.Cert — pure verification core (Init + Residual + Toolkit + SoundTs.Model only)
  let modelEnv ← checkRule "Rule 1a (Model isolation)" `SoundTs.Model.Cert fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model"

  -- Rule 1b: SoundTs.Model.Types — intensional/extensional/effect orthogonality (MUST NOT import Contract or Effect)
  let _ ← checkRule "Rule 1b (Types/Contract/Effect orthogonality)" `SoundTs.Model.Types fun s =>
    (inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model") &&
    !inPrefix s "SoundTs.Model.Contract" && !inPrefix s "SoundTs.Model.Effect"

  -- Rule 1c: SoundTs.Model.Effect — pure algebraic-effect core (Init + Residual + Toolkit + Model, below Project/Cert)
  let _ ← checkRule "Rule 1c (Model.Effect isolation)" `SoundTs.Model.Effect fun s =>
    (inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model") &&
    !inPrefix s "SoundTs.Model.Project" && !inPrefix s "SoundTs.Model.Cert"

  -- Rule 2a, 2b & 2c: SoundTs.Verify.{Discharge,Witness,Arith} — trusted Layer 2 verifiers
  let dischargeEnv ← checkRule "Rule 2a (Verify.Discharge isolation)" `SoundTs.Verify.Discharge fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" || inPrefix s "SoundTs.Verify"
  let witnessEnv ← checkRule "Rule 2b (Verify.Witness isolation)" `SoundTs.Verify.Witness fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" || inPrefix s "SoundTs.Verify"
  let arithEnv ← checkRule "Rule 2c (Verify.Arith isolation)" `SoundTs.Verify.Arith fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" || inPrefix s "SoundTs.Verify"

  -- Rule 3: SoundTs.Ts.Cst — SoundTS-agnostic TS CST SDK
  let _ ← checkRule "Rule 3 (Ts.Cst agnostic)" `SoundTs.Ts.Cst fun s =>
    !(inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" || inPrefix s "SoundTs.Verify" ||
      inPrefix s "SoundTs.Frontend" || inPrefix s "SoundTs.Cli")

  -- Rule 4: SoundTs.Frontend.Ir — Init-only pure IR
  let _ ← checkRule "Rule 4 (Ir Init-only)" `SoundTs.Frontend.Ir fun s =>
    inPrefix s "Init" || s == "SoundTs.Frontend.Ir"

  -- Rule 5: SoundTs.Frontend.Extract — pure CST → Ir extractor
  let _ ← checkRule "Rule 5 (Extract boundary)" `SoundTs.Frontend.Extract fun s =>
    !(inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" || inPrefix s "SoundTs.Verify" ||
      s == "SoundTs.Frontend.TypeRes" || s == "SoundTs.Frontend.Narrow" ||
      s == "SoundTs.Frontend.ElabExpr" || s == "SoundTs.Frontend.ElabEff" ||
      s == "SoundTs.Frontend.Elaborate" ||
      inPrefix s "SoundTs.Cli")

  -- Rule 6a: SoundTs.Frontend.TypeRes — Model + Ir ONLY (NO Lean/Std/Ts/Extract/Narrow/ElabExpr/ElabEff/Elaborate/Verify/Cli)
  let _ ← checkRule "Rule 6a (Frontend.TypeRes boundary)" `SoundTs.Frontend.TypeRes fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" ||
      s == "SoundTs.Frontend.Ir" || s == "SoundTs.Frontend.TypeRes"

  -- Rule 6b: SoundTs.Frontend.Narrow — Model + Ir + TypeRes ONLY (NO Lean/Std/Ts/Extract/ElabExpr/ElabEff/Elaborate/Verify/Cli)
  let _ ← checkRule "Rule 6b (Frontend.Narrow boundary)" `SoundTs.Frontend.Narrow fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" ||
      s == "SoundTs.Frontend.Ir" || s == "SoundTs.Frontend.TypeRes" || s == "SoundTs.Frontend.Narrow"

  -- Rule 6c: SoundTs.Frontend.ElabExpr — Model + Ir + TypeRes + Narrow ONLY (NO Lean/Std/Ts/Extract/ElabEff/Elaborate/Verify/Cli)
  let _ ← checkRule "Rule 6c (Frontend.ElabExpr boundary)" `SoundTs.Frontend.ElabExpr fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" ||
      s == "SoundTs.Frontend.Ir" || s == "SoundTs.Frontend.TypeRes" ||
      s == "SoundTs.Frontend.Narrow" || s == "SoundTs.Frontend.ElabExpr"

  -- Rule 6d: SoundTs.Frontend.ElabEff — Model + Ir + TypeRes + Narrow + ElabExpr ONLY (NO Lean/Std/Ts/Extract/Elaborate/Verify/Cli)
  let _ ← checkRule "Rule 6d (Frontend.ElabEff boundary)" `SoundTs.Frontend.ElabEff fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" ||
      s == "SoundTs.Frontend.Ir" || s == "SoundTs.Frontend.TypeRes" ||
      s == "SoundTs.Frontend.Narrow" || s == "SoundTs.Frontend.ElabExpr" ||
      s == "SoundTs.Frontend.ElabEff"

  -- Rule 6e: SoundTs.Frontend.Elaborate — pure Ir → VerifiedProject driver (NO Lean/Std/Ts/Extract/Verify/Cli)
  let _ ← checkRule "Rule 6e (Frontend.Elaborate boundary)" `SoundTs.Frontend.Elaborate fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "Toolkit" || inPrefix s "SoundTs.Model" ||
      s == "SoundTs.Frontend.Ir" || s == "SoundTs.Frontend.TypeRes" ||
      s == "SoundTs.Frontend.Narrow" || s == "SoundTs.Frontend.ElabExpr" ||
      s == "SoundTs.Frontend.ElabEff" || s == "SoundTs.Frontend.Elaborate"

  -- Rule 7, 7c & 8: SoundTs.Cli.{Manifest,Pbt,Oracle} — no Frontend/Ts dependencies
  let _ ← checkRule "Rule 7 (Cli.Manifest boundary)" `SoundTs.Cli.Manifest fun s =>
    !(inPrefix s "SoundTs.Frontend" || inPrefix s "SoundTs.Ts")
  let _ ← checkRule "Rule 7c (Cli.Pbt boundary)" `SoundTs.Cli.Pbt fun s =>
    !(inPrefix s "SoundTs.Frontend" || inPrefix s "SoundTs.Ts")
  let _ ← checkRule "Rule 8 (Cli.Oracle boundary)" `SoundTs.Cli.Oracle fun s =>
    !(inPrefix s "SoundTs.Frontend" || inPrefix s "SoundTs.Ts")

  -- Computability checks on Model + Verify executable entrypoints
  let compTargets : List (Environment × Name) := [
    (modelEnv,     `SoundTs.PredRef.evalAt),
    (modelEnv,     `SoundTs.RefBaseTy.validAt),
    (modelEnv,     `SoundTs.RefDataTy.validAt),
    (modelEnv,     `SoundTs.RefParams.allValidAt),
    (modelEnv,     `SoundTs.ModObl.evalAt),
    (modelEnv,     `SoundTs.CallObl.evalAt),
    (modelEnv,     `SoundTs.VerifiedProject.evalMod),
    (modelEnv,     `SoundTs.VerifiedProject.eval),
    (modelEnv,     `SoundTs.VerifiedProject.depEnvOf),
    (modelEnv,     `SoundTs.VerifiedProject.evalDepEnvMod),
    (modelEnv,     `SoundTs.VerifiedProject.evalDepEnv),
    (modelEnv,     `SoundTs.VerifiedProject.resolvePredEnv),
    (modelEnv,     `SoundTs.VerifiedProject.resolveCalleeDepEnv?),
    (modelEnv,     `SoundTs.VerifiedProject.resolveCalleeDepEnvEff?),
    (modelEnv,     `SoundTs.VerifiedProject.callOblEval),
    (modelEnv,     `SoundTs.encodeDataVal),
    (modelEnv,     `SoundTs.decodeDataVal),
    (modelEnv,     `SoundTs.liftSemData),
    (modelEnv,     `SoundTs.lowerSemData),
    (modelEnv,     `SoundTs.EffSlot.eval),
    (modelEnv,     `SoundTs.valEffForEach),
    (modelEnv,     `SoundTs.EffFnDecl.evalEff),
    (modelEnv,     `SoundTs.EffFnDecl.runScripted),
    (modelEnv,     `SoundTs.VerifiedProject.evalEffMod),
    (modelEnv,     `SoundTs.VerifiedProject.evalDepEnvEff),
    (dischargeEnv, `SoundTs.tsBaseEnum?),
    (dischargeEnv, `SoundTs.dischargeEnsures),
    (dischargeEnv, `SoundTs.dischargeCall),
    (witnessEnv,   `SoundTs.checkProjectWitness),
    (witnessEnv,   `SoundTs.checkScopedWitness),
    (witnessEnv,   `SoundTs.checkScopedCallWitness),
    (witnessEnv,   `SoundTs.checkCallWitness),
    (witnessEnv,   `SoundTs.checkProjectOblWitness),
    (witnessEnv,   `SoundTs.projectWitnessTool),
    (arithEnv,     `SoundTs.tsSymPrimSig),
    (arithEnv,     `SoundTs.symFreshDataVal),
    (arithEnv,     `SoundTs.cutSymFn),
    (arithEnv,     `SoundTs.abstractExports),
    (arithEnv,     `SoundTs.buildSelectiveSymTableStep),
    (arithEnv,     `SoundTs.buildSelectiveSymTablePrefix),
    (arithEnv,     `SoundTs.arithDischargeEnsuresWithTable),
    (arithEnv,     `SoundTs.arithProveUnsatEnsuresWithTable),
    (arithEnv,     `SoundTs.arithCertifyEnsuresWithTable),
    (arithEnv,     `SoundTs.arithDischargeCallWithTable),
    (arithEnv,     `SoundTs.evalFrameEnsures),
    (arithEnv,     `SoundTs.evalFrameCall),
    (arithEnv,     `SoundTs.evalModEnsuresFrame),
    (arithEnv,     `SoundTs.modCutAllowOfOutcomes),
    (arithEnv,     `SoundTs.frameStep),
    (arithEnv,     `SoundTs.buildFramePrefix),
    (arithEnv,     `SoundTs.evalFrameObl),
    (arithEnv,     `SoundTs.runFrameProject),
    (arithEnv,     `SoundTs.frameTool),
    (arithEnv,     `SoundTs.verifiedPipelineTool)
  ]
  for (env, decl) in compTargets do
    checkComputable env decl
  let nComp := compTargets.length

  -- Axiom audit across all core Model + Verify declarations
  let nModel     ← checkAxioms modelEnv     "SoundTs.Model.Cert"       auditedModelDecls
  let nDischarge ← checkAxioms dischargeEnv "SoundTs.Verify.Discharge" auditedDischargeDecls
  let nWitness   ← checkAxioms witnessEnv   "SoundTs.Verify.Witness"   auditedWitnessDecls
  let nArith     ← checkAxioms arithEnv     "SoundTs.Verify.Arith"     auditedArithDecls
  let nTotal := nModel + nDischarge + nWitness + nArith

  IO.println s!"AUDIT PASSED: 9/9 layer rule groups (20 closures), {nComp}/{nComp} computability checks, and {nTotal}/{nTotal} axiom checks clean."
