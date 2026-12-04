import Lean

/-!
  scripts/audit_model.lean
  =========================
  Machine-checked `.olean` layer-isolation, axiom, and computability audit run by `pnpm run test:formal`:
  1. Verifies all 6 strict one-way architectural layer boundaries over transitive `.olean` closures
     (loaded with `trustLevel := 0`).
  2. Runs `Lean.collectAxioms` on every core `SoundTs.Model` theorem & `VerifiedProject.eval`,
     asserting axioms ⊆ `{propext, Quot.sound, Classical.choice}` (zero `sorryAx`, `Lean.ofReduceBool`,
     or custom axioms).
  3. Asserts `SoundTs.VerifiedProject.eval` is computable (`!Lean.isNoncomputable`).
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

private def allowedAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

private def auditedDecls : List Name := [
  `SoundTs.projectPol_intro_owner,
  `SoundTs.projectPol_elim_opaque_owner,
  `SoundTs.projectPol_elim_unowned,
  `SoundTs.VerifiedProject.eval,
  `SoundTs.VerifiedProject.evalDAG_eq_eval,
  `SoundTs.VerifiedProject.findBrandMeta_of_mem,
  `SoundTs.verifiedProject_non_owner_zero_wrap_gates,
  `SoundTs.verifiedProject_noninterference,
  `SoundTs.verifiedProject_rel_eq_of_no_secret,
  `SoundTs.verifiedProject_export_fn_rel,
  `SoundTs.verifiedProject_export_fn_noninterference,
  `SoundTs.verifiedProject_opaque_noninterference_non_owner,
  `SoundTs.verifiedProject_opaque_export_fn_noninterference,
  `SoundTs.verifiedProject_opaque_non_owner_rep_independence
]

def main : IO Unit := do
  initSearchPath (← findSysroot)

  -- Rule 1: SoundTs.Model.Cert — pure verification core (Init + Residual + SoundTs.Model only)
  let modelEnv ← checkRule "Rule 1 (Model isolation)" `SoundTs.Model.Cert fun s =>
    inPrefix s "Init" || inPrefix s "Residual" || inPrefix s "SoundTs.Model"

  -- Rule 2: SoundTs.Ts.Cst — SoundTS-agnostic TS CST SDK
  let _ ← checkRule "Rule 2 (Ts.Cst agnostic)" `SoundTs.Ts.Cst fun s =>
    !(inPrefix s "Residual" || inPrefix s "SoundTs.Model" ||
      inPrefix s "SoundTs.Frontend" || inPrefix s "SoundTs.Cli")

  -- Rule 3: SoundTs.Frontend.Ir — Init-only pure IR
  let _ ← checkRule "Rule 3 (Ir Init-only)" `SoundTs.Frontend.Ir fun s =>
    inPrefix s "Init" || s == "SoundTs.Frontend.Ir"

  -- Rule 4: SoundTs.Frontend.Extract — pure CST → Ir extractor
  let _ ← checkRule "Rule 4 (Extract boundary)" `SoundTs.Frontend.Extract fun s =>
    !(inPrefix s "Residual" || inPrefix s "SoundTs.Model" ||
      s == "SoundTs.Frontend.Elaborate" || inPrefix s "SoundTs.Cli")

  -- Rule 5: SoundTs.Frontend.Elaborate — pure Ir → VerifiedProject elaborator
  let _ ← checkRule "Rule 5 (Elaborate boundary)" `SoundTs.Frontend.Elaborate fun s =>
    !(inPrefix s "Lean" || inPrefix s "Std" || inPrefix s "SoundTs.Ts" ||
      s == "SoundTs.Frontend.Extract" || inPrefix s "SoundTs.Cli")

  -- Rule 6: SoundTs.Cli.Manifest & SoundTs.Cli.Oracle — no Frontend/Ts dependencies
  let _ ← checkRule "Rule 6a (Cli.Manifest boundary)" `SoundTs.Cli.Manifest fun s =>
    !(inPrefix s "SoundTs.Frontend" || inPrefix s "SoundTs.Ts")
  let _ ← checkRule "Rule 6b (Cli.Oracle boundary)" `SoundTs.Cli.Oracle fun s =>
    !(inPrefix s "SoundTs.Frontend" || inPrefix s "SoundTs.Ts")

  -- Computability check on VerifiedProject.eval
  if isNoncomputable modelEnv `SoundTs.VerifiedProject.eval then
    throw <| IO.userError "[FAIL] SoundTs.VerifiedProject.eval is noncomputable!"
  IO.println "[OK] Computability: SoundTs.VerifiedProject.eval is computable"

  -- Axiom audit across all core Model declarations
  let ctx : Core.Context := { fileName := "<audit_model>", fileMap := default }
  for decl in auditedDecls do
    if !modelEnv.contains decl then
      throw <| IO.userError s!"[FAIL] Audited declaration missing from SoundTs.Model.Cert: {decl}"
    let (axioms, _) ← (collectAxioms (m := CoreM) decl).toIO ctx { env := modelEnv }
    let badAx := axioms.toList.filter fun ax => !allowedAxioms.contains ax
    if !badAx.isEmpty then
      throw <| IO.userError s!"[FAIL] {decl} depends on disallowed axioms: {badAx}"
    IO.println s!"[OK] Axioms {decl}: {axioms.toList}"

  IO.println s!"AUDIT PASSED: 6/6 layer rules, computability check, and {auditedDecls.length}/{auditedDecls.length} axiom checks clean."
