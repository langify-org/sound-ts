import SoundTs.IntervalSoundness
import SoundTs.EquivMutant
import SoundTs.Kernel.MiniTsSpec
import SoundTs.Kernel.RawAst
import SoundTs.Kernel.CoreAst
import SoundTs.Kernel.Elaborate

/-!
# SoundTs.Kernel.Checker

Downstream verification, `*.sig.ts` emission, and `sound-ts axioms` computation running
strictly on elaborated `CoreModule` IR produced by Lean's whitelist elaborator.

Responsibilities:
1. 53-bit interval verification calling Phase 1's proved `SoundTs.inferInterval`, backed
   by `checkIntervalIR_sound` (zero `sorry`).
2. Bounded DFS cycle detection for intra-module recursion and circular module imports.
3. `sound-ts axioms` computation matching `TrustAxioms` (`[P]`, `[T]`, `[E]`, `[W]`).
4. Deterministic `*.sig.ts` emission from `CoreModule`.
-/

namespace SoundTs.Kernel

/-! ### 1. Certified 53-bit Interval Bridge to Phase 1 `SoundTs.inferInterval` -/

def lookupNameIdx : List String → String → Option Nat
  | [], _ => none
  | n :: rest, target =>
      if n == target then some 0
      else (lookupNameIdx rest target).map (· + 1)

def compileIntervalEnv : List IntervalVarIR → Except String (List String × SoundTs.TyCtx)
  | [] => .ok ([], [])
  | v :: rest => do
      if !SoundTs.Interval.isValid53Bool ⟨v.lo, v.hi⟩ then
        .error s!"Input variable `{v.name}` has invalid 53-bit interval [{v.lo}, {v.hi}]."
      else
        let (names, ctx) ← compileIntervalEnv rest
        .ok (v.name :: names, .intRange v.lo v.hi :: ctx)

def compileIntervalExpr (names : List String) : IntervalExprIR → Except String SoundTs.Expr
  | .var name =>
      match lookupNameIdx names name with
      | some idx => .ok (.var idx)
      | none     => .error s!"Variable `{name}` does not have a statically known `IntRange` type."
  | .intLit n =>
      if SoundTs.isSafeInt53Bool n then .ok (.intLit n)
      else .error s!"Integer literal {n} exceeds 53-bit safe integer bounds ±(2^53 - 1)."
  | .add a b => do
      let ea ← compileIntervalExpr names a
      let eb ← compileIntervalExpr names b
      .ok (.intAdd ea eb)
  | .sub a b => do
      let ea ← compileIntervalExpr names a
      let eb ← compileIntervalExpr names b
      .ok (.intSub ea eb)
  | .mul a b => do
      let ea ← compileIntervalExpr names a
      let eb ← compileIntervalExpr names b
      .ok (.intMul ea eb)
  | .neg a => do
      let ea ← compileIntervalExpr names a
      .ok (.intNeg ea)
  | .seal lo hi a => do
      let ea ← compileIntervalExpr names a
      .ok (.intSeal lo hi ea)
  | .letE name bound body => do
      let eb ← compileIntervalExpr names bound
      let ebody ← compileIntervalExpr (name :: names) body
      .ok (.letE eb ebody)
  | .unsupported reason =>
      .error s!"Unsupported expression inside `IntRange.seal`: {reason}"

def checkIntervalIR (chk : CoreIntRangeCheck) :
    Except String (SoundTs.Interval × SoundTs.TyCtx × SoundTs.Expr) := do
  let (names, ctx) ← compileIntervalEnv chk.env
  let expr ← compileIntervalExpr names chk.expr
  match SoundTs.inferInterval ctx expr with
  | some iv => .ok (iv, ctx, expr)
  | none    =>
      .error s!"53-bit interval proof failed in `{chk.fnName}`: intermediate arithmetic may overflow ±(2^53 - 1) or final result may exceed target `IntRange` bounds."

/-- Soundness theorem connecting Lean's JSON kernel `checkIntervalIR` directly to Phase 1
    Pillar 2 (`SoundTs.inferInterval_sound` / `interval53_soundness`) with ZERO `sorry`! -/
theorem checkIntervalIR_sound {chk : CoreIntRangeCheck} {iv : SoundTs.Interval}
    {ctx : SoundTs.TyCtx} {expr : SoundTs.Expr} {ρ : SoundTs.ValEnv}
    (hok : checkIntervalIR chk = .ok (iv, ctx, expr))
    (henv : SoundTs.EnvMatches ρ ctx) :
    ∃ (fuel : Nat) (n : Int),
      SoundTs.eval fuel ρ expr = .ok (.int n) ∧
      iv.lo ≤ n ∧ n ≤ iv.hi ∧ SoundTs.isSafeInt53 n := by
  unfold checkIntervalIR at hok
  cases h1 : compileIntervalEnv chk.env with
  | error e => simp [h1, bind, Except.bind] at hok
  | ok p =>
      rcases p with ⟨names, ctx'⟩
      simp only [h1, bind, Except.bind] at hok
      cases h2 : compileIntervalExpr names chk.expr with
      | error e => simp [h2] at hok
      | ok expr' =>
          simp only [h2] at hok
          cases h3 : SoundTs.inferInterval ctx' expr' with
          | none => simp [h3] at hok
          | some iv' =>
              simp only [h3] at hok
              injection hok with hpair
              injection hpair with hiv hrest
              injection hrest with hctx hexpr
              subst hiv; subst hctx; subst hexpr
              exact SoundTs.inferInterval_sound h3 henv

/-! ### 2. DAG Verification (Recursion & Circular Imports) -/

def canReach (edges : List (String × String)) (target : String) :
    Nat → List String → String → Bool
  | 0, _, _ => false
  | fuel + 1, visited, curr =>
      let neighbors := (edges.filter (fun e => e.1 == curr)).map (·.2)
      if neighbors.any (· == target) then
        true
      else
        neighbors.any fun nxt =>
          if visited.any (· == nxt) then false
          else canReach edges target fuel (nxt :: visited) nxt

def findCycleNodes (edges : List (String × String)) : List String :=
  let nodes := (edges.map (·.1)).eraseDups
  let fuel := nodes.length + 1
  nodes.filter fun n => canReach edges n fuel [n] n

private def checkCoreIntRanges (m : CoreModule) : List DiagnosticIR :=
  let declDiags := m.intRangeDecls.filterMap fun d =>
    if SoundTs.Interval.isValid53Bool ⟨d.lo, d.hi⟩ then none
    else some { filePath := m.filePath
                code := "SOUNDTS_INVALID_INTRANGE"
                message := s!"`IntRange(\"{d.name}\", {d.lo}, {d.hi})` must satisfy -(2^53 - 1) <= min <= max <= 2^53 - 1."
                span := d.span }
  let checkDiags := m.intRangeChecks.filterMap fun chk =>
    match checkIntervalIR chk with
    | .ok _      => none
    | .error msg => some { filePath := m.filePath
                           code := "SOUNDTS_INTRANGE_OVERFLOW_OR_BOUNDS"
                           message := msg
                           span := chk.span }
  declDiags ++ checkDiags

private def checkCoreRecursion (m : CoreModule) : List DiagnosticIR :=
  let pairs := m.callEdges.map fun e => (e.caller, e.callee)
  let cyclic := findCycleNodes pairs
  cyclic.map fun fnName =>
    let sp := match m.callEdges.find? (fun e => e.caller == fnName) with
      | some e => e.span
      | none   => {}
    { filePath := m.filePath
      code := "SOUNDTS_RECURSION_FORBIDDEN"
      message := s!"Direct or mutual recursion detected involving `{fnName}`; general recursion is forbidden in Mini-TS."
      span := sp }

private def checkCoreModuleCycles (mods : List CoreModule) : List DiagnosticIR :=
  let edges := mods.flatMap fun m =>
    m.imports.filterMap fun imp =>
      if imp.resolvedFile.isEmpty then none
      else some (m.filePath, imp.resolvedFile)
  let cyclic := findCycleNodes edges
  cyclic.map fun fp =>
    { filePath := fp
      code := "SOUNDTS_CIRCULAR_IMPORT"
      message := s!"Circular module import detected involving `{fp}`; module dependency graph must be acyclic."
      span := {} }

/-! ### 3. `sound-ts axioms` Computation & `*.sig.ts` Emission -/

def computeCoreAxioms (m : CoreModule) : ModuleAxiomsIR :=
  let sealT := (m.sealedDecls.filter (fun s => s.kind == .withSeal)).map fun s =>
    s!"{s.name}.seal"
  let lawT := (m.lawDecls.filter (fun l => !l.isFiniteDomain)).map (·.name)
  let extE := m.externalDecls.map (·.externalName)
  { filePath := m.filePath
    testingAxioms := (sealT ++ lawT).eraseDups
    externalAxioms := extE.eraseDups
    mutantWaivers := m.waivers.eraseDups }

def rewriteSoundSpecifier (spec : String) : String :=
  if spec.endsWith ".sound.ts" then
    (spec.dropEnd 9).toString ++ ".sig.ts"
  else
    spec

def emitCoreSigContent (m : CoreModule) : String :=
  let header := "// Auto-generated SoundTS Signature — DO NOT EDIT MANUALLY"
  let hasOpaque := m.sealedDecls.any (fun s => s.kind == .opaque)
  let extraSoundTsTypes : List String :=
    (if m.externalDecls.isEmpty then [] else ["External"]) ++
    (if hasOpaque then ["SealedValue"] else [])
  let extImportLine :=
    if extraSoundTsTypes.isEmpty then []
    else [s!"import type \{ {String.intercalate ", " extraSoundTsTypes} } from \"sound-ts\";"]
  let importLines := m.imports.map fun imp =>
    let rwSpec := rewriteSoundSpecifier imp.specifier
    let kw := if imp.isTypeOnly then "import type " else "import "
    s!"{kw}{imp.clauseText} from \"{rwSpec}\";"
  let sealedLines := (m.sealedDecls.map (·.sigText)).filter (fun s => !s.isEmpty)
  let rangeLines := (m.intRangeDecls.map (·.sigText)).filter (fun s => !s.isEmpty)
  let exportLines := m.exportedDecls.map (·.sigText)
  let lawLines := (m.lawDecls.map (·.sigText)).filter (fun s => !s.isEmpty)
  let externalStamps := m.externalDecls.map fun ext =>
    s!"export type __External_{ext.localName} = External<\"{ext.externalName}\", {ext.typeText}>;"
  let waiverLines :=
    if m.waivers.isEmpty then []
    else ["// SoundTS Mutant Waivers: " ++ String.intercalate ", " m.waivers]
  let blocks : List String :=
    [header] ++
    extImportLine ++
    importLines ++
    (if sealedLines.isEmpty then [] else [""] ++ sealedLines) ++
    (if rangeLines.isEmpty then [] else [""] ++ rangeLines) ++
    (if exportLines.isEmpty then [] else [""] ++ exportLines) ++
    (if lawLines.isEmpty then [] else [""] ++ lawLines) ++
    (if externalStamps.isEmpty then [] else [""] ++ externalStamps) ++
    (if waiverLines.isEmpty then [] else [""] ++ waiverLines)
  String.intercalate "\n" blocks ++ "\n"

/-- Top-level `check` handler:
    1. Whitelist-elaborate every `*.sound.ts` (and boundary-check outer `.ts`) in Lean
    2. Run certified 53-bit `inferInterval`, recursion DAG, and module import DAG checks
    3. Compute `sound-ts axioms` and emit `*.sig.ts` from `CoreModule`. -/
def runCheck (req : CheckRequestIR) : CheckResponseIR :=
  let results := req.files.map elaborateFile
  let elabDiags := results.flatMap (·.1)
  let coreMods := results.filterMap (·.2)
  let coreDiags :=
    coreMods.flatMap (fun m => checkCoreIntRanges m ++ checkCoreRecursion m) ++
    checkCoreModuleCycles coreMods
  let allDiags := elabDiags ++ coreDiags
  let axioms := coreMods.map computeCoreAxioms
  let sigFiles :=
    if allDiags.isEmpty then
      coreMods.map fun m =>
        let targetSig :=
          if !m.sigFilePath.isEmpty then m.sigFilePath
          else rewriteSoundSpecifier m.filePath
        { sourceFilePath := m.filePath
          sigFilePath := targetSig
          content := emitCoreSigContent m }
    else
      []
  { ok := allDiags.isEmpty
    diagnostics := allDiags
    sigFiles := sigFiles
    axioms := axioms }

def runEquiv (req : EquivRequestIR) : EquivResponseIR :=
  { provablyEquiv := SoundTs.isProvablyEquiv req.lhs.toExpr req.rhs.toExpr }

def runGrammar : GrammarResponseIR :=
  { report := renderGrammarReport }

end SoundTs.Kernel
