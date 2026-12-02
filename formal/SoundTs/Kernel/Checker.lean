import SoundTs.IntervalSoundness
import SoundTs.EquivMutant
import SoundTs.Kernel.IR

/-!
# SoundTs.Kernel.Checker

All semantic policy decisions for `sound-ts check` and `sound-ts axioms`, implemented
directly in Lean 4 so the TypeScript bridge remains a minimal, logic-free AST dumper.

Highlights:
1. Mini-TS subset policy (banned syntax, `lib.d.ts` blacklist, `readonly T[]` method
   whitelist, `readonly` requirement, loop ban, `runEffect` ban in `*.sound.ts`).
2. Graph cycle detection in Lean for direct/mutual recursion and circular module imports.
3. `Sealed` capability isolation (`Sealed` / `Sealed.opaque` / `Sealed.withSeal`) and
   `IntRange.seal` boundary enforcement (banned outside `*.sound.ts`).
4. 53-bit interval verification calling Phase 1's proved `SoundTs.inferInterval`, backed
   by `checkIntervalIR_sound` (zero `sorry`).
5. `*.sig.ts` extraction rule enforcement (no non-exported references from predicates/laws)
   and direct `*.sig.ts` text generation in Lean.
6. `sound-ts axioms` computation matching `TrustAxioms` (`[P]`, `[T]`, `[E]`, `[W]`).
-/

namespace SoundTs.Kernel

/-! ### 1. Policy Tables (Single Source of Truth in Lean) -/

/-- Maximum AST node budget allowed inside `defineRule(...)` to prevent escaping
    mutation verification by moving large implementations into `defineRule`. -/
def MAX_DEFINE_RULE_AST_NODES : Nat := 40

/-- Syntax kinds forbidden inside `*.sound.ts` (Mini-TS subset). -/
def forbiddenSyntaxMessage : String → Option String
  | "anyType"         => some "Type `any` is forbidden in Mini-TS (`*.sound.ts`)."
  | "asExpression"    => some "Type assertion `as` is forbidden in Mini-TS."
  | "typeAssertion"   => some "Legacy `<T>x` cast is forbidden in Mini-TS."
  | "nonNull"         => some "Non-null assertion `x!` is forbidden in Mini-TS."
  | "typePredicate"   => some "User-defined type guard `x is T` is forbidden in Mini-TS."
  | "overload"        => some "Function overload declarations are forbidden in Mini-TS."
  | "throw"           => some "`throw` is forbidden in Mini-TS; return a typed `Result` or `Effect.err`."
  | "loop"            => some "Loop statements (`for`/`for..of`/`for..in`/`while`/`do..while`) are forbidden in Mini-TS; use `readonly T[]` methods or `repeat`."
  | "reassignment"    => some "Variable/property reassignment (`let` mutation, `=`, `++`, `--`) is forbidden in Mini-TS."
  | "getter"          => some "Property getters are forbidden in Mini-TS."
  | "setter"          => some "Property setters are forbidden in Mini-TS."
  | "statefulRegex"   => some "Stateful regex flags `/g` and `/y` are forbidden in Mini-TS."
  | "typeof"          => some "`typeof` runtime reflection is forbidden in Mini-TS."
  | "inOperator"      => some "`in` narrowing is forbidden in Mini-TS; use tagged union discriminants."
  | "dynamicIndex"    => some "Dynamic string dictionary indexing is forbidden in Mini-TS (`Object.prototype` leak); use `ReadonlyMap`."
  | "tryFinally"      => some "`try`/`catch`/`finally` is forbidden in Mini-TS; use `Effect.bracket` or `external`."
  | "methodSignature" => some "Bivariant method syntax `{ fn(x: T): R }` is forbidden in Mini-TS; use `readonly fn: (x: T) => R`."
  | "nonReadonlyProp" => some "All object type properties in `*.sound.ts` must be `readonly`."
  | "nonReadonlyArray"=> some "All array types in `*.sound.ts` must be `readonly T[]` / `ReadonlyArray<T>`."
  | "enumDecl"        => some "`enum` is forbidden in Mini-TS (`erasableSyntaxOnly`); use union types."
  | "namespaceDecl"   => some "`namespace` is forbidden in Mini-TS (`erasableSyntaxOnly`)."
  | "classDecl"       => some "`class` declarations are forbidden in Mini-TS; use plain readonly objects and functions."
  | "thisExpr"        => some "`this` is forbidden in Mini-TS."
  | "deleteExpr"      => some "`delete` is forbidden in Mini-TS."
  | "rawMathOp"       => some "Raw `/`, `%`, `**`, and bitwise operators are forbidden in Mini-TS; use `@sound-ts/std` safe arithmetic."
  | "unusedEffect"    => some "Unused `Effect` expression statement (missing `yield*` or `return`) is forbidden in Mini-TS."
  | "unknownType"     => none
  | _                 => none

/-- Global / `lib.d.ts` APIs blocked in Mini-TS because they leak `any`, mutate state,
    break parametricity, or diverge from Lean's integer model (`Object.is`). -/
def forbiddenGlobalApis : List String :=
  [ "Array.isArray", "JSON.parse", "Function", "Object.assign", "Object.keys",
    "Object.values", "Object.entries", "Object.is", "Object.defineProperty",
    "Object.setPrototypeOf", "Reflect.get", "Reflect.set", "Proxy", "eval",
    "setTimeout", "setInterval", "fetch" ]

/-- Whitelisted pure methods on `readonly T[]` in Mini-TS. -/
def allowedArrayMethods : List String :=
  [ "map", "filter", "reduce", "reduceRight", "every", "some", "find",
    "findIndex", "includes", "indexOf", "slice", "concat", "flatMap", "flat",
    "join", "at", "toSorted", "toReversed", "with" ]

/-! ### 2. 53-bit Interval Compilation & Certified Bridge to Phase 1 `inferInterval` -/

/-- Look up variable name index in a binder stack (0 = innermost). -/
def lookupNameIdx : List String → String → Option Nat
  | [], _ => none
  | n :: rest, target =>
      if n == target then some 0
      else (lookupNameIdx rest target).map (· + 1)

/-- Compile named `IntervalVarIR` environment into `(names, TyCtx)`, validating every
    declared input range against `Interval.isValid53Bool`. -/
def compileIntervalEnv : List IntervalVarIR → Except String (List String × SoundTs.TyCtx)
  | [] => .ok ([], [])
  | v :: rest => do
      if !SoundTs.Interval.isValid53Bool ⟨v.lo, v.hi⟩ then
        .error s!"Input variable `{v.name}` has invalid 53-bit interval [{v.lo}, {v.hi}]."
      else
        let (names, ctx) ← compileIntervalEnv rest
        .ok (v.name :: names, .intRange v.lo v.hi :: ctx)

/-- Compile `IntervalExprIR` into Phase 1's de Bruijn `SoundTs.Expr`. -/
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

/-- Certified 53-bit interval checker entry point: compiles JSON IR directly into
    Phase 1's `SoundTs.Expr` and delegates to Phase 1's proved `SoundTs.inferInterval`. -/
def checkIntervalIR (chk : IntRangeCheckIR) :
    Except String (SoundTs.Interval × SoundTs.TyCtx × SoundTs.Expr) := do
  let (names, ctx) ← compileIntervalEnv chk.env
  let expr ← compileIntervalExpr names chk.expr
  match SoundTs.inferInterval ctx expr with
  | some iv => .ok (iv, ctx, expr)
  | none    =>
      .error s!"53-bit interval proof failed in `{chk.fnName}`: intermediate arithmetic may overflow ±(2^53 - 1) or final result may exceed target `IntRange` bounds."

/-- Soundness theorem connecting the JSON kernel's `checkIntervalIR` directly to Phase 1
    Pillar 2 (`SoundTs.inferInterval_sound` / `interval53_soundness`) with ZERO `sorry`! -/
theorem checkIntervalIR_sound {chk : IntRangeCheckIR} {iv : SoundTs.Interval}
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

/-! ### 3. Bounded Graph Cycle Detection (Recursion & Circular Imports) -/

/-- Bounded DFS reachability check: can `curr` reach `target` within `fuel` steps
    in directed graph `edges`? -/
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

/-- Return deduplicated nodes that lie on a directed cycle in `edges`. -/
def findCycleNodes (edges : List (String × String)) : List String :=
  let nodes := (edges.map (·.1)).eraseDups
  let fuel := nodes.length + 1
  nodes.filter fun n => canReach edges n fuel [n] n

/-! ### 4. Per-Module Mini-TS Checker (`checkModule`) -/

private def checkSyntaxFacts (m : ModuleIR) : List DiagnosticIR :=
  if !m.isSoundFile then []
  else
    m.syntaxFacts.filterMap fun f =>
      (forbiddenSyntaxMessage f.kind).map fun msg =>
        let fullMsg := if f.detail.isEmpty then msg else s!"{msg} ({f.detail})"
        { filePath := m.filePath, code := s!"SOUNDTS_SYNTAX_{f.kind}", message := fullMsg, span := f.span }

private def checkCallFacts (m : ModuleIR) : List DiagnosticIR :=
  m.callFacts.filterMap fun c =>
    if !m.isSoundFile then
      -- Outside `*.sound.ts`, regular `.ts` files MUST NOT call `IntRange.seal(...)`.
      if c.calleeKind == "intRangeSeal" then
        some { filePath := m.filePath
               code := "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND"
               message := s!"`{c.calleeName}` (`IntRange.seal`) is forbidden outside `*.sound.ts`; use `.trySeal(...)` in regular `.ts` files."
               span := c.span }
      else
        none
    else
      if c.calleeKind == "globalApi" && forbiddenGlobalApis.any (· == c.calleeName) then
        some { filePath := m.filePath
               code := "SOUNDTS_FORBIDDEN_API"
               message := s!"API `{c.calleeName}` is forbidden in Mini-TS (`*.sound.ts`)."
               span := c.span }
      else if c.calleeKind == "arrayMethod" && !(allowedArrayMethods.any (· == c.calleeName)) then
        some { filePath := m.filePath
               code := "SOUNDTS_FORBIDDEN_ARRAY_METHOD"
               message := s!"Array method `.{c.calleeName}()` is not in the Mini-TS pure whitelist."
               span := c.span }
      else if c.calleeKind == "runEffect" then
        some { filePath := m.filePath
               code := "SOUNDTS_RUN_EFFECT_IN_SOUND"
               message := "`runEffect` is forbidden inside `*.sound.ts`; call it only from outer entrypoint `.ts` files."
               span := c.span }
      else
        none

private def checkNonExportedRefs (filePath ctxLabel : String) (refs : List SymbolRefIR) :
    List DiagnosticIR :=
  refs.filterMap fun r =>
    if r.isSameModule && !r.isExported then
      some { filePath := filePath
             code := "SOUNDTS_SIG_NON_EXPORT_REF"
             message := s!"{ctxLabel} references non-exported local symbol `{r.name}`; export `{r.name}` or inline it so `*.sig.ts` stays self-contained."
             span := r.span }
    else
      none

private def checkSealedDecls (m : ModuleIR) : List DiagnosticIR :=
  if !m.isSoundFile then []
  else
    m.sealedDecls.flatMap fun s =>
      let leakExport :=
        if s.sealExported then
          [{ filePath := m.filePath
             code := "SOUNDTS_SEAL_EXPORTED"
             message := s!"Private sealer `{s.sealIdent}` for `{s.name}` must NOT be exported."
             span := s.span }]
        else []
      let leakEscape :=
        if s.sealEscaped then
          [{ filePath := m.filePath
             code := "SOUNDTS_SEAL_ESCAPED"
             message := s!"Private sealer `{s.sealIdent}` for `{s.name}` must NOT escape its defining module."
             span := s.span }]
        else []
      let refDiags :=
        if s.kind == "opaque" then []
        else checkNonExportedRefs m.filePath s!"`Sealed` predicate `{s.name}`" s.predicateRefs
      leakExport ++ leakEscape ++ refDiags

private def checkIntRanges (m : ModuleIR) : List DiagnosticIR :=
  if !m.isSoundFile then []
  else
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

private def checkLawsAndRules (m : ModuleIR) : List DiagnosticIR :=
  if !m.isSoundFile then []
  else
    let lawDiags := m.lawDecls.flatMap fun l =>
      checkNonExportedRefs m.filePath s!"`law` `{l.name}`" l.refs
    let ruleDiags := m.defineRules.flatMap fun r =>
      let sizeDiag :=
        if r.astNodeCount > MAX_DEFINE_RULE_AST_NODES then
          [{ filePath := m.filePath
             code := "SOUNDTS_DEFINE_RULE_TOO_LARGE"
             message := s!"`defineRule` `{r.name}` has {r.astNodeCount} AST nodes (limit: {MAX_DEFINE_RULE_AST_NODES})."
             span := r.span }]
        else []
      sizeDiag ++ checkNonExportedRefs m.filePath s!"`defineRule` `{r.name}`" r.refs
    lawDiags ++ ruleDiags

private def checkRecursion (m : ModuleIR) : List DiagnosticIR :=
  if !m.isSoundFile then []
  else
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

private def checkModuleCycles (modules : List ModuleIR) : List DiagnosticIR :=
  let soundMods := modules.filter (·.isSoundFile)
  let edges := soundMods.flatMap fun m =>
    m.imports.filterMap fun imp =>
      if imp.resolvedFile.isEmpty then none
      else some (m.filePath, imp.resolvedFile)
  let cyclic := findCycleNodes edges
  cyclic.map fun fp =>
    { filePath := fp
      code := "SOUNDTS_CIRCULAR_IMPORT"
      message := s!"Circular module import detected involving `{fp}`; module dependency graph must be acyclic."
      span := {} }

/-! ### 5. `sound-ts axioms` Computation (Directly in Lean) -/

/-- Compute `[T]`, `[E]`, `[W]` trust axioms for a `*.sound.ts` module.
    - `[T]` ONLY includes:
      1. `Sealed.withSeal` entries (where unchecked `seal` is used), and
      2. infinite-domain `law` declarations (`isFiniteDomain = false`).
    - `Sealed` (trySeal-only), `Sealed.opaque`, `IntRange`, and finite `law`s emit ZERO `[T]`!
    - `[E]` includes ALL `external` declarations in the module (exported or non-exported). -/
def computeModuleAxioms (m : ModuleIR) : ModuleAxiomsIR :=
  let sealT := (m.sealedDecls.filter (fun s => s.kind == "withSeal")).map fun s =>
    s!"{s.name}.seal"
  let lawT := (m.lawDecls.filter (fun l => !l.isFiniteDomain)).map (·.name)
  let extE := m.externalDecls.map (·.externalName)
  { filePath := m.filePath
    testingAxioms := (sealT ++ lawT).eraseDups
    externalAxioms := extE.eraseDups
    mutantWaivers := m.waivers.eraseDups }

/-! ### 6. `*.sig.ts` Source Emitter (Directly in Lean) -/

/-- Rewrite `.sound.ts` suffix to `.sig.ts` in import specifiers. -/
def rewriteSoundSpecifier (spec : String) : String :=
  if spec.endsWith ".sound.ts" then
    (spec.dropEnd 9).toString ++ ".sig.ts"
  else
    spec

/-- Emit deterministic `*.sig.ts` source text directly from verified `ModuleIR`. -/
def emitSigContent (m : ModuleIR) : String :=
  let header := "// Auto-generated SoundTS Signature — DO NOT EDIT MANUALLY"
  let needsExternalType := !m.externalDecls.isEmpty
  let extImportLine :=
    if needsExternalType then ["import type { External } from \"sound-ts\";"]
    else []
  let importLines := m.imports.map fun imp =>
    let rwSpec := rewriteSoundSpecifier imp.specifier
    let kw := if imp.isTypeOnly then "import type " else "import "
    s!"{kw}{imp.clauseText} from \"{rwSpec}\";"
  let sealedLines := m.sealedDecls.map (·.sigText)
  let rangeLines := m.intRangeDecls.map (·.sigText)
  let exportLines := m.exportedDecls.map (·.sigText)
  let lawLines := m.lawDecls.map (·.sigText)
  let ruleLines := m.defineRules.map (·.sigText)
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
    (if ruleLines.isEmpty then [] else [""] ++ ruleLines) ++
    (if externalStamps.isEmpty then [] else [""] ++ externalStamps) ++
    (if waiverLines.isEmpty then [] else [""] ++ waiverLines)
  String.intercalate "\n" blocks ++ "\n"

/-- Top-level `check` handler executed by `sound-ts-kernel`. -/
def runCheck (req : CheckRequestIR) : CheckResponseIR :=
  let perModDiags := req.modules.flatMap fun m =>
    checkSyntaxFacts m ++
    checkCallFacts m ++
    checkSealedDecls m ++
    checkIntRanges m ++
    checkLawsAndRules m ++
    checkRecursion m
  let cycleDiags := checkModuleCycles req.modules
  let allDiags := perModDiags ++ cycleDiags
  let soundMods := req.modules.filter (·.isSoundFile)
  let axioms := soundMods.map computeModuleAxioms
  let sigFiles :=
    if allDiags.isEmpty then
      soundMods.map fun m =>
        let targetSig :=
          if !m.sigFilePath.isEmpty then m.sigFilePath
          else rewriteSoundSpecifier m.filePath
        { sourceFilePath := m.filePath
          sigFilePath := targetSig
          content := emitSigContent m }
    else
      []
  { ok := allDiags.isEmpty
    diagnostics := allDiags
    sigFiles := sigFiles
    axioms := axioms }

/-- Top-level `equiv` handler delegating directly to Phase 1's proved `isProvablyEquiv`. -/
def runEquiv (req : EquivRequestIR) : EquivResponseIR :=
  { provablyEquiv := SoundTs.isProvablyEquiv req.lhs.toExpr req.rhs.toExpr }

end SoundTs.Kernel
