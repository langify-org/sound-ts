import SoundTs.IntervalSoundness
import SoundTs.EquivMutant
import SoundTs.Kernel.MiniTsSpec
import SoundTs.Kernel.RawAst
import SoundTs.Kernel.CoreAst
import SoundTs.Kernel.Elaborate

/-!
# SoundTs.Kernel.Checker

All downstream semantic passes, `*.sig.ts` emission, and transitive `sound-ts axioms`
computation running strictly on unified `CoreModule` IR (`CoreType`, `CoreExpr`, `CoreStmt`).

Passes:
1. Certified 53-bit interval verification calling Phase 1's proved `SoundTs.inferInterval`,
   backed by `checkIntervalIR_sound` (zero `sorry`), extracted directly from `CoreExpr` with
   head-first lexical shadowing and free-variable-filtered local `let`s.
2. Acyclic type-definition DAG check on `CoreType` (forbids direct & mutual recursive types).
3. Acyclic intra-module value/call DAG check on `CoreExpr` (forbids direct, mutual,
   parenthesized, aliased, const-arrow, and higher-order recursion).
4. Bound-but-unused `Effect` variable detection on `CoreStmt`.
5. Project-wide unique `Sealed` / `IntRange` brand name enforcement.
6. Acyclic cross-module import DAG check.
7. Transitive `sound-ts axioms` closure across imported `*.sound.ts` modules.
8. Deterministic `*.sig.ts` emission + exported type metadata for `tsc` equivalence verification.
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

/-! ### 2. Shadowing-Safe & Free-Var-Filtered Interval Extraction on `CoreExpr` -/

private def coreExprToIntervalExpr : CoreExpr → IntervalExprIR
  | .intLit v => .intLit v
  | .var nm _ => .var nm
  | .unary "MinusToken" arg => .neg (coreExprToIntervalExpr arg)
  | .binary "PlusToken" l r => .add (coreExprToIntervalExpr l) (coreExprToIntervalExpr r)
  | .binary "MinusToken" l r => .sub (coreExprToIntervalExpr l) (coreExprToIntervalExpr r)
  | .binary "AsteriskToken" l r => .mul (coreExprToIntervalExpr l) (coreExprToIntervalExpr r)
  | .intSeal lo hi arg _ => .seal lo hi (coreExprToIntervalExpr arg)
  | .numLit t => .unsupported s!"non-integer literal `{t}`"
  | .binary op _ _ => .unsupported s!"operator {op}"
  | .unary op _ => .unsupported s!"unary operator {op}"
  | _ => .unsupported "non-arithmetic expression"

private def intervalFreeVars : IntervalExprIR → List String
  | .var nm => [nm]
  | .intLit _ | .unsupported _ => []
  | .neg a | .seal _ _ a => intervalFreeVars a
  | .add a b | .sub a b | .mul a b => (intervalFreeVars a ++ intervalFreeVars b).eraseDups
  | .letE nm bound body =>
      let bfvs := (intervalFreeVars body).filter (· != nm)
      (intervalFreeVars bound ++ bfvs).eraseDups

/-- Wrap ONLY the local `const` bindings (stored innermost-first) actually referenced
    (transitively) by `body`, preventing unrelated numeric locals like `const len = arr.length`
    from poisoning `IntRange.seal(...)`! -/
private def wrapRelevantLets (letsInnerFirst : List (String × IntervalExprIR))
    (body : IntervalExprIR) : IntervalExprIR :=
  letsInnerFirst.foldl (fun cur (nm, boundExpr) =>
    if (intervalFreeVars cur).any (· == nm) then
      .letE nm boundExpr cur
    else cur) body

/-- Convert head-first shadowing-aware env `(name, Option (lo, hi))` into deduplicated `IntervalVarIR`.
    If an inner binding shadows `name` with `none` (non-IntRange), the outer IntRange is HIDDEN! -/
private def flattenShadowedEnv (envInnerFirst : List (String × Option (Int × Int))) : List IntervalVarIR :=
  let rec go (seen : List String) : List (String × Option (Int × Int)) → List IntervalVarIR
    | [] => []
    | (nm, rb) :: rest =>
        if seen.any (· == nm) then
          go seen rest
        else
          match rb with
          | some (lo, hi) => { name := nm, lo, hi } :: go (nm :: seen) rest
          | none          => go (nm :: seen) rest
  go [] envInnerFirst

private abbrev ShadowEnv := List (String × Option (Int × Int))
private abbrev LocalLetEnv := List (String × IntervalExprIR)

private def pushParamBindings (params : List CoreParam) (env : ShadowEnv) (lets : LocalLetEnv) :
    ShadowEnv × LocalLetEnv :=
  params.foldl (fun (e, ls) p =>
    let e' := (p.name, p.rangeBounds) :: e
    let ls' := ls.filter (fun kv => kv.1 != p.name)
    (e', ls')) (env, lets)

mutual
  private partial def collectExprIntervals (fnName : String) (env : ShadowEnv) (lets : LocalLetEnv)
      (e : CoreExpr) : List CoreIntRangeCheck :=
    match e with
    | .intSeal lo hi arg sp =>
        let inner := wrapRelevantLets lets (coreExprToIntervalExpr arg)
        let chk : CoreIntRangeCheck :=
          { fnName := fnName
            env := flattenShadowedEnv env
            expr := .seal lo hi inner
            span := sp }
        chk :: collectExprIntervals fnName env lets arg
    | .template ps => ps.flatMap (collectExprIntervals fnName env lets)
    | .unary _ a => collectExprIntervals fnName env lets a
    | .binary _ l r => collectExprIntervals fnName env lets l ++ collectExprIntervals fnName env lets r
    | .ternary c t f =>
        collectExprIntervals fnName env lets c ++
        collectExprIntervals fnName env lets t ++
        collectExprIntervals fnName env lets f
    | .arrayLit es => es.flatMap (collectExprIntervals fnName env lets)
    | .objLit fs => fs.flatMap (fun kv => collectExprIntervals fnName env lets kv.2)
    | .propGet o _ => collectExprIntervals fnName env lets o
    | .indexGet o i => collectExprIntervals fnName env lets o ++ collectExprIntervals fnName env lets i
    | .call c args _ =>
        collectExprIntervals fnName env lets c ++ args.flatMap (collectExprIntervals fnName env lets)
    | .sealCall _ _ a => collectExprIntervals fnName env lets a
    | .arrow ps body =>
        let (env', lets') := pushParamBindings ps env lets
        collectBodyIntervals fnName env' lets' body
    | .effectGen stmts => collectStmtsIntervals fnName env lets stmts
    | .yieldStar eff => collectExprIntervals fnName env lets eff
    | _ => []

  private partial def collectBodyIntervals (fnName : String) (env : ShadowEnv) (lets : LocalLetEnv)
      : CoreFnBody → List CoreIntRangeCheck
    | .expr e => collectExprIntervals fnName env lets e
    | .block stmts => collectStmtsIntervals fnName env lets stmts

  private partial def collectStmtsIntervals (fnName : String) (env : ShadowEnv) (lets : LocalLetEnv)
      : List CoreStmt → List CoreIntRangeCheck
    | [] => []
    | st :: rest =>
        match st with
        | .constDecl pat init rb _ _ =>
            let here := collectExprIntervals fnName env lets init
            let (env', lets') :=
              match pat with
              | .ident nm =>
                  match rb with
                  | some bounds =>
                      ((nm, some bounds) :: env, lets.filter (fun kv => kv.1 != nm))
                  | none =>
                      ((nm, none) :: env, (nm, coreExprToIntervalExpr init) :: (lets.filter (fun kv => kv.1 != nm)))
              | _ =>
                  let bns := pat.boundNames
                  let e' := bns.foldl (fun acc n => (n, none) :: acc) env
                  let ls' := lets.filter (fun kv => !bns.any (· == kv.1))
                  (e', ls')
            here ++ collectStmtsIntervals fnName env' lets' rest
        | .ifStmt c t e =>
            collectExprIntervals fnName env lets c ++
            collectStmtsIntervals fnName env lets t ++
            collectStmtsIntervals fnName env lets e ++
            collectStmtsIntervals fnName env lets rest
        | .switchStmt scr cs =>
            let sChks := collectExprIntervals fnName env lets scr
            let cChks := cs.flatMap fun (patOpt, bStmts) =>
              (match patOpt with | some p => collectExprIntervals fnName env lets p | none => []) ++
              collectStmtsIntervals fnName env lets bStmts
            sChks ++ cChks ++ collectStmtsIntervals fnName env lets rest
        | .returnStmt (some e) =>
            collectExprIntervals fnName env lets e ++ collectStmtsIntervals fnName env lets rest
        | .returnStmt none =>
            collectStmtsIntervals fnName env lets rest
        | .yieldStmt e =>
            collectExprIntervals fnName env lets e ++ collectStmtsIntervals fnName env lets rest
        | .breakStmt =>
            collectStmtsIntervals fnName env lets rest
        | .block bs =>
            collectStmtsIntervals fnName env lets bs ++ collectStmtsIntervals fnName env lets rest
end

private def extractModuleIntRangeChecks (m : CoreModule) : List CoreIntRangeCheck :=
  let fnChks := m.fnDecls.flatMap fun fn =>
    let (env, lets) := pushParamBindings fn.params [] []
    collectBodyIntervals fn.name env lets fn.body
  let valChks := m.valDecls.flatMap fun vd =>
    collectExprIntervals vd.name [] [] vd.init
  let lawChks := m.lawDecls.flatMap fun lw =>
    collectExprIntervals lw.name [] [] lw.body
  let sealChks := m.sealedDecls.flatMap fun sl =>
    match sl.predBody with
    | some pb => collectExprIntervals sl.name [] [] pb
    | none    => []
  fnChks ++ valChks ++ lawChks ++ sealChks

/-! ### 3. Generic Bounded DFS Cycle Detection -/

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

/-! ### 4. Type-Cycle (Recursive Type) Check on `CoreType` -/

private partial def collectCoreTypeRefs (bound : List String) : CoreType → List String
  | .prim _ | .lit _ | .typeOf _ | .invalid => []
  | .union ms | .inter ms | .readonlyTup ms =>
      ms.flatMap (collectCoreTypeRefs bound)
  | .readonlyArr el => collectCoreTypeRefs bound el
  | .record fs => fs.flatMap (fun kv => collectCoreTypeRefs bound kv.2)
  | .fn tps ps ret =>
      let b' := tps ++ bound
      (ps.flatMap (fun kv => collectCoreTypeRefs b' kv.2)) ++ collectCoreTypeRefs b' ret
  | .ref nm args =>
      let here := if bound.any (· == nm) then [] else [nm]
      here ++ args.flatMap (collectCoreTypeRefs bound)

private def checkCoreTypeCycles (m : CoreModule) : List DiagnosticIR :=
  let localTypeNames := m.typeDecls.map (·.name)
  let edges := m.typeDecls.flatMap fun td =>
    let refs := (collectCoreTypeRefs td.tparams td.ty).filter (fun r => localTypeNames.any (· == r))
    refs.eraseDups.map fun r => (td.name, r)
  let cyclic := findCycleNodes edges
  cyclic.map fun tyName =>
    let sp := match m.typeDecls.find? (fun d => d.name == tyName) with
      | some d => d.span
      | none   => {}
    { filePath := m.filePath
      code := "SOUNDTS_RECURSIVE_TYPE_FORBIDDEN"
      message := s!"Recursive type definition detected involving `{tyName}`; cyclic types are forbidden in Mini-TS (use `readonly T[]`)."
      span := sp }

/-! ### 5. General & Indirect Recursion Check on `CoreExpr` -/

mutual
  private partial def collectExprVarRefs (shadowed : List String) : CoreExpr → List (String × SpanIR)
    | .var nm sp => if shadowed.any (· == nm) then [] else [(nm, sp)]
    | .template ps => ps.flatMap (collectExprVarRefs shadowed)
    | .unary _ a => collectExprVarRefs shadowed a
    | .binary _ l r => collectExprVarRefs shadowed l ++ collectExprVarRefs shadowed r
    | .ternary c t f =>
        collectExprVarRefs shadowed c ++ collectExprVarRefs shadowed t ++ collectExprVarRefs shadowed f
    | .arrayLit es => es.flatMap (collectExprVarRefs shadowed)
    | .objLit fs => fs.flatMap (fun kv => collectExprVarRefs shadowed kv.2)
    | .propGet o _ => collectExprVarRefs shadowed o
    | .indexGet o i => collectExprVarRefs shadowed o ++ collectExprVarRefs shadowed i
    | .call c args _ => collectExprVarRefs shadowed c ++ args.flatMap (collectExprVarRefs shadowed)
    | .sealCall _ _ a => collectExprVarRefs shadowed a
    | .intSeal _ _ a _ => collectExprVarRefs shadowed a
    | .arrow ps body => collectBodyVarRefs ((ps.map (·.name)) ++ shadowed) body
    | .effectGen stmts => collectStmtsVarRefs shadowed stmts
    | .yieldStar eff => collectExprVarRefs shadowed eff
    | _ => []

  private partial def collectBodyVarRefs (shadowed : List String) : CoreFnBody → List (String × SpanIR)
    | .expr e => collectExprVarRefs shadowed e
    | .block stmts => collectStmtsVarRefs shadowed stmts

  private partial def collectStmtsVarRefs (shadowed : List String) : List CoreStmt → List (String × SpanIR)
    | [] => []
    | st :: rest =>
        match st with
        | .constDecl pat init _ _ _ =>
            collectExprVarRefs shadowed init ++ collectStmtsVarRefs (pat.boundNames ++ shadowed) rest
        | .ifStmt c t e =>
            collectExprVarRefs shadowed c ++
            collectStmtsVarRefs shadowed t ++
            collectStmtsVarRefs shadowed e ++
            collectStmtsVarRefs shadowed rest
        | .switchStmt scr cs =>
            let sRefs := collectExprVarRefs shadowed scr
            let cRefs := cs.flatMap fun (patOpt, bStmts) =>
              (match patOpt with | some p => collectExprVarRefs shadowed p | none => []) ++
              collectStmtsVarRefs shadowed bStmts
            sRefs ++ cRefs ++ collectStmtsVarRefs shadowed rest
        | .returnStmt (some e) => collectExprVarRefs shadowed e ++ collectStmtsVarRefs shadowed rest
        | .returnStmt none => collectStmtsVarRefs shadowed rest
        | .yieldStmt e => collectExprVarRefs shadowed e ++ collectStmtsVarRefs shadowed rest
        | .breakStmt => collectStmtsVarRefs shadowed rest
        | .block bs => collectStmtsVarRefs shadowed bs ++ collectStmtsVarRefs shadowed rest
end

private def checkCoreRecursion (m : CoreModule) : List DiagnosticIR :=
  let topNames := (m.fnDecls.map (·.name)) ++ (m.valDecls.map (·.name))
  let fnEdges := m.fnDecls.flatMap fun fn =>
    let pNames := fn.params.map (·.name)
    let refs := collectBodyVarRefs pNames fn.body
    refs.filterMap fun (nm, sp) =>
      if topNames.any (· == nm) then some (fn.name, nm, sp) else none
  let valEdges := m.valDecls.flatMap fun vd =>
    let refs := collectExprVarRefs [] vd.init
    refs.filterMap fun (nm, sp) =>
      if topNames.any (· == nm) then some (vd.name, nm, sp) else none
  let allEdges := fnEdges ++ valEdges
  let pairs := allEdges.map fun (a, b, _) => (a, b)
  let cyclic := findCycleNodes pairs
  cyclic.map fun fnName =>
    let sp := match allEdges.find? (fun e => e.1 == fnName) with
      | some (_, _, s) => s
      | none           => {}
    { filePath := m.filePath
      code := "SOUNDTS_RECURSION_FORBIDDEN"
      message := s!"Direct, mutual, or indirect recursion detected involving `{fnName}`; general recursion is forbidden in Mini-TS."
      span := sp }

/-! ### 6. Bound-but-Unused `Effect` Variable Check on `CoreStmt` -/

mutual
  private partial def checkUnusedEffectsExpr (filePath : String) : CoreExpr → List DiagnosticIR
    | .template ps => ps.flatMap (checkUnusedEffectsExpr filePath)
    | .unary _ a => checkUnusedEffectsExpr filePath a
    | .binary _ l r => checkUnusedEffectsExpr filePath l ++ checkUnusedEffectsExpr filePath r
    | .ternary c t f =>
        checkUnusedEffectsExpr filePath c ++ checkUnusedEffectsExpr filePath t ++ checkUnusedEffectsExpr filePath f
    | .arrayLit es => es.flatMap (checkUnusedEffectsExpr filePath)
    | .objLit fs => fs.flatMap (fun kv => checkUnusedEffectsExpr filePath kv.2)
    | .propGet o _ => checkUnusedEffectsExpr filePath o
    | .indexGet o i => checkUnusedEffectsExpr filePath o ++ checkUnusedEffectsExpr filePath i
    | .call c args _ => checkUnusedEffectsExpr filePath c ++ args.flatMap (checkUnusedEffectsExpr filePath)
    | .sealCall _ _ a => checkUnusedEffectsExpr filePath a
    | .intSeal _ _ a _ => checkUnusedEffectsExpr filePath a
    | .arrow _ body => checkUnusedEffectsBody filePath body
    | .effectGen stmts => checkUnusedEffectsStmts filePath stmts
    | .yieldStar eff => checkUnusedEffectsExpr filePath eff
    | _ => []

  private partial def checkUnusedEffectsBody (filePath : String) : CoreFnBody → List DiagnosticIR
    | .expr e => checkUnusedEffectsExpr filePath e
    | .block stmts => checkUnusedEffectsStmts filePath stmts

  private partial def checkUnusedEffectsStmts (filePath : String) : List CoreStmt → List DiagnosticIR
    | [] => []
    | st :: rest =>
        match st with
        | .constDecl pat init _ isEff sp =>
            let initDiags := checkUnusedEffectsExpr filePath init
            let restRefs := (collectStmtsVarRefs [] rest).map (·.1)
            let unusedDiag :=
              if isEff && !pat.boundNames.any (fun nm => restRefs.any (· == nm)) then
                [{ filePath
                   code := "SOUNDTS_UNUSED_EFFECT"
                   message := s!"`Effect` variable `{String.intercalate ", " pat.boundNames}` is never used (missing `yield*` or `return`)."
                   span := sp }]
              else []
            initDiags ++ unusedDiag ++ checkUnusedEffectsStmts filePath rest
        | .ifStmt c t e =>
            checkUnusedEffectsExpr filePath c ++
            checkUnusedEffectsStmts filePath t ++
            checkUnusedEffectsStmts filePath e ++
            checkUnusedEffectsStmts filePath rest
        | .switchStmt scr cs =>
            checkUnusedEffectsExpr filePath scr ++
            (cs.flatMap fun (patOpt, bStmts) =>
              (match patOpt with | some p => checkUnusedEffectsExpr filePath p | none => []) ++
              checkUnusedEffectsStmts filePath bStmts) ++
            checkUnusedEffectsStmts filePath rest
        | .returnStmt (some e) => checkUnusedEffectsExpr filePath e ++ checkUnusedEffectsStmts filePath rest
        | .returnStmt none => checkUnusedEffectsStmts filePath rest
        | .yieldStmt e => checkUnusedEffectsExpr filePath e ++ checkUnusedEffectsStmts filePath rest
        | .breakStmt => checkUnusedEffectsStmts filePath rest
        | .block bs => checkUnusedEffectsStmts filePath bs ++ checkUnusedEffectsStmts filePath rest
end

private def checkCoreUnusedEffects (m : CoreModule) : List DiagnosticIR :=
  (m.fnDecls.flatMap fun fn => checkUnusedEffectsBody m.filePath fn.body) ++
  (m.valDecls.flatMap fun vd => checkUnusedEffectsExpr m.filePath vd.init)

/-! ### 7. IntRange, Duplicate Brand, and Module Import DAG Checks -/

private def checkCoreIntRanges (m : CoreModule) : List DiagnosticIR :=
  let declDiags := m.intRangeDecls.filterMap fun d =>
    if SoundTs.Interval.isValid53Bool ⟨d.lo, d.hi⟩ then none
    else some { filePath := m.filePath
                code := "SOUNDTS_INVALID_INTRANGE"
                message := s!"`IntRange(\"{d.name}\", {d.lo}, {d.hi})` must satisfy -(2^53 - 1) <= min <= max <= 2^53 - 1."
                span := d.span }
  let checks := extractModuleIntRangeChecks m
  let checkDiags := checks.filterMap fun chk =>
    match checkIntervalIR chk with
    | .ok _      => none
    | .error msg => some { filePath := m.filePath
                           code := "SOUNDTS_INTRANGE_OVERFLOW_OR_BOUNDS"
                           message := msg
                           span := chk.span }
  declDiags ++ checkDiags

private def checkCoreDuplicateBrands (mods : List CoreModule) : List DiagnosticIR :=
  let allBrands : List (String × String × SpanIR) :=
    mods.flatMap fun m =>
      (m.sealedDecls.map fun s => (s.name, m.filePath, s.span)) ++
      (m.intRangeDecls.map fun r => (r.name, m.filePath, r.span))
  let (_, diags) := allBrands.foldl (fun (seen, ds) (bName, fp, sp) =>
    if seen.any (fun p => p.1 == bName) then
      let firstFp := (seen.find? (fun p => p.1 == bName)).map (·.2) |>.getD ""
      (seen, ds ++ [{ filePath := fp
                      code := "SOUNDTS_DUPLICATE_BRAND_NAME"
                      message := s!"Brand name `\"{bName}\"` is already declared in `{firstFp}`; brand names must be unique across the project to prevent cross-module forgery."
                      span := sp }])
    else
      ((bName, fp) :: seen, ds)
  ) ([], [])
  diags

private def checkCoreModuleCycles (mods : List CoreModule) : List DiagnosticIR :=
  let edges := mods.flatMap fun m =>
    m.imports.filterMap fun imp =>
      if imp.resolvedFile.isEmpty || imp.resolvedKind != "sound-file" then none
      else some (m.filePath, imp.resolvedFile)
  let cyclic := findCycleNodes edges
  cyclic.map fun fp =>
    { filePath := fp
      code := "SOUNDTS_CIRCULAR_IMPORT"
      message := s!"Circular module import detected involving `{fp}`; module dependency graph must be acyclic."
      span := {} }

/-! ### 8. Transitive `sound-ts axioms` & `*.sig.ts` Emission -/

private def reachableModules (mods : List CoreModule) (start : CoreModule) : List CoreModule :=
  let rec go (fuel : Nat) (visited : List String) (queue : List CoreModule) (acc : List CoreModule) : List CoreModule :=
    match fuel, queue with
    | 0, _ | _, [] => acc
    | fuel + 1, curr :: rest =>
        let nextFiles := curr.imports.filterMap fun imp =>
          if imp.resolvedKind == "sound-file" && !imp.resolvedFile.isEmpty then some imp.resolvedFile
          else none
        let newMods := nextFiles.filterMap fun fp =>
          if visited.any (· == fp) then none
          else mods.find? (fun m => m.filePath == fp)
        let visited' := visited ++ (newMods.map (·.filePath))
        go fuel visited' (rest ++ newMods) (acc ++ newMods)
  go (mods.length + 1) [start.filePath] [start] [start]

def computeTransitiveAxioms (mods : List CoreModule) (m : CoreModule) : ModuleAxiomsIR :=
  let reach := reachableModules mods m
  let sealT := reach.flatMap fun r =>
    (r.sealedDecls.filter (fun s => s.kind == .withSeal)).map fun s => s!"{s.name}.seal"
  let lawT := reach.flatMap fun r =>
    (r.lawDecls.filter (fun l => !l.isFiniteDomain)).map (·.name)
  let extE := reach.flatMap fun r => r.externalDecls.map (·.externalName)
  let waivers := reach.flatMap (·.waivers)
  { filePath := m.filePath
    testingAxioms := (sealT ++ lawT).eraseDups
    externalAxioms := extE.eraseDups
    mutantWaivers := waivers.eraseDups }

def rewriteSoundSpecifier (spec : String) : String :=
  if spec.endsWith ".sound.ts" then
    (spec.dropEnd 9).toString ++ ".sig.ts"
  else
    spec

def emitCoreSigContent (m : CoreModule) : String :=
  let header := "// Auto-generated SoundTS Signature — DO NOT EDIT MANUALLY"
  let existingSoundTsTys := m.imports.flatMap (·.importedSoundTsTys)
  let needsExternal := !m.externalDecls.isEmpty && !existingSoundTsTys.any (· == "External")
  let needsSealedValue :=
    (m.sealedDecls.any (fun s => s.kind == .opaque)) && !existingSoundTsTys.any (· == "SealedValue")
  let extraSoundTsTypes : List String :=
    (if needsExternal then ["External"] else []) ++
    (if needsSealedValue then ["SealedValue"] else [])
  let extImportLine :=
    if extraSoundTsTypes.isEmpty then []
    else [s!"import type \{ {String.intercalate ", " extraSoundTsTypes} } from \"sound-ts\";"]
  -- Strip `*.raw.ts` value imports from `*.sig.ts` (keep ONLY type imports from `*.raw.ts`!)
  let importLines := m.imports.filterMap fun imp =>
    if imp.resolvedKind == "raw-file" then
      if imp.typeOnlyClauseText.isEmpty then none
      else some s!"import type {imp.typeOnlyClauseText} from \"{imp.specifier}\";"
    else
      let rwSpec := rewriteSoundSpecifier imp.specifier
      let kw := if imp.isTypeOnly then "import type " else "import "
      some s!"{kw}{imp.clauseText} from \"{rwSpec}\";"
  let typeLines := (m.typeDecls.filter (·.isExported)).map (·.sigText)
  let sealedLines := (m.sealedDecls.map (·.sigText)).filter (fun s => !s.isEmpty)
  let rangeLines := (m.intRangeDecls.map (·.sigText)).filter (fun s => !s.isEmpty)
  let fnLines := (m.fnDecls.filter (·.isExported)).map (·.sigText)
  let valLines := ((m.valDecls.filter (·.isExported)).map (·.sigText)).filter (fun s => !s.isEmpty)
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
    (if typeLines.isEmpty then [] else [""] ++ typeLines) ++
    (if sealedLines.isEmpty then [] else [""] ++ sealedLines) ++
    (if rangeLines.isEmpty then [] else [""] ++ rangeLines) ++
    (if fnLines.isEmpty then [] else [""] ++ fnLines) ++
    (if valLines.isEmpty then [] else [""] ++ valLines) ++
    (if lawLines.isEmpty then [] else [""] ++ lawLines) ++
    (if externalStamps.isEmpty then [] else [""] ++ externalStamps) ++
    (if waiverLines.isEmpty then [] else [""] ++ waiverLines)
  String.intercalate "\n" blocks ++ "\n"

private def collectExportedTypeSigs (m : CoreModule) : List ExportedTypeSigIR :=
  (m.typeDecls.filter (·.isExported)).map fun td =>
    { name := td.name
      typeParamDecl := td.typeParamDecl
      typeParamArgs := td.typeParamArgs }

/-- Top-level `check` handler:
    1. Whitelist-elaborate every `*.sound.ts` into unified `CoreModule` (and boundary-check outer `.ts`)
    2. Run all semantic checks on `CoreModule`:
       - 53-bit certified `inferInterval` (with shadowing + relevant-let filtering)
       - Acyclic type-definition DAG check
       - Acyclic intra-module call/value recursion DAG check
       - Bound-but-unused `Effect` variable check
       - Project-wide unique `Sealed` / `IntRange` brand names
       - Acyclic module import DAG check
    3. Compute transitive `sound-ts axioms` and emit `*.sig.ts` (+ exported type metadata) for target files. -/
def runCheck (req : CheckRequestIR) : CheckResponseIR :=
  let results := req.files.map elaborateFile
  let elabDiags := results.flatMap (·.1)
  let coreMods := results.filterMap (·.2)
  let coreDiags :=
    coreMods.flatMap (fun m =>
      checkCoreIntRanges m ++
      checkCoreTypeCycles m ++
      checkCoreRecursion m ++
      checkCoreUnusedEffects m) ++
    checkCoreDuplicateBrands coreMods ++
    checkCoreModuleCycles coreMods
  let allDiags := elabDiags ++ coreDiags
  let targetMods := coreMods.filter (·.isTargetFile)
  let axioms := targetMods.map (computeTransitiveAxioms coreMods)
  let sigFiles :=
    if allDiags.isEmpty then
      coreMods.map fun m =>
        let targetSig :=
          if !m.sigFilePath.isEmpty then m.sigFilePath
          else rewriteSoundSpecifier m.filePath
        { sourceFilePath := m.filePath
          sigFilePath := targetSig
          content := emitCoreSigContent m
          isTargetFile := m.isTargetFile
          exportedTypes := collectExportedTypeSigs m }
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
