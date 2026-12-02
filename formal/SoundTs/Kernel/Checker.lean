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
   backed by `checkIntervalIR_sound` (zero `sorry`), using **1-pass forward interval evaluation**
   (making variable capture impossible by construction and avoiding unrelated-local poisoning!).
2. Acyclic type-definition DAG check on `CoreType` (forbids direct & mutual recursive types).
3. Acyclic intra-module recursion DAG check on `CoreExpr` across `fnDecls`, `valDecls`,
   `sealedDecls`, AND `lawDecls` (forbids direct, mutual, indirect, and law/Sealed recursion).
4. Top-level TDZ forward-reference check (prevents module-load `ReferenceError`).
5. Bound-but-unused `Effect` variable detection on `CoreStmt`.
6. Pure-Lean Cartesian-product finiteness on `CoreType` (`≤ finiteCardinalityLimit = 1024`)
   for `law` `[T]` scoping — ZERO finiteness logic in TypeScript!
7. Project-wide unique `Sealed` / `IntRange` brand names & acyclic cross-module import DAG.
8. Transitive `sound-ts axioms` closure & deterministic `*.sig.ts` emission.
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

/-! ### 2. Capture-Free 1-Pass Forward Interval Extraction on `CoreExpr` -/

private def coreExprToIntervalExpr : CoreExpr → IntervalExprIR
  | .intLit v _ => .intLit v
  | .var nm _ => .var nm
  | .unary "MinusToken" arg _ => .neg (coreExprToIntervalExpr arg)
  | .binary "PlusToken" l r _ => .add (coreExprToIntervalExpr l) (coreExprToIntervalExpr r)
  | .binary "MinusToken" l r _ => .sub (coreExprToIntervalExpr l) (coreExprToIntervalExpr r)
  | .binary "AsteriskToken" l r _ => .mul (coreExprToIntervalExpr l) (coreExprToIntervalExpr r)
  | .intSeal lo hi arg _ => .seal lo hi (coreExprToIntervalExpr arg)
  | .numLit t _ => .unsupported s!"non-integer literal `{t}`"
  | .binary op _ _ _ => .unsupported s!"operator {op}"
  | .unary op _ _ => .unsupported s!"unary operator {op}"
  | _ => .unsupported "non-arithmetic expression"

private abbrev ShadowEnv := List (String × Option (Int × Int))

private def flattenShadowedEnv (envInnerFirst : ShadowEnv) : List IntervalVarIR :=
  let rec go (seen : List String) : ShadowEnv → List IntervalVarIR
    | [] => []
    | (nm, rb) :: rest =>
        if seen.any (· == nm) then go seen rest
        else
          match rb with
          | some (lo, hi) => { name := nm, lo, hi } :: go (nm :: seen) rest
          | none          => go (nm :: seen) rest
  go [] envInnerFirst

/-- Evaluate a `const` initializer's 53-bit interval IMMEDIATELY in the declaration-site
    lexical environment (eliminating variable capture completely!). -/
private def evalIntervalForward (env : ShadowEnv) (e : CoreExpr) : Option (Int × Int) :=
  let chk : CoreIntRangeCheck :=
    { fnName := "<local>", env := flattenShadowedEnv env, expr := coreExprToIntervalExpr e }
  match checkIntervalIR chk with
  | .ok (iv, _, _) => some (iv.lo, iv.hi)
  | .error _       => none

private def pushParamBindings (params : List CoreParam) (env : ShadowEnv) : ShadowEnv :=
  params.foldl (fun e p => (p.name, p.rangeBounds) :: e) env

mutual
  private partial def collectExprIntervals (fnName : String) (env : ShadowEnv)
      (e : CoreExpr) : List CoreIntRangeCheck :=
    match e with
    | .intSeal lo hi arg sp =>
        let chk : CoreIntRangeCheck :=
          { fnName := fnName
            env := flattenShadowedEnv env
            expr := .seal lo hi (coreExprToIntervalExpr arg)
            span := sp }
        chk :: collectExprIntervals fnName env arg
    | .template _ ps _ => ps.flatMap (collectExprIntervals fnName env)
    | .unary _ a _ => collectExprIntervals fnName env a
    | .binary _ l r _ => collectExprIntervals fnName env l ++ collectExprIntervals fnName env r
    | .ternary c t f _ =>
        collectExprIntervals fnName env c ++
        collectExprIntervals fnName env t ++
        collectExprIntervals fnName env f
    | .arrayLit es _ => es.flatMap (collectExprIntervals fnName env)
    | .objLit fs _ => fs.flatMap (fun kv => collectExprIntervals fnName env kv.2)
    | .propGet o _ _ => collectExprIntervals fnName env o
    | .indexGet o i _ => collectExprIntervals fnName env o ++ collectExprIntervals fnName env i
    | .call c args _ =>
        collectExprIntervals fnName env c ++ args.flatMap (collectExprIntervals fnName env)
    | .methodCall o _ args _ =>
        collectExprIntervals fnName env o ++ args.flatMap (collectExprIntervals fnName env)
    | .sealCall _ _ a _ => collectExprIntervals fnName env a
    | .arrow ps body _ =>
        collectBodyIntervals fnName (pushParamBindings ps env) body
    | .effectGen stmts _ => collectStmtsIntervals fnName env stmts
    | .yieldStar eff _ => collectExprIntervals fnName env eff
    | _ => []

  private partial def collectBodyIntervals (fnName : String) (env : ShadowEnv)
      : CoreFnBody → List CoreIntRangeCheck
    | .expr e => collectExprIntervals fnName env e
    | .block stmts => collectStmtsIntervals fnName env stmts

  private partial def collectStmtsIntervals (fnName : String) (env : ShadowEnv)
      : List CoreStmt → List CoreIntRangeCheck
    | [] => []
    | st :: rest =>
        match st with
        | .constDecl pat init _ rb _ _ =>
            let here := collectExprIntervals fnName env init
            let env' :=
              match pat with
              | .ident nm =>
                  let bounds := match rb with
                    | some b => some b
                    | none   => evalIntervalForward env init
                  (nm, bounds) :: env
              | _ =>
                  pat.boundNames.foldl (fun acc n => (n, none) :: acc) env
            here ++ collectStmtsIntervals fnName env' rest
        | .ifStmt c t e _ =>
            collectExprIntervals fnName env c ++
            collectStmtsIntervals fnName env t ++
            collectStmtsIntervals fnName env e ++
            collectStmtsIntervals fnName env rest
        | .switchStmt scr cs _ =>
            let sChks := collectExprIntervals fnName env scr
            let cChks := cs.flatMap fun (patOpt, bStmts) =>
              (match patOpt with | some p => collectExprIntervals fnName env p | none => []) ++
              collectStmtsIntervals fnName env bStmts
            sChks ++ cChks ++ collectStmtsIntervals fnName env rest
        | .returnStmt (some e) _ =>
            collectExprIntervals fnName env e ++ collectStmtsIntervals fnName env rest
        | .returnStmt none _ => collectStmtsIntervals fnName env rest
        | .yieldStmt e _ =>
            collectExprIntervals fnName env e ++ collectStmtsIntervals fnName env rest
        | .breakStmt => collectStmtsIntervals fnName env rest
        | .block bs =>
            collectStmtsIntervals fnName env bs ++ collectStmtsIntervals fnName env rest
end

private def extractModuleIntRangeChecks (m : CoreModule) : List CoreIntRangeCheck :=
  let fnChks := m.fnDecls.flatMap fun fn =>
    collectBodyIntervals fn.name (pushParamBindings fn.params []) fn.body
  let valChks := m.valDecls.flatMap fun vd =>
    collectExprIntervals vd.name [] vd.init
  let lawChks := m.lawDecls.flatMap fun lw =>
    collectExprIntervals lw.name [] lw.body
  let sealChks := m.sealedDecls.flatMap fun sl =>
    match sl.predBody with
    | some pb => collectExprIntervals sl.name [] pb
    | none    => []
  fnChks ++ valChks ++ lawChks ++ sealChks

/-! ### 3. Generic Bounded DFS Cycle Detection -/

def canReach (edges : List (String × String)) (target : String) :
    Nat → List String → String → Bool
  | 0, _, _ => false
  | fuel + 1, visited, curr =>
      let neighbors := (edges.filter (fun e => e.1 == curr)).map (·.2)
      if neighbors.any (· == target) then true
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

/-! ### 5. Complete Recursion & Top-Level TDZ Check on `CoreExpr` -/

mutual
  private partial def collectExprVarRefs (eagerOnly : Bool) (shadowed : List String) :
      CoreExpr → List (String × SpanIR)
    | .var nm sp => if shadowed.any (· == nm) then [] else [(nm, sp)]
    | .template _ ps _ => ps.flatMap (collectExprVarRefs eagerOnly shadowed)
    | .unary _ a _ => collectExprVarRefs eagerOnly shadowed a
    | .binary _ l r _ => collectExprVarRefs eagerOnly shadowed l ++ collectExprVarRefs eagerOnly shadowed r
    | .ternary c t f _ =>
        collectExprVarRefs eagerOnly shadowed c ++
        collectExprVarRefs eagerOnly shadowed t ++
        collectExprVarRefs eagerOnly shadowed f
    | .arrayLit es _ => es.flatMap (collectExprVarRefs eagerOnly shadowed)
    | .objLit fs _ => fs.flatMap (fun kv => collectExprVarRefs eagerOnly shadowed kv.2)
    | .propGet o _ _ => collectExprVarRefs eagerOnly shadowed o
    | .indexGet o i _ => collectExprVarRefs eagerOnly shadowed o ++ collectExprVarRefs eagerOnly shadowed i
    | .call c args _ =>
        collectExprVarRefs eagerOnly shadowed c ++ args.flatMap (collectExprVarRefs eagerOnly shadowed)
    | .methodCall o _ args _ =>
        collectExprVarRefs eagerOnly shadowed o ++ args.flatMap (collectExprVarRefs eagerOnly shadowed)
    | .sealCall _ _ a _ => collectExprVarRefs eagerOnly shadowed a
    | .intSeal _ _ a _ => collectExprVarRefs eagerOnly shadowed a
    | .arrow ps body _ =>
        if eagerOnly then []
        else collectBodyVarRefs false ((ps.map (·.name)) ++ shadowed) body
    | .effectGen stmts _ =>
        if eagerOnly then []
        else collectStmtsVarRefs false shadowed stmts
    | .yieldStar eff _ => collectExprVarRefs eagerOnly shadowed eff
    | _ => []

  private partial def collectBodyVarRefs (eagerOnly : Bool) (shadowed : List String) :
      CoreFnBody → List (String × SpanIR)
    | .expr e => collectExprVarRefs eagerOnly shadowed e
    | .block stmts => collectStmtsVarRefs eagerOnly shadowed stmts

  private partial def collectStmtsVarRefs (eagerOnly : Bool) (shadowed : List String) :
      List CoreStmt → List (String × SpanIR)
    | [] => []
    | st :: rest =>
        match st with
        | .constDecl pat init _ _ _ _ =>
            collectExprVarRefs eagerOnly shadowed init ++
            collectStmtsVarRefs eagerOnly (pat.boundNames ++ shadowed) rest
        | .ifStmt c t e _ =>
            collectExprVarRefs eagerOnly shadowed c ++
            collectStmtsVarRefs eagerOnly shadowed t ++
            collectStmtsVarRefs eagerOnly shadowed e ++
            collectStmtsVarRefs eagerOnly shadowed rest
        | .switchStmt scr cs _ =>
            let sRefs := collectExprVarRefs eagerOnly shadowed scr
            let cRefs := cs.flatMap fun (patOpt, bStmts) =>
              (match patOpt with | some p => collectExprVarRefs eagerOnly shadowed p | none => []) ++
              collectStmtsVarRefs eagerOnly shadowed bStmts
            sRefs ++ cRefs ++ collectStmtsVarRefs eagerOnly shadowed rest
        | .returnStmt (some e) _ =>
            collectExprVarRefs eagerOnly shadowed e ++ collectStmtsVarRefs eagerOnly shadowed rest
        | .returnStmt none _ => collectStmtsVarRefs eagerOnly shadowed rest
        | .yieldStmt e _ =>
            collectExprVarRefs eagerOnly shadowed e ++ collectStmtsVarRefs eagerOnly shadowed rest
        | .breakStmt => collectStmtsVarRefs eagerOnly shadowed rest
        | .block bs =>
            collectStmtsVarRefs eagerOnly shadowed bs ++ collectStmtsVarRefs eagerOnly shadowed rest
end

private def checkCoreRecursion (m : CoreModule) : List DiagnosticIR :=
  let sealedTopNames := (m.sealedDecls.map (·.brandId)).filter (fun s => !s.isEmpty)
  let topNames :=
    (m.fnDecls.map (·.name)) ++
    (m.valDecls.map (·.name)) ++
    sealedTopNames ++
    (m.lawDecls.map (·.name))
  let fnEdges := m.fnDecls.flatMap fun fn =>
    (collectBodyVarRefs false (fn.params.map (·.name)) fn.body).filterMap fun (nm, sp) =>
      if topNames.any (· == nm) then some (fn.name, nm, sp) else none
  let valEdges := m.valDecls.flatMap fun vd =>
    (collectExprVarRefs false [] vd.init).filterMap fun (nm, sp) =>
      if topNames.any (· == nm) then some (vd.name, nm, sp) else none
  let sealEdges := m.sealedDecls.flatMap fun sl =>
    match sl.predBody with
    | some pb =>
        if sl.brandId.isEmpty then []
        else (collectExprVarRefs false [] pb).filterMap fun (nm, sp) =>
          if topNames.any (· == nm) then some (sl.brandId, nm, sp) else none
    | none => []
  let lawEdges := m.lawDecls.flatMap fun lw =>
    (collectExprVarRefs false [] lw.body).filterMap fun (nm, sp) =>
      if topNames.any (· == nm) then some (lw.name, nm, sp) else none
  let allEdges := fnEdges ++ valEdges ++ sealEdges ++ lawEdges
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

/-- Top-level TDZ forward-reference check:
    A top-level `const` initializer cannot eagerly reference (directly or through a called
    top-level function) another `const` declared AFTER it, preventing module-load `ReferenceError`. -/
private def checkCoreTopLevelTdz (m : CoreModule) : List DiagnosticIR :=
  let constOrders : List (String × Nat) :=
    (m.valDecls.map fun v => (v.name, v.declOrder)) ++
    (m.sealedDecls.filterMap fun s => if s.brandId.isEmpty then none else some (s.brandId, s.declOrder)) ++
    (m.intRangeDecls.map fun r => (r.localName, r.declOrder)) ++
    (m.externalDecls.map fun e => (e.localName, e.declOrder)) ++
    (m.lawDecls.map fun l => (l.name, l.declOrder))
  let fnEagerRefs : List (String × List String) :=
    m.fnDecls.map fun fn =>
      (fn.name, ((collectBodyVarRefs true (fn.params.map (·.name)) fn.body).map (·.1)).eraseDups)
  -- Transitively expand eager references through module functions (bounded by fnDecls.length + 1)
  let rec expandFns (fuel : Nat) (visited : List String) (pending : List String) (acc : List String) : List String :=
    match fuel, pending with
    | 0, _ | _, [] => acc
    | fuel + 1, curr :: rest =>
        if visited.any (· == curr) then expandFns fuel visited rest acc
        else
          match fnEagerRefs.find? (fun p => p.1 == curr) with
          | some (_, refs) => expandFns fuel (curr :: visited) (rest ++ refs) (acc ++ refs)
          | none           => expandFns fuel (curr :: visited) rest (curr :: acc)
  m.valDecls.flatMap fun vd =>
    let directEager := (collectExprVarRefs true [] vd.init).map (·.1)
    let allEager := (expandFns (m.fnDecls.length + 1) [] directEager directEager).eraseDups
    allEager.filterMap fun refNm =>
      match constOrders.find? (fun p => p.1 == refNm) with
      | some (_, refOrd) =>
          if refOrd > vd.declOrder then
            some { filePath := m.filePath
                   code := "SOUNDTS_TOP_LEVEL_TDZ"
                   message := s!"Top-level `const {vd.name}` eagerly references `{refNm}` before its declaration (module-load TDZ `ReferenceError`)."
                   span := vd.span }
          else none
      | none => none

/-! ### 6. Bound-but-Unused `Effect` Variable Check on `CoreStmt` -/

mutual
  private partial def checkUnusedEffectsExpr (filePath : String) : CoreExpr → List DiagnosticIR
    | .template _ ps _ => ps.flatMap (checkUnusedEffectsExpr filePath)
    | .unary _ a _ => checkUnusedEffectsExpr filePath a
    | .binary _ l r _ => checkUnusedEffectsExpr filePath l ++ checkUnusedEffectsExpr filePath r
    | .ternary c t f _ =>
        checkUnusedEffectsExpr filePath c ++ checkUnusedEffectsExpr filePath t ++ checkUnusedEffectsExpr filePath f
    | .arrayLit es _ => es.flatMap (checkUnusedEffectsExpr filePath)
    | .objLit fs _ => fs.flatMap (fun kv => checkUnusedEffectsExpr filePath kv.2)
    | .propGet o _ _ => checkUnusedEffectsExpr filePath o
    | .indexGet o i _ => checkUnusedEffectsExpr filePath o ++ checkUnusedEffectsExpr filePath i
    | .call c args _ => checkUnusedEffectsExpr filePath c ++ args.flatMap (checkUnusedEffectsExpr filePath)
    | .methodCall o _ args _ => checkUnusedEffectsExpr filePath o ++ args.flatMap (checkUnusedEffectsExpr filePath)
    | .sealCall _ _ a _ => checkUnusedEffectsExpr filePath a
    | .intSeal _ _ a _ => checkUnusedEffectsExpr filePath a
    | .arrow _ body _ => checkUnusedEffectsBody filePath body
    | .effectGen stmts _ => checkUnusedEffectsStmts filePath stmts
    | .yieldStar eff _ => checkUnusedEffectsExpr filePath eff
    | _ => []

  private partial def checkUnusedEffectsBody (filePath : String) : CoreFnBody → List DiagnosticIR
    | .expr e => checkUnusedEffectsExpr filePath e
    | .block stmts => checkUnusedEffectsStmts filePath stmts

  private partial def checkUnusedEffectsStmts (filePath : String) : List CoreStmt → List DiagnosticIR
    | [] => []
    | st :: rest =>
        match st with
        | .constDecl pat init _ _ isEff sp =>
            let initDiags := checkUnusedEffectsExpr filePath init
            let restRefs := (collectStmtsVarRefs false [] rest).map (·.1)
            let unusedDiag :=
              if isEff && !pat.boundNames.any (fun nm => restRefs.any (· == nm)) then
                [{ filePath
                   code := "SOUNDTS_UNUSED_EFFECT"
                   message := s!"`Effect` variable `{String.intercalate ", " pat.boundNames}` is never used (missing `yield*` or `return`)."
                   span := sp }]
              else []
            initDiags ++ unusedDiag ++ checkUnusedEffectsStmts filePath rest
        | .ifStmt c t e _ =>
            checkUnusedEffectsExpr filePath c ++
            checkUnusedEffectsStmts filePath t ++
            checkUnusedEffectsStmts filePath e ++
            checkUnusedEffectsStmts filePath rest
        | .switchStmt scr cs _ =>
            checkUnusedEffectsExpr filePath scr ++
            (cs.flatMap fun (patOpt, bStmts) =>
              (match patOpt with | some p => checkUnusedEffectsExpr filePath p | none => []) ++
              checkUnusedEffectsStmts filePath bStmts) ++
            checkUnusedEffectsStmts filePath rest
        | .returnStmt (some e) _ => checkUnusedEffectsExpr filePath e ++ checkUnusedEffectsStmts filePath rest
        | .returnStmt none _ => checkUnusedEffectsStmts filePath rest
        | .yieldStmt e _ => checkUnusedEffectsExpr filePath e ++ checkUnusedEffectsStmts filePath rest
        | .breakStmt => checkUnusedEffectsStmts filePath rest
        | .block bs => checkUnusedEffectsStmts filePath bs ++ checkUnusedEffectsStmts filePath rest
end

private def checkCoreUnusedEffects (m : CoreModule) : List DiagnosticIR :=
  (m.fnDecls.flatMap fun fn => checkUnusedEffectsBody m.filePath fn.body) ++
  (m.valDecls.flatMap fun vd => checkUnusedEffectsExpr m.filePath vd.init)

/-! ### 7. Pure-Lean Cartesian-Product Finiteness on `CoreType` (`≤ 1024`) -/

private def mulCapped (a b : Nat) : Option Nat :=
  let prod := a * b
  if prod <= finiteCardinalityLimit then some prod else none

private def addCapped (a b : Nat) : Option Nat :=
  let sum := a + b
  if sum <= finiteCardinalityLimit then some sum else none

private def lookupIntRangeBounds (mods : List CoreModule) (cur : CoreModule) (localName : String) :
    Option (Int × Int) :=
  match cur.intRangeDecls.find? (fun r => r.localName == localName) with
  | some r => some (r.lo, r.hi)
  | none =>
      let importedMods := cur.imports.filterMap fun imp =>
        if imp.resolvedKind == "sound-file" then mods.find? (fun m => m.filePath == imp.resolvedFile) else none
      (importedMods.findSome? fun im =>
        (im.intRangeDecls.find? (fun r => r.localName == localName && r.isExported)).map (fun r => (r.lo, r.hi)))

private def lookupTypeDecl (mods : List CoreModule) (cur : CoreModule) (name : String) :
    Option (CoreModule × CoreTypeDecl) :=
  match cur.typeDecls.find? (fun d => d.name == name) with
  | some d => some (cur, d)
  | none =>
      let importedMods := cur.imports.filterMap fun imp =>
        if imp.resolvedKind == "sound-file" then mods.find? (fun m => m.filePath == imp.resolvedFile) else none
      importedMods.findSome? fun im =>
        (im.typeDecls.find? (fun d => d.name == name && d.isExported)).map (fun d => (im, d))

private def rangeCardinality (lo hi : Int) : Option Nat :=
  if lo <= hi then
    let sz := (hi - lo + 1).toNat
    if sz <= finiteCardinalityLimit then some sz else none
  else none

/-- Compute exact bounded cardinality (`≤ finiteCardinalityLimit`) of a `CoreType` purely in Lean!
    Returns `none` for infinite/too-large/function/array/empty-record types. -/
private def coreTypeCardinality (mods : List CoreModule) (cur : CoreModule) :
    Nat → List (String × CoreType) → CoreType → Option Nat
  | 0, _, _ => none
  | fuel + 1, subst, ty =>
      match ty with
      | .prim "NeverKeyword" => some 0
      | .prim "UndefinedKeyword" | .prim "NullKeyword" | .prim "VoidKeyword" => some 1
      | .prim "BooleanKeyword" => some 2
      | .prim _ => none -- string, number, bigint, unknown are infinite
      | .lit _ => some 1
      | .union ms =>
          ms.foldlM (fun acc m => do
            let c ← coreTypeCardinality mods cur fuel subst m
            addCapped acc c) 0
      | .inter _ => none
      | .readonlyArr _ => none
      | .readonlyTup elems =>
          elems.foldlM (fun acc el =>
            match el with
            | .readonlyArr _ => none -- rest tuple `[T, ...T[]]` is unbounded
            | _ => do
                let c ← coreTypeCardinality mods cur fuel subst el
                mulCapped acc c) 1
      | .record fs =>
          if fs.isEmpty then none -- empty `{}` matches arbitrary objects in TS
          else
            fs.foldlM (fun acc (_, fty) => do
              let c ← coreTypeCardinality mods cur fuel subst fty
              mulCapped acc c) 1
      | .fn _ _ _ => none
      | .typeOf _ => none
      | .invalid => none
      | .ref "Infer" [.typeOf ident] =>
          match lookupIntRangeBounds mods cur ident with
          | some (lo, hi) => rangeCardinality lo hi
          | none => none
      | .ref "IntRangeValue" [_, .lit loS, .lit hiS] =>
          match (loS.replace "_" "").toInt?, (hiS.replace "_" "").toInt? with
          | some lo, some hi => rangeCardinality lo hi
          | _, _ => none
      | .ref "SealedValue" [_, inner] =>
          coreTypeCardinality mods cur fuel subst inner
      | .ref "Readonly" [inner] =>
          coreTypeCardinality mods cur fuel subst inner
      | .ref name args =>
          match subst.find? (fun p => p.1 == name) with
          | some (_, subTy) => coreTypeCardinality mods cur fuel subst subTy
          | none =>
              match lookupTypeDecl mods cur name with
              | some (ownerMod, td) =>
                  let newSubst := td.tparams.zip args
                  coreTypeCardinality mods ownerMod fuel newSubst td.ty
              | none => none

/-- A `law` is finite-domain (zero `[T]`) iff the **Cartesian product** of ALL its parameter
    cardinalities is bounded by `finiteCardinalityLimit` (`1024`)! -/
def isLawFiniteDomain (mods : List CoreModule) (cur : CoreModule) (lw : CoreLaw) : Bool :=
  let params :=
    if !lw.params.isEmpty then lw.params
    else
      match lw.body with
      | .var fnNm _ => (cur.fnDecls.find? (fun f => f.name == fnNm)).map (·.params) |>.getD []
      | _ => []
  let prodOpt : Option Nat :=
    params.foldlM (fun acc p =>
      match p.ty with
      | some pt => do
          let c ← coreTypeCardinality mods cur 16 [] pt
          mulCapped acc c
      | none =>
          -- Fallback for `IntRange`-typed param without explicit alias resolution
          match p.rangeBounds with
          | some (lo, hi) => do
              let c ← rangeCardinality lo hi
              mulCapped acc c
          | none => none) 1
  prodOpt.isSome

/-! ### 8. IntRange, Duplicate Brand, and Module Import DAG Checks -/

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

/-! ### 9. Transitive `sound-ts axioms` & `*.sig.ts` Emission -/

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
    (r.lawDecls.filter (fun l => !isLawFiniteDomain mods r l)).map (·.name)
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
  -- `*.raw.ts` imports NEVER appear in `*.sig.ts` (one-way boundary: `*.raw.ts` has functions only!)
  let importLines := m.imports.filterMap fun imp =>
    if imp.resolvedKind == "raw-file" then none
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

/-- Top-level `check` handler running all passes on unified `CoreModule` IR. -/
def runCheck (req : CheckRequestIR) : CheckResponseIR :=
  let results := req.files.map elaborateFile
  let elabDiags := results.flatMap (·.1)
  let coreMods := results.filterMap (·.2)
  let coreDiags :=
    coreMods.flatMap (fun m =>
      checkCoreIntRanges m ++
      checkCoreTypeCycles m ++
      checkCoreRecursion m ++
      checkCoreTopLevelTdz m ++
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
