import SoundTs.IntervalSoundness
import SoundTs.EquivMutant
import SoundTs.FiniteExhaustive
import SoundTs.Kernel.MiniTsSpec
import SoundTs.Kernel.RawAst
import SoundTs.Kernel.CoreAst
import SoundTs.Kernel.Elaborate

/-!
# SoundTs.Kernel.Checker

Downstream semantic passes and certified `sound-ts axioms` (`[T]/[E]/[W]` + `externalStamps`)
running strictly on the 7-constructor `CoreTerm` IR (`*.sig.ts` text emission lives in Layer 2):
1. Unified `CoreTerm.toVerifiedExpr?` connecting directly to Pillar 2 (`inferInterval_sound` via
   zero-`sorry` `checkIntervalTerm_sound`) AND Pillar 4 (`isProvablyEquiv`).
2. Capture-free 1-pass forward interval checking & unused-`Effect` checks on 7-ctor `CoreTerm`.
3. Unified `FiniteDomain` witness + `enumerate` bridging Phase 2 & Phase 3 to Pillar 5 (`enumIntSpan`),
   with capture-free cross-module type instantiation and alias-aware import resolution.
4. Cross-module import DAG & project-wide unique brand checks (intra-module type cycles, recursion,
   and TDZ are eliminated by construction via define-before-use!).
-/

namespace SoundTs.Kernel

/-! ### 1. Unified `CoreTerm → SoundTs.Expr` Bridge (Pillar 2 & Pillar 4) -/

def lookupNameIdx : List String → String → Option Nat
  | [], _ => none
  | n :: rest, target => if n == target then some 0 else (lookupNameIdx rest target).map (· + 1)

/-- Translate 7-constructor `CoreTerm` directly into Phase 1's formally verified `SoundTs.Expr`.
    Shared by BOTH Pillar 2 (`inferInterval`) AND Pillar 4 (`isProvablyEquiv`)! -/
def CoreTerm.toVerifiedExpr? (names : List String) : CoreTerm → Except String SoundTs.Expr
  | .var name _ =>
      match lookupNameIdx names name with
      | some idx => .ok (.var idx)
      | none     => .error s!"Variable `{name}` does not have a statically known `IntRange` type."
  | .lit (.int n) _ =>
      if SoundTs.isSafeInt53Bool n then .ok (.intLit n)
      else .error s!"Integer literal {n} exceeds 53-bit safe integer bounds ±(2^53 - 1)."
  | .lit (.bool b) _ => .ok (.boolLit b)
  | .lit .unit _     => .ok .unitLit
  | .lit (.num t) _  => .error s!"Unsupported non-integer literal `{t}`."
  | .lit _ _         => .error "Unsupported literal inside verified core expression."
  | .intSeal lo hi a _ => do .ok (.intSeal lo hi (← a.toVerifiedExpr? names))
  | .letBind nm init body _ _ _ => do
      .ok (.letE (← init.toVerifiedExpr? names) (← body.toVerifiedExpr? (nm :: names)))
  | .branch c t f _ => do
      .ok (.ite (← c.toVerifiedExpr? names) (← t.toVerifiedExpr? names) (← f.toVerifiedExpr? names))
  | .app (.bin "EqualsEqualsEqualsToken") [.app .arrLen [xs] _, .lit (.int 0) _] _ => do
      .ok (.isEmpty (← xs.toVerifiedExpr? names))
  | .app (.bin op) [l, r] _ => do
      let el ← l.toVerifiedExpr? names
      let er ← r.toVerifiedExpr? names
      match op with
      | "PlusToken"               => .ok (.binOp (.arith .add) el er)
      | "MinusToken"              => .ok (.binOp (.arith .sub) el er)
      | "AsteriskToken"           => .ok (.binOp (.arith .mul) el er)
      | "LessThanToken"           => .ok (.binOp (.cmp .lt) el er)
      | "LessThanEqualsToken"     => .ok (.binOp (.cmp .le) el er)
      | "GreaterThanToken"        => .ok (.binOp (.cmp .lt) er el)
      | "GreaterThanEqualsToken"  => .ok (.binOp (.cmp .le) er el)
      | "EqualsEqualsEqualsToken" => .ok (.binOp (.cmp .eq) el er)
      | "AmpersandAmpersandToken" => .ok (.binOp (.bool .and) el er)
      | "BarBarToken"             => .ok (.binOp (.bool .or) el er)
      | _                         => .error s!"Unsupported binary operator `{op}` in verified core."
  | .app (.un op) [a] _ => do
      let ea ← a.toVerifiedExpr? names
      match op with
      | "MinusToken"       => .ok (.unOp .neg ea)
      | "ExclamationToken" => .ok (.unOp .bNot ea)
      | _                  => .error s!"Unsupported unary operator `{op}` in verified core."
  | .app .array [] _ => .ok (.listNil .unit)
  | .app (.arrMethod "map") [xs, fn] _ => do
      .ok (.listMap (← fn.toVerifiedExpr? names) (← xs.toVerifiedExpr? names))
  | _ => .error "Unsupported expression inside `IntRange.seal` / verified core."

structure IntervalVar where
  name : String
  lo   : Int
  hi   : Int
  deriving Repr, DecidableEq

structure CoreIntRangeCheck where
  fnName : String
  env    : List IntervalVar
  term   : CoreTerm
  span   : SpanIR := {}
  deriving Repr

def compileIntervalEnv : List IntervalVar → Except String (List String × SoundTs.TyCtx)
  | [] => .ok ([], [])
  | v :: rest => do
      if !SoundTs.Interval.isValid53Bool ⟨v.lo, v.hi⟩ then
        .error s!"Input variable `{v.name}` has invalid 53-bit interval [{v.lo}, {v.hi}]."
      else
        let (names, ctx) ← compileIntervalEnv rest
        .ok (v.name :: names, .intRange v.lo v.hi :: ctx)

def checkIntervalTerm (chk : CoreIntRangeCheck) :
    Except String (SoundTs.Interval × SoundTs.TyCtx × SoundTs.Expr) := do
  let (names, ctx) ← compileIntervalEnv chk.env
  let expr ← chk.term.toVerifiedExpr? names
  match SoundTs.inferInterval ctx expr with
  | some iv => .ok (iv, ctx, expr)
  | none    =>
      .error s!"53-bit interval proof failed in `{chk.fnName}`: intermediate arithmetic may overflow ±(2^53 - 1) or final result may exceed target `IntRange` bounds."

/-- Zero-`sorry` soundness theorem connecting `checkIntervalTerm` on `CoreTerm` directly to
    Phase 1 Pillar 2 (`SoundTs.inferInterval_sound` / `interval53_soundness`). -/
theorem checkIntervalTerm_sound {chk : CoreIntRangeCheck} {iv : SoundTs.Interval}
    {ctx : SoundTs.TyCtx} {expr : SoundTs.Expr} {ρ : SoundTs.ValEnv}
    (hok : checkIntervalTerm chk = .ok (iv, ctx, expr))
    (henv : SoundTs.EnvMatches ρ ctx) :
    ∃ (fuel : Nat) (n : Int),
      SoundTs.eval fuel ρ expr = .ok (.int n) ∧
      iv.lo ≤ n ∧ n ≤ iv.hi ∧ SoundTs.isSafeInt53 n := by
  unfold checkIntervalTerm at hok
  cases h1 : compileIntervalEnv chk.env with
  | error e => simp [h1, bind, Except.bind] at hok
  | ok p =>
      rcases p with ⟨names, ctx'⟩
      simp only [h1, bind, Except.bind] at hok
      cases h2 : chk.term.toVerifiedExpr? names with
      | error e => simp [h2] at hok
      | ok expr' =>
          simp only [h2] at hok
          cases h3 : SoundTs.inferInterval ctx' expr' with
          | none => simp [h3] at hok
          | some iv' =>
              simp only [h3] at hok
              injection hok with hpair; injection hpair with hiv hrest; injection hrest with hctx hexpr
              subst hiv; subst hctx; subst hexpr
              exact SoundTs.inferInterval_sound h3 henv

/-! ### 2. Capture-Free 1-Pass Forward Interval & Unused-`Effect` Checks on 7-Ctor `CoreTerm` -/

private abbrev ShadowEnv := List (String × Option (Int × Int))

private def flattenShadowedEnv (env : ShadowEnv) : List IntervalVar :=
  let rec go (seen : List String) : ShadowEnv → List IntervalVar
    | [] => []
    | (nm, rb) :: rest =>
        if seen.any (· == nm) then go seen rest
        else match rb with
          | some (lo, hi) => { name := nm, lo, hi } :: go (nm :: seen) rest
          | none          => go (nm :: seen) rest
  go [] env

private def evalIntervalForward (env : ShadowEnv) (t : CoreTerm) : Option (Int × Int) :=
  match checkIntervalTerm { fnName := "<local>", env := flattenShadowedEnv env, term := t } with
  | .ok (iv, _, _) => some (iv.lo, iv.hi)
  | .error _       => none

private def pushParams (ps : List CoreParam) (env : ShadowEnv) : ShadowEnv :=
  ps.foldl (fun e p => (p.name, p.rangeBounds) :: e) env

private partial def collectTermIntervals (fnName : String) (env : ShadowEnv) : CoreTerm → List CoreIntRangeCheck
  | .lit _ _ | .var _ _ => []
  | .intSeal lo hi arg sp =>
      { fnName, env := flattenShadowedEnv env, term := .intSeal lo hi arg sp, span := sp } ::
      collectTermIntervals fnName env arg
  | .letBind nm init body rb _ _ =>
      let bnds := match rb with | some b => some b | none => evalIntervalForward env init
      collectTermIntervals fnName env init ++ collectTermIntervals fnName ((nm, bnds) :: env) body
  | .branch c t f _ =>
      collectTermIntervals fnName env c ++ collectTermIntervals fnName env t ++ collectTermIntervals fnName env f
  | .lam ps body _ => collectTermIntervals fnName (pushParams ps env) body
  | .app _ args _ => args.flatMap (collectTermIntervals fnName env)

private partial def termUsesVar (target : String) : CoreTerm → Bool
  | .lit _ _ => false
  | .var nm _ => nm == target
  | .letBind nm init body _ _ _ => termUsesVar target init || (nm != target && termUsesVar target body)
  | .branch c t f _ => termUsesVar target c || termUsesVar target t || termUsesVar target f
  | .lam ps body _ => !ps.any (·.name == target) && termUsesVar target body
  | .app _ args _ => args.any (termUsesVar target)
  | .intSeal _ _ a _ => termUsesVar target a

private partial def checkUnusedEffectsTerm (filePath : String) : CoreTerm → List DiagnosticIR
  | .lit _ _ | .var _ _ => []
  | .letBind nm init body _ isEff sp =>
      let here :=
        if isEff && !termUsesVar nm body then
          [{ filePath, code := "SOUNDTS_UNUSED_EFFECT",
             message := s!"`Effect` variable `{nm}` is never used (missing `yield*` or `return`).", span := sp }]
        else []
      checkUnusedEffectsTerm filePath init ++ here ++ checkUnusedEffectsTerm filePath body
  | .branch c t f _ =>
      checkUnusedEffectsTerm filePath c ++ checkUnusedEffectsTerm filePath t ++ checkUnusedEffectsTerm filePath f
  | .lam _ body _ => checkUnusedEffectsTerm filePath body
  | .app _ args _ => args.flatMap (checkUnusedEffectsTerm filePath)
  | .intSeal _ _ a _ => checkUnusedEffectsTerm filePath a

/-! ### 3. Unified `FiniteDomain` Witness & Exhaustive Enumeration (Bridging to Pillar 5) -/

/-- JS-faithful finite values for Phase 3 exhaustive enumeration (distinguishes `null`/`undefined`
    and preserves named record fields). -/
inductive FiniteVal where
  | null
  | undef
  | bool   (b : Bool)
  | int    (n : Int)
  | str    (s : String)
  | tuple  (elems : List FiniteVal)
  | record (fields : List (String × FiniteVal))
  deriving Repr, BEq

/-- Unified finite-domain witness shared by Phase 2 (`[T]` scoping) and Phase 3 (`verify`
    exhaustive enumeration), delegating integer span generation to Pillar 5 (`SoundTs.enumIntSpan`). -/
inductive FiniteDomain where
  | empty
  | singleton (v : FiniteVal)
  | bool
  | intRange  (lo hi : Int) (h : SoundTs.Interval.isValid53 ⟨lo, hi⟩)
  | union     (branches : List FiniteDomain)
  | product   (elems : List FiniteDomain)
  | record    (fields : List (String × FiniteDomain))

def FiniteDomain.cardinality : FiniteDomain → Nat
  | .empty            => 0
  | .singleton _      => 1
  | .bool             => 2
  | .intRange lo hi _ => (hi - lo).toNat + 1
  | .union bs         =>
      let rec goSum : List FiniteDomain → Nat
        | [] => 0
        | b :: rest => b.cardinality + goSum rest
      goSum bs
  | .product es       =>
      let rec goProd : List FiniteDomain → Nat
        | [] => 1
        | e :: rest => e.cardinality * goProd rest
      goProd es
  | .record fs        =>
      let rec goRec : List (String × FiniteDomain) → Nat
        | [] => 1
        | (_, d) :: rest => d.cardinality * goRec rest
      goRec fs

private def finiteIntSpan (lo : Int) (count : Nat) : List FiniteVal :=
  (SoundTs.enumIntSpan lo count).filterMap fun
    | .int n => some (.int n)
    | _      => none

/-- Computable complete enumeration of all runtime values inhabiting a `FiniteDomain`. -/
def FiniteDomain.enumerate : FiniteDomain → List FiniteVal
  | .empty            => []
  | .singleton v      => [v]
  | .bool             => [.bool false, .bool true]
  | .intRange lo hi _ => finiteIntSpan lo ((hi - lo).toNat + 1)
  | .union bs         => bs.flatMap FiniteDomain.enumerate
  | .product es       =>
      let rec prodAll : List FiniteDomain → List (List FiniteVal)
        | [] => [[]]
        | d :: ds => d.enumerate.flatMap fun v => (prodAll ds).map (v :: ·)
      (prodAll es).map .tuple
  | .record fs        =>
      let rec recAll : List (String × FiniteDomain) → List (List (String × FiniteVal))
        | [] => [[]]
        | (k, d) :: ds => d.enumerate.flatMap fun v => (recAll ds).map ((k, v) :: ·)
      (recAll fs).map .record

private def mkIntRangeDomain (lo hi : Int) : Option FiniteDomain :=
  if h : SoundTs.Interval.isValid53Bool ⟨lo, hi⟩ = true then
    let sz := (hi - lo).toNat + 1
    if sz <= finiteCardinalityLimit then
      some (.intRange lo hi ((SoundTs.Interval.isValid53Bool_iff ⟨lo, hi⟩).mp h))
    else none
  else none

private def isOpaquePredFreeBrand (mods : List CoreModule) (brandName : String) : Bool :=
  mods.any fun m => m.sealedDecls.any fun s => s.name == brandName && !s.hasPred

private def checkCappedSum (ds : List FiniteDomain) : Option FiniteDomain := do
  let _ ← ds.foldlM (fun acc d =>
    let n := acc + d.cardinality
    if n <= finiteCardinalityLimit then some n else none) 0
  some (.union ds)

private def checkCappedProd (ds : List FiniteDomain) : Option FiniteDomain :=
  if ds.any (·.cardinality == 0) then some .empty
  else do
    let _ ← ds.foldlM (fun acc d =>
      let n := acc * d.cardinality
      if n <= finiteCardinalityLimit then some n else none) 1
    some (.product ds)

private def checkCappedRecord (fs : List (String × FiniteDomain)) : Option FiniteDomain :=
  if fs.any (·.2.cardinality == 0) then some .empty
  else do
    let _ ← fs.foldlM (fun acc (_, d) =>
      let n := acc * d.cardinality
      if n <= finiteCardinalityLimit then some n else none) 1
    some (.record fs)

/-- Build a bounded `FiniteDomain` directly from unified `MiniTy` (zero duplicate type expansion!).
    Only predicate-free opaque `Sealed.private(name)` brands unwrap; predicate-bearing brands fail closed. -/
private partial def miniTyToFiniteDomain (mods : List CoreModule) : MiniTy → Option FiniteDomain
  | .never               => some .empty
  | .prim "null"         => some (.singleton .null)
  | .prim "undefined" | .prim "void" => some (.singleton .undef)
  | .prim "boolean"      => some .bool
  | .boolLit b           => some (.singleton (.bool b))
  | .strLit s            => some (.singleton (.str s))
  | .numLit _ (some n)   => some (.singleton (.int n))
  | .intRange _ lo hi    => mkIntRangeDomain lo hi
  | .sealed brands inner =>
      if !brands.isEmpty && brands.all (isOpaquePredFreeBrand mods) then miniTyToFiniteDomain mods inner
      else none
  | .union ms            => (ms.mapM (miniTyToFiniteDomain mods)).bind checkCappedSum
  | .tuple true true es  => (es.mapM (miniTyToFiniteDomain mods)).bind checkCappedProd
  | .record fs           =>
      if fs.isEmpty then none
      else (fs.mapM fun ((k, fty, _) : String × MiniTy × Bool) => (miniTyToFiniteDomain mods fty).map (k, ·)).bind checkCappedRecord
  | _                    => none

/-- Construct a bounded `FiniteDomain` witness (`cardinality ≤ 1024`) for all parameters of a `law`
    directly from its resolved `MiniTy` call signature (fail-closed on generic/infinite/overloaded laws). -/
def buildLawFiniteDomain (mods : List CoreModule) (lw : CoreLaw) : Option FiniteDomain := do
  match lw.fnTy with
  | some (.fn [(paramTys, _)]) =>
      let ds ← paramTys.mapM (miniTyToFiniteDomain mods)
      checkCappedProd ds
  | _ => none

/-! ### 4. Cross-Module Import DAG, IntRange, Brand Uniqueness, Transitive Axioms & `*.sig.ts` -/

private def canReach (edges : List (String × String)) (target : String) : Nat → List String → String → Bool
  | 0, _, _ => false
  | fuel + 1, visited, curr =>
      let ns := (edges.filter (·.1 == curr)).map (·.2)
      ns.any (· == target) ||
        ns.any fun nxt => !visited.any (· == nxt) && canReach edges target fuel (nxt :: visited) nxt

private def findCycleNodes (edges : List (String × String)) : List String :=
  let nodes := (edges.map (·.1)).eraseDups
  nodes.filter fun n => canReach edges n (nodes.length + 1) [n] n

private def checkCoreIntRanges (m : CoreModule) : List DiagnosticIR :=
  let declDiags := m.intRangeDecls.filterMap fun d =>
    if SoundTs.Interval.isValid53Bool ⟨d.lo, d.hi⟩ then none
    else some { filePath := m.filePath, code := "SOUNDTS_INVALID_INTRANGE",
                message := s!"`IntRange(\"{d.name}\", {d.lo}, {d.hi})` must satisfy -(2^53 - 1) <= min <= max <= 2^53 - 1.",
                span := d.span }
  let chks := m.bodies.flatMap fun b => collectTermIntervals b.name [] b.term
  let checkDiags := chks.filterMap fun chk =>
    match checkIntervalTerm chk with
    | .ok _      => none
    | .error msg => some { filePath := m.filePath, code := "SOUNDTS_INTRANGE_OVERFLOW_OR_BOUNDS", message := msg, span := chk.span }
  declDiags ++ checkDiags

private def checkCoreUnusedEffects (m : CoreModule) : List DiagnosticIR :=
  m.bodies.flatMap fun b => checkUnusedEffectsTerm m.filePath b.term

private def checkCoreDuplicateBrands (mods : List CoreModule) : List DiagnosticIR :=
  let allBrands := mods.flatMap fun m =>
    (m.sealedDecls.map fun s => (s.name, m.filePath, s.span)) ++
    (m.intRangeDecls.map fun r => (r.name, m.filePath, r.span))
  (allBrands.foldl (fun (seen, ds) (bName, fp, sp) =>
    match seen.find? (·.1 == bName) with
    | some (_, firstFp) =>
        (seen, ds ++ [{ filePath := fp, code := "SOUNDTS_DUPLICATE_BRAND_NAME",
                        message := s!"Brand name `\"{bName}\"` is already declared in `{firstFp}`; brand names must be unique across the project to prevent cross-module forgery.",
                        span := sp }])
    | none => ((bName, fp) :: seen, ds)) ([], [])).2

private def checkCoreModuleCycles (mods : List CoreModule) : List DiagnosticIR :=
  let edges := mods.flatMap fun m =>
    m.imports.filterMap fun imp =>
      if imp.resolvedFile.isEmpty || imp.resolvedKind != "sound-file" then none
      else some (m.filePath, imp.resolvedFile)
  (findCycleNodes edges).map fun fp =>
    { filePath := fp, code := "SOUNDTS_CIRCULAR_IMPORT",
      message := s!"Circular module import detected involving `{fp}`; module dependency graph must be acyclic.", span := {} }

private def reachableModules (mods : List CoreModule) (start : CoreModule) : List CoreModule :=
  let rec go (fuel : Nat) (visited : List String) (queue acc : List CoreModule) : List CoreModule :=
    match fuel, queue with
    | 0, _ | _, [] => acc
    | fuel + 1, curr :: rest =>
        -- C7: deduplicate via `visited` fold so repeated imports of the same file never burn BFS fuel!
        let (visited', newMods) := curr.imports.foldl (fun (vis, found) imp =>
          if imp.resolvedKind == "sound-file" && !imp.resolvedFile.isEmpty && !vis.any (· == imp.resolvedFile) then
            match mods.find? (·.filePath == imp.resolvedFile) with
            | some im => (im.filePath :: vis, found ++ [im])
            | none    => (vis, found)
          else (vis, found)) (visited, [])
        go fuel visited' (rest ++ newMods) (acc ++ newMods)
  go (mods.length + 1) [start.filePath] [start] [start]

def computeTransitiveAxioms (mods : List CoreModule) (m : CoreModule) : ModuleAxiomsIR :=
  let reach := reachableModules mods m
  let sealT := reach.flatMap fun r =>
    (r.sealedDecls.filter fun s => s.hasPred && s.usedUncheckedSeal).map fun s => s!"{s.name}.seal"
  let lawT := reach.flatMap fun r =>
    (r.lawDecls.filter fun l => (buildLawFiniteDomain mods l).isNone).map (·.name)
  let extE := reach.flatMap (·.externalNames)
  let waivers := reach.flatMap (·.waivers)
  { filePath := m.filePath
    isTargetFile := m.isTargetFile
    testingAxioms := (sealT ++ lawT).eraseDups
    externalAxioms := extE.eraseDups
    mutantWaivers := waivers.eraseDups
    externalStamps := m.externalStamps }

/-- Layer 0 + Layer 1 kernel check: returns ONLY diagnostics and certified per-module trust axioms.
    `*.sig.ts` text emission lives outside the TCB in Layer 2 (`siggen.ts`), gated by `SigGate`. -/
def runCheck (req : CheckRequestIR) : CheckResponseIR :=
  let results := req.files.map (elaborateFile req.typeTable)
  let elabDiags := results.flatMap (·.1)
  let coreMods := results.filterMap (·.2)
  let coreDiags :=
    coreMods.flatMap (fun m => checkCoreIntRanges m ++ checkCoreUnusedEffects m) ++
    checkCoreDuplicateBrands coreMods ++
    checkCoreModuleCycles coreMods
  let allDiags := elabDiags ++ coreDiags
  let axioms := coreMods.map (computeTransitiveAxioms coreMods)
  { ok := allDiags.isEmpty, diagnostics := allDiags, axioms }

private partial def collectFreeVarNames : CoreTerm → List String
  | .lit _ _ => []
  | .var nm _ => [nm]
  | .letBind nm init body _ _ _ => collectFreeVarNames init ++ (collectFreeVarNames body).filter (· != nm)
  | .branch c t f _ => collectFreeVarNames c ++ collectFreeVarNames t ++ collectFreeVarNames f
  | .lam ps body _ => (collectFreeVarNames body).filter fun n => !ps.any (·.name == n)
  | .app _ args _ => args.flatMap collectFreeVarNames
  | .intSeal _ _ a _ => collectFreeVarNames a

/-- Invoke Pillar 4's proved `SoundTs.isProvablyEquiv` directly on 7-ctor `CoreTerm` via `toVerifiedExpr?`. -/
def runEquiv (req : EquivRequestIR) : EquivResponseIR :=
  let names := (collectFreeVarNames req.lhs ++ collectFreeVarNames req.rhs).eraseDups
  match req.lhs.toVerifiedExpr? names, req.rhs.toVerifiedExpr? names with
  | .ok e1, .ok e2 => { provablyEquiv := SoundTs.isProvablyEquiv e1 e2 }
  | _, _           => { provablyEquiv := false }

def runGrammar : GrammarResponseIR :=
  { report := renderGrammarReport }

end SoundTs.Kernel
