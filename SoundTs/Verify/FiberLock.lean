import Residual.Algebra.SpecGraph
import SoundTs.Model.Cert
import SoundTs.Verify.Frame

/-!
  SoundTs/Verify/FiberLock.lean
  ==============================
  Layer 2 specification-fiber extraction and formal instantiation of
  `Residual.SpecGraph.fiber_refactor_no_rereview` over `LinkedProject` + `verifiedPipelineTool`
  (imports ONLY `Residual.Algebra.SpecGraph`, `SoundTs.Model.Cert`, and `SoundTs.Verify.Frame` —
  ZERO `Frontend`, `Ts`, `Cli`, `Lean`, or `Std`):

  1. Canonical de Bruijn alpha-normalized IR serializer (`canonicalTerm`, `canonicalPredRef`,
     `canonicalRefOf`, `canonicalRefParams`) over `Residual.Term` and structural `RefOf` types.
     Because SoundTS elaborates contracts and refinement predicates to closed `Residual.Term`s
     over `(params ++ impTys)`, canonical IR equality is invariant to local variable renamings
     while catching ANY weakening of `_Ens`, `_Req`, `Refined<T, pred>`, or helper predicates
     called inside them.
  2. Forgetful project specification extraction (`ProjectSpec`, `ModSpec`, `ContractSpec`,
     `EffSpec`, `extractProjectSpec`) consumed identically by both the Lean `SoundExtractor`
     theorem and `SoundTs/Cli/Manifest.lean` / `@sound-ts/cli --lock-spec`.
  3. Whole-project semantic guarantee bundle (`LinkedProject.allGuaranteesHold`) combining:
     - All exported contracts (`allExportContractsHold`),
     - All call-site & refinement-intro `CallObl`s at BOTH `ρ = Unit` (`callOblHolds`) and
       `ρ = tsEffTypeEnv` (`callOblHolds_eff`),
     - All `EffFnDecl` execution soundness (`ValBalanced ∧ ValPrefixSafe ∧ UsesOnly`),
     - Non-owner zero `.wrap` gate localization, and
     - Project-level `Secret` non-interference.
  4. Direct instantiation of frozen `Residual.SoundExtractor` (`projectSpecExtractor`) and
     `Residual.fiber_refactor_no_rereview` (`linkedProject_fiber_refactor_no_rereview`,
     `runFrameProject_all_proved_implies_pipeline_nil`, and
     `linkedProject_proved_fiber_refactor_no_rereview`), formally certifying that staying in the
     same `ProjectSpec` fiber with zero remaining `runFrameProject` residuals requires ZERO
     re-review of implementation bodies (`re-review needed: no`).

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Canonical De Bruijn IR Serializer for `Residual.Term` & Structural Refinements -/

def canonicalMemIdx : ∀ {Γ : List (RTy tsPrimSig)} {τ}, Mem (sig := tsPrimSig) τ Γ → Nat
  | _, _, .here    => 0
  | _, _, .there x => 1 + canonicalMemIdx x

private def canonicalLit : ∀ {b : TsBase}, TsLit b → String
  | .str,  .str s => s!"str({reprStr s})"
  | .big,  .big n => s!"big({n})"
  | .unit, .unit  => "unit"

/-- Check whether free de Bruijn index `k` occurs in a `Residual.Term` after pruning dead
    let-bindings (`app (lam body) rhs` where index 0 does not occur in `body`). -/
def termUsesVar : ∀ {pol : BoundaryPolicy} {m : Mod} {Γ τ},
    Nat → Term tsPrimSig pol m Γ τ → Bool
  | _, _, _, _, _, .litInt _          => false
  | _, _, _, _, _, .litBool _         => false
  | _, _, _, _, _, .lit _             => false
  | _, _, _, _, k, .prim1 _ e         => termUsesVar k e
  | _, _, _, _, k, .prim2 _ e₁ e₂     => termUsesVar k e₁ || termUsesVar k e₂
  | _, _, _, _, _, .pred1 op _        => Empty.elim op
  | _, _, _, _, k, .pred2 _ e₁ e₂     => termUsesVar k e₁ || termUsesVar k e₂
  | _, _, _, _, k, .addInt e₁ e₂      => termUsesVar k e₁ || termUsesVar k e₂
  | _, _, _, _, k, .eqInt e₁ e₂       => termUsesVar k e₁ || termUsesVar k e₂
  | _, _, _, _, k, .ltInt e₁ e₂       => termUsesVar k e₁ || termUsesVar k e₂
  | _, _, _, _, k, .var x             => canonicalMemIdx x == k
  | _, _, _, _, k, .pair e₁ e₂        => termUsesVar k e₁ || termUsesVar k e₂
  | _, _, _, _, k, .fst e             => termUsesVar k e
  | _, _, _, _, k, .snd e             => termUsesVar k e
  | _, _, _, _, k, .inl e             => termUsesVar k e
  | _, _, _, _, k, .inr e             => termUsesVar k e
  | _, _, _, _, k, .caseSum e l r     =>
      termUsesVar k e || termUsesVar (k + 1) l || termUsesVar (k + 1) r
  | _, _, _, _, _, .nil               => false
  | _, _, _, _, k, .cons h t          => termUsesVar k h || termUsesVar k t
  | _, _, _, _, k, .foldr s z xs      => termUsesVar k s || termUsesVar k z || termUsesVar k xs
  | _, _, _, _, k, .lam body          => termUsesVar (k + 1) body
  | _, _, _, _, k, .app (.lam body) a =>
      if termUsesVar 0 body then termUsesVar (k + 1) body || termUsesVar k a
      else termUsesVar (k + 1) body
  | _, _, _, _, k, .app f a           => termUsesVar k f || termUsesVar k a
  | _, _, _, _, k, .ite c t f         => termUsesVar k c || termUsesVar k t || termUsesVar k f
  | _, _, _, _, k, .wrap _ _ e        => termUsesVar k e
  | _, _, _, _, k, .trySeal _ _ _ e   => termUsesVar k e
  | _, _, _, _, k, .unwrap _ _ e      => termUsesVar k e

/-- Map a raw de Bruijn index through a binder liveness mask (`true` = kept, `false` = pruned dead let),
    compacting indices so unused `LetChain` bindings never perturb canonical term equality. -/
private def compactDeBruijnIdx : List Bool → Nat → Nat
  | [],          idx     => idx
  | true  :: _,  0       => 0
  | false :: _,  0       => 0
  | true  :: ms, idx + 1 => 1 + compactDeBruijnIdx ms idx
  | false :: ms, idx + 1 => compactDeBruijnIdx ms idx

private def canonicalTermAux {pol : BoundaryPolicy} {m : Mod} (liveMask : List Bool) :
    ∀ {Γ τ}, Term tsPrimSig pol m Γ τ → String
  | _, _, .litInt n          => s!"int({n})"
  | _, _, .litBool b         => if b then "true" else "false"
  | _, _, .lit c             => canonicalLit c
  | _, _, .prim1 op e        => s!"prim1({op.pretty},{canonicalTermAux liveMask e})"
  | _, _, .prim2 op e₁ e₂    => s!"prim2({op.pretty},{canonicalTermAux liveMask e₁},{canonicalTermAux liveMask e₂})"
  | _, _, .pred1 op _        => Empty.elim op
  | _, _, .pred2 op e₁ e₂    => s!"pred2({op.pretty},{canonicalTermAux liveMask e₁},{canonicalTermAux liveMask e₂})"
  | _, _, .addInt e₁ e₂      => s!"addInt({canonicalTermAux liveMask e₁},{canonicalTermAux liveMask e₂})"
  | _, _, .eqInt e₁ e₂       => s!"eqInt({canonicalTermAux liveMask e₁},{canonicalTermAux liveMask e₂})"
  | _, _, .ltInt e₁ e₂       => s!"ltInt({canonicalTermAux liveMask e₁},{canonicalTermAux liveMask e₂})"
  | _, _, .var x             => s!"#{compactDeBruijnIdx liveMask (canonicalMemIdx x)}"
  | _, _, .pair e₁ e₂        => s!"pair({canonicalTermAux liveMask e₁},{canonicalTermAux liveMask e₂})"
  | _, _, .fst e             => s!"fst({canonicalTermAux liveMask e})"
  | _, _, .snd e             => s!"snd({canonicalTermAux liveMask e})"
  | _, _, .inl e             => s!"inl({canonicalTermAux liveMask e})"
  | _, _, .inr e             => s!"inr({canonicalTermAux liveMask e})"
  | _, _, .caseSum e l r     =>
      s!"caseSum({canonicalTermAux liveMask e},{canonicalTermAux (true :: liveMask) l},{canonicalTermAux (true :: liveMask) r})"
  | _, _, .nil               => "nil"
  | _, _, .cons h t          => s!"cons({canonicalTermAux liveMask h},{canonicalTermAux liveMask t})"
  | _, _, .foldr s z xs      =>
      s!"foldr({canonicalTermAux liveMask s},{canonicalTermAux liveMask z},{canonicalTermAux liveMask xs})"
  | _, _, .lam body          => s!"lam({canonicalTermAux (true :: liveMask) body})"
  | _, _, .app (.lam body) a =>
      if termUsesVar 0 body then
        match body with
        | .var .here => canonicalTermAux liveMask a
        | _          => s!"let({canonicalTermAux liveMask a},{canonicalTermAux (true :: liveMask) body})"
      else
        canonicalTermAux (false :: liveMask) body
  | _, _, .app f a           => s!"app({canonicalTermAux liveMask f},{canonicalTermAux liveMask a})"
  | _, _, .ite c t f         =>
      s!"ite({canonicalTermAux liveMask c},{canonicalTermAux liveMask t},{canonicalTermAux liveMask f})"
  | _, _, .wrap tag _ e      => s!"wrap({reprStr tag},{canonicalTermAux liveMask e})"
  | _, _, .trySeal tag _ p e =>
      s!"trySeal({reprStr tag},{canonicalTermAux [] p},{canonicalTermAux liveMask e})"
  | _, _, .unwrap tag _ e    => s!"unwrap({reprStr tag},{canonicalTermAux liveMask e})"

/-- Canonical alpha-normalized, dead-let-pruned string encoding of an elaborated `Residual.Term`
    using pure de Bruijn indices (`#0`, `#1`, ...). Invariant to user local variable renamings and
    unreferenced top-level helpers, while capturing every helper actually invoked by a predicate. -/
def canonicalTerm {pol : BoundaryPolicy} {m : Mod} {Γ τ} (t : Term tsPrimSig pol m Γ τ) : String :=
  canonicalTermAux [] t

def canonicalPredRef {pol : BoundaryPolicy} {c : RTy tsPrimSig} (pr : PredRef pol c) : String :=
  s!"pred({reprStr pr.predMod},{reprStr pr.predName},{canonicalTerm pr.predTerm})"

private def canonicalPredList {pol : BoundaryPolicy} {c : RTy tsPrimSig}
    (ps : List (PredRef pol c)) : String :=
  "[" ++ String.intercalate "," (ps.map canonicalPredRef) ++ "]"

mutual
  def canonicalRefBase {pol : BoundaryPolicy} : ∀ {b : BaseTy}, RefBaseTy pol b → String
    | .str,        .str rs          => s!"str{canonicalPredList rs}"
    | .big,        .big rs          => s!"big{canonicalPredList rs}"
    | .bool,       .bool rs         => s!"bool{canonicalPredList rs}"
    | .strEnum ls, .strEnum _ rs    => s!"enum({String.intercalate "|" (ls.map reprStr)}){canonicalPredList rs}"
    | .list opt _, .list _ eb eo rs => s!"list({canonicalRefOpt opt eb eo}){canonicalPredList rs}"
    | .brand t _,  .brand _ inn rs  => s!"brand({reprStr t},{canonicalRefBase inn}){canonicalPredList rs}"
    | .record _,   .record fs rs    => s!"rec({canonicalRefFields fs}){canonicalPredList rs}"
    | .union d _,  .union _ vs rs   => s!"union({reprStr d},{canonicalRefVariants vs}){canonicalPredList rs}"
  termination_by b _ => (sizeOf b, 0)

  def canonicalRefFields {pol : BoundaryPolicy} :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → String
    | [], .nil => ""
    | (k, opt, _) :: _, .cons _ _ hb ho rest =>
        let head := s!"{reprStr k}:{canonicalRefOpt opt hb ho}"
        let tail := canonicalRefFields rest
        if tail.isEmpty then head else head ++ "," ++ tail
  termination_by fs _ => (sizeOf fs, 0)

  def canonicalRefVariants {pol : BoundaryPolicy} :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants pol vs → String
    | [], .nil => ""
    | (t, _) :: _, .cons _ rfs rest =>
        let head := s!"{reprStr t}:({canonicalRefFields rfs})"
        let tail := canonicalRefVariants rest
        if tail.isEmpty then head else head ++ "|" ++ tail
  termination_by vs _ => (sizeOf vs, 0)

  def canonicalRefOpt {pol : BoundaryPolicy} :
      ∀ (opt : Bool) {b : BaseTy}, RefBaseTy pol b → List (PredRef pol (optRTy opt b.toRTy)) → String
    | false, _, rb, o =>
        if o.isEmpty then canonicalRefBase rb
        else s!"({canonicalRefBase rb}){canonicalPredList o}"
    | true, _, rb, o =>
        s!"opt({canonicalRefBase rb}){canonicalPredList o}"
  termination_by _ b _ _ => (sizeOf b, 1)
end

def canonicalRefOf {pol : BoundaryPolicy} {d : DataTy} (r : RefOf pol d) : String :=
  canonicalRefOpt d.opt r.base r.optRefs

def canonicalRefParams {pol : BoundaryPolicy} :
    ∀ {ps : List DataTy}, RefParams pol ps → List String
  | [],      .nil          => []
  | _ :: _,  .cons r rest  => canonicalRefOf r :: canonicalRefParams rest

/-! ## 2. Cross-Module Spec-Closure & Forgetful `ProjectSpec` Extraction -/

/-- Push `.fst` through let-bindings and reduce `.fst (.pair x _) ↦ x` so projecting export `#r`
    from a module's `body` exposes only that export's body (with unused siblings pruned by
    `canonicalTerm`). -/
private def pushFst {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ a b}, Term tsPrimSig pol m Γ (.pair a b) → Term tsPrimSig pol m Γ a
  | _, _, _, .pair x _          => x
  | _, _, _, .app (.lam body) v => .app (.lam (pushFst body)) v
  | _, _, _, other              => .fst other

/-- Push `.snd` through let-bindings and reduce `.snd (.pair _ y) ↦ y`. -/
private def pushSnd {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ a b}, Term tsPrimSig pol m Γ (.pair a b) → Term tsPrimSig pol m Γ b
  | _, _, _, .pair _ y          => y
  | _, _, _, .app (.lam body) v => .app (.lam (pushSnd body)) v
  | _, _, _, other              => .snd other

/-- Project export `#r` from a module body `Term ... (exportsToRTy es)`, peeling enclosing
    `.pair` spines and pushing projections through `let`s. -/
private def projectExportBodyTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (r : Nat) → (es : List (String × ExportSig)) →
    Term tsPrimSig pol m Γ (exportsToRTy es) →
    Option (String × Σ τ : RTy tsPrimSig, Term tsPrimSig pol m Γ τ)
  | _,     [],             _ => none
  | 0,     (name, s) :: _, e => some (name, ⟨s.toRTy, pushFst e⟩)
  | r + 1, _ :: rest,      e => projectExportBodyTerm r rest (pushSnd e)

/-- Recognize `.snd^r (.var x)` pointing into `impTys` at `idx ≥ baseDepth`, returning
    `(depOffset, sndCount)`. -/
private def matchImpSndChain (baseDepth : Nat) :
    ∀ {pol : BoundaryPolicy} {m : Mod} {Γ τ}, Term tsPrimSig pol m Γ τ → Option (Nat × Nat)
  | _, _, _, _, .var x =>
      let idx := canonicalMemIdx x
      if idx ≥ baseDepth then some (idx - baseDepth, 0) else none
  | _, _, _, _, .snd e =>
      (matchImpSndChain baseDepth e).map fun (d, r) => (d, r + 1)
  | _, _, _, _, _ => none

/-- Collect all `(depOffset, Option exportIdx)` references into `impTys` (variables at de Bruijn
    index `≥ baseDepth`) that occur live inside a `Residual.Term` (skipping dead `let` bindings).
    `some r` records a direct projection `.fst (.snd^r (.var dep))`; `none` conservatively marks
    every export of `dep`. -/
private def collectImpRefs (baseDepth : Nat) :
    ∀ {pol : BoundaryPolicy} {m : Mod} {Γ τ}, Term tsPrimSig pol m Γ τ → List (Nat × Option Nat)
  | _, _, _, _, .litInt _          => []
  | _, _, _, _, .litBool _         => []
  | _, _, _, _, .lit _             => []
  | _, _, _, _, .prim1 _ e         => collectImpRefs baseDepth e
  | _, _, _, _, .prim2 _ e₁ e₂     => collectImpRefs baseDepth e₁ ++ collectImpRefs baseDepth e₂
  | _, _, _, _, .pred1 op _        => Empty.elim op
  | _, _, _, _, .pred2 _ e₁ e₂     => collectImpRefs baseDepth e₁ ++ collectImpRefs baseDepth e₂
  | _, _, _, _, .addInt e₁ e₂      => collectImpRefs baseDepth e₁ ++ collectImpRefs baseDepth e₂
  | _, _, _, _, .eqInt e₁ e₂       => collectImpRefs baseDepth e₁ ++ collectImpRefs baseDepth e₂
  | _, _, _, _, .ltInt e₁ e₂       => collectImpRefs baseDepth e₁ ++ collectImpRefs baseDepth e₂
  | _, _, _, _, .var x =>
      let idx := canonicalMemIdx x
      if idx ≥ baseDepth then [(idx - baseDepth, none)] else []
  | _, _, _, _, .pair e₁ e₂        => collectImpRefs baseDepth e₁ ++ collectImpRefs baseDepth e₂
  | _, _, _, _, .fst e =>
      match matchImpSndChain baseDepth e with
      | some (d, r) => [(d, some r)]
      | none        => collectImpRefs baseDepth e
  | _, _, _, _, .snd e             => collectImpRefs baseDepth e
  | _, _, _, _, .inl e             => collectImpRefs baseDepth e
  | _, _, _, _, .inr e             => collectImpRefs baseDepth e
  | _, _, _, _, .caseSum e l r     =>
      collectImpRefs baseDepth e ++ collectImpRefs (baseDepth + 1) l ++ collectImpRefs (baseDepth + 1) r
  | _, _, _, _, .nil               => []
  | _, _, _, _, .cons h t          => collectImpRefs baseDepth h ++ collectImpRefs baseDepth t
  | _, _, _, _, .foldr s z xs      =>
      collectImpRefs baseDepth s ++ collectImpRefs baseDepth z ++ collectImpRefs baseDepth xs
  | _, _, _, _, .lam body          => collectImpRefs (baseDepth + 1) body
  | _, _, _, _, .app (.lam body) a =>
      if termUsesVar 0 body then
        collectImpRefs baseDepth a ++ collectImpRefs (baseDepth + 1) body
      else
        collectImpRefs (baseDepth + 1) body
  | _, _, _, _, .app f a           => collectImpRefs baseDepth f ++ collectImpRefs baseDepth a
  | _, _, _, _, .ite c t f         =>
      collectImpRefs baseDepth c ++ collectImpRefs baseDepth t ++ collectImpRefs baseDepth f
  | _, _, _, _, .wrap _ _ e        => collectImpRefs baseDepth e
  | _, _, _, _, .trySeal _ _ _ e   => collectImpRefs baseDepth e
  | _, _, _, _, .unwrap _ _ e      => collectImpRefs baseDepth e

private def collectPredRefImpRefs (p : LinkedProject) {c : RTy tsPrimSig}
    (pr : PredRef p.pol c) : List (Fin p.numMods × Nat × Option Nat) :=
  match (List.finRange p.numMods).find? fun k => (p.dag.impl k).surface.modName == pr.predMod with
  | some k => (collectImpRefs 1 pr.predTerm).map fun (d, r?) => (k, d, r?)
  | none   => []

private def insertNatUnique (xs : List Nat) (n : Nat) : List Nat :=
  if xs.contains n then xs else xs ++ [n]

private def recordDepMark (p : LinkedProject) (marks : Array (List Nat))
    (src : Fin p.numMods) (depOffset : Nat) (expIdx? : Option Nat) : Array (List Nat) :=
  match (p.dag.deps src)[depOffset]? with
  | none => marks
  | some depMod =>
      let cur := marks.getD depMod.val []
      let updated := match expIdx? with
        | some r => insertNatUnique cur r
        | none   =>
            (List.range (p.dag.impl depMod).surface.exports.length).foldl insertNatUnique cur
      marks.setIfInBounds depMod.val updated

/-- Compute the transitive cross-module spec-reference closure across `p.dag` in reverse
    topological order (`numMods - 1` down to `0`). Whenever ANY contract (`_Req`, `_Ens`,
    `PredRef` in pure or `Eff` exports) invokes an imported helper from an upstream module `j`
    (directly or transitively through another spec-referenced helper), that export index is
    marked in `marks[j]` so its canonical body is locked inside `ProjectSpec`. -/
private def computeSpecRefMarks (p : LinkedProject) : Array (List Nat) := Id.run do
  let mut marks : Array (List Nat) := Array.replicate p.numMods []
  -- Pass 1: seed direct cross-module references from every contract & PredRef across all modules
  for i in List.finRange p.numMods do
    let cm := p.dag.impl i
    for (_, ⟨sig, ec⟩) in cm.contracts.exportContracts do
      for (d, r?) in collectImpRefs sig.params.length ec.req do
        marks := recordDepMark p marks i d r?
      for (d, r?) in collectImpRefs (1 + sig.params.length) ec.ens do
        marks := recordDepMark p marks i d r?
      for (srcMod, d, r?) in ec.paramRefs.collectPreds (collectPredRefImpRefs p) do
        marks := recordDepMark p marks srcMod d r?
      for (srcMod, d, r?) in ec.retRef.collectPreds (collectPredRefImpRefs p) do
        marks := recordDepMark p marks srcMod d r?
    for fn in cm.effFns.filter (·.isExported) do
      for (srcMod, d, r?) in fn.paramRefs.collectPreds (collectPredRefImpRefs p) do
        marks := recordDepMark p marks srcMod d r?
      for (srcMod, d, r?) in fn.retRef.collectPreds (collectPredRefImpRefs p) do
        marks := recordDepMark p marks srcMod d r?
  -- Pass 2: transitive closure down topological order (deps always have strictly smaller Fin index)
  for step in List.range p.numMods do
    let idx := p.numMods - 1 - step
    if h : idx < p.numMods then
      let i : Fin p.numMods := ⟨idx, h⟩
      let cm := p.dag.impl i
      let markedExps := marks.getD i.val []
      for expIdx in markedExps do
        match projectExportBodyTerm expIdx cm.surface.exports cm.body with
        | some (_, ⟨_, bodyT⟩) =>
            for (d, r?) in collectImpRefs 0 bodyT do
              marks := recordDepMark p marks i d r?
        | none => pure ()
  return marks

/-- Canonical extracted specification of one exported function contract (including Σ-refinements
    on parameters and return type, plus closed canonical IR of `_Req` and `_Ens`). -/
structure ContractSpec where
  fnName      : String
  sig         : FnSig
  hasReq      : Bool
  hasEns      : Bool
  reqIr       : String
  ensIr       : String
  paramRefsIr : List String
  retRefIr    : String
  deriving DecidableEq

/-- Canonical extracted specification of one exported algebraic-effect function (capability/resource
    row, `boundary` flag, data/cap/res signatures, Σ-refinements, and pure-public flag). -/
structure EffSpec where
  fnName        : String
  isBoundary    : Bool
  params        : List DataTy
  paramRefsIr   : List String
  retTy         : DataTy
  retRefIr      : String
  allowedCaps   : List String
  allowedRes    : List String
  capSpecs      : List CapSpec
  resSpecs      : List ResSpec
  allPurePublic : Bool
  deriving DecidableEq

/-- Canonical extracted specification of one verified SoundTS module. Internal unexported helper
    implementations are forgotten, while any exported helper transitively referenced by a contract
    or refinement predicate (`specReferencedExports`) is locked by its dead-let-pruned canonical
    body to close cross-module helper laundering. -/
structure ModSpec where
  modName               : Mod
  depNames              : List Mod
  exports               : List (String × ExportSig)
  exportedShapes        : List String
  exportedSecrets       : List String
  brands                : List BrandMeta
  secrets               : List Tag
  wrapGateTags          : List Tag
  contracts             : List ContractSpec
  effects               : List EffSpec
  specReferencedExports : List (String × String)
  deriving DecidableEq

/-- Canonical extracted specification of an entire `LinkedProject`. -/
structure ProjectSpec where
  brands  : List BrandMeta
  modules : List ModSpec
  deriving DecidableEq

private def wrapGateTag? {pol : BoundaryPolicy} : MultiOwnerGate tsPrimSig pol → Option Tag
  | .wrapSite tag _ => some tag
  | .trySealPred .. => none

/-- Extract the canonical `ModSpec` fiber of module `i` in `p` given precomputed transitive
    spec-reference marks `specMarks`. -/
private def extractModSpecWithMarks (p : LinkedProject) (specMarks : Array (List Nat))
    (i : Fin p.numMods) : ModSpec :=
  let cm := p.dag.impl i
  let sm := cm.surface
  let localBrands := p.brands.filter (fun b => b.owner == sm.modName)
  let exportedEffs := cm.effFns.filter (·.isExported)
  let effSecrets := exportedEffs.flatMap p.effFnSecretTags
  let secrets := dedupKeepFirst (p.collectSecretTags cm.base.expTy ++ effSecrets)
  let contracts : List ContractSpec := cm.contracts.exportContracts.map fun (fnName, ⟨sig, ec⟩) => {
    fnName      := fnName
    sig         := sig
    hasReq      := !ec.req.isLitTrue
    hasEns      := !ec.ens.isLitTrue
    reqIr       := canonicalTerm ec.req
    ensIr       := canonicalTerm ec.ens
    paramRefsIr := canonicalRefParams ec.paramRefs
    retRefIr    := canonicalRefOf ec.retRef
  }
  let effects : List EffSpec := exportedEffs.map fun fn => {
    fnName        := fn.fnName
    isBoundary    := fn.isBoundary
    params        := fn.paramTys
    paramRefsIr   := canonicalRefParams fn.paramRefs
    retTy         := fn.retTy
    retRefIr      := canonicalRefOf fn.retRef
    allowedCaps   := fn.allowedCaps
    allowedRes    := fn.allowedRes
    capSpecs      := fn.capSpecs
    resSpecs      := fn.resSpecs
    allPurePublic := fn.allPurePublic p.isOwnedTag
  }
  let wrapGateTags := dedupKeepFirst ((p.localWrapGates i).filterMap wrapGateTag?)
  let markedExps := specMarks.getD i.val []
  let specRefExports : List (String × String) :=
    (List.range sm.exports.length).filterMap fun r =>
      if markedExps.contains r then
        match projectExportBodyTerm r sm.exports cm.body with
        | some (expName, ⟨_, bodyT⟩) => some (expName, canonicalTerm bodyT)
        | none                       => none
      else none
  {
    modName               := sm.modName
    depNames              := sm.depNames
    exports               := sm.exports
    exportedShapes        := dedupKeepFirst sm.exportedShapes
    exportedSecrets       := dedupKeepFirst sm.exportedSecrets
    brands                := localBrands
    secrets               := secrets
    wrapGateTags          := wrapGateTags
    contracts             := contracts
    effects               := effects
    specReferencedExports := specRefExports
  }

/-- Extract the canonical `ModSpec` fiber of module `i` in `p` (closing over cross-module
    spec-referenced exports). -/
def extractModSpec (p : LinkedProject) (i : Fin p.numMods) : ModSpec :=
  extractModSpecWithMarks p (computeSpecRefMarks p) i

/-- Forgetful specification extraction `LinkedProject → ProjectSpec` closed over all
    cross-module helpers transitively referenced by contracts or refinements. -/
def extractProjectSpec (p : LinkedProject) : ProjectSpec :=
  let marks := computeSpecRefMarks p
  {
    brands  := p.brands
    modules := (List.finRange p.numMods).map (extractModSpecWithMarks p marks)
  }

/-! ## 3. Whole-Project Semantic Guarantees & `Residual.SoundExtractor` Instantiation -/

/-- Complete machine-checked semantic guarantee bundle for a `LinkedProject`:
    1. Every module's exported contracts hold (`allExportContractsHold`);
    2. Every call-site & refinement-intro `CallObl` holds at `ρ = Unit` (`callOblHolds`);
    3. Every `CallObl` holds at `ρ = tsEffTypeEnv` (`callOblHolds_eff` via `ρ`-independence);
    4. Every `EffFnDecl` satisfies balanced acquire/release, prefix safety, and static capability
       row containment (`ValBalanced ∧ ValPrefixSafe ∧ UsesOnly`);
    5. Every non-owner module introduces zero `.wrap` gates for tags it does not own;
    6. Project-level `Secret` non-interference holds unconditionally across all modules. -/
def LinkedProject.allGuaranteesHold (p : LinkedProject) : Prop :=
  (∀ k : Fin p.numMods,
    (p.dag.impl k).contracts.allExportContractsHold
      (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k)) ∧
  (∀ (k : Fin p.numMods), ∀ cobl ∈ (p.dag.impl k).contracts.callObls,
    p.callOblHolds k cobl) ∧
  (∀ (k : Fin p.numMods), ∀ cobl ∈ (p.dag.impl k).contracts.callObls,
    ∃ calleeDepEnvEff : SemEnv tsEffTypeEnv cobl.calleeImpTys,
      p.resolveCalleeDepEnvEff? k cobl = some calleeDepEnvEff ∧
      ∀ (paramEnvEff : SemEnv tsEffTypeEnv (cobl.paramTys.map DataTy.toRTy))
        (δEff : SemEnv tsEffTypeEnv cobl.gateΓ),
        cobl.paramRefs.allValidAt (p.resolvePredEnv k)
          (transportSemEnvNoVar (ρ₁ := tsEffTypeEnv) (ρ₂ := fun _ => Unit)
            (fun σ hσ => by rcases List.mem_map.mp hσ with ⟨d, _, rfl⟩; exact DataTy.toRTy_noVar d)
            paramEnvEff) = true →
        evalPath (ρ := tsEffTypeEnv) cobl.path (appendEnv paramEnvEff (p.evalDepEnvEff k)) = some δEff →
        denote (ρ := tsEffTypeEnv) cobl.calleeReq
          (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := tsEffTypeEnv) cobl.argsTerm δEff))
            calleeDepEnvEff) = true) ∧
  (∀ (k : Fin p.numMods), ∀ fn ∈ (p.dag.impl k).effFns,
    ∀ (args : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy))
      {out : ValOutcome TsVal} {tr : List (ValEvent String String TsVal)},
      ValExec (fn.evalEff (p.evalDepEnvEff k) args) out tr →
      ValBalanced tr ∧ ValPrefixSafe tr ∧
      (∀ name arg resp, ValEvent.ext name arg resp ∈ tr → name ∈ fn.allowedCaps) ∧
      (∀ r h, ValEvent.acquire r h ∈ tr → r ∈ fn.allowedRes) ∧
      (∀ r h, ValEvent.release r h ∈ tr → r ∈ fn.allowedRes)) ∧
  (∀ (k : Fin p.numMods),
    (∀ tag : Tag, p.ownerOf tag ≠ some (p.dag.impl k).base.modName) →
    p.localWrapGates k = []) ∧
  (∀ (root : Fin p.numMods),
    Rel (fun _ => Eq) (NegBoxRelSet p.isSecretTag)
      (exportsToRTy (p.dag.impl root).surface.exports) (p.eval root) (p.eval root))

theorem linkedProject_allGuarantees_of_contracts_and_calls (p : LinkedProject)
    (hContracts : ∀ k : Fin p.numMods,
      (p.dag.impl k).contracts.allExportContractsHold
        (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k))
    (hCalls : ∀ (k : Fin p.numMods), ∀ cobl ∈ (p.dag.impl k).contracts.callObls,
      p.callOblHolds k cobl) :
    p.allGuaranteesHold :=
  ⟨hContracts,
   hCalls,
   fun k cobl hc => p.callOblHolds_eff k cobl (hCalls k cobl hc),
   fun k fn _ args _ _ hExec => p.effFn_exec_sound k fn args hExec,
   fun k hNoOwn => linkedProject_non_owner_zero_wrap_gates p k hNoOwn,
   fun root => linkedProject_noninterference p root⟩

/-- Project-independent residual obligation element for `Residual.SoundExtractor`. -/
structure ClosedProjectObl where
  proj : LinkedProject
  obl  : ProjectObl proj

def ClosedProjectObl.holds (c : ClosedProjectObl) : Prop :=
  ProjectObl.holds c.proj c.obl

/-- Residual obligations remaining after running `verifiedPipelineTool`
    (`frameTool.comp projectWitnessTool`) over `p.allProjectObls`.
    When `verifiedPipelineTool` discharges all obligations (`residual? = some []`), this list
    is empty (`[]`). -/
def projectResidualObls (p : LinkedProject)
    (proposeReach : ReachProposer p)
    (proposeRefute : ProjectWitnessProposer p)
    (maxBranches : Nat := arithMaxBranches) : List ClosedProjectObl :=
  match (runAll (verifiedPipelineTool p proposeReach proposeRefute maxBranches).run p.allProjectObls).residual? with
  | some res => res.map fun o => ⟨p, o⟩
  | none     => p.allProjectObls.map fun o => ⟨p, o⟩

/-- **Instantiation of Frozen `Residual.SoundExtractor` for SoundTS (`projectSpecExtractor`)**:
    pairs forgetful `extractProjectSpec : LinkedProject → ProjectSpec` with the post-pipeline
    residual checklist (`projectResidualObls`) certified by `verifiedPipelineTool_apply_all_cert`
    and `linkedProject_allGuarantees_of_contracts_and_calls`. -/
def projectSpecExtractor
    (proposeReach : (p : LinkedProject) → ReachProposer p)
    (proposeRefute : (p : LinkedProject) → ProjectWitnessProposer p)
    (maxBranches : Nat := arithMaxBranches) :
    SoundExtractor ClosedProjectObl.holds LinkedProject ProjectSpec where
  extract p := extractProjectSpec p
  obligations p := projectResidualObls p (proposeReach p) (proposeRefute p) maxBranches
  satisfies p spec := extractProjectSpec p = spec ∧ p.allGuaranteesHold
  sound p := by
    constructor
    intro hAll
    refine ⟨rfl, ?_⟩
    dsimp only [projectResidualObls] at hAll
    cases hRes : (runAll (verifiedPipelineTool p (proposeReach p) (proposeRefute p) maxBranches).run
        p.allProjectObls).residual? with
    | some res =>
        rw [hRes] at hAll
        have hCert := verifiedPipelineTool_apply_all_cert p (proposeReach p) (proposeRefute p)
          res maxBranches hRes
        have hPair := hCert.sound (fun o ho => hAll ⟨p, o⟩ (List.mem_map_of_mem ho))
        exact linkedProject_allGuarantees_of_contracts_and_calls p hPair.1 hPair.2
    | none =>
        rw [hRes] at hAll
        have hPair := (linkedProject_all_project_cert p).sound
          (fun o ho => hAll ⟨p, o⟩ (List.mem_map_of_mem ho))
        exact linkedProject_allGuarantees_of_contracts_and_calls p hPair.1 hPair.2

/-! ## 4. Direct Instantiation of `Residual.fiber_refactor_no_rereview` & `runFrameProject` Bridge -/

/-- **General SoundTS Fiber-Refactor Theorem (`linkedProject_fiber_refactor_no_rereview`)**:
    direct corollary of frozen `Residual.fiber_refactor_no_rereview`.
    If a human has established `Goal` from `(spec, Γ₁)` once, ANY refactored project `p₂`
    staying in the same `ProjectSpec` fiber (`extractProjectSpec p₂ = spec`) without introducing
    post-`verifiedPipelineTool` residuals outside `Γ₁` automatically satisfies `Goal p₂` with
    ZERO re-review of implementation bodies. -/
theorem linkedProject_fiber_refactor_no_rereview
    (proposeReach : (p : LinkedProject) → ReachProposer p)
    (proposeRefute : (p : LinkedProject) → ProjectWitnessProposer p)
    (maxBranches : Nat := arithMaxBranches)
    (Goal : LinkedProject → Prop)
    (spec : ProjectSpec) (Γ₁ : List ClosedProjectObl)
    (hCheckedAxioms : AllHold ClosedProjectObl.holds Γ₁)
    (hCheckedSpec : ∀ p, extractProjectSpec p = spec ∧ p.allGuaranteesHold → Goal p)
    (p₂ : LinkedProject)
    (hSameSpec : extractProjectSpec p₂ = spec)
    (hNoNewResiduals : ∀ c ∈ projectResidualObls p₂ (proposeReach p₂) (proposeRefute p₂) maxBranches, c ∈ Γ₁) :
    Goal p₂ :=
  fiber_refactor_no_rereview
    (projectSpecExtractor proposeReach proposeRefute maxBranches)
    Goal spec Γ₁ hCheckedAxioms hCheckedSpec p₂ hSameSpec hNoNewResiduals

private theorem runAll_exact_nil_of_all_nil {α : Type} (f : α → Verdict α) :
    ∀ (os : List α), (∀ o ∈ os, f o = .exact []) → (runAll f os).residual? = some []
  | [], _ => rfl
  | o :: os, hAll => by
      have ho := hAll o (List.mem_cons_self ..)
      have ih := runAll_exact_nil_of_all_nil f os (fun x hx => hAll x (List.mem_cons_of_mem o hx))
      dsimp only [runAll]
      rw [ho]
      cases hRest : runAll f os with
      | exact ds =>
          rw [hRest] at ih
          dsimp only [Verdict.residual?] at ih
          have hEmpty : ds = [] := Option.some.inj ih
          subst hEmpty
          rfl
      | approx ds =>
          rw [hRest] at ih
          dsimp only [Verdict.residual?] at ih
          have hEmpty : ds = [] := Option.some.inj ih
          subst hEmpty
          rfl
      | refuted =>
          rw [hRest] at ih
          cases ih

/-- **Layer-2 `runFrameProject` → `verifiedPipelineTool` Empty-Residual Bridge**:
    if the O(n) CLI driver `runFrameProject` produces `.proved` for every obligation in every
    module of `p`, then `verifiedPipelineTool` produces `residual? = some []` (zero kernel
    residuals!). -/
theorem runFrameProject_all_proved_implies_pipeline_nil (p : LinkedProject)
    (proposeReach : ReachProposer p)
    (proposeRefute : ProjectWitnessProposer p)
    (maxBranches : Nat := arithMaxBranches)
    (hAllProved : ∀ (i : Fin p.numMods) (entry : Σ j : Fin p.numMods, ModFrameOutcomes p j),
      (runFrameProject p proposeReach maxBranches)[i.val]? = some entry →
      (∀ x ∈ entry.2.ensures, x.2 = .proved) ∧
      (∀ x ∈ entry.2.calls, x.2 = .proved)) :
    (runAll (verifiedPipelineTool p proposeReach proposeRefute maxBranches).run
      p.allProjectObls).residual? = some [] := by
  apply runAll_exact_nil_of_all_nil
  intro o ho
  rcases List.mem_flatten.mp ho with ⟨locList, hLocMem, hoLoc⟩
  rcases List.mem_map.mp hLocMem with ⟨i, _, rfl⟩
  have hGet := runFrameProject_getElem?_eq_evalFrameObl p proposeReach maxBranches i
  have hEntry := hAllProved i _ hGet
  have hFrameNil : (frameTool p proposeReach maxBranches).run o = .exact [] := by
    rcases List.mem_append.mp hoLoc with hEns | hCall
    · rcases List.mem_map.mp hEns with ⟨mobl, hMobl, rfl⟩
      have hOut : evalFrameObl p proposeReach maxBranches (.ensures i mobl) = .proved :=
        hEntry.1 ⟨mobl, evalFrameObl p proposeReach maxBranches (.ensures i mobl)⟩
          (List.mem_map_of_mem hMobl)
      simp [frameTool, hOut, FrameOutcome.toVerdict]
    · rcases List.mem_map.mp hCall with ⟨cobl, hCobl, rfl⟩
      have hOut : evalFrameObl p proposeReach maxBranches (.call i cobl) = .proved :=
        hEntry.2 ⟨cobl, evalFrameObl p proposeReach maxBranches (.call i cobl)⟩
          (List.mem_map_of_mem hCobl)
      simp [frameTool, hOut, FrameOutcome.toVerdict]
  simp [verifiedPipelineTool, Tool.comp, hFrameNil, runAll]

/-- **Crown-Jewel `[P]` Fiber-Refactor Theorem (`linkedProject_proved_fiber_refactor_no_rereview`)**:
    directly backs `sound-ts check --lock-spec` (`re-review needed: no`).
    If a human has reviewed `spec` once (`∀ p, extractProjectSpec p = spec ∧ p.allGuaranteesHold → Goal p`),
    and a refactored project `p₂` (even with completely rewritten function bodies, split/merged
    internal helpers, or changed internal control flow) has:
    1. `extractProjectSpec p₂ = spec` (same canonical `ProjectSpec` fiber), and
    2. `runFrameProject` returning `.proved` on every obligation of `p₂` (0 defects, 0 `[T]` residuals),
    then **`Goal p₂` holds unconditionally with ZERO re-review of `p₂`'s implementation bodies**! -/
theorem linkedProject_proved_fiber_refactor_no_rereview
    (proposeReach : (p : LinkedProject) → ReachProposer p)
    (proposeRefute : (p : LinkedProject) → ProjectWitnessProposer p)
    (maxBranches : Nat := arithMaxBranches)
    (Goal : LinkedProject → Prop)
    (spec : ProjectSpec)
    (hCheckedSpec : ∀ p, extractProjectSpec p = spec ∧ p.allGuaranteesHold → Goal p)
    (p₂ : LinkedProject)
    (hSameSpec : extractProjectSpec p₂ = spec)
    (hAllProved : ∀ (i : Fin p₂.numMods) (entry : Σ j : Fin p₂.numMods, ModFrameOutcomes p₂ j),
      (runFrameProject p₂ (proposeReach p₂) maxBranches)[i.val]? = some entry →
      (∀ x ∈ entry.2.ensures, x.2 = .proved) ∧
      (∀ x ∈ entry.2.calls, x.2 = .proved)) :
    Goal p₂ := by
  have hNil := runFrameProject_all_proved_implies_pipeline_nil p₂
    (proposeReach p₂) (proposeRefute p₂) maxBranches hAllProved
  exact linkedProject_fiber_refactor_no_rereview proposeReach proposeRefute maxBranches
    Goal spec [] (fun _ h => by cases h) hCheckedSpec p₂ hSameSpec
    (fun c hc => by
      dsimp only [projectResidualObls] at hc
      rw [hNil] at hc
      cases hc)

/-! ## 5. Per-Module Selective `[P]` Fiber-Refactor Theorem (No Project-Wide `[T]` Poisoning) -/

/-- Complete machine-checked semantic guarantee bundle for a single module `k : Fin p.numMods`
    in `p` (all exported contracts, `CallObl` at `ρ = Unit` & `ρ = tsEffTypeEnv`, `Eff` execution
    soundness, non-owner zero `.wrap` gates, and `Secret` non-interference). -/
def LinkedProject.moduleGuaranteesHold (p : LinkedProject) (k : Fin p.numMods) : Prop :=
  (p.dag.impl k).contracts.allExportContractsHold
    (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k) ∧
  (∀ cobl ∈ (p.dag.impl k).contracts.callObls, p.callOblHolds k cobl) ∧
  (∀ cobl ∈ (p.dag.impl k).contracts.callObls,
    ∃ calleeDepEnvEff : SemEnv tsEffTypeEnv cobl.calleeImpTys,
      p.resolveCalleeDepEnvEff? k cobl = some calleeDepEnvEff ∧
      ∀ (paramEnvEff : SemEnv tsEffTypeEnv (cobl.paramTys.map DataTy.toRTy))
        (δEff : SemEnv tsEffTypeEnv cobl.gateΓ),
        cobl.paramRefs.allValidAt (p.resolvePredEnv k)
          (transportSemEnvNoVar (ρ₁ := tsEffTypeEnv) (ρ₂ := fun _ => Unit)
            (fun σ hσ => by rcases List.mem_map.mp hσ with ⟨d, _, rfl⟩; exact DataTy.toRTy_noVar d)
            paramEnvEff) = true →
        evalPath (ρ := tsEffTypeEnv) cobl.path (appendEnv paramEnvEff (p.evalDepEnvEff k)) = some δEff →
        denote (ρ := tsEffTypeEnv) cobl.calleeReq
          (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := tsEffTypeEnv) cobl.argsTerm δEff))
            calleeDepEnvEff) = true) ∧
  (∀ fn ∈ (p.dag.impl k).effFns,
    ∀ (args : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy))
      {out : ValOutcome TsVal} {tr : List (ValEvent String String TsVal)},
      ValExec (fn.evalEff (p.evalDepEnvEff k) args) out tr →
      ValBalanced tr ∧ ValPrefixSafe tr ∧
      (∀ name arg resp, ValEvent.ext name arg resp ∈ tr → name ∈ fn.allowedCaps) ∧
      (∀ r h, ValEvent.acquire r h ∈ tr → r ∈ fn.allowedRes) ∧
      (∀ r h, ValEvent.release r h ∈ tr → r ∈ fn.allowedRes)) ∧
  ((∀ tag : Tag, p.ownerOf tag ≠ some (p.dag.impl k).base.modName) →
    p.localWrapGates k = []) ∧
  Rel (fun _ => Eq) (NegBoxRelSet p.isSecretTag)
    (exportsToRTy (p.dag.impl k).surface.exports) (p.eval k) (p.eval k)

/-- Obligations belonging to modules selected by `sel : Mod → Bool`. -/
def LinkedProject.selectedModulesObls (p : LinkedProject) (sel : Mod → Bool) : List (ProjectObl p) :=
  ((List.finRange p.numMods).filter fun i => sel (p.dag.impl i).surface.modName).flatMap
    (fun i => p.localProjectObls i)

theorem linkedProject_selected_modules_cert (p : LinkedProject) (sel : Mod → Bool) :
    Cert (ProjectObl.holds p) (p.selectedModulesObls sel)
      (∀ k : Fin p.numMods, sel (p.dag.impl k).surface.modName = true → p.moduleGuaranteesHold k) := by
  refine ⟨fun hAll k hSel => ?_⟩
  have hMemFilt : k ∈ (List.finRange p.numMods).filter (fun i => sel (p.dag.impl i).surface.modName) :=
    List.mem_filter.mpr ⟨List.mem_finRange k, hSel⟩
  have hLoc : ∀ o ∈ p.localProjectObls k, ProjectObl.holds p o := fun o ho =>
    hAll o (List.mem_flatMap.mpr ⟨k, hMemFilt, ho⟩)
  have hContracts :
      (p.dag.impl k).contracts.allExportContractsHold
        (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k) :=
    (linkedProject_contracts_cert p k).sound fun o ho =>
      hLoc o (List.mem_append_left _ ho)
  have hCalls : ∀ cobl ∈ (p.dag.impl k).contracts.callObls, p.callOblHolds k cobl := fun cobl hc =>
    hLoc (.call k cobl) (List.mem_append_right _ (List.mem_map_of_mem hc))
  exact ⟨hContracts,
         hCalls,
         fun cobl hc => p.callOblHolds_eff k cobl (hCalls cobl hc),
         fun fn _ args _ _ hExec => p.effFn_exec_sound k fn args hExec,
         fun hNoOwn => linkedProject_non_owner_zero_wrap_gates p k hNoOwn,
         linkedProject_noninterference p k⟩

/-- Post-pipeline residual obligations restricted to the selected modules `sel : Mod → Bool`. -/
def selectedModulesResidualObls (p : LinkedProject) (sel : Mod → Bool)
    (proposeReach : ReachProposer p)
    (proposeRefute : ProjectWitnessProposer p)
    (maxBranches : Nat := arithMaxBranches) : List ClosedProjectObl :=
  match (runAll (verifiedPipelineTool p proposeReach proposeRefute maxBranches).run
    (p.selectedModulesObls sel)).residual? with
  | some res => res.map fun o => ⟨p, o⟩
  | none     => (p.selectedModulesObls sel).map fun o => ⟨p, o⟩

/-- **Per-Module Selective `Residual.SoundExtractor` (`selectedModulesSpecExtractor`)**:
    locks the full `ProjectSpec` fiber (preserving cross-module spec closure) while restricting
    residual obligations strictly to modules selected by `sel : Mod → Bool` so unrelated `[T]`
    modules never poison `[P]` modules' fiber-refactor guarantees. -/
def selectedModulesSpecExtractor (sel : Mod → Bool)
    (proposeReach : (p : LinkedProject) → ReachProposer p)
    (proposeRefute : (p : LinkedProject) → ProjectWitnessProposer p)
    (maxBranches : Nat := arithMaxBranches) :
    SoundExtractor ClosedProjectObl.holds LinkedProject ProjectSpec where
  extract p := extractProjectSpec p
  obligations p := selectedModulesResidualObls p sel (proposeReach p) (proposeRefute p) maxBranches
  satisfies p spec :=
    extractProjectSpec p = spec ∧
    ∀ k : Fin p.numMods, sel (p.dag.impl k).surface.modName = true → p.moduleGuaranteesHold k
  sound p := by
    constructor
    intro hAll
    refine ⟨rfl, ?_⟩
    dsimp only [selectedModulesResidualObls] at hAll
    cases hRes : (runAll (verifiedPipelineTool p (proposeReach p) (proposeRefute p) maxBranches).run
        (p.selectedModulesObls sel)).residual? with
    | some res =>
        rw [hRes] at hAll
        have hCert := (verifiedPipelineTool p (proposeReach p) (proposeRefute p) maxBranches).applyCert
          (linkedProject_selected_modules_cert p sel) hRes
        exact hCert.sound (fun o ho => hAll ⟨p, o⟩ (List.mem_map_of_mem ho))
    | none =>
        rw [hRes] at hAll
        exact (linkedProject_selected_modules_cert p sel).sound
          (fun o ho => hAll ⟨p, o⟩ (List.mem_map_of_mem ho))

/-- **Per-Module Selective `[P]` Fiber-Refactor Theorem (`linkedProject_proved_modules_fiber_refactor_no_rereview`)**:
    direct instantiation of frozen `Residual.SpecGraph.fiber_refactor_no_rereview` for mixed `[P]`/`[T]`
    projects. If `extractProjectSpec p₂ = spec` and `runFrameProject` proves every obligation in
    each selected module `sel modName = true`, then ALL semantic guarantees of those `[P]` modules
    hold unconditionally with ZERO body re-review of those modules — even when unselected modules
    contain `[T]` kernel residuals! -/
theorem linkedProject_proved_modules_fiber_refactor_no_rereview
    (sel : Mod → Bool)
    (proposeReach : (p : LinkedProject) → ReachProposer p)
    (proposeRefute : (p : LinkedProject) → ProjectWitnessProposer p)
    (maxBranches : Nat := arithMaxBranches)
    (Goal : LinkedProject → Prop)
    (spec : ProjectSpec)
    (hCheckedSpec : ∀ p,
      extractProjectSpec p = spec ∧
      (∀ k : Fin p.numMods, sel (p.dag.impl k).surface.modName = true → p.moduleGuaranteesHold k) →
      Goal p)
    (p₂ : LinkedProject)
    (hSameSpec : extractProjectSpec p₂ = spec)
    (hSelProved : ∀ (i : Fin p₂.numMods) (entry : Σ j : Fin p₂.numMods, ModFrameOutcomes p₂ j),
      sel (p₂.dag.impl i).surface.modName = true →
      (runFrameProject p₂ (proposeReach p₂) maxBranches)[i.val]? = some entry →
      (∀ x ∈ entry.2.ensures, x.2 = .proved) ∧
      (∀ x ∈ entry.2.calls, x.2 = .proved)) :
    Goal p₂ := by
  have hNil :
      (runAll (verifiedPipelineTool p₂ (proposeReach p₂) (proposeRefute p₂) maxBranches).run
        (p₂.selectedModulesObls sel)).residual? = some [] := by
    apply runAll_exact_nil_of_all_nil
    intro o ho
    rcases List.mem_flatMap.mp ho with ⟨i, hFilt, hoLoc⟩
    have hSelI : sel (p₂.dag.impl i).surface.modName = true := (List.mem_filter.mp hFilt).2
    have hGet := runFrameProject_getElem?_eq_evalFrameObl p₂ (proposeReach p₂) maxBranches i
    have hEntry := hSelProved i _ hSelI hGet
    have hFrameNil : (frameTool p₂ (proposeReach p₂) maxBranches).run o = .exact [] := by
      rcases List.mem_append.mp hoLoc with hEns | hCall
      · rcases List.mem_map.mp hEns with ⟨mobl, hMobl, rfl⟩
        have hOut : evalFrameObl p₂ (proposeReach p₂) maxBranches (.ensures i mobl) = .proved :=
          hEntry.1 ⟨mobl, evalFrameObl p₂ (proposeReach p₂) maxBranches (.ensures i mobl)⟩
            (List.mem_map_of_mem hMobl)
        simp [frameTool, hOut, FrameOutcome.toVerdict]
      · rcases List.mem_map.mp hCall with ⟨cobl, hCobl, rfl⟩
        have hOut : evalFrameObl p₂ (proposeReach p₂) maxBranches (.call i cobl) = .proved :=
          hEntry.2 ⟨cobl, evalFrameObl p₂ (proposeReach p₂) maxBranches (.call i cobl)⟩
            (List.mem_map_of_mem hCobl)
        simp [frameTool, hOut, FrameOutcome.toVerdict]
    simp [verifiedPipelineTool, Tool.comp, hFrameNil, runAll]
  exact fiber_refactor_no_rereview
    (selectedModulesSpecExtractor sel proposeReach proposeRefute maxBranches)
    Goal spec [] (fun _ h => by cases h) hCheckedSpec p₂ hSameSpec
    (fun c hc => by
      dsimp only [selectedModulesSpecExtractor, selectedModulesResidualObls] at hc
      rw [hNil] at hc
      cases hc)

end SoundTs
