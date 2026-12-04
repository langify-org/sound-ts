import Residual.Bridge.ContractBridge
import SoundTs.Model.Types

/-!
  SoundTs/Model/Contract.lean
  ============================
  Trusted formal contract model for SoundTS (Layer 1 — imports ONLY `Residual.Bridge.ContractBridge`
  and `SoundTs.Model.Types`; `Types.lean` MUST NOT import `Contract.lean` so contracts remain
  completely erasure-invisible to `Types.toRTy` and intensional 2-bit abstract types):

  - `ExportContract`: syntactic `req` / `ens` pair in `Residual.Term` over `params ++ impTys`
    and semantic satisfaction `ExportContract.satisfiedAt`, linked to `Residual.FnContract`
    and `Residual.ScopedObl.ofFnBody`.
  - `ModObl`: `ensures`-only postcondition obligation wrapping `Residual.ScopedObl` with
    parameter metadata (1-to-1 with `ModContractInfo.SoundFor`).
  - `CallObl`: unified `callRequires` obligation covering BOTH same-module (`calleeDepIdx? = none`)
    and cross-module (`calleeDepIdx? = some k`) call sites, evaluating caller path/arguments in
    `callerMod` and callee `requires` natively in `calleeMod` (with `calleeMod`'s own `impTys`
    and `BoundaryPolicy` permissions) via `CallObl.evalAt`.
  - `ModContractInfo`: parallel per-module contract table (`exportContracts`, `localObls`,
    `callObls`), semantic postcondition predicate `allExportContractsHold`, soundness
    predicate `SoundFor`, and proof-carrying hooks (`ensuresOblFor`, `ensuresLinked`).

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Function Type Bridge (`paramsToRTy` ↔ `Residual.arrs`) -/

/-- `paramsToRTy` coincides with `Residual.arrs` over erased parameter types. -/
theorem paramsToRTy_eq_arrs (ps : List DataTy) (ret : RTy tsPrimSig) :
    paramsToRTy ps ret = arrs (ps.map DataTy.toRTy) ret := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp [paramsToRTy, arrs, ih]

/-- `FnSig.toRTy` coincides with `Residual.arrs` over erased parameter types and return type. -/
theorem FnSig.toRTy_eq_arrs (sig : FnSig) :
    sig.toRTy = arrs (sig.params.map DataTy.toRTy) sig.ret.toRTy :=
  paramsToRTy_eq_arrs sig.params sig.ret.toRTy

private theorem eq_rec_symm_cancel {α : Sort u} {P : α → Sort v} {a b : α} (h : a = b) (x : P b) :
    h ▸ (h.symm ▸ x) = x := by
  cases h; rfl

/-! ## 2. Export Contracts -/

/-- Syntactic precondition/postcondition contract attached to an exported function of signature `sig`
    inside module `m` with linked import context `impTys`. -/
structure ExportContract (pol : BoundaryPolicy) (m : Mod)
    (impTys : List (RTy tsPrimSig)) (sig : FnSig) where
  req : Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) .bool
  ens : Term tsPrimSig pol m (sig.ret.toRTy :: (sig.params.map DataTy.toRTy ++ impTys)) .bool

/-- Trivial export contract (`requires: true`, `ensures: true`). -/
def ExportContract.trivial {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig} :
    ExportContract pol m impTys sig where
  req := .litBool true
  ens := .litBool true

/-- Lift a closed-dependency `Residual.FnContract` into an `ExportContract` by weakening over `impTys`. -/
def ExportContract.ofFnContract {pol : BoundaryPolicy} {m : Mod}
    (impTys : List (RTy tsPrimSig)) {sig : FnSig}
    (c : FnContract tsPrimSig pol m (sig.params.map DataTy.toRTy) sig.ret.toRTy) :
    ExportContract pol m impTys sig where
  req := c.req.weakenRight impTys
  ens := c.ens.weakenRight impTys

/-- Semantic satisfaction of an `ExportContract` by a denoted function `f` at linked dependency
    environment `depEnv`. -/
def ExportContract.satisfiedAt {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (ec : ExportContract pol m impTys sig)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (f : SemTy (fun _ => Unit) sig.toRTy) : Prop :=
  ∀ (γ : SemEnv (fun _ => Unit) (sig.params.map DataTy.toRTy)),
    denote (ρ := fun _ => Unit) ec.req (appendEnv γ depEnv) = true →
    denote (ρ := fun _ => Unit) ec.ens
      (evalAppEnv (sig.toRTy_eq_arrs ▸ f) γ, appendEnv γ depEnv) = true

theorem ExportContract.trivial_satisfiedAt {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (f : SemTy (fun _ => Unit) sig.toRTy) :
    (ExportContract.trivial (pol := pol) (m := m) (impTys := impTys) (sig := sig)).satisfiedAt depEnv f :=
  fun _ _ => rfl

theorem ExportContract.ofFnContract_satisfiedAt_iff {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (c : FnContract tsPrimSig pol m (sig.params.map DataTy.toRTy) sig.ret.toRTy)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (f : SemTy (fun _ => Unit) sig.toRTy) :
    (ExportContract.ofFnContract impTys c).satisfiedAt depEnv f ↔
      c.satisfiedBy (fun _ => Unit) (sig.toRTy_eq_arrs ▸ f) := by
  constructor
  · intro h γ hReq
    have hReq' : denote (ρ := fun _ => Unit) (c.req.weakenRight impTys) (appendEnv γ depEnv) = true := by
      rwa [denote_weakenRight]
    have hEns := h γ hReq'
    have hEq := denote_weakenRight (ρ := fun _ => Unit) c.ens
      (evalAppEnv (sig.toRTy_eq_arrs ▸ f) γ, γ) depEnv
    dsimp [appendEnv] at hEq
    dsimp [ExportContract.ofFnContract] at hEns
    rwa [hEq] at hEns
  · intro h γ hReq
    dsimp [ExportContract.ofFnContract] at hReq ⊢
    rw [denote_weakenRight] at hReq
    have hEns := h γ hReq
    have hEq := denote_weakenRight (ρ := fun _ => Unit) c.ens
      (evalAppEnv (sig.toRTy_eq_arrs ▸ f) γ, γ) depEnv
    dsimp [appendEnv] at hEq
    rwa [hEq]

/-- Build the postcondition `ScopedObl` directly from an `ExportContract` and function body
    living in context `sig.params.map DataTy.toRTy ++ impTys`. -/
def ExportContract.ensuresObl {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (ec : ExportContract pol m impTys sig)
    (body : Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) sig.ret.toRTy) :
    ScopedObl tsPrimSig pol impTys where
  m      := m
  paramΓ := sig.params.map DataTy.toRTy
  gateΓ  := sig.ret.toRTy :: (sig.params.map DataTy.toRTy ++ impTys)
  path   := .assumeTrue ec.req (.bindLet body .nil)
  check  := ec.ens

theorem ExportContract.ensuresObl_holdsAt_iff {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (ec : ExportContract pol m impTys sig)
    (body : Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) sig.ret.toRTy)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (f : SemTy (fun _ => Unit) sig.toRTy)
    (hf : ∀ γ, evalAppEnv (sig.toRTy_eq_arrs ▸ f) γ =
          denote (ρ := fun _ => Unit) body (appendEnv γ depEnv)) :
    (ec.ensuresObl body).holdsAt (fun _ => Unit) depEnv ↔ ec.satisfiedAt depEnv f := by
  constructor
  · intro h γ hReq
    have hp : evalPath (ρ := fun _ => Unit) (ec.ensuresObl body).path (appendEnv γ depEnv) =
        some (denote (ρ := fun _ => Unit) body (appendEnv γ depEnv), appendEnv γ depEnv) := by
      dsimp [ExportContract.ensuresObl, evalPath]
      rw [hReq]; rfl
    have hCheck := h γ _ hp
    dsimp [ExportContract.ensuresObl] at hCheck
    rw [hf γ]
    exact hCheck
  · intro h γ δ hp
    dsimp [ExportContract.ensuresObl, evalPath] at hp
    cases hReq : denote (ρ := fun _ => Unit) ec.req (appendEnv γ depEnv) with
    | false => rw [hReq] at hp; cases hp
    | true =>
      simp only [hReq, ↓reduceIte] at hp
      cases Option.some.inj hp
      have hSat := h γ hReq
      rw [hf γ] at hSat
      exact hSat

/-- Specialization connecting `ExportContract.ofFnContract` directly to `Residual.ScopedObl.ofFnBody_holdsAt_iff`. -/
theorem ExportContract.ofFnContract_ensuresObl_holdsAt_iff {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (c : FnContract tsPrimSig pol m (sig.params.map DataTy.toRTy) sig.ret.toRTy)
    (body : Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) sig.ret.toRTy)
    (depEnv : SemEnv (fun _ => Unit) impTys) :
    ((ExportContract.ofFnContract impTys c).ensuresObl body).holdsAt
      (fun _ => Unit) depEnv ↔
    (ExportContract.ofFnContract impTys c).satisfiedAt depEnv
      (sig.toRTy_eq_arrs.symm ▸
        curryEnv (fun γ => denote (ρ := fun _ => Unit) body (appendEnv γ depEnv))) := by
  rw [ExportContract.ofFnContract_satisfiedAt_iff, eq_rec_symm_cancel]
  exact ScopedObl.ofFnBody_holdsAt_iff c body depEnv

/-! ## 3. Module `ensures` (`ModObl`), Unified `callRequires` (`CallObl`) & `ModContractInfo` -/

/-- Convert a right-nested argument tuple of type `SemTy _ (paramsTupleRTy ps)` into an
    argument telescope `SemEnv _ (ps.map DataTy.toRTy)`. -/
def tupleToEnv :
    (ps : List DataTy) → SemTy (fun _ => Unit) (paramsTupleRTy ps) →
    SemEnv (fun _ => Unit) (ps.map DataTy.toRTy)
  | [],      ()      => ()
  | _ :: ps, (a, rs) => (a, tupleToEnv ps rs)

/-- Module-scoped `ensures` postcondition obligation packaging `Residual.ScopedObl` with
    human-readable parameter metadata (1-to-1 with `ModContractInfo.SoundFor`). -/
structure ModObl (pol : BoundaryPolicy) (impTys : List (RTy tsPrimSig)) where
  fnName     : String
  paramNames : List String
  paramTys   : List DataTy
  obl        : ScopedObl tsPrimSig pol impTys
  hParamΓ    : obl.paramΓ = paramTys.map DataTy.toRTy

/-- Bind a linked dependency environment onto a `ModObl` to obtain a concrete `Residual.FixedEnvObl`. -/
def ModObl.toFixedEnvObl {pol : BoundaryPolicy} {impTys : List (RTy tsPrimSig)}
    (mobl : ModObl pol impTys) (depEnv : SemEnv (fun _ => Unit) impTys) :
    FixedEnvObl tsPrimSig pol (fun _ => Unit) where
  depΓ   := impTys
  depEnv := depEnv
  obl    := mobl.obl

/-- Unified `callRequires` obligation (call-site contract-discipline blame check over total
    semantics, covering BOTH same-module and cross-module calls):
    - `calleeDepIdx? = none`: same-module call (`calleeMod = callerMod`, `calleeImpTys = callerImpTys`);
    - `calleeDepIdx? = some k`: cross-module call to upstream module `k`.
    Evaluates the caller's path telescope and call arguments in `callerMod` (under `callerImpTys`),
    and evaluates the callee's `requires` predicate natively in `calleeMod` (under `calleeImpTys`
    and `calleeMod`'s own `BoundaryPolicy` permissions) with zero variable shifting. -/
structure CallObl (pol : BoundaryPolicy) (callerImpTys : List (RTy tsPrimSig)) where
  callerMod     : Mod
  fnName        : String
  paramNames    : List String
  paramTys      : List DataTy
  gateΓ         : List (RTy tsPrimSig)
  path          : PathFrame tsPrimSig pol callerMod (paramTys.map DataTy.toRTy ++ callerImpTys) gateΓ
  calleeMod     : Mod
  calleeDepIdx? : Option Nat
  calleeName    : String
  calleeParams  : List DataTy
  calleeImpTys  : List (RTy tsPrimSig)
  argsTerm      : Term tsPrimSig pol callerMod gateΓ (paramsTupleRTy calleeParams)
  calleeReq     : Term tsPrimSig pol calleeMod (calleeParams.map DataTy.toRTy ++ calleeImpTys) .bool

/-- Computable single-input evaluator for `CallObl`, plugging directly into
    `Residual.checkFiniteDomain` and `Residual.EvalHolds`:
    - `none`: caller path unreachable / precondition false at `paramEnv`;
    - `some true`: call site reached and callee `requires` holds;
    - `some false`: call site reached and callee `requires` is violated. -/
def CallObl.evalAt {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CallObl pol callerImpTys)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys)
    (paramEnv : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy)) : Option Bool :=
  (evalPath (ρ := fun _ => Unit) cobl.path (appendEnv paramEnv callerDepEnv)).map fun δ =>
    denote (ρ := fun _ => Unit) cobl.calleeReq
      (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := fun _ => Unit) cobl.argsTerm δ))
        calleeDepEnv)

/-- Semantic validity of a `CallObl` at caller dependency environment `callerDepEnv` and
    callee dependency environment `calleeDepEnv`. -/
def CallObl.holdsAt {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CallObl pol callerImpTys)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys) : Prop :=
  ∀ (paramEnv : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy))
    (δ : SemEnv (fun _ => Unit) cobl.gateΓ),
    evalPath (ρ := fun _ => Unit) cobl.path (appendEnv paramEnv callerDepEnv) = some δ →
    denote (ρ := fun _ => Unit) cobl.calleeReq
      (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := fun _ => Unit) cobl.argsTerm δ))
        calleeDepEnv) = true

theorem CallObl.holdsAt_iff_eval {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CallObl pol callerImpTys)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys) :
    cobl.holdsAt callerDepEnv calleeDepEnv ↔
      EvalHolds (cobl.evalAt callerDepEnv calleeDepEnv) := by
  constructor
  · intro h γ
    dsimp [CallObl.evalAt]
    cases hp : evalPath (ρ := fun _ => Unit) cobl.path (appendEnv γ callerDepEnv) with
    | none => trivial
    | some δ => exact h γ δ hp
  · intro h γ δ hp
    have hγ := h γ
    dsimp [CallObl.evalAt] at hγ
    rw [hp] at hγ
    exact hγ

/-- Parallel contract metadata aligned with `surface.exports`, completely invisible to `Types.toRTy`:
    - `exportContracts`: per-export syntactic `req`/`ens` contracts;
    - `localObls`: 100% `ensures`-only postcondition obligations (matching `SoundFor` 1-to-1);
    - `callObls`: unified `callRequires` call-site blame obligations (same-module & cross-module). -/
structure ModContractInfo (pol : BoundaryPolicy) (surface : ModSurfaceMeta)
    (impTys : List (RTy tsPrimSig)) where
  exportContracts : List (String × Σ sig : FnSig, ExportContract pol surface.modName impTys sig)
  localObls       : List (ModObl pol impTys)
  callObls        : List (CallObl pol impTys) := []

/-- Empty contract table (zero export contracts, zero `ensures`/`callRequires` obligations). -/
def ModContractInfo.empty {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)} : ModContractInfo pol surface impTys where
  exportContracts := []
  localObls       := []
  callObls        := []

/-- Semantic postcondition property: every contracted export present in `expVal` satisfies its
    `ExportContract` (`req → ens`) at dependency environment `depEnv`. -/
def ModContractInfo.allExportContractsHold {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)} (info : ModContractInfo pol surface impTys)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (expVal : SemTy (fun _ => Unit) (exportsToRTy surface.exports)) : Prop :=
  ∀ (name : String) (sig : FnSig) (ec : ExportContract pol surface.modName impTys sig),
    (name, ⟨sig, ec⟩) ∈ info.exportContracts →
    ∀ (f : SemTy (fun _ => Unit) sig.toRTy),
      projectExportSem name surface.exports expVal = some ⟨.fn sig, f⟩ →
      ec.satisfiedAt depEnv f

/-- Local obligation soundness predicate for a module body: proves that whenever every `ensures`
    `ModObl` in `info.localObls` holds at `depEnv`, `denote body depEnv` satisfies
    `info.allExportContractsHold` (`req → ens` for every contracted export). `callRequires`
    obligations in `info.callObls` are call-site contract-discipline blame checks over total
    semantics checked independently of `allExportContractsHold`. -/
def ModContractInfo.SoundFor {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)} (info : ModContractInfo pol surface impTys)
    (body : Term tsPrimSig pol surface.modName impTys (exportsToRTy surface.exports)) : Prop :=
  ∀ (depEnv : SemEnv (fun _ => Unit) impTys),
    AllHold (fun mobl => mobl.obl.holdsAt (fun _ => Unit) depEnv) info.localObls →
    info.allExportContractsHold depEnv (denote (ρ := fun _ => Unit) body depEnv)

/-- `ModContractInfo.empty` is trivially sound for any module body. -/
theorem ModContractInfo.empty_soundFor {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)}
    (body : Term tsPrimSig pol surface.modName impTys (exportsToRTy surface.exports)) :
    (ModContractInfo.empty (pol := pol) (surface := surface) (impTys := impTys)).SoundFor body :=
  fun _ _ _ _ _ hMem => by cases hMem

/-- Construct an `ensures` `ModObl` from an `ExportContract` and function body with `hParamΓ := rfl`. -/
def ModContractInfo.ensuresOblFor {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (fnName : String) (paramNames : List String)
    (ec : ExportContract pol m impTys sig)
    (fnBody : Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) sig.ret.toRTy) :
    ModObl pol impTys where
  fnName     := fnName
  paramNames := paramNames
  paramTys   := sig.params
  obl        := ec.ensuresObl fnBody
  hParamΓ    := rfl

theorem ModContractInfo.ensuresOblFor_holdsAt_iff {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (fnName : String) (paramNames : List String)
    (ec : ExportContract pol m impTys sig)
    (fnBody : Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) sig.ret.toRTy)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (f : SemTy (fun _ => Unit) sig.toRTy)
    (hf : ∀ γ, evalAppEnv (sig.toRTy_eq_arrs ▸ f) γ =
          denote (ρ := fun _ => Unit) fnBody (appendEnv γ depEnv)) :
    (ModContractInfo.ensuresOblFor fnName paramNames ec fnBody).obl.holdsAt
      (fun _ => Unit) depEnv ↔ ec.satisfiedAt depEnv f :=
  ec.ensuresObl_holdsAt_iff fnBody depEnv f hf

/-- Proof-carrying hook assembling `ModContractInfo.SoundFor body` whenever every entry in
    `info.exportContracts` is either already satisfied (e.g., trivial) or backed by an obligation
    in `info.localObls` (e.g., via `ensuresOblFor_holdsAt_iff` / `ScopedObl.ofFnBody_holdsAt_iff`). -/
theorem ModContractInfo.ensuresLinked {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)}
    (info : ModContractInfo pol surface impTys)
    (body : Term tsPrimSig pol surface.modName impTys (exportsToRTy surface.exports))
    (hLink : ∀ (depEnv : SemEnv (fun _ => Unit) impTys)
        (name : String) (sig : FnSig) (ec : ExportContract pol surface.modName impTys sig),
        (name, ⟨sig, ec⟩) ∈ info.exportContracts →
        ∀ (f : SemTy (fun _ => Unit) sig.toRTy),
          projectExportSem name surface.exports (denote (ρ := fun _ => Unit) body depEnv) =
            some ⟨.fn sig, f⟩ →
          ec.satisfiedAt depEnv f ∨
          (∃ mobl ∈ info.localObls,
            mobl.obl.holdsAt (fun _ => Unit) depEnv → ec.satisfiedAt depEnv f)) :
    info.SoundFor body := by
  intro depEnv hAll name sig ec hMem f hProj
  rcases hLink depEnv name sig ec hMem f hProj with hSat | ⟨mobl, hmMem, hImp⟩
  · exact hSat
  · exact hImp (hAll mobl hmMem)

end SoundTs
