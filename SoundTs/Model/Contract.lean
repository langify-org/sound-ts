import Residual.Kernel.RefTy
import Toolkit.Obligation
import SoundTs.Model.Types

/-!
  SoundTs/Model/Contract.lean
  ============================
  Trusted formal contract & structural refinement model for SoundTS (Layer 1 — imports ONLY
  `Residual.Kernel.RefTy`, `Toolkit.Obligation`, and `SoundTs.Model.Types`;
  `Types.lean` MUST NOT import `Contract.lean` so contracts and refinements remain completely
  erasure-invisible to `Types.toRTy` and intensional 2-bit abstract types):

  - `PredRef`: owner-pinned refinement predicate living natively in its defining module `predMod`
    under `predMod`'s own `predImpTys` and `BoundaryPolicy` permissions.
  - `RefBaseTy` / `RefFields` / `RefVariants` / `RefOf` / `RefDataTy` / `RefParams`: structural
    refinement types embodying `Residual.RefTy = Shape × List Ref` recursively over primitives,
    string enums, records, discriminated unions, `Brand`/`Opaque` carriers, and optionals, with
    computable recursive validator `validAt` and orthogonal subtyping bridge to `Residual.RefTy`.
  - `ExportContract`: syntactic `req` / `ens` pair plus `paramRefs` / `retRef` refinement metadata,
    with semantic satisfaction `ExportContract.satisfiedAt`.
  - `ModObl`: `ensures`-only postcondition obligations with refined parameters `paramRefs`
    (1-to-1 with `ModContractInfo.SoundPerExport`).
  - `CallObl`: unified call-site `callRequires` and refinement-introduction obligation covering
    both same-module (`calleeDepIdx? = none`) and cross-module (`calleeDepIdx? = some k`) sites.
  - `ModContractInfo`: parallel per-module contract & `specDepNames` table and `SoundPerExport`.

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

/-! ## 2. Owner-Pinned `PredRef` & Structural `RefBaseTy` / `RefDataTy` -/

/-- Owner-pinned refinement predicate evaluated natively in `predMod` under `predImpTys`
    and `predMod`'s own `BoundaryPolicy` permissions (preserving `[P]` `Opaque` opacity in
    non-owner modules while allowing verification over `SemTy _ (.box tag a) = SemTy _ a`). -/
structure PredRef (pol : BoundaryPolicy) (carrier : RTy tsPrimSig) where
  predId      : String
  predName    : String
  predMod     : Mod
  predModIdx? : Option Nat
  predImpTys  : List (RTy tsPrimSig)
  predTerm    : Term tsPrimSig pol predMod (carrier :: predImpTys) .bool

/-- Resolver mapping a predicate's owning module index (`none` = current module, `some k` =
    upstream DAG module `k`) and import types to its evaluated semantic environment. -/
abbrev PredEnvResolver :=
  (modIdx? : Option Nat) → (impTys : List (RTy tsPrimSig)) → Option (SemEnv (fun _ => Unit) impTys)

/-- Computable single-predicate evaluation under its owning module's resolved environment. -/
def PredRef.evalAt {pol : BoundaryPolicy} {carrier : RTy tsPrimSig}
    (resolveEnv : PredEnvResolver) (pr : PredRef pol carrier)
    (v : SemTy (fun _ => Unit) carrier) : Bool :=
  match resolveEnv pr.predModIdx? pr.predImpTys with
  | some depEnv => denote (ρ := fun _ => Unit) pr.predTerm (v, depEnv)
  | none        => false

/-- Conjunction of a list of owner-pinned predicates at carrier value `v`. -/
def PredRef.allValidAt {pol : BoundaryPolicy} {carrier : RTy tsPrimSig}
    (resolveEnv : PredEnvResolver) (refs : List (PredRef pol carrier))
    (v : SemTy (fun _ => Unit) carrier) : Bool :=
  refs.all fun pr => pr.evalAt resolveEnv v

/-- Pin self-module predicates (`predModIdx? = none`) to concrete DAG index `modIdx` when exporting. -/
def PredRef.pinSelf {pol : BoundaryPolicy} {carrier : RTy tsPrimSig}
    (modIdx : Nat) (pr : PredRef pol carrier) : PredRef pol carrier :=
  match pr.predModIdx? with
  | none   => { pr with predModIdx? := some modIdx }
  | some _ => pr

mutual
  /-- Structural refined base type indexed by its erased `BaseTy`, carrying owner-pinned
      `PredRef` lists at every node (`Residual.RefTy = Shape × List Ref`). -/
  inductive RefBaseTy (pol : BoundaryPolicy) : BaseTy → Type where
    | str     (refs : List (PredRef pol BaseTy.str.toRTy)) : RefBaseTy pol .str
    | big     (refs : List (PredRef pol BaseTy.big.toRTy)) : RefBaseTy pol .big
    | bool    (refs : List (PredRef pol BaseTy.bool.toRTy)) : RefBaseTy pol .bool
    | strEnum (lits : List String)
              (refs : List (PredRef pol (BaseTy.strEnum lits).toRTy)) :
              RefBaseTy pol (.strEnum lits)
    | list    (opt : Bool) {b : BaseTy}
              (elemBase : RefBaseTy pol b)
              (elemOptRefs : List (PredRef pol (optRTy opt b.toRTy)))
              (refs : List (PredRef pol (BaseTy.list opt b).toRTy)) :
              RefBaseTy pol (.list opt b)
    | record  {fs : List (String × Bool × BaseTy)}
              (fields : RefFields pol fs)
              (refs : List (PredRef pol (BaseTy.record fs).toRTy)) :
              RefBaseTy pol (.record fs)
    | union   (disc : String) {vs : List (String × List (String × Bool × BaseTy))}
              (variants : RefVariants pol vs)
              (refs : List (PredRef pol (BaseTy.union disc vs).toRTy)) :
              RefBaseTy pol (.union disc vs)
    | brand   (tag : Tag) {carrier : BaseTy}
              (inner : RefBaseTy pol carrier)
              (refs : List (PredRef pol (BaseTy.brand tag carrier).toRTy)) :
              RefBaseTy pol (.brand tag carrier)

  inductive RefFields (pol : BoundaryPolicy) : List (String × Bool × BaseTy) → Type where
    | nil : RefFields pol []
    | cons (k : String) (opt : Bool) {b : BaseTy}
           (headBase : RefBaseTy pol b)
           (headOptRefs : List (PredRef pol (optRTy opt b.toRTy)))
           {rest : List (String × Bool × BaseTy)}
           (tail : RefFields pol rest) :
           RefFields pol ((k, opt, b) :: rest)

  inductive RefVariants (pol : BoundaryPolicy) :
      List (String × List (String × Bool × BaseTy)) → Type where
    | nil : RefVariants pol []
    | cons (tag : String) {fs : List (String × Bool × BaseTy)}
           (fields : RefFields pol fs)
           {rest : List (String × List (String × Bool × BaseTy))}
           (tail : RefVariants pol rest) :
           RefVariants pol ((tag, fs) :: rest)
end

/-- Refinement annotation indexed by a fixed erased `DataTy`. -/
structure RefOf (pol : BoundaryPolicy) (d : DataTy) where
  base    : RefBaseTy pol d.base
  optRefs : List (PredRef pol d.toRTy) := []

/-- Bundled refined data type pairing an erased `DataTy` with its structural `RefOf`. -/
structure RefDataTy (pol : BoundaryPolicy) where
  erased : DataTy
  ref    : RefOf pol erased

@[reducible] def RefDataTy.base {pol : BoundaryPolicy} (τ : RefDataTy pol) :
    RefBaseTy pol τ.erased.base :=
  τ.ref.base

@[reducible] def RefDataTy.optRefs {pol : BoundaryPolicy} (τ : RefDataTy pol) :
    List (PredRef pol τ.erased.toRTy) :=
  τ.ref.optRefs

/-- Dependent parameter-refinement telescope aligned 1-to-1 with erased parameter types `List DataTy`. -/
inductive RefParams (pol : BoundaryPolicy) : List DataTy → Type where
  | nil : RefParams pol []
  | cons {d : DataTy} (head : RefOf pol d) {ds : List DataTy} (tail : RefParams pol ds) :
      RefParams pol (d :: ds)

/-! ### Plain Constructors, Top-Level Predicates, & Structural Utilities -/

mutual
  def RefBaseTy.plain {pol : BoundaryPolicy} : (b : BaseTy) → RefBaseTy pol b
    | .str        => .str []
    | .big        => .big []
    | .bool       => .bool []
    | .strEnum ls  => .strEnum ls []
    | .list opt b  => .list opt (RefBaseTy.plain b) [] []
    | .record fs   => .record (RefFields.plain fs) []
    | .union d vs => .union d (RefVariants.plain vs) []
    | .brand t c  => .brand t (RefBaseTy.plain c) []

  def RefFields.plain {pol : BoundaryPolicy} :
      (fs : List (String × Bool × BaseTy)) → RefFields pol fs
    | [] => .nil
    | (k, opt, b) :: rest => .cons k opt (RefBaseTy.plain b) [] (RefFields.plain rest)

  def RefVariants.plain {pol : BoundaryPolicy} :
      (vs : List (String × List (String × Bool × BaseTy))) → RefVariants pol vs
    | [] => .nil
    | (t, fs) :: rest => .cons t (RefFields.plain fs) (RefVariants.plain rest)
end

def RefOf.plain {pol : BoundaryPolicy} (d : DataTy) : RefOf pol d :=
  ⟨RefBaseTy.plain d.base, []⟩

def RefDataTy.plain {pol : BoundaryPolicy} (d : DataTy) : RefDataTy pol :=
  ⟨d, RefOf.plain d⟩

def RefParams.plain {pol : BoundaryPolicy} : (ds : List DataTy) → RefParams pol ds
  | []      => .nil
  | d :: ds => .cons (RefOf.plain d) (RefParams.plain ds)

def RefBaseTy.topRefs {pol : BoundaryPolicy} :
    ∀ {b : BaseTy}, RefBaseTy pol b → List (PredRef pol b.toRTy)
  | _, .str refs         => refs
  | _, .big refs         => refs
  | _, .bool refs        => refs
  | _, .strEnum _ refs   => refs
  | _, .list _ _ _ refs  => refs
  | _, .record _ refs    => refs
  | _, .union _ _ refs   => refs
  | _, .brand _ _ refs   => refs

def RefBaseTy.addRef {pol : BoundaryPolicy} :
    ∀ {b : BaseTy}, RefBaseTy pol b → PredRef pol b.toRTy → RefBaseTy pol b
  | _, .str refs,          pr => .str (refs ++ [pr])
  | _, .big refs,          pr => .big (refs ++ [pr])
  | _, .bool refs,         pr => .bool (refs ++ [pr])
  | _, .strEnum ls refs,    pr => .strEnum ls (refs ++ [pr])
  | _, .list opt eb eo refs, pr => .list opt eb eo (refs ++ [pr])
  | _, .record fs refs,     pr => .record fs (refs ++ [pr])
  | _, .union d vs refs,   pr => .union d vs (refs ++ [pr])
  | _, .brand t inner refs, pr => .brand t inner (refs ++ [pr])

def RefOf.addRef {pol : BoundaryPolicy} :
    ∀ {d : DataTy}, RefOf pol d → PredRef pol d.toRTy → RefOf pol d
  | ⟨false, _⟩, ⟨rb, optRefs⟩, pr => ⟨rb.addRef pr, optRefs⟩
  | ⟨true,  _⟩, ⟨rb, optRefs⟩, pr => ⟨rb, optRefs ++ [pr]⟩

def RefDataTy.addRef {pol : BoundaryPolicy} (τ : RefDataTy pol)
    (pr : PredRef pol τ.erased.toRTy) : RefDataTy pol :=
  ⟨τ.erased, τ.ref.addRef pr⟩

mutual
  def RefBaseTy.hasRefs {pol : BoundaryPolicy} : ∀ {b : BaseTy}, RefBaseTy pol b → Bool
    | _, .str refs          => !refs.isEmpty
    | _, .big refs          => !refs.isEmpty
    | _, .bool refs         => !refs.isEmpty
    | _, .strEnum _ refs     => !refs.isEmpty
    | _, .list _ eb eo refs  => !refs.isEmpty || !eo.isEmpty || eb.hasRefs
    | _, .record fs refs     => !refs.isEmpty || RefFields.hasRefs fs
    | _, .union _ vs refs   => !refs.isEmpty || RefVariants.hasRefs vs
    | _, .brand _ inner refs => !refs.isEmpty || inner.hasRefs

  def RefFields.hasRefs {pol : BoundaryPolicy} :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → Bool
    | _, .nil => false
    | _, .cons _ _ hb hOpt tl => !hOpt.isEmpty || hb.hasRefs || RefFields.hasRefs tl

  def RefVariants.hasRefs {pol : BoundaryPolicy} :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants pol vs → Bool
    | _, .nil => false
    | _, .cons _ fs tl => RefFields.hasRefs fs || RefVariants.hasRefs tl
end

def RefOf.hasRefs {pol : BoundaryPolicy} {d : DataTy} (r : RefOf pol d) : Bool :=
  !r.optRefs.isEmpty || r.base.hasRefs

def RefDataTy.hasRefs {pol : BoundaryPolicy} (τ : RefDataTy pol) : Bool :=
  τ.ref.hasRefs

def RefParams.hasRefs {pol : BoundaryPolicy} : ∀ {ds : List DataTy}, RefParams pol ds → Bool
  | _, .nil       => false
  | _, .cons h tl => h.hasRefs || tl.hasRefs

mutual
  def RefBaseTy.pinSelf {pol : BoundaryPolicy} (modIdx : Nat) :
      ∀ {b : BaseTy}, RefBaseTy pol b → RefBaseTy pol b
    | _, .str refs          => .str (refs.map (·.pinSelf modIdx))
    | _, .big refs          => .big (refs.map (·.pinSelf modIdx))
    | _, .bool refs         => .bool (refs.map (·.pinSelf modIdx))
    | _, .strEnum ls refs    => .strEnum ls (refs.map (·.pinSelf modIdx))
    | _, .list opt eb eo refs =>
        .list opt (eb.pinSelf modIdx) (eo.map (·.pinSelf modIdx)) (refs.map (·.pinSelf modIdx))
    | _, .record fs refs     => .record (RefFields.pinSelf modIdx fs) (refs.map (·.pinSelf modIdx))
    | _, .union d vs refs   => .union d (RefVariants.pinSelf modIdx vs) (refs.map (·.pinSelf modIdx))
    | _, .brand t inner refs => .brand t (inner.pinSelf modIdx) (refs.map (·.pinSelf modIdx))

  def RefFields.pinSelf {pol : BoundaryPolicy} (modIdx : Nat) :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → RefFields pol fs
    | _, .nil => .nil
    | _, .cons k opt hb hOpt tl =>
        .cons k opt (hb.pinSelf modIdx) (hOpt.map (·.pinSelf modIdx)) (RefFields.pinSelf modIdx tl)

  def RefVariants.pinSelf {pol : BoundaryPolicy} (modIdx : Nat) :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants pol vs → RefVariants pol vs
    | _, .nil => .nil
    | _, .cons t fs tl => .cons t (RefFields.pinSelf modIdx fs) (RefVariants.pinSelf modIdx tl)
end

def RefOf.pinSelf {pol : BoundaryPolicy} (modIdx : Nat) {d : DataTy} (r : RefOf pol d) :
    RefOf pol d :=
  ⟨r.base.pinSelf modIdx, r.optRefs.map (·.pinSelf modIdx)⟩

def RefDataTy.pinSelf {pol : BoundaryPolicy} (modIdx : Nat) (τ : RefDataTy pol) : RefDataTy pol :=
  ⟨τ.erased, τ.ref.pinSelf modIdx⟩

def RefParams.pinSelf {pol : BoundaryPolicy} (modIdx : Nat) :
    ∀ {ds : List DataTy}, RefParams pol ds → RefParams pol ds
  | _, .nil       => .nil
  | _, .cons h tl => .cons (h.pinSelf modIdx) (tl.pinSelf modIdx)

mutual
  def RefBaseTy.collectPreds {pol : BoundaryPolicy} {α : Type}
      (f : ∀ {c : RTy tsPrimSig}, PredRef pol c → List α) :
      ∀ {b : BaseTy}, RefBaseTy pol b → List α
    | _, .str rs           => rs.flatMap f
    | _, .big rs           => rs.flatMap f
    | _, .bool rs          => rs.flatMap f
    | _, .strEnum _ rs     => rs.flatMap f
    | _, .list _ eb eo rs  => eb.collectPreds f ++ eo.flatMap f ++ rs.flatMap f
    | _, .record fs rs     => RefFields.collectPreds f fs ++ rs.flatMap f
    | _, .union _ vs rs    => RefVariants.collectPreds f vs ++ rs.flatMap f
    | _, .brand _ inner rs => inner.collectPreds f ++ rs.flatMap f

  def RefFields.collectPreds {pol : BoundaryPolicy} {α : Type}
      (f : ∀ {c : RTy tsPrimSig}, PredRef pol c → List α) :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → List α
    | _, .nil => []
    | _, .cons _ _ hb hOpt tl =>
        hb.collectPreds f ++ hOpt.flatMap f ++ RefFields.collectPreds f tl

  def RefVariants.collectPreds {pol : BoundaryPolicy} {α : Type}
      (f : ∀ {c : RTy tsPrimSig}, PredRef pol c → List α) :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants pol vs → List α
    | _, .nil => []
    | _, .cons _ fs tl => RefFields.collectPreds f fs ++ RefVariants.collectPreds f tl
end

def RefOf.collectPreds {pol : BoundaryPolicy} {α : Type} {d : DataTy}
    (f : ∀ {c : RTy tsPrimSig}, PredRef pol c → List α) (r : RefOf pol d) : List α :=
  r.base.collectPreds f ++ r.optRefs.flatMap f

def RefParams.collectPreds {pol : BoundaryPolicy} {α : Type}
    (f : ∀ {c : RTy tsPrimSig}, PredRef pol c → List α) :
    ∀ {ds : List DataTy}, RefParams pol ds → List α
  | _, .nil       => []
  | _, .cons h tl => h.collectPreds f ++ tl.collectPreds f

def RefOf.predMods {pol : BoundaryPolicy} {d : DataTy} (r : RefOf pol d) : List Mod :=
  r.collectPreds (fun pr => [pr.predMod])

def RefDataTy.predMods {pol : BoundaryPolicy} (τ : RefDataTy pol) : List Mod :=
  τ.ref.predMods

private def predIdsCover {pol : BoundaryPolicy} {c : RTy tsPrimSig}
    (sup sub : List (PredRef pol c)) : Bool :=
  let supIds := sup.map (·.predId)
  sub.all fun pr => supIds.contains pr.predId

mutual
  /-- Structural containment of refinement `predId` sets: true iff every `PredRef` required by
      `sub` at any node also appears in `sup` at that exact node. Used by `boundary` soundness. -/
  def RefBaseTy.coversRefs {pol : BoundaryPolicy} :
      ∀ {b : BaseTy}, RefBaseTy pol b → RefBaseTy pol b → Bool
    | .str, .str r₁, .str r₂ => predIdsCover r₁ r₂
    | .big, .big r₁, .big r₂ => predIdsCover r₁ r₂
    | .bool, .bool r₁, .bool r₂ => predIdsCover r₁ r₂
    | .strEnum _, .strEnum _ r₁, .strEnum _ r₂ => predIdsCover r₁ r₂
    | .list _ _, .list _ eb₁ eo₁ r₁, .list _ eb₂ eo₂ r₂ =>
        predIdsCover r₁ r₂ && predIdsCover eo₁ eo₂ && RefBaseTy.coversRefs eb₁ eb₂
    | .record _, .record fs₁ r₁, .record fs₂ r₂ =>
        predIdsCover r₁ r₂ && RefFields.coversRefs fs₁ fs₂
    | .union _ _, .union _ vs₁ r₁, .union _ vs₂ r₂ =>
        predIdsCover r₁ r₂ && RefVariants.coversRefs vs₁ vs₂
    | .brand _ _, .brand _ i₁ r₁, .brand _ i₂ r₂ =>
        predIdsCover r₁ r₂ && RefBaseTy.coversRefs i₁ i₂

  def RefFields.coversRefs {pol : BoundaryPolicy} :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → RefFields pol fs → Bool
    | [], .nil, .nil => true
    | _ :: _, .cons _ _ b₁ o₁ tl₁, .cons _ _ b₂ o₂ tl₂ =>
        predIdsCover o₁ o₂ && RefBaseTy.coversRefs b₁ b₂ && RefFields.coversRefs tl₁ tl₂

  def RefVariants.coversRefs {pol : BoundaryPolicy} :
      ∀ {vs : List (String × List (String × Bool × BaseTy))},
        RefVariants pol vs → RefVariants pol vs → Bool
    | [], .nil, .nil => true
    | _ :: _, .cons _ fs₁ tl₁, .cons _ fs₂ tl₂ =>
        RefFields.coversRefs fs₁ fs₂ && RefVariants.coversRefs tl₁ tl₂
end

def RefOf.coversRefs {pol : BoundaryPolicy} {d : DataTy} (sup sub : RefOf pol d) : Bool :=
  predIdsCover sup.optRefs sub.optRefs && sup.base.coversRefs sub.base

def RefParams.coversRefs {pol : BoundaryPolicy} :
    ∀ {ds : List DataTy}, RefParams pol ds → RefParams pol ds → Bool
  | [], .nil, .nil => true
  | _ :: _, .cons h₁ tl₁, .cons h₂ tl₂ => h₁.coversRefs h₂ && tl₁.coversRefs tl₂

def RefParams.append {pol : BoundaryPolicy} :
    ∀ {ds₁ ds₂ : List DataTy}, RefParams pol ds₁ → RefParams pol ds₂ → RefParams pol (ds₁ ++ ds₂)
  | [], _, .nil, ys => ys
  | _ :: _, _, .cons h tl, ys => .cons h (tl.append ys)

def RefOf.join {pol : BoundaryPolicy} {d : DataTy} (r₁ r₂ : RefOf pol d) : RefOf pol d :=
  if r₂.coversRefs r₁ then r₁
  else if r₁.coversRefs r₂ then r₂
  else RefOf.plain d

def RefDataTy.equiv {pol : BoundaryPolicy} (a b : RefDataTy pol) : Bool :=
  if h : a.erased = b.erased then
    let bOnA : RefOf pol a.erased := h ▸ b.ref
    a.ref.coversRefs bOnA && bOnA.coversRefs a.ref
  else false

/-! ### Computable Recursive Validator (`validAt`) & Soundness Theorems -/

/-- Non-recursive optional wrapper helper so `RefBaseTy.validAt` / `RefFields.validAt` /
    `RefVariants.validAt` compile via pure structural recursion. -/
def validOptWith {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver) :
    ∀ (opt : Bool) {b : BaseTy},
      (SemTy (fun _ => Unit) b.toRTy → Bool) →
      List (PredRef pol (optRTy opt b.toRTy)) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → Bool
  | false, _, checkBase, optRefs, v =>
      checkBase v && PredRef.allValidAt resolveEnv optRefs v
  | true, _, checkBase, optRefs, .inl x =>
      checkBase x && PredRef.allValidAt resolveEnv optRefs (.inl x)
  | true, _, _, optRefs, .inr y =>
      PredRef.allValidAt resolveEnv optRefs (.inr y)

mutual
  /-- Computable recursive refinement validator evaluating every owner-pinned `PredRef` under
      its own `predMod` and `resolveEnv pr.predModIdx? pr.predImpTys`. Works seamlessly inside
      `Opaque` carriers since `SemTy _ (.box tag a) = SemTy _ a`. -/
  def RefBaseTy.validAt {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver) :
      ∀ {b : BaseTy}, RefBaseTy pol b → SemTy (fun _ => Unit) b.toRTy → Bool
    | .str,        .str refs,           v => PredRef.allValidAt resolveEnv refs v
    | .big,        .big refs,           v => PredRef.allValidAt resolveEnv refs v
    | .bool,       .bool refs,          v => PredRef.allValidAt resolveEnv refs v
    | .strEnum _,  .strEnum _ refs,     v => PredRef.allValidAt resolveEnv refs v
    | .list opt _, .list _ eb eo refs,  xs =>
        xs.all (validOptWith resolveEnv opt (RefBaseTy.validAt resolveEnv eb) eo) &&
          PredRef.allValidAt resolveEnv refs xs
    | .record _,   .record fs refs,     v =>
        RefFields.validAt resolveEnv fs v && PredRef.allValidAt resolveEnv refs v
    | .union _ _,  .union _ vs refs,    v =>
        RefVariants.validAt resolveEnv vs v && PredRef.allValidAt resolveEnv refs v
    | .brand _ _,  .brand _ inner refs, v =>
        inner.validAt resolveEnv v && PredRef.allValidAt resolveEnv refs v

  def RefFields.validAt {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver) :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs →
        SemTy (fun _ => Unit) (fieldsToRTy fs) → Bool
    | _, .nil, () => true
    | _, .cons _ opt hb hOpt tl, (v, r) =>
        validOptWith resolveEnv opt (RefBaseTy.validAt resolveEnv hb) hOpt v &&
          RefFields.validAt resolveEnv tl r

  def RefVariants.validAt {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver) :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants pol vs →
        SemTy (fun _ => Unit) (variantsToRTy vs) → Bool
    | [], .nil, () => true
    | [(_, _)], .cons _ fs .nil, v =>
        RefFields.validAt resolveEnv fs v
    | (_, _) :: _ :: _, .cons _ fs (.cons _ _ _), .inl v =>
        RefFields.validAt resolveEnv fs v
    | (_, _) :: _ :: _, .cons _ _ (.cons t₂ fs₂ rest), .inr r =>
        RefVariants.validAt resolveEnv (.cons t₂ fs₂ rest) r
end

def RefOf.validAt {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver) {d : DataTy}
    (r : RefOf pol d) (v : SemTy (fun _ => Unit) d.toRTy) : Bool :=
  validOptWith resolveEnv d.opt (RefBaseTy.validAt resolveEnv r.base) r.optRefs v

def RefDataTy.validAt {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
    (τ : RefDataTy pol) (v : SemTy (fun _ => Unit) τ.erased.toRTy) : Bool :=
  τ.ref.validAt resolveEnv v

def RefParams.allValidAt {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver) :
    ∀ {ds : List DataTy}, RefParams pol ds →
      SemEnv (fun _ => Unit) (ds.map DataTy.toRTy) → Bool
  | [],      .nil,       ()      => true
  | _ :: _,  .cons h tl, (v, γ)  => h.validAt resolveEnv v && tl.allValidAt resolveEnv γ

/-! ### Orthogonal `Residual.Kernel.RefTy` Bridge -/

/-- Trivial singleton `ShapeSystem` over `SemTy _ d.toRTy` (erased carrier shape is fixed by `d`). -/
def erasedShapeSystem (d : DataTy) : ShapeSystem (SemTy (fun _ => Unit) d.toRTy) Unit where
  hasShape      := fun _ _ => True
  meet          := fun _ _ => ()
  hasShape_meet := fun _ _ _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩

/-- Logical `RefSystem` instantiating `Residual.Kernel.RefTy` with owner-pinned `PredRef`s. -/
def predRefSystem (pol : BoundaryPolicy) (d : DataTy) (resolveEnv : PredEnvResolver) :
    RefSystem (SemTy (fun _ => Unit) d.toRTy) (PredRef pol d.toRTy) where
  satisfies := fun v pr => pr.evalAt resolveEnv v = true

/-- Top-level `Residual.RefTy` projection for non-optional `RefOf` (pairing erased shape with top-level `refs`). -/
def RefBaseTy.toResidualRefTy {pol : BoundaryPolicy} {b : BaseTy}
    (rb : RefBaseTy pol b) : Residual.RefTy Unit (PredRef pol b.toRTy) where
  shape := ()
  refs  := rb.topRefs

theorem RefBaseTy.hasRefTy_top_iff {pol : BoundaryPolicy} {b : BaseTy}
    (resolveEnv : PredEnvResolver) (rb : RefBaseTy pol b) (v : SemTy (fun _ => Unit) b.toRTy) :
    HasRefTy (erasedShapeSystem (.plain b)) (predRefSystem pol (.plain b) resolveEnv) v rb.toResidualRefTy ↔
      PredRef.allValidAt resolveEnv rb.topRefs v = true := by
  simp [HasRefTy, erasedShapeSystem, predRefSystem, RefBaseTy.toResidualRefTy,
    PredRef.allValidAt, List.all_eq_true]

/-- Direct instantiation of `Residual.subtyping_orthogonal` for top-level `PredRef` lists:
    when every `pr₂ ∈ rb₂.topRefs` is entailed by `rb₁.topRefs`, `HasRefTy` subtyping holds. -/
theorem RefBaseTy.top_subtyping_orthogonal {pol : BoundaryPolicy} {b : BaseTy}
    (resolveEnv : PredEnvResolver) (rb₁ rb₂ : RefBaseTy pol b)
    (hEntail : ∀ v, PredRef.allValidAt resolveEnv rb₁.topRefs v = true →
      ∀ pr₂ ∈ rb₂.topRefs, pr₂.evalAt resolveEnv v = true) :
    ∀ v, PredRef.allValidAt resolveEnv rb₁.topRefs v = true →
      PredRef.allValidAt resolveEnv rb₂.topRefs v = true := by
  intro v hv
  have hSub := subtyping_orthogonal
    (erasedShapeSystem (.plain b)) (predRefSystem pol (.plain b) resolveEnv)
    rb₁.toResidualRefTy rb₂.toResidualRefTy
    (fun _ _ => trivial)
    (fun w _ hw pr₂ hMem => hEntail w
      ((RefBaseTy.hasRefTy_top_iff resolveEnv rb₁ w).mp ⟨trivial, hw⟩) pr₂ hMem)
  exact (RefBaseTy.hasRefTy_top_iff resolveEnv rb₂ v).mp
    (hSub v ((RefBaseTy.hasRefTy_top_iff resolveEnv rb₁ v).mpr hv))

/-! ## 3. Export Contracts -/

/-- Syntactic precondition/postcondition contract attached to an exported function of signature `sig`
    inside module `m` with linked import context `impTys`, plus refined parameter and return types. -/
structure ExportContract (pol : BoundaryPolicy) (m : Mod)
    (impTys : List (RTy tsPrimSig)) (sig : FnSig) where
  paramRefs : RefParams pol sig.params := RefParams.plain sig.params
  retRef    : RefOf pol sig.ret := RefOf.plain sig.ret
  req       : Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) .bool
  ens       : Term tsPrimSig pol m (sig.ret.toRTy :: (sig.params.map DataTy.toRTy ++ impTys)) .bool

/-- Semantic satisfaction of an `ExportContract` by a denoted function `f` at predicate resolver
    `resolveEnv` and linked dependency environment `depEnv`, automatically assuming parameter
    refinements `ec.paramRefs.allValidAt`. -/
def ExportContract.satisfiedAt {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (ec : ExportContract pol m impTys sig)
    (resolveEnv : PredEnvResolver)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (f : SemTy (fun _ => Unit) sig.toRTy) : Prop :=
  ∀ (γ : SemEnv (fun _ => Unit) (sig.params.map DataTy.toRTy)),
    ec.paramRefs.allValidAt resolveEnv γ = true →
    denote (ρ := fun _ => Unit) ec.req (appendEnv γ depEnv) = true →
    denote (ρ := fun _ => Unit) ec.ens
      (evalAppEnv (sig.toRTy_eq_arrs ▸ f) γ, appendEnv γ depEnv) = true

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

/-! ## 4. Module `ensures` (`ModObl`), Unified `CallObl`, & `ModContractInfo` -/

/-- Convert a right-nested argument tuple of type `SemTy ρ (paramsTupleRTy ps)` into an
    argument telescope `SemEnv ρ (ps.map DataTy.toRTy)`. -/
def tupleToEnv {ρ : String → Type} :
    (ps : List DataTy) → SemTy ρ (paramsTupleRTy ps) →
    SemEnv ρ (ps.map DataTy.toRTy)
  | [],      ()      => ()
  | _ :: ps, (a, rs) => (a, tupleToEnv ps rs)

/-- Module-scoped `ensures` postcondition obligation packaging `Residual.ScopedObl` with
    human-readable parameter metadata and parameter refinements `paramRefs` (1-to-1 with
    `ModContractInfo.SoundPerExport`). -/
structure ModObl (pol : BoundaryPolicy) (impTys : List (RTy tsPrimSig)) where
  fnName     : String
  paramNames : List String
  paramTys   : List DataTy
  paramRefs  : RefParams pol paramTys := RefParams.plain paramTys
  obl        : ScopedObl tsPrimSig pol impTys
  hParamΓ    : obl.paramΓ = paramTys.map DataTy.toRTy
  spanLine   : Nat := 0
  spanCol    : Nat := 0

/-- Computable single-input evaluator for `ModObl` assuming `paramRefs.allValidAt`.
    - `none`: parameter refinement or path/precondition false at `γ`;
    - `some true`: reached and postcondition holds;
    - `some false`: reached and postcondition is violated. -/
def ModObl.evalAt {pol : BoundaryPolicy} {impTys : List (RTy tsPrimSig)}
    (mobl : ModObl pol impTys)
    (resolveEnv : PredEnvResolver)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)) : Option Bool :=
  if mobl.paramRefs.allValidAt resolveEnv γ then
    (evalPath (ρ := fun _ => Unit) mobl.obl.path
      (appendEnv (mobl.hParamΓ.symm ▸ γ) depEnv)).map
      (denote (ρ := fun _ => Unit) mobl.obl.check)
  else
    none

/-- Semantic validity of a `ModObl` at predicate resolver `resolveEnv` and dependency environment `depEnv`. -/
def ModObl.holdsAt {pol : BoundaryPolicy} {impTys : List (RTy tsPrimSig)}
    (mobl : ModObl pol impTys)
    (resolveEnv : PredEnvResolver)
    (depEnv : SemEnv (fun _ => Unit) impTys) : Prop :=
  EvalHolds (mobl.evalAt resolveEnv depEnv)

/-- Modular Assume–Guarantee validity of `mobl` over all dependency environments satisfying `P_dep`. -/
def ModObl.holdsUnder {pol : BoundaryPolicy} {impTys : List (RTy tsPrimSig)}
    (mobl : ModObl pol impTys)
    (resolveEnv : PredEnvResolver)
    (P_dep : SemEnv (fun _ => Unit) impTys → Prop) : Prop :=
  ∀ depEnv, P_dep depEnv → mobl.holdsAt resolveEnv depEnv

/-- Construct an `ensures` `ModObl` from an `ExportContract` and function body with `hParamΓ := rfl`. -/
def ModContractInfo.ensuresOblFor {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (fnName : String) (paramNames : List String)
    (ec : ExportContract pol m impTys sig)
    (fnBody : Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) sig.ret.toRTy)
    (spanLine : Nat := 0) (spanCol : Nat := 0) :
    ModObl pol impTys where
  fnName     := fnName
  paramNames := paramNames
  paramTys   := sig.params
  paramRefs  := ec.paramRefs
  obl        := ec.ensuresObl fnBody
  hParamΓ    := rfl
  spanLine   := spanLine
  spanCol    := spanCol

theorem ExportContract.ensuresObl_holdsAt_iff {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)} {sig : FnSig}
    (fnName : String) (paramNames : List String)
    (ec : ExportContract pol m impTys sig)
    (body : Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) sig.ret.toRTy)
    (resolveEnv : PredEnvResolver)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (f : SemTy (fun _ => Unit) sig.toRTy)
    (hf : ∀ γ, evalAppEnv (sig.toRTy_eq_arrs ▸ f) γ =
          denote (ρ := fun _ => Unit) body (appendEnv γ depEnv))
    (spanLine : Nat := 0) (spanCol : Nat := 0) :
    (ModContractInfo.ensuresOblFor fnName paramNames ec body spanLine spanCol).holdsAt resolveEnv depEnv ↔
      ec.satisfiedAt resolveEnv depEnv f := by
  constructor
  · intro h γ hParam hReq
    have hγ := h γ
    dsimp [ModObl.evalAt, ModContractInfo.ensuresOblFor, ExportContract.ensuresObl, evalPath] at hγ
    simp only [hParam, ↓reduceIte, hReq, Option.map_some] at hγ
    rw [hf γ]
    exact hγ
  · intro h γ
    dsimp [ModObl.evalAt, ModContractInfo.ensuresOblFor, ExportContract.ensuresObl, evalPath]
    cases hParam : ec.paramRefs.allValidAt resolveEnv γ with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      cases hReq : denote (ρ := fun _ => Unit) ec.req (appendEnv γ depEnv) with
      | false => simp
      | true =>
        simp only [↓reduceIte, Option.map_some]
        have hSat := h γ hParam hReq
        rw [hf γ] at hSat
        exact hSat

/-- Unified call-site obligation covering BOTH `callRequires` (`kind = "callRequires"`) and
    Refinement Intro checks (`kind = "refinement"`), for both same-module (`calleeDepIdx? = none`)
    and cross-module (`calleeDepIdx? = some k`) targets. Automatically assumes `paramRefs.allValidAt`. -/
structure CallObl (pol : BoundaryPolicy) (callerImpTys : List (RTy tsPrimSig)) where
  callerMod     : Mod
  fnName        : String
  paramNames    : List String
  paramTys      : List DataTy
  paramRefs     : RefParams pol paramTys := RefParams.plain paramTys
  gateΓ         : List (RTy tsPrimSig)
  path          : PathFrame tsPrimSig pol callerMod (paramTys.map DataTy.toRTy ++ callerImpTys) gateΓ
  calleeMod     : Mod
  calleeDepIdx? : Option Nat
  calleeName    : String
  calleeParams  : List DataTy
  calleeImpTys  : List (RTy tsPrimSig)
  argsTerm      : Term tsPrimSig pol callerMod gateΓ (paramsTupleRTy calleeParams)
  calleeReq     : Term tsPrimSig pol calleeMod (calleeParams.map DataTy.toRTy ++ calleeImpTys) .bool
  kind          : String := "callRequires"
  spanLine      : Nat := 0
  spanCol       : Nat := 0

/-- Computable single-input evaluator for `CallObl`, plugging directly into
    `Residual.checkFiniteDomain` and `Residual.EvalHolds`:
    - `none`: parameter refinement or caller path false at `paramEnv`;
    - `some true`: site reached and callee `requires` / refinement predicate holds;
    - `some false`: site reached and callee `requires` / refinement predicate is violated. -/
def CallObl.evalAt {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CallObl pol callerImpTys)
    (resolveEnv : PredEnvResolver)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys)
    (paramEnv : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy)) : Option Bool :=
  if cobl.paramRefs.allValidAt resolveEnv paramEnv then
    (evalPath (ρ := fun _ => Unit) cobl.path (appendEnv paramEnv callerDepEnv)).map fun δ =>
      denote (ρ := fun _ => Unit) cobl.calleeReq
        (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := fun _ => Unit) cobl.argsTerm δ))
          calleeDepEnv)
  else
    none

/-- Semantic validity of a `CallObl` at `resolveEnv`, `callerDepEnv`, and `calleeDepEnv`. -/
def CallObl.holdsAt {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CallObl pol callerImpTys)
    (resolveEnv : PredEnvResolver)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys) : Prop :=
  ∀ (paramEnv : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy))
    (δ : SemEnv (fun _ => Unit) cobl.gateΓ),
    cobl.paramRefs.allValidAt resolveEnv paramEnv = true →
    evalPath (ρ := fun _ => Unit) cobl.path (appendEnv paramEnv callerDepEnv) = some δ →
    denote (ρ := fun _ => Unit) cobl.calleeReq
      (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := fun _ => Unit) cobl.argsTerm δ))
        calleeDepEnv) = true

theorem CallObl.holdsAt_iff_eval {pol : BoundaryPolicy} {callerImpTys : List (RTy tsPrimSig)}
    (cobl : CallObl pol callerImpTys)
    (resolveEnv : PredEnvResolver)
    (callerDepEnv : SemEnv (fun _ => Unit) callerImpTys)
    (calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys) :
    cobl.holdsAt resolveEnv callerDepEnv calleeDepEnv ↔
      EvalHolds (cobl.evalAt resolveEnv callerDepEnv calleeDepEnv) := by
  constructor
  · intro h γ
    dsimp [CallObl.evalAt]
    cases hParam : cobl.paramRefs.allValidAt resolveEnv γ with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      cases hp : evalPath (ρ := fun _ => Unit) cobl.path (appendEnv γ callerDepEnv) with
      | none => trivial
      | some δ => exact h γ δ hParam hp
  · intro h γ δ hParam hp
    have hγ := h γ
    dsimp [CallObl.evalAt] at hγ
    simp only [hParam, ↓reduceIte, hp, Option.map_some] at hγ
    exact hγ

/-- Parallel contract metadata aligned with `surface.exports`, completely invisible to `Types.toRTy`:
    - `exportContracts`: per-export syntactic `req`/`ens` & `paramRefs`/`retRef` contracts;
    - `localObls`: 100% `ensures`-only postcondition obligations (matching `SoundPerExport` 1-to-1);
    - `callObls`: unified `callRequires` & `refinement` intro obligations;
    - `specDepNames`: upstream sound modules depended on via `import type` refined types
      (kept strictly out of runtime `depNames`/`impTys` while enabling DAG grade propagation
      and project-wide literal scraping). -/
structure ModContractInfo (pol : BoundaryPolicy) (surface : ModSurfaceMeta)
    (impTys : List (RTy tsPrimSig)) where
  exportContracts : List (String × Σ sig : FnSig, ExportContract pol surface.modName impTys sig)
  localObls       : List (ModObl pol impTys)
  callObls        : List (CallObl pol impTys) := []
  specDepNames    : List Mod := []

/-- Empty contract table (zero export contracts, zero obligations, zero spec deps). -/
def ModContractInfo.empty {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)} : ModContractInfo pol surface impTys where
  exportContracts := []
  localObls       := []
  callObls        := []
  specDepNames    := []

/-- Selective semantic postcondition property: every contracted export `(name, ⟨sig, ec⟩)`
    in `info.exportContracts` satisfying `trusted name = true` satisfies its `ExportContract`
    (`paramRefs → req → ens`) at `(resolveEnv, depEnv)` on `expVal`. -/
def ModContractInfo.selectiveExportContractsHold {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)} (info : ModContractInfo pol surface impTys)
    (trusted : String → Bool)
    (resolveEnv : PredEnvResolver)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (expVal : SemTy (fun _ => Unit) (exportsToRTy surface.exports)) : Prop :=
  ∀ (name : String) (sig : FnSig) (ec : ExportContract pol surface.modName impTys sig),
    trusted name = true →
    (name, ⟨sig, ec⟩) ∈ info.exportContracts →
    ∀ (f : SemTy (fun _ => Unit) sig.toRTy),
      projectExportSem name surface.exports expVal = some ⟨.fn sig, f⟩ →
      ec.satisfiedAt resolveEnv depEnv f

/-- Semantic postcondition property: every contracted export present in `expVal` satisfies its
    `ExportContract` (`paramRefs → req → ens`) at `(resolveEnv, depEnv)`. -/
abbrev ModContractInfo.allExportContractsHold {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)} (info : ModContractInfo pol surface impTys)
    (resolveEnv : PredEnvResolver)
    (depEnv : SemEnv (fun _ => Unit) impTys)
    (expVal : SemTy (fun _ => Unit) (exportsToRTy surface.exports)) : Prop :=
  info.selectiveExportContractsHold (fun _ => true) resolveEnv depEnv expVal

/-- Per-export local obligation soundness for a module body: for ANY predicate resolver `resolveEnv`,
    dependency environment `depEnv`, and contracted export `(name, ⟨sig, ec⟩)`, holding ONLY the
    local `ensures` obligations belonging to `name` (`mobl.fnName = name`) entails `ec.satisfiedAt`
    on the projected export `f` — completely independent of sibling exports' obligations. -/
def ModContractInfo.SoundPerExport {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)} (info : ModContractInfo pol surface impTys)
    (body : Term tsPrimSig pol surface.modName impTys (exportsToRTy surface.exports)) : Prop :=
  ∀ (resolveEnv : PredEnvResolver) (depEnv : SemEnv (fun _ => Unit) impTys)
    (name : String) (sig : FnSig) (ec : ExportContract pol surface.modName impTys sig),
    (name, ⟨sig, ec⟩) ∈ info.exportContracts →
    (∀ mobl ∈ info.localObls, mobl.fnName = name → mobl.holdsAt resolveEnv depEnv) →
    ∀ (f : SemTy (fun _ => Unit) sig.toRTy),
      projectExportSem name surface.exports (denote (ρ := fun _ => Unit) body depEnv) =
        some ⟨.fn sig, f⟩ →
      ec.satisfiedAt resolveEnv depEnv f

/-- `ModContractInfo.empty` is trivially sound (per-export) for any module body. -/
theorem ModContractInfo.empty_soundPerExport {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)}
    (body : Term tsPrimSig pol surface.modName impTys (exportsToRTy surface.exports)) :
    (ModContractInfo.empty (pol := pol) (surface := surface) (impTys := impTys)).SoundPerExport body :=
  fun _ _ _ _ _ hMem => by cases hMem

end SoundTs
