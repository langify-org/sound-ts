import Residual.Bridge.ModularBoundary
import SoundTs.Model.Types
import SoundTs.Model.Contract
import SoundTs.Model.Effect

/-!
  SoundTs/Model/Project.lean
  ===========================
  Pure verification model (ZERO dependency on `Frontend`, `Lean.Data.Json`, `IO`, or `Span`):
  - Policy-checked modules (`TypedMod`) with erasure-invisible `ModContractInfo` hooks.
  - Linked multi-module project (`LinkedProject`) and front-end-independent `LinkedProject.assemble`.

  ZERO `partial def`, ZERO `sorry`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Checked Modules & `LinkedProject` -/

structure TypedMod (pol : BoundaryPolicy) where
  surface    : ModSurfaceMeta
  impTys     : List (RTy tsPrimSig)
  body       : Term tsPrimSig pol surface.modName impTys (exportsToRTy surface.exports)
  contracts  : ModContractInfo pol surface impTys := ModContractInfo.empty
  hContracts : contracts.SoundPerExport body := by exact ModContractInfo.empty_soundPerExport _
  effFns     : List (EffFnDecl pol surface.modName impTys) := []

@[reducible] def TypedMod.base {pol : BoundaryPolicy} (cm : TypedMod pol) :
    BoundaryMod tsPrimSig pol where
  modName := cm.surface.modName
  impTys  := cm.impTys
  expTy   := exportsToRTy cm.surface.exports
  body    := cm.body

structure LinkedProject where
  brands      : List BrandMeta
  hUniqueTags : hasDuplicateNames (brands.map (·.tag)) = false
  numMods     : Nat
  dag         : ModuleDAG numMods (TypedMod (projectPol brands))
  hWellLinked : ∀ i : Fin numMods,
    dagSig (dag.mapImpl (·.base)) i = some (dag.impl i).base.expTy

@[reducible] def LinkedProject.pol (p : LinkedProject) : BoundaryPolicy :=
  projectPol p.brands

@[reducible] def LinkedProject.ownerOf (p : LinkedProject) : Tag → Option Mod :=
  ownerOfFromMeta p.brands

/-! ## 2. Acyclic Dependency Verification & `LinkedProject.assemble` -/

def buildVerifiedDeps {n : Nat} (names : List String) (i : Fin n) (depNames : List String) :
    Except String { ds : List (Fin n) // ∀ j ∈ ds, j.val < i.val } :=
  match depNames with
  | [] => .ok ⟨[], fun _ h => by cases h⟩
  | d :: rest => do
      let ⟨rs, hrs⟩ ← buildVerifiedDeps names i rest
      match names.idxOf? d with
      | none => .error s!"Unresolved sound module dependency '{d}'"
      | some idx =>
          if hlt : idx < i.val then
            let j : Fin n := ⟨idx, Nat.lt_trans hlt i.isLt⟩
            .ok ⟨j :: rs, fun k hk => by
              rcases List.mem_cons.mp hk with rfl | htail
              · exact hlt
              · exact hrs k htail⟩
          else
            .error s!"Non-acyclic dependency edge to '{d}' (index {idx} ≥ {i.val})"

def checkAllWellLinked {pol : BoundaryPolicy} {n : Nat}
    (dag : ModuleDAG n (TypedMod pol)) :
    Except String (PLift (∀ i : Fin n, dagSig (dag.mapImpl (·.base)) i = some (dag.impl i).base.expTy)) :=
  let rec go : (k : Nat) → (hk : k ≤ n) →
      Except String (PLift (∀ i : Fin n, i.val < k →
        dagSig (dag.mapImpl (·.base)) i = some (dag.impl i).base.expTy))
    | 0, _ => .ok ⟨fun i hi => absurd hi (Nat.not_lt_zero i.val)⟩
    | k + 1, hk => do
        let ⟨prev⟩ ← go k (Nat.le_of_succ_le hk)
        let cur : Fin n := ⟨k, hk⟩
        if heq : dagSig (dag.mapImpl (·.base)) cur = some (dag.impl cur).base.expTy then
          .ok ⟨fun i hi =>
            if hlt : i.val < k then prev i hlt
            else
              have hEqFin : i = cur := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.not_lt.mp hlt))
              hEqFin ▸ heq⟩
        else
          .error s!"DAG link signature mismatch at module '{(dag.impl cur).base.modName}'."
  do
    let ⟨all⟩ ← go n (Nat.le_refl n)
    .ok ⟨fun i => all i i.isLt⟩

/-- Front-end-independent smart constructor assembling a `LinkedProject` from declared brands
    and topologically ordered `TypedMod`s. -/
def LinkedProject.assemble
    (brands : List BrandMeta)
    (hUniq : hasDuplicateNames (brands.map (·.tag)) = false)
    (checkedList : List (TypedMod (projectPol brands))) :
    Except String LinkedProject := do
  let arr := checkedList.toArray
  let names := checkedList.map (·.base.modName)
  let n := arr.size
  let mut depList : List (Σ i : Fin n, { ds : List (Fin n) // ∀ j ∈ ds, j.val < i.val }) := []
  for hIdx : idx in [0:n] do
    let i : Fin n := ⟨idx, hIdx.upper⟩
    let cm := arr[i]
    let ds ← buildVerifiedDeps names i cm.surface.depNames
    depList := depList ++ [⟨i, ds⟩]
  let depsOf (i : Fin n) : { ds : List (Fin n) // ∀ j ∈ ds, j.val < i.val } :=
    match depList.find? (fun p => p.1 == i) with
    | some ⟨j, ds⟩ =>
        if hEq : j = i then hEq ▸ ds else ⟨[], fun _ h => by cases h⟩
    | none => ⟨[], fun _ h => by cases h⟩
  let dag : ModuleDAG n (TypedMod (projectPol brands)) := {
    deps    := fun i => (depsOf i).1
    acyclic := fun i j hj => (depsOf i).2 j hj
    impl    := fun i => arr[i]
  }
  let ⟨hLinked⟩ ← checkAllWellLinked dag
  pure {
    brands      := brands
    hUniqueTags := hUniq
    numMods     := n
    dag         := dag
    hWellLinked := hLinked
  }


/-! ## 1. Computable Total DAG Evaluation (`evalMod` parameterized by `ρ`) -/

/-- Total, computable evaluation of module `root` in a `LinkedProject` under an arbitrary
    type-variable environment `ρ`, guaranteed to succeed with exact export type
    `exportsToRTy (p.dag.impl root).surface.exports` via `evalDAG_of_dagSig`. -/
def LinkedProject.evalMod (p : LinkedProject) (ρ : String → Type) (root : Fin p.numMods) :
    SemTy ρ (exportsToRTy (p.dag.impl root).surface.exports) :=
  match h : evalDAG (ρ := ρ) (p.dag.mapImpl (·.base)) root with
  | some ⟨τ, val⟩ =>
      have hEq : τ = exportsToRTy (p.dag.impl root).surface.exports := by
        rcases evalDAG_of_dagSig (ρ := ρ) (p.dag.mapImpl (·.base)) root (p.hWellLinked root)
          with ⟨_, hev⟩
        exact (Sigma.mk.inj (Option.some.inj (h.symm.trans hev))).1
      hEq ▸ val
  | none =>
      False.elim (by
        rcases evalDAG_of_dagSig (ρ := ρ) (p.dag.mapImpl (·.base)) root (p.hWellLinked root)
          with ⟨_, hev⟩
        rw [hev] at h; cases h)

theorem LinkedProject.evalDAG_eq_evalMod (p : LinkedProject) (ρ : String → Type)
    (root : Fin p.numMods) :
    evalDAG (ρ := ρ) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, p.evalMod ρ root⟩ := by
  dsimp only [LinkedProject.evalMod]
  split
  · rename_i τ val h
    have hEq : τ = exportsToRTy (p.dag.impl root).surface.exports := by
      rcases evalDAG_of_dagSig (ρ := ρ) (p.dag.mapImpl (·.base)) root (p.hWellLinked root)
        with ⟨_, hev⟩
      exact (Sigma.mk.inj (Option.some.inj (h.symm.trans hev))).1
    cases hEq
    exact h
  · rename_i h
    rcases evalDAG_of_dagSig (ρ := ρ) (p.dag.mapImpl (·.base)) root (p.hWellLinked root)
      with ⟨_, hev⟩
    rw [hev] at h; cases h

theorem evalDAG_val_eq_evalMod {p : LinkedProject} {ρ : String → Type}
    {root : Fin p.numMods}
    {v : SemTy ρ (exportsToRTy (p.dag.impl root).surface.exports)}
    (hev : evalDAG (ρ := ρ) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, v⟩) :
    v = p.evalMod ρ root :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj (hev.symm.trans (p.evalDAG_eq_evalMod ρ root)))).2

/-- Concrete unit-environment DAG evaluation (`ρ = fun _ => Unit`). -/
abbrev LinkedProject.eval (p : LinkedProject) (root : Fin p.numMods) :
    SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl root).surface.exports) :=
  p.evalMod (fun _ => Unit) root

theorem LinkedProject.evalDAG_eq_eval (p : LinkedProject) (root : Fin p.numMods) :
    evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, p.eval root⟩ :=
  p.evalDAG_eq_evalMod (fun _ => Unit) root

theorem evalDAG_val_eq_eval {p : LinkedProject} {root : Fin p.numMods}
    {v : SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl root).surface.exports)}
    (hev : evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, v⟩) :
    v = p.eval root :=
  evalDAG_val_eq_evalMod hev


/-- An unowned tag (`findBrandMeta p.brands tag = none`) is a reader-free `Secret` (`(none, none)`). -/
@[reducible] def LinkedProject.isSecretTag (p : LinkedProject) (tag : Tag) : Prop :=
  findBrandMeta p.brands tag = none

/-- Boolean test for owned (`Brand` or `Opaque`) tags. -/
@[reducible] def LinkedProject.isOwnedTag (p : LinkedProject) (tag : Tag) : Bool :=
  (findBrandMeta p.brands tag).isSome


/-- All local introduction wrap gates emitted by module `i` for tags owned by module `i`. -/
def LinkedProject.localWrapGates (p : LinkedProject) (i : Fin p.numMods) :
    List (MultiOwnerGate tsPrimSig p.pol) :=
  (collectMultiOwnerGates p.ownerOf (p.dag.impl i).base.body).filter MultiOwnerGate.isWrap


/-- Apply a curried semantic function of type `paramsToRTy ps ret` to a right-nested argument tuple
    of type `SemTy ρ (paramsTupleRTy ps)`. -/
def applyArgs {ρ : String → Type} {ret : RTy tsPrimSig} :
    (ps : List DataTy) → SemTy ρ (paramsToRTy ps ret) →
    SemTy ρ (paramsTupleRTy ps) → SemTy ρ ret
  | [],      v, ()      => v
  | _ :: ps, f, (a, rs) => applyArgs ps (f a) rs


/-! ## 6. Linked Dependency Environments (`depEnvOf` / `evalDepEnv`), Contract Certificates & Graded Trust Non-Laundering -/

private theorem buildSemEnv_isSome_of_same_types {ρ : String → Type} :
    ∀ (impTys : List (RTy tsPrimSig))
      (xs ys : List (Option (EvalExport (sig := tsPrimSig) ρ))),
      xs.map (Option.map Sigma.fst) = ys.map (Option.map Sigma.fst) →
      (∃ env, buildSemEnv (ρ := ρ) impTys xs = some env) →
      ∃ env, buildSemEnv (ρ := ρ) impTys ys = some env
  | [], [], [], _, _ => ⟨(), rfl⟩
  | [], [], _ :: _, hEq, _ | [], _ :: _, [], hEq, _ => by cases hEq
  | [], _ :: _, _ :: _, _, ⟨_, h⟩ => by cases h
  | _ :: _, [], _, _, ⟨_, h⟩ => by cases h
  | _ :: _, _ :: _, [], hEq, _ => by cases hEq
  | τ :: tys, ox :: xs, oy :: ys, hEq, ⟨env, hX⟩ => by
      simp only [List.map_cons, List.cons.injEq] at hEq
      rcases hEq with ⟨hHead, hTail⟩
      cases ox with
      | none => cases hX
      | some ex =>
        cases oy with
        | none => simp at hHead
        | some ey =>
          rcases ex with ⟨τx, vx⟩
          rcases ey with ⟨τy, vy⟩
          simp only [Option.map_some, Option.some.injEq] at hHead
          subst hHead
          dsimp [buildSemEnv] at hX ⊢
          by_cases hty : τx = τ
          · subst hty
            simp only [↓reduceDIte] at hX ⊢
            cases hRestX : buildSemEnv (ρ := ρ) tys xs with
            | none => simp [hRestX] at hX
            | some envRest =>
              rcases buildSemEnv_isSome_of_same_types tys xs ys hTail ⟨envRest, hRestX⟩ with ⟨envY, hRestY⟩
              exact ⟨(vy, envY), by simp [hRestY]⟩
          · simp [hty] at hX

private theorem buildSemEnv_isSome_of_wellLinked {ρ : String → Type} (p : LinkedProject)
    (i : Fin p.numMods) :
    ∃ env : SemEnv ρ (p.dag.impl i).impTys,
      buildSemEnv (ρ := ρ) (p.dag.impl i).impTys
        ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.evalMod ρ j⟩)) =
      some env := by
  have hev := p.evalDAG_eq_evalMod ρ i
  rw [evalDAG_eq] at hev
  have hMap : ((p.dag.mapImpl (·.base)).deps i).map
      (evalDAG (ρ := ρ) (p.dag.mapImpl (·.base))) =
      (p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.evalMod ρ j⟩) := by
    apply List.map_congr_left
    intro j _
    exact p.evalDAG_eq_evalMod ρ j
  rw [hMap] at hev
  cases hB : buildSemEnv (ρ := ρ) (p.dag.impl i).impTys
      ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.evalMod ρ j⟩)) with
  | none =>
      change Option.map _ (buildSemEnv (ρ := ρ) (p.dag.impl i).impTys _) = _ at hev
      rw [hB] at hev; cases hev
  | some env => exact ⟨env, rfl⟩

private theorem buildSemEnv_isSome_any {ρ : String → Type} (p : LinkedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy ρ (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) :
    ∃ env : SemEnv ρ (p.dag.impl i).impTys,
      buildSemEnv (ρ := ρ) (p.dag.impl i).impTys
        ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, modVal j⟩)) =
      some env :=
  buildSemEnv_isSome_of_same_types (p.dag.impl i).impTys _ _ (by simp [List.map_map])
    (buildSemEnv_isSome_of_wellLinked (ρ := ρ) p i)

/-- Total computable dependency environment of module `i` under an arbitrary family of module
    export values `modVal` in any type-variable environment `ρ`. -/
def LinkedProject.depEnvOf {ρ : String → Type} (p : LinkedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy ρ (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) : SemEnv ρ (p.dag.impl i).impTys :=
  match h : buildSemEnv (ρ := ρ) (p.dag.impl i).impTys
      ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, modVal j⟩)) with
  | some env => env
  | none =>
      False.elim (by
        rcases buildSemEnv_isSome_any p modVal i with ⟨_, hSome⟩
        rw [hSome] at h; cases h)

theorem LinkedProject.buildSemEnv_eq_depEnvOf {ρ : String → Type} (p : LinkedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy ρ (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) :
    buildSemEnv (ρ := ρ) (p.dag.impl i).impTys
      ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, modVal j⟩)) =
    some (p.depEnvOf modVal i) := by
  dsimp only [LinkedProject.depEnvOf]
  split
  · rename_i env h; exact h
  · rename_i h
    rcases buildSemEnv_isSome_any p modVal i with ⟨_, hSome⟩
    rw [hSome] at h; cases h

/-- Total computable linked dependency environment of module `i` under `p.evalMod ρ`. -/
abbrev LinkedProject.evalDepEnvMod (p : LinkedProject) (ρ : String → Type) (i : Fin p.numMods) :
    SemEnv ρ (p.dag.impl i).impTys :=
  p.depEnvOf (p.evalMod ρ) i

/-- Total computable linked dependency environment of module `i` under `p.eval` (`ρ = Unit`). -/
abbrev LinkedProject.evalDepEnv (p : LinkedProject) (i : Fin p.numMods) :
    SemEnv (fun _ => Unit) (p.dag.impl i).impTys :=
  p.evalDepEnvMod (fun _ => Unit) i

theorem LinkedProject.buildSemEnv_eq_evalDepEnvMod (p : LinkedProject) (ρ : String → Type)
    (i : Fin p.numMods) :
    buildSemEnv (ρ := ρ) (p.dag.impl i).impTys
      ((p.dag.deps i).map (evalDAG (ρ := ρ) (p.dag.mapImpl (·.base)))) =
    some (p.evalDepEnvMod ρ i) := by
  have hMap : (p.dag.deps i).map (evalDAG (ρ := ρ) (p.dag.mapImpl (·.base))) =
      (p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.evalMod ρ j⟩) := by
    apply List.map_congr_left
    intro j _
    exact p.evalDAG_eq_evalMod ρ j
  rw [hMap]
  exact p.buildSemEnv_eq_depEnvOf (p.evalMod ρ) i

theorem LinkedProject.buildSemEnv_eq_evalDepEnv (p : LinkedProject) (i : Fin p.numMods) :
    buildSemEnv (ρ := fun _ => Unit) (p.dag.impl i).impTys
      ((p.dag.deps i).map (evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)))) =
    some (p.evalDepEnv i) :=
  p.buildSemEnv_eq_evalDepEnvMod (fun _ => Unit) i

/-- Evaluation of module `i` equals denoting its body under its linked dependency environment. -/
theorem LinkedProject.eval_eq_denote_evalDepEnv (p : LinkedProject) (i : Fin p.numMods) :
    p.eval i = denote (ρ := fun _ => Unit) (p.dag.impl i).body (p.evalDepEnv i) := by
  have hev := p.evalDAG_eq_eval i
  rw [evalDAG_eq] at hev
  have hB : buildSemEnv (ρ := fun _ => Unit) ((p.dag.mapImpl TypedMod.base).impl i).impTys
      (((p.dag.mapImpl TypedMod.base).deps i).map
        (evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl TypedMod.base))) =
      some (p.evalDepEnv i) := p.buildSemEnv_eq_evalDepEnv i
  rw [hB] at hev
  dsimp [Option.map, ModuleDAG.mapImpl, TypedMod.base] at hev
  exact (eq_of_heq (Sigma.mk.inj (Option.some.inj hev)).2).symm

/-- Predicate environment resolver under an arbitrary family of module export values `modVal`,
    overriding `selfIdx`'s own dependency environment with `selfDepEnv`. -/
def LinkedProject.resolvePredEnvOfWithSelf (p : LinkedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (selfIdx : Fin p.numMods)
    (selfDepEnv : SemEnv (fun _ => Unit) (p.dag.impl selfIdx).impTys) : PredEnvResolver :=
  fun modIdx? impTys =>
    match modIdx? with
    | none =>
        if hImp : (p.dag.impl selfIdx).impTys = impTys then
          some (hImp ▸ selfDepEnv)
        else none
    | some k =>
        if hLt : k < p.numMods then
          let predIdx : Fin p.numMods := ⟨k, hLt⟩
          if hImp : (p.dag.impl predIdx).impTys = impTys then
            some (hImp ▸ p.depEnvOf modVal predIdx)
          else none
        else none

/-- Predicate environment resolver under an arbitrary family of module export values `modVal`. -/
abbrev LinkedProject.resolvePredEnvOf (p : LinkedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (selfIdx : Fin p.numMods) : PredEnvResolver :=
  p.resolvePredEnvOfWithSelf modVal selfIdx (p.depEnvOf modVal selfIdx)

/-- Owner-pinned predicate environment resolver for module `selfIdx`, overriding `selfIdx`'s own
    dependency environment with `selfDepEnv` (enabling Abstract-mode callee mutation). -/
abbrev LinkedProject.resolvePredEnvWithSelf (p : LinkedProject) (selfIdx : Fin p.numMods)
    (selfDepEnv : SemEnv (fun _ => Unit) (p.dag.impl selfIdx).impTys) : PredEnvResolver :=
  p.resolvePredEnvOfWithSelf p.eval selfIdx selfDepEnv

/-- Standard concrete predicate environment resolver for module `selfIdx`. -/
abbrev LinkedProject.resolvePredEnv (p : LinkedProject) (selfIdx : Fin p.numMods) :
    PredEnvResolver :=
  p.resolvePredEnvOf p.eval selfIdx

/-- Callee dependency environment resolver under an arbitrary `ρ`-indexed family of module export
    values `modVal`. -/
def LinkedProject.resolveCalleeDepEnvOf {ρ : String → Type} (p : LinkedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy ρ (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SemEnv ρ cobl.calleeImpTys) :=
  let targetIdx? : Option (Fin p.numMods) :=
    match cobl.calleeDepIdx? with
    | none   => some i
    | some k => if hLt : k < p.numMods then some ⟨k, hLt⟩ else none
  match targetIdx? with
  | none => none
  | some calleeIdx =>
      if hImp : (p.dag.impl calleeIdx).impTys = cobl.calleeImpTys then
        some (hImp ▸ p.depEnvOf modVal calleeIdx)
      else none

/-- Resolve a `CallObl`'s callee dependency environment `SemEnv _ cobl.calleeImpTys` from `p` at `ρ = Unit`. -/
abbrev LinkedProject.resolveCalleeDepEnv? (p : LinkedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SemEnv (fun _ => Unit) cobl.calleeImpTys) :=
  p.resolveCalleeDepEnvOf p.eval i cobl

/-- Project-linked single-input evaluator for a unified `CallObl` in module `i`:
    delegates to `CallObl.evalAt` when `resolveCalleeDepEnv?` succeeds and returns `some false`
    if callee dependency resolution fails. -/
def LinkedProject.callOblEval (p : LinkedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (paramEnv : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy)) : Option Bool :=
  match p.resolveCalleeDepEnv? i cobl with
  | some calleeDepEnv => cobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv paramEnv
  | none              => some false

/-- Project-linked validity of a unified `callRequires` / `refinement` obligation `cobl` in module `i`:
    callee dependency resolves cleanly to `calleeDepEnv` and `cobl.holdsAt` holds under
    `(p.resolvePredEnv i, p.evalDepEnv i, calleeDepEnv)`. -/
def LinkedProject.callOblHolds (p : LinkedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) : Prop :=
  ∃ calleeDepEnv,
    p.resolveCalleeDepEnv? i cobl = some calleeDepEnv ∧
    cobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv

theorem LinkedProject.callOblHolds_of_resolve (p : LinkedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    {calleeDepEnv : SemEnv (fun _ => Unit) cobl.calleeImpTys}
    (hRes : p.resolveCalleeDepEnv? i cobl = some calleeDepEnv) :
    p.callOblHolds i cobl ↔ EvalHolds (cobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv) := by
  constructor
  · rintro ⟨env', hRes', hHolds⟩
    rw [hRes] at hRes'
    cases Option.some.inj hRes'
    exact (cobl.holdsAt_iff_eval (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv).mp hHolds
  · intro hEval
    exact ⟨calleeDepEnv, hRes,
      (cobl.holdsAt_iff_eval (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv).mpr hEval⟩

/-- Unified project-indexed obligation carrier covering BOTH `ensures` (`ModObl`) and
    call-site `callRequires` / `refinement` (`CallObl`). Serves as the single obligation
    domain for `Residual.Tool`, `Residual.Cert`, and `Residual.GradedCert` across `SoundTs/Verify`. -/
inductive ProjectObl (p : LinkedProject) where
  | ensures (modIdx : Fin p.numMods) (mobl : ModObl p.pol (p.dag.impl modIdx).impTys)
  | call    (modIdx : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl modIdx).impTys)

def ProjectObl.paramTys {p : LinkedProject} : ProjectObl p → List DataTy
  | .ensures _ m => m.paramTys
  | .call    _ c => c.paramTys

/-- Semantic validity of a `ProjectObl` fixed at the concrete project environment `p.eval`. -/
def ProjectObl.holds (p : LinkedProject) : ProjectObl p → Prop
  | .ensures i mobl => mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i)
  | .call    i cobl => p.callOblHolds i cobl

/-- Local `ensures` obligations of module `i` as `ProjectObl p`. -/
def LinkedProject.localEnsuresObls (p : LinkedProject) (i : Fin p.numMods) :
    List (ProjectObl p) :=
  (p.dag.impl i).contracts.localObls.map (ProjectObl.ensures i)

/-- Local `callRequires` / `refinement` obligations of module `i` as `ProjectObl p`. -/
def LinkedProject.localCallObls (p : LinkedProject) (i : Fin p.numMods) :
    List (ProjectObl p) :=
  (p.dag.impl i).contracts.callObls.map (ProjectObl.call i)

/-- All local obligations (`ensures` + `callObls`) of module `i`. -/
def LinkedProject.localProjectObls (p : LinkedProject) (i : Fin p.numMods) :
    List (ProjectObl p) :=
  p.localEnsuresObls i ++ p.localCallObls i

/-- Transitive `ensures` obligations across module `root` and all reachable upstream dependencies. -/
def LinkedProject.transitiveEnsuresObls (p : LinkedProject) (root : Fin p.numMods) :
    List (ProjectObl p) :=
  p.localEnsuresObls root ++
    (mapAttach (p.dag.deps root) (fun j hj =>
      have : j.val < root.val := p.dag.acyclic root j hj
      p.transitiveEnsuresObls j)).flatten
termination_by root.val

/-- Complete project obligation checklist (`ensures` + `callObls` across all modules in topological order). -/
def LinkedProject.allProjectObls (p : LinkedProject) : List (ProjectObl p) :=
  ((List.finRange p.numMods).map p.localProjectObls).flatten

theorem LinkedProject.mem_transitiveEnsuresObls (p : LinkedProject) (root : Fin p.numMods)
    (o : ProjectObl p) :
    o ∈ p.transitiveEnsuresObls root ↔
      o ∈ p.localEnsuresObls root ∨ ∃ j ∈ p.dag.deps root, o ∈ p.transitiveEnsuresObls j := by
  rw [LinkedProject.transitiveEnsuresObls, List.mem_append, mem_flatMap_mapAttach]
  simp only [exists_prop]

theorem LinkedProject.reachable_localEnsuresObls_in_transitive (p : LinkedProject)
    {src dst : Fin p.numMods} (hReach : Reachable p.dag src dst)
    {o : ProjectObl p} (hLoc : o ∈ p.localEnsuresObls dst) :
    o ∈ p.transitiveEnsuresObls src := by
  induction hReach with
  | refl i => exact (p.mem_transitiveEnsuresObls i o).mpr (Or.inl hLoc)
  | step hDep _ ih => exact (p.mem_transitiveEnsuresObls _ o).mpr (Or.inr ⟨_, hDep, ih hLoc⟩)

theorem LinkedProject.mem_allProjectObls_of_local (p : LinkedProject) (i : Fin p.numMods)
    {o : ProjectObl p} (hLoc : o ∈ p.localProjectObls i) :
    o ∈ p.allProjectObls :=
  List.mem_flatten.mpr ⟨p.localProjectObls i, List.mem_map_of_mem (List.mem_finRange i), hLoc⟩


/-- Total computable evaluation of module `root` in `tsEffTypeEnv`. -/
abbrev LinkedProject.evalEffMod (p : LinkedProject) (root : Fin p.numMods) :
    SemTy tsEffTypeEnv (exportsToRTy (p.dag.impl root).surface.exports) :=
  p.evalMod tsEffTypeEnv root

theorem LinkedProject.evalDAG_tsEff_eq (p : LinkedProject) (root : Fin p.numMods) :
    evalDAG (ρ := tsEffTypeEnv) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, p.evalEffMod root⟩ :=
  p.evalDAG_eq_evalMod tsEffTypeEnv root

/-- Total computable evaluation of module `i`'s linked dependency environment in `tsEffTypeEnv`. -/
abbrev LinkedProject.evalDepEnvEff (p : LinkedProject) (i : Fin p.numMods) :
    SemEnv tsEffTypeEnv (p.dag.impl i).impTys :=
  p.evalDepEnvMod tsEffTypeEnv i

theorem LinkedProject.buildSemEnvEff_eq_evalDepEnvEff (p : LinkedProject) (i : Fin p.numMods) :
    buildSemEnv (ρ := tsEffTypeEnv) (p.dag.impl i).impTys
      ((p.dag.deps i).map (evalDAG (ρ := tsEffTypeEnv) (p.dag.mapImpl (·.base)))) =
    some (p.evalDepEnvEff i) :=
  p.buildSemEnv_eq_evalDepEnvMod tsEffTypeEnv i


/-- Resolve a `CallObl`'s callee dependency environment `SemEnv tsEffTypeEnv cobl.calleeImpTys` from `p`. -/
abbrev LinkedProject.resolveCalleeDepEnvEff? (p : LinkedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SemEnv tsEffTypeEnv cobl.calleeImpTys) :=
  p.resolveCalleeDepEnvOf p.evalEffMod i cobl

/-- Collect all unowned (`Secret`) tags appearing in an `RTy tsPrimSig`. -/
def LinkedProject.collectSecretTags (p : LinkedProject) : RTy tsPrimSig → List Tag
  | .int | .bool | .base _ | .tvar _ => []
  | .pair a b | .sum a b | .arr a b  => p.collectSecretTags a ++ p.collectSecretTags b
  | .list a                          => p.collectSecretTags a
  | .box tag a =>
      let rest := p.collectSecretTags a
      if p.isOwnedTag tag then rest else tag :: rest

/-- Collect all unowned (`Secret`) tags appearing in an `EffFnDecl`'s params, return, cap, and res signatures. -/
def LinkedProject.effFnSecretTags (p : LinkedProject) {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl p.pol m impTys) : List Tag :=
  (fn.paramTys.flatMap fun d => p.collectSecretTags d.toRTy) ++
  p.collectSecretTags fn.retTy.toRTy ++
  (fn.capSpecs.flatMap fun s => p.collectSecretTags s.argTy.toRTy ++ p.collectSecretTags s.resTy.toRTy) ++
  (fn.resSpecs.flatMap fun s => p.collectSecretTags s.argTy.toRTy ++ p.collectSecretTags s.handleTy.toRTy)


end SoundTs
