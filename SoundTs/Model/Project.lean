import Residual.Bridge.ModularBoundary
import SoundTs.Model.Types
import SoundTs.Model.Contract
import SoundTs.Model.Effect

/-!
  SoundTs/Model/Project.lean
  ===========================
  Pure verification model (ZERO dependency on `Frontend`, `Lean.Data.Json`, `IO`, or `Span`):
  - Policy-checked modules (`CheckedMod`) with erasure-invisible `ModContractInfo` hooks.
  - Linked multi-module project (`VerifiedProject`) and front-end-independent `VerifiedProject.assemble`.

  ZERO `partial def`, ZERO `sorry`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Checked Modules & `VerifiedProject` -/

structure CheckedMod (pol : BoundaryPolicy) where
  surface    : ModSurfaceMeta
  impTys     : List (RTy tsPrimSig)
  body       : Term tsPrimSig pol surface.modName impTys (exportsToRTy surface.exports)
  contracts  : ModContractInfo pol surface impTys := ModContractInfo.empty
  hContracts : contracts.SoundPerExport body := by exact ModContractInfo.empty_soundPerExport _
  effFns     : List (EffFnDecl pol surface.modName impTys) := []

@[reducible] def CheckedMod.base {pol : BoundaryPolicy} (cm : CheckedMod pol) :
    BoundaryMod tsPrimSig pol where
  modName := cm.surface.modName
  impTys  := cm.impTys
  expTy   := exportsToRTy cm.surface.exports
  body    := cm.body

structure VerifiedProject where
  brands      : List BrandMeta
  hUniqueTags : hasDuplicateNames (brands.map (·.tag)) = false
  numMods     : Nat
  dag         : ModuleDAG numMods (CheckedMod (projectPol brands))
  hWellLinked : ∀ i : Fin numMods,
    dagSig (dag.mapImpl (·.base)) i = some (dag.impl i).base.expTy

@[reducible] def VerifiedProject.pol (p : VerifiedProject) : BoundaryPolicy :=
  projectPol p.brands

@[reducible] def VerifiedProject.ownerOf (p : VerifiedProject) : Tag → Option Mod :=
  ownerOfFromMeta p.brands

/-! ## 2. Acyclic Dependency Verification & `VerifiedProject.assemble` -/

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
    (dag : ModuleDAG n (CheckedMod pol)) :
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

/-- Front-end-independent smart constructor assembling a `VerifiedProject` from declared brands
    and topologically ordered `CheckedMod`s. -/
def VerifiedProject.assemble
    (brands : List BrandMeta)
    (hUniq : hasDuplicateNames (brands.map (·.tag)) = false)
    (checkedList : List (CheckedMod (projectPol brands))) :
    Except String VerifiedProject := do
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
  let dag : ModuleDAG n (CheckedMod (projectPol brands)) := {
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

end SoundTs
