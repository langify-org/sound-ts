import SoundTs.Model.Project

/-!
  SoundTs/Model/Cert.lean
  ========================
  Machine-checked soundness theorems (ZERO dependency on `Frontend`, `Json`, or `IO`):
  `Residual.gateExtractor`, `Residual.collectMultiOwnerGates_wrapOnly_sound`, and
  `Residual.graph_cert`:
  1. `verifiedProject_sound`: residual `Γ` soundness (`Residual.Cert`).
  2. `verifiedProject_zero_residual_unconditional`: zero-gate projects hold unconditionally.
  3. `verifiedProject_non_owner_zero_local_obls`: non-owner modules contribute `[]` to `Γ`.
  4. `VerifiedProject.decl_tracked`: non-vacuity and exact predicate faithfulness.
  5. `checkDataRel_iff_rel`: exact equivalence between executable `checkDataRel` (used in
     Value-Seam differential testing against JS `validateAndFreeze` / `boundary`) and the
     upstream semantic relation `Rel ... (PosBoxRelFamily (trackedPreds ...))`.

  ZERO `sorry`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Modular Residual Soundness Certificates -/

def VerifiedProject.extractor (p : VerifiedProject) :
    ModularExtractor
      (MultiOwnerGate.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit)
        p.ownerOf (declBrandPs p.decls))
      (CheckedMod p.ownerOf p.decls)
      (Option (RTy tsPrimSig)) :=
  gateExtractor p.ownerOf (declBrandPs p.decls)
    (fun m => m.base)
    (fun m => (collectMultiOwnerGates p.ownerOf m.base.body).filter MultiOwnerGate.isWrap)
    (fun m h => collectMultiOwnerGates_wrapOnly_sound p.ownerOf (declBrandPs p.decls) m.base.body m.hDecl h)
    (projectPol_intro_owner p.brands)

def VerifiedProject.localResidual (p : VerifiedProject) (i : Fin p.numMods) :
    List (MultiOwnerGate tsPrimSig p.pol) :=
  localOblsOf p.extractor p.dag i

def VerifiedProject.residualObls (p : VerifiedProject) (root : Fin p.numMods) :
    List (MultiOwnerGate tsPrimSig p.pol) :=
  transitiveObls p.extractor p.dag root

theorem verifiedProject_sound (p : VerifiedProject) (root : Fin p.numMods) :
    Cert (MultiOwnerGate.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit)
            p.ownerOf (declBrandPs p.decls))
         (p.residualObls root)
         (∃ (v : SemTy (fun _ => Unit) (p.dag.impl root).base.expTy),
           evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root =
             some ⟨(p.dag.impl root).base.expTy, v⟩ ∧
           Rel (fun _ x y => x = y)
             (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
             (p.dag.impl root).base.expTy v v) := by
  have hSpec : specOf p.extractor p.dag root = some (p.dag.impl root).base.expTy :=
    (specOf_gateExtractor_eq_dagSig _ _ _ _ _ _ p.dag root).trans (p.hWellLinked root)
  exact ⟨fun hAll => (graph_cert p.extractor p.dag root).sound hAll _ hSpec⟩

theorem verifiedProject_zero_residual_unconditional (p : VerifiedProject) (root : Fin p.numMods)
    (hEmpty : p.residualObls root = []) :
    ∃ (v : SemTy (fun _ => Unit) (p.dag.impl root).base.expTy),
      evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root =
        some ⟨(p.dag.impl root).base.expTy, v⟩ ∧
      Rel (fun _ x y => x = y)
        (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
        (p.dag.impl root).base.expTy v v :=
  (verifiedProject_sound p root).sound (by rw [hEmpty]; intro _ h; cases h)

theorem verifiedProject_non_owner_zero_local_obls (p : VerifiedProject) (i : Fin p.numMods)
    (hNoOwn : ∀ tag, p.ownerOf tag ≠ some (p.dag.impl i).base.modName) :
    p.localResidual i = [] := by
  dsimp [VerifiedProject.localResidual, localOblsOf, VerifiedProject.extractor, gateExtractor]
  rw [collectMultiOwnerGates_non_owner_nil p.ownerOf hNoOwn (p.dag.impl i).base.body]
  rfl

/-! ## 2. Non-Vacuity & Exact Predicate Faithfulness -/

private theorem find?_eq_some_of_mem_unique {α : Type} (key : α → String) :
    ∀ (xs : List α), hasDuplicateNames (xs.map key) = false →
      ∀ x ∈ xs, xs.find? (fun y => key y == key x) = some x
  | [], _, _, h => by cases h
  | y :: ys, hUniq, x, hx => by
      dsimp [hasDuplicateNames, List.map] at hUniq
      have hNotIn : (ys.map key).contains (key y) = false := by
        cases hc : (ys.map key).contains (key y)
        · rfl
        · rw [hc] at hUniq; simp at hUniq
      have hRest : hasDuplicateNames (ys.map key) = false := by
        rw [hNotIn] at hUniq; simpa using hUniq
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp [List.find?]
      · have hne : (key y == key x) = false := by
          cases heq : (key y == key x)
          · rfl
          · have hky : key y = key x := beq_iff_eq.mp heq
            have hIn : key y ∈ ys.map key := hky ▸ List.mem_map_of_mem hmem
            have hct : (ys.map key).contains (key y) = true := List.elem_eq_true_of_mem hIn
            rw [hNotIn] at hct; cases hct
        simp only [List.find?, hne]
        exact find?_eq_some_of_mem_unique key ys hRest x hmem

theorem VerifiedProject.decl_tracked (p : VerifiedProject) {cb : CompiledBrand p.pol}
    (hMem : cb ∈ p.decls) :
    p.ownerOf cb.info.tag = some cb.info.owner ∧
    (∀ v : SemTy (fun _ => Unit) cb.info.carrier.toRTy,
      declBrandPs p.decls cb.info.tag cb.info.carrier.toRTy v ↔
        denote (ρ := fun _ => Unit) cb.pred (v, ()) = true) := by
  have hUniqDecls : hasDuplicateNames (p.decls.map (fun b => b.info.tag)) = false := by
    have hMap : p.decls.map (fun b => b.info.tag) = p.brands.map (·.tag) :=
      List.map_map.symm.trans (congrArg (List.map (·.tag)) p.hBrandSync)
    rw [hMap]
    exact p.hUniqueTags
  have hFindDecl : p.decls.find? (fun b => b.info.tag == cb.info.tag) = some cb :=
    find?_eq_some_of_mem_unique (fun b => b.info.tag) p.decls hUniqDecls cb hMem
  have hInfoMem : cb.info ∈ p.brands := p.hBrandSync ▸ List.mem_map_of_mem hMem
  have hFindMeta : p.brands.find? (fun b => b.tag == cb.info.tag) = some cb.info :=
    find?_eq_some_of_mem_unique (·.tag) p.brands p.hUniqueTags cb.info hInfoMem
  refine ⟨?_, ?_⟩
  · dsimp [VerifiedProject.ownerOf, ownerOfFromMeta]
    rw [hFindMeta]
    rfl
  · intro v
    dsimp [declBrandPs]
    rw [hFindDecl]
    exact ⟨fun ⟨h, hv⟩ => by cases h; exact hv, fun hv => ⟨rfl, hv⟩⟩

/-! ## 3. Machine-Checked Value-Seam Validator (`checkDataRel_iff_rel`) -/

mutual
  def checkBaseRel {pol : BoundaryPolicy} (decls : BrandTable pol) :
      (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → Bool
    | .str,  _ => true
    | .big,  _ => true
    | .bool, _ => true
    | .record fs, v => checkFieldsRel decls fs v
    | .brand tag carrier, v =>
        let innerOk := checkBaseRel decls carrier v
        let predOk :=
          match decls.find? (fun b => b.info.tag == tag) with
          | some cb =>
              if hEq : carrier.toRTy = cb.info.carrier.toRTy then
                denote (ρ := fun _ => Unit) cb.pred (hEq ▸ v, ())
              else false
          | none => true
        innerOk && predOk

  def checkFieldsRel {pol : BoundaryPolicy} (decls : BrandTable pol) :
      (fs : List (String × Bool × BaseTy)) → SemTy (fun _ => Unit) (fieldsToRTy fs) → Bool
    | [], _ => true
    | (_, opt, b) :: rest, (v, r) =>
        checkOptBaseRel decls opt b v && checkFieldsRel decls rest r

  def checkOptBaseRel {pol : BoundaryPolicy} (decls : BrandTable pol) :
      (opt : Bool) → (b : BaseTy) → SemTy (fun _ => Unit) (optRTy opt b.toRTy) → Bool
    | false, b, v => checkBaseRel decls b v
    | true,  b, v =>
        match v with
        | .inl x => checkBaseRel decls b x
        | .inr _ => true
end

@[reducible] def checkDataRel {pol : BoundaryPolicy} (decls : BrandTable pol)
    (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) : Bool :=
  checkOptBaseRel decls d.opt d.base v

private theorem find?_map_eq {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ (xs : List α), (xs.map f).find? q = (xs.find? (fun x => q (f x))).map f
  | [] => rfl
  | x :: xs => by
      simp only [List.map, List.find?]
      cases h : q (f x) <;> simp [find?_map_eq f q xs]

private theorem ownerOf_eq_find?_decls (p : VerifiedProject) (tag : Tag) :
    p.ownerOf tag = (p.decls.find? (fun b => b.info.tag == tag)).map (fun cb => cb.info.owner) := by
  dsimp [VerifiedProject.ownerOf, ownerOfFromMeta]
  have h : p.brands.find? (fun b => b.tag == tag) =
      (p.decls.find? (fun b => b.info.tag == tag)).map (·.info) := by
    calc p.brands.find? (fun b => b.tag == tag)
      _ = (p.decls.map (·.info)).find? (fun b => b.tag == tag) :=
            congrArg (List.find? (fun b => b.tag == tag)) p.hBrandSync.symm
      _ = (p.decls.find? (fun b => b.info.tag == tag)).map (·.info) :=
            find?_map_eq (·.info) (fun b => b.tag == tag) p.decls
  rw [h]
  cases p.decls.find? (fun b => b.info.tag == tag) <;> rfl

mutual
  theorem checkBaseRel_iff_rel (p : VerifiedProject) :
      ∀ (b : BaseTy) (v : SemTy (fun _ => Unit) b.toRTy),
        checkBaseRel p.decls b v = true ↔
          Rel (fun _ x y => x = y)
            (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
            b.toRTy v v
    | .str,  v => by rw [checkBaseRel]; dsimp [BaseTy.toRTy, Rel]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    | .big,  v => by rw [checkBaseRel]; dsimp [BaseTy.toRTy, Rel]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    | .bool, v => by rw [checkBaseRel]; dsimp [BaseTy.toRTy, Rel]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    | .record fs, v => by
        rw [checkBaseRel]; dsimp [BaseTy.toRTy]; exact checkFieldsRel_iff_rel p fs v
    | .brand tag carrier, v => by
        rw [checkBaseRel]
        dsimp only [BaseTy.toRTy, Rel, PosBoxRelFamily, trackedPreds, declBrandPs]
        rw [Bool.and_eq_true, ownerOf_eq_find?_decls p tag]
        have ih := checkBaseRel_iff_rel p carrier v
        cases hFind : p.decls.find? (fun b => b.info.tag == tag) with
        | none =>
            dsimp only [Option.map_none]
            rw [ih]
            exact ⟨fun ⟨hIn, _⟩ => ⟨hIn, True.intro, True.intro⟩, fun ⟨hIn, _, _⟩ => ⟨hIn, rfl⟩⟩
        | some cb =>
            dsimp only [Option.map_some]
            rw [ih]
            by_cases hEq : carrier.toRTy = cb.info.carrier.toRTy
            · rw [dite_eq_left hEq]
              exact ⟨fun ⟨hIn, hPred⟩ => ⟨hIn, ⟨hEq, hPred⟩, ⟨hEq, hPred⟩⟩,
                     fun ⟨hIn, ⟨_, hPred⟩, _⟩ => ⟨hIn, hPred⟩⟩
            · rw [dite_eq_right hEq]
              exact ⟨fun ⟨_, hF⟩ => Bool.noConfusion hF, fun ⟨_, ⟨h', _⟩, _⟩ => absurd h' hEq⟩

  theorem checkFieldsRel_iff_rel (p : VerifiedProject) :
      ∀ (fs : List (String × Bool × BaseTy)) (v : SemTy (fun _ => Unit) (fieldsToRTy fs)),
        checkFieldsRel p.decls fs v = true ↔
          Rel (fun _ x y => x = y)
            (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
            (fieldsToRTy fs) v v
    | [], v => by rw [checkFieldsRel]; dsimp [fieldsToRTy, Rel]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    | (_, opt, b) :: rest, (v, r) => by
        rw [checkFieldsRel]
        dsimp only [fieldsToRTy, Rel]
        rw [Bool.and_eq_true, checkOptBaseRel_iff_rel p opt b v, checkFieldsRel_iff_rel p rest r]

  theorem checkOptBaseRel_iff_rel (p : VerifiedProject) :
      ∀ (opt : Bool) (b : BaseTy) (v : SemTy (fun _ => Unit) (optRTy opt b.toRTy)),
        checkOptBaseRel p.decls opt b v = true ↔
          Rel (fun _ x y => x = y)
            (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
            (optRTy opt b.toRTy) v v
    | false, b, v => by rw [checkOptBaseRel]; exact checkBaseRel_iff_rel p b v
    | true,  b, .inl x => by rw [checkOptBaseRel]; exact checkBaseRel_iff_rel p b x
    | true,  _, .inr _ => by rw [checkOptBaseRel]; dsimp [optRTy, Rel]; exact ⟨fun _ => rfl, fun _ => rfl⟩
end

/-- **Value-Seam Specification Theorem (`checkDataRel_iff_rel`)**:
    For every `p : VerifiedProject`, every `d : DataTy`, and every value `v`, executable
    `checkDataRel p.decls d v = true` holds IF AND ONLY IF `v` satisfies the exact upstream
    logical relation `Rel ... (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))`. -/
theorem checkDataRel_iff_rel (p : VerifiedProject) (d : DataTy)
    (v : SemTy (fun _ => Unit) d.toRTy) :
    checkDataRel p.decls d v = true ↔
      Rel (fun _ x y => x = y)
        (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
        d.toRTy v v :=
  checkOptBaseRel_iff_rel p d.opt d.base v

end SoundTs
