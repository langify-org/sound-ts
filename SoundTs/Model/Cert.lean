import SoundTs.Model.Project

/-!
  SoundTs/Model/Cert.lean
  ========================
  Machine-checked soundness theorems (ZERO dependency on `Frontend`, `Json`, or `IO`):
  `Residual.evalDAG_of_dagSig`, `Residual.gateExtractor`, `Residual.collectMultiOwnerGates_wrapOnly_sound`,
  `Residual.graph_cert`, and `Residual.dag_negative_seal_set_rel`:
  1. `VerifiedProject.eval` & `VerifiedProject.evalDAG_eq_eval`: computable total DAG evaluation.
  2. `verifiedProject_sound`, `verifiedProject_zero_residual_unconditional`, &
     `verifiedProject_non_owner_zero_local_obls`: residual `Γ` soundness (`Residual.Cert`) for Positive Seals.
  3. `VerifiedProject.decl_tracked`: non-vacuity and exact predicate faithfulness.
  4. `checkDataRel_iff_rel`: exact equivalence between executable `checkDataRel` (used in
     Value-Seam differential testing against JS `validateAndFreeze` / `boundary`) and the
     upstream semantic relation `Rel ... (PosBoxRelFamily (trackedPreds ...))`.
  5. `verifiedProject_noninterference`, `verifiedProject_export_fn_rel`,
     `verifiedProject_export_fn_sound`, & `verifiedProject_export_fn_noninterference`:
     `Rbox`-parametric per-export soundness (Positive Seals) and unconditional project-level /
     per-export multi-argument non-interference for every unowned (Secret) tag, even when Positive
     Seals coexist in the return type (`verifiedProject_rel_eq_of_no_secret`).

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

/-- Total, computable evaluation of module `root` in a `VerifiedProject`, guaranteed to succeed
    with exact export type `exportsToRTy (p.dag.impl root).surface.exports` via `evalDAG_of_dagSig`. -/
def VerifiedProject.eval (p : VerifiedProject) (root : Fin p.numMods) :
    SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl root).surface.exports) :=
  match h : evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root with
  | some ⟨τ, val⟩ =>
      have hEq : τ = exportsToRTy (p.dag.impl root).surface.exports := by
        rcases evalDAG_of_dagSig (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root (p.hWellLinked root)
          with ⟨_, hev⟩
        exact (Sigma.mk.inj (Option.some.inj (h.symm.trans hev))).1
      hEq ▸ val
  | none =>
      False.elim (by
        rcases evalDAG_of_dagSig (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root (p.hWellLinked root)
          with ⟨_, hev⟩
        rw [hev] at h; cases h)

theorem VerifiedProject.evalDAG_eq_eval (p : VerifiedProject) (root : Fin p.numMods) :
    evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, p.eval root⟩ := by
  dsimp only [VerifiedProject.eval]
  split
  · rename_i τ val h
    have hEq : τ = exportsToRTy (p.dag.impl root).surface.exports := by
      rcases evalDAG_of_dagSig (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root (p.hWellLinked root)
        with ⟨_, hev⟩
      exact (Sigma.mk.inj (Option.some.inj (h.symm.trans hev))).1
    cases hEq
    exact h
  · rename_i h
    rcases evalDAG_of_dagSig (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root (p.hWellLinked root)
      with ⟨_, hev⟩
    rw [hev] at h; cases h

private theorem evalDAG_val_eq_eval {p : VerifiedProject} {root : Fin p.numMods}
    {v : SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl root).surface.exports)}
    (hev : evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, v⟩) :
    v = p.eval root :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj (hev.symm.trans (p.evalDAG_eq_eval root)))).2

theorem verifiedProject_sound (p : VerifiedProject) (root : Fin p.numMods) :
    Cert (MultiOwnerGate.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit)
            p.ownerOf (declBrandPs p.decls))
         (p.residualObls root)
         (Rel (fun _ x y => x = y)
           (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
           (exportsToRTy (p.dag.impl root).surface.exports)
           (p.eval root) (p.eval root)) := by
  have hSpec : specOf p.extractor p.dag root = some (p.dag.impl root).base.expTy :=
    (specOf_gateExtractor_eq_dagSig _ _ _ _ _ _ p.dag root).trans (p.hWellLinked root)
  refine ⟨fun hAll => ?_⟩
  rcases (graph_cert p.extractor p.dag root).sound hAll _ hSpec with ⟨v, hev, hRel⟩
  exact evalDAG_val_eq_eval hev ▸ hRel

theorem verifiedProject_zero_residual_unconditional (p : VerifiedProject) (root : Fin p.numMods)
    (hEmpty : p.residualObls root = []) :
    Rel (fun _ x y => x = y)
      (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
      (exportsToRTy (p.dag.impl root).surface.exports)
      (p.eval root) (p.eval root) :=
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

/-! ## 4. Unconditional Project-Level Negative-Seal Non-Interference -/

/-- An unowned tag (`p.ownerOf tag = none`) is a reader-free Negative Seal (`Secret`):
    `p.pol.canIntro tag m = false` and `p.pol.canElim tag m = false` in every module `m`. -/
@[reducible] def VerifiedProject.isSecretTag (p : VerifiedProject) (tag : Tag) : Prop :=
  p.ownerOf tag = none

@[reducible] def VerifiedProject.isOwnedTag (p : VerifiedProject) (tag : Tag) : Bool :=
  (p.ownerOf tag).isSome

/-- **Unconditional Project-Level Non-Interference (`verifiedProject_noninterference`)**:
    For EVERY `VerifiedProject` and EVERY module `root` — regardless of DAG topology, regardless
    of residual gates `Γ`, and regardless of whether Positive Seals are also present — `p.eval root`
    satisfies `Rel ... (NegBoxRelSet p.isSecretTag)`.

    Every exported function maps any two input tuples that agree outside unowned (Secret) tags
    to outputs that agree outside unowned (Secret) tags. -/
theorem verifiedProject_noninterference (p : VerifiedProject) (root : Fin p.numMods) :
    Rel (fun _ x y => x = y) (NegBoxRelSet p.isSecretTag)
      (exportsToRTy (p.dag.impl root).surface.exports)
      (p.eval root) (p.eval root) := by
  rcases dag_negative_seal_set_rel (ρ := fun _ => Unit) p.isSecretTag
      (p.dag.mapImpl (·.base)) root
      (fun k _ tag hSec => by
        dsimp [ModuleDAG.mapImpl, VerifiedProject.pol]
        rw [projectPol_elim_unowned p.brands tag _ hSec]
        decide)
      (p.hWellLinked root) with ⟨v, hev, hRel⟩
  exact evalDAG_val_eq_eval hev ▸ hRel

/-- On any first-order type containing NO unowned (Secret) tags — including types containing
    Positive Seals (`AdminUser`, `AuthorizedTask`, records, optionals) — `NegBoxRelSet p.isSecretTag`
    collapses to strict propositional equality `v₁ = v₂`. -/
theorem verifiedProject_rel_eq_of_no_secret (p : VerifiedProject) {τ : RTy tsPrimSig}
    (hNoSec : τ.firstOrderBoxPred p.isOwnedTag = true)
    {v₁ v₂ : SemTy (fun _ => Unit) τ}
    (hRel : Rel (fun _ x y => x = y) (NegBoxRelSet p.isSecretTag) τ v₁ v₂) :
    v₁ = v₂ :=
  rel_eq_of_box_inner p.isOwnedTag
    (fun tag _ _ _ _ hOwned hBox =>
      match hBox with
      | Or.inl hNone => by
          dsimp [VerifiedProject.isOwnedTag, VerifiedProject.isSecretTag] at hOwned hNone
          rw [hNone] at hOwned
          cases hOwned
      | Or.inr hInner => hInner)
    hNoSec hRel

/-- Apply a curried semantic function of type `paramsToRTy ps ret` to a right-nested argument tuple
    of type `SemTy (fun _ => Unit) (paramsTupleRTy ps)`. -/
def applyArgs {ret : RTy tsPrimSig} :
    (ps : List DataTy) → SemTy (fun _ => Unit) (paramsToRTy ps ret) →
    SemTy (fun _ => Unit) (paramsTupleRTy ps) → SemTy (fun _ => Unit) ret
  | [],      v, ()      => v
  | _ :: ps, f, (a, rs) => applyArgs ps (f a) rs

/-- Project a named export's semantic value out of a module's evaluated export record. -/
def projectExportSem (target : String) :
    (es : List (String × ExportSig)) → SemTy (fun _ => Unit) (exportsToRTy es) →
    Option (Σ s : ExportSig, SemTy (fun _ => Unit) s.toRTy)
  | [], _ => none
  | (k, s) :: rest, (v, r) =>
      if k == target then some ⟨s, v⟩ else projectExportSem target rest r

theorem projectExportSem_of_find? (target : String) :
    ∀ (es : List (String × ExportSig)) (recVal : SemTy (fun _ => Unit) (exportsToRTy es))
      (Rbox : BoxRel (sig := tsPrimSig) (fun _ => Unit) (fun _ => Unit))
      (s : ExportSig),
      es.find? (fun e => e.1 == target) = some (target, s) →
      Rel (fun _ x y => x = y) Rbox (exportsToRTy es) recVal recVal →
      ∃ v : SemTy (fun _ => Unit) s.toRTy,
        projectExportSem target es recVal = some ⟨s, v⟩ ∧
        Rel (fun _ x y => x = y) Rbox s.toRTy v v
  | [], _, _, _, hFind, _ => by cases hFind
  | (k, s') :: rest, (v', r), Rbox, s, hFind, hRel => by
      dsimp only [List.find?] at hFind
      dsimp only [projectExportSem]
      cases hk : (k == target)
      · rw [hk] at hFind
        rw [ite_eq_right (by decide)]
        exact projectExportSem_of_find? target rest r Rbox s hFind hRel.2
      · rw [hk] at hFind
        have hEq := Option.some.inj hFind
        have hs : s' = s := (Prod.mk.inj hEq).2
        subst hs
        rw [ite_eq_left rfl]
        exact ⟨v', rfl, hRel.1⟩

theorem applyArgs_rel (Rbox : BoxRel (sig := tsPrimSig) (fun _ => Unit) (fun _ => Unit))
    {ret : RTy tsPrimSig} :
    ∀ (ps : List DataTy) {f₁ f₂ : SemTy (fun _ => Unit) (paramsToRTy ps ret)},
      Rel (fun _ x y => x = y) Rbox (paramsToRTy ps ret) f₁ f₂ →
      ∀ {args₁ args₂ : SemTy (fun _ => Unit) (paramsTupleRTy ps)},
        Rel (fun _ x y => x = y) Rbox (paramsTupleRTy ps) args₁ args₂ →
        Rel (fun _ x y => x = y) Rbox ret (applyArgs ps f₁ args₁) (applyArgs ps f₂ args₂)
  | [],      _, _, hRel, (),      (),      _     => hRel
  | _ :: ps, _, _, hRel, (a₁, _), (a₂, _), hArgs => applyArgs_rel Rbox ps (hRel a₁ a₂ hArgs.1) hArgs.2

/-- **Generic Per-Export Relational Theorem (`verifiedProject_export_fn_rel`)**:
    For any box relation `Rbox`, whenever `p.eval root` is self-related under `Rbox`, any exported
    function `exportName` of `root` (of any arity `0..N`) projects to a semantic function `f`
    mapping `Rbox`-related argument tuples to `Rbox`-related outputs. -/
theorem verifiedProject_export_fn_rel (p : VerifiedProject) (root : Fin p.numMods)
    (Rbox : BoxRel (sig := tsPrimSig) (fun _ => Unit) (fun _ => Unit))
    (hModRel : Rel (fun _ x y => x = y) Rbox
      (exportsToRTy (p.dag.impl root).surface.exports) (p.eval root) (p.eval root))
    (exportName : String) (sig : FnSig)
    (hExport : (p.dag.impl root).surface.exports.find? (fun e => e.1 == exportName) =
      some (exportName, .fn sig)) :
    ∃ (f : SemTy (fun _ => Unit) sig.toRTy),
      projectExportSem exportName (p.dag.impl root).surface.exports (p.eval root) =
        some ⟨.fn sig, f⟩ ∧
      ∀ (args₁ args₂ : SemTy (fun _ => Unit) (paramsTupleRTy sig.params)),
        Rel (fun _ x y => x = y) Rbox (paramsTupleRTy sig.params) args₁ args₂ →
        Rel (fun _ x y => x = y) Rbox sig.ret.toRTy
          (applyArgs sig.params f args₁) (applyArgs sig.params f args₂) := by
  rcases projectExportSem_of_find? exportName (p.dag.impl root).surface.exports (p.eval root)
      Rbox (.fn sig) hExport hModRel with ⟨f, hProj, hfRel⟩
  exact ⟨f, hProj, fun _ _ hArgs => applyArgs_rel Rbox sig.params hfRel hArgs⟩

/-- **Per-Export Positive-Seal Soundness (`verifiedProject_export_fn_sound`)**:
    Discharging `p.residualObls root` guarantees that any exported function `exportName` of `root`
    preserves all tracked Positive Seal invariants (`PosBoxRelFamily` / `checkDataRel = true`)
    from valid argument tuples to its return value. -/
theorem verifiedProject_export_fn_sound (p : VerifiedProject) (root : Fin p.numMods)
    (exportName : String) (sig : FnSig)
    (hExport : (p.dag.impl root).surface.exports.find? (fun e => e.1 == exportName) =
      some (exportName, .fn sig)) :
    Cert (MultiOwnerGate.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit)
            p.ownerOf (declBrandPs p.decls))
         (p.residualObls root)
         (∃ (f : SemTy (fun _ => Unit) sig.toRTy),
           projectExportSem exportName (p.dag.impl root).surface.exports (p.eval root) =
             some ⟨.fn sig, f⟩ ∧
           ∀ (args : SemTy (fun _ => Unit) (paramsTupleRTy sig.params)),
             Rel (fun _ x y => x = y)
               (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
               (paramsTupleRTy sig.params) args args →
             Rel (fun _ x y => x = y)
               (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
               sig.ret.toRTy (applyArgs sig.params f args) (applyArgs sig.params f args) ∧
             checkDataRel p.decls sig.ret (applyArgs sig.params f args) = true) :=
  ⟨fun hAll =>
    let ⟨f, hProj, hfRel⟩ := verifiedProject_export_fn_rel p root
      (PosBoxRelFamily (trackedPreds p.ownerOf (declBrandPs p.decls)))
      ((verifiedProject_sound p root).sound hAll) exportName sig hExport
    ⟨f, hProj, fun args hArgs =>
      let hOut := hfRel args args hArgs
      ⟨hOut, (checkDataRel_iff_rel p sig.ret _).mpr hOut⟩⟩⟩

/-- **Per-Export Multi-Argument Non-Interference (`verifiedProject_export_fn_noninterference`)**:
    For EVERY `p : VerifiedProject`, EVERY module `root`, and EVERY exported function `exportName`
    of `root` (of any arity `0..N`), `projectExportSem` projects `exportName` from `p.eval root` to
    a semantic function `f` such that for ANY two argument tuples `args₁, args₂` agreeing outside
    unowned (Secret) tags (`Rel ... (NegBoxRelSet p.isSecretTag) (paramsTupleRTy sig.params)`):
    1. Outputs agree outside unowned (Secret) tags (`Rel ... (NegBoxRelSet p.isSecretTag)`).
    2. If `sig.ret` contains no unowned (Secret) tags (`sig.ret.toRTy.firstOrderBoxPred p.isOwnedTag = true`,
       Positive Seals like `AdminUser` allowed), outputs are strictly equal:
       `applyArgs sig.params f args₁ = applyArgs sig.params f args₂`. -/
theorem verifiedProject_export_fn_noninterference (p : VerifiedProject) (root : Fin p.numMods)
    (exportName : String) (sig : FnSig)
    (hExport : (p.dag.impl root).surface.exports.find? (fun e => e.1 == exportName) =
      some (exportName, .fn sig)) :
    ∃ (f : SemTy (fun _ => Unit) sig.toRTy),
      projectExportSem exportName (p.dag.impl root).surface.exports (p.eval root) =
        some ⟨.fn sig, f⟩ ∧
      (∀ args₁ args₂ : SemTy (fun _ => Unit) (paramsTupleRTy sig.params),
        Rel (fun _ x y => x = y) (NegBoxRelSet p.isSecretTag) (paramsTupleRTy sig.params) args₁ args₂ →
          Rel (fun _ x y => x = y) (NegBoxRelSet p.isSecretTag) sig.ret.toRTy
            (applyArgs sig.params f args₁) (applyArgs sig.params f args₂)) ∧
      (sig.ret.toRTy.firstOrderBoxPred p.isOwnedTag = true →
        ∀ args₁ args₂ : SemTy (fun _ => Unit) (paramsTupleRTy sig.params),
          Rel (fun _ x y => x = y) (NegBoxRelSet p.isSecretTag) (paramsTupleRTy sig.params) args₁ args₂ →
            applyArgs sig.params f args₁ = applyArgs sig.params f args₂) :=
  let ⟨f, hProj, hfRel⟩ := verifiedProject_export_fn_rel p root
    (NegBoxRelSet p.isSecretTag) (verifiedProject_noninterference p root) exportName sig hExport
  ⟨f, hProj, hfRel, fun hNoSec _ _ hArgs => verifiedProject_rel_eq_of_no_secret p hNoSec (hfRel _ _ hArgs)⟩

end SoundTs
