import SoundTs.Model.Project

/-!
  SoundTs/Model/Cert.lean
  ========================
  Machine-checked 2-bit abstract-type theorems (ZERO dependency on `Frontend`, `Json`, or `IO`):
  1. `VerifiedProject.eval` & `VerifiedProject.evalDAG_eq_eval`: computable total DAG evaluation
     via `Residual.evalDAG_of_dagSig`.
  2. `verifiedProject_non_owner_zero_wrap_gates`: non-owner modules introduce zero wrap gates
     for owned tags (`Brand` / `Opaque`), via `Residual.collectMultiOwnerGates_non_owner_nil`.
  3. `verifiedProject_noninterference` & `verifiedProject_export_fn_noninterference`:
     unconditional project-level and per-export multi-argument non-interference for every unowned
     `Secret` tag (`(none, none)`), even alongside `Brand` (`(owner, all)`) and `Opaque` (`(owner, owner)`).
  4. `verifiedProject_export_fn_rel`: generic `Rbox`-parametric per-export projection &
     multi-argument relational theorem (`paramsTupleRTy`).
  5. `verifiedProject_opaque_noninterference_non_owner`,
     `verifiedProject_opaque_export_fn_noninterference`, &
     `verifiedProject_opaque_non_owner_rep_independence`:
     full non-interference and bi-sealed ADT representation independence for every `Opaque` brand
     outside its declaring owner module.

  ZERO `sorry`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Computable Total DAG Evaluation -/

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

/-! ## 2. Tag Classification & Non-Owner Zero Wrap Gates -/

/-- An unowned tag (`findBrandMeta p.brands tag = none`) is a reader-free `Secret` (`(none, none)`). -/
@[reducible] def VerifiedProject.isSecretTag (p : VerifiedProject) (tag : Tag) : Prop :=
  findBrandMeta p.brands tag = none

/-- Boolean test for owned (`Brand` or `Opaque`) tags. -/
@[reducible] def VerifiedProject.isOwnedTag (p : VerifiedProject) (tag : Tag) : Bool :=
  (findBrandMeta p.brands tag).isSome

/-- An `Opaque` tag (`(owner, owner)`) owned by a specific module `owner`. -/
@[reducible] def VerifiedProject.isOpaqueOwnedBy (p : VerifiedProject) (tag : Tag) (owner : Mod) : Prop :=
  ∃ b, findBrandMeta p.brands tag = some b ∧ b.mode = .opaque ∧ b.owner = owner

/-- Any `Opaque` tag (`(owner, owner)`). -/
@[reducible] def VerifiedProject.isOpaqueTag (p : VerifiedProject) (tag : Tag) : Prop :=
  ∃ b, findBrandMeta p.brands tag = some b ∧ b.mode = .opaque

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

/-- Every brand declared in `p.brands` resolves uniquely to itself via `findBrandMeta`. -/
theorem VerifiedProject.findBrandMeta_of_mem (p : VerifiedProject) {b : BrandMeta}
    (hMem : b ∈ p.brands) :
    findBrandMeta p.brands b.tag = some b := by
  dsimp [findBrandMeta]
  exact find?_eq_some_of_mem_unique (·.tag) p.brands p.hUniqueTags b hMem

/-- All local introduction wrap gates emitted by module `i` for tags owned by module `i`. -/
def VerifiedProject.localWrapGates (p : VerifiedProject) (i : Fin p.numMods) :
    List (MultiOwnerGate tsPrimSig p.pol) :=
  (collectMultiOwnerGates p.ownerOf (p.dag.impl i).base.body).filter MultiOwnerGate.isWrap

/-- Non-owner modules introduce zero wrap gates for owned tags. -/
theorem verifiedProject_non_owner_zero_wrap_gates (p : VerifiedProject) (i : Fin p.numMods)
    (hNoOwn : ∀ tag, p.ownerOf tag ≠ some (p.dag.impl i).base.modName) :
    p.localWrapGates i = [] := by
  dsimp [VerifiedProject.localWrapGates]
  rw [collectMultiOwnerGates_non_owner_nil p.ownerOf hNoOwn (p.dag.impl i).base.body]
  rfl

/-! ## 3. Generic Per-Export Projection & Multi-Argument Relational Lifting -/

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

/-! ## 4. Unconditional `Secret` `(none, none)` Non-Interference -/

/-- **Unconditional Project-Level Non-Interference (`verifiedProject_noninterference`)**:
    For EVERY `VerifiedProject` and EVERY module `root` — regardless of DAG topology and regardless
    of whether `Brand` or `Opaque` types coexist — `p.eval root` satisfies
    `Rel ... (NegBoxRelSet p.isSecretTag)`. -/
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

/-- On any first-order type containing NO unowned (`Secret`) tags — including types containing
    `Brand` and `Opaque` tags, records, and optionals — `NegBoxRelSet p.isSecretTag` collapses
    to strict propositional equality `v₁ = v₂`. -/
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

/-- **Per-Export Multi-Argument Non-Interference (`verifiedProject_export_fn_noninterference`)**:
    For EVERY `p : VerifiedProject`, EVERY module `root`, and EVERY exported function `exportName`
    of `root` (of any arity `0..N`), `projectExportSem` projects `exportName` from `p.eval root` to
    a semantic function `f` such that for ANY two argument tuples `args₁, args₂` agreeing outside
    unowned (`Secret`) tags:
    1. Outputs agree outside unowned (`Secret`) tags.
    2. If `sig.ret` contains no unowned (`Secret`) tags (`Brand`/`Opaque` allowed), outputs are
       strictly equal: `applyArgs sig.params f args₁ = applyArgs sig.params f args₂`. -/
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

/-! ## 5. `Opaque` `(owner, owner)` Non-Interference & Representation Independence -/

private theorem reachable_of_mapImpl {Impl Impl' : Type} {f : Impl → Impl'} {n : Nat}
    {g : ModuleDAG n Impl} {i k : Fin n}
    (h : Reachable (g.mapImpl f) i k) : Reachable g i k := by
  induction h with
  | refl i => exact .refl i
  | step hdep _ ih => exact .step hdep ih

theorem verifiedProject_rel_eq_of_not_tag {tag : Tag} {τ : RTy tsPrimSig}
    (hNoTag : τ.firstOrderBoxPred (fun t => t != tag) = true)
    {v₁ v₂ : SemTy (fun _ => Unit) τ}
    (hRel : Rel (fun _ x y => x = y) (NegBoxRel tag) τ v₁ v₂) :
    v₁ = v₂ :=
  rel_eq_of_box_inner (fun t => t != tag)
    (fun t _ _ _ _ hNe hBox =>
      match hBox with
      | Or.inl hEq => by simp [hEq] at hNe
      | Or.inr hInner => hInner)
    hNoTag hRel

/-- **Opaque Non-Owner Subgraph Non-Interference (`verifiedProject_opaque_noninterference_non_owner`)**:
    For any `Opaque` brand `b ∈ p.brands` (`b.mode = .opaque`), in any module `root` whose
    transitive dependency cone in `p.dag` excludes `b.owner` (e.g., any non-owner module importing
    only `import type` from `b.owner` or depending solely on non-owners), `b.tag` has `canElim = false`
    throughout the cone and `p.eval root` satisfies `Rel ... (NegBoxRel b.tag)`. -/
theorem verifiedProject_opaque_noninterference_non_owner (p : VerifiedProject)
    {b : BrandMeta} (hMem : b ∈ p.brands) (hOpaque : b.mode = .opaque)
    (root : Fin p.numMods)
    (hNoOwner : ∀ k, Reachable p.dag root k → (p.dag.impl k).base.modName ≠ b.owner) :
    Rel (fun _ x y => x = y) (NegBoxRel b.tag)
      (exportsToRTy (p.dag.impl root).surface.exports)
      (p.eval root) (p.eval root) := by
  have hFind : findBrandMeta p.brands b.tag = some b := p.findBrandMeta_of_mem hMem
  rcases dag_negative_seal_set_rel (ρ := fun _ => Unit) (· = b.tag)
      (p.dag.mapImpl (·.base)) root
      (fun k hk tag hEq hElim => by
        subst hEq
        exact hNoOwner k (reachable_of_mapImpl hk)
          (projectPol_elim_opaque_owner p.brands hFind hOpaque _ hElim))
      (p.hWellLinked root) with ⟨v, hev, hRel⟩
  exact evalDAG_val_eq_eval hev ▸ hRel

/-- Per-export non-interference for an `Opaque` brand `b` in any non-owner subgraph `root`. -/
theorem verifiedProject_opaque_export_fn_noninterference (p : VerifiedProject)
    {b : BrandMeta} (hMem : b ∈ p.brands) (hOpaque : b.mode = .opaque)
    (root : Fin p.numMods)
    (hNoOwner : ∀ k, Reachable p.dag root k → (p.dag.impl k).base.modName ≠ b.owner)
    (exportName : String) (sig : FnSig)
    (hExport : (p.dag.impl root).surface.exports.find? (fun e => e.1 == exportName) =
      some (exportName, .fn sig)) :
    ∃ (f : SemTy (fun _ => Unit) sig.toRTy),
      projectExportSem exportName (p.dag.impl root).surface.exports (p.eval root) =
        some ⟨.fn sig, f⟩ ∧
      (∀ args₁ args₂ : SemTy (fun _ => Unit) (paramsTupleRTy sig.params),
        Rel (fun _ x y => x = y) (NegBoxRel b.tag) (paramsTupleRTy sig.params) args₁ args₂ →
          Rel (fun _ x y => x = y) (NegBoxRel b.tag) sig.ret.toRTy
            (applyArgs sig.params f args₁) (applyArgs sig.params f args₂)) ∧
      (sig.ret.toRTy.firstOrderBoxPred (fun t => t != b.tag) = true →
        ∀ args₁ args₂ : SemTy (fun _ => Unit) (paramsTupleRTy sig.params),
          Rel (fun _ x y => x = y) (NegBoxRel b.tag) (paramsTupleRTy sig.params) args₁ args₂ →
            applyArgs sig.params f args₁ = applyArgs sig.params f args₂) :=
  let ⟨f, hProj, hfRel⟩ := verifiedProject_export_fn_rel p root
    (NegBoxRel b.tag) (verifiedProject_opaque_noninterference_non_owner p hMem hOpaque root hNoOwner)
    exportName sig hExport
  ⟨f, hProj, hfRel, fun hNoTag _ _ hArgs => verifiedProject_rel_eq_of_not_tag hNoTag (hfRel _ _ hArgs)⟩

/-- **Opaque Single-Module Bi-Sealed Representation Independence (`verifiedProject_opaque_non_owner_rep_independence`)**:
    Even when a non-owner module `i` (`modName ≠ b.owner`) DOES import runtime functions from `b.owner`,
    module `i` itself respects `ADTBoxRel b.tag R_ADT` for ANY representation relation `R_ADT`
    (zero `.wrap` and zero `.unwrap` on `b.tag` inside `i`), enabling zero-obligation client preservation
    under owner refactoring (`Residual.dag_bisealed_refactor_eq`). -/
theorem verifiedProject_opaque_non_owner_rep_independence (p : VerifiedProject)
    {b : BrandMeta} (hMem : b ∈ p.brands) (hOpaque : b.mode = .opaque)
    (i : Fin p.numMods) (hNotOwner : (p.dag.impl i).base.modName ≠ b.owner)
    (R_ADT : ∀ τ' : RTy tsPrimSig, SemTy (fun _ => Unit) τ' → SemTy (fun _ => Unit) τ' → Prop) :
    RespectsRel (fun _ x y => x = y) (ADTBoxRel b.tag R_ADT) (p.dag.impl i).base.body := by
  have hFind : findBrandMeta p.brands b.tag = some b := p.findBrandMeta_of_mem hMem
  have hOwn : ownerOfFromMeta p.brands b.tag = some b.owner := by
    dsimp [ownerOfFromMeta]
    rw [hFind]
    rfl
  exact respectsRel_adt_of_ne
    (fun m' hIntro => projectPol_intro_owner p.brands b.tag b.owner m' hOwn hIntro)
    (projectPol_elim_opaque_owner p.brands hFind hOpaque)
    hNotOwner (fun _ x y => x = y) R_ADT (p.dag.impl i).base.body

end SoundTs
