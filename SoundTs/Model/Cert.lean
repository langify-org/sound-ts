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
  6. `VerifiedProject.evalDepEnv`, `VerifiedProject.eval_eq_denote_evalDepEnv`,
     `VerifiedProject.resolveCalleeDepEnv?`, `VerifiedProject.callOblEval`,
     `VerifiedProject.callOblHolds`, `VerifiedProject.callOblHolds_of_resolve`,
     `verifiedProject_contracts_cert`, `verifiedProject_transitive_contracts_cert`,
     `verifiedProject_non_contracted_zero_obls`, `verifiedProject_contracts_gradedCert`,
     `verifiedProject_transitive_contracts_gradedCert`, `verifiedProject_graded_no_launder`,
     and `verifiedProject_graded_no_launder_external`:
     non-vacuous linked contract certificates, unified `callRequires` semantics, and
     `[P]`/`[T]`/`[E]` trust-stratum non-laundering.

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Computable Total DAG Evaluation (`evalMod` parameterized by `ρ`) -/

/-- Total, computable evaluation of module `root` in a `VerifiedProject` under an arbitrary
    type-variable environment `ρ`, guaranteed to succeed with exact export type
    `exportsToRTy (p.dag.impl root).surface.exports` via `evalDAG_of_dagSig`. -/
def VerifiedProject.evalMod (p : VerifiedProject) (ρ : String → Type) (root : Fin p.numMods) :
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

theorem VerifiedProject.evalDAG_eq_evalMod (p : VerifiedProject) (ρ : String → Type)
    (root : Fin p.numMods) :
    evalDAG (ρ := ρ) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, p.evalMod ρ root⟩ := by
  dsimp only [VerifiedProject.evalMod]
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

private theorem evalDAG_val_eq_evalMod {p : VerifiedProject} {ρ : String → Type}
    {root : Fin p.numMods}
    {v : SemTy ρ (exportsToRTy (p.dag.impl root).surface.exports)}
    (hev : evalDAG (ρ := ρ) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, v⟩) :
    v = p.evalMod ρ root :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj (hev.symm.trans (p.evalDAG_eq_evalMod ρ root)))).2

/-- Concrete unit-environment DAG evaluation (`ρ = fun _ => Unit`). -/
abbrev VerifiedProject.eval (p : VerifiedProject) (root : Fin p.numMods) :
    SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl root).surface.exports) :=
  p.evalMod (fun _ => Unit) root

theorem VerifiedProject.evalDAG_eq_eval (p : VerifiedProject) (root : Fin p.numMods) :
    evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, p.eval root⟩ :=
  p.evalDAG_eq_evalMod (fun _ => Unit) root

private theorem evalDAG_val_eq_eval {p : VerifiedProject} {root : Fin p.numMods}
    {v : SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl root).surface.exports)}
    (hev : evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, v⟩) :
    v = p.eval root :=
  evalDAG_val_eq_evalMod hev

/-! ## 2. Tag Classification & Non-Owner Zero Wrap Gates -/

/-- An unowned tag (`findBrandMeta p.brands tag = none`) is a reader-free `Secret` (`(none, none)`). -/
@[reducible] def VerifiedProject.isSecretTag (p : VerifiedProject) (tag : Tag) : Prop :=
  findBrandMeta p.brands tag = none

/-- Boolean test for owned (`Brand` or `Opaque`) tags. -/
@[reducible] def VerifiedProject.isOwnedTag (p : VerifiedProject) (tag : Tag) : Bool :=
  (findBrandMeta p.brands tag).isSome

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
    of type `SemTy ρ (paramsTupleRTy ps)`. -/
def applyArgs {ρ : String → Type} {ret : RTy tsPrimSig} :
    (ps : List DataTy) → SemTy ρ (paramsToRTy ps ret) →
    SemTy ρ (paramsTupleRTy ps) → SemTy ρ ret
  | [],      v, ()      => v
  | _ :: ps, f, (a, rs) => applyArgs ps (f a) rs

theorem projectExportSem_of_find? {ρ₁ ρ₂ : String → Type} (target : String) :
    ∀ (es : List (String × ExportSig))
      (recVal₁ : SemTy ρ₁ (exportsToRTy es)) (recVal₂ : SemTy ρ₂ (exportsToRTy es))
      (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop)
      (Rbox : BoxRel (sig := tsPrimSig) ρ₁ ρ₂)
      (s : ExportSig),
      es.find? (fun e => e.1 == target) = some (target, s) →
      Rel Rvar Rbox (exportsToRTy es) recVal₁ recVal₂ →
      ∃ (v₁ : SemTy ρ₁ s.toRTy) (v₂ : SemTy ρ₂ s.toRTy),
        projectExportSem target es recVal₁ = some ⟨s, v₁⟩ ∧
        projectExportSem target es recVal₂ = some ⟨s, v₂⟩ ∧
        Rel Rvar Rbox s.toRTy v₁ v₂
  | [], _, _, _, _, _, hFind, _ => by cases hFind
  | (k, s') :: rest, (v₁', r₁), (v₂', r₂), Rvar, Rbox, s, hFind, hRel => by
      dsimp only [List.find?] at hFind
      dsimp only [projectExportSem]
      cases hk : (k == target)
      · rw [hk] at hFind
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact projectExportSem_of_find? target rest r₁ r₂ Rvar Rbox s hFind hRel.2
      · rw [hk] at hFind
        have hEq := Option.some.inj hFind
        have hs : s' = s := (Prod.mk.inj hEq).2
        subst hs
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨v₁', v₂', rfl, rfl, hRel.1⟩

theorem applyArgs_rel {ρ₁ ρ₂ : String → Type}
    {Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop}
    (Rbox : BoxRel (sig := tsPrimSig) ρ₁ ρ₂)
    {ret : RTy tsPrimSig} :
    ∀ (ps : List DataTy)
      {f₁ : SemTy ρ₁ (paramsToRTy ps ret)} {f₂ : SemTy ρ₂ (paramsToRTy ps ret)},
      Rel Rvar Rbox (paramsToRTy ps ret) f₁ f₂ →
      ∀ {args₁ : SemTy ρ₁ (paramsTupleRTy ps)} {args₂ : SemTy ρ₂ (paramsTupleRTy ps)},
        Rel Rvar Rbox (paramsTupleRTy ps) args₁ args₂ →
        Rel Rvar Rbox ret (applyArgs ps f₁ args₁) (applyArgs ps f₂ args₂)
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
  rcases projectExportSem_of_find? exportName (p.dag.impl root).surface.exports
      (p.eval root) (p.eval root) (fun _ x y => x = y) Rbox (.fn sig) hExport hModRel
    with ⟨f, f₂, hProj, hProj₂, hfRel⟩
  have hfEq : f₂ = f := eq_of_heq (Sigma.mk.inj (Option.some.inj (hProj₂.symm.trans hProj))).2
  subst f₂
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

private theorem buildSemEnv_isSome_of_wellLinked {ρ : String → Type} (p : VerifiedProject)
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

private theorem buildSemEnv_isSome_any {ρ : String → Type} (p : VerifiedProject)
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
def VerifiedProject.depEnvOf {ρ : String → Type} (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy ρ (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) : SemEnv ρ (p.dag.impl i).impTys :=
  match h : buildSemEnv (ρ := ρ) (p.dag.impl i).impTys
      ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, modVal j⟩)) with
  | some env => env
  | none =>
      False.elim (by
        rcases buildSemEnv_isSome_any p modVal i with ⟨_, hSome⟩
        rw [hSome] at h; cases h)

theorem VerifiedProject.buildSemEnv_eq_depEnvOf {ρ : String → Type} (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy ρ (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) :
    buildSemEnv (ρ := ρ) (p.dag.impl i).impTys
      ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, modVal j⟩)) =
    some (p.depEnvOf modVal i) := by
  dsimp only [VerifiedProject.depEnvOf]
  split
  · rename_i env h; exact h
  · rename_i h
    rcases buildSemEnv_isSome_any p modVal i with ⟨_, hSome⟩
    rw [hSome] at h; cases h

/-- Total computable linked dependency environment of module `i` under `p.evalMod ρ`. -/
abbrev VerifiedProject.evalDepEnvMod (p : VerifiedProject) (ρ : String → Type) (i : Fin p.numMods) :
    SemEnv ρ (p.dag.impl i).impTys :=
  p.depEnvOf (p.evalMod ρ) i

/-- Total computable linked dependency environment of module `i` under `p.eval` (`ρ = Unit`). -/
abbrev VerifiedProject.evalDepEnv (p : VerifiedProject) (i : Fin p.numMods) :
    SemEnv (fun _ => Unit) (p.dag.impl i).impTys :=
  p.evalDepEnvMod (fun _ => Unit) i

theorem VerifiedProject.buildSemEnv_eq_evalDepEnvMod (p : VerifiedProject) (ρ : String → Type)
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

theorem VerifiedProject.buildSemEnv_eq_evalDepEnv (p : VerifiedProject) (i : Fin p.numMods) :
    buildSemEnv (ρ := fun _ => Unit) (p.dag.impl i).impTys
      ((p.dag.deps i).map (evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)))) =
    some (p.evalDepEnv i) :=
  p.buildSemEnv_eq_evalDepEnvMod (fun _ => Unit) i

/-- Evaluation of module `i` equals denoting its body under its linked dependency environment. -/
theorem VerifiedProject.eval_eq_denote_evalDepEnv (p : VerifiedProject) (i : Fin p.numMods) :
    p.eval i = denote (ρ := fun _ => Unit) (p.dag.impl i).body (p.evalDepEnv i) := by
  have hev := p.evalDAG_eq_eval i
  rw [evalDAG_eq] at hev
  have hB : buildSemEnv (ρ := fun _ => Unit) ((p.dag.mapImpl CheckedMod.base).impl i).impTys
      (((p.dag.mapImpl CheckedMod.base).deps i).map
        (evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl CheckedMod.base))) =
      some (p.evalDepEnv i) := p.buildSemEnv_eq_evalDepEnv i
  rw [hB] at hev
  dsimp [Option.map, ModuleDAG.mapImpl, CheckedMod.base] at hev
  exact (eq_of_heq (Sigma.mk.inj (Option.some.inj hev)).2).symm

/-- Predicate environment resolver under an arbitrary family of module export values `modVal`,
    overriding `selfIdx`'s own dependency environment with `selfDepEnv`. -/
def VerifiedProject.resolvePredEnvOfWithSelf (p : VerifiedProject)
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
abbrev VerifiedProject.resolvePredEnvOf (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (selfIdx : Fin p.numMods) : PredEnvResolver :=
  p.resolvePredEnvOfWithSelf modVal selfIdx (p.depEnvOf modVal selfIdx)

/-- Owner-pinned predicate environment resolver for module `selfIdx`, overriding `selfIdx`'s own
    dependency environment with `selfDepEnv` (enabling Abstract-mode callee mutation). -/
abbrev VerifiedProject.resolvePredEnvWithSelf (p : VerifiedProject) (selfIdx : Fin p.numMods)
    (selfDepEnv : SemEnv (fun _ => Unit) (p.dag.impl selfIdx).impTys) : PredEnvResolver :=
  p.resolvePredEnvOfWithSelf p.eval selfIdx selfDepEnv

/-- Standard concrete predicate environment resolver for module `selfIdx`. -/
abbrev VerifiedProject.resolvePredEnv (p : VerifiedProject) (selfIdx : Fin p.numMods) :
    PredEnvResolver :=
  p.resolvePredEnvOf p.eval selfIdx

/-- Callee dependency environment resolver under an arbitrary `ρ`-indexed family of module export
    values `modVal`. -/
def VerifiedProject.resolveCalleeDepEnvOf {ρ : String → Type} (p : VerifiedProject)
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
abbrev VerifiedProject.resolveCalleeDepEnv? (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SemEnv (fun _ => Unit) cobl.calleeImpTys) :=
  p.resolveCalleeDepEnvOf p.eval i cobl

/-- Project-linked single-input evaluator for a unified `CallObl` in module `i`:
    delegates to `CallObl.evalAt` when `resolveCalleeDepEnv?` succeeds and returns `some false`
    if callee dependency resolution fails. -/
def VerifiedProject.callOblEval (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (paramEnv : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy)) : Option Bool :=
  match p.resolveCalleeDepEnv? i cobl with
  | some calleeDepEnv => cobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv paramEnv
  | none              => some false

/-- Project-linked validity of a unified `callRequires` / `refinement` obligation `cobl` in module `i`:
    callee dependency resolves cleanly to `calleeDepEnv` and `cobl.holdsAt` holds under
    `(p.resolvePredEnv i, p.evalDepEnv i, calleeDepEnv)`. -/
def VerifiedProject.callOblHolds (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) : Prop :=
  ∃ calleeDepEnv,
    p.resolveCalleeDepEnv? i cobl = some calleeDepEnv ∧
    cobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) calleeDepEnv

theorem VerifiedProject.callOblHolds_of_resolve (p : VerifiedProject) (i : Fin p.numMods)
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
inductive ProjectObl (p : VerifiedProject) where
  | ensures (modIdx : Fin p.numMods) (mobl : ModObl p.pol (p.dag.impl modIdx).impTys)
  | call    (modIdx : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl modIdx).impTys)

def ProjectObl.modIdx {p : VerifiedProject} : ProjectObl p → Fin p.numMods
  | .ensures i _ => i
  | .call    i _ => i

def ProjectObl.fnName {p : VerifiedProject} : ProjectObl p → String
  | .ensures _ m => m.fnName
  | .call    _ c => c.fnName

def ProjectObl.paramTys {p : VerifiedProject} : ProjectObl p → List DataTy
  | .ensures _ m => m.paramTys
  | .call    _ c => c.paramTys

/-- Semantic validity of a `ProjectObl` fixed at the concrete project environment `p.eval`. -/
def ProjectObl.holds (p : VerifiedProject) : ProjectObl p → Prop
  | .ensures i mobl => mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i)
  | .call    i cobl => p.callOblHolds i cobl

/-- Local `ensures` obligations of module `i` as `ProjectObl p`. -/
def VerifiedProject.localEnsuresObls (p : VerifiedProject) (i : Fin p.numMods) :
    List (ProjectObl p) :=
  (p.dag.impl i).contracts.localObls.map (ProjectObl.ensures i)

/-- Local `callRequires` / `refinement` obligations of module `i` as `ProjectObl p`. -/
def VerifiedProject.localCallObls (p : VerifiedProject) (i : Fin p.numMods) :
    List (ProjectObl p) :=
  (p.dag.impl i).contracts.callObls.map (ProjectObl.call i)

/-- All local obligations (`ensures` + `callObls`) of module `i`. -/
def VerifiedProject.localProjectObls (p : VerifiedProject) (i : Fin p.numMods) :
    List (ProjectObl p) :=
  p.localEnsuresObls i ++ p.localCallObls i

/-- Transitive `ensures` obligations across module `root` and all reachable upstream dependencies. -/
def VerifiedProject.transitiveEnsuresObls (p : VerifiedProject) (root : Fin p.numMods) :
    List (ProjectObl p) :=
  p.localEnsuresObls root ++
    (mapAttach (p.dag.deps root) (fun j hj =>
      have : j.val < root.val := p.dag.acyclic root j hj
      p.transitiveEnsuresObls j)).flatten
termination_by root.val

/-- Complete project obligation checklist (`ensures` + `callObls` across all modules in topological order). -/
def VerifiedProject.allProjectObls (p : VerifiedProject) : List (ProjectObl p) :=
  ((List.finRange p.numMods).map p.localProjectObls).flatten

theorem VerifiedProject.mem_transitiveEnsuresObls (p : VerifiedProject) (root : Fin p.numMods)
    (o : ProjectObl p) :
    o ∈ p.transitiveEnsuresObls root ↔
      o ∈ p.localEnsuresObls root ∨ ∃ j ∈ p.dag.deps root, o ∈ p.transitiveEnsuresObls j := by
  rw [VerifiedProject.transitiveEnsuresObls, List.mem_append, mem_flatMap_mapAttach]
  simp only [exists_prop]

theorem VerifiedProject.reachable_localEnsuresObls_in_transitive (p : VerifiedProject)
    {src dst : Fin p.numMods} (hReach : Reachable p.dag src dst)
    {o : ProjectObl p} (hLoc : o ∈ p.localEnsuresObls dst) :
    o ∈ p.transitiveEnsuresObls src := by
  induction hReach with
  | refl i => exact (p.mem_transitiveEnsuresObls i o).mpr (Or.inl hLoc)
  | step hDep _ ih => exact (p.mem_transitiveEnsuresObls _ o).mpr (Or.inr ⟨_, hDep, ih hLoc⟩)

theorem VerifiedProject.mem_allProjectObls_of_local (p : VerifiedProject) (i : Fin p.numMods)
    {o : ProjectObl p} (hLoc : o ∈ p.localProjectObls i) :
    o ∈ p.allProjectObls :=
  List.mem_flatten.mpr ⟨p.localProjectObls i, List.mem_map_of_mem (List.mem_finRange i), hLoc⟩

/-- Per-export contract theorem for module `root` under export selector `trusted`:
    holding ONLY `mobl ∈ (p.dag.impl root).contracts.localObls` with `trusted mobl.fnName = true`
    guarantees every trusted export contract of `root` holds on `p.eval root` — completely
    independent of untrusted sibling obligations! -/
theorem verifiedProject_selective_contracts_of_localObls (p : VerifiedProject) (root : Fin p.numMods)
    (trusted : String → Bool)
    (hLocal : ∀ mobl ∈ (p.dag.impl root).contracts.localObls,
      trusted mobl.fnName = true → mobl.holdsAt (p.resolvePredEnv root) (p.evalDepEnv root)) :
    (p.dag.impl root).contracts.selectiveExportContractsHold trusted
      (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root) := by
  intro name sig ec hTrust hMem f hProj
  rw [p.eval_eq_denote_evalDepEnv root] at hProj
  exact (p.dag.impl root).hContracts (p.resolvePredEnv root) (p.evalDepEnv root)
    name sig ec hMem (fun mobl hm hName => hLocal mobl hm (hName ▸ hTrust)) f hProj

/-- Selective `Residual.Cert` over `ProjectObl.holds p` for any export selector `trusted` on `root`. -/
theorem verifiedProject_selective_contracts_cert (p : VerifiedProject) (root : Fin p.numMods)
    (trusted : String → Bool) :
    Cert (ProjectObl.holds p)
         (((p.dag.impl root).contracts.localObls.filter (fun m => trusted m.fnName)).map (ProjectObl.ensures root))
         ((p.dag.impl root).contracts.selectiveExportContractsHold trusted
           (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root)) := by
  refine ⟨fun hAll => verifiedProject_selective_contracts_of_localObls p root trusted fun mobl hm hTr => ?_⟩
  exact hAll (.ensures root mobl) (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, hTr⟩))

/-- Local contract certificate for module `root`: verifying `p.localEnsuresObls root`
    guarantees every exported function contract of `root` holds on `p.eval root`. -/
theorem verifiedProject_contracts_cert (p : VerifiedProject) (root : Fin p.numMods) :
    Cert (ProjectObl.holds p)
         (p.localEnsuresObls root)
         ((p.dag.impl root).contracts.allExportContractsHold
           (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root)) :=
  ⟨fun hAll => verifiedProject_selective_contracts_of_localObls p root (fun _ => true) fun mobl hm _ =>
    hAll (.ensures root mobl) (List.mem_map_of_mem hm)⟩

/-- Transitive contract certificate over `p.transitiveEnsuresObls root`: guarantees every
    module reachable from `root` (including `root`) satisfies all of its export contracts. -/
theorem verifiedProject_transitive_contracts_cert (p : VerifiedProject) (root : Fin p.numMods) :
    Cert (ProjectObl.holds p)
         (p.transitiveEnsuresObls root)
         (∀ k, Reachable p.dag root k →
           (p.dag.impl k).contracts.allExportContractsHold
             (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k)) :=
  ⟨fun hAll k hReach =>
    (verifiedProject_contracts_cert p k).sound
      (fun o ho => hAll o (p.reachable_localEnsuresObls_in_transitive hReach ho))⟩

/-- Complete project certificate over `p.allProjectObls`: guarantees EVERY exported function
    contract AND EVERY call-site `callRequires` / `refinement` obligation across ALL modules holds. -/
theorem verifiedProject_all_project_cert (p : VerifiedProject) :
    Cert (ProjectObl.holds p)
         p.allProjectObls
         ((∀ k : Fin p.numMods,
            (p.dag.impl k).contracts.allExportContractsHold
              (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k)) ∧
          (∀ (k : Fin p.numMods), ∀ cobl ∈ (p.dag.impl k).contracts.callObls,
            p.callOblHolds k cobl)) := by
  refine ⟨fun hAll => ⟨fun k => ?_, fun k cobl hc => ?_⟩⟩
  · exact (verifiedProject_contracts_cert p k).sound fun o ho =>
      hAll o (p.mem_allProjectObls_of_local k (List.mem_append_left _ ho))
  · exact hAll (.call k cobl)
      (p.mem_allProjectObls_of_local k (List.mem_append_right _ (List.mem_map_of_mem hc)))

/-- Any non-contracted module (`localObls = []`) emits zero local `ensures` obligations. -/
theorem verifiedProject_non_contracted_zero_obls (p : VerifiedProject) (i : Fin p.numMods)
    (hEmpty : (p.dag.impl i).contracts.localObls = []) :
    p.localEnsuresObls i = [] := by
  simp [VerifiedProject.localEnsuresObls, hEmpty]

/-- Graded contract certificate over `p.localEnsuresObls root` carrying weakest-link trust stratum
    `checklistStratum stratum (p.localEnsuresObls root)`. -/
theorem verifiedProject_contracts_gradedCert (p : VerifiedProject) (root : Fin p.numMods)
    (stratum : ProjectObl p → Stratum) :
    GradedCert (ProjectObl.holds p)
      stratum (p.localEnsuresObls root)
      (checklistStratum stratum (p.localEnsuresObls root))
      ((p.dag.impl root).contracts.allExportContractsHold
        (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root)) :=
  GradedCert.ofCert stratum (verifiedProject_contracts_cert p root)

/-- Transitive graded contract certificate over `p.transitiveEnsuresObls root`. -/
theorem verifiedProject_transitive_contracts_gradedCert (p : VerifiedProject) (root : Fin p.numMods)
    (stratum : ProjectObl p → Stratum) :
    GradedCert (ProjectObl.holds p)
      stratum (p.transitiveEnsuresObls root)
      (checklistStratum stratum (p.transitiveEnsuresObls root))
      (∀ k, Reachable p.dag root k →
        (p.dag.impl k).contracts.allExportContractsHold
          (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k)) :=
  GradedCert.ofCert stratum (verifiedProject_transitive_contracts_cert p root)

/-- Whole-project graded certificate over `p.allProjectObls`. -/
theorem verifiedProject_all_project_gradedCert (p : VerifiedProject)
    (stratum : ProjectObl p → Stratum) :
    GradedCert (ProjectObl.holds p)
      stratum p.allProjectObls
      (checklistStratum stratum p.allProjectObls)
      ((∀ k : Fin p.numMods,
         (p.dag.impl k).contracts.allExportContractsHold
           (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k)) ∧
       (∀ (k : Fin p.numMods), ∀ cobl ∈ (p.dag.impl k).contracts.callObls,
         p.callOblHolds k cobl)) :=
  GradedCert.ofCert stratum (verifiedProject_all_project_cert p)

/-- Trust-stratum non-laundering: any `GradedCert` for `root`'s export contracts containing an
    empirically tested (`[T]`) obligation can never be laundered to `.platform` (`[P]`). -/
theorem verifiedProject_graded_no_launder (p : VerifiedProject) (root : Fin p.numMods)
    (stratum : ProjectObl p → Stratum)
    {Γ : List (ProjectObl p)} {g : Stratum}
    (c : GradedCert (ProjectObl.holds p)
      stratum Γ g
      ((p.dag.impl root).contracts.allExportContractsHold
        (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root)))
    {o : ProjectObl p}
    (ho : o ∈ Γ) (hT : stratum o = .testing) :
    g ≠ .platform :=
  c.no_launder_testing ho hT

/-- External (`[E]`) non-laundering: any `GradedCert` containing an `.external` (`[E]`)
    obligation MUST carry overall grade `.external` (`[E]`), never laundering into `[T]` or `[P]`. -/
theorem verifiedProject_graded_no_launder_external (p : VerifiedProject) (root : Fin p.numMods)
    (stratum : ProjectObl p → Stratum)
    {Γ : List (ProjectObl p)} {g : Stratum}
    (c : GradedCert (ProjectObl.holds p)
      stratum Γ g
      ((p.dag.impl root).contracts.allExportContractsHold
        (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root)))
    {o : ProjectObl p}
    (ho : o ∈ Γ) (hE : stratum o = .external) :
    g = .external := by
  have hle := c.grade_covers o ho
  rw [hE] at hle
  cases g with
  | external => rfl
  | platform | spec | testing => simp [Stratum.rank] at hle

/-- Joining any `[P]`-proven boundary theorem (e.g., `verifiedProject_noninterference`) with a
    `[T]`-graded contract certificate preserves weakest-link grade `[T]` (`≠ [P]`). -/
theorem verifiedProject_combine_platform_and_testing_no_launder (p : VerifiedProject)
    (root : Fin p.numMods)
    (stratum : ProjectObl p → Stratum)
    {Γ : List (ProjectObl p)} {P : Prop}
    (hPlatform : P)
    (c : GradedCert (ProjectObl.holds p)
      stratum Γ .testing
      ((p.dag.impl root).contracts.allExportContractsHold
        (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root))) :
    GradedCert (ProjectObl.holds p)
      stratum ([] ++ Γ) (Stratum.platform.join .testing)
      (P ∧ (p.dag.impl root).contracts.allExportContractsHold
        (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root)) ∧
    Stratum.platform.join .testing ≠ .platform :=
  ⟨(GradedCert.proven hPlatform).and c, Stratum.no_launder_testing_right .platform⟩

/-! ## 7. Algebraic Effects Project-Level `[P]` Theorems & Heterogeneous `ρ`-Independence Bridge -/

/-- Total computable evaluation of module `root` in `tsEffTypeEnv`. -/
abbrev VerifiedProject.evalEffMod (p : VerifiedProject) (root : Fin p.numMods) :
    SemTy tsEffTypeEnv (exportsToRTy (p.dag.impl root).surface.exports) :=
  p.evalMod tsEffTypeEnv root

theorem VerifiedProject.evalDAG_tsEff_eq (p : VerifiedProject) (root : Fin p.numMods) :
    evalDAG (ρ := tsEffTypeEnv) (p.dag.mapImpl (·.base)) root =
      some ⟨exportsToRTy (p.dag.impl root).surface.exports, p.evalEffMod root⟩ :=
  p.evalDAG_eq_evalMod tsEffTypeEnv root

/-- Total computable evaluation of module `i`'s linked dependency environment in `tsEffTypeEnv`. -/
abbrev VerifiedProject.evalDepEnvEff (p : VerifiedProject) (i : Fin p.numMods) :
    SemEnv tsEffTypeEnv (p.dag.impl i).impTys :=
  p.evalDepEnvMod tsEffTypeEnv i

theorem VerifiedProject.buildSemEnvEff_eq_evalDepEnvEff (p : VerifiedProject) (i : Fin p.numMods) :
    buildSemEnv (ρ := tsEffTypeEnv) (p.dag.impl i).impTys
      ((p.dag.deps i).map (evalDAG (ρ := tsEffTypeEnv) (p.dag.mapImpl (·.base)))) =
    some (p.evalDepEnvEff i) :=
  p.buildSemEnv_eq_evalDepEnvMod tsEffTypeEnv i

/-- **Machine-Checked Heterogeneous `ρ`-Independence Bridge (`VerifiedProject.evalMod_transport`)**:
    Because every SoundTS module export record type `exportsToRTy es` is `.tvar`-free (`noVar = true`),
    evaluating ANY module `root` under ANY two type-variable environments `ρ₁, ρ₂` (in particular
    `ρ₁ = fun _ => Unit` for contracts/oracles and `ρ₂ = tsEffTypeEnv` for algebraic effects)
    produces provably identical semantic exports up to `RTy.transportNoVar`!
    Derived directly from frozen `Boundary.lean`'s `fundamental_theorem` via `ModularBoundary.evalDAG_rel`. -/
theorem VerifiedProject.evalMod_transport (p : VerifiedProject)
    (ρ₁ ρ₂ : String → Type) (root : Fin p.numMods) :
    (exportsToRTy (p.dag.impl root).surface.exports).transportNoVar
      (exportsToRTy_noVar (p.dag.impl root).surface.exports)
      (p.evalMod ρ₁ root) =
    p.evalMod ρ₂ root := by
  rcases evalDAG_rel (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun _ _ _ => True) (fun _ _ inner => inner)
      (p.dag.mapImpl (·.base)) (p.dag.mapImpl (·.base)) root
      (fun _ _ => rfl)
      (fun k _ => ModStepRel.of_respects ((p.dag.mapImpl (·.base)).impl k)
        (respectsRel_id _ (p.dag.impl k).base.body))
      (exportsToRTy (p.dag.impl root).surface.exports) (p.hWellLinked root)
    with ⟨v₁, v₂, hev₁, hev₂, hRel⟩
  have h1 : v₁ = p.evalMod ρ₁ root := evalDAG_val_eq_evalMod hev₁
  have h2 : v₂ = p.evalMod ρ₂ root := evalDAG_val_eq_evalMod hev₂
  subst h1; subst h2
  exact (RTy.rel_iff_transportNoVar (fun _ _ _ => True) _
    (exportsToRTy_noVar (p.dag.impl root).surface.exports) _ _).mp hRel

/-- Direct `p.eval` (`ρ = Unit`) ↔ `p.evalEffMod` (`ρ = tsEffTypeEnv`) equivalence theorem. -/
theorem VerifiedProject.evalEffMod_eq_transport_eval (p : VerifiedProject) (root : Fin p.numMods) :
    (exportsToRTy (p.dag.impl root).surface.exports).transportNoVar
      (exportsToRTy_noVar (p.dag.impl root).surface.exports)
      (p.eval root) =
    p.evalEffMod root :=
  p.evalMod_transport (fun _ => Unit) tsEffTypeEnv root

private theorem buildSemEnv_impTys_noVar (p : VerifiedProject) :
    ∀ (impTys : List (RTy tsPrimSig)) (deps : List (Fin p.numMods))
      (env : SemEnv (fun _ => Unit) impTys),
      buildSemEnv (ρ := fun _ => Unit) impTys
        (deps.map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.eval j⟩)) = some env →
      ∀ σ ∈ impTys, σ.noVar = true
  | [], [], (), _, _, h => nomatch h
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by cases h
  | τ :: tys, j :: js, (v, restEnv), h, σ, hσ => by
      simp only [List.map_cons, buildSemEnv] at h
      split at h
      · rename_i hEq
        cases hRest : buildSemEnv (ρ := fun _ => Unit) tys
            (js.map (fun k => some ⟨exportsToRTy (p.dag.impl k).surface.exports, p.eval k⟩)) with
        | none => simp [hRest] at h
        | some rEnv =>
            rcases List.mem_cons.mp hσ with rfl | htl
            · exact hEq ▸ exportsToRTy_noVar (p.dag.impl j).surface.exports
            · exact buildSemEnv_impTys_noVar p tys js rEnv hRest σ htl
      · cases h

/-- Every linked import type of every module in a `VerifiedProject` is `.tvar`-free (`noVar = true`). -/
theorem VerifiedProject.impTys_noVar (p : VerifiedProject) (i : Fin p.numMods) :
    ∀ σ ∈ (p.dag.impl i).impTys, σ.noVar = true :=
  buildSemEnv_impTys_noVar p (p.dag.impl i).impTys (p.dag.deps i) (p.evalDepEnv i)
    (p.buildSemEnv_eq_depEnvOf p.eval i)

private theorem buildSemEnv_transportNoVar (p : VerifiedProject) (ρ₁ ρ₂ : String → Type) :
    ∀ (impTys : List (RTy tsPrimSig)) (deps : List (Fin p.numMods))
      (hNoVar : ∀ σ ∈ impTys, σ.noVar = true)
      (env₁ : SemEnv ρ₁ impTys) (env₂ : SemEnv ρ₂ impTys),
      buildSemEnv (ρ := ρ₁) impTys
        (deps.map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.evalMod ρ₁ j⟩)) = some env₁ →
      buildSemEnv (ρ := ρ₂) impTys
        (deps.map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.evalMod ρ₂ j⟩)) = some env₂ →
      transportSemEnvNoVar hNoVar env₁ = env₂
  | [], [], _, (), (), _, _ => rfl
  | [], _ :: _, _, _, _, h1, _ | _ :: _, [], _, _, _, h1, _ => by cases h1
  | τ :: tys, j :: js, hNoVar, (v₁, r₁), (v₂, r₂), h1, h2 => by
      simp only [List.map_cons, buildSemEnv] at h1 h2
      split at h1
      · rename_i hEq
        simp only [hEq, ↓reduceDIte] at h2
        cases hRest1 : buildSemEnv (ρ := ρ₁) tys
            (js.map (fun k => some ⟨exportsToRTy (p.dag.impl k).surface.exports, p.evalMod ρ₁ k⟩)) with
        | none => simp [hRest1] at h1
        | some envR1 =>
          cases hRest2 : buildSemEnv (ρ := ρ₂) tys
              (js.map (fun k => some ⟨exportsToRTy (p.dag.impl k).surface.exports, p.evalMod ρ₂ k⟩)) with
          | none => simp [hRest2] at h2
          | some envR2 =>
            simp only [hRest1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
            simp only [hRest2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
            rcases h1 with ⟨rfl, rfl⟩
            rcases h2 with ⟨rfl, rfl⟩
            cases hEq
            exact Prod.ext
              (p.evalMod_transport ρ₁ ρ₂ j)
              (buildSemEnv_transportNoVar p ρ₁ ρ₂ tys js
                (fun σ hσ => hNoVar σ (List.mem_cons_of_mem _ hσ)) envR1 envR2 hRest1 hRest2)
      · cases h1

/-- Dependency-environment `ρ`-independence: `p.evalDepEnvMod ρ₂ i` is exact `transportSemEnvNoVar`
    of `p.evalDepEnvMod ρ₁ i` (closing `p.evalDepEnv` ↔ `p.evalDepEnvEff`). -/
theorem VerifiedProject.evalDepEnv_transport (p : VerifiedProject)
    (ρ₁ ρ₂ : String → Type) (i : Fin p.numMods) :
    transportSemEnvNoVar (p.impTys_noVar i) (p.evalDepEnvMod ρ₁ i) = p.evalDepEnvMod ρ₂ i :=
  buildSemEnv_transportNoVar p ρ₁ ρ₂ (p.dag.impl i).impTys (p.dag.deps i) (p.impTys_noVar i)
    (p.evalDepEnvMod ρ₁ i) (p.evalDepEnvMod ρ₂ i)
    (p.buildSemEnv_eq_depEnvOf (p.evalMod ρ₁) i)
    (p.buildSemEnv_eq_depEnvOf (p.evalMod ρ₂) i)

/-- Direct `p.evalDepEnv` (`ρ = Unit`) ↔ `p.evalDepEnvEff` (`ρ = tsEffTypeEnv`) equivalence theorem. -/
theorem VerifiedProject.evalDepEnvEff_eq_transport_evalDepEnv (p : VerifiedProject)
    (i : Fin p.numMods) :
    transportSemEnvNoVar (p.impTys_noVar i) (p.evalDepEnv i) = p.evalDepEnvEff i :=
  p.evalDepEnv_transport (fun _ => Unit) tsEffTypeEnv i

/-- **Per-Export Function `ρ`-Independence Corollary (`VerifiedProject.evalEffMod_export_fn_eq`)**:
    Every exported pure function `exportName : FnSig` projected from `p.eval root` (verified by
    `frameTool` / `projectWitnessTool` / `evalProjectExport`) and projected from `p.evalEffMod root`
    (called inside `Eff.do` effect trees) computes **provably identical** outputs on every input
    tuple up to `liftSemData` / `RTy.transportNoVar`! -/
theorem VerifiedProject.evalEffMod_export_fn_eq (p : VerifiedProject) (root : Fin p.numMods)
    (exportName : String) (sig : FnSig)
    (hExport : (p.dag.impl root).surface.exports.find? (fun e => e.1 == exportName) =
      some (exportName, .fn sig)) :
    ∃ (f₁ : SemTy (fun _ => Unit) sig.toRTy) (f₂ : SemTy tsEffTypeEnv sig.toRTy),
      projectExportSem exportName (p.dag.impl root).surface.exports (p.eval root) =
        some ⟨.fn sig, f₁⟩ ∧
      projectExportSem exportName (p.dag.impl root).surface.exports (p.evalEffMod root) =
        some ⟨.fn sig, f₂⟩ ∧
      ∀ (args : SemTy (fun _ => Unit) (paramsTupleRTy sig.params)),
        liftSemData sig.ret (applyArgs sig.params f₁ args) =
          applyArgs (ρ := tsEffTypeEnv) sig.params f₂
            ((paramsTupleRTy sig.params).transportNoVar (paramsTupleRTy_noVar sig.params) args) := by
  have hModRel :
      Rel (fun _ _ _ => True) (fun _ _ inner => inner)
        (exportsToRTy (p.dag.impl root).surface.exports) (p.eval root) (p.evalEffMod root) :=
    (RTy.rel_iff_transportNoVar (fun _ _ _ => True) _
      (exportsToRTy_noVar (p.dag.impl root).surface.exports) _ _).mpr
      (p.evalEffMod_eq_transport_eval root)
  rcases projectExportSem_of_find? exportName (p.dag.impl root).surface.exports
      (p.eval root) (p.evalEffMod root) (fun _ _ _ => True) (fun _ _ inner => inner)
      (.fn sig) hExport hModRel with ⟨f₁, f₂, hP₁, hP₂, hfRel⟩
  refine ⟨f₁, f₂, hP₁, hP₂, fun args => ?_⟩
  have hArgsRel :
      Rel (ρ₁ := fun _ => Unit) (ρ₂ := tsEffTypeEnv)
        (fun _ _ _ => True) (fun _ _ inner => inner)
        (paramsTupleRTy sig.params) args
        ((paramsTupleRTy sig.params).transportNoVar (ρ₂ := tsEffTypeEnv)
          (paramsTupleRTy_noVar sig.params) args) :=
    (RTy.rel_iff_transportNoVar (ρ₁ := fun _ => Unit) (ρ₂ := tsEffTypeEnv)
      (fun _ _ _ => True) _ (paramsTupleRTy_noVar sig.params) _ _).mpr rfl
  exact (RTy.rel_iff_transportNoVar (ρ₁ := fun _ => Unit) (ρ₂ := tsEffTypeEnv)
      (fun _ _ _ => True) sig.ret.toRTy (DataTy.toRTy_noVar sig.ret) _ _).mp
    (applyArgs_rel (fun _ _ inner => inner) sig.params hfRel hArgsRel)

private theorem dataTy_list_noVar (ps : List DataTy) :
    ∀ σ ∈ ps.map DataTy.toRTy, σ.noVar = true := by
  intro σ hσ
  rcases List.mem_map.mp hσ with ⟨d, _, rfl⟩
  exact DataTy.toRTy_noVar d

private theorem relEnv_iff_transportNoVar {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop) :
    ∀ {Γ : List (RTy tsPrimSig)} (hNoVar : ∀ σ ∈ Γ, σ.noVar = true)
      (env₁ : SemEnv ρ₁ Γ) (env₂ : SemEnv ρ₂ Γ),
      RelEnv Rvar (fun _ _ inner => inner) env₁ env₂ ↔ transportSemEnvNoVar hNoVar env₁ = env₂
  | [], _, (), () => ⟨fun _ => rfl, fun _ => trivial⟩
  | τ :: Γ, hNoVar, (v₁, r₁), (v₂, r₂) => by
      have hτ : τ.noVar = true := hNoVar τ (List.mem_cons_self ..)
      have hΓ : ∀ σ ∈ Γ, σ.noVar = true := fun σ hσ => hNoVar σ (List.mem_cons_of_mem _ hσ)
      constructor
      · rintro ⟨hv, hr⟩
        exact Prod.ext
          ((RTy.rel_iff_transportNoVar Rvar τ hτ v₁ v₂).mp hv)
          ((relEnv_iff_transportNoVar Rvar hΓ r₁ r₂).mp hr)
      · intro hEq
        rcases Prod.mk.inj hEq with ⟨hv, hr⟩
        exact ⟨(RTy.rel_iff_transportNoVar Rvar τ hτ v₁ v₂).mpr hv,
               (relEnv_iff_transportNoVar Rvar hΓ r₁ r₂).mpr hr⟩

private theorem tupleToEnv_rel {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop) (Rbox : BoxRel (sig := tsPrimSig) ρ₁ ρ₂) :
    ∀ (ps : List DataTy)
      {t₁ : SemTy ρ₁ (paramsTupleRTy ps)} {t₂ : SemTy ρ₂ (paramsTupleRTy ps)},
      Rel Rvar Rbox (paramsTupleRTy ps) t₁ t₂ →
      RelEnv Rvar Rbox (tupleToEnv ps t₁) (tupleToEnv ps t₂)
  | [],      (),       (),       _       => trivial
  | _ :: ps, (_, _),   (_, _),   ⟨h1, h2⟩ => ⟨h1, tupleToEnv_rel Rvar Rbox ps h2⟩

/-- Resolve a `CallObl`'s callee dependency environment `SemEnv tsEffTypeEnv cobl.calleeImpTys` from `p`. -/
abbrev VerifiedProject.resolveCalleeDepEnvEff? (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SemEnv tsEffTypeEnv cobl.calleeImpTys) :=
  p.resolveCalleeDepEnvOf p.evalEffMod i cobl

private theorem evalPath_rel_rev {ρ₁ ρ₂ : String → Type}
    {pol : BoundaryPolicy} {m : Mod}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop) :
    ∀ {Γ Δ : List (RTy tsPrimSig)}
      (pf : PathFrame tsPrimSig pol m Γ Δ)
      {env₁ : SemEnv ρ₁ Γ} {env₂ : SemEnv ρ₂ Γ}
      {δ₂ : SemEnv ρ₂ Δ},
      RelEnv Rvar (fun _ _ inner => inner) env₁ env₂ →
      evalPath (ρ := ρ₂) pf env₂ = some δ₂ →
      ∃ δ₁ : SemEnv ρ₁ Δ,
        evalPath (ρ := ρ₁) pf env₁ = some δ₁ ∧
        RelEnv Rvar (fun _ _ inner => inner) δ₁ δ₂
  | _, _, .nil, _, _, _, hEnv, hEval => by
      cases Option.some.inj hEval
      exact ⟨_, rfl, hEnv⟩
  | _, _, .assumeTrue c rest, env₁, env₂, δ₂, hEnv, hEval => by
      have hc : denote (ρ := ρ₁) c env₁ = denote (ρ := ρ₂) c env₂ :=
        fundamental_theorem Rvar (fun _ _ inner => inner) c (respectsRel_id Rvar c) env₁ env₂ hEnv
      dsimp [evalPath] at hEval ⊢
      rw [hc]
      split at hEval
      · rename_i hTrue
        simp only [hTrue, ↓reduceIte]
        exact evalPath_rel_rev Rvar rest hEnv hEval
      · cases hEval
  | _, _, .assumeFalse c rest, env₁, env₂, δ₂, hEnv, hEval => by
      have hc : denote (ρ := ρ₁) c env₁ = denote (ρ := ρ₂) c env₂ :=
        fundamental_theorem Rvar (fun _ _ inner => inner) c (respectsRel_id Rvar c) env₁ env₂ hEnv
      dsimp [evalPath] at hEval ⊢
      rw [hc]
      split at hEval
      · rename_i hFalse
        simp only [hFalse, ↓reduceIte]
        exact evalPath_rel_rev Rvar rest hEnv hEval
      · cases hEval
  | _, _, .bindLet rhs rest, env₁, env₂, δ₂, hEnv, hEval => by
      have hRhs : Rel Rvar (fun _ _ inner => inner) _ (denote (ρ := ρ₁) rhs env₁) (denote (ρ := ρ₂) rhs env₂) :=
        fundamental_theorem Rvar (fun _ _ inner => inner) rhs (respectsRel_id Rvar rhs) env₁ env₂ hEnv
      exact evalPath_rel_rev Rvar rest ⟨hRhs, hEnv⟩ hEval
  | _, _, .assumeInl scrut rest, env₁, env₂, δ₂, hEnv, hEval => by
      have hScrut := fundamental_theorem Rvar (fun _ _ inner => inner) scrut
        (respectsRel_id Rvar scrut) env₁ env₂ hEnv
      dsimp [evalPath] at hEval ⊢
      cases h1 : denote (ρ := ρ₁) scrut env₁ <;> cases h2 : denote (ρ := ρ₂) scrut env₂ <;>
        simp [h1, h2, Rel] at hScrut hEval
      exact evalPath_rel_rev Rvar rest ⟨hScrut, hEnv⟩ hEval
  | _, _, .assumeInr scrut rest, env₁, env₂, δ₂, hEnv, hEval => by
      have hScrut := fundamental_theorem Rvar (fun _ _ inner => inner) scrut
        (respectsRel_id Rvar scrut) env₁ env₂ hEnv
      dsimp [evalPath] at hEval ⊢
      cases h1 : denote (ρ := ρ₁) scrut env₁ <;> cases h2 : denote (ρ := ρ₂) scrut env₂ <;>
        simp [h1, h2, Rel] at hScrut hEval
      exact evalPath_rel_rev Rvar rest ⟨hScrut, hEnv⟩ hEval

private theorem cast_relEnv_eq {ρ₁ ρ₂ : String → Type}
    {Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop} {Rbox : BoxRel (sig := tsPrimSig) ρ₁ ρ₂}
    {Γ₁ Γ₂ : List (RTy tsPrimSig)} (hEq : Γ₁ = Γ₂)
    {e₁ : SemEnv ρ₁ Γ₁} {e₂ : SemEnv ρ₂ Γ₁} (h : RelEnv Rvar Rbox e₁ e₂) :
    RelEnv Rvar Rbox (hEq ▸ e₁) (hEq ▸ e₂) := by
  subst hEq; exact h

/-- **Effect-Interpretation `CallObl` Client Theorem (`VerifiedProject.callOblHolds_eff`)**:
    closes the `ρ`-independence bridge end-to-end for `CallObl`s (including `callRequires` and
    `refinement` obligations emitted from `Eff.do` bodies). Any `CallObl` proved at the pure
    interpretation `p.evalDepEnv` (`ρ = Unit`, discharged by `frameTool` / `verifiedPipelineTool`)
    holds unconditionally under the effectful interpretation `p.evalDepEnvEff` /
    `p.resolveCalleeDepEnvEff?` (`ρ = tsEffTypeEnv`)! -/
theorem VerifiedProject.callOblHolds_eff (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (h : p.callOblHolds i cobl) :
    ∃ calleeDepEnvEff : SemEnv tsEffTypeEnv cobl.calleeImpTys,
      p.resolveCalleeDepEnvEff? i cobl = some calleeDepEnvEff ∧
      ∀ (paramEnvEff : SemEnv tsEffTypeEnv (cobl.paramTys.map DataTy.toRTy))
        (δEff : SemEnv tsEffTypeEnv cobl.gateΓ),
        cobl.paramRefs.allValidAt (p.resolvePredEnv i)
          (transportSemEnvNoVar (ρ₁ := tsEffTypeEnv) (ρ₂ := fun _ => Unit)
            (dataTy_list_noVar cobl.paramTys) paramEnvEff) = true →
        evalPath (ρ := tsEffTypeEnv) cobl.path (appendEnv paramEnvEff (p.evalDepEnvEff i)) = some δEff →
        denote (ρ := tsEffTypeEnv) cobl.calleeReq
          (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := tsEffTypeEnv) cobl.argsTerm δEff))
            calleeDepEnvEff) = true := by
  rcases h with ⟨calleeDepEnv, hRes, hHolds⟩
  have hResPair :
      ∃ calleeDepEnvEff : SemEnv tsEffTypeEnv cobl.calleeImpTys,
        p.resolveCalleeDepEnvEff? i cobl = some calleeDepEnvEff ∧
        RelEnv (ρ₁ := fun _ => Unit) (ρ₂ := tsEffTypeEnv)
          (fun _ _ _ => True) (fun _ _ inner => inner) calleeDepEnv calleeDepEnvEff := by
    dsimp [VerifiedProject.resolveCalleeDepEnv?, VerifiedProject.resolveCalleeDepEnvEff?,
      VerifiedProject.resolveCalleeDepEnvOf] at hRes ⊢
    cases hTarget : (match cobl.calleeDepIdx? with
      | none   => some i
      | some k => if hLt : k < p.numMods then some ⟨k, hLt⟩ else none) with
    | none => simp [hTarget] at hRes
    | some calleeIdx =>
        simp only [hTarget] at hRes ⊢
        split at hRes
        · rename_i hImp
          simp only [hImp, ↓reduceDIte]
          cases Option.some.inj hRes
          refine ⟨hImp ▸ p.evalDepEnvEff calleeIdx, rfl, ?_⟩
          exact cast_relEnv_eq hImp <|
            (relEnv_iff_transportNoVar (fun _ _ _ => True)
              (p.impTys_noVar calleeIdx) (p.evalDepEnv calleeIdx) (p.evalDepEnvEff calleeIdx)).mpr
              (p.evalDepEnvEff_eq_transport_evalDepEnv calleeIdx)
        · cases hRes
  rcases hResPair with ⟨calleeDepEnvEff, hResEff, hCalleeRel⟩
  refine ⟨calleeDepEnvEff, hResEff, fun paramEnvEff δEff hValid hPathEff => ?_⟩
  let paramEnvUnit : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy) :=
    transportSemEnvNoVar (ρ₁ := tsEffTypeEnv) (ρ₂ := fun _ => Unit)
      (dataTy_list_noVar cobl.paramTys) paramEnvEff
  have hParamRel : RelEnv (ρ₁ := fun _ => Unit) (ρ₂ := tsEffTypeEnv)
      (fun _ _ _ => True) (fun _ _ inner => inner) paramEnvUnit paramEnvEff := by
    apply (relEnv_iff_transportNoVar (fun _ _ _ => True) (dataTy_list_noVar cobl.paramTys) _ _).mpr
    have hInv : ∀ {Γ : List (RTy tsPrimSig)} (hNV : ∀ σ ∈ Γ, σ.noVar = true)
        (env : SemEnv tsEffTypeEnv Γ),
        transportSemEnvNoVar (ρ₁ := fun _ => Unit) (ρ₂ := tsEffTypeEnv) hNV
          (transportSemEnvNoVar (ρ₁ := tsEffTypeEnv) (ρ₂ := fun _ => Unit) hNV env) = env := by
      intro Γ hNV env
      induction Γ with
      | nil => cases env; rfl
      | cons τ Γ ih =>
          rcases env with ⟨v, r⟩
          exact Prod.ext
            (RTy.transportNoVar_inv τ (hNV τ (List.mem_cons_self ..)) v)
            (ih (fun σ hσ => hNV σ (List.mem_cons_of_mem _ hσ)) r)
    exact hInv (dataTy_list_noVar cobl.paramTys) paramEnvEff
  have hCallerRel : RelEnv (ρ₁ := fun _ => Unit) (ρ₂ := tsEffTypeEnv)
      (fun _ _ _ => True) (fun _ _ inner => inner) (p.evalDepEnv i) (p.evalDepEnvEff i) :=
    (relEnv_iff_transportNoVar (fun _ _ _ => True) (p.impTys_noVar i) _ _).mpr
      (p.evalDepEnvEff_eq_transport_evalDepEnv i)
  rcases evalPath_rel_rev (fun _ _ _ => True) cobl.path
      (relEnv_append hParamRel hCallerRel) hPathEff with ⟨δUnit, hPathUnit, hδRel⟩
  have hUnitTrue := hHolds paramEnvUnit δUnit hValid hPathUnit
  have hArgsRel := fundamental_theorem (fun _ _ _ => True) (fun _ _ inner => inner)
    cobl.argsTerm (respectsRel_id _ cobl.argsTerm) δUnit δEff hδRel
  have hReqEq :
      denote (ρ := fun _ => Unit) cobl.calleeReq
        (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := fun _ => Unit) cobl.argsTerm δUnit))
          calleeDepEnv) =
      denote (ρ := tsEffTypeEnv) cobl.calleeReq
        (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := tsEffTypeEnv) cobl.argsTerm δEff))
          calleeDepEnvEff) :=
    fundamental_theorem (fun _ _ _ => True) (fun _ _ inner => inner) cobl.calleeReq
      (respectsRel_id _ cobl.calleeReq) _ _
      (relEnv_append (tupleToEnv_rel (fun _ _ _ => True) (fun _ _ inner => inner) cobl.calleeParams hArgsRel)
        hCalleeRel)
  exact hReqEq.symm.trans hUnitTrue

private theorem buildSemEnvEff_rel_of_deps
    (Rvar : ∀ x, tsEffTypeEnv x → tsEffTypeEnv x → Prop)
    (Rbox : BoxRel (sig := tsPrimSig) tsEffTypeEnv tsEffTypeEnv)
    (p : VerifiedProject)
    (hDeps : ∀ j : Fin p.numMods,
      Rel Rvar Rbox (exportsToRTy (p.dag.impl j).surface.exports)
        (p.evalEffMod j) (p.evalEffMod j)) :
    ∀ (impTys : List (RTy tsPrimSig)) (deps : List (Fin p.numMods))
      (env : SemEnv tsEffTypeEnv impTys),
      buildSemEnv (ρ := tsEffTypeEnv) impTys
        (deps.map (evalDAG (ρ := tsEffTypeEnv) (p.dag.mapImpl (·.base)))) = some env →
      RelEnv Rvar Rbox env env
  | [], [], (), _ => trivial
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | τ :: tys, j :: js, (v, restEnv), h => by
      simp only [List.map_cons, p.evalDAG_tsEff_eq j, buildSemEnv] at h
      split at h
      · rename_i hEq
        cases hRest : buildSemEnv (ρ := tsEffTypeEnv) tys
            (js.map (evalDAG (ρ := tsEffTypeEnv) (p.dag.mapImpl (·.base)))) with
        | none => simp [hRest] at h
        | some rEnv =>
            simp only [hRest, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hv, hr⟩
            subst hv; subst hr
            cases hEq
            exact ⟨hDeps j, buildSemEnvEff_rel_of_deps Rvar Rbox p hDeps tys js rEnv hRest⟩
      · cases h

private theorem evalEffMod_rel_of_respects
    (Rvar : ∀ x, tsEffTypeEnv x → tsEffTypeEnv x → Prop)
    (Rbox : BoxRel (sig := tsPrimSig) tsEffTypeEnv tsEffTypeEnv)
    (p : VerifiedProject)
    (hResp : ∀ k : Fin p.numMods, RespectsRel Rvar Rbox (p.dag.impl k).base.body)
    (j : Fin p.numMods) :
    Rel Rvar Rbox (exportsToRTy (p.dag.impl j).surface.exports)
      (p.evalEffMod j) (p.evalEffMod j) := by
  rcases evalDAG_rel (ρ₁ := tsEffTypeEnv) (ρ₂ := tsEffTypeEnv) Rvar Rbox
      (p.dag.mapImpl (·.base)) (p.dag.mapImpl (·.base)) j
      (fun _ _ => rfl)
      (fun k _ => ModStepRel.of_respects ((p.dag.mapImpl (·.base)).impl k) (hResp k))
      (exportsToRTy (p.dag.impl j).surface.exports) (p.hWellLinked j)
    with ⟨v₁, v₂, hev₁, hev₂, hRel⟩
  have h1 : v₁ = p.evalEffMod j :=
    eq_of_heq (Sigma.mk.inj (Option.some.inj (hev₁.symm.trans (p.evalDAG_tsEff_eq j)))).2
  have h2 : v₂ = p.evalEffMod j :=
    eq_of_heq (Sigma.mk.inj (Option.some.inj (hev₂.symm.trans (p.evalDAG_tsEff_eq j)))).2
  subst h1; subst h2
  exact hRel

/-- Every module's linked dependency environment `p.evalDepEnvEff i` preserves any capability
    predicate `P` via `evalDAG_rel` + `respectsRel_id`. -/
theorem VerifiedProject.evalDepEnvEff_valCapPreserves (p : VerifiedProject) (i : Fin p.numMods)
    (P : TsEff → Prop) :
    ValCapEnvPreserves (fun _ => Unit) P (p.evalDepEnvEff i) :=
  buildSemEnvEff_rel_of_deps
    (valEffVarRel (fun _ => Unit) (fun a b => a = b ∧ P a))
    (fun _ _ inner => inner) p
    (fun j => evalEffMod_rel_of_respects _ _ p (fun k => respectsRel_id _ (p.dag.impl k).base.body) j)
    (p.dag.impl i).impTys (p.dag.deps i) (p.evalDepEnvEff i)
    (p.buildSemEnvEff_eq_evalDepEnvEff i)

/-- Every module's linked dependency environment `p.evalDepEnvEff i` is unconditionally
    non-interfering with respect to `NegBoxRelSet p.isSecretTag` in `tsEffTypeEnv`. -/
theorem VerifiedProject.evalDepEnvEff_secretRel (p : VerifiedProject) (i : Fin p.numMods)
    (extObs resObs : String → Prop) :
    RelEnv (valEffVarRel (fun _ => Unit) (ValEffRel extObs resObs Eq))
      (NegBoxRelSet p.isSecretTag) (p.evalDepEnvEff i) (p.evalDepEnvEff i) :=
  buildSemEnvEff_rel_of_deps
    (valEffVarRel (fun _ => Unit) (ValEffRel extObs resObs Eq))
    (NegBoxRelSet p.isSecretTag) p
    (fun j => evalEffMod_rel_of_respects _ _ p
      (fun k => respectsRel_neg_box_set _ p.isSecretTag
        (fun tag hSec => projectPol_elim_unowned p.brands tag _ hSec)
        (p.dag.impl k).base.body) j)
    (p.dag.impl i).impTys (p.dag.deps i) (p.evalDepEnvEff i)
    (p.buildSemEnvEff_eq_evalDepEnvEff i)

/-- Observable capability predicate for `fn` in project `p`. -/
@[reducible] def EffFnDecl.isObsCap (p : VerifiedProject)
    {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl p.pol m impTys) (name : String) : Prop :=
  fn.isObsCapBool p.isOwnedTag name = true

/-- Observable resource predicate for `fn` in project `p`. -/
@[reducible] def EffFnDecl.isObsRes (p : VerifiedProject)
    {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl p.pol m impTys) (r : String) : Prop :=
  fn.isObsResBool p.isOwnedTag r = true

/-- Project-level static capability containment (`[P]`) for any `EffFnDecl` in module `i`. -/
theorem VerifiedProject.effFn_usesOnly (p : VerifiedProject) (i : Fin p.numMods)
    (fn : EffFnDecl p.pol (p.dag.impl i).surface.modName (p.dag.impl i).impTys)
    (args : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy)) :
    UsesOnly (· ∈ fn.allowedCaps) (· ∈ fn.allowedRes) (fn.evalEff (p.evalDepEnvEff i) args) :=
  SoundTs.effFn_usesOnly fn (p.evalDepEnvEff i)
    (p.evalDepEnvEff_valCapPreserves i _) args

/-- Project-level all-in-one effect execution soundness (`[P]`): every `ValExec` execution is
    balanced, prefix-safe, and contained within `(fn.allowedCaps, fn.allowedRes)`. -/
theorem VerifiedProject.effFn_exec_sound (p : VerifiedProject) (i : Fin p.numMods)
    (fn : EffFnDecl p.pol (p.dag.impl i).surface.modName (p.dag.impl i).impTys)
    (args : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy))
    {out : ValOutcome TsVal} {tr : List (ValEvent String String TsVal)}
    (hExec : ValExec (fn.evalEff (p.evalDepEnvEff i) args) out tr) :
    ValBalanced tr ∧ ValPrefixSafe tr ∧
    (∀ name arg resp, ValEvent.ext name arg resp ∈ tr → name ∈ fn.allowedCaps) ∧
    (∀ r h, ValEvent.acquire r h ∈ tr → r ∈ fn.allowedRes) ∧
    (∀ r h, ValEvent.release r h ∈ tr → r ∈ fn.allowedRes) :=
  SoundTs.effFn_exec_sound fn (p.evalDepEnvEff i)
    (p.evalDepEnvEff_valCapPreserves i _) args hExec

/-- **Project-Level Parametric `Secret` Non-Interference for Algebraic Effects (`[P]`)**:
    for any `EffFnDecl` in module `i` whose `.pure` slots are secret-free (`allPurePublic`),
    and ANY two input tuples `args₁, args₂` agreeing outside `p.isSecretTag`:
    1. `fn.evalEff (p.evalDepEnvEff i) args₁` and `args₂` satisfy
       `ValEffRel (fn.isObsCap p) (fn.isObsRes p) Eq`.
    2. Under ANY secret-insensitive scripted handlers `extH`, `resH`, outcomes, filtered
       observable traces (`projectObsTrace`), and secret-arg-erased full traces
       (`eraseSecretTrace`) are 100% IDENTICAL! -/
theorem effFn_secret_noninterference (p : VerifiedProject) (i : Fin p.numMods)
    (fn : EffFnDecl p.pol (p.dag.impl i).surface.modName (p.dag.impl i).impTys)
    (hPurePub : fn.allPurePublic p.isOwnedTag = true)
    (args₁ args₂ : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy))
    (hArgs : RelEnv (valEffVarRel (fun _ => Unit) (ValEffRel (fn.isObsCap p) (fn.isObsRes p) Eq))
      (NegBoxRelSet p.isSecretTag) args₁ args₂) :
    ValEffRel (fn.isObsCap p) (fn.isObsRes p) Eq
      (fn.evalEff (p.evalDepEnvEff i) args₁)
      (fn.evalEff (p.evalDepEnvEff i) args₂) ∧
    (∀ (extH : String → TsVal → Except TsVal TsVal)
       (resH : String → TsVal → Except TsVal TsVal),
      (∀ name a₁ a₂, ¬ fn.isObsCap p name → extH name a₁ = extH name a₂) →
      (∀ r a₁ a₂, ¬ fn.isObsRes p r → resH r a₁ = resH r a₂) →
      let r₁ := fn.runScripted extH resH (p.evalDepEnvEff i) args₁
      let r₂ := fn.runScripted extH resH (p.evalDepEnvEff i) args₂
      r₁.1 = r₂.1 ∧
      projectObsTrace (fn.isObsCap p) (fn.isObsRes p) r₁.2 =
        projectObsTrace (fn.isObsCap p) (fn.isObsRes p) r₂.2 ∧
      eraseSecretTrace (fn.isObsCap p) r₁.2 =
        eraseSecretTrace (fn.isObsCap p) r₂.2) := by
  have hPub : ∀ tag, p.isOwnedTag tag = true → ¬ p.isSecretTag tag := by
    intro tag hOwn hSec
    dsimp [VerifiedProject.isOwnedTag, VerifiedProject.isSecretTag] at hOwn hSec
    rw [hSec] at hOwn; cases hOwn
  have hSlotsRel :
      RelEnv (valEffVarRel (fun _ => Unit) (ValEffRel (fn.isObsCap p) (fn.isObsRes p) Eq))
        (NegBoxRelSet p.isSecretTag) (evalEffSlots fn.slots) (evalEffSlots fn.slots) := by
    apply evalEffSlots_valEffRel p.isSecretTag p.isOwnedTag hPub (fn.isObsCap p) (fn.isObsRes p) fn.slots
    · intro d hd
      have hall := List.all_eq_true.mp hPurePub (.pure d) hd
      exact hall
    · intro s hs hBox hObs
      dsimp [EffFnDecl.isObsCap, EffFnDecl.isObsCapBool] at hObs
      have hLeft := (Bool.and_eq_true _ _).mp hObs
      have hSlot := List.all_eq_true.mp hLeft.1 (.cap s) hs
      simp [hBox] at hSlot
    · intro s hs hBox hObs
      dsimp [EffFnDecl.isObsRes, EffFnDecl.isObsResBool] at hObs
      have hLeft := (Bool.and_eq_true _ _).mp hObs
      have hSlot := List.all_eq_true.mp hLeft.1 (.res s) hs
      simp [hBox] at hSlot
  have hEnvRel :=
    relEnv_append (relEnv_append hSlotsRel hArgs) (p.evalDepEnvEff_secretRel i _ _)
  have hNoElim : ∀ tag, p.isSecretTag tag → p.pol.canElim tag (p.dag.impl i).surface.modName = false :=
    fun tag hSec => projectPol_elim_unowned p.brands tag _ hSec
  have hValRel := valEff_parametric_secret_noninterference (fun _ => Unit)
    p.isSecretTag (fn.isObsCap p) (fn.isObsRes p) Eq hNoElim fn.body _ _ hEnvRel
  refine ⟨hValRel, fun extH resH hExtSec hResSec => ?_⟩
  exact valEff_parametric_secret_run_obs_eq (fun _ => Unit)
    p.isSecretTag (fn.isObsCap p) (fn.isObsRes p) hNoElim extH resH hExtSec hResSec
    fn.body _ _ hEnvRel

end SoundTs
