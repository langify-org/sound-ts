import SoundTs.Semantics
import SoundTs.Typing

/-!
# SoundTs.Parametricity

Pillar 1: Reynolds Relational Parametricity (binary logical relations) for Mini-TS,
unified with Pillar 4 contextual congruence via hole-indexed `HasTypeH`.

From ONE Fundamental Theorem (`relational_parametricity_ctx`), we derive:
1. `relational_parametricity` — Pillar 1 standard binary parametricity (`H = none`).
2. `pure_total_soundness` — termination, zero overflow, zero runtime errors, type safety.
3. `sealed_unforgeability` — external modules (`curMod ≠ owner`) can never forge `Sealed`.
4. `trySeal_runtime_invariant` — derived `Expr.trySealE` unconditionally guarantees its predicate.
5. `free_theorem_polymorphic_id` — any `∀ α, α → α` is the identity.
6. Pillar 4 contextual congruence (`ctx_logEquiv_congruence` in `EquivMutant.lean`) in 1 line!
-/

namespace SoundTs

/-- Pointwise binary relation lifted to lists (self-contained, zero Mathlib dependency). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil  : ListRel R [] []
  | cons : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem listRel_iff_of_iff {α β : Type} {P Q : α → β → Prop}
    (h : ∀ x y, P x y ↔ Q x y) :
    ∀ xs ys, ListRel P xs ys ↔ ListRel Q xs ys := by
  intro xs ys
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
    | cons _ _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons x xs ih => cases ys with
    | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | cons y ys =>
        exact ⟨fun hc => by cases hc with | cons h1 h2 => exact .cons ((h x y).mp h1) ((ih ys).mp h2),
               fun hc => by cases hc with | cons h1 h2 => exact .cons ((h x y).mpr h1) ((ih ys).mpr h2)⟩

abbrev Rel := Val → Val → Prop
abbrev RelEnv := Nat → Rel

def emptyRelEnv : RelEnv := fun _ _ _ => False

def consRel (R : Rel) (Δ : RelEnv) : RelEnv
  | 0     => R
  | i + 1 => Δ i

/-- Visibility-parameterized Reynolds logical relation on values. -/
def ValRel (vis : ModuleId → Prop) : RelEnv → Ty → Val → Val → Prop
  | Δ, .tvar i, v₁, v₂ => Δ i v₁ v₂
  | _, .unit, .unit, .unit => True
  | _, .bool, .bool b₁, .bool b₂ => b₁ = b₂
  | _, .str, .str s₁, .str s₂ => s₁ = s₂
  | _, .intRange lo hi, .int n₁, .int n₂ =>
      n₁ = n₂ ∧ lo ≤ n₁ ∧ n₁ ≤ hi ∧ isSafeInt53 n₁
  | Δ, .prod τ₁ τ₂, .pair a₁ b₁, .pair a₂ b₂ =>
      ValRel vis Δ τ₁ a₁ a₂ ∧ ValRel vis Δ τ₂ b₁ b₂
  | Δ, .sum τ₁ _, .inl a₁, .inl a₂ => ValRel vis Δ τ₁ a₁ a₂
  | Δ, .sum _ τ₂, .inr b₁, .inr b₂ => ValRel vis Δ τ₂ b₁ b₂
  | Δ, .list τ, .list xs₁, .list xs₂ => ListRel (ValRel vis Δ τ) xs₁ xs₂
  | Δ, .sealed owner name inner, .sealedVal o₁ n₁ v₁, .sealedVal o₂ n₂ v₂ =>
      o₁ = owner ∧ o₂ = owner ∧ n₁ = name ∧ n₂ = name ∧ vis owner ∧ ValRel vis Δ inner v₁ v₂
  | Δ, .arrow τ₁ τ₂, .clos ρ₁ body₁, .clos ρ₂ body₂ =>
      ∀ a₁ a₂, ValRel vis Δ τ₁ a₁ a₂ →
        ∃ (f₁ f₂ : Nat) (r₁ r₂ : Val),
          eval f₁ (a₁ :: ρ₁) body₁ = .ok r₁ ∧
          eval f₂ (a₂ :: ρ₂) body₂ = .ok r₂ ∧
          ValRel vis Δ τ₂ r₁ r₂
  | Δ, .forallT bodyTy, .tclos ρ₁ body₁, .tclos ρ₂ body₂ =>
      ∀ (R : Rel),
        ∃ (f₁ f₂ : Nat) (r₁ r₂ : Val),
          eval f₁ ρ₁ body₁ = .ok r₁ ∧
          eval f₂ ρ₂ body₂ = .ok r₂ ∧
          ValRel vis (consRel R Δ) bodyTy r₁ r₂
  | _, _, _, _ => False

def ExprRel (vis : ModuleId → Prop) (Δ : RelEnv) (τ : Ty)
    (ρ₁ ρ₂ : ValEnv) (e₁ e₂ : Expr) : Prop :=
  ∃ (f₁ f₂ : Nat) (v₁ v₂ : Val),
    eval f₁ ρ₁ e₁ = .ok v₁ ∧ eval f₂ ρ₂ e₂ = .ok v₂ ∧ ValRel vis Δ τ v₁ v₂

def EnvRel (vis : ModuleId → Prop) (Δ : RelEnv) : TyCtx → ValEnv → ValEnv → Prop
  | [], [], [] => True
  | τ :: Γ, v₁ :: ρ₁, v₂ :: ρ₂ => ValRel vis Δ τ v₁ v₂ ∧ EnvRel vis Δ Γ ρ₁ ρ₂
  | _, _, _ => False

def ValHasType (v : Val) (τ : Ty) : Prop := ValRel (fun _ => True) emptyRelEnv τ v v
def ValHasTypeVis (vis : ModuleId → Prop) (v : Val) (τ : Ty) : Prop := ValRel vis emptyRelEnv τ v v
def EnvMatches (ρ : ValEnv) (Γ : TyCtx) : Prop := EnvRel (fun _ => True) emptyRelEnv Γ ρ ρ
def EnvMatchesVis (vis : ModuleId → Prop) (ρ : ValEnv) (Γ : TyCtx) : Prop := EnvRel vis emptyRelEnv Γ ρ ρ

/-! ### Parallel Renaming & Substitution Lemmas for `ValRel` -/

theorem valRel_renameTy {vis : ModuleId → Prop} {r : Nat → Nat} {Δ₁ Δ₂ : RelEnv}
    (hr : ∀ i v₁ v₂, Δ₂ (r i) v₁ v₂ ↔ Δ₁ i v₁ v₂)
    (τ : Ty) (v₁ v₂ : Val) :
    ValRel vis Δ₂ (renameTy r τ) v₁ v₂ ↔ ValRel vis Δ₁ τ v₁ v₂ := by
  induction τ generalizing r Δ₁ Δ₂ v₁ v₂ with
  | tvar i => exact hr i v₁ v₂
  | unit | bool | str | intRange _ _ => cases v₁ <;> cases v₂ <;> simp [renameTy, ValRel]
  | prod _ _ iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [renameTy, ValRel]
      · exact ⟨fun ⟨h1, h2⟩ => ⟨(iha hr _ _).mp h1, (ihb hr _ _).mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨(iha hr _ _).mpr h1, (ihb hr _ _).mpr h2⟩⟩
  | sum _ _ iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [renameTy, ValRel]
      · exact iha hr _ _
      · exact ihb hr _ _
  | list _ iha =>
      cases v₁ <;> cases v₂ <;> simp only [renameTy, ValRel]
      · exact listRel_iff_of_iff (fun x y => iha hr x y) _ _
  | sealed _ _ _ iha =>
      cases v₁ <;> cases v₂ <;> simp only [renameTy, ValRel]
      · exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, (iha hr _ _).mp h6⟩,
               fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, (iha hr _ _).mpr h6⟩⟩
  | arrow _ _ iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [renameTy, ValRel]
      · constructor
        · intro hf x₁ x₂ hx
          rcases hf x₁ x₂ ((iha hr _ _).mpr hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr'⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb hr _ _).mp hr'⟩
        · intro hf x₁ x₂ hx
          rcases hf x₁ x₂ ((iha hr _ _).mp hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr'⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb hr _ _).mpr hr'⟩
  | forallT _ ih =>
      cases v₁ <;> cases v₂ <;> simp only [renameTy, ValRel]
      · have step : ∀ R i x y, consRel R Δ₂ (upRen r i) x y ↔ consRel R Δ₁ i x y := fun R i x y => by
          cases i with | zero => exact Iff.rfl | succ n => exact hr n x y
        constructor
        · intro hf R; rcases hf R with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, h⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ih (step R) _ _).mp h⟩
        · intro hf R; rcases hf R with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, h⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ih (step R) _ _).mpr h⟩

theorem valRel_substTyEnv {vis : ModuleId → Prop} {f : Nat → Ty} {Δ₁ Δ₂ : RelEnv}
    (hf : ∀ i v₁ v₂, ValRel vis Δ₂ (f i) v₁ v₂ ↔ Δ₁ i v₁ v₂)
    (τ : Ty) (v₁ v₂ : Val) :
    ValRel vis Δ₂ (substTyEnv f τ) v₁ v₂ ↔ ValRel vis Δ₁ τ v₁ v₂ := by
  induction τ generalizing f Δ₁ Δ₂ v₁ v₂ with
  | tvar i => exact hf i v₁ v₂
  | unit | bool | str | intRange _ _ => cases v₁ <;> cases v₂ <;> simp [substTyEnv, ValRel]
  | prod _ _ iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [substTyEnv, ValRel]
      · exact ⟨fun ⟨h1, h2⟩ => ⟨(iha hf _ _).mp h1, (ihb hf _ _).mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨(iha hf _ _).mpr h1, (ihb hf _ _).mpr h2⟩⟩
  | sum _ _ iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [substTyEnv, ValRel]
      · exact iha hf _ _
      · exact ihb hf _ _
  | list _ iha =>
      cases v₁ <;> cases v₂ <;> simp only [substTyEnv, ValRel]
      · exact listRel_iff_of_iff (fun x y => iha hf x y) _ _
  | sealed _ _ _ iha =>
      cases v₁ <;> cases v₂ <;> simp only [substTyEnv, ValRel]
      · exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, (iha hf _ _).mp h6⟩,
               fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, (iha hf _ _).mpr h6⟩⟩
  | arrow _ _ iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [substTyEnv, ValRel]
      · constructor
        · intro hfn x₁ x₂ hx
          rcases hfn x₁ x₂ ((iha hf _ _).mpr hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb hf _ _).mp hr⟩
        · intro hfn x₁ x₂ hx
          rcases hfn x₁ x₂ ((iha hf _ _).mp hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb hf _ _).mpr hr⟩
  | forallT _ ih =>
      cases v₁ <;> cases v₂ <;> simp only [substTyEnv, ValRel]
      · have step : ∀ R i x y, ValRel vis (consRel R Δ₂) (upSub f i) x y ↔ consRel R Δ₁ i x y :=
          fun R i x y => by
            cases i with
            | zero => exact Iff.rfl
            | succ n => exact Iff.trans (valRel_renameTy (fun _ _ _ => Iff.rfl) (f n) x y) (hf n x y)
        constructor
        · intro hfn R; rcases hfn R with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, h⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ih (step R) _ _).mp h⟩
        · intro hfn R; rcases hfn R with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, h⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ih (step R) _ _).mpr h⟩

theorem valRel_shiftTy1 {vis : ModuleId → Prop} (Δ : RelEnv) (R : Rel) (τ : Ty) (v₁ v₂ : Val) :
    ValRel vis (consRel R Δ) (shiftTy1 τ) v₁ v₂ ↔ ValRel vis Δ τ v₁ v₂ :=
  valRel_renameTy (fun _ _ _ => Iff.rfl) τ v₁ v₂

theorem valRel_substTy0 {vis : ModuleId → Prop} (Δ : RelEnv) (σ τ : Ty) (v₁ v₂ : Val) :
    ValRel vis Δ (substTy0 σ τ) v₁ v₂ ↔ ValRel vis (consRel (ValRel vis Δ σ) Δ) τ v₁ v₂ :=
  valRel_substTyEnv (fun i _ _ => by cases i <;> exact Iff.rfl) τ v₁ v₂

private theorem envRel_lookup {vis : ModuleId → Prop} {Δ : RelEnv} {Γ : TyCtx}
    {ρ₁ ρ₂ : ValEnv} {idx : Nat} {τ : Ty}
    (henv : EnvRel vis Δ Γ ρ₁ ρ₂) (hget : Γ[idx]? = some τ) :
    ∃ v₁ v₂, ρ₁[idx]? = some v₁ ∧ ρ₂[idx]? = some v₂ ∧ ValRel vis Δ τ v₁ v₂ := by
  induction Γ generalizing ρ₁ ρ₂ idx with
  | nil => simp at hget
  | cons _ Γ ih =>
      cases ρ₁ with
      | nil => cases henv
      | cons v₁ ρ₁ =>
          cases ρ₂ with
          | nil => cases henv
          | cons v₂ ρ₂ =>
              cases idx with
              | zero => simp at hget; subst hget; exact ⟨v₁, v₂, rfl, rfl, henv.1⟩
              | succ n =>
                  rcases ih henv.2 (by simpa using hget) with ⟨u₁, u₂, hu₁, hu₂, hrel⟩
                  exact ⟨u₁, u₂, by simpa using hu₁, by simpa using hu₂, hrel⟩

private theorem envRel_shiftCtx {vis : ModuleId → Prop} {Δ : RelEnv} {R : Rel}
    {Γ : TyCtx} {ρ₁ ρ₂ : ValEnv} (henv : EnvRel vis Δ Γ ρ₁ ρ₂) :
    EnvRel vis (consRel R Δ) (shiftCtx Γ) ρ₁ ρ₂ := by
  induction Γ generalizing ρ₁ ρ₂ with
  | nil => cases ρ₁ <;> cases ρ₂ <;> first | trivial | cases henv
  | cons τ _ ih =>
      cases ρ₁ with
      | nil => cases henv
      | cons v₁ ρ₁ =>
          cases ρ₂ with
          | nil => cases henv
          | cons v₂ ρ₂ => exact ⟨(valRel_shiftTy1 Δ R τ v₁ v₂).mpr henv.1, ih henv.2⟩

/-! ### Relational Lemmas for Bounded Combinators (`listMap`, `listFoldl`, `repeatN`) -/

private theorem evalListMap_rel {vis : ModuleId → Prop} {Δ : RelEnv} {τ₁ τ₂ : Ty}
    {cEnv₁ cEnv₂ : ValEnv} {cBody₁ cBody₂ : Expr}
    (hfn : ∀ a₁ a₂, ValRel vis Δ τ₁ a₁ a₂ →
      ∃ f₁ f₂ r₁ r₂, eval f₁ (a₁ :: cEnv₁) cBody₁ = .ok r₁ ∧
                     eval f₂ (a₂ :: cEnv₂) cBody₂ = .ok r₂ ∧
                     ValRel vis Δ τ₂ r₁ r₂)
    {xs₁ xs₂ : List Val} (hxs : ListRel (ValRel vis Δ τ₁) xs₁ xs₂) :
    ∃ (f₁ f₂ : Nat) (ys₁ ys₂ : List Val),
      evalListMap (eval f₁) cEnv₁ cBody₁ xs₁ = .ok (.list ys₁) ∧
      evalListMap (eval f₂) cEnv₂ cBody₂ xs₂ = .ok (.list ys₂) ∧
      ListRel (ValRel vis Δ τ₂) ys₁ ys₂ := by
  induction hxs with
  | nil => exact ⟨0, 0, [], [], rfl, rfl, .nil⟩
  | cons hxy _ ih =>
      rcases hfn _ _ hxy with ⟨fa₁, fa₂, y₁, y₂, hfa₁, hfa₂, hy⟩
      rcases ih with ⟨fb₁, fb₂, ys₁, ys₂, hfb₁, hfb₂, hys⟩
      refine ⟨max fa₁ fb₁, max fa₂ fb₂, y₁ :: ys₁, y₂ :: ys₂, ?_, ?_, .cons hy hys⟩
      · simp [evalListMap, eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁,
              evalListMap_mono (fun _ _ _ h => eval_mono (Nat.le_max_right fa₁ fb₁) h) hfb₁,
              EvalResult.andThen]
      · simp [evalListMap, eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂,
              evalListMap_mono (fun _ _ _ h => eval_mono (Nat.le_max_right fa₂ fb₂) h) hfb₂,
              EvalResult.andThen]

private theorem evalListFoldl_rel {vis : ModuleId → Prop} {Δ : RelEnv} {τAcc τElem : Ty}
    {cEnv₁ cEnv₂ : ValEnv} {cBody₁ cBody₂ : Expr}
    (hstep : ∀ acc₁ acc₂, ValRel vis Δ τAcc acc₁ acc₂ →
      ∃ f₁ f₂ fn₁ fn₂, eval f₁ (acc₁ :: cEnv₁) cBody₁ = .ok fn₁ ∧
                       eval f₂ (acc₂ :: cEnv₂) cBody₂ = .ok fn₂ ∧
                       ValRel vis Δ (.arrow τElem τAcc) fn₁ fn₂)
    {xs₁ xs₂ : List Val} (hxs : ListRel (ValRel vis Δ τElem) xs₁ xs₂) :
    ∀ {acc₁ acc₂ : Val}, ValRel vis Δ τAcc acc₁ acc₂ →
      ∃ (f₁ f₂ : Nat) (r₁ r₂ : Val),
        evalListFoldl (eval f₁) cEnv₁ cBody₁ acc₁ xs₁ = .ok r₁ ∧
        evalListFoldl (eval f₂) cEnv₂ cBody₂ acc₂ xs₂ = .ok r₂ ∧
        ValRel vis Δ τAcc r₁ r₂ := by
  induction hxs with
  | nil => intro acc₁ acc₂ hacc; exact ⟨0, 0, acc₁, acc₂, rfl, rfl, hacc⟩
  | cons hxy _ ih =>
      intro acc₁ acc₂ hacc
      rcases hstep acc₁ acc₂ hacc with ⟨fa₁, fa₂, fn₁, fn₂, hfa₁, hfa₂, hfn⟩
      cases fn₁ with
      | clos _ _ =>
        cases fn₂ with
        | clos _ _ =>
          rcases hfn _ _ hxy with ⟨fb₁, fb₂, acc₁', acc₂', hfb₁, hfb₂, hacc'⟩
          rcases ih hacc' with ⟨fc₁, fc₂, r₁, r₂, hfc₁, hfc₂, hr⟩
          let m₁ := max fa₁ (max fb₁ fc₁)
          let m₂ := max fa₂ (max fb₂ fc₂)
          refine ⟨m₁, m₂, r₁, r₂, ?_, ?_, hr⟩
          · simp [evalListFoldl, eval_mono (f₂ := m₁) (by omega) hfa₁, eval_mono (f₂ := m₁) (by omega) hfb₁,
                  evalListFoldl_mono (fun _ _ _ h => eval_mono (f₂ := m₁) (by omega) h) hfc₁, EvalResult.andThen]
          · simp [evalListFoldl, eval_mono (f₂ := m₂) (by omega) hfa₂, eval_mono (f₂ := m₂) (by omega) hfb₂,
                  evalListFoldl_mono (fun _ _ _ h => eval_mono (f₂ := m₂) (by omega) h) hfc₂, EvalResult.andThen]
        | _ => cases hfn
      | _ => cases hfn

private theorem evalRepeat_rel {vis : ModuleId → Prop} {Δ : RelEnv} {τAcc : Ty}
    {cEnv₁ cEnv₂ : ValEnv} {cBody₁ cBody₂ : Expr}
    (hstep : ∀ acc₁ acc₂, ValRel vis Δ τAcc acc₁ acc₂ →
      ∃ f₁ f₂ r₁ r₂, eval f₁ (acc₁ :: cEnv₁) cBody₁ = .ok r₁ ∧
                     eval f₂ (acc₂ :: cEnv₂) cBody₂ = .ok r₂ ∧
                     ValRel vis Δ τAcc r₁ r₂)
    (n : Nat) :
    ∀ {acc₁ acc₂ : Val}, ValRel vis Δ τAcc acc₁ acc₂ →
      ∃ (f₁ f₂ : Nat) (r₁ r₂ : Val),
        evalRepeat (eval f₁) cEnv₁ cBody₁ n acc₁ = .ok r₁ ∧
        evalRepeat (eval f₂) cEnv₂ cBody₂ n acc₂ = .ok r₂ ∧
        ValRel vis Δ τAcc r₁ r₂ := by
  induction n with
  | zero => intro acc₁ acc₂ hacc; exact ⟨0, 0, acc₁, acc₂, rfl, rfl, hacc⟩
  | succ _ ih =>
      intro acc₁ acc₂ hacc
      rcases hstep acc₁ acc₂ hacc with ⟨fa₁, fa₂, acc₁', acc₂', hfa₁, hfa₂, hacc'⟩
      rcases ih hacc' with ⟨fb₁, fb₂, r₁, r₂, hfb₁, hfb₂, hr⟩
      refine ⟨max fa₁ fb₁, max fa₂ fb₂, r₁, r₂, ?_, ?_, hr⟩
      · simp [evalRepeat, eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁,
              evalRepeat_mono (fun _ _ _ h => eval_mono (Nat.le_max_right fa₁ fb₁) h) hfb₁,
              EvalResult.andThen]
      · simp [evalRepeat, eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂,
              evalRepeat_mono (fun _ _ _ h => eval_mono (Nat.le_max_right fa₂ fb₂) h) hfb₂,
              EvalResult.andThen]

/-! ### Unified Pillar 1 + Pillar 4 Fundamental Theorem (`relational_parametricity_ctx`) -/

/-- Unified Fundamental Theorem of Relational Parametricity & Contextual Congruence:
    Any context `C` typed under `HasTypeH curMod H k Γ C τ` maps related hole fillers
    `(sub₁, sub₂)` and related environments `(ρ₁, ρ₂)` to related results for `C.plug sub₁`
    and `C.plug sub₂` under any visibility predicate `vis` holding on `curMod`. -/
theorem relational_parametricity_ctx
    {curMod : ModuleId} {vis : ModuleId → Prop} (hvis : vis curMod)
    {H : HoleSpec} {sub₁ sub₂ : Expr}
    (hhole : ∀ k₀ Γ₀ τ₀, H = some (k₀, Γ₀, τ₀) →
      ∀ Δ ρ₁ ρ₂, EnvRel vis Δ Γ₀ ρ₁ ρ₂ → ExprRel vis Δ τ₀ ρ₁ ρ₂ sub₁ sub₂)
    {k : Nat} {Δ : RelEnv} {Γ : TyCtx} {C : Expr} {τ : Ty} {ρ₁ ρ₂ : ValEnv}
    (ht : HasTypeH curMod H k Γ C τ)
    (henv : EnvRel vis Δ Γ ρ₁ ρ₂) :
    ExprRel vis Δ τ ρ₁ ρ₂ (C.plug sub₁) (C.plug sub₂) := by
  induction ht generalizing Δ ρ₁ ρ₂ with
  | hole hEq => exact hhole _ _ _ hEq Δ ρ₁ ρ₂ henv
  | var hget =>
      rcases envRel_lookup henv hget with ⟨v₁, v₂, hv₁, hv₂, hrel⟩
      exact ⟨1, 1, v₁, v₂, by simp [Expr.plug, eval, hv₁], by simp [Expr.plug, eval, hv₂], hrel⟩
  | unitLit => exact ⟨1, 1, .unit, .unit, rfl, rfl, trivial⟩
  | @boolLit _ _ b => exact ⟨1, 1, .bool b, .bool b, rfl, rfl, rfl⟩
  | @strLit _ _ s => exact ⟨1, 1, .str s, .str s, rfl, rfl, rfl⟩
  | intLit hsafe =>
      have hb := (isSafeInt53Bool_iff _).mpr hsafe
      exact ⟨1, 1, .int _, .int _, by simp [Expr.plug, eval, evalLit, checkInt53, hb],
             by simp [Expr.plug, eval, evalLit, checkInt53, hb],
             ⟨rfl, Int.le_refl _, Int.le_refl _, hsafe⟩⟩
  | @arithBin _ _ op _ _ _ _ _ _ _ _ _ hop ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | int a₁ => cases v₂ with
        | int a₂ => cases w₁ with
          | int b₁ => cases w₂ with
            | int b₂ =>
                rcases hv with ⟨rfl, ha1, ha2, _⟩
                rcases hw with ⟨rfl, hb1, hb2, _⟩
                rcases ArithOp.interval53_sound hop ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ with ⟨hcont, hsafe⟩
                have hsb := (isSafeInt53Bool_iff _).mpr hsafe
                refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .int (op.eval a₁ b₁), .int (op.eval a₁ b₁),
                        ?_, ?_, ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₁ g₁) hf₁,
                        eval_mono (Nat.le_max_right f₁ g₁) hg₁, EvalResult.andThen, evalBinOp, checkInt53, hsb]
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₂ g₂) hf₂,
                        eval_mono (Nat.le_max_right f₂ g₂) hg₂, EvalResult.andThen, evalBinOp, checkInt53, hsb]
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | @cmpBin _ _ op _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | int a₁ => cases v₂ with
        | int a₂ => cases w₁ with
          | int b₁ => cases w₂ with
            | int b₂ =>
                rcases hv with ⟨rfl, _, _, _⟩; rcases hw with ⟨rfl, _, _, _⟩
                refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .bool (op.eval a₁ b₁), .bool (op.eval a₁ b₁), ?_, ?_, rfl⟩
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₁ g₁) hf₁,
                        eval_mono (Nat.le_max_right f₁ g₁) hg₁, EvalResult.andThen, evalBinOp]
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₂ g₂) hf₂,
                        eval_mono (Nat.le_max_right f₂ g₂) hg₂, EvalResult.andThen, evalBinOp]
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | @boolBin _ _ op _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | bool a₁ => cases v₂ with
        | bool a₂ => cases w₁ with
          | bool b₁ => cases w₂ with
            | bool b₂ =>
                cases hv; cases hw
                refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .bool (op.eval a₁ b₁), .bool (op.eval a₁ b₁), ?_, ?_, rfl⟩
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₁ g₁) hf₁,
                        eval_mono (Nat.le_max_right f₁ g₁) hg₁, EvalResult.andThen, evalBinOp]
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₂ g₂) hf₂,
                        eval_mono (Nat.le_max_right f₂ g₂) hg₂, EvalResult.andThen, evalBinOp]
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | intNeg _ hneg ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | int a₁ => cases v₂ with
        | int a₂ =>
            rcases hv with ⟨rfl, ha1, ha2, _⟩
            rcases Interval.neg53_sound hneg ⟨ha1, ha2⟩ with ⟨hcont, hsafe⟩
            have hsb := (isSafeInt53Bool_iff _).mpr hsafe
            exact ⟨f₁ + 1, f₂ + 1, .int (-a₁), .int (-a₁),
                   by simp [Expr.plug, eval, hf₁, EvalResult.andThen, evalUnOp, checkInt53, hsb],
                   by simp [Expr.plug, eval, hf₂, EvalResult.andThen, evalUnOp, checkInt53, hsb],
                   ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
        | _ => cases hv
      | _ => cases hv
  | bNot _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | bool b₁ => cases v₂ with
        | bool b₂ =>
            cases hv
            exact ⟨f₁ + 1, f₂ + 1, .bool (!b₁), .bool (!b₁),
                   by simp [Expr.plug, eval, hf₁, EvalResult.andThen, evalUnOp],
                   by simp [Expr.plug, eval, hf₂, EvalResult.andThen, evalUnOp], rfl⟩
        | _ => cases hv
      | _ => cases hv
  | intSeal _ hval hsub ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | int a₁ => cases v₂ with
        | int a₂ =>
            rcases hv with ⟨rfl, ha1, ha2, _⟩
            have hcont := Interval.sub_contains hsub ⟨ha1, ha2⟩
            have hsafe := Interval.contains_safe53 hval hcont
            have hsb := (isSafeInt53Bool_iff _).mpr hsafe
            exact ⟨f₁ + 1, f₂ + 1, .int a₁, .int a₁,
                   by simp [Expr.plug, eval, hf₁, EvalResult.andThen, hcont.1, hcont.2, hsb],
                   by simp [Expr.plug, eval, hf₂, EvalResult.andThen, hcont.1, hcont.2, hsb],
                   ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
        | _ => cases hv
      | _ => cases hv
  | ite _ _ _ ihc iht ihf =>
      rcases ihc henv with ⟨fc₁, fc₂, vc₁, vc₂, hfc₁, hfc₂, hvc⟩
      cases vc₁ with
      | bool b₁ => cases vc₂ with
        | bool b₂ =>
            cases hvc
            cases b₁ with
            | true =>
                rcases iht henv with ⟨ft₁, ft₂, r₁, r₂, hft₁, hft₂, hr⟩
                refine ⟨max fc₁ ft₁ + 1, max fc₂ ft₂ + 1, r₁, r₂, ?_, ?_, hr⟩
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fc₁ ft₁) hfc₁,
                        eval_mono (Nat.le_max_right fc₁ ft₁) hft₁, EvalResult.andThen]
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fc₂ ft₂) hfc₂,
                        eval_mono (Nat.le_max_right fc₂ ft₂) hft₂, EvalResult.andThen]
            | false =>
                rcases ihf henv with ⟨ff₁, ff₂, r₁, r₂, hff₁, hff₂, hr⟩
                refine ⟨max fc₁ ff₁ + 1, max fc₂ ff₂ + 1, r₁, r₂, ?_, ?_, hr⟩
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fc₁ ff₁) hfc₁,
                        eval_mono (Nat.le_max_right fc₁ ff₁) hff₁, EvalResult.andThen]
                · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fc₂ ff₂) hfc₂,
                        eval_mono (Nat.le_max_right fc₂ ff₂) hff₂, EvalResult.andThen]
        | _ => cases hvc
      | _ => cases hvc
  | iteInt _ _ _ ihc iht ihf =>
      rcases ihc henv with ⟨fc₁, fc₂, vc₁, vc₂, hfc₁, hfc₂, hvc⟩
      cases vc₁ with
      | bool b₁ => cases vc₂ with
        | bool b₂ =>
            cases hvc
            cases b₁ with
            | true =>
                rcases iht henv with ⟨ft₁, ft₂, r₁, r₂, hft₁, hft₂, hr⟩
                cases r₁ with
                | int n₁ => cases r₂ with
                  | int n₂ =>
                      rcases hr with ⟨rfl, hlo, hhi, hsafe⟩
                      refine ⟨max fc₁ ft₁ + 1, max fc₂ ft₂ + 1, .int n₁, .int n₁, ?_, ?_, ⟨rfl, by omega, by omega, hsafe⟩⟩
                      · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fc₁ ft₁) hfc₁,
                              eval_mono (Nat.le_max_right fc₁ ft₁) hft₁, EvalResult.andThen]
                      · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fc₂ ft₂) hfc₂,
                              eval_mono (Nat.le_max_right fc₂ ft₂) hft₂, EvalResult.andThen]
                  | _ => cases hr
                | _ => cases hr
            | false =>
                rcases ihf henv with ⟨ff₁, ff₂, r₁, r₂, hff₁, hff₂, hr⟩
                cases r₁ with
                | int n₁ => cases r₂ with
                  | int n₂ =>
                      rcases hr with ⟨rfl, hlo, hhi, hsafe⟩
                      refine ⟨max fc₁ ff₁ + 1, max fc₂ ff₂ + 1, .int n₁, .int n₁, ?_, ?_, ⟨rfl, by omega, by omega, hsafe⟩⟩
                      · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fc₁ ff₁) hfc₁,
                              eval_mono (Nat.le_max_right fc₁ ff₁) hff₁, EvalResult.andThen]
                      · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fc₂ ff₂) hfc₂,
                              eval_mono (Nat.le_max_right fc₂ ff₂) hff₂, EvalResult.andThen]
                  | _ => cases hr
                | _ => cases hr
        | _ => cases hvc
      | _ => cases hvc
  | letE _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ (ρ₁ := v₁ :: ρ₁) (ρ₂ := v₂ :: ρ₂) ⟨hv, henv⟩ with ⟨g₁, g₂, r₁, r₂, hg₁, hg₂, hr⟩
      refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, r₁, r₂, ?_, ?_, hr⟩
      · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₁ g₁) hf₁,
              eval_mono (Nat.le_max_right f₁ g₁) hg₁, EvalResult.andThen]
      · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₂ g₂) hf₂,
              eval_mono (Nat.le_max_right f₂ g₂) hg₂, EvalResult.andThen]
  | pair _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .pair v₁ w₁, .pair v₂ w₂, ?_, ?_, ⟨hv, hw⟩⟩
      · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₁ g₁) hf₁,
              eval_mono (Nat.le_max_right f₁ g₁) hg₁, EvalResult.andThen]
      · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₂ g₂) hf₂,
              eval_mono (Nat.le_max_right f₂ g₂) hg₂, EvalResult.andThen]
  | fst _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | pair a₁ _ => cases v₂ with
        | pair a₂ _ =>
            exact ⟨f₁ + 1, f₂ + 1, a₁, a₂,
                   by simp [Expr.plug, eval, hf₁, EvalResult.andThen],
                   by simp [Expr.plug, eval, hf₂, EvalResult.andThen], hv.1⟩
        | _ => cases hv
      | _ => cases hv
  | snd _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | pair _ b₁ => cases v₂ with
        | pair _ b₂ =>
            exact ⟨f₁ + 1, f₂ + 1, b₁, b₂,
                   by simp [Expr.plug, eval, hf₁, EvalResult.andThen],
                   by simp [Expr.plug, eval, hf₂, EvalResult.andThen], hv.2⟩
        | _ => cases hv
      | _ => cases hv
  | inl _ _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      exact ⟨f₁ + 1, f₂ + 1, .inl v₁, .inl v₂,
             by simp [Expr.plug, eval, hf₁, EvalResult.andThen],
             by simp [Expr.plug, eval, hf₂, EvalResult.andThen], hv⟩
  | inr _ _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      exact ⟨f₁ + 1, f₂ + 1, .inr v₁, .inr v₂,
             by simp [Expr.plug, eval, hf₁, EvalResult.andThen],
             by simp [Expr.plug, eval, hf₂, EvalResult.andThen], hv⟩
  | caseSum _ _ _ ihs ihl ihr =>
      rcases ihs henv with ⟨fs₁, fs₂, vs₁, vs₂, hfs₁, hfs₂, hvs⟩
      cases vs₁ with
      | inl a₁ => cases vs₂ with
        | inl a₂ =>
            rcases ihl (ρ₁ := a₁ :: ρ₁) (ρ₂ := a₂ :: ρ₂) ⟨hvs, henv⟩ with ⟨fl₁, fl₂, r₁, r₂, hfl₁, hfl₂, hr⟩
            refine ⟨max fs₁ fl₁ + 1, max fs₂ fl₂ + 1, r₁, r₂, ?_, ?_, hr⟩
            · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fs₁ fl₁) hfs₁,
                    eval_mono (Nat.le_max_right fs₁ fl₁) hfl₁, EvalResult.andThen]
            · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fs₂ fl₂) hfs₂,
                    eval_mono (Nat.le_max_right fs₂ fl₂) hfl₂, EvalResult.andThen]
        | _ => cases hvs
      | inr b₁ => cases vs₂ with
        | inr b₂ =>
            rcases ihr (ρ₁ := b₁ :: ρ₁) (ρ₂ := b₂ :: ρ₂) ⟨hvs, henv⟩ with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
            refine ⟨max fs₁ fr₁ + 1, max fs₂ fr₂ + 1, r₁, r₂, ?_, ?_, hr⟩
            · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fs₁ fr₁) hfs₁,
                    eval_mono (Nat.le_max_right fs₁ fr₁) hfr₁, EvalResult.andThen]
            · simp [Expr.plug, eval, eval_mono (Nat.le_max_left fs₂ fr₂) hfs₂,
                    eval_mono (Nat.le_max_right fs₂ fr₂) hfr₂, EvalResult.andThen]
        | _ => cases hvs
      | _ => cases hvs
  | listNil _ => exact ⟨1, 1, .list [], .list [], rfl, rfl, .nil⟩
  | listCons _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases w₁ with
      | list xs₁ => cases w₂ with
        | list xs₂ =>
            refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .list (v₁ :: xs₁), .list (v₂ :: xs₂), ?_, ?_, .cons hv hw⟩
            · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₁ g₁) hf₁,
                    eval_mono (Nat.le_max_right f₁ g₁) hg₁, EvalResult.andThen]
            · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₂ g₂) hf₂,
                    eval_mono (Nat.le_max_right f₂ g₂) hg₂, EvalResult.andThen]
        | _ => cases hw
      | _ => cases hw
  | isEmpty _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | list xs₁ => cases v₂ with
        | list xs₂ =>
            have hemp : xs₁.isEmpty = xs₂.isEmpty := by cases hv <;> rfl
            exact ⟨f₁ + 1, f₂ + 1, .bool xs₁.isEmpty, .bool xs₂.isEmpty,
                   by simp [Expr.plug, eval, hf₁, EvalResult.andThen],
                   by simp [Expr.plug, eval, hf₂, EvalResult.andThen], hemp⟩
        | _ => cases hv
      | _ => cases hv
  | listMap _ _ ihf ihx =>
      rcases ihf henv with ⟨ff₁, ff₂, vf₁, vf₂, hff₁, hff₂, hvf⟩
      rcases ihx henv with ⟨fx₁, fx₂, vx₁, vx₂, hfx₁, hfx₂, hvx⟩
      cases vf₁ with
      | clos _ _ => cases vf₂ with
        | clos _ _ => cases vx₁ with
          | list _ => cases vx₂ with
            | list _ =>
                rcases evalListMap_rel hvf hvx with ⟨fm₁, fm₂, ys₁, ys₂, hfm₁, hfm₂, hys⟩
                let m₁ := max ff₁ (max fx₁ fm₁)
                let m₂ := max ff₂ (max fx₂ fm₂)
                refine ⟨m₁ + 1, m₂ + 1, .list ys₁, .list ys₂, ?_, ?_, hys⟩
                · simp [Expr.plug, eval, eval_mono (f₂ := m₁) (by omega) hff₁, eval_mono (f₂ := m₁) (by omega) hfx₁,
                        evalListMap_mono (fun _ _ _ h => eval_mono (f₂ := m₁) (by omega) h) hfm₁, EvalResult.andThen]
                · simp [Expr.plug, eval, eval_mono (f₂ := m₂) (by omega) hff₂, eval_mono (f₂ := m₂) (by omega) hfx₂,
                        evalListMap_mono (fun _ _ _ h => eval_mono (f₂ := m₂) (by omega) h) hfm₂, EvalResult.andThen]
            | _ => cases hvx
          | _ => cases hvx
        | _ => cases hvf
      | _ => cases hvf
  | listFoldl _ _ _ ihs ihi ihx =>
      rcases ihs henv with ⟨fs₁, fs₂, vs₁, vs₂, hfs₁, hfs₂, hvs⟩
      rcases ihi henv with ⟨fi₁, fi₂, vi₁, vi₂, hfi₁, hfi₂, hvi⟩
      rcases ihx henv with ⟨fx₁, fx₂, vx₁, vx₂, hfx₁, hfx₂, hvx⟩
      cases vs₁ with
      | clos _ _ => cases vs₂ with
        | clos _ _ => cases vx₁ with
          | list _ => cases vx₂ with
            | list _ =>
                rcases evalListFoldl_rel hvs hvx hvi with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
                let m₁ := max (max fs₁ fi₁) (max fx₁ fr₁)
                let m₂ := max (max fs₂ fi₂) (max fx₂ fr₂)
                refine ⟨m₁ + 1, m₂ + 1, r₁, r₂, ?_, ?_, hr⟩
                · simp [Expr.plug, eval, eval_mono (f₂ := m₁) (by omega) hfs₁,
                        eval_mono (f₂ := m₁) (by omega) hfi₁, eval_mono (f₂ := m₁) (by omega) hfx₁,
                        evalListFoldl_mono (fun _ _ _ h => eval_mono (f₂ := m₁) (by omega) h) hfr₁,
                        EvalResult.andThen]
                · simp [Expr.plug, eval, eval_mono (f₂ := m₂) (by omega) hfs₂,
                        eval_mono (f₂ := m₂) (by omega) hfi₂, eval_mono (f₂ := m₂) (by omega) hfx₂,
                        evalListFoldl_mono (fun _ _ _ h => eval_mono (f₂ := m₂) (by omega) h) hfr₂,
                        EvalResult.andThen]
            | _ => cases hvx
          | _ => cases hvx
        | _ => cases hvs
      | _ => cases hvs
  | repeatN _ hlo _ _ ihn ihi ihs =>
      rcases ihn henv with ⟨fn₁, fn₂, vn₁, vn₂, hfn₁, hfn₂, hvn⟩
      rcases ihi henv with ⟨fi₁, fi₂, vi₁, vi₂, hfi₁, hfi₂, hvi⟩
      rcases ihs henv with ⟨fs₁, fs₂, vs₁, vs₂, hfs₁, hfs₂, hvs⟩
      cases vn₁ with
      | int n₁ => cases vn₂ with
        | int n₂ =>
            rcases hvn with ⟨rfl, hnlo, _, _⟩
            have hnn : 0 ≤ n₁ := Int.le_trans hlo hnlo
            cases vs₁ with
            | clos _ _ => cases vs₂ with
              | clos _ _ =>
                  rcases evalRepeat_rel hvs n₁.toNat hvi with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
                  let m₁ := max (max fn₁ fi₁) (max fs₁ fr₁)
                  let m₂ := max (max fn₂ fi₂) (max fs₂ fr₂)
                  refine ⟨m₁ + 1, m₂ + 1, r₁, r₂, ?_, ?_, hr⟩
                  · simp [Expr.plug, eval, hnn, eval_mono (f₂ := m₁) (by omega) hfn₁,
                          eval_mono (f₂ := m₁) (by omega) hfi₁, eval_mono (f₂ := m₁) (by omega) hfs₁,
                          evalRepeat_mono (fun _ _ _ h => eval_mono (f₂ := m₁) (by omega) h) hfr₁,
                          EvalResult.andThen]
                  · simp [Expr.plug, eval, hnn, eval_mono (f₂ := m₂) (by omega) hfn₂,
                          eval_mono (f₂ := m₂) (by omega) hfi₂, eval_mono (f₂ := m₂) (by omega) hfs₂,
                          evalRepeat_mono (fun _ _ _ h => eval_mono (f₂ := m₂) (by omega) h) hfr₂,
                          EvalResult.andThen]
              | _ => cases hvs
            | _ => cases hvs
        | _ => cases hvn
      | _ => cases hvn
  | @sealE _ _ owner _ _ _ hown _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      exact ⟨f₁ + 1, f₂ + 1, .sealedVal owner _ v₁, .sealedVal owner _ v₂,
             by simp [Expr.plug, eval, hf₁, EvalResult.andThen],
             by simp [Expr.plug, eval, hf₂, EvalResult.andThen],
             ⟨rfl, rfl, rfl, rfl, hown ▸ hvis, hv⟩⟩
  | unsealE _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | sealedVal _ _ inner₁ => cases v₂ with
        | sealedVal _ _ inner₂ =>
            rcases hv with ⟨_, _, _, _, _, hinner⟩
            exact ⟨f₁ + 1, f₂ + 1, inner₁, inner₂,
                   by simp [Expr.plug, eval, hf₁, EvalResult.andThen],
                   by simp [Expr.plug, eval, hf₂, EvalResult.andThen], hinner⟩
        | _ => cases hv
      | _ => cases hv
  | lam _ _ ih =>
      exact ⟨1, 1, .clos ρ₁ _, .clos ρ₂ _, rfl, rfl, fun _ _ ha => ih ⟨ha, henv⟩⟩
  | app _ _ ihf iha =>
      rcases ihf henv with ⟨ff₁, ff₂, vf₁, vf₂, hff₁, hff₂, hvf⟩
      rcases iha henv with ⟨fa₁, fa₂, va₁, va₂, hfa₁, hfa₂, hva⟩
      cases vf₁ with
      | clos _ _ => cases vf₂ with
        | clos _ _ =>
            rcases hvf va₁ va₂ hva with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
            let m₁ := max ff₁ (max fa₁ fr₁)
            let m₂ := max ff₂ (max fa₂ fr₂)
            refine ⟨m₁ + 1, m₂ + 1, r₁, r₂, ?_, ?_, hr⟩
            · simp [Expr.plug, eval, eval_mono (f₂ := m₁) (by omega) hff₁, eval_mono (f₂ := m₁) (by omega) hfa₁,
                    eval_mono (f₂ := m₁) (by omega) hfr₁, EvalResult.andThen]
            · simp [Expr.plug, eval, eval_mono (f₂ := m₂) (by omega) hff₂, eval_mono (f₂ := m₂) (by omega) hfa₂,
                    eval_mono (f₂ := m₂) (by omega) hfr₂, EvalResult.andThen]
        | _ => cases hvf
      | _ => cases hvf
  | tlam _ ih =>
      exact ⟨1, 1, .tclos ρ₁ _, .tclos ρ₂ _, rfl, rfl, fun _ => ih (envRel_shiftCtx henv)⟩
  | tapp _ _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | tclos _ _ => cases v₂ with
        | tclos _ _ =>
            rcases hv (ValRel vis Δ _) with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
            refine ⟨max f₁ fr₁ + 1, max f₂ fr₂ + 1, r₁, r₂, ?_, ?_, (valRel_substTy0 Δ _ _ r₁ r₂).mpr hr⟩
            · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₁ fr₁) hf₁,
                    eval_mono (Nat.le_max_right f₁ fr₁) hfr₁, EvalResult.andThen]
            · simp [Expr.plug, eval, eval_mono (Nat.le_max_left f₂ fr₂) hf₂,
                    eval_mono (Nat.le_max_right f₂ fr₂) hfr₂, EvalResult.andThen]
        | _ => cases hv
      | _ => cases hv

/-! ### Pillar 1 Corollaries -/

/-- Pillar 1 (Standard Relational Parametricity, `H = none`). -/
theorem relational_parametricity
    {curMod : ModuleId} {vis : ModuleId → Prop} (hvis : vis curMod)
    {k : Nat} {Δ : RelEnv} {Γ : TyCtx} {e : Expr} {τ : Ty} {ρ₁ ρ₂ : ValEnv}
    (ht : HasType curMod k Γ e τ)
    (henv : EnvRel vis Δ Γ ρ₁ ρ₂) :
    ExprRel vis Δ τ ρ₁ ρ₂ e e := by
  have h := relational_parametricity_ctx hvis (sub₁ := .unitLit) (sub₂ := .unitLit)
    (fun _ _ _ hEq => by cases hEq) ht henv
  rwa [plug_eq_self_of_holeFree ht] at h

/-- Corollary 1 (`pure_total_soundness`): total termination, zero overflow/errors, type safety. -/
theorem pure_total_soundness
    {curMod : ModuleId} {Γ : TyCtx} {e : Expr} {τ : Ty} {ρ : ValEnv}
    (ht : HasType curMod 0 Γ e τ)
    (henv : EnvMatches ρ Γ) :
    ∃ (fuel : Nat) (v : Val), eval fuel ρ e = .ok v ∧ ValHasType v τ := by
  rcases relational_parametricity (vis := fun _ => True) trivial ht henv with
    ⟨f₁, _, v₁, v₂, hf₁, hf₂, hrel⟩
  have heq := eval_deterministic hf₁ hf₂
  subst heq
  exact ⟨f₁, v₁, hf₁, hrel⟩

/-- Corollary 2 (`sealed_unforgeability`): external modules (`curMod ≠ owner`) cannot forge `Sealed`. -/
theorem sealed_unforgeability
    {curMod owner : ModuleId} (hne : curMod ≠ owner)
    {name : String} {inner : Ty} {Γ : TyCtx} {e : Expr} {ρ : ValEnv}
    (ht : HasType curMod 0 Γ e (.sealed owner name inner))
    (henv : EnvMatchesVis (fun m => m ≠ owner) ρ Γ) :
    False := by
  rcases relational_parametricity (vis := fun m => m ≠ owner) hne ht henv with
    ⟨_, _, v₁, v₂, _, _, hrel⟩
  cases v₁ with
  | sealedVal _ _ _ => cases v₂ with
    | sealedVal _ _ _ => exact hrel.2.2.2.2.1 rfl
    | _ => cases hrel
  | _ => cases hrel

/-- Corollary 3 (`trySeal_runtime_invariant`): derived `Expr.trySealE` unconditionally enforces `predE`. -/
theorem trySeal_runtime_invariant
    {owner : ModuleId} {name : String} {innerTy : Ty} {predE e₁ : Expr}
    {ρ : ValEnv} {v : Val} {fuel : Nat}
    (h : eval fuel ρ (.trySealE owner name innerTy predE e₁) = .ok (.inr (.sealedVal owner name v))) :
    ∃ (pEnv : ValEnv) (pBody : Expr),
      EvalTo ρ predE (.clos pEnv pBody) ∧
      EvalTo ρ e₁ v ∧
      EvalTo (v :: pEnv) pBody (.bool true) := by
  unfold Expr.trySealE Expr.someE Expr.noneE at h
  cases fuel with | zero => simp [eval] at h | succ f1 =>
  simp only [eval, EvalResult.andThen_ok_iff] at h
  rcases h with ⟨fn1, hfn1, h1⟩
  cases fn1 with
  | clos cEnv cBody =>
      rw [EvalResult.andThen_ok_iff] at h1
      rcases h1 with ⟨ev, hev, hbody⟩
      cases f1 with | zero => simp [eval] at hfn1 | succ f2 =>
      simp only [eval, EvalResult.andThen_ok_iff] at hfn1
      rcases hfn1 with ⟨fn0, hfn0, hpv⟩
      cases f2 with | zero => simp [eval] at hfn0 | succ f3 =>
      simp only [eval] at hfn0; injection hfn0 with hfn0'; subst hfn0'
      rw [EvalResult.andThen_ok_iff] at hpv
      rcases hpv with ⟨pv, hpred, hlam⟩
      simp only [eval] at hlam; injection hlam with hlam'
      injection hlam' with hcEnv hcBody; subst hcEnv; subst hcBody
      simp only [eval, EvalResult.andThen_ok_iff] at hbody
      rcases hbody with ⟨bv, hcond, hbranch⟩
      cases bv with
      | bool b =>
          cases b with
          | false =>
              cases f3 with | zero => simp [eval, EvalResult.andThen] at hbranch | succ f4 =>
              simp only [eval, EvalResult.andThen_ok_iff] at hbranch
              rcases hbranch with ⟨_, _, hcontra⟩; cases hcontra
          | true =>
              cases f3 with | zero => simp [eval, EvalResult.andThen] at hcond | succ f4 =>
              rcases hcond with ⟨pv', hpv', hcall⟩
              simp only [eval] at hpv'
              injection hpv' with hpv''; subst hpv''
              cases pv with
              | clos pEnv pBody =>
                  rw [EvalResult.andThen_ok_iff] at hcall
                  rcases hcall with ⟨ev', hev', hpb⟩
                  simp only [eval] at hev'
                  injection hev' with hev''; subst hev''
                  simp only [eval, EvalResult.andThen_ok_iff] at hbranch
                  rcases hbranch with ⟨sv, hsv, hinr⟩
                  injection hinr with hinr'; injection hinr' with hinr''; subst hinr''
                  rcases hsv with ⟨ev'', hev'', hseal⟩
                  cases f4 with | zero => simp [eval] at hev'' | succ f5 =>
                  simp only [eval] at hev''
                  injection hev'' with hev'''; subst hev'''
                  injection hseal with hseal'; injection hseal' with _ _ hveq; subst hveq
                  exact ⟨pEnv, pBody, ⟨f5 + 3, hpred⟩, ⟨f5 + 4, hev⟩, ⟨f5 + 2, hpb⟩⟩
              | _ => cases hcall
      | _ => cases hbranch
  | _ => cases h1

/-- Corollary 4 (`free_theorem_polymorphic_id`): any closed `∀ α, α → α` is the identity. -/
theorem free_theorem_polymorphic_id
    {curMod : ModuleId} {f : Expr}
    (ht : HasType curMod 0 [] f (.forallT (.arrow (.tvar 0) (.tvar 0))))
    (x : Val) :
    ∃ (cEnv : ValEnv) (cBody : Expr),
      EvalTo [] (.tapp f .unit) (.clos cEnv cBody) ∧
      EvalTo (x :: cEnv) cBody x := by
  let R : Rel := fun v₁ v₂ => v₁ = x ∧ v₂ = x
  rcases relational_parametricity (vis := fun _ => True) (Δ := emptyRelEnv) trivial ht (ρ₁ := []) (ρ₂ := []) trivial with
    ⟨f₁, _, v₁, v₂, hf₁, hf₂, hrel⟩
  have heq := eval_deterministic hf₁ hf₂; subst heq
  cases v₁ with
  | tclos tEnv tBody =>
      rcases hrel R with ⟨g₁, _, w₁, w₂, hg₁, hg₂, hw⟩
      have heqw := eval_deterministic hg₁ hg₂; subst heqw
      cases w₁ with
      | clos cEnv cBody =>
          rcases hw x x ⟨rfl, rfl⟩ with ⟨h₁, _, r₁, _, hh₁, _, hr⟩
          have hr₁ : r₁ = x := hr.1; subst hr₁
          refine ⟨cEnv, cBody, ⟨max f₁ g₁ + 1, ?_⟩, ⟨h₁, hh₁⟩⟩
          simp [eval, eval_mono (Nat.le_max_left f₁ g₁) hf₁,
                eval_mono (Nat.le_max_right f₁ g₁) hg₁, EvalResult.andThen]
      | _ => cases hw
  | _ => cases hrel

end SoundTs
