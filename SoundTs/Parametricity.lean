import SoundTs.Semantics
import SoundTs.Typing

/-!
# SoundTs.Parametricity

Pillar 1: Reynolds Relational Parametricity (binary logical relations) for Mini-TS.

From a single Fundamental Theorem (`relational_parametricity`), we derive without duplication:
1. `pure_total_soundness` — every well-typed Mini-TS pure expression terminates in finite steps
   with no runtime error and no 53-bit overflow, returning a value of its declared type.
2. `sealed_unforgeability` — an external module `curMod ≠ owner` with no `owner`-sealed values
   in its environment can NEVER forge a `Val.sealedVal owner name _`.
3. `trySeal_runtime_invariant` — runtime-checked `.trySeal` unconditionally guarantees its
   predicate holds whenever it returns `some`, requiring ZERO testing assumption `h_T`.
4. `free_theorem_polymorphic_id` — any Mini-TS function of type `∀ α, α → α` is the identity.
5. `renameTask_preserves_id_and_owner` — ANY well-typed Mini-TS implementation of
   `renameTask<Id, Owner>` is mathematically forced to preserve `id` and `ownerId` verbatim.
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
  | nil =>
      cases ys with
      | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
      | cons _ _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons x xs ih =>
      cases ys with
      | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | cons y ys =>
          constructor
          · intro hc; cases hc with | cons h1 h2 => exact .cons ((h x y).mp h1) ((ih ys).mp h2)
          · intro hc; cases hc with | cons h1 h2 => exact .cons ((h x y).mpr h1) ((ih ys).mpr h2)

/-- Binary relation on runtime values. -/
abbrev Rel := Val → Val → Prop

/-- Environment mapping de Bruijn type variable indices to binary value relations. -/
abbrev RelEnv := Nat → Rel

/-- Default relation environment (unused indices relate nothing). -/
def emptyRelEnv : RelEnv := fun _ _ _ => False

/-- Insert relation `R` at de Bruijn type index `j`, shifting indices `≥ j` up by 1. -/
def insertRel (j : Nat) (R : Rel) (Δ : RelEnv) : RelEnv :=
  fun i =>
    if i == j then R
    else if i > j then Δ (i - 1)
    else Δ i

/-- Shorthand for extending a relation environment at index 0. -/
abbrev consRel (R : Rel) (Δ : RelEnv) : RelEnv := insertRel 0 R Δ

/-- Visibility-parameterized Reynolds logical relation on values.
    `vis m` controls whether module `m`'s sealed values are inhabited in this interpretation. -/
def ValRel (vis : ModuleId → Prop) : RelEnv → Ty → Val → Val → Prop
  | Δ, .tvar i, v₁, v₂ => Δ i v₁ v₂
  | _, .unit, .unit, .unit => True
  | _, .bool, .bool b₁, .bool b₂ => b₁ = b₂
  | _, .str, .str s₁, .str s₂ => s₁ = s₂
  | _, .intRange lo hi, .int n₁, .int n₂ =>
      n₁ = n₂ ∧ lo ≤ n₁ ∧ n₁ ≤ hi ∧ isSafeInt53 n₁
  | Δ, .prod τ₁ τ₂, .pair a₁ b₁, .pair a₂ b₂ =>
      ValRel vis Δ τ₁ a₁ a₂ ∧ ValRel vis Δ τ₂ b₁ b₂
  | Δ, .sum τ₁ _, .inl a₁, .inl a₂ =>
      ValRel vis Δ τ₁ a₁ a₂
  | Δ, .sum _ τ₂, .inr b₁, .inr b₂ =>
      ValRel vis Δ τ₂ b₁ b₂
  | Δ, .list τ, .list xs₁, .list xs₂ =>
      ListRel (ValRel vis Δ τ) xs₁ xs₂
  | Δ, .sealed owner name inner, .sealedVal o₁ n₁ v₁, .sealedVal o₂ n₂ v₂ =>
      o₁ = owner ∧ o₂ = owner ∧ n₁ = name ∧ n₂ = name ∧ vis owner ∧
      ValRel vis Δ inner v₁ v₂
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

/-- Expression relation: both expressions terminate with values related at `τ`. -/
def ExprRel (vis : ModuleId → Prop) (Δ : RelEnv) (τ : Ty)
    (ρ₁ ρ₂ : ValEnv) (e₁ e₂ : Expr) : Prop :=
  ∃ (f₁ f₂ : Nat) (v₁ v₂ : Val),
    eval f₁ ρ₁ e₁ = .ok v₁ ∧
    eval f₂ ρ₂ e₂ = .ok v₂ ∧
    ValRel vis Δ τ v₁ v₂

/-- Pointwise relation between two value environments and a typing context `Γ`. -/
def EnvRel (vis : ModuleId → Prop) (Δ : RelEnv) : TyCtx → ValEnv → ValEnv → Prop
  | [], [], [] => True
  | τ :: Γ, v₁ :: ρ₁, v₂ :: ρ₂ => ValRel vis Δ τ v₁ v₂ ∧ EnvRel vis Δ Γ ρ₁ ρ₂
  | _, _, _ => False

/-- Standard unary typing relation on values, derived as the diagonal of `ValRel`. -/
def ValHasType (v : Val) (τ : Ty) : Prop :=
  ValRel (fun _ => True) emptyRelEnv τ v v

/-- Visibility-constrained unary value typing (used for `sealed_unforgeability`). -/
def ValHasTypeVis (vis : ModuleId → Prop) (v : Val) (τ : Ty) : Prop :=
  ValRel vis emptyRelEnv τ v v

/-- Standard unary environment typing relation. -/
def EnvMatches (ρ : ValEnv) (Γ : TyCtx) : Prop :=
  EnvRel (fun _ => True) emptyRelEnv Γ ρ ρ

/-- Visibility-constrained unary environment typing relation. -/
def EnvMatchesVis (vis : ModuleId → Prop) (ρ : ValEnv) (Γ : TyCtx) : Prop :=
  EnvRel vis emptyRelEnv Γ ρ ρ

/-! ### Extensionality, Shifting, and Substitution Lemmas for `ValRel` -/

theorem valRel_ext {vis : ModuleId → Prop} {Δ₁ Δ₂ : RelEnv}
    (heq : ∀ i v₁ v₂, Δ₁ i v₁ v₂ ↔ Δ₂ i v₁ v₂)
    (τ : Ty) (v₁ v₂ : Val) :
    ValRel vis Δ₁ τ v₁ v₂ ↔ ValRel vis Δ₂ τ v₁ v₂ := by
  induction τ generalizing Δ₁ Δ₂ v₁ v₂ with
  | tvar i => exact heq i v₁ v₂
  | unit => cases v₁ <;> cases v₂ <;> simp [ValRel]
  | bool => cases v₁ <;> cases v₂ <;> simp [ValRel]
  | str => cases v₁ <;> cases v₂ <;> simp [ValRel]
  | intRange lo hi => cases v₁ <;> cases v₂ <;> simp [ValRel]
  | prod a b iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [ValRel]
      · exact ⟨fun ⟨h1, h2⟩ => ⟨(iha heq _ _).mp h1, (ihb heq _ _).mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨(iha heq _ _).mpr h1, (ihb heq _ _).mpr h2⟩⟩
  | sum a b iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [ValRel]
      · exact iha heq _ _
      · exact ihb heq _ _
  | list a iha =>
      cases v₁ <;> cases v₂ <;> simp only [ValRel]
      · exact listRel_iff_of_iff (fun x y => iha heq x y) _ _
  | sealed owner name a iha =>
      cases v₁ <;> cases v₂ <;> simp only [ValRel]
      · constructor
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, (iha heq _ _).mp h6⟩
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, (iha heq _ _).mpr h6⟩
  | arrow a b iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [ValRel]
      · constructor
        · intro hf x₁ x₂ hx
          rcases hf x₁ x₂ ((iha heq _ _).mpr hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb heq _ _).mp hr⟩
        · intro hf x₁ x₂ hx
          rcases hf x₁ x₂ ((iha heq _ _).mp hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb heq _ _).mpr hr⟩
  | forallT body ih =>
      cases v₁ <;> cases v₂ <;> simp only [ValRel]
      · constructor
        · intro hf R
          have heq' : ∀ i x y, consRel R Δ₁ i x y ↔ consRel R Δ₂ i x y := by
            intro i x y
            cases i with
            | zero => simp [consRel, insertRel]
            | succ n => simp [consRel, insertRel, heq]
          rcases hf R with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ih heq' _ _).mp hr⟩
        · intro hf R
          have heq' : ∀ i x y, consRel R Δ₁ i x y ↔ consRel R Δ₂ i x y := by
            intro i x y
            cases i with
            | zero => simp [consRel, insertRel]
            | succ n => simp [consRel, insertRel, heq]
          rcases hf R with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ih heq' _ _).mpr hr⟩

private theorem insertRel_comm (cutoff : Nat) (R₁ R₂ : Rel) (Δ : RelEnv) (i : Nat) (x y : Val) :
    consRel R₂ (insertRel cutoff R₁ Δ) i x y ↔
    insertRel (cutoff + 1) R₁ (consRel R₂ Δ) i x y := by
  cases i with
  | zero => simp [consRel, insertRel]
  | succ n =>
      simp only [consRel, insertRel]
      by_cases h : n = cutoff
      · subst h
        have hgt0 : n + 1 > 0 := Nat.succ_pos n
        simp [hgt0]
      · by_cases hgt : n > cutoff
        · have h1 : (n == cutoff) = false := beq_false_of_ne h
          have h2 : (n + 1 == cutoff + 1) = false := beq_false_of_ne (by omega)
          have h3 : n + 1 > cutoff + 1 := by omega
          have h4 : (n == 0) = false := beq_false_of_ne (by omega)
          have h5 : n > 0 := by omega
          have h6 : (n + 1 == 0) = false := by simp
          have h7 : n + 1 > 0 := Nat.succ_pos n
          simp [h1, h2, hgt, h3, h4, h5, h6, h7]
        · have h1 : (n == cutoff) = false := beq_false_of_ne h
          have h2 : (n + 1 == cutoff + 1) = false := beq_false_of_ne (by omega)
          have h3 : ¬ (n + 1 > cutoff + 1) := by omega
          have h6 : (n + 1 == 0) = false := by simp
          have h7 : n + 1 > 0 := Nat.succ_pos n
          simp [h1, h2, hgt, h3, h6, h7]

/-- Semantic weakening lemma for type-variable shifting. -/
theorem valRel_shiftTy {vis : ModuleId → Prop} (Δ : RelEnv) (R : Rel) (cutoff : Nat)
    (τ : Ty) (v₁ v₂ : Val) :
    ValRel vis (insertRel cutoff R Δ) (shiftTy 1 cutoff τ) v₁ v₂ ↔ ValRel vis Δ τ v₁ v₂ := by
  induction τ generalizing Δ cutoff v₁ v₂ with
  | tvar i =>
      simp only [shiftTy]
      by_cases h : i ≥ cutoff
      · rw [if_pos h]
        simp only [ValRel, insertRel]
        have hne : (i + 1 == cutoff) = false := beq_false_of_ne (by omega)
        have hgt : i + 1 > cutoff := by omega
        simp [hne, hgt]
      · rw [if_neg h]
        simp only [ValRel, insertRel]
        have hne : (i == cutoff) = false := beq_false_of_ne (by omega)
        have hngt : ¬ (i > cutoff) := by omega
        simp [hne, hngt]
  | unit => cases v₁ <;> cases v₂ <;> simp [shiftTy, ValRel]
  | bool => cases v₁ <;> cases v₂ <;> simp [shiftTy, ValRel]
  | str => cases v₁ <;> cases v₂ <;> simp [shiftTy, ValRel]
  | intRange lo hi => cases v₁ <;> cases v₂ <;> simp [shiftTy, ValRel]
  | prod a b iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [shiftTy, ValRel]
      · exact ⟨fun ⟨h1, h2⟩ => ⟨(iha Δ cutoff _ _).mp h1, (ihb Δ cutoff _ _).mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨(iha Δ cutoff _ _).mpr h1, (ihb Δ cutoff _ _).mpr h2⟩⟩
  | sum a b iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [shiftTy, ValRel]
      · exact iha Δ cutoff _ _
      · exact ihb Δ cutoff _ _
  | list a iha =>
      cases v₁ <;> cases v₂ <;> simp only [shiftTy, ValRel]
      · exact listRel_iff_of_iff (fun x y => iha Δ cutoff x y) _ _
  | sealed owner name a iha =>
      cases v₁ <;> cases v₂ <;> simp only [shiftTy, ValRel]
      · constructor
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, (iha Δ cutoff _ _).mp h6⟩
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, (iha Δ cutoff _ _).mpr h6⟩
  | arrow a b iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [shiftTy, ValRel]
      · constructor
        · intro hf x₁ x₂ hx
          rcases hf x₁ x₂ ((iha Δ cutoff _ _).mpr hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb Δ cutoff _ _).mp hr⟩
        · intro hf x₁ x₂ hx
          rcases hf x₁ x₂ ((iha Δ cutoff _ _).mp hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb Δ cutoff _ _).mpr hr⟩
  | forallT body ih =>
      cases v₁ <;> cases v₂ <;> simp only [shiftTy, ValRel]
      · constructor
        · intro hf R₂
          rcases hf R₂ with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          have hr' := (valRel_ext (insertRel_comm cutoff R R₂ Δ) _ r₁ r₂).mp hr
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ih (consRel R₂ Δ) (cutoff + 1) _ _).mp hr'⟩
        · intro hf R₂
          rcases hf R₂ with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          have hr' := (ih (consRel R₂ Δ) (cutoff + 1) _ _).mpr hr
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (valRel_ext (insertRel_comm cutoff R R₂ Δ) _ r₁ r₂).mpr hr'⟩

/-- Semantic substitution lemma for System F type instantiation (`substTy`). -/
theorem valRel_substTy {vis : ModuleId → Prop} (Δ : RelEnv) (j : Nat) (σ τ : Ty) (v₁ v₂ : Val) :
    ValRel vis Δ (substTy j σ τ) v₁ v₂ ↔
    ValRel vis (insertRel j (ValRel vis Δ σ) Δ) τ v₁ v₂ := by
  induction τ generalizing Δ j σ v₁ v₂ with
  | tvar i =>
      simp only [substTy]
      by_cases h1 : i = j
      · subst h1; simp [ValRel, insertRel]
      · have hne : (i == j) = false := beq_false_of_ne h1
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : i > j
        · rw [if_pos h2]; simp [ValRel, insertRel, hne, h2]
        · rw [if_neg h2]; simp [ValRel, insertRel, hne, h2]
  | unit => cases v₁ <;> cases v₂ <;> simp [substTy, ValRel]
  | bool => cases v₁ <;> cases v₂ <;> simp [substTy, ValRel]
  | str => cases v₁ <;> cases v₂ <;> simp [substTy, ValRel]
  | intRange lo hi => cases v₁ <;> cases v₂ <;> simp [substTy, ValRel]
  | prod a b iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [substTy, ValRel]
      · exact ⟨fun ⟨h1, h2⟩ => ⟨(iha Δ j σ _ _).mp h1, (ihb Δ j σ _ _).mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨(iha Δ j σ _ _).mpr h1, (ihb Δ j σ _ _).mpr h2⟩⟩
  | sum a b iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [substTy, ValRel]
      · exact iha Δ j σ _ _
      · exact ihb Δ j σ _ _
  | list a iha =>
      cases v₁ <;> cases v₂ <;> simp only [substTy, ValRel]
      · exact listRel_iff_of_iff (fun x y => iha Δ j σ x y) _ _
  | sealed owner name a iha =>
      cases v₁ <;> cases v₂ <;> simp only [substTy, ValRel]
      · constructor
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, (iha Δ j σ _ _).mp h6⟩
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, (iha Δ j σ _ _).mpr h6⟩
  | arrow a b iha ihb =>
      cases v₁ <;> cases v₂ <;> simp only [substTy, ValRel]
      · constructor
        · intro hf x₁ x₂ hx
          rcases hf x₁ x₂ ((iha Δ j σ _ _).mpr hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb Δ j σ _ _).mp hr⟩
        · intro hf x₁ x₂ hx
          rcases hf x₁ x₂ ((iha Δ j σ _ _).mp hx) with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ihb Δ j σ _ _).mpr hr⟩
  | forallT body ih =>
      cases v₁ <;> cases v₂ <;> simp only [substTy, ValRel]
      · have hcomm : ∀ (R : Rel) i x y,
            insertRel (j + 1) (ValRel vis (consRel R Δ) (shiftTy 1 0 σ)) (consRel R Δ) i x y ↔
            consRel R (insertRel j (ValRel vis Δ σ) Δ) i x y := by
          intro R i x y
          have hsh : ∀ a b, ValRel vis (consRel R Δ) (shiftTy 1 0 σ) a b ↔ ValRel vis Δ σ a b :=
            fun a b => valRel_shiftTy Δ R 0 σ a b
          have h1 : insertRel (j + 1) (ValRel vis (consRel R Δ) (shiftTy 1 0 σ)) (consRel R Δ) i x y ↔
                    insertRel (j + 1) (ValRel vis Δ σ) (consRel R Δ) i x y := by
            simp only [insertRel]
            by_cases hi : i = j + 1
            · subst hi; simp [hsh]
            · have hne : (i == j + 1) = false := beq_false_of_ne hi
              simp [hne]
          exact Iff.trans h1 (insertRel_comm j (ValRel vis Δ σ) R Δ i x y).symm
        constructor
        · intro hf R
          rcases hf R with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          have hr' := (ih (consRel R Δ) (j + 1) (shiftTy 1 0 σ) _ _).mp hr
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (valRel_ext (hcomm R) body r₁ r₂).mp hr'⟩
        · intro hf R
          rcases hf R with ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, hr⟩
          have hr' := (valRel_ext (hcomm R) body r₁ r₂).mpr hr
          exact ⟨f₁, f₂, r₁, r₂, hf₁, hf₂, (ih (consRel R Δ) (j + 1) (shiftTy 1 0 σ) _ _).mpr hr'⟩

private theorem envRel_lookup {vis : ModuleId → Prop} {Δ : RelEnv} {Γ : TyCtx}
    {ρ₁ ρ₂ : ValEnv} {idx : Nat} {τ : Ty}
    (henv : EnvRel vis Δ Γ ρ₁ ρ₂) (hget : Γ[idx]? = some τ) :
    ∃ v₁ v₂, ρ₁[idx]? = some v₁ ∧ ρ₂[idx]? = some v₂ ∧ ValRel vis Δ τ v₁ v₂ := by
  induction Γ generalizing ρ₁ ρ₂ idx with
  | nil => simp at hget
  | cons τ₀ Γ ih =>
      cases ρ₁ with
      | nil => cases henv
      | cons v₁ ρ₁ =>
          cases ρ₂ with
          | nil => cases henv
          | cons v₂ ρ₂ =>
              cases idx with
              | zero =>
                  simp at hget
                  subst hget
                  exact ⟨v₁, v₂, rfl, rfl, henv.1⟩
              | succ n =>
                  have hget' : Γ[n]? = some τ := by simpa using hget
                  rcases ih henv.2 hget' with ⟨u₁, u₂, hu₁, hu₂, hrel⟩
                  exact ⟨u₁, u₂, by simpa using hu₁, by simpa using hu₂, hrel⟩

private theorem envRel_shiftCtx {vis : ModuleId → Prop} {Δ : RelEnv} {R : Rel}
    {Γ : TyCtx} {ρ₁ ρ₂ : ValEnv} (henv : EnvRel vis Δ Γ ρ₁ ρ₂) :
    EnvRel vis (consRel R Δ) (shiftCtx Γ) ρ₁ ρ₂ := by
  induction Γ generalizing ρ₁ ρ₂ with
  | nil =>
      cases ρ₁ with
      | nil =>
          cases ρ₂ with
          | nil => trivial
          | cons _ _ => cases henv
      | cons _ _ => cases henv
  | cons τ Γ ih =>
      cases ρ₁ with
      | nil => cases henv
      | cons v₁ ρ₁ =>
          cases ρ₂ with
          | nil => cases henv
          | cons v₂ ρ₂ =>
              exact ⟨(valRel_shiftTy Δ R 0 τ v₁ v₂).mpr henv.1, ih henv.2⟩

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
  | nil =>
      exact ⟨0, 0, [], [], rfl, rfl, .nil⟩
  | cons hxy _ ih =>
      rcases hfn _ _ hxy with ⟨fa₁, fa₂, y₁, y₂, hfa₁, hfa₂, hy⟩
      rcases ih with ⟨fb₁, fb₂, ys₁, ys₂, hfb₁, hfb₂, hys⟩
      have ha₁ := eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁
      have ha₂ := eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂
      have hb₁ := evalListMap_mono (fun _ _ _ h => eval_mono (Nat.le_max_right fa₁ fb₁) h) hfb₁
      have hb₂ := evalListMap_mono (fun _ _ _ h => eval_mono (Nat.le_max_right fa₂ fb₂) h) hfb₂
      refine ⟨max fa₁ fb₁, max fa₂ fb₂, y₁ :: ys₁, y₂ :: ys₂, ?_, ?_, .cons hy hys⟩
      · simp [evalListMap, ha₁, hb₁, EvalResult.andThen]
      · simp [evalListMap, ha₂, hb₂, EvalResult.andThen]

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
  | nil =>
      intro acc₁ acc₂ hacc
      exact ⟨0, 0, acc₁, acc₂, rfl, rfl, hacc⟩
  | cons hxy _ ih =>
      intro acc₁ acc₂ hacc
      rcases hstep acc₁ acc₂ hacc with ⟨fa₁, fa₂, fn₁, fn₂, hfa₁, hfa₂, hfn⟩
      cases fn₁ with
      | clos sEnv₁ sBody₁ =>
          cases fn₂ with
          | clos sEnv₂ sBody₂ =>
              rcases hfn _ _ hxy with ⟨fb₁, fb₂, acc₁', acc₂', hfb₁, hfb₂, hacc'⟩
              rcases ih hacc' with ⟨fc₁, fc₂, r₁, r₂, hfc₁, hfc₂, hr⟩
              have ha₁ := eval_mono (Nat.le_max_left fa₁ (max fb₁ fc₁)) hfa₁
              have ha₂ := eval_mono (Nat.le_max_left fa₂ (max fb₂ fc₂)) hfa₂
              have hb₁ := eval_mono (Nat.le_trans (Nat.le_max_left fb₁ fc₁) (Nat.le_max_right fa₁ _)) hfb₁
              have hb₂ := eval_mono (Nat.le_trans (Nat.le_max_left fb₂ fc₂) (Nat.le_max_right fa₂ _)) hfb₂
              have hc₁ := evalListFoldl_mono
                (fun _ _ _ h => eval_mono (Nat.le_trans (Nat.le_max_right fb₁ fc₁) (Nat.le_max_right fa₁ _)) h) hfc₁
              have hc₂ := evalListFoldl_mono
                (fun _ _ _ h => eval_mono (Nat.le_trans (Nat.le_max_right fb₂ fc₂) (Nat.le_max_right fa₂ _)) h) hfc₂
              refine ⟨max fa₁ (max fb₁ fc₁), max fa₂ (max fb₂ fc₂), r₁, r₂, ?_, ?_, hr⟩
              · simp [evalListFoldl, ha₁, hb₁, hc₁, EvalResult.andThen]
              · simp [evalListFoldl, ha₂, hb₂, hc₂, EvalResult.andThen]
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
  | zero =>
      intro acc₁ acc₂ hacc
      exact ⟨0, 0, acc₁, acc₂, rfl, rfl, hacc⟩
  | succ k ih =>
      intro acc₁ acc₂ hacc
      rcases hstep acc₁ acc₂ hacc with ⟨fa₁, fa₂, acc₁', acc₂', hfa₁, hfa₂, hacc'⟩
      rcases ih hacc' with ⟨fb₁, fb₂, r₁, r₂, hfb₁, hfb₂, hr⟩
      have ha₁ := eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁
      have ha₂ := eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂
      have hb₁ := evalRepeat_mono (fun _ _ _ h => eval_mono (Nat.le_max_right fa₁ fb₁) h) hfb₁
      have hb₂ := evalRepeat_mono (fun _ _ _ h => eval_mono (Nat.le_max_right fa₂ fb₂) h) hfb₂
      refine ⟨max fa₁ fb₁, max fa₂ fb₂, r₁, r₂, ?_, ?_, hr⟩
      · simp [evalRepeat, ha₁, hb₁, EvalResult.andThen]
      · simp [evalRepeat, ha₂, hb₂, EvalResult.andThen]

/-! ### Pillar 1: Fundamental Theorem of Relational Parametricity -/

/-- Pillar 1 (Fundamental Theorem of Relational Parametricity):
    Every well-typed Mini-TS expression in module `curMod` preserves ANY binary relation `Δ`
    and any module visibility predicate `vis` holding on `curMod`. -/
theorem relational_parametricity
    {curMod : ModuleId} {vis : ModuleId → Prop} (hvis : vis curMod)
    {k : Nat} {Δ : RelEnv} {Γ : TyCtx} {e : Expr} {τ : Ty} {ρ₁ ρ₂ : ValEnv}
    (ht : HasType curMod k Γ e τ)
    (henv : EnvRel vis Δ Γ ρ₁ ρ₂) :
    ExprRel vis Δ τ ρ₁ ρ₂ e e := by
  induction ht generalizing Δ ρ₁ ρ₂ with
  | var hget =>
      rcases envRel_lookup henv hget with ⟨v₁, v₂, hv₁, hv₂, hrel⟩
      exact ⟨1, 1, v₁, v₂, by simp [eval, hv₁], by simp [eval, hv₂], hrel⟩
  | unitLit =>
      exact ⟨1, 1, .unit, .unit, rfl, rfl, trivial⟩
  | @boolLit _ _ b =>
      exact ⟨1, 1, .bool b, .bool b, rfl, rfl, rfl⟩
  | @strLit _ _ s =>
      exact ⟨1, 1, .str s, .str s, rfl, rfl, rfl⟩
  | intLit hsafe =>
      have hb : isSafeInt53Bool _ = true := (isSafeInt53Bool_iff _).mpr hsafe
      exact ⟨1, 1, .int _, .int _, by simp [eval, checkInt53, hb], by simp [eval, checkInt53, hb],
             ⟨rfl, Int.le_refl _, Int.le_refl _, hsafe⟩⟩
  | intAdd _ _ hadd ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | int a₁ =>
        cases v₂ with
        | int a₂ =>
          cases w₁ with
          | int b₁ =>
            cases w₂ with
            | int b₂ =>
              rcases hv with ⟨rfl, ha1, ha2, _⟩
              rcases hw with ⟨rfl, hb1, hb2, _⟩
              simp only [Interval.add53] at hadd
              split at hadd
              · rename_i hval
                injection hadd with hiv
                subst hiv
                have hvalid : (Interval.add ⟨_, _⟩ ⟨_, _⟩).isValid53 :=
                  (Interval.isValid53Bool_iff _).mp hval
                have hcont : (Interval.add ⟨_, _⟩ ⟨_, _⟩).contains (a₁ + b₁) :=
                  Interval.add_contains ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
                have hsafe : isSafeInt53 (a₁ + b₁) := Interval.contains_safe53 hvalid hcont
                have hsb : isSafeInt53Bool (a₁ + b₁) = true := (isSafeInt53Bool_iff _).mpr hsafe
                have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
                have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
                have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
                have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
                refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .int (a₁ + b₁), .int (a₁ + b₁), ?_, ?_,
                        ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
                · simp [eval, hm1a, hm1b, EvalResult.andThen, checkInt53, hsb]
                · simp [eval, hm2a, hm2b, EvalResult.andThen, checkInt53, hsb]
              · cases hadd
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | intSub _ _ hsub ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | int a₁ =>
        cases v₂ with
        | int a₂ =>
          cases w₁ with
          | int b₁ =>
            cases w₂ with
            | int b₂ =>
              rcases hv with ⟨rfl, ha1, ha2, _⟩
              rcases hw with ⟨rfl, hb1, hb2, _⟩
              simp only [Interval.sub53] at hsub
              split at hsub
              · rename_i hval
                injection hsub with hiv
                subst hiv
                have hvalid : (Interval.subOp ⟨_, _⟩ ⟨_, _⟩).isValid53 :=
                  (Interval.isValid53Bool_iff _).mp hval
                have hcont : (Interval.subOp ⟨_, _⟩ ⟨_, _⟩).contains (a₁ - b₁) :=
                  Interval.subOp_contains ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
                have hsafe := Interval.contains_safe53 hvalid hcont
                have hsb := (isSafeInt53Bool_iff _).mpr hsafe
                have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
                have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
                have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
                have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
                refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .int (a₁ - b₁), .int (a₁ - b₁), ?_, ?_,
                        ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
                · simp [eval, hm1a, hm1b, EvalResult.andThen, checkInt53, hsb]
                · simp [eval, hm2a, hm2b, EvalResult.andThen, checkInt53, hsb]
              · cases hsub
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | intMul _ _ hmul ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | int a₁ =>
        cases v₂ with
        | int a₂ =>
          cases w₁ with
          | int b₁ =>
            cases w₂ with
            | int b₂ =>
              rcases hv with ⟨rfl, ha1, ha2, _⟩
              rcases hw with ⟨rfl, hb1, hb2, _⟩
              simp only [Interval.mul53] at hmul
              split at hmul
              · rename_i hval
                injection hmul with hiv
                subst hiv
                have hvalid : (Interval.mul ⟨_, _⟩ ⟨_, _⟩).isValid53 :=
                  (Interval.isValid53Bool_iff _).mp hval
                have hcont : (Interval.mul ⟨_, _⟩ ⟨_, _⟩).contains (a₁ * b₁) :=
                  Interval.mul_contains ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
                have hsafe := Interval.contains_safe53 hvalid hcont
                have hsb := (isSafeInt53Bool_iff _).mpr hsafe
                have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
                have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
                have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
                have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
                refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .int (a₁ * b₁), .int (a₁ * b₁), ?_, ?_,
                        ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
                · simp [eval, hm1a, hm1b, EvalResult.andThen, checkInt53, hsb]
                · simp [eval, hm2a, hm2b, EvalResult.andThen, checkInt53, hsb]
              · cases hmul
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | intNeg _ hneg ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | int a₁ =>
        cases v₂ with
        | int a₂ =>
          rcases hv with ⟨rfl, ha1, ha2, _⟩
          simp only [Interval.neg53] at hneg
          split at hneg
          · rename_i hval
            injection hneg with hiv
            subst hiv
            have hvalid : (Interval.neg ⟨_, _⟩).isValid53 :=
              (Interval.isValid53Bool_iff _).mp hval
            have hcont : (Interval.neg ⟨_, _⟩).contains (-a₁) :=
              Interval.neg_contains ⟨ha1, ha2⟩
            have hsafe := Interval.contains_safe53 hvalid hcont
            have hsb := (isSafeInt53Bool_iff _).mpr hsafe
            exact ⟨f₁ + 1, f₂ + 1, .int (-a₁), .int (-a₁),
                   by simp [eval, hf₁, EvalResult.andThen, checkInt53, hsb],
                   by simp [eval, hf₂, EvalResult.andThen, checkInt53, hsb],
                   ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
          · cases hneg
        | _ => cases hv
      | _ => cases hv
  | intSeal _ hval hsub ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | int a₁ =>
        cases v₂ with
        | int a₂ =>
          rcases hv with ⟨rfl, ha1, ha2, _⟩
          have hcont : Interval.contains ⟨_, _⟩ a₁ := Interval.sub_contains hsub ⟨ha1, ha2⟩
          have hsafe := Interval.contains_safe53 hval hcont
          have hsb := (isSafeInt53Bool_iff _).mpr hsafe
          exact ⟨f₁ + 1, f₂ + 1, .int a₁, .int a₁,
                 by simp [eval, hf₁, EvalResult.andThen, hcont.1, hcont.2, hsb],
                 by simp [eval, hf₂, EvalResult.andThen, hcont.1, hcont.2, hsb],
                 ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
        | _ => cases hv
      | _ => cases hv
  | @intTrySeal _ _ _ _ _ lo hi _ hval ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | int a₁ =>
        cases v₂ with
        | int a₂ =>
          rcases hv with ⟨rfl, _, _, hsafe⟩
          have hsb := (isSafeInt53Bool_iff _).mpr hsafe
          by_cases hbound : lo ≤ a₁ ∧ a₁ ≤ hi
          · exact ⟨f₁ + 1, f₂ + 1, .inr (.int a₁), .inr (.int a₁),
                   by simp [eval, hf₁, EvalResult.andThen, hbound, hsb],
                   by simp [eval, hf₂, EvalResult.andThen, hbound, hsb],
                   ⟨rfl, hbound.1, hbound.2, hsafe⟩⟩
          · exact ⟨f₁ + 1, f₂ + 1, .inl .unit, .inl .unit,
                   by simp [eval, hf₁, EvalResult.andThen, hbound],
                   by simp [eval, hf₂, EvalResult.andThen, hbound],
                   trivial⟩
        | _ => cases hv
      | _ => cases hv
  | intLt _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | int a₁ =>
        cases v₂ with
        | int a₂ =>
          cases w₁ with
          | int b₁ =>
            cases w₂ with
            | int b₂ =>
              rcases hv with ⟨rfl, _, _, _⟩
              rcases hw with ⟨rfl, _, _, _⟩
              have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
              have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
              have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
              have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
              refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1,
                      .bool (decide (a₁ < b₁)), .bool (decide (a₁ < b₁)), ?_, ?_, rfl⟩
              · simp [eval, hm1a, hm1b, EvalResult.andThen]
              · simp [eval, hm2a, hm2b, EvalResult.andThen]
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | intLe _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | int a₁ =>
        cases v₂ with
        | int a₂ =>
          cases w₁ with
          | int b₁ =>
            cases w₂ with
            | int b₂ =>
              rcases hv with ⟨rfl, _, _, _⟩
              rcases hw with ⟨rfl, _, _, _⟩
              have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
              have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
              have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
              have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
              refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1,
                      .bool (decide (a₁ ≤ b₁)), .bool (decide (a₁ ≤ b₁)), ?_, ?_, rfl⟩
              · simp [eval, hm1a, hm1b, EvalResult.andThen]
              · simp [eval, hm2a, hm2b, EvalResult.andThen]
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | intEq _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | int a₁ =>
        cases v₂ with
        | int a₂ =>
          cases w₁ with
          | int b₁ =>
            cases w₂ with
            | int b₂ =>
              rcases hv with ⟨rfl, _, _, _⟩
              rcases hw with ⟨rfl, _, _, _⟩
              have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
              have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
              have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
              have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
              refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1,
                      .bool (decide (a₁ = b₁)), .bool (decide (a₁ = b₁)), ?_, ?_, rfl⟩
              · simp [eval, hm1a, hm1b, EvalResult.andThen]
              · simp [eval, hm2a, hm2b, EvalResult.andThen]
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | bNot _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | bool b₁ =>
        cases v₂ with
        | bool b₂ =>
          cases hv
          exact ⟨f₁ + 1, f₂ + 1, .bool (!b₁), .bool (!b₁),
                 by simp [eval, hf₁, EvalResult.andThen],
                 by simp [eval, hf₂, EvalResult.andThen], rfl⟩
        | _ => cases hv
      | _ => cases hv
  | bAnd _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | bool b₁ =>
        cases v₂ with
        | bool b₂ =>
          cases w₁ with
          | bool c₁ =>
            cases w₂ with
            | bool c₂ =>
              cases hv; cases hw
              have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
              have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
              have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
              have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
              refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .bool (b₁ && c₁), .bool (b₁ && c₁), ?_, ?_, rfl⟩
              · simp [eval, hm1a, hm1b, EvalResult.andThen]
              · simp [eval, hm2a, hm2b, EvalResult.andThen]
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | bOr _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases v₁ with
      | bool b₁ =>
        cases v₂ with
        | bool b₂ =>
          cases w₁ with
          | bool c₁ =>
            cases w₂ with
            | bool c₂ =>
              cases hv; cases hw
              have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
              have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
              have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
              have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
              refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .bool (b₁ || c₁), .bool (b₁ || c₁), ?_, ?_, rfl⟩
              · simp [eval, hm1a, hm1b, EvalResult.andThen]
              · simp [eval, hm2a, hm2b, EvalResult.andThen]
            | _ => cases hw
          | _ => cases hw
        | _ => cases hv
      | _ => cases hv
  | ite _ _ _ ihc iht ihf =>
      rcases ihc henv with ⟨fc₁, fc₂, vc₁, vc₂, hfc₁, hfc₂, hvc⟩
      cases vc₁ with
      | bool b₁ =>
        cases vc₂ with
        | bool b₂ =>
          cases hvc
          cases b₁ with
          | true =>
              rcases iht henv with ⟨ft₁, ft₂, r₁, r₂, hft₁, hft₂, hr⟩
              have hm1a := eval_mono (Nat.le_max_left fc₁ ft₁) hfc₁
              have hm1b := eval_mono (Nat.le_max_right fc₁ ft₁) hft₁
              have hm2a := eval_mono (Nat.le_max_left fc₂ ft₂) hfc₂
              have hm2b := eval_mono (Nat.le_max_right fc₂ ft₂) hft₂
              refine ⟨max fc₁ ft₁ + 1, max fc₂ ft₂ + 1, r₁, r₂, ?_, ?_, hr⟩
              · simp [eval, hm1a, hm1b, EvalResult.andThen]
              · simp [eval, hm2a, hm2b, EvalResult.andThen]
          | false =>
              rcases ihf henv with ⟨ff₁, ff₂, r₁, r₂, hff₁, hff₂, hr⟩
              have hm1a := eval_mono (Nat.le_max_left fc₁ ff₁) hfc₁
              have hm1b := eval_mono (Nat.le_max_right fc₁ ff₁) hff₁
              have hm2a := eval_mono (Nat.le_max_left fc₂ ff₂) hfc₂
              have hm2b := eval_mono (Nat.le_max_right fc₂ ff₂) hff₂
              refine ⟨max fc₁ ff₁ + 1, max fc₂ ff₂ + 1, r₁, r₂, ?_, ?_, hr⟩
              · simp [eval, hm1a, hm1b, EvalResult.andThen]
              · simp [eval, hm2a, hm2b, EvalResult.andThen]
        | _ => cases hvc
      | _ => cases hvc
  | letE _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      have henv' : EnvRel vis Δ (_ :: _) (v₁ :: ρ₁) (v₂ :: ρ₂) := ⟨hv, henv⟩
      rcases ih₂ henv' with ⟨g₁, g₂, r₁, r₂, hg₁, hg₂, hr⟩
      have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
      have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
      have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
      have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
      refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, r₁, r₂, ?_, ?_, hr⟩
      · simp [eval, hm1a, hm1b, EvalResult.andThen]
      · simp [eval, hm2a, hm2b, EvalResult.andThen]
  | pair _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
      have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
      have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
      have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
      refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .pair v₁ w₁, .pair v₂ w₂, ?_, ?_, ⟨hv, hw⟩⟩
      · simp [eval, hm1a, hm1b, EvalResult.andThen]
      · simp [eval, hm2a, hm2b, EvalResult.andThen]
  | fst _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | pair a₁ b₁ =>
        cases v₂ with
        | pair a₂ b₂ =>
          exact ⟨f₁ + 1, f₂ + 1, a₁, a₂,
                 by simp [eval, hf₁, EvalResult.andThen],
                 by simp [eval, hf₂, EvalResult.andThen], hv.1⟩
        | _ => cases hv
      | _ => cases hv
  | snd _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | pair a₁ b₁ =>
        cases v₂ with
        | pair a₂ b₂ =>
          exact ⟨f₁ + 1, f₂ + 1, b₁, b₂,
                 by simp [eval, hf₁, EvalResult.andThen],
                 by simp [eval, hf₂, EvalResult.andThen], hv.2⟩
        | _ => cases hv
      | _ => cases hv
  | inl _ _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      exact ⟨f₁ + 1, f₂ + 1, .inl v₁, .inl v₂,
             by simp [eval, hf₁, EvalResult.andThen],
             by simp [eval, hf₂, EvalResult.andThen], hv⟩
  | inr _ _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      exact ⟨f₁ + 1, f₂ + 1, .inr v₁, .inr v₂,
             by simp [eval, hf₁, EvalResult.andThen],
             by simp [eval, hf₂, EvalResult.andThen], hv⟩
  | caseSum _ _ _ ihs ihl ihr =>
      rcases ihs henv with ⟨fs₁, fs₂, vs₁, vs₂, hfs₁, hfs₂, hvs⟩
      cases vs₁ with
      | inl a₁ =>
        cases vs₂ with
        | inl a₂ =>
          have henv' : EnvRel vis Δ (_ :: _) (a₁ :: ρ₁) (a₂ :: ρ₂) := ⟨hvs, henv⟩
          rcases ihl henv' with ⟨fl₁, fl₂, r₁, r₂, hfl₁, hfl₂, hr⟩
          have hm1a := eval_mono (Nat.le_max_left fs₁ fl₁) hfs₁
          have hm1b := eval_mono (Nat.le_max_right fs₁ fl₁) hfl₁
          have hm2a := eval_mono (Nat.le_max_left fs₂ fl₂) hfs₂
          have hm2b := eval_mono (Nat.le_max_right fs₂ fl₂) hfl₂
          refine ⟨max fs₁ fl₁ + 1, max fs₂ fl₂ + 1, r₁, r₂, ?_, ?_, hr⟩
          · simp [eval, hm1a, hm1b, EvalResult.andThen]
          · simp [eval, hm2a, hm2b, EvalResult.andThen]
        | _ => cases hvs
      | inr b₁ =>
        cases vs₂ with
        | inr b₂ =>
          have henv' : EnvRel vis Δ (_ :: _) (b₁ :: ρ₁) (b₂ :: ρ₂) := ⟨hvs, henv⟩
          rcases ihr henv' with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
          have hm1a := eval_mono (Nat.le_max_left fs₁ fr₁) hfs₁
          have hm1b := eval_mono (Nat.le_max_right fs₁ fr₁) hfr₁
          have hm2a := eval_mono (Nat.le_max_left fs₂ fr₂) hfs₂
          have hm2b := eval_mono (Nat.le_max_right fs₂ fr₂) hfr₂
          refine ⟨max fs₁ fr₁ + 1, max fs₂ fr₂ + 1, r₁, r₂, ?_, ?_, hr⟩
          · simp [eval, hm1a, hm1b, EvalResult.andThen]
          · simp [eval, hm2a, hm2b, EvalResult.andThen]
        | _ => cases hvs
      | _ => cases hvs
  | listNil _ =>
      exact ⟨1, 1, .list [], .list [], rfl, rfl, .nil⟩
  | listCons _ _ ih₁ ih₂ =>
      rcases ih₁ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      rcases ih₂ henv with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      cases w₁ with
      | list xs₁ =>
        cases w₂ with
        | list xs₂ =>
          have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
          have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
          have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
          have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
          refine ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .list (v₁ :: xs₁), .list (v₂ :: xs₂), ?_, ?_, .cons hv hw⟩
          · simp [eval, hm1a, hm1b, EvalResult.andThen]
          · simp [eval, hm2a, hm2b, EvalResult.andThen]
        | _ => cases hw
      | _ => cases hw
  | isEmpty _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | list xs₁ =>
        cases v₂ with
        | list xs₂ =>
          have hemp : xs₁.isEmpty = xs₂.isEmpty := by
            cases hv <;> rfl
          exact ⟨f₁ + 1, f₂ + 1, .bool xs₁.isEmpty, .bool xs₂.isEmpty,
                 by simp [eval, hf₁, EvalResult.andThen],
                 by simp [eval, hf₂, EvalResult.andThen], hemp⟩
        | _ => cases hv
      | _ => cases hv
  | listMap _ _ ihf ihx =>
      rcases ihf henv with ⟨ff₁, ff₂, vf₁, vf₂, hff₁, hff₂, hvf⟩
      rcases ihx henv with ⟨fx₁, fx₂, vx₁, vx₂, hfx₁, hfx₂, hvx⟩
      cases vf₁ with
      | clos cEnv₁ cBody₁ =>
        cases vf₂ with
        | clos cEnv₂ cBody₂ =>
          cases vx₁ with
          | list xs₁ =>
            cases vx₂ with
            | list xs₂ =>
              rcases evalListMap_rel hvf hvx with ⟨fm₁, fm₂, ys₁, ys₂, hfm₁, hfm₂, hys⟩
              have hm1f := eval_mono (Nat.le_max_left ff₁ (max fx₁ fm₁)) hff₁
              have hm1x := eval_mono (Nat.le_trans (Nat.le_max_left fx₁ fm₁) (Nat.le_max_right ff₁ _)) hfx₁
              have hm1m := evalListMap_mono (fun _ _ _ h =>
                eval_mono (Nat.le_trans (Nat.le_max_right fx₁ fm₁) (Nat.le_max_right ff₁ _)) h) hfm₁
              have hm2f := eval_mono (Nat.le_max_left ff₂ (max fx₂ fm₂)) hff₂
              have hm2x := eval_mono (Nat.le_trans (Nat.le_max_left fx₂ fm₂) (Nat.le_max_right ff₂ _)) hfx₂
              have hm2m := evalListMap_mono (fun _ _ _ h =>
                eval_mono (Nat.le_trans (Nat.le_max_right fx₂ fm₂) (Nat.le_max_right ff₂ _)) h) hfm₂
              refine ⟨max ff₁ (max fx₁ fm₁) + 1, max ff₂ (max fx₂ fm₂) + 1, .list ys₁, .list ys₂, ?_, ?_, hys⟩
              · simp [eval, hm1f, hm1x, hm1m, EvalResult.andThen]
              · simp [eval, hm2f, hm2x, hm2m, EvalResult.andThen]
            | _ => cases hvx
          | _ => cases hvx
        | _ => cases hvf
      | _ => cases hvf
  | listFoldl _ _ _ ihs ihi ihx =>
      rcases ihs henv with ⟨fs₁, fs₂, vs₁, vs₂, hfs₁, hfs₂, hvs⟩
      rcases ihi henv with ⟨fi₁, fi₂, vi₁, vi₂, hfi₁, hfi₂, hvi⟩
      rcases ihx henv with ⟨fx₁, fx₂, vx₁, vx₂, hfx₁, hfx₂, hvx⟩
      cases vs₁ with
      | clos cEnv₁ cBody₁ =>
        cases vs₂ with
        | clos cEnv₂ cBody₂ =>
          cases vx₁ with
          | list xs₁ =>
            cases vx₂ with
            | list xs₂ =>
              rcases evalListFoldl_rel hvs hvx hvi with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
              let m₁ := max (max fs₁ fi₁) (max fx₁ fr₁)
              let m₂ := max (max fs₂ fi₂) (max fx₂ fr₂)
              have hm1s : eval m₁ ρ₁ _ = .ok (.clos cEnv₁ cBody₁) := eval_mono (by omega) hfs₁
              have hm1i : eval m₁ ρ₁ _ = .ok vi₁ := eval_mono (by omega) hfi₁
              have hm1x : eval m₁ ρ₁ _ = .ok (.list xs₁) := eval_mono (by omega) hfx₁
              have hm1r : evalListFoldl (eval m₁) cEnv₁ cBody₁ vi₁ xs₁ = .ok r₁ :=
                evalListFoldl_mono (fun _ _ _ h => eval_mono (by omega) h) hfr₁
              have hm2s : eval m₂ ρ₂ _ = .ok (.clos cEnv₂ cBody₂) := eval_mono (by omega) hfs₂
              have hm2i : eval m₂ ρ₂ _ = .ok vi₂ := eval_mono (by omega) hfi₂
              have hm2x : eval m₂ ρ₂ _ = .ok (.list xs₂) := eval_mono (by omega) hfx₂
              have hm2r : evalListFoldl (eval m₂) cEnv₂ cBody₂ vi₂ xs₂ = .ok r₂ :=
                evalListFoldl_mono (fun _ _ _ h => eval_mono (by omega) h) hfr₂
              refine ⟨m₁ + 1, m₂ + 1, r₁, r₂, ?_, ?_, hr⟩
              · simp [eval, hm1s, hm1i, hm1x, hm1r, EvalResult.andThen]
              · simp [eval, hm2s, hm2i, hm2x, hm2r, EvalResult.andThen]
            | _ => cases hvx
          | _ => cases hvx
        | _ => cases hvs
      | _ => cases hvs
  | repeatN _ hlo _ _ ihn ihi ihs =>
      rcases ihn henv with ⟨fn₁, fn₂, vn₁, vn₂, hfn₁, hfn₂, hvn⟩
      rcases ihi henv with ⟨fi₁, fi₂, vi₁, vi₂, hfi₁, hfi₂, hvi⟩
      rcases ihs henv with ⟨fs₁, fs₂, vs₁, vs₂, hfs₁, hfs₂, hvs⟩
      cases vn₁ with
      | int n₁ =>
        cases vn₂ with
        | int n₂ =>
          rcases hvn with ⟨rfl, hnlo, _, _⟩
          have hnn : 0 ≤ n₁ := Int.le_trans hlo hnlo
          cases vs₁ with
          | clos cEnv₁ cBody₁ =>
            cases vs₂ with
            | clos cEnv₂ cBody₂ =>
              rcases evalRepeat_rel hvs n₁.toNat hvi with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
              let m₁ := max (max fn₁ fi₁) (max fs₁ fr₁)
              let m₂ := max (max fn₂ fi₂) (max fs₂ fr₂)
              have hm1n : eval m₁ ρ₁ _ = .ok (.int n₁) := eval_mono (by omega) hfn₁
              have hm1i : eval m₁ ρ₁ _ = .ok vi₁ := eval_mono (by omega) hfi₁
              have hm1s : eval m₁ ρ₁ _ = .ok (.clos cEnv₁ cBody₁) := eval_mono (by omega) hfs₁
              have hm1r : evalRepeat (eval m₁) cEnv₁ cBody₁ n₁.toNat vi₁ = .ok r₁ :=
                evalRepeat_mono (fun _ _ _ h => eval_mono (by omega) h) hfr₁
              have hm2n : eval m₂ ρ₂ _ = .ok (.int n₁) := eval_mono (by omega) hfn₂
              have hm2i : eval m₂ ρ₂ _ = .ok vi₂ := eval_mono (by omega) hfi₂
              have hm2s : eval m₂ ρ₂ _ = .ok (.clos cEnv₂ cBody₂) := eval_mono (by omega) hfs₂
              have hm2r : evalRepeat (eval m₂) cEnv₂ cBody₂ n₁.toNat vi₂ = .ok r₂ :=
                evalRepeat_mono (fun _ _ _ h => eval_mono (by omega) h) hfr₂
              refine ⟨m₁ + 1, m₂ + 1, r₁, r₂, ?_, ?_, hr⟩
              · simp [eval, hnn, hm1n, hm1i, hm1s, hm1r, EvalResult.andThen]
              · simp [eval, hnn, hm2n, hm2i, hm2s, hm2r, EvalResult.andThen]
            | _ => cases hvs
          | _ => cases hvs
        | _ => cases hvn
      | _ => cases hvn
  | @sealE _ _ owner _ _ _ hown _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      have hvis' : vis owner := hown ▸ hvis
      exact ⟨f₁ + 1, f₂ + 1, .sealedVal owner _ v₁, .sealedVal owner _ v₂,
             by simp [eval, hf₁, EvalResult.andThen],
             by simp [eval, hf₂, EvalResult.andThen],
             ⟨rfl, rfl, rfl, rfl, hvis', hv⟩⟩
  | @trySealE _ _ owner _ _ _ _ hown _ _ ihp ihe =>
      have hvis' : vis owner := hown ▸ hvis
      rcases ihp henv with ⟨fp₁, fp₂, vp₁, vp₂, hfp₁, hfp₂, hvp⟩
      rcases ihe henv with ⟨fe₁, fe₂, ve₁, ve₂, hfe₁, hfe₂, hve⟩
      cases vp₁ with
      | clos pEnv₁ pBody₁ =>
        cases vp₂ with
        | clos pEnv₂ pBody₂ =>
          rcases hvp ve₁ ve₂ hve with ⟨fr₁, fr₂, vr₁, vr₂, hfr₁, hfr₂, hvr⟩
          cases vr₁ with
          | bool b₁ =>
            cases vr₂ with
            | bool b₂ =>
              cases hvr
              have hm1p := eval_mono (Nat.le_max_left fp₁ (max fe₁ fr₁)) hfp₁
              have hm1e := eval_mono (Nat.le_trans (Nat.le_max_left fe₁ fr₁) (Nat.le_max_right fp₁ _)) hfe₁
              have hm1r := eval_mono (Nat.le_trans (Nat.le_max_right fe₁ fr₁) (Nat.le_max_right fp₁ _)) hfr₁
              have hm2p := eval_mono (Nat.le_max_left fp₂ (max fe₂ fr₂)) hfp₂
              have hm2e := eval_mono (Nat.le_trans (Nat.le_max_left fe₂ fr₂) (Nat.le_max_right fp₂ _)) hfe₂
              have hm2r := eval_mono (Nat.le_trans (Nat.le_max_right fe₂ fr₂) (Nat.le_max_right fp₂ _)) hfr₂
              cases b₁ with
              | true =>
                  refine ⟨max fp₁ (max fe₁ fr₁) + 1, max fp₂ (max fe₂ fr₂) + 1,
                          .inr (.sealedVal owner _ ve₁), .inr (.sealedVal owner _ ve₂),
                          ?_, ?_, ⟨rfl, rfl, rfl, rfl, hvis', hve⟩⟩
                  · simp [eval, hm1p, hm1e, hm1r, EvalResult.andThen]
                  · simp [eval, hm2p, hm2e, hm2r, EvalResult.andThen]
              | false =>
                  refine ⟨max fp₁ (max fe₁ fr₁) + 1, max fp₂ (max fe₂ fr₂) + 1,
                          .inl .unit, .inl .unit, ?_, ?_, trivial⟩
                  · simp [eval, hm1p, hm1e, hm1r, EvalResult.andThen]
                  · simp [eval, hm2p, hm2e, hm2r, EvalResult.andThen]
            | _ => cases hvr
          | _ => cases hvr
        | _ => cases hvp
      | _ => cases hvp
  | unsealE _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | sealedVal o₁ n₁ inner₁ =>
        cases v₂ with
        | sealedVal o₂ n₂ inner₂ =>
          rcases hv with ⟨_, _, _, _, _, hinner⟩
          exact ⟨f₁ + 1, f₂ + 1, inner₁, inner₂,
                 by simp [eval, hf₁, EvalResult.andThen],
                 by simp [eval, hf₂, EvalResult.andThen], hinner⟩
        | _ => cases hv
      | _ => cases hv
  | lam _ _ ih =>
      refine ⟨1, 1, .clos ρ₁ _, .clos ρ₂ _, rfl, rfl, ?_⟩
      intro a₁ a₂ ha
      exact ih ⟨ha, henv⟩
  | app _ _ ihf iha =>
      rcases ihf henv with ⟨ff₁, ff₂, vf₁, vf₂, hff₁, hff₂, hvf⟩
      rcases iha henv with ⟨fa₁, fa₂, va₁, va₂, hfa₁, hfa₂, hva⟩
      cases vf₁ with
      | clos cEnv₁ cBody₁ =>
        cases vf₂ with
        | clos cEnv₂ cBody₂ =>
          rcases hvf va₁ va₂ hva with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
          have hm1f := eval_mono (Nat.le_max_left ff₁ (max fa₁ fr₁)) hff₁
          have hm1a := eval_mono (Nat.le_trans (Nat.le_max_left fa₁ fr₁) (Nat.le_max_right ff₁ _)) hfa₁
          have hm1r := eval_mono (Nat.le_trans (Nat.le_max_right fa₁ fr₁) (Nat.le_max_right ff₁ _)) hfr₁
          have hm2f := eval_mono (Nat.le_max_left ff₂ (max fa₂ fr₂)) hff₂
          have hm2a := eval_mono (Nat.le_trans (Nat.le_max_left fa₂ fr₂) (Nat.le_max_right ff₂ _)) hfa₂
          have hm2r := eval_mono (Nat.le_trans (Nat.le_max_right fa₂ fr₂) (Nat.le_max_right ff₂ _)) hfr₂
          refine ⟨max ff₁ (max fa₁ fr₁) + 1, max ff₂ (max fa₂ fr₂) + 1, r₁, r₂, ?_, ?_, hr⟩
          · simp [eval, hm1f, hm1a, hm1r, EvalResult.andThen]
          · simp [eval, hm2f, hm2a, hm2r, EvalResult.andThen]
        | _ => cases hvf
      | _ => cases hvf
  | tlam _ ih =>
      refine ⟨1, 1, .tclos ρ₁ _, .tclos ρ₂ _, rfl, rfl, ?_⟩
      intro R
      exact ih (envRel_shiftCtx henv)
  | tapp _ _ ih =>
      rcases ih henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | tclos cEnv₁ cBody₁ =>
        cases v₂ with
        | tclos cEnv₂ cBody₂ =>
          rcases hv (ValRel vis Δ _) with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
          have hm1a := eval_mono (Nat.le_max_left f₁ fr₁) hf₁
          have hm1b := eval_mono (Nat.le_max_right f₁ fr₁) hfr₁
          have hm2a := eval_mono (Nat.le_max_left f₂ fr₂) hf₂
          have hm2b := eval_mono (Nat.le_max_right f₂ fr₂) hfr₂
          refine ⟨max f₁ fr₁ + 1, max f₂ fr₂ + 1, r₁, r₂, ?_, ?_, (valRel_substTy Δ 0 _ _ r₁ r₂).mpr hr⟩
          · simp [eval, hm1a, hm1b, EvalResult.andThen]
          · simp [eval, hm2a, hm2b, EvalResult.andThen]
        | _ => cases hv
      | _ => cases hv

/-! ### Corollaries Derived Directly from `relational_parametricity` -/

/-- Corollary 1 (`pure_total_soundness`):
    Every well-typed Mini-TS pure expression terminates cleanly in finite steps,
    producing NO runtime error and NO 53-bit overflow, and satisfies `ValHasType v τ`. -/
theorem pure_total_soundness
    {curMod : ModuleId} {Γ : TyCtx} {e : Expr} {τ : Ty} {ρ : ValEnv}
    (ht : HasType curMod 0 Γ e τ)
    (henv : EnvMatches ρ Γ) :
    ∃ (fuel : Nat) (v : Val),
      eval fuel ρ e = .ok v ∧
      ValHasType v τ := by
  rcases relational_parametricity (vis := fun _ => True) trivial ht henv with
    ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hrel⟩
  have heq : v₁ = v₂ := eval_deterministic hf₁ hf₂
  subst heq
  exact ⟨f₁, v₁, hf₁, hrel⟩

/-- Corollary 2 (`sealed_unforgeability`):
    An external module (`curMod ≠ owner`) given an environment containing NO `owner`-sealed
    capabilities (`EnvMatchesVis (fun m => m ≠ owner) ρ Γ`) can NEVER construct a value of type
    `Ty.sealed owner name inner`. -/
theorem sealed_unforgeability
    {curMod owner : ModuleId} (hne : curMod ≠ owner)
    {name : String} {inner : Ty} {Γ : TyCtx} {e : Expr} {ρ : ValEnv}
    (ht : HasType curMod 0 Γ e (.sealed owner name inner))
    (henv : EnvMatchesVis (fun m => m ≠ owner) ρ Γ) :
    False := by
  rcases relational_parametricity (vis := fun m => m ≠ owner) hne ht henv with
    ⟨_, _, v₁, v₂, _, _, hrel⟩
  cases v₁ with
  | sealedVal o₁ n₁ x₁ =>
      cases v₂ with
      | sealedVal o₂ n₂ x₂ =>
          rcases hrel with ⟨_, _, _, _, hvis, _⟩
          exact hvis rfl
      | _ => cases hrel
  | _ => cases hrel

/-- Corollary 3 (`trySeal_runtime_invariant`):
    Whenever `trySealE owner name predE e₁` returns `some (.sealedVal owner name v)`,
    the runtime predicate `predE` applied to `v` unconditionally evaluates to `.bool true`
    (ZERO testing assumption `h_T` needed!). -/
theorem trySeal_runtime_invariant
    {owner : ModuleId} {name : String} {predE e₁ : Expr} {ρ : ValEnv} {v : Val} {fuel : Nat}
    (h : eval fuel ρ (.trySealE owner name predE e₁) = .ok (.inr (.sealedVal owner name v))) :
    ∃ (pEnv : ValEnv) (pBody : Expr),
      EvalTo ρ predE (.clos pEnv pBody) ∧
      EvalTo ρ e₁ v ∧
      EvalTo (v :: pEnv) pBody (.bool true) := by
  cases fuel with
  | zero => simp [eval] at h
  | succ f =>
      simp only [eval] at h
      rw [EvalResult.andThen_ok_iff] at h
      rcases h with ⟨pv, hpv, h2⟩
      cases pv with
      | clos pEnv pBody =>
          rw [EvalResult.andThen_ok_iff] at h2
          rcases h2 with ⟨ev, hev, h3⟩
          rw [EvalResult.andThen_ok_iff] at h3
          rcases h3 with ⟨bv, hbv, h4⟩
          cases bv with
          | bool b =>
              cases b with
              | true =>
                  injection h4 with h5
                  injection h5 with h6
                  injection h6 with _ _ heqv
                  subst heqv
                  exact ⟨pEnv, pBody, ⟨f, hpv⟩, ⟨f, hev⟩, ⟨f, hbv⟩⟩
              | false => cases h4
          | _ => cases h4
      | _ => cases h2

/-- Corollary 4 (`free_theorem_polymorphic_id`):
    ANY well-typed closed Mini-TS expression `f` of type `∀ α, α → α` MUST be the identity
    function on every value `x`, proved purely from its type with ZERO tests. -/
theorem free_theorem_polymorphic_id
    {curMod : ModuleId} {f : Expr}
    (ht : HasType curMod 0 [] f (.forallT (.arrow (.tvar 0) (.tvar 0))))
    (x : Val) :
    ∃ (cEnv : ValEnv) (cBody : Expr),
      EvalTo [] (.tapp f .unit) (.clos cEnv cBody) ∧
      EvalTo (x :: cEnv) cBody x := by
  let R : Rel := fun v₁ v₂ => v₁ = x ∧ v₂ = x
  have henvEmpty : EnvRel (fun _ => True) emptyRelEnv [] [] [] := trivial
  rcases relational_parametricity (vis := fun _ => True) trivial ht henvEmpty with
    ⟨f₁, _, v₁, v₂, hf₁, hf₂, hrel⟩
  have heq : v₁ = v₂ := eval_deterministic hf₁ hf₂
  subst heq
  cases v₁ with
  | tclos tEnv tBody =>
      rcases hrel R with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      have heqw : w₁ = w₂ := eval_deterministic hg₁ hg₂
      subst heqw
      cases w₁ with
      | clos cEnv cBody =>
          rcases hw x x ⟨rfl, rfl⟩ with ⟨h₁, _, r₁, r₂, hh₁, _, hr⟩
          have hr₁ : r₁ = x := hr.1
          subst hr₁
          have hm1 := eval_mono (Nat.le_max_left f₁ g₁) hf₁
          have hm2 := eval_mono (Nat.le_max_right f₁ g₁) hg₁
          refine ⟨cEnv, cBody, ⟨max f₁ g₁ + 1, ?_⟩, ⟨h₁, hh₁⟩⟩
          simp [eval, hm1, hm2, EvalResult.andThen]
      | _ => cases hw
  | _ => cases hrel

/-- Type signature of `renameTask<Id, Owner>(task, title)` from `DESIGN.md`:
    `∀ Id, ∀ Owner, ((Id × (Owner × String)) × String) → (Id × (Owner × String))`. -/
def renameTaskTy : Ty :=
  .forallT (.forallT
    (.arrow
      (.prod (.prod (.tvar 1) (.prod (.tvar 0) .str)) .str)
      (.prod (.tvar 1) (.prod (.tvar 0) .str))))

/-- Concrete Mini-TS implementation of `renameTask<Id, Owner>` from `DESIGN.md`. -/
def renameTaskImpl : Expr :=
  .tlam (.tlam (.lam (.prod (.prod (.tvar 1) (.prod (.tvar 0) .str)) .str)
    (.pair
      (.fst (.fst (.var 0)))
      (.pair (.fst (.snd (.fst (.var 0)))) (.snd (.var 0))))))

/-- `renameTaskImpl` has type `renameTaskTy` in any module. -/
theorem renameTaskImpl_typed (m : ModuleId) :
    HasType m 0 [] renameTaskImpl renameTaskTy := by
  unfold renameTaskImpl renameTaskTy
  refine .tlam (.tlam (.lam ?_ ?_))
  · simp [TyWF]
  · refine .pair (.fst (.fst (.var rfl))) (.pair (.fst (.snd (.fst (.var rfl)))) (.snd (.var rfl)))

/-- Corollary 5 (`renameTask_preserves_id_and_owner`):
    Wadler Free Theorem for `DESIGN.md`'s `renameTask<Id, Owner>`:
    ANY well-typed Mini-TS implementation `f` having type `renameTaskTy` (without reading `f`'s body!)
    is mathematically forced to return the EXACT input `idVal` and `ownerVal`, with ZERO tests. -/
theorem renameTask_preserves_id_and_owner
    {curMod : ModuleId} {f : Expr}
    (ht : HasType curMod 0 [] f renameTaskTy)
    (idVal ownerVal : Val) (oldTitle newTitle : String) :
    ∃ (cEnv : ValEnv) (cBody : Expr) (outTitle : String),
      EvalTo [] (.tapp (.tapp f .str) .str) (.clos cEnv cBody) ∧
      EvalTo
        (.pair (.pair idVal (.pair ownerVal (.str oldTitle))) (.str newTitle) :: cEnv)
        cBody
        (.pair idVal (.pair ownerVal (.str outTitle))) := by
  let RId : Rel := fun v₁ v₂ => v₁ = idVal ∧ v₂ = idVal
  let ROwner : Rel := fun v₁ v₂ => v₁ = ownerVal ∧ v₂ = ownerVal
  have henvEmpty : EnvRel (fun _ => True) emptyRelEnv [] [] [] := trivial
  rcases relational_parametricity (vis := fun _ => True) trivial ht henvEmpty with
    ⟨f₁, _, v₁, v₂, hf₁, hf₂, hrel⟩
  have heq : v₁ = v₂ := eval_deterministic hf₁ hf₂
  subst heq
  cases v₁ with
  | tclos tEnv₁ tBody₁ =>
      rcases hrel RId with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
      have heqw : w₁ = w₂ := eval_deterministic hg₁ hg₂
      subst heqw
      cases w₁ with
      | tclos tEnv₂ tBody₂ =>
          rcases hw ROwner with ⟨k₁, k₂, u₁, u₂, hk₁, hk₂, hu⟩
          have hequ : u₁ = u₂ := eval_deterministic hk₁ hk₂
          subst hequ
          cases u₁ with
          | clos cEnv cBody =>
              let arg := Val.pair (.pair idVal (.pair ownerVal (.str oldTitle))) (.str newTitle)
              have harg : ValRel (fun _ => True) (consRel ROwner (consRel RId emptyRelEnv))
                  (.prod (.prod (.tvar 1) (.prod (.tvar 0) .str)) .str) arg arg := by
                refine ⟨⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩, rfl⟩
              rcases hu arg arg harg with ⟨r₁f, r₂f, res₁, res₂, hr₁f, hr₂f, hres⟩
              have heqres : res₁ = res₂ := eval_deterministic hr₁f hr₂f
              subst heqres
              cases res₁ with
              | pair outId rest =>
                  cases rest with
                  | pair outOwner outT =>
                      cases outT with
                      | str outTitle =>
                          rcases hres with ⟨⟨hid, _⟩, ⟨⟨hown, _⟩, _⟩⟩
                          subst hid; subst hown
                          have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
                          have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
                          have ht1 : eval (max f₁ g₁ + 1) [] (.tapp f .str) =
                              .ok (.tclos tEnv₂ tBody₂) := by
                            simp [eval, hm1a, hm1b, EvalResult.andThen]
                          have hm2a := eval_mono (Nat.le_max_left (max f₁ g₁ + 1) k₁) ht1
                          have hm2b := eval_mono (Nat.le_max_right (max f₁ g₁ + 1) k₁) hk₁
                          refine ⟨cEnv, cBody, outTitle, ⟨max (max f₁ g₁ + 1) k₁ + 1, ?_⟩, ⟨r₁f, hr₁f⟩⟩
                          simp [eval, hm2a, hm2b, EvalResult.andThen]
                      | _ => cases hres.2.2
                  | _ => cases hres.2
              | _ => cases hres
          | _ => cases hu
      | _ => cases hw
  | _ => cases hrel

end SoundTs
