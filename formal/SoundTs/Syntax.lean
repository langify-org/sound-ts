import SoundTs.Interval

/-!
# SoundTs.Syntax

Core syntax and type system AST of Mini-TS:
- System F polymorphism (de Bruijn type variables `Ty.tvar` and `Ty.forall`)
- Products, sums, lists, strings, booleans, unit
- 53-bit integer intervals `Ty.intRange lo hi`
- Module-owned sealed types `Ty.sealed owner name inner`
- Strictly total expressions: NO `while`, NO general recursion, NO `any`/`as`/`throw`,
  NO runtime reflection (`typeof`, `Object.keys`, `Object.is`, polymorphic `===`).
-/

namespace SoundTs

/-- Identifier of a `.sound.ts` module, used to enforce module-private `Sealed` construction. -/
abbrev ModuleId := String

/-- Mini-TS types (de Bruijn indices for `Ty.forall`). -/
inductive Ty where
  | tvar     : Nat → Ty
  | unit     : Ty
  | bool     : Ty
  | str      : Ty
  | intRange : Int → Int → Ty
  | prod     : Ty → Ty → Ty
  | sum      : Ty → Ty → Ty
  | list     : Ty → Ty
  | sealed   : ModuleId → String → Ty → Ty
  | arrow    : Ty → Ty → Ty
  | forallT  : Ty → Ty
  deriving Repr, DecidableEq

/-- Lift free type variables `≥ cutoff` by `delta`. -/
def shiftTy (delta cutoff : Nat) : Ty → Ty
  | .tvar k           => if k ≥ cutoff then .tvar (k + delta) else .tvar k
  | .unit             => .unit
  | .bool             => .bool
  | .str              => .str
  | .intRange lo hi   => .intRange lo hi
  | .prod a b         => .prod (shiftTy delta cutoff a) (shiftTy delta cutoff b)
  | .sum a b          => .sum (shiftTy delta cutoff a) (shiftTy delta cutoff b)
  | .list a           => .list (shiftTy delta cutoff a)
  | .sealed m n a     => .sealed m n (shiftTy delta cutoff a)
  | .arrow a b        => .arrow (shiftTy delta cutoff a) (shiftTy delta cutoff b)
  | .forallT body     => .forallT (shiftTy delta (cutoff + 1) body)

/-- Substitute type `s` for type variable `j` inside `t`, decrementing indices `> j`. -/
def substTy (j : Nat) (s : Ty) : Ty → Ty
  | .tvar k =>
      if k == j then s
      else if k > j then .tvar (k - 1)
      else .tvar k
  | .unit             => .unit
  | .bool             => .bool
  | .str              => .str
  | .intRange lo hi   => .intRange lo hi
  | .prod a b         => .prod (substTy j s a) (substTy j s b)
  | .sum a b          => .sum (substTy j s a) (substTy j s b)
  | .list a           => .list (substTy j s a)
  | .sealed m n a     => .sealed m n (substTy j s a)
  | .arrow a b        => .arrow (substTy j s a) (substTy j s b)
  | .forallT body     => .forallT (substTy (j + 1) (shiftTy 1 0 s) body)

/-- Type well-formedness under `k` type variables in scope, with all `intRange` valid 53-bit. -/
def TyWF (k : Nat) : Ty → Prop
  | .tvar i           => i < k
  | .unit             => True
  | .bool             => True
  | .str              => True
  | .intRange lo hi   => Interval.isValid53 ⟨lo, hi⟩
  | .prod a b         => TyWF k a ∧ TyWF k b
  | .sum a b          => TyWF k a ∧ TyWF k b
  | .list a           => TyWF k a
  | .sealed _ _ a     => TyWF k a
  | .arrow a b        => TyWF k a ∧ TyWF k b
  | .forallT body     => TyWF (k + 1) body

/-- Decidable check for `TyWF`. -/
def tyWFBool (k : Nat) : Ty → Bool
  | .tvar i           => decide (i < k)
  | .unit             => true
  | .bool             => true
  | .str              => true
  | .intRange lo hi   => Interval.isValid53Bool ⟨lo, hi⟩
  | .prod a b         => tyWFBool k a && tyWFBool k b
  | .sum a b          => tyWFBool k a && tyWFBool k b
  | .list a           => tyWFBool k a
  | .sealed _ _ a     => tyWFBool k a
  | .arrow a b        => tyWFBool k a && tyWFBool k b
  | .forallT body     => tyWFBool (k + 1) body

theorem tyWFBool_iff (k : Nat) (τ : Ty) : tyWFBool k τ = true ↔ TyWF k τ := by
  induction τ generalizing k with
  | tvar i => simp [tyWFBool, TyWF]
  | unit => simp [tyWFBool, TyWF]
  | bool => simp [tyWFBool, TyWF]
  | str => simp [tyWFBool, TyWF]
  | intRange lo hi =>
      simpa [tyWFBool, TyWF] using Interval.isValid53Bool_iff ⟨lo, hi⟩
  | prod a b iha ihb =>
      simp [tyWFBool, TyWF, Bool.and_eq_true, iha, ihb]
  | sum a b iha ihb =>
      simp [tyWFBool, TyWF, Bool.and_eq_true, iha, ihb]
  | list a iha =>
      simp [tyWFBool, TyWF, iha]
  | sealed m n a iha =>
      simp [tyWFBool, TyWF, iha]
  | arrow a b iha ihb =>
      simp [tyWFBool, TyWF, Bool.and_eq_true, iha, ihb]
  | forallT body ih =>
      simp [tyWFBool, TyWF, ih]

theorem tyWF_shiftTy {k : Nat} {τ : Ty} (h : TyWF k τ) (cutoff : Nat) :
    TyWF (k + 1) (shiftTy 1 cutoff τ) := by
  induction τ generalizing k cutoff with
  | tvar i =>
      simp only [TyWF] at h
      simp only [shiftTy]
      split
      · simp only [TyWF]; omega
      · simp only [TyWF]; omega
  | unit => trivial
  | bool => trivial
  | str => trivial
  | intRange _ _ => exact h
  | prod a b iha ihb => exact ⟨iha h.1 cutoff, ihb h.2 cutoff⟩
  | sum a b iha ihb => exact ⟨iha h.1 cutoff, ihb h.2 cutoff⟩
  | list a iha => exact iha h cutoff
  | sealed _ _ a iha => exact iha h cutoff
  | arrow a b iha ihb => exact ⟨iha h.1 cutoff, ihb h.2 cutoff⟩
  | forallT body ih => exact ih h (cutoff + 1)

theorem tyWF_substTy {k : Nat} {τ σ : Ty} {j : Nat}
    (hτ : TyWF (k + 1) τ) (hσ : TyWF k σ) (hj : j ≤ k) :
    TyWF k (substTy j σ τ) := by
  induction τ generalizing k σ j with
  | tvar i =>
      simp only [TyWF] at hτ
      simp only [substTy]
      by_cases h1 : i = j
      · subst h1; simp [hσ]
      · have hne : (i == j) = false := by simp [h1]
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : i > j
        · simp only [h2, ↓reduceIte, TyWF]; omega
        · simp only [h2, ↓reduceIte, TyWF]; omega
  | unit => trivial
  | bool => trivial
  | str => trivial
  | intRange _ _ => exact hτ
  | prod a b iha ihb => exact ⟨iha hτ.1 hσ hj, ihb hτ.2 hσ hj⟩
  | sum a b iha ihb => exact ⟨iha hτ.1 hσ hj, ihb hτ.2 hσ hj⟩
  | list a iha => exact iha hτ hσ hj
  | sealed _ _ a iha => exact iha hτ hσ hj
  | arrow a b iha ihb => exact ⟨iha hτ.1 hσ hj, ihb hτ.2 hσ hj⟩
  | forallT body ih =>
      exact ih hτ (tyWF_shiftTy hσ 0) (Nat.succ_le_succ hj)

/-- Mini-TS pure expressions (de Bruijn indices for value variables). -/
inductive Expr where
  | var        : Nat → Expr
  | unitLit    : Expr
  | boolLit    : Bool → Expr
  | strLit     : String → Expr
  | intLit     : Int → Expr
  -- 53-bit integer arithmetic (only `+`, `-`, `*`, unary `-`; no `/`, `%`, `**`, bitwise)
  | intAdd     : Expr → Expr → Expr
  | intSub     : Expr → Expr → Expr
  | intMul     : Expr → Expr → Expr
  | intNeg     : Expr → Expr
  -- Statically checked `IntRange.seal` and dynamically checked `IntRange.trySeal`
  | intSeal    : Int → Int → Expr → Expr
  | intTrySeal : Int → Int → Expr → Expr
  -- Monomorphic integer comparisons (prohibited on type variables)
  | intLt      : Expr → Expr → Expr
  | intLe      : Expr → Expr → Expr
  | intEq      : Expr → Expr → Expr
  -- Boolean connectives & conditionals
  | bNot       : Expr → Expr
  | bAnd       : Expr → Expr → Expr
  | bOr        : Expr → Expr → Expr
  | ite        : Expr → Expr → Expr → Expr
  -- Let binding
  | letE       : Expr → Expr → Expr
  -- Products (pairs / records)
  | pair       : Expr → Expr → Expr
  | fst        : Expr → Expr
  | snd        : Expr → Expr
  -- Sums (tagged unions / Option / Result)
  | inl        : Ty → Expr → Expr
  | inr        : Ty → Expr → Expr
  | caseSum    : Expr → Expr → Expr → Expr
  -- Lists & bounded combinators (no general recursion)
  | listNil    : Ty → Expr
  | listCons   : Expr → Expr → Expr
  | isEmpty    : Expr → Expr
  | listMap    : Expr → Expr → Expr
  | listFoldl  : Expr → Expr → Expr → Expr
  -- Bounded numeric iteration `repeat(n, init, step)`
  | repeatN    : Expr → Expr → Expr → Expr
  -- Module-owned Sealed operations
  | sealE      : ModuleId → String → Expr → Expr
  | trySealE   : ModuleId → String → Expr → Expr → Expr
  | unsealE    : Expr → Expr
  -- Functions & System F polymorphism
  | lam        : Ty → Expr → Expr
  | app        : Expr → Expr → Expr
  | tlam       : Expr → Expr
  | tapp       : Expr → Ty → Expr
  deriving Repr, DecidableEq

/-- `Option τ` encoded cleanly as a tagged sum `Unit + τ` (never collapses `Some(undefined)`). -/
abbrev Ty.option (τ : Ty) : Ty := .sum .unit τ

/-- `Result ok err` encoded as a tagged sum `err + ok`. -/
abbrev Ty.result (ok err : Ty) : Ty := .sum err ok

/-- Helper constructors for Option values in `Expr`. -/
def Expr.noneE (τ : Ty) : Expr := .inl τ .unitLit
def Expr.someE (e : Expr) : Expr := .inr .unit e

end SoundTs
