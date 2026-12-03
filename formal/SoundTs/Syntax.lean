import SoundTs.Interval

/-!
# SoundTs.Syntax

Core syntax and type system AST of Mini-TS:
- System F polymorphism (`Ty.tvar`, `Ty.forallT`)
- Products, sums, lists, strings, booleans, unit, 53-bit `Ty.intRange`, module-owned `Ty.sealed`
- Minimal factored `Expr` (26 ctors, including `.hole` unifying Pillar 1 & Pillar 4 contexts;
  `Expr.trySealE` derived directly from `lam`/`app`/`ite`/`sealE`)
-/

namespace SoundTs

/-- Identifier of a `.sound.ts` module, used to enforce module-private `Sealed` construction. -/
abbrev ModuleId := String

/-- Mini-TS types (de Bruijn indices for `Ty.forallT`). -/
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

/-- Lift a type-variable renaming under one `Ty.forallT` binder. -/
def upRen (r : Nat → Nat) : Nat → Nat
  | 0     => 0
  | k + 1 => r k + 1

/-- Parallel type-variable renaming. -/
def renameTy (r : Nat → Nat) : Ty → Ty
  | .tvar k         => .tvar (r k)
  | .unit           => .unit
  | .bool           => .bool
  | .str            => .str
  | .intRange lo hi => .intRange lo hi
  | .prod a b       => .prod (renameTy r a) (renameTy r b)
  | .sum a b        => .sum (renameTy r a) (renameTy r b)
  | .list a         => .list (renameTy r a)
  | .sealed m n a   => .sealed m n (renameTy r a)
  | .arrow a b      => .arrow (renameTy r a) (renameTy r b)
  | .forallT body   => .forallT (renameTy (upRen r) body)

/-- Lift a parallel type substitution under one `Ty.forallT` binder. -/
def upSub (f : Nat → Ty) : Nat → Ty
  | 0     => .tvar 0
  | k + 1 => renameTy (· + 1) (f k)

/-- Parallel type substitution. -/
def substTyEnv (f : Nat → Ty) : Ty → Ty
  | .tvar k         => f k
  | .unit           => .unit
  | .bool           => .bool
  | .str            => .str
  | .intRange lo hi => .intRange lo hi
  | .prod a b       => .prod (substTyEnv f a) (substTyEnv f b)
  | .sum a b        => .sum (substTyEnv f a) (substTyEnv f b)
  | .list a         => .list (substTyEnv f a)
  | .sealed m n a   => .sealed m n (substTyEnv f a)
  | .arrow a b      => .arrow (substTyEnv f a) (substTyEnv f b)
  | .forallT body   => .forallT (substTyEnv (upSub f) body)

/-- Shift all free type variables up by 1 (entering a `Ty.forallT` binder). -/
abbrev shiftTy1 (τ : Ty) : Ty := renameTy (· + 1) τ

/-- Instantiate type variable 0 with `σ` in `τ`, decrementing all higher indices. -/
def substTy0 (σ : Ty) (τ : Ty) : Ty :=
  substTyEnv (fun | 0 => σ | k + 1 => .tvar k) τ

/-- Type well-formedness under `k` type variables in scope, with all `intRange` valid 53-bit. -/
def TyWF (k : Nat) : Ty → Prop
  | .tvar i         => i < k
  | .unit | .bool | .str => True
  | .intRange lo hi => Interval.isValid53 ⟨lo, hi⟩
  | .prod a b | .sum a b | .arrow a b => TyWF k a ∧ TyWF k b
  | .list a | .sealed _ _ a => TyWF k a
  | .forallT body   => TyWF (k + 1) body

/-- Decidable check for `TyWF`. -/
def tyWFBool (k : Nat) : Ty → Bool
  | .tvar i         => decide (i < k)
  | .unit | .bool | .str => true
  | .intRange lo hi => Interval.isValid53Bool ⟨lo, hi⟩
  | .prod a b | .sum a b | .arrow a b => tyWFBool k a && tyWFBool k b
  | .list a | .sealed _ _ a => tyWFBool k a
  | .forallT body   => tyWFBool (k + 1) body

theorem tyWFBool_iff (k : Nat) (τ : Ty) : tyWFBool k τ = true ↔ TyWF k τ := by
  induction τ generalizing k with
  | tvar _ | unit | bool | str => simp [tyWFBool, TyWF]
  | intRange lo hi => simpa [tyWFBool, TyWF] using Interval.isValid53Bool_iff ⟨lo, hi⟩
  | prod _ _ iha ihb | sum _ _ iha ihb | arrow _ _ iha ihb =>
      simp [tyWFBool, TyWF, Bool.and_eq_true, iha, ihb]
  | list _ iha | sealed _ _ _ iha | forallT _ iha => simp [tyWFBool, TyWF, iha]

theorem tyWF_renameTy {k₁ k₂ : Nat} {r : Nat → Nat} {τ : Ty}
    (hr : ∀ i, i < k₁ → r i < k₂) (hτ : TyWF k₁ τ) : TyWF k₂ (renameTy r τ) := by
  induction τ generalizing k₁ k₂ r with
  | tvar i => exact hr i hτ
  | unit | bool | str => trivial
  | intRange _ _ => exact hτ
  | prod _ _ iha ihb | sum _ _ iha ihb | arrow _ _ iha ihb => exact ⟨iha hr hτ.1, ihb hr hτ.2⟩
  | list _ iha | sealed _ _ _ iha => exact iha hr hτ
  | forallT _ ih =>
      exact ih (fun i hi => by cases i with | zero => exact Nat.zero_lt_succ _ | succ n => exact Nat.succ_lt_succ (hr n (Nat.lt_of_succ_lt_succ hi))) hτ

theorem tyWF_substTyEnv {k₁ k₂ : Nat} {f : Nat → Ty} {τ : Ty}
    (hf : ∀ i, i < k₁ → TyWF k₂ (f i)) (hτ : TyWF k₁ τ) : TyWF k₂ (substTyEnv f τ) := by
  induction τ generalizing k₁ k₂ f with
  | tvar i => exact hf i hτ
  | unit | bool | str => trivial
  | intRange _ _ => exact hτ
  | prod _ _ iha ihb | sum _ _ iha ihb | arrow _ _ iha ihb => exact ⟨iha hf hτ.1, ihb hf hτ.2⟩
  | list _ iha | sealed _ _ _ iha => exact iha hf hτ
  | forallT _ ih =>
      exact ih (fun i hi => by
        cases i with
        | zero => exact Nat.zero_lt_succ _
        | succ n => exact tyWF_renameTy (fun _ hk => Nat.succ_lt_succ hk) (hf n (Nat.lt_of_succ_lt_succ hi))) hτ

theorem tyWF_substTy0 {k : Nat} {τ σ : Ty} (hτ : TyWF (k + 1) τ) (hσ : TyWF k σ) :
    TyWF k (substTy0 σ τ) :=
  tyWF_substTyEnv (fun i hi => by cases i with | zero => exact hσ | succ n => exact Nat.lt_of_succ_lt_succ hi) hτ

/-- Primitive literals in Mini-TS. -/
inductive Lit where
  | unit
  | bool (b : Bool)
  | str  (s : String)
  | int  (n : Int)
  deriving Repr, DecidableEq

/-- Monomorphic integer comparison operators (prohibited on type variables). -/
inductive CmpOp where
  | lt | le | eq
  deriving Repr, DecidableEq

def CmpOp.eval : CmpOp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => decide (a = b)

/-- Strict Boolean binary connectives. -/
inductive BoolOp where
  | and | or
  deriving Repr, DecidableEq

def BoolOp.eval : BoolOp → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or,  a, b => a || b

/-- Unified binary operators on pure Mini-TS expressions. -/
inductive BinOp where
  | arith (op : ArithOp)
  | cmp   (op : CmpOp)
  | bool  (op : BoolOp)
  deriving Repr, DecidableEq

/-- Unified unary operators on pure Mini-TS expressions. -/
inductive UnOp where
  | neg | bNot
  deriving Repr, DecidableEq

/-- Mini-TS pure expressions (de Bruijn indices for value variables; `.hole` represents
    context holes so Pillar 1 & Pillar 4 share a single AST and single typing judgment). -/
inductive Expr where
  | var        : Nat → Expr
  | lit        : Lit → Expr
  | binOp      : BinOp → Expr → Expr → Expr
  | unOp       : UnOp → Expr → Expr
  | intSeal    : Int → Int → Expr → Expr
  | ite        : Expr → Expr → Expr → Expr
  | letE       : Expr → Expr → Expr
  | pair       : Expr → Expr → Expr
  | fst        : Expr → Expr
  | snd        : Expr → Expr
  | inl        : Ty → Expr → Expr
  | inr        : Ty → Expr → Expr
  | caseSum    : Expr → Expr → Expr → Expr
  | listNil    : Ty → Expr
  | listCons   : Expr → Expr → Expr
  | isEmpty    : Expr → Expr
  | listMap    : Expr → Expr → Expr
  | listFoldl  : Expr → Expr → Expr → Expr
  | repeatN    : Expr → Expr → Expr → Expr
  | sealE      : ModuleId → String → Expr → Expr
  | unsealE    : Expr → Expr
  | lam        : Ty → Expr → Expr
  | app        : Expr → Expr → Expr
  | tlam       : Expr → Expr
  | tapp       : Expr → Ty → Expr
  | hole       : Expr
  deriving Repr, DecidableEq

/-- Substitute `sub` for every `.hole` in a context expression `C`. -/
def Expr.plug : Expr → Expr → Expr
  | .hole,             sub => sub
  | .var i,            _   => .var i
  | .lit l,            _   => .lit l
  | .binOp op a b,     sub => .binOp op (a.plug sub) (b.plug sub)
  | .unOp op a,        sub => .unOp op (a.plug sub)
  | .intSeal lo hi a,  sub => .intSeal lo hi (a.plug sub)
  | .ite c t f,        sub => .ite (c.plug sub) (t.plug sub) (f.plug sub)
  | .letE a b,         sub => .letE (a.plug sub) (b.plug sub)
  | .pair a b,         sub => .pair (a.plug sub) (b.plug sub)
  | .fst a,            sub => .fst (a.plug sub)
  | .snd a,            sub => .snd (a.plug sub)
  | .inl τ a,          sub => .inl τ (a.plug sub)
  | .inr τ a,          sub => .inr τ (a.plug sub)
  | .caseSum s l r,    sub => .caseSum (s.plug sub) (l.plug sub) (r.plug sub)
  | .listNil τ,        _   => .listNil τ
  | .listCons h t,     sub => .listCons (h.plug sub) (t.plug sub)
  | .isEmpty xs,       sub => .isEmpty (xs.plug sub)
  | .listMap fn xs,    sub => .listMap (fn.plug sub) (xs.plug sub)
  | .listFoldl s i xs, sub => .listFoldl (s.plug sub) (i.plug sub) (xs.plug sub)
  | .repeatN n i s,    sub => .repeatN (n.plug sub) (i.plug sub) (s.plug sub)
  | .sealE m n a,      sub => .sealE m n (a.plug sub)
  | .unsealE a,        sub => .unsealE (a.plug sub)
  | .lam τ b,          sub => .lam τ (b.plug sub)
  | .app f a,          sub => .app (f.plug sub) (a.plug sub)
  | .tlam b,           sub => .tlam (b.plug sub)
  | .tapp a σ,         sub => .tapp (a.plug sub) σ

/-- `Option τ` encoded cleanly as a tagged sum `Unit + τ` (never collapses `Some(undefined)`). -/
abbrev Ty.option (τ : Ty) : Ty := .sum .unit τ

/-- `Result ok err` encoded as a tagged sum `err + ok`. -/
abbrev Ty.result (ok err : Ty) : Ty := .sum err ok

/-- Convenience aliases for literals, operators, `Option`, and derived `trySealE`. -/
abbrev Expr.unitLit : Expr := .lit .unit
abbrev Expr.boolLit (b : Bool) : Expr := .lit (.bool b)
abbrev Expr.strLit (s : String) : Expr := .lit (.str s)
abbrev Expr.intLit (n : Int) : Expr := .lit (.int n)
abbrev Expr.intAdd (a b : Expr) : Expr := .binOp (.arith .add) a b
abbrev Expr.intSub (a b : Expr) : Expr := .binOp (.arith .sub) a b
abbrev Expr.intMul (a b : Expr) : Expr := .binOp (.arith .mul) a b
abbrev Expr.intNeg (a : Expr) : Expr := .unOp .neg a
abbrev Expr.intLt (a b : Expr) : Expr := .binOp (.cmp .lt) a b
abbrev Expr.intLe (a b : Expr) : Expr := .binOp (.cmp .le) a b
abbrev Expr.intEq (a b : Expr) : Expr := .binOp (.cmp .eq) a b
abbrev Expr.bNot (a : Expr) : Expr := .unOp .bNot a
abbrev Expr.bAnd (a b : Expr) : Expr := .binOp (.bool .and) a b
abbrev Expr.bOr (a b : Expr) : Expr := .binOp (.bool .or) a b
def Expr.noneE (τ : Ty) : Expr := .inl τ .unitLit
def Expr.someE (e : Expr) : Expr := .inr .unit e

/-- Derived runtime-checked `Sealed.trySeal` constructor (zero extra primitive AST/typing rules!):
    `((λ p x. if p x then some (seal x) else none) predE) e₁`. -/
def Expr.trySealE (owner : ModuleId) (name : String) (innerTy : Ty) (predE e₁ : Expr) : Expr :=
  .app
    (.app
      (.lam (.arrow innerTy .bool)
        (.lam innerTy
          (.ite (.app (.var 1) (.var 0))
            (.someE (.sealE owner name (.var 0)))
            (.noneE (.sealed owner name innerTy)))))
      predE)
    e₁

end SoundTs
