import SoundTs.Syntax

/-!
# SoundTs.Typing

Module-ID indexed Mini-TS typing judgment `HasType curMod k Γ e τ` integrating:
- System F polymorphism (`tlam`, `tapp`)
- Exact arbitrary-precision 53-bit integer interval arithmetic (`intAdd`, `intSub`, `intMul`,
  `intNeg`, `intSeal`, `intTrySeal`, `letE`)
- Module-scoped `Sealed` encapsulation: `Expr.seal owner name e` and `Expr.trySeal owner name pred e`
  are ONLY well-typed when `curMod = owner`.
- Bounded list/numeric combinators (`listMap`, `listFoldl`, `repeatN`) with zero general recursion.
-/

namespace SoundTs

/-- Value type context (de Bruijn indexed). -/
abbrev TyCtx := List Ty

/-- Lift every type in `Γ` by 1 when entering a `tlam` binder. -/
def shiftCtx (Γ : TyCtx) : TyCtx :=
  Γ.map (shiftTy 1 0)

/-- Module-ID indexed Mini-TS typing judgment:
    in module `curMod`, with `k` type variables and value context `Γ`, expression `e` has type `τ`. -/
inductive HasType (curMod : ModuleId) : Nat → TyCtx → Expr → Ty → Prop where
  | var {k : Nat} {Γ : TyCtx} {idx : Nat} {τ : Ty} :
      Γ[idx]? = some τ →
      HasType curMod k Γ (.var idx) τ
  | unitLit {k : Nat} {Γ : TyCtx} :
      HasType curMod k Γ .unitLit .unit
  | boolLit {k : Nat} {Γ : TyCtx} {b : Bool} :
      HasType curMod k Γ (.boolLit b) .bool
  | strLit {k : Nat} {Γ : TyCtx} {s : String} :
      HasType curMod k Γ (.strLit s) .str
  | intLit {k : Nat} {Γ : TyCtx} {n : Int} :
      isSafeInt53 n →
      HasType curMod k Γ (.intLit n) (.intRange n n)
  | intAdd {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int} {iv : Interval} :
      HasType curMod k Γ e₁ (.intRange lo₁ hi₁) →
      HasType curMod k Γ e₂ (.intRange lo₂ hi₂) →
      Interval.add53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      HasType curMod k Γ (.intAdd e₁ e₂) (.intRange iv.lo iv.hi)
  | intSub {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int} {iv : Interval} :
      HasType curMod k Γ e₁ (.intRange lo₁ hi₁) →
      HasType curMod k Γ e₂ (.intRange lo₂ hi₂) →
      Interval.sub53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      HasType curMod k Γ (.intSub e₁ e₂) (.intRange iv.lo iv.hi)
  | intMul {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int} {iv : Interval} :
      HasType curMod k Γ e₁ (.intRange lo₁ hi₁) →
      HasType curMod k Γ e₂ (.intRange lo₂ hi₂) →
      Interval.mul53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      HasType curMod k Γ (.intMul e₁ e₂) (.intRange iv.lo iv.hi)
  | intNeg {k : Nat} {Γ : TyCtx} {e₁ : Expr} {lo₁ hi₁ : Int} {iv : Interval} :
      HasType curMod k Γ e₁ (.intRange lo₁ hi₁) →
      Interval.neg53 ⟨lo₁, hi₁⟩ = some iv →
      HasType curMod k Γ (.intNeg e₁) (.intRange iv.lo iv.hi)
  | intSeal {k : Nat} {Γ : TyCtx} {e₁ : Expr} {eLo eHi lo hi : Int} :
      HasType curMod k Γ e₁ (.intRange eLo eHi) →
      Interval.isValid53 ⟨lo, hi⟩ →
      Interval.sub ⟨eLo, eHi⟩ ⟨lo, hi⟩ →
      HasType curMod k Γ (.intSeal lo hi e₁) (.intRange lo hi)
  | intTrySeal {k : Nat} {Γ : TyCtx} {e₁ : Expr} {eLo eHi lo hi : Int} :
      HasType curMod k Γ e₁ (.intRange eLo eHi) →
      Interval.isValid53 ⟨lo, hi⟩ →
      HasType curMod k Γ (.intTrySeal lo hi e₁) (.option (.intRange lo hi))
  | intLt {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int} :
      HasType curMod k Γ e₁ (.intRange lo₁ hi₁) →
      HasType curMod k Γ e₂ (.intRange lo₂ hi₂) →
      HasType curMod k Γ (.intLt e₁ e₂) .bool
  | intLe {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int} :
      HasType curMod k Γ e₁ (.intRange lo₁ hi₁) →
      HasType curMod k Γ e₂ (.intRange lo₂ hi₂) →
      HasType curMod k Γ (.intLe e₁ e₂) .bool
  | intEq {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int} :
      HasType curMod k Γ e₁ (.intRange lo₁ hi₁) →
      HasType curMod k Γ e₂ (.intRange lo₂ hi₂) →
      HasType curMod k Γ (.intEq e₁ e₂) .bool
  | bNot {k : Nat} {Γ : TyCtx} {e₁ : Expr} :
      HasType curMod k Γ e₁ .bool →
      HasType curMod k Γ (.bNot e₁) .bool
  | bAnd {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} :
      HasType curMod k Γ e₁ .bool →
      HasType curMod k Γ e₂ .bool →
      HasType curMod k Γ (.bAnd e₁ e₂) .bool
  | bOr {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} :
      HasType curMod k Γ e₁ .bool →
      HasType curMod k Γ e₂ .bool →
      HasType curMod k Γ (.bOr e₁ e₂) .bool
  | ite {k : Nat} {Γ : TyCtx} {c t f : Expr} {τ : Ty} :
      HasType curMod k Γ c .bool →
      HasType curMod k Γ t τ →
      HasType curMod k Γ f τ →
      HasType curMod k Γ (.ite c t f) τ
  | letE {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasType curMod k Γ e₁ τ₁ →
      HasType curMod k (τ₁ :: Γ) e₂ τ₂ →
      HasType curMod k Γ (.letE e₁ e₂) τ₂
  | pair {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasType curMod k Γ e₁ τ₁ →
      HasType curMod k Γ e₂ τ₂ →
      HasType curMod k Γ (.pair e₁ e₂) (.prod τ₁ τ₂)
  | fst {k : Nat} {Γ : TyCtx} {e₁ : Expr} {τ₁ τ₂ : Ty} :
      HasType curMod k Γ e₁ (.prod τ₁ τ₂) →
      HasType curMod k Γ (.fst e₁) τ₁
  | snd {k : Nat} {Γ : TyCtx} {e₁ : Expr} {τ₁ τ₂ : Ty} :
      HasType curMod k Γ e₁ (.prod τ₁ τ₂) →
      HasType curMod k Γ (.snd e₁) τ₂
  | inl {k : Nat} {Γ : TyCtx} {e₁ : Expr} {τ₁ τ₂ : Ty} :
      HasType curMod k Γ e₁ τ₁ →
      TyWF k τ₂ →
      HasType curMod k Γ (.inl τ₂ e₁) (.sum τ₁ τ₂)
  | inr {k : Nat} {Γ : TyCtx} {e₁ : Expr} {τ₁ τ₂ : Ty} :
      HasType curMod k Γ e₁ τ₂ →
      TyWF k τ₁ →
      HasType curMod k Γ (.inr τ₁ e₁) (.sum τ₁ τ₂)
  | caseSum {k : Nat} {Γ : TyCtx} {s l r : Expr} {τ₁ τ₂ τ : Ty} :
      HasType curMod k Γ s (.sum τ₁ τ₂) →
      HasType curMod k (τ₁ :: Γ) l τ →
      HasType curMod k (τ₂ :: Γ) r τ →
      HasType curMod k Γ (.caseSum s l r) τ
  | listNil {k : Nat} {Γ : TyCtx} {τ : Ty} :
      TyWF k τ →
      HasType curMod k Γ (.listNil τ) (.list τ)
  | listCons {k : Nat} {Γ : TyCtx} {hd tl : Expr} {τ : Ty} :
      HasType curMod k Γ hd τ →
      HasType curMod k Γ tl (.list τ) →
      HasType curMod k Γ (.listCons hd tl) (.list τ)
  | isEmpty {k : Nat} {Γ : TyCtx} {xs : Expr} {τ : Ty} :
      HasType curMod k Γ xs (.list τ) →
      HasType curMod k Γ (.isEmpty xs) .bool
  | listMap {k : Nat} {Γ : TyCtx} {fn xs : Expr} {τ₁ τ₂ : Ty} :
      HasType curMod k Γ fn (.arrow τ₁ τ₂) →
      HasType curMod k Γ xs (.list τ₁) →
      HasType curMod k Γ (.listMap fn xs) (.list τ₂)
  | listFoldl {k : Nat} {Γ : TyCtx} {step init xs : Expr} {τAcc τElem : Ty} :
      HasType curMod k Γ step (.arrow τAcc (.arrow τElem τAcc)) →
      HasType curMod k Γ init τAcc →
      HasType curMod k Γ xs (.list τElem) →
      HasType curMod k Γ (.listFoldl step init xs) τAcc
  | repeatN {k : Nat} {Γ : TyCtx} {nE initE stepE : Expr} {lo hi : Int} {τAcc : Ty} :
      HasType curMod k Γ nE (.intRange lo hi) →
      0 ≤ lo →
      HasType curMod k Γ initE τAcc →
      HasType curMod k Γ stepE (.arrow τAcc τAcc) →
      HasType curMod k Γ (.repeatN nE initE stepE) τAcc
  -- Module-private Sealed constructor: ONLY allowed in the owning module (`owner = curMod`)!
  | sealE {k : Nat} {Γ : TyCtx} {owner : ModuleId} {name : String} {e₁ : Expr} {inner : Ty} :
      owner = curMod →
      HasType curMod k Γ e₁ inner →
      HasType curMod k Γ (.sealE owner name e₁) (.sealed owner name inner)
  -- Runtime-checked Sealed constructor: defined in the owning module (`owner = curMod`),
  -- evaluating `predE : inner → bool` at runtime and returning `Option (Sealed owner name inner)`.
  | trySealE {k : Nat} {Γ : TyCtx} {owner : ModuleId} {name : String}
      {predE e₁ : Expr} {inner : Ty} :
      owner = curMod →
      HasType curMod k Γ predE (.arrow inner .bool) →
      HasType curMod k Γ e₁ inner →
      HasType curMod k Γ (.trySealE owner name predE e₁) (.option (.sealed owner name inner))
  | unsealE {k : Nat} {Γ : TyCtx} {owner : ModuleId} {name : String} {e₁ : Expr} {inner : Ty} :
      HasType curMod k Γ e₁ (.sealed owner name inner) →
      HasType curMod k Γ (.unsealE e₁) inner
  | lam {k : Nat} {Γ : TyCtx} {τ₁ τ₂ : Ty} {body : Expr} :
      TyWF k τ₁ →
      HasType curMod k (τ₁ :: Γ) body τ₂ →
      HasType curMod k Γ (.lam τ₁ body) (.arrow τ₁ τ₂)
  | app {k : Nat} {Γ : TyCtx} {fn arg : Expr} {τ₁ τ₂ : Ty} :
      HasType curMod k Γ fn (.arrow τ₁ τ₂) →
      HasType curMod k Γ arg τ₁ →
      HasType curMod k Γ (.app fn arg) τ₂
  | tlam {k : Nat} {Γ : TyCtx} {body : Expr} {τ : Ty} :
      HasType curMod (k + 1) (shiftCtx Γ) body τ →
      HasType curMod k Γ (.tlam body) (.forallT τ)
  | tapp {k : Nat} {Γ : TyCtx} {e₁ : Expr} {bodyTy σ : Ty} :
      HasType curMod k Γ e₁ (.forallT bodyTy) →
      TyWF k σ →
      HasType curMod k Γ (.tapp e₁ σ) (substTy 0 σ bodyTy)

end SoundTs
