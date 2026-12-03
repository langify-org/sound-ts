import SoundTs.Syntax

/-!
# SoundTs.Typing

Module-ID indexed Mini-TS typing judgment `HasTypeH curMod H k Γ e τ`:
- When `H = none` (`abbrev HasType`), `e` is a standard hole-free Mini-TS expression.
- When `H = some (k₀, Γ₀, τ₀)`, `e` is a typed expression context `C` with holes at `(k₀, Γ₀, τ₀)`.
This single inductive judgment serves BOTH Pillar 1 (Parametricity) and Pillar 4 (Contextual
Equivalence), eliminating the separate 55-constructor `ExprCtx` / `CtxHasType` zipper completely.
-/

namespace SoundTs

/-- Value type context (de Bruijn indexed). -/
abbrev TyCtx := List Ty

/-- Optional context-hole specification `(k₀, Γ₀, τ₀)`. -/
abbrev HoleSpec := Option (Nat × TyCtx × Ty)

/-- Lift every type in `Γ` by 1 when entering a `tlam` binder. -/
def shiftCtx (Γ : TyCtx) : TyCtx :=
  Γ.map shiftTy1

/-- Module-ID & hole-indexed Mini-TS typing judgment. -/
inductive HasTypeH (curMod : ModuleId) (H : HoleSpec) : Nat → TyCtx → Expr → Ty → Prop where
  | hole {k₀ : Nat} {Γ₀ : TyCtx} {τ₀ : Ty} :
      H = some (k₀, Γ₀, τ₀) →
      HasTypeH curMod H k₀ Γ₀ .hole τ₀
  | var {k : Nat} {Γ : TyCtx} {idx : Nat} {τ : Ty} :
      Γ[idx]? = some τ →
      HasTypeH curMod H k Γ (.var idx) τ
  | unitLit {k : Nat} {Γ : TyCtx} :
      HasTypeH curMod H k Γ .unitLit .unit
  | boolLit {k : Nat} {Γ : TyCtx} {b : Bool} :
      HasTypeH curMod H k Γ (.boolLit b) .bool
  | strLit {k : Nat} {Γ : TyCtx} {s : String} :
      HasTypeH curMod H k Γ (.strLit s) .str
  | intLit {k : Nat} {Γ : TyCtx} {n : Int} :
      isSafeInt53 n →
      HasTypeH curMod H k Γ (.intLit n) (.intRange n n)
  | arithBin {k : Nat} {Γ : TyCtx} {op : ArithOp} {e₁ e₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int} {iv : Interval} :
      HasTypeH curMod H k Γ e₁ (.intRange lo₁ hi₁) →
      HasTypeH curMod H k Γ e₂ (.intRange lo₂ hi₂) →
      op.interval53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      HasTypeH curMod H k Γ (.binOp (.arith op) e₁ e₂) (.intRange iv.lo iv.hi)
  | cmpBin {k : Nat} {Γ : TyCtx} {op : CmpOp} {e₁ e₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int} :
      HasTypeH curMod H k Γ e₁ (.intRange lo₁ hi₁) →
      HasTypeH curMod H k Γ e₂ (.intRange lo₂ hi₂) →
      HasTypeH curMod H k Γ (.binOp (.cmp op) e₁ e₂) .bool
  | boolBin {k : Nat} {Γ : TyCtx} {op : BoolOp} {e₁ e₂ : Expr} :
      HasTypeH curMod H k Γ e₁ .bool →
      HasTypeH curMod H k Γ e₂ .bool →
      HasTypeH curMod H k Γ (.binOp (.bool op) e₁ e₂) .bool
  | intNeg {k : Nat} {Γ : TyCtx} {e₁ : Expr} {lo₁ hi₁ : Int} {iv : Interval} :
      HasTypeH curMod H k Γ e₁ (.intRange lo₁ hi₁) →
      Interval.neg53 ⟨lo₁, hi₁⟩ = some iv →
      HasTypeH curMod H k Γ (.unOp .neg e₁) (.intRange iv.lo iv.hi)
  | bNot {k : Nat} {Γ : TyCtx} {e₁ : Expr} :
      HasTypeH curMod H k Γ e₁ .bool →
      HasTypeH curMod H k Γ (.unOp .bNot e₁) .bool
  | intSeal {k : Nat} {Γ : TyCtx} {e₁ : Expr} {eLo eHi lo hi : Int} :
      HasTypeH curMod H k Γ e₁ (.intRange eLo eHi) →
      Interval.isValid53 ⟨lo, hi⟩ →
      Interval.sub ⟨eLo, eHi⟩ ⟨lo, hi⟩ →
      HasTypeH curMod H k Γ (.intSeal lo hi e₁) (.intRange lo hi)
  | ite {k : Nat} {Γ : TyCtx} {c t f : Expr} {τ : Ty} :
      HasTypeH curMod H k Γ c .bool →
      HasTypeH curMod H k Γ t τ →
      HasTypeH curMod H k Γ f τ →
      HasTypeH curMod H k Γ (.ite c t f) τ
  | iteInt {k : Nat} {Γ : TyCtx} {c t f : Expr} {lo₁ hi₁ lo₂ hi₂ : Int} :
      HasTypeH curMod H k Γ c .bool →
      HasTypeH curMod H k Γ t (.intRange lo₁ hi₁) →
      HasTypeH curMod H k Γ f (.intRange lo₂ hi₂) →
      HasTypeH curMod H k Γ (.ite c t f) (.intRange (min lo₁ lo₂) (max hi₁ hi₂))
  | letE {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasTypeH curMod H k Γ e₁ τ₁ →
      HasTypeH curMod H k (τ₁ :: Γ) e₂ τ₂ →
      HasTypeH curMod H k Γ (.letE e₁ e₂) τ₂
  | pair {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasTypeH curMod H k Γ e₁ τ₁ →
      HasTypeH curMod H k Γ e₂ τ₂ →
      HasTypeH curMod H k Γ (.pair e₁ e₂) (.prod τ₁ τ₂)
  | fst {k : Nat} {Γ : TyCtx} {e₁ : Expr} {τ₁ τ₂ : Ty} :
      HasTypeH curMod H k Γ e₁ (.prod τ₁ τ₂) →
      HasTypeH curMod H k Γ (.fst e₁) τ₁
  | snd {k : Nat} {Γ : TyCtx} {e₁ : Expr} {τ₁ τ₂ : Ty} :
      HasTypeH curMod H k Γ e₁ (.prod τ₁ τ₂) →
      HasTypeH curMod H k Γ (.snd e₁) τ₂
  | inl {k : Nat} {Γ : TyCtx} {e₁ : Expr} {τ₁ τ₂ : Ty} :
      HasTypeH curMod H k Γ e₁ τ₁ →
      TyWF k τ₂ →
      HasTypeH curMod H k Γ (.inl τ₂ e₁) (.sum τ₁ τ₂)
  | inr {k : Nat} {Γ : TyCtx} {e₁ : Expr} {τ₁ τ₂ : Ty} :
      HasTypeH curMod H k Γ e₁ τ₂ →
      TyWF k τ₁ →
      HasTypeH curMod H k Γ (.inr τ₁ e₁) (.sum τ₁ τ₂)
  | caseSum {k : Nat} {Γ : TyCtx} {s l r : Expr} {τ₁ τ₂ τ : Ty} :
      HasTypeH curMod H k Γ s (.sum τ₁ τ₂) →
      HasTypeH curMod H k (τ₁ :: Γ) l τ →
      HasTypeH curMod H k (τ₂ :: Γ) r τ →
      HasTypeH curMod H k Γ (.caseSum s l r) τ
  | listNil {k : Nat} {Γ : TyCtx} {τ : Ty} :
      TyWF k τ →
      HasTypeH curMod H k Γ (.listNil τ) (.list τ)
  | listCons {k : Nat} {Γ : TyCtx} {hd tl : Expr} {τ : Ty} :
      HasTypeH curMod H k Γ hd τ →
      HasTypeH curMod H k Γ tl (.list τ) →
      HasTypeH curMod H k Γ (.listCons hd tl) (.list τ)
  | isEmpty {k : Nat} {Γ : TyCtx} {xs : Expr} {τ : Ty} :
      HasTypeH curMod H k Γ xs (.list τ) →
      HasTypeH curMod H k Γ (.isEmpty xs) .bool
  | listMap {k : Nat} {Γ : TyCtx} {fn xs : Expr} {τ₁ τ₂ : Ty} :
      HasTypeH curMod H k Γ fn (.arrow τ₁ τ₂) →
      HasTypeH curMod H k Γ xs (.list τ₁) →
      HasTypeH curMod H k Γ (.listMap fn xs) (.list τ₂)
  | listFoldl {k : Nat} {Γ : TyCtx} {step init xs : Expr} {τAcc τElem : Ty} :
      HasTypeH curMod H k Γ step (.arrow τAcc (.arrow τElem τAcc)) →
      HasTypeH curMod H k Γ init τAcc →
      HasTypeH curMod H k Γ xs (.list τElem) →
      HasTypeH curMod H k Γ (.listFoldl step init xs) τAcc
  | repeatN {k : Nat} {Γ : TyCtx} {nE initE stepE : Expr} {lo hi : Int} {τAcc : Ty} :
      HasTypeH curMod H k Γ nE (.intRange lo hi) →
      0 ≤ lo →
      HasTypeH curMod H k Γ initE τAcc →
      HasTypeH curMod H k Γ stepE (.arrow τAcc τAcc) →
      HasTypeH curMod H k Γ (.repeatN nE initE stepE) τAcc
  -- Module-private Sealed constructor: ONLY allowed in the owning module (`owner = curMod`)!
  | sealE {k : Nat} {Γ : TyCtx} {owner : ModuleId} {name : String} {e₁ : Expr} {inner : Ty} :
      owner = curMod →
      HasTypeH curMod H k Γ e₁ inner →
      HasTypeH curMod H k Γ (.sealE owner name e₁) (.sealed owner name inner)
  | unsealE {k : Nat} {Γ : TyCtx} {owner : ModuleId} {name : String} {e₁ : Expr} {inner : Ty} :
      HasTypeH curMod H k Γ e₁ (.sealed owner name inner) →
      HasTypeH curMod H k Γ (.unsealE e₁) inner
  | lam {k : Nat} {Γ : TyCtx} {τ₁ τ₂ : Ty} {body : Expr} :
      TyWF k τ₁ →
      HasTypeH curMod H k (τ₁ :: Γ) body τ₂ →
      HasTypeH curMod H k Γ (.lam τ₁ body) (.arrow τ₁ τ₂)
  | app {k : Nat} {Γ : TyCtx} {fn arg : Expr} {τ₁ τ₂ : Ty} :
      HasTypeH curMod H k Γ fn (.arrow τ₁ τ₂) →
      HasTypeH curMod H k Γ arg τ₁ →
      HasTypeH curMod H k Γ (.app fn arg) τ₂
  | tlam {k : Nat} {Γ : TyCtx} {body : Expr} {τ : Ty} :
      HasTypeH curMod H (k + 1) (shiftCtx Γ) body τ →
      HasTypeH curMod H k Γ (.tlam body) (.forallT τ)
  | tapp {k : Nat} {Γ : TyCtx} {e₁ : Expr} {bodyTy σ : Ty} :
      HasTypeH curMod H k Γ e₁ (.forallT bodyTy) →
      TyWF k σ →
      HasTypeH curMod H k Γ (.tapp e₁ σ) (substTy0 σ bodyTy)

/-- Standard hole-free Mini-TS typing judgment (`H = none`). -/
abbrev HasType (curMod : ModuleId) : Nat → TyCtx → Expr → Ty → Prop :=
  HasTypeH curMod none

/-- Hole-free well-typed expressions are invariant under `Expr.plug`. -/
theorem plug_eq_self_of_holeFree {curMod : ModuleId} {k : Nat} {Γ : TyCtx} {e : Expr} {τ : Ty}
    (ht : HasType curMod k Γ e τ) (sub : Expr) : e.plug sub = e := by
  induction ht with
  | hole h => cases h
  | var _ | unitLit | boolLit | strLit | intLit _ | listNil _ => rfl
  | arithBin _ _ _ ih1 ih2 | cmpBin _ _ ih1 ih2 | boolBin _ _ ih1 ih2
  | letE _ _ ih1 ih2 | pair _ _ ih1 ih2 | listCons _ _ ih1 ih2
  | listMap _ _ ih1 ih2 | app _ _ ih1 ih2 => simp [Expr.plug, ih1, ih2]
  | intNeg _ _ ih | bNot _ ih | intSeal _ _ _ ih
  | fst _ ih | snd _ ih | inl _ _ ih | inr _ _ ih | isEmpty _ ih
  | sealE _ _ ih | unsealE _ ih | lam _ _ ih | tlam _ ih | tapp _ _ ih => simp [Expr.plug, ih]
  | ite _ _ _ ih1 ih2 ih3 | iteInt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | listFoldl _ _ _ ih1 ih2 ih3 | repeatN _ _ _ _ ih1 ih2 ih3 => simp [Expr.plug, ih1, ih2, ih3]

/-- Plugging a well-typed expression into a typed context preserves typing. -/
theorem plug_hasType {curMod : ModuleId} {k₀ : Nat} {Γ₀ : TyCtx} {τ₀ : Ty}
    {k : Nat} {Γ : TyCtx} {C sub : Expr} {τ : Ty}
    (hC : HasTypeH curMod (some (k₀, Γ₀, τ₀)) k Γ C τ)
    (hsub : HasType curMod k₀ Γ₀ sub τ₀) :
    HasType curMod k Γ (C.plug sub) τ := by
  induction hC with
  | hole h => cases h; exact hsub
  | var h => exact .var h
  | unitLit => exact .unitLit
  | boolLit => exact .boolLit
  | strLit => exact .strLit
  | intLit h => exact .intLit h
  | arithBin _ _ h ih1 ih2 => exact .arithBin ih1 ih2 h
  | cmpBin _ _ ih1 ih2 => exact .cmpBin ih1 ih2
  | boolBin _ _ ih1 ih2 => exact .boolBin ih1 ih2
  | intNeg _ h ih => exact .intNeg ih h
  | bNot _ ih => exact .bNot ih
  | intSeal _ hv hs ih => exact .intSeal ih hv hs
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | iteInt _ _ _ ih1 ih2 ih3 => exact .iteInt ih1 ih2 ih3
  | letE _ _ ih1 ih2 => exact .letE ih1 ih2
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ hw ih => exact .inl ih hw
  | inr _ hw ih => exact .inr ih hw
  | caseSum _ _ _ ih1 ih2 ih3 => exact .caseSum ih1 ih2 ih3
  | listNil hw => exact .listNil hw
  | listCons _ _ ih1 ih2 => exact .listCons ih1 ih2
  | isEmpty _ ih => exact .isEmpty ih
  | listMap _ _ ih1 ih2 => exact .listMap ih1 ih2
  | listFoldl _ _ _ ih1 ih2 ih3 => exact .listFoldl ih1 ih2 ih3
  | repeatN _ hlo _ _ ih1 ih2 ih3 => exact .repeatN ih1 hlo ih2 ih3
  | sealE hown _ ih => exact .sealE hown ih
  | unsealE _ ih => exact .unsealE ih
  | lam hw _ ih => exact .lam hw ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | tlam _ ih => exact .tlam ih
  | tapp _ hw ih => exact .tapp ih hw

/-- Typing is deterministic (`ite` and `iteInt` agree whenever both branches share the same `intRange`). -/
theorem hasType_unique {curMod : ModuleId} {H : HoleSpec} {k : Nat} {Γ : TyCtx} {e : Expr} {τ₁ τ₂ : Ty}
    (h₁ : HasTypeH curMod H k Γ e τ₁) (h₂ : HasTypeH curMod H k Γ e τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | hole hh₁ => cases h₂ with | hole hh₂ => rw [hh₁] at hh₂; cases hh₂; rfl
  | var hv₁ => cases h₂ with | var hv₂ => rw [hv₁] at hv₂; cases hv₂; rfl
  | unitLit => cases h₂; rfl
  | boolLit => cases h₂; rfl
  | strLit => cases h₂; rfl
  | intLit _ => cases h₂; rfl
  | arithBin _ _ hop₁ ih1 ih2 =>
      cases h₂ with | arithBin ha₂ hb₂ hop₂ =>
        cases ih1 ha₂; cases ih2 hb₂; rw [hop₁] at hop₂; cases hop₂; rfl
  | cmpBin _ _ _ _ => cases h₂; rfl
  | boolBin _ _ _ _ => cases h₂; rfl
  | intNeg _ hop₁ ih =>
      cases h₂ with | intNeg ha₂ hop₂ =>
        cases ih ha₂; rw [hop₁] at hop₂; cases hop₂; rfl
  | bNot _ _ => cases h₂; rfl
  | intSeal _ _ _ _ => cases h₂; rfl
  | ite _ _ _ _ iht ihf =>
      cases h₂ with
      | ite _ ht₂ _ => exact iht ht₂
      | iteInt _ ht₂ hf₂ =>
          have h1 := iht ht₂; have h2 := ihf hf₂
          rw [h1] at h2; cases h2
          simp [h1]
  | iteInt _ _ _ _ iht ihf =>
      cases h₂ with
      | ite _ ht₂ hf₂ =>
          have h1 := iht ht₂; have h2 := ihf hf₂
          rw [← h1] at h2; cases h2
          simp [h1]
      | iteInt _ ht₂ hf₂ =>
          cases iht ht₂; cases ihf hf₂; rfl
  | letE _ _ ih1 ih2 =>
      cases h₂ with | letE h1₂ h2₂ => cases ih1 h1₂; exact ih2 h2₂
  | pair _ _ ih1 ih2 =>
      cases h₂ with | pair h1₂ h2₂ => rw [ih1 h1₂, ih2 h2₂]
  | fst _ ih => cases h₂ with | fst h => cases ih h; rfl
  | snd _ ih => cases h₂ with | snd h => cases ih h; rfl
  | inl _ _ ih => cases h₂ with | inl h _ => rw [ih h]
  | inr _ _ ih => cases h₂ with | inr h _ => rw [ih h]
  | caseSum _ _ _ ihs ihl _ =>
      cases h₂ with | caseSum hs₂ hl₂ _ => cases ihs hs₂; exact ihl hl₂
  | listNil _ => cases h₂; rfl
  | listCons _ _ ih1 _ => cases h₂ with | listCons h1 _ => rw [ih1 h1]
  | isEmpty _ _ => cases h₂; rfl
  | listMap _ _ ih1 _ => cases h₂ with | listMap h1 _ => cases ih1 h1; rfl
  | listFoldl _ _ _ _ ih2 _ => cases h₂ with | listFoldl _ h2 _ => exact ih2 h2
  | repeatN _ _ _ _ _ ih2 _ => cases h₂ with | repeatN _ _ h2 _ => exact ih2 h2
  | sealE _ _ ih => cases h₂ with | sealE _ h => rw [ih h]
  | unsealE _ ih => cases h₂ with | unsealE h => cases ih h; rfl
  | lam _ _ ih => cases h₂ with | lam _ h => rw [ih h]
  | app _ _ ih1 _ => cases h₂ with | app h1 _ => cases ih1 h1; rfl
  | tlam _ ih => cases h₂ with | tlam h => rw [ih h]
  | tapp _ _ ih => cases h₂ with | tapp h _ => cases ih h; rfl

/-- Derived typing rule for `Expr.trySealE` (zero primitive typing rule needed!). -/
theorem HasType.trySealE {curMod owner : ModuleId} {name : String} {k : Nat} {Γ : TyCtx}
    {innerTy : Ty} {predE e₁ : Expr}
    (hown : owner = curMod) (hwf : TyWF k innerTy)
    (hp : HasType curMod k Γ predE (.arrow innerTy .bool))
    (he : HasType curMod k Γ e₁ innerTy) :
    HasType curMod k Γ (.trySealE owner name innerTy predE e₁) (.option (.sealed owner name innerTy)) :=
  .app
    (.app
      (.lam ⟨hwf, trivial⟩
        (.lam hwf
          (.ite (.app (.var rfl) (.var rfl))
            (.inr (.sealE hown (.var rfl)) trivial)
            (.inl .unitLit hwf))))
      hp)
    he

end SoundTs
