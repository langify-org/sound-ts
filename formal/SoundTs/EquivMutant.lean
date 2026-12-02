import SoundTs.Parametricity

/-!
# SoundTs.EquivMutant

Pillar 4: Verified local equivalent-mutant elimination with full type preservation and
contextual equivalence (`equiv_mutant_contextual_sound`), strictly restricted to pure Mini-TS
expressions (`Expr`) so side-effect counts in `Effect` can never be erroneously skipped.

Verified local equivalence rules (`isProvablyEquiv`):
1. `min` / `max` comparison flip:
   `if a < b then a else b` ↔ `if a <= b then a else b` (and `then b else a`) via `omega`
2. Boolean De Morgan & double negation simplification:
   `!(a && b)` ↔ `!a || !b`, `!(a || b)` ↔ `!a && !b`, `!!a` → `a`
3. Empty-list fast-path removal:
   `if isEmpty xs then [] else map f xs` → `map f xs`
   `if isEmpty xs then init else foldl step init xs` → `foldl step init xs`
-/

namespace SoundTs

/-- Observable (first-order) types where logical relation `ValRel` implies exact value equality. -/
inductive IsObservableTy : Ty → Prop where
  | unit : IsObservableTy .unit
  | bool : IsObservableTy .bool
  | str  : IsObservableTy .str
  | intRange (lo hi : Int) : IsObservableTy (.intRange lo hi)
  | prod {a b : Ty} : IsObservableTy a → IsObservableTy b → IsObservableTy (.prod a b)
  | sum {a b : Ty} : IsObservableTy a → IsObservableTy b → IsObservableTy (.sum a b)
  | list {a : Ty} : IsObservableTy a → IsObservableTy (.list a)
  | sealed {m : ModuleId} {n : String} {a : Ty} : IsObservableTy a → IsObservableTy (.sealed m n a)

/-- On observable types, `ValRel` collapses to exact runtime value equality `v₁ = v₂`. -/
theorem valRel_eq_of_observable {vis : ModuleId → Prop} {Δ : RelEnv} {τ : Ty}
    (hobs : IsObservableTy τ) :
    ∀ {v₁ v₂ : Val}, ValRel vis Δ τ v₁ v₂ → v₁ = v₂ := by
  induction hobs with
  | unit =>
      intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> first | rfl | cases hr
  | bool =>
      intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> first | (simp [ValRel] at hr; subst hr; rfl) | cases hr
  | str =>
      intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> first | (simp [ValRel] at hr; subst hr; rfl) | cases hr
  | intRange _ _ =>
      intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> first | (simp [ValRel] at hr; rw [hr.1]) | cases hr
  | prod _ _ iha ihb =>
      intro v₁ v₂ hr
      cases v₁ <;> cases v₂ <;> simp only [ValRel] at hr
      · rw [iha hr.1, ihb hr.2]
      all_goals cases hr
  | sum _ _ iha ihb =>
      intro v₁ v₂ hr
      cases v₁ <;> cases v₂ <;> simp only [ValRel] at hr
      · rw [iha hr]
      · rw [ihb hr]
      all_goals cases hr
  | list _ iha =>
      intro v₁ v₂ hr
      cases v₁ <;> cases v₂ <;> simp only [ValRel] at hr
      · congr 1
        induction hr with
        | nil => rfl
        | cons hxy _ ih => rw [iha hxy, ih]
      all_goals cases hr
  | sealed _ iha =>
      intro v₁ v₂ hr
      cases v₁ <;> cases v₂ <;> simp only [ValRel] at hr
      · rcases hr with ⟨h1, h2, h3, h4, _, h6⟩
        rw [h1, h2, h3, h4, iha h6]
      all_goals cases hr

/-- Relational equivalence between two expressions `e₁` and `e₂` at type `τ`. -/
def ExprLogEquiv (Γ : TyCtx) (τ : Ty) (e₁ e₂ : Expr) : Prop :=
  ∀ (Δ : RelEnv) (ρ₁ ρ₂ : ValEnv),
    EnvRel (fun _ => True) Δ Γ ρ₁ ρ₂ →
    ExprRel (fun _ => True) Δ τ ρ₁ ρ₂ e₁ e₂

/-! ### Typed One-Hole Pure Expression Contexts & Full Congruence -/

/-- One-hole pure expression contexts covering all pure Mini-TS constructors. -/
inductive ExprCtx where
  | hole        : ExprCtx
  | intAddL     : ExprCtx → Expr → ExprCtx
  | intAddR     : Expr → ExprCtx → ExprCtx
  | intSubL     : ExprCtx → Expr → ExprCtx
  | intSubR     : Expr → ExprCtx → ExprCtx
  | intMulL     : ExprCtx → Expr → ExprCtx
  | intMulR     : Expr → ExprCtx → ExprCtx
  | intNegC     : ExprCtx → ExprCtx
  | intSealC    : Int → Int → ExprCtx → ExprCtx
  | intTrySealC : Int → Int → ExprCtx → ExprCtx
  | intLtL      : ExprCtx → Expr → ExprCtx
  | intLtR      : Expr → ExprCtx → ExprCtx
  | intLeL      : ExprCtx → Expr → ExprCtx
  | intLeR      : Expr → ExprCtx → ExprCtx
  | intEqL      : ExprCtx → Expr → ExprCtx
  | intEqR      : Expr → ExprCtx → ExprCtx
  | bNotC       : ExprCtx → ExprCtx
  | bAndL       : ExprCtx → Expr → ExprCtx
  | bAndR       : Expr → ExprCtx → ExprCtx
  | bOrL        : ExprCtx → Expr → ExprCtx
  | bOrR        : Expr → ExprCtx → ExprCtx
  | iteC        : ExprCtx → Expr → Expr → ExprCtx
  | iteT        : Expr → ExprCtx → Expr → ExprCtx
  | iteF        : Expr → Expr → ExprCtx → ExprCtx
  | letL        : ExprCtx → Expr → ExprCtx
  | letR        : Expr → ExprCtx → ExprCtx
  | pairL       : ExprCtx → Expr → ExprCtx
  | pairR       : Expr → ExprCtx → ExprCtx
  | fstC        : ExprCtx → ExprCtx
  | sndC        : ExprCtx → ExprCtx
  | inlC        : Ty → ExprCtx → ExprCtx
  | inrC        : Ty → ExprCtx → ExprCtx
  | caseS       : ExprCtx → Expr → Expr → ExprCtx
  | caseL       : Expr → ExprCtx → Expr → ExprCtx
  | caseR       : Expr → Expr → ExprCtx → ExprCtx
  | listConsL   : ExprCtx → Expr → ExprCtx
  | listConsR   : Expr → ExprCtx → ExprCtx
  | isEmptyC    : ExprCtx → ExprCtx
  | listMapF    : ExprCtx → Expr → ExprCtx
  | listMapX    : Expr → ExprCtx → ExprCtx
  | listFoldlS  : ExprCtx → Expr → Expr → ExprCtx
  | listFoldlI  : Expr → ExprCtx → Expr → ExprCtx
  | listFoldlX  : Expr → Expr → ExprCtx → ExprCtx
  | repeatN_N   : ExprCtx → Expr → Expr → ExprCtx
  | repeatN_I   : Expr → ExprCtx → Expr → ExprCtx
  | repeatN_S   : Expr → Expr → ExprCtx → ExprCtx
  | sealC       : ModuleId → String → ExprCtx → ExprCtx
  | trySealP    : ModuleId → String → ExprCtx → Expr → ExprCtx
  | trySealE    : ModuleId → String → Expr → ExprCtx → ExprCtx
  | unsealC     : ExprCtx → ExprCtx
  | lamC        : Ty → ExprCtx → ExprCtx
  | appL        : ExprCtx → Expr → ExprCtx
  | appR        : Expr → ExprCtx → ExprCtx
  | tlamC       : ExprCtx → ExprCtx
  | tappC       : ExprCtx → Ty → ExprCtx
  deriving Repr

/-- Plug expression `e` into the single hole of context `C`. -/
def ExprCtx.fill : ExprCtx → Expr → Expr
  | .hole, e                => e
  | .intAddL c r, e         => .intAdd (c.fill e) r
  | .intAddR l c, e         => .intAdd l (c.fill e)
  | .intSubL c r, e         => .intSub (c.fill e) r
  | .intSubR l c, e         => .intSub l (c.fill e)
  | .intMulL c r, e         => .intMul (c.fill e) r
  | .intMulR l c, e         => .intMul l (c.fill e)
  | .intNegC c, e           => .intNeg (c.fill e)
  | .intSealC lo hi c, e    => .intSeal lo hi (c.fill e)
  | .intTrySealC lo hi c, e => .intTrySeal lo hi (c.fill e)
  | .intLtL c r, e          => .intLt (c.fill e) r
  | .intLtR l c, e          => .intLt l (c.fill e)
  | .intLeL c r, e          => .intLe (c.fill e) r
  | .intLeR l c, e          => .intLe l (c.fill e)
  | .intEqL c r, e          => .intEq (c.fill e) r
  | .intEqR l c, e          => .intEq l (c.fill e)
  | .bNotC c, e             => .bNot (c.fill e)
  | .bAndL c r, e           => .bAnd (c.fill e) r
  | .bAndR l c, e           => .bAnd l (c.fill e)
  | .bOrL c r, e            => .bOr (c.fill e) r
  | .bOrR l c, e            => .bOr l (c.fill e)
  | .iteC c t f, e          => .ite (c.fill e) t f
  | .iteT cond c f, e       => .ite cond (c.fill e) f
  | .iteF cond t c, e       => .ite cond t (c.fill e)
  | .letL c b, e            => .letE (c.fill e) b
  | .letR a c, e            => .letE a (c.fill e)
  | .pairL c r, e           => .pair (c.fill e) r
  | .pairR l c, e           => .pair l (c.fill e)
  | .fstC c, e              => .fst (c.fill e)
  | .sndC c, e              => .snd (c.fill e)
  | .inlC τ c, e            => .inl τ (c.fill e)
  | .inrC τ c, e            => .inr τ (c.fill e)
  | .caseS c l r, e         => .caseSum (c.fill e) l r
  | .caseL s c r, e         => .caseSum s (c.fill e) r
  | .caseR s l c, e         => .caseSum s l (c.fill e)
  | .listConsL c tl, e      => .listCons (c.fill e) tl
  | .listConsR hd c, e      => .listCons hd (c.fill e)
  | .isEmptyC c, e          => .isEmpty (c.fill e)
  | .listMapF c xs, e       => .listMap (c.fill e) xs
  | .listMapX fn c, e       => .listMap fn (c.fill e)
  | .listFoldlS c i xs, e   => .listFoldl (c.fill e) i xs
  | .listFoldlI s c xs, e   => .listFoldl s (c.fill e) xs
  | .listFoldlX s i c, e    => .listFoldl s i (c.fill e)
  | .repeatN_N c i s, e     => .repeatN (c.fill e) i s
  | .repeatN_I n c s, e     => .repeatN n (c.fill e) s
  | .repeatN_S n i c, e     => .repeatN n i (c.fill e)
  | .sealC m n c, e         => .sealE m n (c.fill e)
  | .trySealP m n c x, e    => .trySealE m n (c.fill e) x
  | .trySealE m n p c, e    => .trySealE m n p (c.fill e)
  | .unsealC c, e           => .unsealE (c.fill e)
  | .lamC τ c, e            => .lam τ (c.fill e)
  | .appL c a, e            => .app (c.fill e) a
  | .appR f c, e            => .app f (c.fill e)
  | .tlamC c, e             => .tlam (c.fill e)
  | .tappC c σ, e           => .tapp (c.fill e) σ

/-- Typing judgment for one-hole contexts: `C` maps a hole `(k₀, Γ₀, τ₀)` to `(k₁, Γ₁, τ₁)`. -/
inductive CtxHasType (curMod : ModuleId) (k₀ : Nat) (Γ₀ : TyCtx) (τ₀ : Ty) :
    Nat → TyCtx → ExprCtx → Ty → Prop where
  | hole :
      CtxHasType curMod k₀ Γ₀ τ₀ k₀ Γ₀ .hole τ₀
  | intAddL {k Γ c r lo₁ hi₁ lo₂ hi₂ iv} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₁ hi₁) →
      HasType curMod k Γ r (.intRange lo₂ hi₂) →
      Interval.add53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intAddL c r) (.intRange iv.lo iv.hi)
  | intAddR {k Γ l c lo₁ hi₁ lo₂ hi₂ iv} :
      HasType curMod k Γ l (.intRange lo₁ hi₁) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₂ hi₂) →
      Interval.add53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intAddR l c) (.intRange iv.lo iv.hi)
  | intSubL {k Γ c r lo₁ hi₁ lo₂ hi₂ iv} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₁ hi₁) →
      HasType curMod k Γ r (.intRange lo₂ hi₂) →
      Interval.sub53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intSubL c r) (.intRange iv.lo iv.hi)
  | intSubR {k Γ l c lo₁ hi₁ lo₂ hi₂ iv} :
      HasType curMod k Γ l (.intRange lo₁ hi₁) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₂ hi₂) →
      Interval.sub53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intSubR l c) (.intRange iv.lo iv.hi)
  | intMulL {k Γ c r lo₁ hi₁ lo₂ hi₂ iv} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₁ hi₁) →
      HasType curMod k Γ r (.intRange lo₂ hi₂) →
      Interval.mul53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intMulL c r) (.intRange iv.lo iv.hi)
  | intMulR {k Γ l c lo₁ hi₁ lo₂ hi₂ iv} :
      HasType curMod k Γ l (.intRange lo₁ hi₁) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₂ hi₂) →
      Interval.mul53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intMulR l c) (.intRange iv.lo iv.hi)
  | intNegC {k Γ c lo₁ hi₁ iv} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₁ hi₁) →
      Interval.neg53 ⟨lo₁, hi₁⟩ = some iv →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intNegC c) (.intRange iv.lo iv.hi)
  | intSealC {k Γ c eLo eHi lo hi} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange eLo eHi) →
      Interval.isValid53 ⟨lo, hi⟩ →
      Interval.sub ⟨eLo, eHi⟩ ⟨lo, hi⟩ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intSealC lo hi c) (.intRange lo hi)
  | intTrySealC {k Γ c eLo eHi lo hi} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange eLo eHi) →
      Interval.isValid53 ⟨lo, hi⟩ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intTrySealC lo hi c) (.option (.intRange lo hi))
  | intLtL {k Γ c r lo₁ hi₁ lo₂ hi₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₁ hi₁) →
      HasType curMod k Γ r (.intRange lo₂ hi₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intLtL c r) .bool
  | intLtR {k Γ l c lo₁ hi₁ lo₂ hi₂} :
      HasType curMod k Γ l (.intRange lo₁ hi₁) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₂ hi₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intLtR l c) .bool
  | intLeL {k Γ c r lo₁ hi₁ lo₂ hi₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₁ hi₁) →
      HasType curMod k Γ r (.intRange lo₂ hi₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intLeL c r) .bool
  | intLeR {k Γ l c lo₁ hi₁ lo₂ hi₂} :
      HasType curMod k Γ l (.intRange lo₁ hi₁) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₂ hi₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intLeR l c) .bool
  | intEqL {k Γ c r lo₁ hi₁ lo₂ hi₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₁ hi₁) →
      HasType curMod k Γ r (.intRange lo₂ hi₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intEqL c r) .bool
  | intEqR {k Γ l c lo₁ hi₁ lo₂ hi₂} :
      HasType curMod k Γ l (.intRange lo₁ hi₁) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo₂ hi₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.intEqR l c) .bool
  | bNotC {k Γ c} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c .bool →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.bNotC c) .bool
  | bAndL {k Γ c r} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c .bool →
      HasType curMod k Γ r .bool →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.bAndL c r) .bool
  | bAndR {k Γ l c} :
      HasType curMod k Γ l .bool →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c .bool →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.bAndR l c) .bool
  | bOrL {k Γ c r} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c .bool →
      HasType curMod k Γ r .bool →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.bOrL c r) .bool
  | bOrR {k Γ l c} :
      HasType curMod k Γ l .bool →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c .bool →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.bOrR l c) .bool
  | iteC {k Γ c t f τ} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c .bool →
      HasType curMod k Γ t τ →
      HasType curMod k Γ f τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.iteC c t f) τ
  | iteT {k Γ cond c f τ} :
      HasType curMod k Γ cond .bool →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τ →
      HasType curMod k Γ f τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.iteT cond c f) τ
  | iteF {k Γ cond t c τ} :
      HasType curMod k Γ cond .bool →
      HasType curMod k Γ t τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.iteF cond t c) τ
  | letL {k Γ c b τ₁ τ₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τ₁ →
      HasType curMod k (τ₁ :: Γ) b τ₂ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.letL c b) τ₂
  | letR {k Γ a c τ₁ τ₂} :
      HasType curMod k Γ a τ₁ →
      CtxHasType curMod k₀ Γ₀ τ₀ k (τ₁ :: Γ) c τ₂ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.letR a c) τ₂
  | pairL {k Γ c r τ₁ τ₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τ₁ →
      HasType curMod k Γ r τ₂ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.pairL c r) (.prod τ₁ τ₂)
  | pairR {k Γ l c τ₁ τ₂} :
      HasType curMod k Γ l τ₁ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τ₂ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.pairR l c) (.prod τ₁ τ₂)
  | fstC {k Γ c τ₁ τ₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.prod τ₁ τ₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.fstC c) τ₁
  | sndC {k Γ c τ₁ τ₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.prod τ₁ τ₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.sndC c) τ₂
  | inlC {k Γ c τ₁ τ₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τ₁ →
      TyWF k τ₂ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.inlC τ₂ c) (.sum τ₁ τ₂)
  | inrC {k Γ c τ₁ τ₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τ₂ →
      TyWF k τ₁ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.inrC τ₁ c) (.sum τ₁ τ₂)
  | caseS {k Γ c l r τ₁ τ₂ τ} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.sum τ₁ τ₂) →
      HasType curMod k (τ₁ :: Γ) l τ →
      HasType curMod k (τ₂ :: Γ) r τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.caseS c l r) τ
  | caseL {k Γ s c r τ₁ τ₂ τ} :
      HasType curMod k Γ s (.sum τ₁ τ₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k (τ₁ :: Γ) c τ →
      HasType curMod k (τ₂ :: Γ) r τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.caseL s c r) τ
  | caseR {k Γ s l c τ₁ τ₂ τ} :
      HasType curMod k Γ s (.sum τ₁ τ₂) →
      HasType curMod k (τ₁ :: Γ) l τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k (τ₂ :: Γ) c τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.caseR s l c) τ
  | listConsL {k Γ c tl τ} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τ →
      HasType curMod k Γ tl (.list τ) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.listConsL c tl) (.list τ)
  | listConsR {k Γ hd c τ} :
      HasType curMod k Γ hd τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.list τ) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.listConsR hd c) (.list τ)
  | isEmptyC {k Γ c τ} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.list τ) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.isEmptyC c) .bool
  | listMapF {k Γ c xs τ₁ τ₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.arrow τ₁ τ₂) →
      HasType curMod k Γ xs (.list τ₁) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.listMapF c xs) (.list τ₂)
  | listMapX {k Γ fn c τ₁ τ₂} :
      HasType curMod k Γ fn (.arrow τ₁ τ₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.list τ₁) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.listMapX fn c) (.list τ₂)
  | listFoldlS {k Γ c init xs τAcc τElem} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.arrow τAcc (.arrow τElem τAcc)) →
      HasType curMod k Γ init τAcc →
      HasType curMod k Γ xs (.list τElem) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.listFoldlS c init xs) τAcc
  | listFoldlI {k Γ step c xs τAcc τElem} :
      HasType curMod k Γ step (.arrow τAcc (.arrow τElem τAcc)) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τAcc →
      HasType curMod k Γ xs (.list τElem) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.listFoldlI step c xs) τAcc
  | listFoldlX {k Γ step init c τAcc τElem} :
      HasType curMod k Γ step (.arrow τAcc (.arrow τElem τAcc)) →
      HasType curMod k Γ init τAcc →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.list τElem) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.listFoldlX step init c) τAcc
  | repeatN_N {k Γ c initE stepE lo hi τAcc} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.intRange lo hi) →
      0 ≤ lo →
      HasType curMod k Γ initE τAcc →
      HasType curMod k Γ stepE (.arrow τAcc τAcc) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.repeatN_N c initE stepE) τAcc
  | repeatN_I {k Γ nE c stepE lo hi τAcc} :
      HasType curMod k Γ nE (.intRange lo hi) →
      0 ≤ lo →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τAcc →
      HasType curMod k Γ stepE (.arrow τAcc τAcc) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.repeatN_I nE c stepE) τAcc
  | repeatN_S {k Γ nE initE c lo hi τAcc} :
      HasType curMod k Γ nE (.intRange lo hi) →
      0 ≤ lo →
      HasType curMod k Γ initE τAcc →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.arrow τAcc τAcc) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.repeatN_S nE initE c) τAcc
  | sealC {k Γ owner name c inner} :
      owner = curMod →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c inner →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.sealC owner name c) (.sealed owner name inner)
  | trySealP {k Γ owner name c e₁ inner} :
      owner = curMod →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.arrow inner .bool) →
      HasType curMod k Γ e₁ inner →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.trySealP owner name c e₁) (.option (.sealed owner name inner))
  | trySealE {k Γ owner name predE c inner} :
      owner = curMod →
      HasType curMod k Γ predE (.arrow inner .bool) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c inner →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.trySealE owner name predE c) (.option (.sealed owner name inner))
  | unsealC {k Γ owner name c inner} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.sealed owner name inner) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.unsealC c) inner
  | lamC {k Γ τ₁ τ₂ c} :
      TyWF k τ₁ →
      CtxHasType curMod k₀ Γ₀ τ₀ k (τ₁ :: Γ) c τ₂ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.lamC τ₁ c) (.arrow τ₁ τ₂)
  | appL {k Γ c arg τ₁ τ₂} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.arrow τ₁ τ₂) →
      HasType curMod k Γ arg τ₁ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.appL c arg) τ₂
  | appR {k Γ fn c τ₁ τ₂} :
      HasType curMod k Γ fn (.arrow τ₁ τ₂) →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c τ₁ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.appR fn c) τ₂
  | tlamC {k Γ c τ} :
      CtxHasType curMod k₀ Γ₀ τ₀ (k + 1) (shiftCtx Γ) c τ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.tlamC c) (.forallT τ)
  | tappC {k Γ c bodyTy σ} :
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ c (.forallT bodyTy) →
      TyWF k σ →
      CtxHasType curMod k₀ Γ₀ τ₀ k Γ (.tappC c σ) (substTy 0 σ bodyTy)

/-- Filling a typed context with a well-typed expression preserves typing. -/
theorem ctxHasType_fill {curMod k₀ Γ₀ τ₀ k Γ C τ e}
    (hC : CtxHasType curMod k₀ Γ₀ τ₀ k Γ C τ)
    (he : HasType curMod k₀ Γ₀ e τ₀) :
    HasType curMod k Γ (C.fill e) τ := by
  induction hC with
  | hole => exact he
  | intAddL _ hr h ih => exact .intAdd ih hr h
  | intAddR hl _ h ih => exact .intAdd hl ih h
  | intSubL _ hr h ih => exact .intSub ih hr h
  | intSubR hl _ h ih => exact .intSub hl ih h
  | intMulL _ hr h ih => exact .intMul ih hr h
  | intMulR hl _ h ih => exact .intMul hl ih h
  | intNegC _ h ih => exact .intNeg ih h
  | intSealC _ hv hs ih => exact .intSeal ih hv hs
  | intTrySealC _ hv ih => exact .intTrySeal ih hv
  | intLtL _ hr ih => exact .intLt ih hr
  | intLtR hl _ ih => exact .intLt hl ih
  | intLeL _ hr ih => exact .intLe ih hr
  | intLeR hl _ ih => exact .intLe hl ih
  | intEqL _ hr ih => exact .intEq ih hr
  | intEqR hl _ ih => exact .intEq hl ih
  | bNotC _ ih => exact .bNot ih
  | bAndL _ hr ih => exact .bAnd ih hr
  | bAndR hl _ ih => exact .bAnd hl ih
  | bOrL _ hr ih => exact .bOr ih hr
  | bOrR hl _ ih => exact .bOr hl ih
  | iteC _ ht hf ih => exact .ite ih ht hf
  | iteT hc _ hf ih => exact .ite hc ih hf
  | iteF hc ht _ ih => exact .ite hc ht ih
  | letL _ hb ih => exact .letE ih hb
  | letR ha _ ih => exact .letE ha ih
  | pairL _ hr ih => exact .pair ih hr
  | pairR hl _ ih => exact .pair hl ih
  | fstC _ ih => exact .fst ih
  | sndC _ ih => exact .snd ih
  | inlC _ hw ih => exact .inl ih hw
  | inrC _ hw ih => exact .inr ih hw
  | caseS _ hl hr ih => exact .caseSum ih hl hr
  | caseL hs _ hr ih => exact .caseSum hs ih hr
  | caseR hs hl _ ih => exact .caseSum hs hl ih
  | listConsL _ htl ih => exact .listCons ih htl
  | listConsR hhd _ ih => exact .listCons hhd ih
  | isEmptyC _ ih => exact .isEmpty ih
  | listMapF _ hxs ih => exact .listMap ih hxs
  | listMapX hfn _ ih => exact .listMap hfn ih
  | listFoldlS _ hi hx ih => exact .listFoldl ih hi hx
  | listFoldlI hs _ hx ih => exact .listFoldl hs ih hx
  | listFoldlX hs hi _ ih => exact .listFoldl hs hi ih
  | repeatN_N _ hlo hi hs ih => exact .repeatN ih hlo hi hs
  | repeatN_I hn hlo _ hs ih => exact .repeatN hn hlo ih hs
  | repeatN_S hn hlo hi _ ih => exact .repeatN hn hlo hi ih
  | sealC hown _ ih => exact .sealE hown ih
  | trySealP hown _ hx ih => exact .trySealE hown ih hx
  | trySealE hown hp _ ih => exact .trySealE hown hp ih
  | unsealC _ ih => exact .unsealE ih
  | lamC hw _ ih => exact .lam hw ih
  | appL _ ha ih => exact .app ih ha
  | appR hf _ ih => exact .app hf ih
  | tlamC _ ih => exact .tlam ih
  | tappC _ hw ih => exact .tapp ih hw

/-! ### Clean Congruence Combinators for `ExprRel` -/

private theorem extractIntRel {Δ : RelEnv} {lo hi : Int} {ρ₁ ρ₂ : ValEnv} {e₁ e₂ : Expr}
    (h : ExprRel (fun _ => True) Δ (.intRange lo hi) ρ₁ ρ₂ e₁ e₂) :
    ∃ (f₁ f₂ : Nat) (n : Int),
      eval f₁ ρ₁ e₁ = .ok (.int n) ∧
      eval f₂ ρ₂ e₂ = .ok (.int n) ∧
      lo ≤ n ∧ n ≤ hi ∧ isSafeInt53 n := by
  rcases h with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  cases v₁ with
  | int a₁ =>
      cases v₂ with
      | int a₂ =>
          rcases hv with ⟨rfl, h1, h2, h3⟩
          exact ⟨f₁, f₂, a₁, hf₁, hf₂, h1, h2, h3⟩
      | _ => cases hv
  | _ => cases hv

private theorem extractBoolRel {Δ : RelEnv} {ρ₁ ρ₂ : ValEnv} {e₁ e₂ : Expr}
    (h : ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ e₁ e₂) :
    ∃ (f₁ f₂ : Nat) (b : Bool),
      eval f₁ ρ₁ e₁ = .ok (.bool b) ∧
      eval f₂ ρ₂ e₂ = .ok (.bool b) := by
  rcases h with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  cases v₁ with
  | bool b₁ =>
      cases v₂ with
      | bool b₂ =>
          cases hv
          exact ⟨f₁, f₂, b₁, hf₁, hf₂⟩
      | _ => cases hv
  | _ => cases hv

private theorem extractListRel {Δ : RelEnv} {τ : Ty} {ρ₁ ρ₂ : ValEnv} {e₁ e₂ : Expr}
    (h : ExprRel (fun _ => True) Δ (.list τ) ρ₁ ρ₂ e₁ e₂) :
    ∃ (f₁ f₂ : Nat) (xs₁ xs₂ : List Val),
      eval f₁ ρ₁ e₁ = .ok (.list xs₁) ∧
      eval f₂ ρ₂ e₂ = .ok (.list xs₂) ∧
      ListRel (ValRel (fun _ => True) Δ τ) xs₁ xs₂ := by
  rcases h with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  cases v₁ with
  | list xs₁ =>
      cases v₂ with
      | list xs₂ => exact ⟨f₁, f₂, xs₁, xs₂, hf₁, hf₂, hv⟩
      | _ => cases hv
  | _ => cases hv

private theorem extractClosRel {Δ : RelEnv} {τ₁ τ₂ : Ty} {ρ₁ ρ₂ : ValEnv} {e₁ e₂ : Expr}
    (h : ExprRel (fun _ => True) Δ (.arrow τ₁ τ₂) ρ₁ ρ₂ e₁ e₂) :
    ∃ (f₁ f₂ : Nat) (cEnv₁ cEnv₂ : ValEnv) (cBody₁ cBody₂ : Expr),
      eval f₁ ρ₁ e₁ = .ok (.clos cEnv₁ cBody₁) ∧
      eval f₂ ρ₂ e₂ = .ok (.clos cEnv₂ cBody₂) ∧
      (∀ a₁ a₂, ValRel (fun _ => True) Δ τ₁ a₁ a₂ →
        ExprRel (fun _ => True) Δ τ₂ (a₁ :: cEnv₁) (a₂ :: cEnv₂) cBody₁ cBody₂) := by
  rcases h with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  cases v₁ with
  | clos cEnv₁ cBody₁ =>
      cases v₂ with
      | clos cEnv₂ cBody₂ => exact ⟨f₁, f₂, cEnv₁, cEnv₂, cBody₁, cBody₂, hf₁, hf₂, hv⟩
      | _ => cases hv
  | _ => cases hv

private theorem envRel_shiftCtx_eq {Δ : RelEnv} {R : Rel} {Γ : TyCtx} {ρ₁ ρ₂ : ValEnv}
    (henv : EnvRel (fun _ => True) Δ Γ ρ₁ ρ₂) :
    EnvRel (fun _ => True) (consRel R Δ) (shiftCtx Γ) ρ₁ ρ₂ := by
  induction Γ generalizing ρ₁ ρ₂ with
  | nil =>
      cases ρ₁ with
      | nil => cases ρ₂ with | nil => trivial | cons _ _ => cases henv
      | cons _ _ => cases henv
  | cons τ Γ ih =>
      cases ρ₁ with
      | nil => cases henv
      | cons v₁ ρ₁ =>
          cases ρ₂ with
          | nil => cases henv
          | cons v₂ ρ₂ => exact ⟨(valRel_shiftTy Δ R 0 τ v₁ v₂).mpr henv.1, ih henv.2⟩

private theorem evalListMap_rel_ctx {Δ : RelEnv} {τ₁ τ₂ : Ty}
    {cEnv₁ cEnv₂ : ValEnv} {cBody₁ cBody₂ : Expr}
    (hfn : ∀ a₁ a₂, ValRel (fun _ => True) Δ τ₁ a₁ a₂ →
      ExprRel (fun _ => True) Δ τ₂ (a₁ :: cEnv₁) (a₂ :: cEnv₂) cBody₁ cBody₂)
    {xs₁ xs₂ : List Val} (hxs : ListRel (ValRel (fun _ => True) Δ τ₁) xs₁ xs₂) :
    ∃ (f₁ f₂ : Nat) (ys₁ ys₂ : List Val),
      evalListMap (eval f₁) cEnv₁ cBody₁ xs₁ = .ok (.list ys₁) ∧
      evalListMap (eval f₂) cEnv₂ cBody₂ xs₂ = .ok (.list ys₂) ∧
      ListRel (ValRel (fun _ => True) Δ τ₂) ys₁ ys₂ := by
  induction hxs with
  | nil => exact ⟨0, 0, [], [], rfl, rfl, .nil⟩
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

private theorem evalListFoldl_rel_ctx {Δ : RelEnv} {τAcc τElem : Ty}
    {cEnv₁ cEnv₂ : ValEnv} {cBody₁ cBody₂ : Expr}
    (hstep : ∀ acc₁ acc₂, ValRel (fun _ => True) Δ τAcc acc₁ acc₂ →
      ExprRel (fun _ => True) Δ (.arrow τElem τAcc) (acc₁ :: cEnv₁) (acc₂ :: cEnv₂) cBody₁ cBody₂)
    {xs₁ xs₂ : List Val} (hxs : ListRel (ValRel (fun _ => True) Δ τElem) xs₁ xs₂) :
    ∀ {acc₁ acc₂ : Val}, ValRel (fun _ => True) Δ τAcc acc₁ acc₂ →
      ∃ (f₁ f₂ : Nat) (r₁ r₂ : Val),
        evalListFoldl (eval f₁) cEnv₁ cBody₁ acc₁ xs₁ = .ok r₁ ∧
        evalListFoldl (eval f₂) cEnv₂ cBody₂ acc₂ xs₂ = .ok r₂ ∧
        ValRel (fun _ => True) Δ τAcc r₁ r₂ := by
  induction hxs with
  | nil => intro acc₁ acc₂ hacc; exact ⟨0, 0, acc₁, acc₂, rfl, rfl, hacc⟩
  | cons hxy _ ih =>
      intro acc₁ acc₂ hacc
      rcases extractClosRel (hstep acc₁ acc₂ hacc) with
        ⟨fa₁, fa₂, sEnv₁, sEnv₂, sBody₁, sBody₂, hfa₁, hfa₂, hfn⟩
      rcases hfn _ _ hxy with ⟨fb₁, fb₂, acc₁', acc₂', hfb₁, hfb₂, hacc'⟩
      rcases ih hacc' with ⟨fc₁, fc₂, r₁, r₂, hfc₁, hfc₂, hr⟩
      let m₁ := max fa₁ (max fb₁ fc₁)
      let m₂ := max fa₂ (max fb₂ fc₂)
      have ha₁ : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfa₁
      have ha₂ : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfa₂
      have hb₁ : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfb₁
      have hb₂ : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfb₂
      have hc₁ : evalListFoldl (eval m₁) _ _ _ _ = .ok _ :=
        evalListFoldl_mono (fun _ _ _ h => eval_mono (by omega) h) hfc₁
      have hc₂ : evalListFoldl (eval m₂) _ _ _ _ = .ok _ :=
        evalListFoldl_mono (fun _ _ _ h => eval_mono (by omega) h) hfc₂
      refine ⟨m₁, m₂, r₁, r₂, ?_, ?_, hr⟩
      · simp [evalListFoldl, ha₁, hb₁, hc₁, EvalResult.andThen]
      · simp [evalListFoldl, ha₂, hb₂, hc₂, EvalResult.andThen]

private theorem evalRepeat_rel_ctx {Δ : RelEnv} {τAcc : Ty}
    {cEnv₁ cEnv₂ : ValEnv} {cBody₁ cBody₂ : Expr}
    (hstep : ∀ acc₁ acc₂, ValRel (fun _ => True) Δ τAcc acc₁ acc₂ →
      ExprRel (fun _ => True) Δ τAcc (acc₁ :: cEnv₁) (acc₂ :: cEnv₂) cBody₁ cBody₂)
    (n : Nat) :
    ∀ {acc₁ acc₂ : Val}, ValRel (fun _ => True) Δ τAcc acc₁ acc₂ →
      ∃ (f₁ f₂ : Nat) (r₁ r₂ : Val),
        evalRepeat (eval f₁) cEnv₁ cBody₁ n acc₁ = .ok r₁ ∧
        evalRepeat (eval f₂) cEnv₂ cBody₂ n acc₂ = .ok r₂ ∧
        ValRel (fun _ => True) Δ τAcc r₁ r₂ := by
  induction n with
  | zero => intro acc₁ acc₂ hacc; exact ⟨0, 0, acc₁, acc₂, rfl, rfl, hacc⟩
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

private theorem intAdd_congr {Δ : RelEnv} {e₁ e₂ d₁ d₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int}
    {iv : Interval} {ρ₁ ρ₂ : ValEnv}
    (h1 : ExprRel (fun _ => True) Δ (.intRange lo₁ hi₁) ρ₁ ρ₂ e₁ e₂)
    (h2 : ExprRel (fun _ => True) Δ (.intRange lo₂ hi₂) ρ₁ ρ₂ d₁ d₂)
    (hop : Interval.add53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv) :
    ExprRel (fun _ => True) Δ (.intRange iv.lo iv.hi) ρ₁ ρ₂ (.intAdd e₁ d₁) (.intAdd e₂ d₂) := by
  rcases extractIntRel h1 with ⟨f₁, f₂, a, hf₁, hf₂, ha1, ha2, _⟩
  rcases extractIntRel h2 with ⟨g₁, g₂, b, hg₁, hg₂, hb1, hb2, _⟩
  simp only [Interval.add53] at hop
  split at hop
  · rename_i hval; injection hop with hiv; subst hiv
    have hvalid : (Interval.add ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩).isValid53 := (Interval.isValid53Bool_iff _).mp hval
    have hcont : (Interval.add ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩).contains (a + b) :=
      Interval.add_contains (a := ⟨lo₁, hi₁⟩) (b := ⟨lo₂, hi₂⟩) ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    have hsafe := Interval.contains_safe53 hvalid hcont
    have hsb := (isSafeInt53Bool_iff _).mpr hsafe
    have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
    have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
    have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
    have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
    exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .int (a + b), .int (a + b),
           by simp [eval, hm1a, hm1b, EvalResult.andThen, checkInt53, hsb],
           by simp [eval, hm2a, hm2b, EvalResult.andThen, checkInt53, hsb],
           ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
  · cases hop

private theorem intSub_congr {Δ : RelEnv} {e₁ e₂ d₁ d₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int}
    {iv : Interval} {ρ₁ ρ₂ : ValEnv}
    (h1 : ExprRel (fun _ => True) Δ (.intRange lo₁ hi₁) ρ₁ ρ₂ e₁ e₂)
    (h2 : ExprRel (fun _ => True) Δ (.intRange lo₂ hi₂) ρ₁ ρ₂ d₁ d₂)
    (hop : Interval.sub53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv) :
    ExprRel (fun _ => True) Δ (.intRange iv.lo iv.hi) ρ₁ ρ₂ (.intSub e₁ d₁) (.intSub e₂ d₂) := by
  rcases extractIntRel h1 with ⟨f₁, f₂, a, hf₁, hf₂, ha1, ha2, _⟩
  rcases extractIntRel h2 with ⟨g₁, g₂, b, hg₁, hg₂, hb1, hb2, _⟩
  simp only [Interval.sub53] at hop
  split at hop
  · rename_i hval; injection hop with hiv; subst hiv
    have hvalid : (Interval.subOp ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩).isValid53 := (Interval.isValid53Bool_iff _).mp hval
    have hcont : (Interval.subOp ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩).contains (a - b) :=
      Interval.subOp_contains (a := ⟨lo₁, hi₁⟩) (b := ⟨lo₂, hi₂⟩) ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    have hsafe := Interval.contains_safe53 hvalid hcont
    have hsb := (isSafeInt53Bool_iff _).mpr hsafe
    have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
    have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
    have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
    have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
    exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .int (a - b), .int (a - b),
           by simp [eval, hm1a, hm1b, EvalResult.andThen, checkInt53, hsb],
           by simp [eval, hm2a, hm2b, EvalResult.andThen, checkInt53, hsb],
           ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
  · cases hop

private theorem intMul_congr {Δ : RelEnv} {e₁ e₂ d₁ d₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int}
    {iv : Interval} {ρ₁ ρ₂ : ValEnv}
    (h1 : ExprRel (fun _ => True) Δ (.intRange lo₁ hi₁) ρ₁ ρ₂ e₁ e₂)
    (h2 : ExprRel (fun _ => True) Δ (.intRange lo₂ hi₂) ρ₁ ρ₂ d₁ d₂)
    (hop : Interval.mul53 ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩ = some iv) :
    ExprRel (fun _ => True) Δ (.intRange iv.lo iv.hi) ρ₁ ρ₂ (.intMul e₁ d₁) (.intMul e₂ d₂) := by
  rcases extractIntRel h1 with ⟨f₁, f₂, a, hf₁, hf₂, ha1, ha2, _⟩
  rcases extractIntRel h2 with ⟨g₁, g₂, b, hg₁, hg₂, hb1, hb2, _⟩
  simp only [Interval.mul53] at hop
  split at hop
  · rename_i hval; injection hop with hiv; subst hiv
    have hvalid : (Interval.mul ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩).isValid53 := (Interval.isValid53Bool_iff _).mp hval
    have hcont : (Interval.mul ⟨lo₁, hi₁⟩ ⟨lo₂, hi₂⟩).contains (a * b) :=
      Interval.mul_contains (a := ⟨lo₁, hi₁⟩) (b := ⟨lo₂, hi₂⟩) ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    have hsafe := Interval.contains_safe53 hvalid hcont
    have hsb := (isSafeInt53Bool_iff _).mpr hsafe
    have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
    have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
    have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
    have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
    exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .int (a * b), .int (a * b),
           by simp [eval, hm1a, hm1b, EvalResult.andThen, checkInt53, hsb],
           by simp [eval, hm2a, hm2b, EvalResult.andThen, checkInt53, hsb],
           ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
  · cases hop

private theorem intLt_congr {Δ : RelEnv} {e₁ e₂ d₁ d₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int}
    {ρ₁ ρ₂ : ValEnv}
    (h1 : ExprRel (fun _ => True) Δ (.intRange lo₁ hi₁) ρ₁ ρ₂ e₁ e₂)
    (h2 : ExprRel (fun _ => True) Δ (.intRange lo₂ hi₂) ρ₁ ρ₂ d₁ d₂) :
    ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ (.intLt e₁ d₁) (.intLt e₂ d₂) := by
  rcases extractIntRel h1 with ⟨f₁, f₂, a, hf₁, hf₂, _, _, _⟩
  rcases extractIntRel h2 with ⟨g₁, g₂, b, hg₁, hg₂, _, _, _⟩
  have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
  have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
  have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
  have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
  exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .bool (decide (a < b)), .bool (decide (a < b)),
         by simp [eval, hm1a, hm1b, EvalResult.andThen],
         by simp [eval, hm2a, hm2b, EvalResult.andThen], rfl⟩

private theorem intLe_congr {Δ : RelEnv} {e₁ e₂ d₁ d₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int}
    {ρ₁ ρ₂ : ValEnv}
    (h1 : ExprRel (fun _ => True) Δ (.intRange lo₁ hi₁) ρ₁ ρ₂ e₁ e₂)
    (h2 : ExprRel (fun _ => True) Δ (.intRange lo₂ hi₂) ρ₁ ρ₂ d₁ d₂) :
    ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ (.intLe e₁ d₁) (.intLe e₂ d₂) := by
  rcases extractIntRel h1 with ⟨f₁, f₂, a, hf₁, hf₂, _, _, _⟩
  rcases extractIntRel h2 with ⟨g₁, g₂, b, hg₁, hg₂, _, _, _⟩
  have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
  have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
  have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
  have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
  exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .bool (decide (a ≤ b)), .bool (decide (a ≤ b)),
         by simp [eval, hm1a, hm1b, EvalResult.andThen],
         by simp [eval, hm2a, hm2b, EvalResult.andThen], rfl⟩

private theorem intEq_congr {Δ : RelEnv} {e₁ e₂ d₁ d₂ : Expr} {lo₁ hi₁ lo₂ hi₂ : Int}
    {ρ₁ ρ₂ : ValEnv}
    (h1 : ExprRel (fun _ => True) Δ (.intRange lo₁ hi₁) ρ₁ ρ₂ e₁ e₂)
    (h2 : ExprRel (fun _ => True) Δ (.intRange lo₂ hi₂) ρ₁ ρ₂ d₁ d₂) :
    ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ (.intEq e₁ d₁) (.intEq e₂ d₂) := by
  rcases extractIntRel h1 with ⟨f₁, f₂, a, hf₁, hf₂, _, _, _⟩
  rcases extractIntRel h2 with ⟨g₁, g₂, b, hg₁, hg₂, _, _, _⟩
  have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
  have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
  have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
  have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
  exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .bool (decide (a = b)), .bool (decide (a = b)),
         by simp [eval, hm1a, hm1b, EvalResult.andThen],
         by simp [eval, hm2a, hm2b, EvalResult.andThen], rfl⟩

private theorem bAnd_congr {Δ : RelEnv} {e₁ e₂ d₁ d₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (h1 : ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ e₁ e₂)
    (h2 : ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ d₁ d₂) :
    ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ (.bAnd e₁ d₁) (.bAnd e₂ d₂) := by
  rcases extractBoolRel h1 with ⟨f₁, f₂, a, hf₁, hf₂⟩
  rcases extractBoolRel h2 with ⟨g₁, g₂, b, hg₁, hg₂⟩
  have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
  have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
  have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
  have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
  exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .bool (a && b), .bool (a && b),
         by simp [eval, hm1a, hm1b, EvalResult.andThen],
         by simp [eval, hm2a, hm2b, EvalResult.andThen], rfl⟩

private theorem bOr_congr {Δ : RelEnv} {e₁ e₂ d₁ d₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (h1 : ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ e₁ e₂)
    (h2 : ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ d₁ d₂) :
    ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ (.bOr e₁ d₁) (.bOr e₂ d₂) := by
  rcases extractBoolRel h1 with ⟨f₁, f₂, a, hf₁, hf₂⟩
  rcases extractBoolRel h2 with ⟨g₁, g₂, b, hg₁, hg₂⟩
  have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
  have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
  have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
  have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
  exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .bool (a || b), .bool (a || b),
         by simp [eval, hm1a, hm1b, EvalResult.andThen],
         by simp [eval, hm2a, hm2b, EvalResult.andThen], rfl⟩

private theorem ite_congr {Δ : RelEnv} {τ : Ty} {c₁ c₂ t₁ t₂ f₁ f₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (hc : ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ c₁ c₂)
    (ht : ExprRel (fun _ => True) Δ τ ρ₁ ρ₂ t₁ t₂)
    (hf : ExprRel (fun _ => True) Δ τ ρ₁ ρ₂ f₁ f₂) :
    ExprRel (fun _ => True) Δ τ ρ₁ ρ₂ (.ite c₁ t₁ f₁) (.ite c₂ t₂ f₂) := by
  rcases extractBoolRel hc with ⟨fc₁, fc₂, b, hfc₁, hfc₂⟩
  cases b with
  | true =>
      rcases ht with ⟨ft₁, ft₂, r₁, r₂, hft₁, hft₂, hr⟩
      have hm1a := eval_mono (Nat.le_max_left fc₁ ft₁) hfc₁
      have hm1b := eval_mono (Nat.le_max_right fc₁ ft₁) hft₁
      have hm2a := eval_mono (Nat.le_max_left fc₂ ft₂) hfc₂
      have hm2b := eval_mono (Nat.le_max_right fc₂ ft₂) hft₂
      exact ⟨max fc₁ ft₁ + 1, max fc₂ ft₂ + 1, r₁, r₂,
             by simp [eval, hm1a, hm1b, EvalResult.andThen],
             by simp [eval, hm2a, hm2b, EvalResult.andThen], hr⟩
  | false =>
      rcases hf with ⟨ff₁, ff₂, r₁, r₂, hff₁, hff₂, hr⟩
      have hm1a := eval_mono (Nat.le_max_left fc₁ ff₁) hfc₁
      have hm1b := eval_mono (Nat.le_max_right fc₁ ff₁) hff₁
      have hm2a := eval_mono (Nat.le_max_left fc₂ ff₂) hfc₂
      have hm2b := eval_mono (Nat.le_max_right fc₂ ff₂) hff₂
      exact ⟨max fc₁ ff₁ + 1, max fc₂ ff₂ + 1, r₁, r₂,
             by simp [eval, hm1a, hm1b, EvalResult.andThen],
             by simp [eval, hm2a, hm2b, EvalResult.andThen], hr⟩

private theorem pair_congr {Δ : RelEnv} {τ₁ τ₂ : Ty} {e₁ e₂ d₁ d₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (h1 : ExprRel (fun _ => True) Δ τ₁ ρ₁ ρ₂ e₁ e₂)
    (h2 : ExprRel (fun _ => True) Δ τ₂ ρ₁ ρ₂ d₁ d₂) :
    ExprRel (fun _ => True) Δ (.prod τ₁ τ₂) ρ₁ ρ₂ (.pair e₁ d₁) (.pair e₂ d₂) := by
  rcases h1 with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  rcases h2 with ⟨g₁, g₂, w₁, w₂, hg₁, hg₂, hw⟩
  have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
  have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
  have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
  have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
  exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .pair v₁ w₁, .pair v₂ w₂,
         by simp [eval, hm1a, hm1b, EvalResult.andThen],
         by simp [eval, hm2a, hm2b, EvalResult.andThen], ⟨hv, hw⟩⟩

private theorem listCons_congr {Δ : RelEnv} {τ : Ty} {h₁ h₂ t₁ t₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (hh : ExprRel (fun _ => True) Δ τ ρ₁ ρ₂ h₁ h₂)
    (ht : ExprRel (fun _ => True) Δ (.list τ) ρ₁ ρ₂ t₁ t₂) :
    ExprRel (fun _ => True) Δ (.list τ) ρ₁ ρ₂ (.listCons h₁ t₁) (.listCons h₂ t₂) := by
  rcases hh with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  rcases extractListRel ht with ⟨g₁, g₂, xs₁, xs₂, hg₁, hg₂, hxs⟩
  have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
  have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
  have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
  have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
  exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, .list (v₁ :: xs₁), .list (v₂ :: xs₂),
         by simp [eval, hm1a, hm1b, EvalResult.andThen],
         by simp [eval, hm2a, hm2b, EvalResult.andThen], .cons hv hxs⟩

private theorem listMap_congr {Δ : RelEnv} {τ₁ τ₂ : Ty} {f₁ f₂ x₁ x₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (hf : ExprRel (fun _ => True) Δ (.arrow τ₁ τ₂) ρ₁ ρ₂ f₁ f₂)
    (hx : ExprRel (fun _ => True) Δ (.list τ₁) ρ₁ ρ₂ x₁ x₂) :
    ExprRel (fun _ => True) Δ (.list τ₂) ρ₁ ρ₂ (.listMap f₁ x₁) (.listMap f₂ x₂) := by
  rcases extractClosRel hf with ⟨ff₁, ff₂, cEnv₁, cEnv₂, cBody₁, cBody₂, hff₁, hff₂, hvf⟩
  rcases extractListRel hx with ⟨fx₁, fx₂, xs₁, xs₂, hfx₁, hfx₂, hvx⟩
  rcases evalListMap_rel_ctx hvf hvx with ⟨fm₁, fm₂, ys₁, ys₂, hfm₁, hfm₂, hys⟩
  let m₁ := max ff₁ (max fx₁ fm₁)
  let m₂ := max ff₂ (max fx₂ fm₂)
  have hm1f : eval m₁ _ _ = .ok _ := eval_mono (by omega) hff₁
  have hm1x : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfx₁
  have hm1m : evalListMap (eval m₁) _ _ _ = .ok _ :=
    evalListMap_mono (fun _ _ _ h => eval_mono (by omega) h) hfm₁
  have hm2f : eval m₂ _ _ = .ok _ := eval_mono (by omega) hff₂
  have hm2x : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfx₂
  have hm2m : evalListMap (eval m₂) _ _ _ = .ok _ :=
    evalListMap_mono (fun _ _ _ h => eval_mono (by omega) h) hfm₂
  exact ⟨m₁ + 1, m₂ + 1, .list ys₁, .list ys₂,
         by simp [eval, hm1f, hm1x, hm1m, EvalResult.andThen],
         by simp [eval, hm2f, hm2x, hm2m, EvalResult.andThen], hys⟩

private theorem listFoldl_congr {Δ : RelEnv} {τAcc τElem : Ty}
    {s₁ s₂ i₁ i₂ x₁ x₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (hs : ExprRel (fun _ => True) Δ (.arrow τAcc (.arrow τElem τAcc)) ρ₁ ρ₂ s₁ s₂)
    (hi : ExprRel (fun _ => True) Δ τAcc ρ₁ ρ₂ i₁ i₂)
    (hx : ExprRel (fun _ => True) Δ (.list τElem) ρ₁ ρ₂ x₁ x₂) :
    ExprRel (fun _ => True) Δ τAcc ρ₁ ρ₂ (.listFoldl s₁ i₁ x₁) (.listFoldl s₂ i₂ x₂) := by
  rcases extractClosRel hs with ⟨fs₁, fs₂, cEnv₁, cEnv₂, cBody₁, cBody₂, hfs₁, hfs₂, hvs⟩
  rcases hi with ⟨fi₁, fi₂, vi₁, vi₂, hfi₁, hfi₂, hvi⟩
  rcases extractListRel hx with ⟨fx₁, fx₂, xs₁, xs₂, hfx₁, hfx₂, hvx⟩
  rcases evalListFoldl_rel_ctx hvs hvx hvi with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
  let m₁ := max (max fs₁ fi₁) (max fx₁ fr₁)
  let m₂ := max (max fs₂ fi₂) (max fx₂ fr₂)
  have hm1s : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfs₁
  have hm1i : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfi₁
  have hm1x : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfx₁
  have hm1r : evalListFoldl (eval m₁) _ _ _ _ = .ok _ :=
    evalListFoldl_mono (fun _ _ _ h => eval_mono (by omega) h) hfr₁
  have hm2s : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfs₂
  have hm2i : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfi₂
  have hm2x : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfx₂
  have hm2r : evalListFoldl (eval m₂) _ _ _ _ = .ok _ :=
    evalListFoldl_mono (fun _ _ _ h => eval_mono (by omega) h) hfr₂
  exact ⟨m₁ + 1, m₂ + 1, r₁, r₂,
         by simp [eval, hm1s, hm1i, hm1x, hm1r, EvalResult.andThen],
         by simp [eval, hm2s, hm2i, hm2x, hm2r, EvalResult.andThen], hr⟩

private theorem repeatN_congr {Δ : RelEnv} {lo hi : Int} {τAcc : Ty}
    {n₁ n₂ i₁ i₂ s₁ s₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (hn : ExprRel (fun _ => True) Δ (.intRange lo hi) ρ₁ ρ₂ n₁ n₂)
    (hlo : 0 ≤ lo)
    (hiE : ExprRel (fun _ => True) Δ τAcc ρ₁ ρ₂ i₁ i₂)
    (hs : ExprRel (fun _ => True) Δ (.arrow τAcc τAcc) ρ₁ ρ₂ s₁ s₂) :
    ExprRel (fun _ => True) Δ τAcc ρ₁ ρ₂ (.repeatN n₁ i₁ s₁) (.repeatN n₂ i₂ s₂) := by
  rcases extractIntRel hn with ⟨fn₁, fn₂, n, hfn₁, hfn₂, hnlo, _, _⟩
  have hnn : 0 ≤ n := Int.le_trans hlo hnlo
  rcases hiE with ⟨fi₁, fi₂, vi₁, vi₂, hfi₁, hfi₂, hvi⟩
  rcases extractClosRel hs with ⟨fs₁, fs₂, cEnv₁, cEnv₂, cBody₁, cBody₂, hfs₁, hfs₂, hvs⟩
  rcases evalRepeat_rel_ctx hvs n.toNat hvi with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
  let m₁ := max (max fn₁ fi₁) (max fs₁ fr₁)
  let m₂ := max (max fn₂ fi₂) (max fs₂ fr₂)
  have hm1n : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfn₁
  have hm1i : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfi₁
  have hm1s : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfs₁
  have hm1r : evalRepeat (eval m₁) _ _ _ _ = .ok _ :=
    evalRepeat_mono (fun _ _ _ h => eval_mono (by omega) h) hfr₁
  have hm2n : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfn₂
  have hm2i : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfi₂
  have hm2s : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfs₂
  have hm2r : evalRepeat (eval m₂) _ _ _ _ = .ok _ :=
    evalRepeat_mono (fun _ _ _ h => eval_mono (by omega) h) hfr₂
  exact ⟨m₁ + 1, m₂ + 1, r₁, r₂,
         by simp [eval, hnn, hm1n, hm1i, hm1s, hm1r, EvalResult.andThen],
         by simp [eval, hnn, hm2n, hm2i, hm2s, hm2r, EvalResult.andThen], hr⟩

private theorem trySeal_congr {Δ : RelEnv} {owner : ModuleId} {name : String} {inner : Ty}
    {p₁ p₂ e₁ e₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (hp : ExprRel (fun _ => True) Δ (.arrow inner .bool) ρ₁ ρ₂ p₁ p₂)
    (he : ExprRel (fun _ => True) Δ inner ρ₁ ρ₂ e₁ e₂) :
    ExprRel (fun _ => True) Δ (.option (.sealed owner name inner)) ρ₁ ρ₂
      (.trySealE owner name p₁ e₁) (.trySealE owner name p₂ e₂) := by
  rcases extractClosRel hp with ⟨fp₁, fp₂, pEnv₁, pEnv₂, pBody₁, pBody₂, hfp₁, hfp₂, hvp⟩
  rcases he with ⟨fe₁, fe₂, ve₁, ve₂, hfe₁, hfe₂, hve⟩
  rcases extractBoolRel (hvp ve₁ ve₂ hve) with ⟨fr₁, fr₂, b, hfr₁, hfr₂⟩
  let m₁ := max fp₁ (max fe₁ fr₁)
  let m₂ := max fp₂ (max fe₂ fr₂)
  have hm1p : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfp₁
  have hm1e : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfe₁
  have hm1r : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfr₁
  have hm2p : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfp₂
  have hm2e : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfe₂
  have hm2r : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfr₂
  cases b with
  | true =>
      exact ⟨m₁ + 1, m₂ + 1, .inr (.sealedVal owner name ve₁), .inr (.sealedVal owner name ve₂),
             by simp [eval, hm1p, hm1e, hm1r, EvalResult.andThen],
             by simp [eval, hm2p, hm2e, hm2r, EvalResult.andThen],
             ⟨rfl, rfl, rfl, rfl, trivial, hve⟩⟩
  | false =>
      exact ⟨m₁ + 1, m₂ + 1, .inl .unit, .inl .unit,
             by simp [eval, hm1p, hm1e, hm1r, EvalResult.andThen],
             by simp [eval, hm2p, hm2e, hm2r, EvalResult.andThen], trivial⟩

private theorem app_congr {Δ : RelEnv} {τ₁ τ₂ : Ty} {fn₁ fn₂ a₁ a₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (hf : ExprRel (fun _ => True) Δ (.arrow τ₁ τ₂) ρ₁ ρ₂ fn₁ fn₂)
    (ha : ExprRel (fun _ => True) Δ τ₁ ρ₁ ρ₂ a₁ a₂) :
    ExprRel (fun _ => True) Δ τ₂ ρ₁ ρ₂ (.app fn₁ a₁) (.app fn₂ a₂) := by
  rcases extractClosRel hf with ⟨ff₁, ff₂, cEnv₁, cEnv₂, cBody₁, cBody₂, hff₁, hff₂, hvf⟩
  rcases ha with ⟨fa₁, fa₂, va₁, va₂, hfa₁, hfa₂, hva⟩
  rcases hvf va₁ va₂ hva with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
  let m₁ := max ff₁ (max fa₁ fr₁)
  let m₂ := max ff₂ (max fa₂ fr₂)
  have hm1f : eval m₁ _ _ = .ok _ := eval_mono (by omega) hff₁
  have hm1a : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfa₁
  have hm1r : eval m₁ _ _ = .ok _ := eval_mono (by omega) hfr₁
  have hm2f : eval m₂ _ _ = .ok _ := eval_mono (by omega) hff₂
  have hm2a : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfa₂
  have hm2r : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfr₂
  exact ⟨m₁ + 1, m₂ + 1, r₁, r₂,
         by simp [eval, hm1f, hm1a, hm1r, EvalResult.andThen],
         by simp [eval, hm2f, hm2a, hm2r, EvalResult.andThen], hr⟩

private theorem caseSum_congr {Δ : RelEnv} {τ₁ τ₂ τ : Ty}
    {s₁ s₂ l₁ l₂ r₁ r₂ : Expr} {ρ₁ ρ₂ : ValEnv}
    (hs : ExprRel (fun _ => True) Δ (.sum τ₁ τ₂) ρ₁ ρ₂ s₁ s₂)
    (hl : ∀ a₁ a₂, ValRel (fun _ => True) Δ τ₁ a₁ a₂ →
      ExprRel (fun _ => True) Δ τ (a₁ :: ρ₁) (a₂ :: ρ₂) l₁ l₂)
    (hr : ∀ b₁ b₂, ValRel (fun _ => True) Δ τ₂ b₁ b₂ →
      ExprRel (fun _ => True) Δ τ (b₁ :: ρ₁) (b₂ :: ρ₂) r₁ r₂) :
    ExprRel (fun _ => True) Δ τ ρ₁ ρ₂ (.caseSum s₁ l₁ r₁) (.caseSum s₂ l₂ r₂) := by
  rcases hs with ⟨fs₁, fs₂, vs₁, vs₂, hfs₁, hfs₂, hvs⟩
  cases vs₁ with
  | inl a₁ =>
      cases vs₂ with
      | inl a₂ =>
          rcases hl a₁ a₂ hvs with ⟨fl₁, fl₂, u₁, u₂, hfl₁, hfl₂, hu⟩
          have hm1a := eval_mono (Nat.le_max_left fs₁ fl₁) hfs₁
          have hm1b := eval_mono (Nat.le_max_right fs₁ fl₁) hfl₁
          have hm2a := eval_mono (Nat.le_max_left fs₂ fl₂) hfs₂
          have hm2b := eval_mono (Nat.le_max_right fs₂ fl₂) hfl₂
          exact ⟨max fs₁ fl₁ + 1, max fs₂ fl₂ + 1, u₁, u₂,
                 by simp [eval, hm1a, hm1b, EvalResult.andThen],
                 by simp [eval, hm2a, hm2b, EvalResult.andThen], hu⟩
      | _ => cases hvs
  | inr b₁ =>
      cases vs₂ with
      | inr b₂ =>
          rcases hr b₁ b₂ hvs with ⟨fr₁, fr₂, u₁, u₂, hfr₁, hfr₂, hu⟩
          have hm1a := eval_mono (Nat.le_max_left fs₁ fr₁) hfs₁
          have hm1b := eval_mono (Nat.le_max_right fs₁ fr₁) hfr₁
          have hm2a := eval_mono (Nat.le_max_left fs₂ fr₂) hfs₂
          have hm2b := eval_mono (Nat.le_max_right fs₂ fr₂) hfr₂
          exact ⟨max fs₁ fr₁ + 1, max fs₂ fr₂ + 1, u₁, u₂,
                 by simp [eval, hm1a, hm1b, EvalResult.andThen],
                 by simp [eval, hm2a, hm2b, EvalResult.andThen], hu⟩
      | _ => cases hvs
  | _ => cases hvs

/-- Full congruence theorem: if `e₁` and `e₂` are logically equivalent at `(Γ₀, τ₀)`,
    then plugging them into ANY typed context `C` preserves logical equivalence at `(Γ, τ)`. -/
theorem ctx_logEquiv_congruence {curMod k₀ Γ₀ τ₀ k Γ C τ e₁ e₂}
    (hC : CtxHasType curMod k₀ Γ₀ τ₀ k Γ C τ)
    (heq : ExprLogEquiv Γ₀ τ₀ e₁ e₂) :
    ExprLogEquiv Γ τ (C.fill e₁) (C.fill e₂) := by
  induction hC with
  | hole => exact heq
  | intAddL _ hr hop ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intAdd_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hr henv) hop
  | intAddR hl _ hop ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intAdd_congr (relational_parametricity trivial hl henv) (ih Δ ρ₁ ρ₂ henv) hop
  | intSubL _ hr hop ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intSub_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hr henv) hop
  | intSubR hl _ hop ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intSub_congr (relational_parametricity trivial hl henv) (ih Δ ρ₁ ρ₂ henv) hop
  | intMulL _ hr hop ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intMul_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hr henv) hop
  | intMulR hl _ hop ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intMul_congr (relational_parametricity trivial hl henv) (ih Δ ρ₁ ρ₂ henv) hop
  | @intNegC _ _ _ lo₁ hi₁ _ _ hneg ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases extractIntRel (ih Δ ρ₁ ρ₂ henv) with ⟨f₁, f₂, a, hf₁, hf₂, ha1, ha2, _⟩
      simp only [Interval.neg53] at hneg
      split at hneg
      · rename_i hval; injection hneg with hiv; subst hiv
        have hvalid : (Interval.neg ⟨lo₁, hi₁⟩).isValid53 := (Interval.isValid53Bool_iff _).mp hval
        have hcont : (Interval.neg ⟨lo₁, hi₁⟩).contains (-a) :=
          Interval.neg_contains (a := ⟨lo₁, hi₁⟩) ⟨ha1, ha2⟩
        have hsafe := Interval.contains_safe53 hvalid hcont
        have hsb := (isSafeInt53Bool_iff _).mpr hsafe
        exact ⟨f₁ + 1, f₂ + 1, .int (-a), .int (-a),
               by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen, checkInt53, hsb],
               by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen, checkInt53, hsb],
               ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
      · cases hneg
  | @intSealC _ _ _ eLo eHi lo hi _ hval hsub ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases extractIntRel (ih Δ ρ₁ ρ₂ henv) with ⟨f₁, f₂, a, hf₁, hf₂, ha1, ha2, _⟩
      have hcont : Interval.contains ⟨lo, hi⟩ a :=
        Interval.sub_contains (a := ⟨eLo, eHi⟩) (b := ⟨lo, hi⟩) hsub ⟨ha1, ha2⟩
      have hsafe := Interval.contains_safe53 hval hcont
      have hsb := (isSafeInt53Bool_iff _).mpr hsafe
      exact ⟨f₁ + 1, f₂ + 1, .int a, .int a,
             by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen, hcont.1, hcont.2, hsb],
             by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen, hcont.1, hcont.2, hsb],
             ⟨rfl, hcont.1, hcont.2, hsafe⟩⟩
  | @intTrySealC _ _ _ _ _ lo hi _ _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases extractIntRel (ih Δ ρ₁ ρ₂ henv) with ⟨f₁, f₂, a, hf₁, hf₂, _, _, hsafe⟩
      have hsb := (isSafeInt53Bool_iff _).mpr hsafe
      by_cases hbound : lo ≤ a ∧ a ≤ hi
      · exact ⟨f₁ + 1, f₂ + 1, .inr (.int a), .inr (.int a),
               by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen, hbound, hsb],
               by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen, hbound, hsb],
               ⟨rfl, hbound.1, hbound.2, hsafe⟩⟩
      · exact ⟨f₁ + 1, f₂ + 1, .inl .unit, .inl .unit,
               by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen, hbound],
               by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen, hbound], trivial⟩
  | intLtL _ hr ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intLt_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hr henv)
  | intLtR hl _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intLt_congr (relational_parametricity trivial hl henv) (ih Δ ρ₁ ρ₂ henv)
  | intLeL _ hr ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intLe_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hr henv)
  | intLeR hl _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intLe_congr (relational_parametricity trivial hl henv) (ih Δ ρ₁ ρ₂ henv)
  | intEqL _ hr ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intEq_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hr henv)
  | intEqR hl _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact intEq_congr (relational_parametricity trivial hl henv) (ih Δ ρ₁ ρ₂ henv)
  | bNotC _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases extractBoolRel (ih Δ ρ₁ ρ₂ henv) with ⟨f₁, f₂, b, hf₁, hf₂⟩
      exact ⟨f₁ + 1, f₂ + 1, .bool (!b), .bool (!b),
             by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen],
             by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen], rfl⟩
  | bAndL _ hr ih =>
      intro Δ ρ₁ ρ₂ henv
      exact bAnd_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hr henv)
  | bAndR hl _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact bAnd_congr (relational_parametricity trivial hl henv) (ih Δ ρ₁ ρ₂ henv)
  | bOrL _ hr ih =>
      intro Δ ρ₁ ρ₂ henv
      exact bOr_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hr henv)
  | bOrR hl _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact bOr_congr (relational_parametricity trivial hl henv) (ih Δ ρ₁ ρ₂ henv)
  | iteC _ ht hf ih =>
      intro Δ ρ₁ ρ₂ henv
      exact ite_congr (ih Δ ρ₁ ρ₂ henv)
        (relational_parametricity trivial ht henv)
        (relational_parametricity trivial hf henv)
  | iteT hc _ hf ih =>
      intro Δ ρ₁ ρ₂ henv
      exact ite_congr (relational_parametricity trivial hc henv)
        (ih Δ ρ₁ ρ₂ henv)
        (relational_parametricity trivial hf henv)
  | iteF hc ht _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact ite_congr (relational_parametricity trivial hc henv)
        (relational_parametricity trivial ht henv)
        (ih Δ ρ₁ ρ₂ henv)
  | letL _ hb ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases ih Δ ρ₁ ρ₂ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      have henv' : EnvRel (fun _ => True) Δ (_ :: _) (v₁ :: ρ₁) (v₂ :: ρ₂) := ⟨hv, henv⟩
      rcases relational_parametricity trivial hb henv' with ⟨g₁, g₂, r₁, r₂, hg₁, hg₂, hr⟩
      have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
      have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
      have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
      have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
      exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, r₁, r₂,
             by simp [ExprCtx.fill, eval, hm1a, hm1b, EvalResult.andThen],
             by simp [ExprCtx.fill, eval, hm2a, hm2b, EvalResult.andThen], hr⟩
  | letR ha _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases relational_parametricity trivial ha henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      have henv' : EnvRel (fun _ => True) Δ (_ :: _) (v₁ :: ρ₁) (v₂ :: ρ₂) := ⟨hv, henv⟩
      rcases ih Δ (v₁ :: ρ₁) (v₂ :: ρ₂) henv' with ⟨g₁, g₂, r₁, r₂, hg₁, hg₂, hr⟩
      have hm1a := eval_mono (Nat.le_max_left f₁ g₁) hf₁
      have hm1b := eval_mono (Nat.le_max_right f₁ g₁) hg₁
      have hm2a := eval_mono (Nat.le_max_left f₂ g₂) hf₂
      have hm2b := eval_mono (Nat.le_max_right f₂ g₂) hg₂
      exact ⟨max f₁ g₁ + 1, max f₂ g₂ + 1, r₁, r₂,
             by simp [ExprCtx.fill, eval, hm1a, hm1b, EvalResult.andThen],
             by simp [ExprCtx.fill, eval, hm2a, hm2b, EvalResult.andThen], hr⟩
  | pairL _ hr ih =>
      intro Δ ρ₁ ρ₂ henv
      exact pair_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hr henv)
  | pairR hl _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact pair_congr (relational_parametricity trivial hl henv) (ih Δ ρ₁ ρ₂ henv)
  | fstC _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases ih Δ ρ₁ ρ₂ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | pair a₁ _ =>
          cases v₂ with
          | pair a₂ _ =>
              exact ⟨f₁ + 1, f₂ + 1, a₁, a₂,
                     by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen],
                     by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen], hv.1⟩
          | _ => cases hv
      | _ => cases hv
  | sndC _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases ih Δ ρ₁ ρ₂ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | pair _ b₁ =>
          cases v₂ with
          | pair _ b₂ =>
              exact ⟨f₁ + 1, f₂ + 1, b₁, b₂,
                     by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen],
                     by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen], hv.2⟩
          | _ => cases hv
      | _ => cases hv
  | inlC _ _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases ih Δ ρ₁ ρ₂ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      exact ⟨f₁ + 1, f₂ + 1, .inl v₁, .inl v₂,
             by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen],
             by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen], hv⟩
  | inrC _ _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases ih Δ ρ₁ ρ₂ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      exact ⟨f₁ + 1, f₂ + 1, .inr v₁, .inr v₂,
             by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen],
             by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen], hv⟩
  | caseS _ hl hr ih =>
      intro Δ ρ₁ ρ₂ henv
      exact caseSum_congr (ih Δ ρ₁ ρ₂ henv)
        (fun a₁ a₂ ha => relational_parametricity trivial hl ⟨ha, henv⟩)
        (fun b₁ b₂ hb => relational_parametricity trivial hr ⟨hb, henv⟩)
  | caseL hs _ hr ih =>
      intro Δ ρ₁ ρ₂ henv
      exact caseSum_congr (relational_parametricity trivial hs henv)
        (fun a₁ a₂ ha => ih Δ (a₁ :: ρ₁) (a₂ :: ρ₂) ⟨ha, henv⟩)
        (fun b₁ b₂ hb => relational_parametricity trivial hr ⟨hb, henv⟩)
  | caseR hs hl _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact caseSum_congr (relational_parametricity trivial hs henv)
        (fun a₁ a₂ ha => relational_parametricity trivial hl ⟨ha, henv⟩)
        (fun b₁ b₂ hb => ih Δ (b₁ :: ρ₁) (b₂ :: ρ₂) ⟨hb, henv⟩)
  | listConsL _ htl ih =>
      intro Δ ρ₁ ρ₂ henv
      exact listCons_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial htl henv)
  | listConsR hhd _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact listCons_congr (relational_parametricity trivial hhd henv) (ih Δ ρ₁ ρ₂ henv)
  | isEmptyC _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases extractListRel (ih Δ ρ₁ ρ₂ henv) with ⟨f₁, f₂, xs₁, xs₂, hf₁, hf₂, hxs⟩
      have hemp : xs₁.isEmpty = xs₂.isEmpty := by cases hxs <;> rfl
      exact ⟨f₁ + 1, f₂ + 1, .bool xs₁.isEmpty, .bool xs₂.isEmpty,
             by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen],
             by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen], hemp⟩
  | listMapF _ hxs ih =>
      intro Δ ρ₁ ρ₂ henv
      exact listMap_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hxs henv)
  | listMapX hfn _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact listMap_congr (relational_parametricity trivial hfn henv) (ih Δ ρ₁ ρ₂ henv)
  | listFoldlS _ hi hx ih =>
      intro Δ ρ₁ ρ₂ henv
      exact listFoldl_congr (ih Δ ρ₁ ρ₂ henv)
        (relational_parametricity trivial hi henv)
        (relational_parametricity trivial hx henv)
  | listFoldlI hs _ hx ih =>
      intro Δ ρ₁ ρ₂ henv
      exact listFoldl_congr (relational_parametricity trivial hs henv)
        (ih Δ ρ₁ ρ₂ henv)
        (relational_parametricity trivial hx henv)
  | listFoldlX hs hi _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact listFoldl_congr (relational_parametricity trivial hs henv)
        (relational_parametricity trivial hi henv)
        (ih Δ ρ₁ ρ₂ henv)
  | repeatN_N _ hlo hi hs ih =>
      intro Δ ρ₁ ρ₂ henv
      exact repeatN_congr (ih Δ ρ₁ ρ₂ henv) hlo
        (relational_parametricity trivial hi henv)
        (relational_parametricity trivial hs henv)
  | repeatN_I hn hlo _ hs ih =>
      intro Δ ρ₁ ρ₂ henv
      exact repeatN_congr (relational_parametricity trivial hn henv) hlo
        (ih Δ ρ₁ ρ₂ henv)
        (relational_parametricity trivial hs henv)
  | repeatN_S hn hlo hi _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact repeatN_congr (relational_parametricity trivial hn henv) hlo
        (relational_parametricity trivial hi henv)
        (ih Δ ρ₁ ρ₂ henv)
  | @sealC _ _ owner _ _ _ _ _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases ih Δ ρ₁ ρ₂ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      exact ⟨f₁ + 1, f₂ + 1, .sealedVal owner _ v₁, .sealedVal owner _ v₂,
             by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen],
             by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen], ⟨rfl, rfl, rfl, rfl, trivial, hv⟩⟩
  | trySealP _ _ hx ih =>
      intro Δ ρ₁ ρ₂ henv
      exact trySeal_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial hx henv)
  | trySealE _ hp _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact trySeal_congr (relational_parametricity trivial hp henv) (ih Δ ρ₁ ρ₂ henv)
  | unsealC _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases ih Δ ρ₁ ρ₂ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | sealedVal _ _ inner₁ =>
          cases v₂ with
          | sealedVal _ _ inner₂ =>
              exact ⟨f₁ + 1, f₂ + 1, inner₁, inner₂,
                     by simp [ExprCtx.fill, eval, hf₁, EvalResult.andThen],
                     by simp [ExprCtx.fill, eval, hf₂, EvalResult.andThen], hv.2.2.2.2.2⟩
          | _ => cases hv
      | _ => cases hv
  | lamC _ _ ih =>
      intro Δ ρ₁ ρ₂ henv
      refine ⟨1, 1, .clos ρ₁ _, .clos ρ₂ _, rfl, rfl, ?_⟩
      intro a₁ a₂ ha
      exact ih Δ (a₁ :: ρ₁) (a₂ :: ρ₂) ⟨ha, henv⟩
  | appL _ ha ih =>
      intro Δ ρ₁ ρ₂ henv
      exact app_congr (ih Δ ρ₁ ρ₂ henv) (relational_parametricity trivial ha henv)
  | appR hf _ ih =>
      intro Δ ρ₁ ρ₂ henv
      exact app_congr (relational_parametricity trivial hf henv) (ih Δ ρ₁ ρ₂ henv)
  | tlamC _ ih =>
      intro Δ ρ₁ ρ₂ henv
      refine ⟨1, 1, .tclos ρ₁ _, .tclos ρ₂ _, rfl, rfl, ?_⟩
      intro R
      exact ih (consRel R Δ) ρ₁ ρ₂ (envRel_shiftCtx_eq henv)
  | tappC _ _ ih =>
      intro Δ ρ₁ ρ₂ henv
      rcases ih Δ ρ₁ ρ₂ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
      cases v₁ with
      | tclos _ _ =>
          cases v₂ with
          | tclos _ _ =>
              rcases hv (ValRel (fun _ => True) Δ _) with ⟨fr₁, fr₂, r₁, r₂, hfr₁, hfr₂, hr⟩
              have hm1a := eval_mono (Nat.le_max_left f₁ fr₁) hf₁
              have hm1b := eval_mono (Nat.le_max_right f₁ fr₁) hfr₁
              have hm2a := eval_mono (Nat.le_max_left f₂ fr₂) hf₂
              have hm2b := eval_mono (Nat.le_max_right f₂ fr₂) hfr₂
              exact ⟨max f₁ fr₁ + 1, max f₂ fr₂ + 1, r₁, r₂,
                     by simp [ExprCtx.fill, eval, hm1a, hm1b, EvalResult.andThen],
                     by simp [ExprCtx.fill, eval, hm2a, hm2b, EvalResult.andThen],
                     (valRel_substTy Δ 0 _ _ r₁ r₂).mpr hr⟩
          | _ => cases hv
      | _ => cases hv

/-! ### Computable Local Equivalent-Mutant Rules (`isProvablyEquiv`) -/

/-- Decidable local syntactic equivalence checker for common real-world equivalent mutants
    on pure Mini-TS expressions. -/
def isProvablyEquiv (e₁ e₂ : Expr) : Bool :=
  if e₁ == e₂ then true
  else match e₁, e₂ with
  -- 1. `min` / `max`: `if a < b then a else b` ↔ `if a <= b then a else b` (and `then b else a`)
  | .ite (.intLt a b) t f, .ite (.intLe a' b') t' f' =>
      a == a' && b == b' && t == t' && f == f' &&
      ((t == a && f == b) || (t == b && f == a))
  | .ite (.intLe a b) t f, .ite (.intLt a' b') t' f' =>
      a == a' && b == b' && t == t' && f == f' &&
      ((t == a && f == b) || (t == b && f == a))
  -- 2. Boolean De Morgan & double negation simplification
  | .bNot (.bAnd a b), .bOr (.bNot a') (.bNot b') => a == a' && b == b'
  | .bOr (.bNot a) (.bNot b), .bNot (.bAnd a' b') => a == a' && b == b'
  | .bNot (.bOr a b), .bAnd (.bNot a') (.bNot b') => a == a' && b == b'
  | .bAnd (.bNot a) (.bNot b), .bNot (.bOr a' b') => a == a' && b == b'
  | .bNot (.bNot a), a'                           => a == a'
  -- 3. Empty-list fast-path removal for `listMap` and `listFoldl`
  | .ite (.isEmpty xs) (.listNil _) (.listMap fn xs'), .listMap fn' xs'' =>
      xs == xs' && xs == xs'' && fn == fn'
  | .ite (.isEmpty xs) init (.listFoldl step init' xs'), .listFoldl step' init'' xs'' =>
      xs == xs' && xs == xs'' && init == init' && init == init'' && step == step'
  | _, _ => false

/-- Helper: `if a < b then t else f` vs `if a <= b then t else f` when `{t, f} = {a, b}`. -/
private theorem minMax_lt_le_logEquiv {curMod k Γ a b t f τ lo₁ hi₁ lo₂ hi₂}
    (ha : HasType curMod k Γ a (.intRange lo₁ hi₁))
    (hb : HasType curMod k Γ b (.intRange lo₂ hi₂))
    (ht : HasType curMod k Γ t τ)
    (hf : HasType curMod k Γ f τ)
    (hbr : (t = a ∧ f = b) ∨ (t = b ∧ f = a)) :
    ExprLogEquiv Γ τ (.ite (.intLt a b) t f) (.ite (.intLe a b) t f) ∧
    ExprLogEquiv Γ τ (.ite (.intLe a b) t f) (.ite (.intLt a b) t f) := by
  have core : ∀ (Δ : RelEnv) (ρ₁ ρ₂ : ValEnv), EnvRel (fun _ => True) Δ Γ ρ₁ ρ₂ →
      ExprRel (fun _ => True) Δ τ ρ₁ ρ₂ (.ite (.intLt a b) t f) (.ite (.intLe a b) t f) ∧
      ExprRel (fun _ => True) Δ τ ρ₁ ρ₂ (.ite (.intLe a b) t f) (.ite (.intLt a b) t f) := by
    intro Δ ρ₁ ρ₂ henv
    rcases extractIntRel (relational_parametricity trivial ha henv) with ⟨fa₁, fa₂, x, hfa₁, hfa₂, _, _, _⟩
    rcases extractIntRel (relational_parametricity trivial hb henv) with ⟨fb₁, fb₂, y, hfb₁, hfb₂, _, _, _⟩
    rcases relational_parametricity trivial ht henv with ⟨ft₁, ft₂, vt₁, vt₂, hft₁, hft₂, hvt⟩
    rcases relational_parametricity trivial hf henv with ⟨ff₁, ff₂, vf₁, vf₂, hff₁, hff₂, hvf⟩
    let mc₁ := max fa₁ fb₁ + 1
    let mc₂ := max fa₂ fb₂ + 1
    have hlt1 : eval mc₁ ρ₁ (.intLt a b) = .ok (.bool (decide (x < y))) := by
      have h1 := eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁
      have h2 := eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁
      simp [mc₁, eval, h1, h2, EvalResult.andThen]
    have hlt2 : eval mc₂ ρ₂ (.intLt a b) = .ok (.bool (decide (x < y))) := by
      have h1 := eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂
      have h2 := eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂
      simp [mc₂, eval, h1, h2, EvalResult.andThen]
    have hle1 : eval mc₁ ρ₁ (.intLe a b) = .ok (.bool (decide (x ≤ y))) := by
      have h1 := eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁
      have h2 := eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁
      simp [mc₁, eval, h1, h2, EvalResult.andThen]
    have hle2 : eval mc₂ ρ₂ (.intLe a b) = .ok (.bool (decide (x ≤ y))) := by
      have h1 := eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂
      have h2 := eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂
      simp [mc₂, eval, h1, h2, EvalResult.andThen]
    by_cases hlt : x < y
    · have hle : x ≤ y := by omega
      have m1lt := eval_mono (Nat.le_max_left mc₁ ft₁) hlt1
      have m1le := eval_mono (Nat.le_max_left mc₁ ft₁) hle1
      have m1t  := eval_mono (Nat.le_max_right mc₁ ft₁) hft₁
      have m2lt := eval_mono (Nat.le_max_left mc₂ ft₂) hlt2
      have m2le := eval_mono (Nat.le_max_left mc₂ ft₂) hle2
      have m2t  := eval_mono (Nat.le_max_right mc₂ ft₂) hft₂
      exact ⟨⟨max mc₁ ft₁ + 1, max mc₂ ft₂ + 1, vt₁, vt₂,
              by simp [eval, m1lt, hlt, m1t, EvalResult.andThen],
              by simp [eval, m2le, hle, m2t, EvalResult.andThen], hvt⟩,
             ⟨max mc₁ ft₁ + 1, max mc₂ ft₂ + 1, vt₁, vt₂,
              by simp [eval, m1le, hle, m1t, EvalResult.andThen],
              by simp [eval, m2lt, hlt, m2t, EvalResult.andThen], hvt⟩⟩
    · by_cases heqxy : x = y
      · subst heqxy
        have hle : x ≤ x := Int.le_refl _
        -- When `x = y`, both `t` and `f` evaluate to `.int x`!
        have hvSame : vt₁ = .int x ∧ vt₂ = .int x ∧ vf₁ = .int x ∧ vf₂ = .int x := by
          rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨eval_deterministic hft₁ hfa₁, eval_deterministic hft₂ hfa₂,
                   eval_deterministic hff₁ hfb₁, eval_deterministic hff₂ hfb₂⟩
          · exact ⟨eval_deterministic hft₁ hfb₁, eval_deterministic hft₂ hfb₂,
                   eval_deterministic hff₁ hfa₁, eval_deterministic hff₂ hfa₂⟩
        rcases hvSame with ⟨h1, h2, h3, h4⟩
        rw [h1, h2] at hvt
        rw [h1] at hft₁; rw [h2] at hft₂; rw [h3] at hff₁; rw [h4] at hff₂
        have m1lt := eval_mono (Nat.le_max_left mc₁ ff₁) hlt1
        have m1f  := eval_mono (Nat.le_max_right mc₁ ff₁) hff₁
        have m2le := eval_mono (Nat.le_max_left mc₂ ft₂) hle2
        have m2t  := eval_mono (Nat.le_max_right mc₂ ft₂) hft₂
        have m1le := eval_mono (Nat.le_max_left mc₁ ft₁) hle1
        have m1t  := eval_mono (Nat.le_max_right mc₁ ft₁) hft₁
        have m2lt := eval_mono (Nat.le_max_left mc₂ ff₂) hlt2
        have m2f  := eval_mono (Nat.le_max_right mc₂ ff₂) hff₂
        exact ⟨⟨max mc₁ ff₁ + 1, max mc₂ ft₂ + 1, .int x, .int x,
                by simp [eval, m1lt, hlt, m1f, EvalResult.andThen],
                by simp [eval, m2le, m2t, EvalResult.andThen], hvt⟩,
               ⟨max mc₁ ft₁ + 1, max mc₂ ff₂ + 1, .int x, .int x,
                by simp [eval, m1le, m1t, EvalResult.andThen],
                by simp [eval, m2lt, hlt, m2f, EvalResult.andThen], hvt⟩⟩
      · have hnle : ¬ (x ≤ y) := by omega
        have m1lt := eval_mono (Nat.le_max_left mc₁ ff₁) hlt1
        have m1le := eval_mono (Nat.le_max_left mc₁ ff₁) hle1
        have m1f  := eval_mono (Nat.le_max_right mc₁ ff₁) hff₁
        have m2lt := eval_mono (Nat.le_max_left mc₂ ff₂) hlt2
        have m2le := eval_mono (Nat.le_max_left mc₂ ff₂) hle2
        have m2f  := eval_mono (Nat.le_max_right mc₂ ff₂) hff₂
        exact ⟨⟨max mc₁ ff₁ + 1, max mc₂ ff₂ + 1, vf₁, vf₂,
                by simp [eval, m1lt, hlt, m1f, EvalResult.andThen],
                by simp [eval, m2le, hnle, m2f, EvalResult.andThen], hvf⟩,
               ⟨max mc₁ ff₁ + 1, max mc₂ ff₂ + 1, vf₁, vf₂,
                by simp [eval, m1le, hnle, m1f, EvalResult.andThen],
                by simp [eval, m2lt, hlt, m2f, EvalResult.andThen], hvf⟩⟩
  exact ⟨fun Δ ρ₁ ρ₂ henv => (core Δ ρ₁ ρ₂ henv).1,
         fun Δ ρ₁ ρ₂ henv => (core Δ ρ₁ ρ₂ henv).2⟩

/-- Core soundness lemma: whenever `isProvablyEquiv e₁ e₂ = true` and `e₁` is well-typed,
    `e₂` has the EXACT same type `τ` AND is logically equivalent to `e₁`! -/
theorem isProvablyEquiv_typed_and_logEquiv {curMod k Γ e₁ e₂ τ}
    (ht : HasType curMod k Γ e₁ τ)
    (heq : isProvablyEquiv e₁ e₂ = true) :
    HasType curMod k Γ e₂ τ ∧ ExprLogEquiv Γ τ e₁ e₂ := by
  by_cases hsame : e₁ = e₂
  · subst hsame
    exact ⟨ht, fun Δ ρ₁ ρ₂ henv => relational_parametricity trivial ht henv⟩
  · have hne : (e₁ == e₂) = false := beq_false_of_ne hsame
    simp only [isProvablyEquiv, hne, Bool.false_eq_true, ↓reduceIte] at heq
    split at heq
    · -- Rule 1a: `ite (intLt a b) t f` → `ite (intLe a b) t f`
      rename_i a b t f a' b' t' f'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hbr⟩
      cases ht with
      | ite hc ht1 hf1 =>
        cases hc with
        | intLt ha hb =>
          exact ⟨.ite (.intLe ha hb) ht1 hf1, (minMax_lt_le_logEquiv ha hb ht1 hf1 hbr).1⟩
    · -- Rule 1b: `ite (intLe a b) t f` → `ite (intLt a b) t f`
      rename_i a b t f a' b' t' f'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hbr⟩
      cases ht with
      | ite hc ht1 hf1 =>
        cases hc with
        | intLe ha hb =>
          exact ⟨.ite (.intLt ha hb) ht1 hf1, (minMax_lt_le_logEquiv ha hb ht1 hf1 hbr).2⟩
    · -- Rule 2a: `!(a && b)` → `!a || !b`
      rename_i a b a' b'
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      cases ht with
      | bNot h1 => cases h1 with | bAnd ha hb =>
        refine ⟨.bOr (.bNot ha) (.bNot hb), fun Δ ρ₁ ρ₂ henv => ?_⟩
        rcases extractBoolRel (relational_parametricity trivial ha henv) with ⟨fa₁, fa₂, x, hfa₁, hfa₂⟩
        rcases extractBoolRel (relational_parametricity trivial hb henv) with ⟨fb₁, fb₂, y, hfb₁, hfb₂⟩
        have hm1a := eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁
        have hm1b := eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁
        have hm2a := eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂
        have hm2b := eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂
        refine ⟨max fa₁ fb₁ + 2, max fa₂ fb₂ + 2, .bool (!(x && y)), .bool ((!x) || (!y)), ?_, ?_, ?_⟩
        · simp [eval, hm1a, hm1b, EvalResult.andThen]
        · simp [eval, hm2a, hm2b, EvalResult.andThen]
        · cases x <;> cases y <;> rfl
    · -- Rule 2b: `!a || !b` → `!(a && b)`
      rename_i a b a' b'
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      cases ht with
      | bOr h1 h2 => cases h1 with | bNot ha => cases h2 with | bNot hb =>
        refine ⟨.bNot (.bAnd ha hb), fun Δ ρ₁ ρ₂ henv => ?_⟩
        rcases extractBoolRel (relational_parametricity trivial ha henv) with ⟨fa₁, fa₂, x, hfa₁, hfa₂⟩
        rcases extractBoolRel (relational_parametricity trivial hb henv) with ⟨fb₁, fb₂, y, hfb₁, hfb₂⟩
        have hm1a := eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁
        have hm1b := eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁
        have hm2a := eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂
        have hm2b := eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂
        refine ⟨max fa₁ fb₁ + 2, max fa₂ fb₂ + 2, .bool ((!x) || (!y)), .bool (!(x && y)), ?_, ?_, ?_⟩
        · simp [eval, hm1a, hm1b, EvalResult.andThen]
        · simp [eval, hm2a, hm2b, EvalResult.andThen]
        · cases x <;> cases y <;> rfl
    · -- Rule 2c: `!(a || b)` → `!a && !b`
      rename_i a b a' b'
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      cases ht with
      | bNot h1 => cases h1 with | bOr ha hb =>
        refine ⟨.bAnd (.bNot ha) (.bNot hb), fun Δ ρ₁ ρ₂ henv => ?_⟩
        rcases extractBoolRel (relational_parametricity trivial ha henv) with ⟨fa₁, fa₂, x, hfa₁, hfa₂⟩
        rcases extractBoolRel (relational_parametricity trivial hb henv) with ⟨fb₁, fb₂, y, hfb₁, hfb₂⟩
        have hm1a := eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁
        have hm1b := eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁
        have hm2a := eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂
        have hm2b := eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂
        refine ⟨max fa₁ fb₁ + 2, max fa₂ fb₂ + 2, .bool (!(x || y)), .bool ((!x) && (!y)), ?_, ?_, ?_⟩
        · simp [eval, hm1a, hm1b, EvalResult.andThen]
        · simp [eval, hm2a, hm2b, EvalResult.andThen]
        · cases x <;> cases y <;> rfl
    · -- Rule 2d: `!a && !b` → `!(a || b)`
      rename_i a b a' b'
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      cases ht with
      | bAnd h1 h2 => cases h1 with | bNot ha => cases h2 with | bNot hb =>
        refine ⟨.bNot (.bOr ha hb), fun Δ ρ₁ ρ₂ henv => ?_⟩
        rcases extractBoolRel (relational_parametricity trivial ha henv) with ⟨fa₁, fa₂, x, hfa₁, hfa₂⟩
        rcases extractBoolRel (relational_parametricity trivial hb henv) with ⟨fb₁, fb₂, y, hfb₁, hfb₂⟩
        have hm1a := eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁
        have hm1b := eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁
        have hm2a := eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂
        have hm2b := eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂
        refine ⟨max fa₁ fb₁ + 2, max fa₂ fb₂ + 2, .bool ((!x) && (!y)), .bool (!(x || y)), ?_, ?_, ?_⟩
        · simp [eval, hm1a, hm1b, EvalResult.andThen]
        · simp [eval, hm2a, hm2b, EvalResult.andThen]
        · cases x <;> cases y <;> rfl
    · -- Rule 2e: `!!a` → `a`
      rename_i a a'
      simp only [beq_iff_eq] at heq
      subst heq
      cases ht with
      | bNot h1 => cases h1 with | bNot ha =>
        refine ⟨ha, fun Δ ρ₁ ρ₂ henv => ?_⟩
        rcases extractBoolRel (relational_parametricity trivial ha henv) with ⟨fa₁, fa₂, x, hfa₁, hfa₂⟩
        refine ⟨fa₁ + 2, fa₂, .bool (!!x), .bool x, ?_, hfa₂, ?_⟩
        · simp [eval, hfa₁, EvalResult.andThen]
        · cases x <;> rfl
    · -- Rule 3a: `ite (isEmpty xs) (listNil _) (listMap fn xs)` → `listMap fn xs`
      rename_i xs τNil fn xs' fn' xs''
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      cases ht with
      | ite hc hnil hmap =>
        cases hc with
        | isEmpty hxs =>
          refine ⟨hmap, fun Δ ρ₁ ρ₂ henv => ?_⟩
          rcases extractListRel (relational_parametricity trivial hxs henv) with ⟨fx₁, fx₂, ls₁, ls₂, hfx₁, hfx₂, hvx⟩
          rcases relational_parametricity trivial hmap henv with ⟨fm₁, fm₂, vm₁, vm₂, hfm₁, hfm₂, hvm⟩
          cases ls₁ with
          | nil =>
              cases hvx
              cases hmap with
              | listMap hfn _ =>
                rcases extractClosRel (relational_parametricity trivial hfn henv) with
                  ⟨ff₁, ff₂, _, _, _, _, hff₁, hff₂, _⟩
                have hnilEval : eval (fx₁ + 2) ρ₁ (.ite (.isEmpty xs) (.listNil τNil) (.listMap fn xs)) =
                    .ok (.list []) := by
                  simp [eval, hfx₁, EvalResult.andThen]
                have hm2f := eval_mono (Nat.le_max_left ff₂ fx₂) hff₂
                have hm2x := eval_mono (Nat.le_max_right ff₂ fx₂) hfx₂
                have hmapNil : eval (max ff₂ fx₂ + 1) ρ₂ (.listMap fn xs) = .ok (.list []) := by
                  simp [eval, hm2f, hm2x, evalListMap, EvalResult.andThen]
                exact ⟨fx₁ + 2, max ff₂ fx₂ + 1, .list [], .list [], hnilEval, hmapNil, .nil⟩
          | cons hd tl =>
              have hc1 : eval (fx₁ + 1) ρ₁ (.isEmpty xs) = .ok (.bool false) := by
                simp [eval, hfx₁, EvalResult.andThen]
              have m1a := eval_mono (Nat.le_max_left (fx₁ + 1) fm₁) hc1
              have m1b := eval_mono (Nat.le_max_right (fx₁ + 1) fm₁) hfm₁
              exact ⟨max (fx₁ + 1) fm₁ + 1, fm₂, vm₁, vm₂,
                     by simp [eval, m1a, m1b, EvalResult.andThen], hfm₂, hvm⟩
    · -- Rule 3b: `ite (isEmpty xs) init (listFoldl step init xs)` → `listFoldl step init xs`
      rename_i xs init step init' xs' step' init'' xs''
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases ht with
      | ite hc hinit hfold =>
        cases hc with
        | isEmpty hxs =>
          refine ⟨hfold, fun Δ ρ₁ ρ₂ henv => ?_⟩
          rcases extractListRel (relational_parametricity trivial hxs henv) with ⟨fx₁, fx₂, ls₁, ls₂, hfx₁, hfx₂, hvx⟩
          rcases relational_parametricity trivial hinit henv with ⟨fi₁, fi₂, vi₁, vi₂, hfi₁, hfi₂, hvi⟩
          rcases relational_parametricity trivial hfold henv with ⟨ff₁, ff₂, vf₁, vf₂, hff₁, hff₂, hvf⟩
          cases ls₁ with
          | nil =>
              cases hvx
              cases hfold with
              | listFoldl hstep _ _ =>
                rcases extractClosRel (relational_parametricity trivial hstep henv) with
                  ⟨fs₁, fs₂, _, _, _, _, hfs₁, hfs₂, _⟩
                have hc1 : eval (fx₁ + 1) ρ₁ (.isEmpty xs) = .ok (.bool true) := by
                  simp [eval, hfx₁, EvalResult.andThen]
                have m1a := eval_mono (Nat.le_max_left (fx₁ + 1) fi₁) hc1
                have m1b := eval_mono (Nat.le_max_right (fx₁ + 1) fi₁) hfi₁
                let m₂ := max fs₂ (max fi₂ fx₂)
                have hm2s : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfs₂
                have hm2i : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfi₂
                have hm2x : eval m₂ _ _ = .ok _ := eval_mono (by omega) hfx₂
                exact ⟨max (fx₁ + 1) fi₁ + 1, m₂ + 1, vi₁, vi₂,
                       by simp [eval, m1a, m1b, EvalResult.andThen],
                       by simp [eval, hm2s, hm2i, hm2x, evalListFoldl, EvalResult.andThen], hvi⟩
          | cons hd tl =>
              have hc1 : eval (fx₁ + 1) ρ₁ (.isEmpty xs) = .ok (.bool false) := by
                simp [eval, hfx₁, EvalResult.andThen]
              have m1a := eval_mono (Nat.le_max_left (fx₁ + 1) ff₁) hc1
              have m1b := eval_mono (Nat.le_max_right (fx₁ + 1) ff₁) hff₁
              exact ⟨max (fx₁ + 1) ff₁ + 1, ff₂, vf₁, vf₂,
                     by simp [eval, m1a, m1b, EvalResult.andThen], hff₂, hvf⟩
    · cases heq

/-- Full contextual equivalence predicate on pure Mini-TS expressions. -/
def ContextuallyEquiv (curMod : ModuleId) (k : Nat) (Γ : TyCtx) (τ : Ty) (e₁ e₂ : Expr) : Prop :=
  HasType curMod k Γ e₂ τ ∧
  ∀ {Γ_out : TyCtx} {τ_out : Ty} (C : ExprCtx),
    CtxHasType curMod k Γ τ 0 Γ_out C τ_out →
    IsObservableTy τ_out →
    ∀ (ρ : ValEnv), EnvMatches ρ Γ_out →
      ∃ v : Val, EvalTo ρ (C.fill e₁) v ∧ EvalTo ρ (C.fill e₂) v

/-- Pillar 4 (`equiv_mutant_contextual_sound`):
    Whenever Lean's local equivalent-mutant checker `isProvablyEquiv e₁ e₂ = true` accepts a
    mutation of a well-typed pure Mini-TS expression `e₁`:
    1. The mutated subexpression `e₂` preserves the exact type `τ`, AND
    2. For EVERY typed surrounding pure context `C` producing an observable type `τ_out` and
       EVERY matching environment `ρ`, `C.fill e₁` and `C.fill e₂` evaluate to the EXACT SAME
       value `v`. (Never skips real bugs or non-equivalent side-effect mutations!) -/
theorem equiv_mutant_contextual_sound
    {curMod : ModuleId} {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {τ : Ty}
    (ht : HasType curMod k Γ e₁ τ)
    (heq : isProvablyEquiv e₁ e₂ = true) :
    ContextuallyEquiv curMod k Γ τ e₁ e₂ := by
  rcases isProvablyEquiv_typed_and_logEquiv ht heq with ⟨ht₂, hlog⟩
  refine ⟨ht₂, ?_⟩
  intro Γ_out τ_out C hC hobs ρ henv
  have hcongr := ctx_logEquiv_congruence hC hlog
  rcases hcongr emptyRelEnv ρ ρ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  have hveq : v₁ = v₂ := valRel_eq_of_observable hobs hv
  subst hveq
  exact ⟨v₁, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩

/-! ### Concrete Positive & Negative Checks for `isProvablyEquiv` -/

/-- Positive check: `min(a, b)` flipping `<` to `<=` is provably equivalent. -/
theorem min_lt_le_equiv :
    isProvablyEquiv (.ite (.intLt (.var 0) (.var 1)) (.var 0) (.var 1))
                    (.ite (.intLe (.var 0) (.var 1)) (.var 0) (.var 1)) = true := rfl

/-- Negative check 1: hidden backdoor `if (x === 777777) 0 else x` is NEVER falsely marked equivalent! -/
theorem hidden_backdoor_not_equiv :
    isProvablyEquiv (.ite (.intEq (.var 0) (.intLit 777777)) (.intLit 0) (.var 0))
                    (.var 0) = false := rfl

/-- Negative check 2: non-equivalent `<` vs `<=` where branches differ at `a = b` is NEVER marked equivalent! -/
theorem non_equiv_lt_le_rejected :
    isProvablyEquiv (.ite (.intLt (.var 0) (.var 1)) (.intLit 1) (.intLit 0))
                    (.ite (.intLe (.var 0) (.var 1)) (.intLit 1) (.intLit 0)) = false := rfl

end SoundTs
