import SoundTs.Parametricity

/-!
# SoundTs.EquivMutant

Pillar 4: Verified local equivalent-mutant elimination with full type preservation and
contextual equivalence (`equiv_mutant_contextual_sound`), strictly restricted to pure Mini-TS
expressions (`Expr`).

Contextual congruence (`ctx_logEquiv_congruence`) is a 1-line corollary of Pillar 1's
hole-indexed `relational_parametricity_ctx` — zero duplicated context zipper!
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
  | unit => intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> first | rfl | cases hr
  | bool => intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> first | (simp [ValRel] at hr; subst hr; rfl) | cases hr
  | str  => intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> first | (simp [ValRel] at hr; subst hr; rfl) | cases hr
  | intRange _ _ => intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> first | (simp [ValRel] at hr; rw [hr.1]) | cases hr
  | prod _ _ iha ihb =>
      intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> simp only [ValRel] at hr
      · rw [iha hr.1, ihb hr.2]
      all_goals cases hr
  | sum _ _ iha ihb =>
      intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> simp only [ValRel] at hr
      · rw [iha hr]
      · rw [ihb hr]
      all_goals cases hr
  | list _ iha =>
      intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> simp only [ValRel] at hr
      · congr 1; induction hr with | nil => rfl | cons hxy _ ih => rw [iha hxy, ih]
      all_goals cases hr
  | sealed _ iha =>
      intro v₁ v₂ hr; cases v₁ <;> cases v₂ <;> simp only [ValRel] at hr
      · rcases hr with ⟨h1, h2, h3, h4, _, h6⟩; rw [h1, h2, h3, h4, iha h6]
      all_goals cases hr

/-- Relational equivalence between two expressions `e₁` and `e₂` at type `τ`. -/
def ExprLogEquiv (Γ : TyCtx) (τ : Ty) (e₁ e₂ : Expr) : Prop :=
  ∀ (Δ : RelEnv) (ρ₁ ρ₂ : ValEnv),
    EnvRel (fun _ => True) Δ Γ ρ₁ ρ₂ →
    ExprRel (fun _ => True) Δ τ ρ₁ ρ₂ e₁ e₂

/-- Full contextual congruence (1-line corollary of Pillar 1's `relational_parametricity_ctx`!). -/
theorem ctx_logEquiv_congruence
    {curMod : ModuleId} {k₀ : Nat} {Γ₀ : TyCtx} {τ₀ : Ty}
    {k : Nat} {Γ : TyCtx} {C sub₁ sub₂ : Expr} {τ : Ty}
    (hC : HasTypeH curMod (some (k₀, Γ₀, τ₀)) k Γ C τ)
    (hsub : ExprLogEquiv Γ₀ τ₀ sub₁ sub₂) :
    ExprLogEquiv Γ τ (C.plug sub₁) (C.plug sub₂) :=
  fun Δ ρ₁ ρ₂ henv =>
    relational_parametricity_ctx trivial
      (fun _ _ _ hEq => by cases hEq; exact hsub) hC henv

/-! ### Computable Local Equivalent-Mutant Rules (`isProvablyEquiv`) -/

/-- Decidable local syntactic equivalence checker for common real-world equivalent mutants
    on pure Mini-TS expressions. -/
def isProvablyEquiv (e₁ e₂ : Expr) : Bool :=
  if e₁ == e₂ then true
  else match e₁, e₂ with
  -- 1. `min` / `max`: `if a < b then a else b` ↔ `if a <= b then a else b` (and `then b else a`)
  | .ite (.binOp (.cmp .lt) a b) t f, .ite (.binOp (.cmp .le) a' b') t' f' =>
      a == a' && b == b' && t == t' && f == f' && ((t == a && f == b) || (t == b && f == a))
  | .ite (.binOp (.cmp .le) a b) t f, .ite (.binOp (.cmp .lt) a' b') t' f' =>
      a == a' && b == b' && t == t' && f == f' && ((t == a && f == b) || (t == b && f == a))
  -- 2. Boolean De Morgan & double negation simplification
  | .unOp .bNot (.binOp (.bool .and) a b), .binOp (.bool .or) (.unOp .bNot a') (.unOp .bNot b') =>
      a == a' && b == b'
  | .binOp (.bool .or) (.unOp .bNot a) (.unOp .bNot b), .unOp .bNot (.binOp (.bool .and) a' b') =>
      a == a' && b == b'
  | .unOp .bNot (.binOp (.bool .or) a b), .binOp (.bool .and) (.unOp .bNot a') (.unOp .bNot b') =>
      a == a' && b == b'
  | .binOp (.bool .and) (.unOp .bNot a) (.unOp .bNot b), .unOp .bNot (.binOp (.bool .or) a' b') =>
      a == a' && b == b'
  | .unOp .bNot (.unOp .bNot a), a' => a == a'
  -- 3. Empty-list fast-path removal for `listMap` and `listFoldl`
  | .ite (.isEmpty xs) (.listNil _) (.listMap fn xs'), .listMap fn' xs'' =>
      xs == xs' && xs == xs'' && fn == fn'
  | .ite (.isEmpty xs) init (.listFoldl step init' xs'), .listFoldl step' init'' xs'' =>
      xs == xs' && xs == xs'' && init == init' && init == init'' && step == step'
  | _, _ => false

private theorem extractIntRel {Δ : RelEnv} {lo hi : Int} {ρ₁ ρ₂ : ValEnv} {e₁ e₂ : Expr}
    (h : ExprRel (fun _ => True) Δ (.intRange lo hi) ρ₁ ρ₂ e₁ e₂) :
    ∃ (f₁ f₂ : Nat) (n : Int),
      eval f₁ ρ₁ e₁ = .ok (.int n) ∧ eval f₂ ρ₂ e₂ = .ok (.int n) ∧
      lo ≤ n ∧ n ≤ hi ∧ isSafeInt53 n := by
  rcases h with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  cases v₁ with
  | int a₁ => cases v₂ with
    | int _ => rcases hv with ⟨rfl, h1, h2, h3⟩; exact ⟨f₁, f₂, a₁, hf₁, hf₂, h1, h2, h3⟩
    | _ => cases hv
  | _ => cases hv

private theorem extractBoolRel {Δ : RelEnv} {ρ₁ ρ₂ : ValEnv} {e₁ e₂ : Expr}
    (h : ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ e₁ e₂) :
    ∃ (f₁ f₂ : Nat) (b : Bool), eval f₁ ρ₁ e₁ = .ok (.bool b) ∧ eval f₂ ρ₂ e₂ = .ok (.bool b) := by
  rcases h with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  cases v₁ with
  | bool b₁ => cases v₂ with
    | bool _ => cases hv; exact ⟨f₁, f₂, b₁, hf₁, hf₂⟩
    | _ => cases hv
  | _ => cases hv

private theorem extractListRel {Δ : RelEnv} {τ : Ty} {ρ₁ ρ₂ : ValEnv} {e₁ e₂ : Expr}
    (h : ExprRel (fun _ => True) Δ (.list τ) ρ₁ ρ₂ e₁ e₂) :
    ∃ (f₁ f₂ : Nat) (xs₁ xs₂ : List Val),
      eval f₁ ρ₁ e₁ = .ok (.list xs₁) ∧ eval f₂ ρ₂ e₂ = .ok (.list xs₂) ∧
      ListRel (ValRel (fun _ => True) Δ τ) xs₁ xs₂ := by
  rcases h with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  cases v₁ with
  | list xs₁ => cases v₂ with
    | list xs₂ => exact ⟨f₁, f₂, xs₁, xs₂, hf₁, hf₂, hv⟩
    | _ => cases hv
  | _ => cases hv

private theorem extractClosRel {Δ : RelEnv} {τ₁ τ₂ : Ty} {ρ₁ ρ₂ : ValEnv} {e₁ e₂ : Expr}
    (h : ExprRel (fun _ => True) Δ (.arrow τ₁ τ₂) ρ₁ ρ₂ e₁ e₂) :
    ∃ (f₁ f₂ : Nat) (cEnv₁ cEnv₂ : ValEnv) (cBody₁ cBody₂ : Expr),
      eval f₁ ρ₁ e₁ = .ok (.clos cEnv₁ cBody₁) ∧ eval f₂ ρ₂ e₂ = .ok (.clos cEnv₂ cBody₂) ∧
      (∀ a₁ a₂, ValRel (fun _ => True) Δ τ₁ a₁ a₂ →
        ExprRel (fun _ => True) Δ τ₂ (a₁ :: cEnv₁) (a₂ :: cEnv₂) cBody₁ cBody₂) := by
  rcases h with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  cases v₁ with
  | clos cEnv₁ cBody₁ => cases v₂ with
    | clos cEnv₂ cBody₂ => exact ⟨f₁, f₂, cEnv₁, cEnv₂, cBody₁, cBody₂, hf₁, hf₂, hv⟩
    | _ => cases hv
  | _ => cases hv

private theorem minMax_lt_le_logEquiv {curMod k Γ a b t f τ₁ τ₂ τ lo₁ hi₁ lo₂ hi₂}
    (ha : HasType curMod k Γ a (.intRange lo₁ hi₁))
    (hb : HasType curMod k Γ b (.intRange lo₂ hi₂))
    (ht : HasType curMod k Γ t τ₁) (hf : HasType curMod k Γ f τ₂)
    (hsubT : ∀ Δ v₁ v₂, ValRel (fun _ => True) Δ τ₁ v₁ v₂ → ValRel (fun _ => True) Δ τ v₁ v₂)
    (hsubF : ∀ Δ v₁ v₂, ValRel (fun _ => True) Δ τ₂ v₁ v₂ → ValRel (fun _ => True) Δ τ v₁ v₂)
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
    have hvt' := hsubT Δ vt₁ vt₂ hvt
    have hvf' := hsubF Δ vf₁ vf₂ hvf
    let mc₁ := max fa₁ fb₁ + 1
    let mc₂ := max fa₂ fb₂ + 1
    have hlt1 : eval mc₁ ρ₁ (.intLt a b) = .ok (.bool (decide (x < y))) := by
      simp [mc₁, eval, eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁,
            eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁, EvalResult.andThen, evalBinOp, CmpOp.eval]
    have hlt2 : eval mc₂ ρ₂ (.intLt a b) = .ok (.bool (decide (x < y))) := by
      simp [mc₂, eval, eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂,
            eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂, EvalResult.andThen, evalBinOp, CmpOp.eval]
    have hle1 : eval mc₁ ρ₁ (.intLe a b) = .ok (.bool (decide (x ≤ y))) := by
      simp [mc₁, eval, eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁,
            eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁, EvalResult.andThen, evalBinOp, CmpOp.eval]
    have hle2 : eval mc₂ ρ₂ (.intLe a b) = .ok (.bool (decide (x ≤ y))) := by
      simp [mc₂, eval, eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂,
            eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂, EvalResult.andThen, evalBinOp, CmpOp.eval]
    by_cases hlt : x < y
    · have hle : x ≤ y := by omega
      exact ⟨⟨max mc₁ ft₁ + 1, max mc₂ ft₂ + 1, vt₁, vt₂,
              by simp [eval, eval_mono (Nat.le_max_left mc₁ ft₁) hlt1, hlt,
                       eval_mono (Nat.le_max_right mc₁ ft₁) hft₁, EvalResult.andThen],
              by simp [eval, eval_mono (Nat.le_max_left mc₂ ft₂) hle2, hle,
                       eval_mono (Nat.le_max_right mc₂ ft₂) hft₂, EvalResult.andThen], hvt'⟩,
             ⟨max mc₁ ft₁ + 1, max mc₂ ft₂ + 1, vt₁, vt₂,
              by simp [eval, eval_mono (Nat.le_max_left mc₁ ft₁) hle1, hle,
                       eval_mono (Nat.le_max_right mc₁ ft₁) hft₁, EvalResult.andThen],
              by simp [eval, eval_mono (Nat.le_max_left mc₂ ft₂) hlt2, hlt,
                       eval_mono (Nat.le_max_right mc₂ ft₂) hft₂, EvalResult.andThen], hvt'⟩⟩
    · by_cases heqxy : x = y
      · subst heqxy
        have hvSame : vt₁ = .int x ∧ vt₂ = .int x ∧ vf₁ = .int x ∧ vf₂ = .int x := by
          rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨eval_deterministic hft₁ hfa₁, eval_deterministic hft₂ hfa₂,
                   eval_deterministic hff₁ hfb₁, eval_deterministic hff₂ hfb₂⟩
          · exact ⟨eval_deterministic hft₁ hfb₁, eval_deterministic hft₂ hfb₂,
                   eval_deterministic hff₁ hfa₁, eval_deterministic hff₂ hfa₂⟩
        rcases hvSame with ⟨h1, h2, h3, h4⟩
        rw [h1, h2] at hvt'; rw [h1] at hft₁; rw [h2] at hft₂; rw [h3] at hff₁; rw [h4] at hff₂
        exact ⟨⟨max mc₁ ff₁ + 1, max mc₂ ft₂ + 1, .int x, .int x,
                by simp [eval, eval_mono (Nat.le_max_left mc₁ ff₁) hlt1, hlt,
                         eval_mono (Nat.le_max_right mc₁ ff₁) hff₁, EvalResult.andThen],
                by simp [eval, eval_mono (Nat.le_max_left mc₂ ft₂) hle2,
                         eval_mono (Nat.le_max_right mc₂ ft₂) hft₂, EvalResult.andThen], hvt'⟩,
               ⟨max mc₁ ft₁ + 1, max mc₂ ff₂ + 1, .int x, .int x,
                by simp [eval, eval_mono (Nat.le_max_left mc₁ ft₁) hle1,
                         eval_mono (Nat.le_max_right mc₁ ft₁) hft₁, EvalResult.andThen],
                by simp [eval, eval_mono (Nat.le_max_left mc₂ ff₂) hlt2, hlt,
                         eval_mono (Nat.le_max_right mc₂ ff₂) hff₂, EvalResult.andThen], hvt'⟩⟩
      · have hnle : ¬ (x ≤ y) := by omega
        exact ⟨⟨max mc₁ ff₁ + 1, max mc₂ ff₂ + 1, vf₁, vf₂,
                by simp [eval, eval_mono (Nat.le_max_left mc₁ ff₁) hlt1, hlt,
                         eval_mono (Nat.le_max_right mc₁ ff₁) hff₁, EvalResult.andThen],
                by simp [eval, eval_mono (Nat.le_max_left mc₂ ff₂) hle2, hnle,
                         eval_mono (Nat.le_max_right mc₂ ff₂) hff₂, EvalResult.andThen], hvf'⟩,
               ⟨max mc₁ ff₁ + 1, max mc₂ ff₂ + 1, vf₁, vf₂,
                by simp [eval, eval_mono (Nat.le_max_left mc₁ ff₁) hle1, hnle,
                         eval_mono (Nat.le_max_right mc₁ ff₁) hff₁, EvalResult.andThen],
                by simp [eval, eval_mono (Nat.le_max_left mc₂ ff₂) hlt2, hlt,
                         eval_mono (Nat.le_max_right mc₂ ff₂) hff₂, EvalResult.andThen], hvf'⟩⟩
  exact ⟨fun Δ ρ₁ ρ₂ henv => (core Δ ρ₁ ρ₂ henv).1,
         fun Δ ρ₁ ρ₂ henv => (core Δ ρ₁ ρ₂ henv).2⟩

private theorem deMorgan_logEquiv {curMod k Γ a b} (op₁ op₂ : BoolOp)
    (hbool : ∀ x y : Bool, (!(op₁.eval x y)) = op₂.eval (!x) (!y))
    (ha : HasType curMod k Γ a .bool) (hb : HasType curMod k Γ b .bool) :
    ExprLogEquiv Γ .bool (.bNot (.binOp (.bool op₁) a b)) (.binOp (.bool op₂) (.bNot a) (.bNot b)) ∧
    ExprLogEquiv Γ .bool (.binOp (.bool op₂) (.bNot a) (.bNot b)) (.bNot (.binOp (.bool op₁) a b)) := by
  have go : ∀ Δ ρ₁ ρ₂, EnvRel (fun _ => True) Δ Γ ρ₁ ρ₂ →
      ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ (.bNot (.binOp (.bool op₁) a b)) (.binOp (.bool op₂) (.bNot a) (.bNot b)) ∧
      ExprRel (fun _ => True) Δ .bool ρ₁ ρ₂ (.binOp (.bool op₂) (.bNot a) (.bNot b)) (.bNot (.binOp (.bool op₁) a b)) := by
    intro Δ ρ₁ ρ₂ henv
    rcases extractBoolRel (relational_parametricity trivial ha henv) with ⟨fa₁, fa₂, x, hfa₁, hfa₂⟩
    rcases extractBoolRel (relational_parametricity trivial hb henv) with ⟨fb₁, fb₂, y, hfb₁, hfb₂⟩
    have e1L : eval (max fa₁ fb₁ + 2) ρ₁ (.bNot (.binOp (.bool op₁) a b)) = .ok (.bool (!(op₁.eval x y))) := by
      simp [eval, eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁, eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁,
            EvalResult.andThen, evalBinOp, evalUnOp]
    have e2L : eval (max fa₂ fb₂ + 2) ρ₂ (.bNot (.binOp (.bool op₁) a b)) = .ok (.bool (!(op₁.eval x y))) := by
      simp [eval, eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂, eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂,
            EvalResult.andThen, evalBinOp, evalUnOp]
    have e1R : eval (max fa₁ fb₁ + 2) ρ₁ (.binOp (.bool op₂) (.bNot a) (.bNot b)) = .ok (.bool (op₂.eval (!x) (!y))) := by
      simp [eval, eval_mono (Nat.le_max_left fa₁ fb₁) hfa₁, eval_mono (Nat.le_max_right fa₁ fb₁) hfb₁,
            EvalResult.andThen, evalBinOp, evalUnOp]
    have e2R : eval (max fa₂ fb₂ + 2) ρ₂ (.binOp (.bool op₂) (.bNot a) (.bNot b)) = .ok (.bool (op₂.eval (!x) (!y))) := by
      simp [eval, eval_mono (Nat.le_max_left fa₂ fb₂) hfa₂, eval_mono (Nat.le_max_right fa₂ fb₂) hfb₂,
            EvalResult.andThen, evalBinOp, evalUnOp]
    exact ⟨⟨_, _, _, _, e1L, e2R, hbool x y⟩, ⟨_, _, _, _, e1R, e2L, (hbool x y).symm⟩⟩
  exact ⟨fun Δ ρ₁ ρ₂ henv => (go Δ ρ₁ ρ₂ henv).1, fun Δ ρ₁ ρ₂ henv => (go Δ ρ₁ ρ₂ henv).2⟩

private theorem valRel_intRange_widen {lo₁ hi₁ lo₂ hi₂ : Int} (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂)
    (Δ : RelEnv) (v₁ v₂ : Val)
    (h : ValRel (fun _ => True) Δ (.intRange lo₁ hi₁) v₁ v₂) :
    ValRel (fun _ => True) Δ (.intRange lo₂ hi₂) v₁ v₂ := by
  cases v₁ with
  | int n₁ => cases v₂ with
    | int n₂ =>
        rcases h with ⟨rfl, h1, h2, hs⟩
        exact ⟨rfl, by omega, by omega, hs⟩
    | _ => cases h
  | _ => cases h

/-- Core soundness lemma: whenever `isProvablyEquiv e₁ e₂ = true` and `e₁` is well-typed,
    `e₂` has the EXACT same type `τ` AND is logically equivalent to `e₁`. -/
theorem isProvablyEquiv_typed_and_logEquiv {curMod k Γ e₁ e₂ τ}
    (ht : HasType curMod k Γ e₁ τ)
    (heq : isProvablyEquiv e₁ e₂ = true) :
    HasType curMod k Γ e₂ τ ∧ ExprLogEquiv Γ τ e₁ e₂ := by
  by_cases hsame : e₁ = e₂
  · subst hsame; exact ⟨ht, fun _ _ _ henv => relational_parametricity trivial ht henv⟩
  · have hne : (e₁ == e₂) = false := beq_false_of_ne hsame
    simp only [isProvablyEquiv, hne, Bool.false_eq_true, ↓reduceIte] at heq
    split at heq
    · -- Rule 1a: `ite (a < b) t f` → `ite (a <= b) t f`
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hbr⟩
      cases ht with
      | ite hc ht1 hf1 => cases hc with | cmpBin ha hb =>
          exact ⟨.ite (.cmpBin ha hb) ht1 hf1, (minMax_lt_le_logEquiv ha hb ht1 hf1 (fun _ _ _ h => h) (fun _ _ _ h => h) hbr).1⟩
      | iteInt hc ht1 hf1 => cases hc with | cmpBin ha hb =>
          exact ⟨.iteInt (.cmpBin ha hb) ht1 hf1,
                 (minMax_lt_le_logEquiv ha hb ht1 hf1
                   (valRel_intRange_widen (by omega) (by omega))
                   (valRel_intRange_widen (by omega) (by omega)) hbr).1⟩
    · -- Rule 1b: `ite (a <= b) t f` → `ite (a < b) t f`
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hbr⟩
      cases ht with
      | ite hc ht1 hf1 => cases hc with | cmpBin ha hb =>
          exact ⟨.ite (.cmpBin ha hb) ht1 hf1, (minMax_lt_le_logEquiv ha hb ht1 hf1 (fun _ _ _ h => h) (fun _ _ _ h => h) hbr).2⟩
      | iteInt hc ht1 hf1 => cases hc with | cmpBin ha hb =>
          exact ⟨.iteInt (.cmpBin ha hb) ht1 hf1,
                 (minMax_lt_le_logEquiv ha hb ht1 hf1
                   (valRel_intRange_widen (by omega) (by omega))
                   (valRel_intRange_widen (by omega) (by omega)) hbr).2⟩
    · -- Rule 2a: `!(a && b)` → `!a || !b`
      simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, rfl⟩
      cases ht with | bNot h1 => cases h1 with | boolBin ha hb =>
        exact ⟨.boolBin (.bNot ha) (.bNot hb),
               (deMorgan_logEquiv .and .or (by intro x y; cases x <;> cases y <;> rfl) ha hb).1⟩
    · -- Rule 2b: `!a || !b` → `!(a && b)`
      simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, rfl⟩
      cases ht with | boolBin h1 h2 => cases h1 with | bNot ha => cases h2 with | bNot hb =>
        exact ⟨.bNot (.boolBin ha hb),
               (deMorgan_logEquiv .and .or (by intro x y; cases x <;> cases y <;> rfl) ha hb).2⟩
    · -- Rule 2c: `!(a || b)` → `!a && !b`
      simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, rfl⟩
      cases ht with | bNot h1 => cases h1 with | boolBin ha hb =>
        exact ⟨.boolBin (.bNot ha) (.bNot hb),
               (deMorgan_logEquiv .or .and (by intro x y; cases x <;> cases y <;> rfl) ha hb).1⟩
    · -- Rule 2d: `!a && !b` → `!(a || b)`
      simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, rfl⟩
      cases ht with | boolBin h1 h2 => cases h1 with | bNot ha => cases h2 with | bNot hb =>
        exact ⟨.bNot (.boolBin ha hb),
               (deMorgan_logEquiv .or .and (by intro x y; cases x <;> cases y <;> rfl) ha hb).2⟩
    · -- Rule 2e: `!!a` → `a`
      simp only [beq_iff_eq] at heq; subst heq
      cases ht with | bNot h1 => cases h1 with | bNot ha =>
        refine ⟨ha, fun Δ ρ₁ ρ₂ henv => ?_⟩
        rcases extractBoolRel (relational_parametricity trivial ha henv) with ⟨fa₁, fa₂, x, hfa₁, hfa₂⟩
        exact ⟨fa₁ + 2, fa₂, .bool (!!x), .bool x,
               by simp [eval, hfa₁, EvalResult.andThen, evalUnOp], hfa₂, by cases x <;> rfl⟩
    · -- Rule 3a: `ite (isEmpty xs) [] (listMap fn xs)` → `listMap fn xs`
      rename_i xs τNil fn _ _ _
      simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      cases ht with
      | ite hc _ hmap => cases hc with | isEmpty hxs =>
          refine ⟨hmap, fun Δ ρ₁ ρ₂ henv => ?_⟩
          rcases extractListRel (relational_parametricity trivial hxs henv) with ⟨fx₁, fx₂, ls₁, ls₂, hfx₁, hfx₂, hvx⟩
          rcases relational_parametricity trivial hmap henv with ⟨fm₁, fm₂, vm₁, vm₂, hfm₁, hfm₂, hvm⟩
          cases ls₁ with
          | nil =>
              cases hvx
              cases hmap with | listMap hfn _ =>
                rcases extractClosRel (relational_parametricity trivial hfn henv) with ⟨_, ff₂, _, _, _, _, _, hff₂, _⟩
                exact ⟨fx₁ + 2, max ff₂ fx₂ + 1, .list [], .list [],
                       by simp [eval, hfx₁, EvalResult.andThen],
                       by simp [eval, eval_mono (Nat.le_max_left ff₂ fx₂) hff₂,
                                eval_mono (Nat.le_max_right ff₂ fx₂) hfx₂, evalListMap, EvalResult.andThen], .nil⟩
          | cons _ _ =>
              have hc1 : eval (fx₁ + 1) ρ₁ (.isEmpty xs) = .ok (.bool false) := by
                simp [eval, hfx₁, EvalResult.andThen]
              exact ⟨max (fx₁ + 1) fm₁ + 1, fm₂, vm₁, vm₂,
                     by simp [eval, eval_mono (Nat.le_max_left (fx₁ + 1) fm₁) hc1,
                              eval_mono (Nat.le_max_right (fx₁ + 1) fm₁) hfm₁, EvalResult.andThen], hfm₂, hvm⟩
      | iteInt _ hnil _ => cases hnil
    · -- Rule 3b: `ite (isEmpty xs) init (listFoldl step init xs)` → `listFoldl step init xs`
      rename_i xs init step _ _ _ _ _
      simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases ht with
      | ite hc hinit hfold => cases hc with | isEmpty hxs =>
          refine ⟨hfold, fun Δ ρ₁ ρ₂ henv => ?_⟩
          rcases extractListRel (relational_parametricity trivial hxs henv) with ⟨fx₁, fx₂, ls₁, ls₂, hfx₁, hfx₂, hvx⟩
          rcases relational_parametricity trivial hinit henv with ⟨fi₁, fi₂, vi₁, vi₂, hfi₁, hfi₂, hvi⟩
          rcases relational_parametricity trivial hfold henv with ⟨ff₁, ff₂, vf₁, vf₂, hff₁, hff₂, hvf⟩
          cases ls₁ with
          | nil =>
              cases hvx
              cases hfold with | listFoldl hstep _ _ =>
                rcases extractClosRel (relational_parametricity trivial hstep henv) with ⟨_, fs₂, _, _, _, _, _, hfs₂, _⟩
                have hc1 : eval (fx₁ + 1) ρ₁ (.isEmpty xs) = .ok (.bool true) := by
                  simp [eval, hfx₁, EvalResult.andThen]
                let m₂ := max fs₂ (max fi₂ fx₂)
                exact ⟨max (fx₁ + 1) fi₁ + 1, m₂ + 1, vi₁, vi₂,
                       by simp [eval, eval_mono (Nat.le_max_left (fx₁ + 1) fi₁) hc1,
                                eval_mono (Nat.le_max_right (fx₁ + 1) fi₁) hfi₁, EvalResult.andThen],
                       by simp [eval, eval_mono (f₂ := m₂) (by omega) hfs₂,
                                eval_mono (f₂ := m₂) (by omega) hfi₂,
                                eval_mono (f₂ := m₂) (by omega) hfx₂, evalListFoldl, EvalResult.andThen], hvi⟩
          | cons _ _ =>
              have hc1 : eval (fx₁ + 1) ρ₁ (.isEmpty xs) = .ok (.bool false) := by
                simp [eval, hfx₁, EvalResult.andThen]
              exact ⟨max (fx₁ + 1) ff₁ + 1, ff₂, vf₁, vf₂,
                     by simp [eval, eval_mono (Nat.le_max_left (fx₁ + 1) ff₁) hc1,
                              eval_mono (Nat.le_max_right (fx₁ + 1) ff₁) hff₁, EvalResult.andThen], hff₂, hvf⟩
      | iteInt hc hinit hfold =>
          rename_i lo₁ hi₁ _ _
          cases hc with | isEmpty hxs =>
          cases hfold with | listFoldl hstep hinit' hxs' =>
            cases hasType_unique hinit hinit'
            have hmin : min lo₁ lo₁ = lo₁ := by omega
            have hmax : max hi₁ hi₁ = hi₁ := by omega
            rw [hmin, hmax]
            refine ⟨.listFoldl hstep hinit' hxs', fun Δ ρ₁ ρ₂ henv => ?_⟩
            rcases extractListRel (relational_parametricity trivial hxs henv) with ⟨fx₁, fx₂, ls₁, ls₂, hfx₁, hfx₂, hvx⟩
            rcases relational_parametricity trivial hinit henv with ⟨fi₁, fi₂, vi₁, vi₂, hfi₁, hfi₂, hvi⟩
            rcases relational_parametricity trivial (.listFoldl hstep hinit' hxs') henv with ⟨ff₁, ff₂, vf₁, vf₂, hff₁, hff₂, hvf⟩
            cases ls₁ with
            | nil =>
                cases hvx
                rcases extractClosRel (relational_parametricity trivial hstep henv) with ⟨_, fs₂, _, _, _, _, _, hfs₂, _⟩
                have hc1 : eval (fx₁ + 1) ρ₁ (.isEmpty xs) = .ok (.bool true) := by
                  simp [eval, hfx₁, EvalResult.andThen]
                let m₂ := max fs₂ (max fi₂ fx₂)
                exact ⟨max (fx₁ + 1) fi₁ + 1, m₂ + 1, vi₁, vi₂,
                       by simp [eval, eval_mono (Nat.le_max_left (fx₁ + 1) fi₁) hc1,
                                eval_mono (Nat.le_max_right (fx₁ + 1) fi₁) hfi₁, EvalResult.andThen],
                       by simp [eval, eval_mono (f₂ := m₂) (by omega) hfs₂,
                                eval_mono (f₂ := m₂) (by omega) hfi₂,
                                eval_mono (f₂ := m₂) (by omega) hfx₂, evalListFoldl, EvalResult.andThen], hvi⟩
            | cons _ _ =>
                have hc1 : eval (fx₁ + 1) ρ₁ (.isEmpty xs) = .ok (.bool false) := by
                  simp [eval, hfx₁, EvalResult.andThen]
                exact ⟨max (fx₁ + 1) ff₁ + 1, ff₂, vf₁, vf₂,
                       by simp [eval, eval_mono (Nat.le_max_left (fx₁ + 1) ff₁) hc1,
                                eval_mono (Nat.le_max_right (fx₁ + 1) ff₁) hff₁, EvalResult.andThen], hff₂, hvf⟩
    · cases heq

/-- Full contextual equivalence predicate on pure Mini-TS expressions using hole-indexed `HasTypeH`. -/
def ContextuallyEquiv (curMod : ModuleId) (k : Nat) (Γ : TyCtx) (τ : Ty) (e₁ e₂ : Expr) : Prop :=
  HasType curMod k Γ e₂ τ ∧
  ∀ {Γ_out : TyCtx} {τ_out : Ty} (C : Expr),
    HasTypeH curMod (some (k, Γ, τ)) 0 Γ_out C τ_out →
    IsObservableTy τ_out →
    ∀ (ρ : ValEnv), EnvMatches ρ Γ_out →
      ∃ v : Val, EvalTo ρ (C.plug e₁) v ∧ EvalTo ρ (C.plug e₂) v

/-- Pillar 4 (`equiv_mutant_contextual_sound`):
    Whenever `isProvablyEquiv e₁ e₂ = true` on a well-typed pure Mini-TS expression `e₁`,
    `e₂` preserves the exact type `τ` AND `C.plug e₁` and `C.plug e₂` produce the exact same
    value `v` in EVERY typed surrounding pure context `C` at observable type `τ_out`. -/
theorem equiv_mutant_contextual_sound
    {curMod : ModuleId} {k : Nat} {Γ : TyCtx} {e₁ e₂ : Expr} {τ : Ty}
    (ht : HasType curMod k Γ e₁ τ)
    (heq : isProvablyEquiv e₁ e₂ = true) :
    ContextuallyEquiv curMod k Γ τ e₁ e₂ := by
  rcases isProvablyEquiv_typed_and_logEquiv ht heq with ⟨ht₂, hlog⟩
  refine ⟨ht₂, fun C hC hobs ρ henv => ?_⟩
  rcases ctx_logEquiv_congruence hC hlog emptyRelEnv ρ ρ henv with ⟨f₁, f₂, v₁, v₂, hf₁, hf₂, hv⟩
  have hveq := valRel_eq_of_observable hobs hv
  subst hveq
  exact ⟨v₁, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩

end SoundTs
