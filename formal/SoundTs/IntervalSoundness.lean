import SoundTs.Parametricity

/-!
# SoundTs.IntervalSoundness

Pillar 2: Soundness of arbitrary-precision 53-bit integer interval analysis integrated directly
into Mini-TS `Expr` (including `letE`, `intSeal`, `+`, `-`, `*`, unary `-`).
-/

namespace SoundTs

/-- Pillar 2 (`interval53_soundness`):
    Any Mini-TS expression typed at `Ty.intRange lo hi` evaluates cleanly with ZERO intermediate
    53-bit overflow to an integer `n` inside `[lo, hi]` and `±(2^53 - 1)`. -/
theorem interval53_soundness
    {curMod : ModuleId} {Γ : TyCtx} {e : Expr} {lo hi : Int} {ρ : ValEnv}
    (ht : HasType curMod 0 Γ e (.intRange lo hi))
    (henv : EnvMatches ρ Γ) :
    ∃ (fuel : Nat) (n : Int),
      eval fuel ρ e = .ok (.int n) ∧
      lo ≤ n ∧ n ≤ hi ∧ isSafeInt53 n := by
  rcases pure_total_soundness ht henv with ⟨fuel, v, hev, hv⟩
  cases v with
  | int n => rcases hv with ⟨_, hlo, hhi, hsafe⟩; exact ⟨fuel, n, hev, hlo, hhi, hsafe⟩
  | _ => cases hv

-- Computable arbitrary-precision 53-bit interval & boolean-condition checker for Mini-TS expressions.
mutual
  def inferBool : TyCtx → Expr → Bool
    | Γ, .var idx =>
        match Γ[idx]? with
        | some .bool => true
        | _          => false
    | _, .lit (.bool _) => true
    | Γ, .binOp (.cmp _) e₁ e₂ =>
        (inferInterval Γ e₁).isSome && (inferInterval Γ e₂).isSome
    | Γ, .binOp (.bool _) e₁ e₂ =>
        inferBool Γ e₁ && inferBool Γ e₂
    | Γ, .unOp .bNot e₁ =>
        inferBool Γ e₁
    | _, _ => false

  def inferInterval : TyCtx → Expr → Option Interval
    | Γ, .var idx =>
        match Γ[idx]? with
        | some (.intRange lo hi) => some ⟨lo, hi⟩
        | _                      => none
    | _, .lit (.int n) =>
        if isSafeInt53Bool n then some ⟨n, n⟩ else none
    | Γ, .binOp (.arith op) e₁ e₂ =>
        match inferInterval Γ e₁, inferInterval Γ e₂ with
        | some iv₁, some iv₂ => op.interval53 iv₁ iv₂
        | _, _               => none
    | Γ, .unOp .neg e₁ =>
        match inferInterval Γ e₁ with
        | some iv₁ => Interval.neg53 iv₁
        | none     => none
    | Γ, .intSeal lo hi e₁ =>
        match inferInterval Γ e₁ with
        | some iv₁ =>
            if Interval.isValid53Bool ⟨lo, hi⟩ && iv₁.subBool ⟨lo, hi⟩ then some ⟨lo, hi⟩ else none
        | none => none
    | Γ, .ite c t f =>
        if inferBool Γ c then
          match inferInterval Γ t, inferInterval Γ f with
          | some ivT, some ivF => some ⟨min ivT.lo ivF.lo, max ivT.hi ivF.hi⟩
          | _, _               => none
        else none
    | Γ, .letE e₁ e₂ =>
        match inferInterval Γ e₁ with
        | some iv₁ => inferInterval (.intRange iv₁.lo iv₁.hi :: Γ) e₂
        | none     => none
    | _, _ => none
end

/-- Soundness of the executable interval & boolean checkers into `HasType`. -/
theorem inferBool_and_interval_hasType {curMod : ModuleId} (e : Expr) :
    (∀ Γ, inferBool Γ e = true → HasType curMod 0 Γ e .bool) ∧
    (∀ Γ iv, inferInterval Γ e = some iv → HasType curMod 0 Γ e (.intRange iv.lo iv.hi)) := by
  induction e with
  | var idx =>
      constructor
      · intro Γ h; simp only [inferBool] at h
        cases hget : Γ[idx]? with
        | none => rw [hget] at h; cases h
        | some τ => rw [hget] at h; cases τ <;> first | exact .var hget | cases h
      · intro Γ iv h; simp only [inferInterval] at h
        cases hget : Γ[idx]? with
        | none => rw [hget] at h; cases h
        | some τ => rw [hget] at h; cases τ with
          | intRange lo hi => injection h with hiv; subst hiv; exact .var hget
          | _ => cases h
  | lit l =>
      constructor
      · intro Γ h; cases l with
        | bool b => exact .boolLit
        | _ => simp [inferBool] at h
      · intro Γ iv h; cases l with
        | int n =>
            simp only [inferInterval] at h
            split at h
            · rename_i hs; injection h with hiv; subst hiv
              exact .intLit ((isSafeInt53Bool_iff n).mp hs)
            · cases h
        | _ => simp [inferInterval] at h
  | binOp op e₁ e₂ ih₁ ih₂ =>
      constructor
      · intro Γ h; cases op with
        | cmp cop =>
            simp only [inferBool, Bool.and_eq_true] at h
            cases h1 : inferInterval Γ e₁ with
            | none => rw [h1] at h; cases h.1
            | some iv₁ => cases h2 : inferInterval Γ e₂ with
              | none => rw [h2] at h; cases h.2
              | some iv₂ => exact .cmpBin (ih₁.2 Γ iv₁ h1) (ih₂.2 Γ iv₂ h2)
        | bool bop =>
            simp only [inferBool, Bool.and_eq_true] at h
            exact .boolBin (ih₁.1 Γ h.1) (ih₂.1 Γ h.2)
        | arith _ => simp [inferBool] at h
      · intro Γ iv h; cases op with
        | arith aop =>
            simp only [inferInterval] at h
            cases h1 : inferInterval Γ e₁ with
            | none => rw [h1] at h; cases h
            | some iv₁ =>
                rw [h1] at h
                cases h2 : inferInterval Γ e₂ with
                | none => rw [h2] at h; cases h
                | some iv₂ => rw [h2] at h; exact .arithBin (ih₁.2 Γ iv₁ h1) (ih₂.2 Γ iv₂ h2) h
        | _ => simp [inferInterval] at h
  | unOp op e₁ ih₁ =>
      constructor
      · intro Γ h; cases op with
        | bNot => simp only [inferBool] at h; exact .bNot (ih₁.1 Γ h)
        | neg  => simp [inferBool] at h
      · intro Γ iv h; cases op with
        | neg =>
            simp only [inferInterval] at h
            cases h1 : inferInterval Γ e₁ with
            | none => rw [h1] at h; cases h
            | some iv₁ => rw [h1] at h; exact .intNeg (ih₁.2 Γ iv₁ h1) h
        | _ => simp [inferInterval] at h
  | intSeal lo hi e₁ ih₁ =>
      constructor
      · intro Γ h; simp [inferBool] at h
      · intro Γ iv h
        simp only [inferInterval] at h
        cases h1 : inferInterval Γ e₁ with
        | none => rw [h1] at h; cases h
        | some iv₁ =>
            rw [h1] at h; dsimp only at h
            split at h
            · rename_i hcond; injection h with hiv; subst hiv
              simp only [Bool.and_eq_true] at hcond
              exact .intSeal (ih₁.2 Γ iv₁ h1)
                ((Interval.isValid53Bool_iff ⟨lo, hi⟩).mp hcond.1)
                ((Interval.subBool_iff iv₁ ⟨lo, hi⟩).mp hcond.2)
            · cases h
  | ite c t f ihc iht ihf =>
      constructor
      · intro Γ h; simp [inferBool] at h
      · intro Γ iv h
        simp only [inferInterval] at h
        split at h
        · rename_i hc
          cases ht : inferInterval Γ t with
          | none => rw [ht] at h; cases h
          | some ivT =>
              rw [ht] at h
              cases hf : inferInterval Γ f with
              | none => rw [hf] at h; cases h
              | some ivF =>
                  rw [hf] at h; injection h with hiv; subst hiv
                  exact .iteInt (ihc.1 Γ hc) (iht.2 Γ ivT ht) (ihf.2 Γ ivF hf)
        · cases h
  | letE e₁ e₂ ih₁ ih₂ =>
      constructor
      · intro Γ h; simp [inferBool] at h
      · intro Γ iv h
        simp only [inferInterval] at h
        cases h1 : inferInterval Γ e₁ with
        | none => rw [h1] at h; cases h
        | some iv₁ => rw [h1] at h; exact .letE (ih₁.2 Γ iv₁ h1) (ih₂.2 _ iv h)
  | _ =>
      exact ⟨fun _ h => by simp [inferBool] at h, fun _ _ h => by simp [inferInterval] at h⟩

/-- Soundness of the executable interval checker `inferInterval` into `HasType`. -/
theorem inferInterval_hasType {curMod : ModuleId} {Γ : TyCtx} {e : Expr} {iv : Interval}
    (h : inferInterval Γ e = some iv) :
    HasType curMod 0 Γ e (.intRange iv.lo iv.hi) :=
  (inferBool_and_interval_hasType e).2 Γ iv h

/-- End-to-end executable soundness: if `inferInterval Γ e = some iv`, then evaluation on ANY
    matching environment succeeds with zero intermediate 53-bit overflow and stays inside `iv`. -/
theorem inferInterval_sound {Γ : TyCtx} {e : Expr} {iv : Interval} {ρ : ValEnv}
    (h : inferInterval Γ e = some iv)
    (henv : EnvMatches ρ Γ) :
    ∃ (fuel : Nat) (n : Int),
      eval fuel ρ e = .ok (.int n) ∧
      iv.lo ≤ n ∧ n ≤ iv.hi ∧ isSafeInt53 n :=
  interval53_soundness (curMod := "interval") (inferInterval_hasType h) henv

end SoundTs
