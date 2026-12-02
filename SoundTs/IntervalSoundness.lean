import SoundTs.Parametricity

/-!
# SoundTs.IntervalSoundness

Pillar 2: Soundness of arbitrary-precision 53-bit integer interval analysis integrated directly
into Mini-TS `Expr` (including `letE`, `ite`, `intAdd`, `intSub`, `intMul`, `intNeg`, `intSeal`).

Because `SoundTs.Semantics.eval` checks `isSafeInt53` at EVERY intermediate arithmetic step and
returns `.overflow` on any intermediate breach of `±(2^53 - 1)`, proving that `eval` terminates
with `.ok (.int n)` guarantees BOTH:
1. ZERO intermediate overflow at every `+`, `-`, `*`, and unary `-` step, AND
2. `lo ≤ n ∧ n ≤ hi ∧ isSafeInt53 n` for the final value.

We also provide an executable, computable interval checker `inferInterval` proved sound into
`HasType`, and verify `DESIGN.md`'s `calcTotal(p: Price, q: Qty, fee: Price): OrderTotal`
(both valid and rejected overflow/out-of-range cases).
-/

namespace SoundTs

/-- Pillar 2 (`interval53_soundness`):
    Any Mini-TS expression typed at `Ty.intRange lo hi` (including `let` bindings, `if` branches,
    intermediate `+`/`-`/`*`/`neg`, and `IntRange.seal`) evaluates cleanly with ZERO intermediate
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
  | int n =>
      rcases hv with ⟨_, hlo, hhi, hsafe⟩
      exact ⟨fuel, n, hev, hlo, hhi, hsafe⟩
  | _ => cases hv

/-- Computable interval type-checker for Mini-TS integer expressions (including `letE` and
    `intSeal`), using arbitrary-precision `Int` arithmetic so the checker itself never overflows. -/
def inferInterval : TyCtx → Expr → Option Interval
  | Γ, .var idx =>
      match Γ[idx]? with
      | some (.intRange lo hi) => some ⟨lo, hi⟩
      | _                      => none
  | _, .intLit n =>
      if isSafeInt53Bool n then some ⟨n, n⟩ else none
  | Γ, .intAdd e₁ e₂ =>
      match inferInterval Γ e₁, inferInterval Γ e₂ with
      | some iv₁, some iv₂ => Interval.add53 iv₁ iv₂
      | _, _               => none
  | Γ, .intSub e₁ e₂ =>
      match inferInterval Γ e₁, inferInterval Γ e₂ with
      | some iv₁, some iv₂ => Interval.sub53 iv₁ iv₂
      | _, _               => none
  | Γ, .intMul e₁ e₂ =>
      match inferInterval Γ e₁, inferInterval Γ e₂ with
      | some iv₁, some iv₂ => Interval.mul53 iv₁ iv₂
      | _, _               => none
  | Γ, .intNeg e₁ =>
      match inferInterval Γ e₁ with
      | some iv₁ => Interval.neg53 iv₁
      | none     => none
  | Γ, .intSeal lo hi e₁ =>
      match inferInterval Γ e₁ with
      | some iv₁ =>
          if Interval.isValid53Bool ⟨lo, hi⟩ && iv₁.subBool ⟨lo, hi⟩ then
            some ⟨lo, hi⟩
          else
            none
      | none => none
  | Γ, .letE e₁ e₂ =>
      match inferInterval Γ e₁ with
      | some iv₁ => inferInterval (.intRange iv₁.lo iv₁.hi :: Γ) e₂
      | none     => none
  | _, _ => none

/-- Soundness of the executable interval checker `inferInterval` into `HasType`. -/
theorem inferInterval_hasType {curMod : ModuleId} {Γ : TyCtx} {e : Expr} {iv : Interval}
    (h : inferInterval Γ e = some iv) :
    HasType curMod 0 Γ e (.intRange iv.lo iv.hi) := by
  induction e generalizing Γ iv with
  | var idx =>
      simp only [inferInterval] at h
      cases hget : Γ[idx]? with
      | none => rw [hget] at h; cases h
      | some τ =>
          rw [hget] at h
          cases τ with
          | intRange lo hi =>
              injection h with hiv
              subst hiv
              exact .var hget
          | _ => cases h
  | intLit n =>
      simp only [inferInterval] at h
      split at h
      · rename_i hs
        injection h with hiv
        subst hiv
        exact .intLit ((isSafeInt53Bool_iff n).mp hs)
      · cases h
  | intAdd e₁ e₂ ih₁ ih₂ =>
      simp only [inferInterval] at h
      cases h1 : inferInterval Γ e₁ with
      | none => rw [h1] at h; cases h
      | some iv₁ =>
          rw [h1] at h
          cases h2 : inferInterval Γ e₂ with
          | none => rw [h2] at h; cases h
          | some iv₂ =>
              rw [h2] at h
              exact .intAdd (ih₁ h1) (ih₂ h2) h
  | intSub e₁ e₂ ih₁ ih₂ =>
      simp only [inferInterval] at h
      cases h1 : inferInterval Γ e₁ with
      | none => rw [h1] at h; cases h
      | some iv₁ =>
          rw [h1] at h
          cases h2 : inferInterval Γ e₂ with
          | none => rw [h2] at h; cases h
          | some iv₂ =>
              rw [h2] at h
              exact .intSub (ih₁ h1) (ih₂ h2) h
  | intMul e₁ e₂ ih₁ ih₂ =>
      simp only [inferInterval] at h
      cases h1 : inferInterval Γ e₁ with
      | none => rw [h1] at h; cases h
      | some iv₁ =>
          rw [h1] at h
          cases h2 : inferInterval Γ e₂ with
          | none => rw [h2] at h; cases h
          | some iv₂ =>
              rw [h2] at h
              exact .intMul (ih₁ h1) (ih₂ h2) h
  | intNeg e₁ ih₁ =>
      simp only [inferInterval] at h
      cases h1 : inferInterval Γ e₁ with
      | none => rw [h1] at h; cases h
      | some iv₁ =>
          rw [h1] at h
          exact .intNeg (ih₁ h1) h
  | intSeal lo hi e₁ ih₁ =>
      simp only [inferInterval] at h
      cases h1 : inferInterval Γ e₁ with
      | none => rw [h1] at h; cases h
      | some iv₁ =>
          rw [h1] at h; dsimp only at h
          split at h
          · rename_i hcond
            injection h with hiv
            subst hiv
            simp only [Bool.and_eq_true] at hcond
            exact .intSeal (ih₁ h1)
              ((Interval.isValid53Bool_iff ⟨lo, hi⟩).mp hcond.1)
              ((Interval.subBool_iff iv₁ ⟨lo, hi⟩).mp hcond.2)
          · cases h
  | letE e₁ e₂ ih₁ ih₂ =>
      simp only [inferInterval] at h
      cases h1 : inferInterval Γ e₁ with
      | none => rw [h1] at h; cases h
      | some iv₁ =>
          rw [h1] at h
          exact .letE (ih₁ h1) (ih₂ h)
  | _ => simp [inferInterval] at h

/-- End-to-end executable soundness: if `inferInterval Γ e = some iv`, then evaluation on ANY
    matching environment succeeds with zero intermediate 53-bit overflow and stays inside `iv`. -/
theorem inferInterval_sound {Γ : TyCtx} {e : Expr} {iv : Interval} {ρ : ValEnv}
    (h : inferInterval Γ e = some iv)
    (henv : EnvMatches ρ Γ) :
    ∃ (fuel : Nat) (n : Int),
      eval fuel ρ e = .ok (.int n) ∧
      iv.lo ≤ n ∧ n ≤ iv.hi ∧ isSafeInt53 n :=
  interval53_soundness (curMod := "interval") (inferInterval_hasType h) henv

/-! ### Concrete Examples from `DESIGN.md` (`calcTotal` accepted / rejected) -/

/-- `Price = IntRange("Price", 0, 1_000_000)`. -/
def tyPrice : Ty := .intRange 0 1000000

/-- `Qty = IntRange("Qty", 1, 999)`. -/
def tyQty : Ty := .intRange 1 999

/-- `OrderTotal = IntRange("OrderTotal", 0, 1_000_000_000)`. -/
def tyOrderTotal : Ty := .intRange 0 1000000000

/-- Context `[fee: Price, q: Qty, p: Price]` for `calcTotal(p, q, fee)`. -/
def calcTotalCtx : TyCtx := [tyPrice, tyQty, tyPrice]

/-- `const sub = p * q; return OrderTotal.seal(sub + fee);` (tests `letE` + `intMul` + `intAdd` + `intSeal`). -/
def calcTotalBody : Expr :=
  .letE (.intMul (.var 2) (.var 1))
        (.intSeal 0 1000000000 (.intAdd (.var 0) (.var 1)))

/-- Valid `calcTotal`: statically inferred as `[0, 1_000_000_000]` and proved 53-bit safe for ALL inputs. -/
theorem calcTotal_accepted :
    inferInterval calcTotalCtx calcTotalBody = some ⟨0, 1000000000⟩ := by
  decide

theorem calcTotal_always_safe (p q fee : Int)
    (hp : 0 ≤ p ∧ p ≤ 1000000)
    (hq : 1 ≤ q ∧ q ≤ 999)
    (hfee : 0 ≤ fee ∧ fee ≤ 1000000) :
    ∃ (fuel : Nat) (total : Int),
      eval fuel [.int fee, .int q, .int p] calcTotalBody = .ok (.int total) ∧
      0 ≤ total ∧ total ≤ 1000000000 ∧ isSafeInt53 total := by
  have henv : EnvMatches [.int fee, .int q, .int p] calcTotalCtx := by
    refine ⟨⟨rfl, hfee.1, hfee.2, ?_⟩, ⟨rfl, hq.1, hq.2, ?_⟩, ⟨rfl, hp.1, hp.2, ?_⟩, trivial⟩
    · unfold isSafeInt53 MIN_SAFE_INT MAX_SAFE_INT; omega
    · unfold isSafeInt53 MIN_SAFE_INT MAX_SAFE_INT; omega
    · unfold isSafeInt53 MIN_SAFE_INT MAX_SAFE_INT; omega
  exact inferInterval_sound calcTotal_accepted henv

/-- Negative example 1: sealing into `[0, 999_000_000]` when `p * q + fee` can reach `1_000_000_000`
    is statically rejected! -/
def calcTotalTooTight : Expr :=
  .letE (.intMul (.var 2) (.var 1))
        (.intSeal 0 999000000 (.intAdd (.var 0) (.var 1)))

theorem calcTotalTooTight_rejected :
    inferInterval calcTotalCtx calcTotalTooTight = none := by
  decide

/-- Negative example 2: intermediate 53-bit overflow `(10^9 * 10^9) - (10^9 * 10^9)` is statically
    rejected even though the mathematical result would be 0. -/
def intermediateOverflowExpr : Expr :=
  .intSub (.intMul (.var 0) (.var 0)) (.intMul (.var 0) (.var 0))

theorem intermediateOverflow_rejected :
    inferInterval [.intRange 0 1000000000] intermediateOverflowExpr = none := by
  decide

end SoundTs
