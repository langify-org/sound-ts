import SoundTs.Parametricity

/-!
# SoundTs.FiniteExhaustive

Pillar 5: Exhaustive verification over finite Mini-TS domains (`finite_domain_exhaustive_sound`).

For any finite type `τ` (`unit`, `bool`, bounded `intRange lo hi`, finite products, finite sums /
tagged unions / enums, and finite `Sealed` types), passing a check over the computable enumeration
`enumFinite τ hfin` is a COMPLETE mathematical proof of `∀ v, ValHasType v τ → P v = true`
with ZERO testing assumption `h_T`!
-/

namespace SoundTs

/-- Structural witness that a Mini-TS type `τ` has finitely many runtime values
    (living in `Type` so `enumFinite` is directly computable!). -/
inductive FiniteTyWitness : Ty → Type where
  | unit     : FiniteTyWitness .unit
  | bool     : FiniteTyWitness .bool
  | intRange : (lo hi : Int) → Interval.isValid53 ⟨lo, hi⟩ → FiniteTyWitness (.intRange lo hi)
  | prod     : {a b : Ty} → FiniteTyWitness a → FiniteTyWitness b → FiniteTyWitness (.prod a b)
  | sum      : {a b : Ty} → FiniteTyWitness a → FiniteTyWitness b → FiniteTyWitness (.sum a b)
  | sealed   : (owner : ModuleId) → (name : String) → {inner : Ty} →
               FiniteTyWitness inner → FiniteTyWitness (.sealed owner name inner)

/-- Enumerate integers `[start, start + 1, ..., start + count - 1]`. -/
def enumIntSpan (start : Int) : Nat → List Val
  | 0     => []
  | k + 1 => .int start :: enumIntSpan (start + 1) k

private theorem mem_enumIntSpan_iff (start : Int) (count : Nat) (v : Val) :
    v ∈ enumIntSpan start count ↔
    ∃ n : Int, v = .int n ∧ start ≤ n ∧ n < start + (count : Int) := by
  induction count generalizing start with
  | zero =>
      simp [enumIntSpan]
  | succ k ih =>
      simp only [enumIntSpan, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨n, rfl, h1, h2⟩)
        · exact ⟨start, rfl, Int.le_refl _, by omega⟩
        · exact ⟨n, rfl, by omega, by omega⟩
      · rintro ⟨n, rfl, h1, h2⟩
        by_cases heq : n = start
        · left; subst heq; rfl
        · right; exact ⟨n, rfl, by omega, by omega⟩

/-- Computable Cartesian product of two value lists as `Val.pair`. -/
def listProdVals (xs ys : List Val) : List Val :=
  xs.flatMap fun x => ys.map fun y => .pair x y

private theorem mem_listProdVals_iff (xs ys : List Val) (v : Val) :
    v ∈ listProdVals xs ys ↔ ∃ x y, v = .pair x y ∧ x ∈ xs ∧ y ∈ ys := by
  simp only [listProdVals, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, rfl, hx, hy⟩
  · rintro ⟨x, y, rfl, hx, hy⟩
    exact ⟨x, hx, y, hy, rfl⟩

/-- Computable complete enumeration of EVERY runtime value inhabiting a finite Mini-TS type `τ`. -/
def enumFinite : {τ : Ty} → FiniteTyWitness τ → List Val
  | _, .unit => [.unit]
  | _, .bool => [.bool false, .bool true]
  | _, .intRange lo hi _ => enumIntSpan lo ((hi - lo).toNat + 1)
  | _, .prod wa wb => listProdVals (enumFinite wa) (enumFinite wb)
  | _, .sum wa wb => (enumFinite wa).map .inl ++ (enumFinite wb).map .inr
  | _, .sealed owner name wi => (enumFinite wi).map (.sealedVal owner name)

/-- Completeness of `enumFinite`: EVERY well-typed value `v : τ` appears in `enumFinite w`. -/
theorem enumFinite_complete :
    ∀ {τ : Ty} (w : FiniteTyWitness τ) {v : Val},
      ValHasType v τ → v ∈ enumFinite w := by
  intro τ w
  induction w with
  | unit =>
      intro v hv
      cases v with
      | unit => simp [enumFinite]
      | _ => cases hv
  | bool =>
      intro v hv
      cases v with
      | bool b => cases b <;> simp [enumFinite]
      | _ => cases hv
  | intRange lo hi hval =>
      intro v hv
      cases v with
      | int n =>
          rcases hv with ⟨_, hlo, hhi, _⟩
          simp only [enumFinite, mem_enumIntSpan_iff]
          refine ⟨n, rfl, hlo, ?_⟩
          have hnn : 0 ≤ hi - lo := by omega
          have hto : ((hi - lo).toNat : Int) = hi - lo := Int.toNat_of_nonneg hnn
          omega
      | _ => cases hv
  | prod wa wb iha ihb =>
      intro v hv
      cases v with
      | pair x y =>
          simp only [enumFinite, mem_listProdVals_iff]
          exact ⟨x, y, rfl, iha hv.1, ihb hv.2⟩
      | _ => cases hv
  | sum wa wb iha ihb =>
      intro v hv
      cases v with
      | inl x =>
          simp only [enumFinite, List.mem_append, List.mem_map]
          left; exact ⟨x, iha hv, rfl⟩
      | inr y =>
          simp only [enumFinite, List.mem_append, List.mem_map]
          right; exact ⟨y, ihb hv, rfl⟩
      | _ => cases hv
  | sealed owner name wi ihi =>
      intro v hv
      cases v with
      | sealedVal o n inner =>
          rcases hv with ⟨rfl, _, rfl, _, _, hinner⟩
          simp only [enumFinite, List.mem_map]
          exact ⟨inner, ihi hinner, rfl⟩
      | _ => cases hv

/-- Soundness of `enumFinite`: EVERY enumerated value satisfies `ValHasType v τ`. -/
theorem enumFinite_sound :
    ∀ {τ : Ty} (w : FiniteTyWitness τ) {v : Val},
      v ∈ enumFinite w → ValHasType v τ := by
  intro τ w
  induction w with
  | unit =>
      intro v hv
      simp [enumFinite] at hv; subst hv; trivial
  | bool =>
      intro v hv
      simp [enumFinite] at hv
      rcases hv with rfl | rfl <;> rfl
  | intRange lo hi hval =>
      intro v hv
      simp only [enumFinite, mem_enumIntSpan_iff] at hv
      rcases hv with ⟨n, rfl, h1, h2⟩
      have hlo_le_hi : lo ≤ hi := hval.1
      have hnn : 0 ≤ hi - lo := by omega
      have hto : ((hi - lo).toNat : Int) = hi - lo := Int.toNat_of_nonneg hnn
      have hhi : n ≤ hi := by omega
      exact ⟨rfl, h1, hhi, Interval.contains_safe53 hval ⟨h1, hhi⟩⟩
  | prod wa wb iha ihb =>
      intro v hv
      simp only [enumFinite, mem_listProdVals_iff] at hv
      rcases hv with ⟨x, y, rfl, hx, hy⟩
      exact ⟨iha hx, ihb hy⟩
  | sum wa wb iha ihb =>
      intro v hv
      simp only [enumFinite, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact iha hx
      · exact ihb hy
  | sealed owner name wi ihi =>
      intro v hv
      simp only [enumFinite, List.mem_map] at hv
      rcases hv with ⟨inner, hi, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, trivial, ihi hi⟩

/-- Pillar 5 (`finite_domain_exhaustive_sound`):
    If a Boolean property `pred` passes on every value in `enumFinite w`, then `pred` holds
    for ALL runtime values of type `τ` — proved mathematically with ZERO testing assumption `h_T`! -/
theorem finite_domain_exhaustive_sound
    {τ : Ty} (w : FiniteTyWitness τ) {pred : Val → Bool}
    (hpass : (enumFinite w).all pred = true) :
    ∀ v : Val, ValHasType v τ → pred v = true := by
  intro v hv
  have hmem : v ∈ enumFinite w := enumFinite_complete w hv
  exact (List.all_eq_true.mp hpass) v hmem

/-- Mini-TS expression specialization of Pillar 5:
    if a well-typed Mini-TS `law` expression `lawE : [τ] ⊢ .bool` evaluates to `.bool true`
    on every value in `enumFinite w`, then it evaluates to `.bool true` on ALL inputs of type `τ`
    with ZERO testing assumption `h_T`! -/
theorem finite_law_exhaustive_sound
    {curMod : ModuleId} {τ : Ty} (w : FiniteTyWitness τ) {lawE : Expr}
    (_ht : HasType curMod 0 [τ] lawE .bool)
    (hpass : ∀ v ∈ enumFinite w, EvalTo [v] lawE (.bool true)) :
    ∀ v : Val, ValHasType v τ → EvalTo [v] lawE (.bool true) := by
  intro v hv
  exact hpass v (enumFinite_complete w hv)

end SoundTs
