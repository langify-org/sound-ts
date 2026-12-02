/-!
# SoundTs.Interval

Exact arbitrary-precision integer interval arithmetic for IEEE-754 53-bit safe integers
(`±(2^53 - 1) = ±9007199254740991`).

All interval endpoint computations run in Lean's arbitrary-precision `Int` (matching
`bigint` in the TS checker), so the analyzer itself can never overflow.
-/

namespace SoundTs

/-- JavaScript `Number.MAX_SAFE_INTEGER = 2^53 - 1`. -/
def MAX_SAFE_INT : Int := 9007199254740991

/-- JavaScript `Number.MIN_SAFE_INTEGER = -(2^53 - 1)`. -/
def MIN_SAFE_INT : Int := -9007199254740991

/-- Predicate stating that an integer lies in IEEE-754 53-bit exact safe integer range. -/
def isSafeInt53 (n : Int) : Prop :=
  MIN_SAFE_INT ≤ n ∧ n ≤ MAX_SAFE_INT

/-- Decidable Boolean check for `isSafeInt53`. -/
def isSafeInt53Bool (n : Int) : Bool :=
  decide (MIN_SAFE_INT ≤ n ∧ n ≤ MAX_SAFE_INT)

theorem isSafeInt53Bool_iff (n : Int) :
    isSafeInt53Bool n = true ↔ isSafeInt53 n := by
  unfold isSafeInt53Bool isSafeInt53
  simp

/-- Closed integer interval `[lo, hi]`. -/
structure Interval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

namespace Interval

/-- Interval well-formedness: non-empty (`lo ≤ hi`) and contained within 53-bit safe range. -/
def isValid53 (iv : Interval) : Prop :=
  iv.lo ≤ iv.hi ∧ MIN_SAFE_INT ≤ iv.lo ∧ iv.hi ≤ MAX_SAFE_INT

/-- Decidable check for `isValid53`. -/
def isValid53Bool (iv : Interval) : Bool :=
  decide (iv.lo ≤ iv.hi ∧ MIN_SAFE_INT ≤ iv.lo ∧ iv.hi ≤ MAX_SAFE_INT)

theorem isValid53Bool_iff (iv : Interval) :
    iv.isValid53Bool = true ↔ iv.isValid53 := by
  unfold isValid53Bool isValid53
  simp

/-- Membership of an integer in a closed interval. -/
def contains (iv : Interval) (n : Int) : Prop :=
  iv.lo ≤ n ∧ n ≤ iv.hi

/-- Sub-interval inclusion `a ⊆ b`. -/
def sub (a b : Interval) : Prop :=
  b.lo ≤ a.lo ∧ a.hi ≤ b.hi

/-- Decidable check for sub-interval inclusion `a ⊆ b`. -/
def subBool (a b : Interval) : Bool :=
  decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

theorem subBool_iff (a b : Interval) :
    a.subBool b = true ↔ a.sub b := by
  unfold subBool sub
  simp

/-- Any member of a valid 53-bit interval is itself a 53-bit safe integer. -/
theorem contains_safe53 {iv : Interval} {n : Int}
    (hv : iv.isValid53) (hc : iv.contains n) : isSafeInt53 n := by
  unfold isValid53 at hv
  unfold contains at hc
  unfold isSafeInt53
  omega

/-- Sub-interval membership monotonicity. -/
theorem sub_contains {a b : Interval} {n : Int}
    (hsub : a.sub b) (hc : a.contains n) : b.contains n := by
  unfold sub at hsub
  unfold contains at hc ⊢
  omega

/-- Singleton interval `[n, n]`. -/
def singleton (n : Int) : Interval := ⟨n, n⟩

/-- Interval addition `[a.lo + b.lo, a.hi + b.hi]`. -/
def add (a b : Interval) : Interval :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Interval subtraction `[a.lo - b.hi, a.hi - b.lo]`. -/
def subOp (a b : Interval) : Interval :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Interval negation `[-a.hi, -a.lo]`. -/
def neg (a : Interval) : Interval :=
  ⟨-a.hi, -a.lo⟩

/-- Exact arbitrary-precision interval multiplication over the 4 corner products. -/
def mul (a b : Interval) : Interval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

/-- Interval join (hull) for branches. -/
def join (a b : Interval) : Interval :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

/-- Checked 53-bit addition: returns `some iv` iff `iv` is a valid 53-bit interval. -/
def add53 (a b : Interval) : Option Interval :=
  let r := add a b
  if r.isValid53Bool then some r else none

/-- Checked 53-bit subtraction. -/
def sub53 (a b : Interval) : Option Interval :=
  let r := subOp a b
  if r.isValid53Bool then some r else none

/-- Checked 53-bit multiplication. -/
def mul53 (a b : Interval) : Option Interval :=
  let r := mul a b
  if r.isValid53Bool then some r else none

/-- Checked 53-bit negation. -/
def neg53 (a : Interval) : Option Interval :=
  let r := neg a
  if r.isValid53Bool then some r else none

theorem singleton_contains (n : Int) : (singleton n).contains n := by
  simp only [singleton, contains]
  omega

theorem add_contains {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (add a b).contains (x + y) := by
  simp only [contains, add] at hx hy ⊢
  omega

theorem subOp_contains {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (subOp a b).contains (x - y) := by
  simp only [contains, subOp] at hx hy ⊢
  omega

theorem neg_contains {a : Interval} {x : Int}
    (hx : a.contains x) :
    (neg a).contains (-x) := by
  simp only [contains, neg] at hx ⊢
  omega

private theorem mul_bound_one_var {x c d y : Int} (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (x * c) (x * d) ≤ x * y ∧ x * y ≤ max (x * c) (x * d) := by
  by_cases hx : 0 ≤ x
  · have h1 : x * c ≤ x * y := Int.mul_le_mul_of_nonneg_left hy1 hx
    have h2 : x * y ≤ x * d := Int.mul_le_mul_of_nonneg_left hy2 hx
    constructor
    · exact Int.le_trans (Int.min_le_left _ _) h1
    · exact Int.le_trans h2 (Int.le_max_right _ _)
  · have hx' : x ≤ 0 := by omega
    have h1 : x * d ≤ x * y := Int.mul_le_mul_of_nonpos_left hx' hy2
    have h2 : x * y ≤ x * c := Int.mul_le_mul_of_nonpos_left hx' hy1
    constructor
    · exact Int.le_trans (Int.min_le_right _ _) h1
    · exact Int.le_trans h2 (Int.le_max_left _ _)

private theorem mul_bound_left_var {a b x y : Int} (hx1 : a ≤ x) (hx2 : x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  have h := mul_bound_one_var (x := y) hx1 hx2
  simpa [Int.mul_comm] using h

/-- Fundamental theorem of arbitrary-precision interval multiplication:
    for all `x ∈ a` and `y ∈ b`, `x * y ∈ mul a b`. -/
theorem mul_contains {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) :
    (mul a b).contains (x * y) := by
  unfold contains at hx hy
  have h1 := mul_bound_one_var (x := x) hy.1 hy.2
  have hlo := mul_bound_left_var (y := b.lo) hx.1 hx.2
  have hhi := mul_bound_left_var (y := b.hi) hx.1 hx.2
  unfold contains mul
  constructor
  · have hmin_lo : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ x * b.lo := by
      have ha : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ a.lo * b.lo :=
        Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)
      have hb : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ a.hi * b.lo :=
        Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)
      exact Int.le_trans (Int.le_min.mpr ⟨ha, hb⟩) hlo.1
    have hmin_hi : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ x * b.hi := by
      have ha : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ a.lo * b.hi :=
        Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)
      have hb : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ a.hi * b.hi :=
        Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)
      exact Int.le_trans (Int.le_min.mpr ⟨ha, hb⟩) hhi.1
    exact Int.le_trans (Int.le_min.mpr ⟨hmin_lo, hmin_hi⟩) h1.1
  · have hmax_lo : x * b.lo ≤ max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) := by
      have ha : a.lo * b.lo ≤ max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) :=
        Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)
      have hb : a.hi * b.lo ≤ max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) :=
        Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)
      exact Int.le_trans hlo.2 (Int.max_le.mpr ⟨ha, hb⟩)
    have hmax_hi : x * b.hi ≤ max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) := by
      have ha : a.lo * b.hi ≤ max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) :=
        Int.le_trans (Int.le_max_right _ _) (Int.le_max_left _ _)
      have hb : a.hi * b.hi ≤ max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) :=
        Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)
      exact Int.le_trans hhi.2 (Int.max_le.mpr ⟨ha, hb⟩)
    exact Int.le_trans h1.2 (Int.max_le.mpr ⟨hmax_lo, hmax_hi⟩)

theorem join_contains_left {a b : Interval} {x : Int} (hx : a.contains x) :
    (join a b).contains x := by
  simp only [contains, join] at hx ⊢
  omega

theorem join_contains_right {a b : Interval} {x : Int} (hx : b.contains x) :
    (join a b).contains x := by
  simp only [contains, join] at hx ⊢
  omega

theorem join_valid53 {a b : Interval} (ha : a.isValid53) (hb : b.isValid53) :
    (join a b).isValid53 := by
  simp only [isValid53, join] at ha hb ⊢
  omega

end Interval

end SoundTs
