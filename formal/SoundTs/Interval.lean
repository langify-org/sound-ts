/-!
# SoundTs.Interval

Exact arbitrary-precision integer interval arithmetic for IEEE-754 53-bit safe integers
(`±(2^53 - 1) = ±9007199254740991`).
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
  simp [isSafeInt53Bool, isSafeInt53]

/-- Closed integer interval `[lo, hi]`. -/
structure Interval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/-- Mini-TS binary integer arithmetic operators (`+`, `-`, `*`; no `/`, `%`, `**`, bitwise). -/
inductive ArithOp where
  | add | sub | mul
  deriving Repr, DecidableEq

def ArithOp.eval : ArithOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

namespace Interval

/-- Interval well-formedness: non-empty (`lo ≤ hi`) and contained within 53-bit safe range. -/
def isValid53 (iv : Interval) : Prop :=
  iv.lo ≤ iv.hi ∧ MIN_SAFE_INT ≤ iv.lo ∧ iv.hi ≤ MAX_SAFE_INT

/-- Decidable check for `isValid53`. -/
def isValid53Bool (iv : Interval) : Bool :=
  decide (iv.lo ≤ iv.hi ∧ MIN_SAFE_INT ≤ iv.lo ∧ iv.hi ≤ MAX_SAFE_INT)

theorem isValid53Bool_iff (iv : Interval) :
    iv.isValid53Bool = true ↔ iv.isValid53 := by
  simp [isValid53Bool, isValid53]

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
  simp [subBool, sub]

theorem contains_safe53 {iv : Interval} {n : Int}
    (hv : iv.isValid53) (hc : iv.contains n) : isSafeInt53 n := by
  unfold isValid53 at hv; unfold contains at hc; unfold isSafeInt53; omega

theorem sub_contains {a b : Interval} {n : Int}
    (hsub : a.sub b) (hc : a.contains n) : b.contains n := by
  unfold sub at hsub; unfold contains at hc ⊢; omega

def add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def subOp (a b : Interval) : Interval := ⟨a.lo - b.hi, a.hi - b.lo⟩
def neg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩

def mul (a b : Interval) : Interval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def checked53 (r : Interval) : Option Interval :=
  if r.isValid53Bool then some r else none

def neg53 (a : Interval) : Option Interval := checked53 (neg a)

theorem add_contains {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (add a b).contains (x + y) := by
  simp only [contains, add] at hx hy ⊢; omega

theorem subOp_contains {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (subOp a b).contains (x - y) := by
  simp only [contains, subOp] at hx hy ⊢; omega

theorem neg_contains {a : Interval} {x : Int}
    (hx : a.contains x) : (neg a).contains (-x) := by
  simp only [contains, neg] at hx ⊢; omega

private theorem mul_bound_one_var {x c d y : Int} (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (x * c) (x * d) ≤ x * y ∧ x * y ≤ max (x * c) (x * d) := by
  by_cases hx : 0 ≤ x
  · exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hy1 hx),
           Int.le_trans (Int.mul_le_mul_of_nonneg_left hy2 hx) (Int.le_max_right _ _)⟩
  · have hx' : x ≤ 0 := by omega
    exact ⟨Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left hx' hy2),
           Int.le_trans (Int.mul_le_mul_of_nonpos_left hx' hy1) (Int.le_max_left _ _)⟩

private theorem mul_bound_left_var {a b x y : Int} (hx1 : a ≤ x) (hx2 : x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  simpa [Int.mul_comm] using mul_bound_one_var (x := y) hx1 hx2

/-- Fundamental theorem of arbitrary-precision interval multiplication. -/
theorem mul_contains {a b : Interval} {x y : Int}
    (hx : a.contains x) (hy : b.contains y) : (mul a b).contains (x * y) := by
  unfold contains at hx hy
  have h1 := mul_bound_one_var (x := x) hy.1 hy.2
  have hlo := mul_bound_left_var (y := b.lo) hx.1 hx.2
  have hhi := mul_bound_left_var (y := b.hi) hx.1 hx.2
  unfold contains mul
  constructor
  · exact Int.le_trans (Int.le_min.mpr
      ⟨Int.le_trans (Int.le_min.mpr
        ⟨Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _),
         Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)⟩) hlo.1,
       Int.le_trans (Int.le_min.mpr
        ⟨Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _),
         Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)⟩) hhi.1⟩) h1.1
  · exact Int.le_trans h1.2 (Int.max_le.mpr
      ⟨Int.le_trans hlo.2 (Int.max_le.mpr
        ⟨Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _),
         Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)⟩),
       Int.le_trans hhi.2 (Int.max_le.mpr
        ⟨Int.le_trans (Int.le_max_right _ _) (Int.le_max_left _ _),
         Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)⟩)⟩)

theorem checked53_ok {r iv : Interval} (h : checked53 r = some iv) :
    r = iv ∧ iv.isValid53 := by
  unfold checked53 at h
  split at h
  · rename_i hv; injection h with heq; subst heq
    exact ⟨rfl, (isValid53Bool_iff _).mp hv⟩
  · cases h

theorem neg53_sound {a iv : Interval} {x : Int}
    (h : neg53 a = some iv) (hx : a.contains x) :
    iv.contains (-x) ∧ isSafeInt53 (-x) := by
  rcases checked53_ok h with ⟨heq, hval⟩
  have hc : iv.contains (-x) := heq ▸ neg_contains hx
  exact ⟨hc, contains_safe53 hval hc⟩

end Interval

def ArithOp.interval : ArithOp → Interval → Interval → Interval
  | .add => Interval.add
  | .sub => Interval.subOp
  | .mul => Interval.mul

def ArithOp.interval53 (op : ArithOp) (a b : Interval) : Option Interval :=
  Interval.checked53 (op.interval a b)

theorem ArithOp.interval53_sound {op : ArithOp} {a b iv : Interval} {x y : Int}
    (h : op.interval53 a b = some iv) (hx : a.contains x) (hy : b.contains y) :
    iv.contains (op.eval x y) ∧ isSafeInt53 (op.eval x y) := by
  rcases Interval.checked53_ok h with ⟨heq, hval⟩
  have hc : iv.contains (op.eval x y) := by
    rw [← heq]
    cases op with
    | add => exact Interval.add_contains hx hy
    | sub => exact Interval.subOp_contains hx hy
    | mul => exact Interval.mul_contains hx hy
  exact ⟨hc, Interval.contains_safe53 hval hc⟩

end SoundTs
