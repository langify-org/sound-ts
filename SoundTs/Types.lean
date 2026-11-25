/-
  SoundTs.Types — Structural Type System (Free of Expr to avoid mutual recursion)
-/

namespace SoundTs

/-- Structural type AST for `ts_mini` (no embedded `Expr`; schemas referenced by `name`). -/
inductive Ty where
  | int
  | str
  | bool
  | unit
  | list (elem : Ty)
  | record (fields : List (String × Ty))
  | adt (variants : List (String × Ty))
  | result (okTy : Ty) (errTy : Ty)
  | effect (okTy : Ty) (errTy : Ty)
  | brand (name : String)
  deriving Repr

mutual
  /-- Explicit structural size for well-founded recursion on `Ty`. -/
  def Ty.size : Ty → Nat
    | .int => 1
    | .str => 1
    | .bool => 1
    | .unit => 1
    | .brand _ => 1
    | .list elem => 1 + elem.size
    | .record fields => 1 + Ty.fieldsSize fields
    | .adt variants => 1 + Ty.fieldsSize variants
    | .result okTy errTy => 1 + okTy.size + errTy.size
    | .effect okTy errTy => 1 + okTy.size + errTy.size

  def Ty.fieldsSize : List (String × Ty) → Nat
    | [] => 0
    | (_, t) :: rest => 1 + t.size + Ty.fieldsSize rest
end

@[simp]
theorem Ty.size_pos (t : Ty) : 0 < t.size := by
  cases t <;> simp [Ty.size] <;> omega

theorem Ty.fieldsSize_mem {fs : List (String × Ty)} {k : String} {t : Ty}
    (h : (k, t) ∈ fs) : t.size < Ty.fieldsSize fs := by
  induction fs with
  | nil => simp at h
  | cons hd tl ih =>
      rcases hd with ⟨k', t'⟩
      rw [List.mem_cons] at h
      rcases h with h_eq | h_tl
      · cases h_eq
        simp [Ty.fieldsSize]
        omega
      · have := ih h_tl
        simp [Ty.fieldsSize]
        omega

theorem Ty.size_mem_record {fs : List (String × Ty)} {k : String} {t : Ty}
    (h : (k, t) ∈ fs) : t.size < (Ty.record fs).size := by
  have := Ty.fieldsSize_mem h
  simp [Ty.size]
  omega

theorem Ty.size_mem_adt {vs : List (String × Ty)} {k : String} {t : Ty}
    (h : (k, t) ∈ vs) : t.size < (Ty.adt vs).size := by
  have := Ty.fieldsSize_mem h
  simp [Ty.size]
  omega

mutual
  /-- Structural equality on `Ty`. -/
  def Ty.beq : Ty → Ty → Bool
    | .int, .int => true
    | .str, .str => true
    | .bool, .bool => true
    | .unit, .unit => true
    | .list a, .list b => Ty.beq a b
    | .record as, .record bs => Ty.beqFields as bs
    | .adt as, .adt bs => Ty.beqFields as bs
    | .result a1 a2, .result b1 b2 => Ty.beq a1 b1 && Ty.beq a2 b2
    | .effect a1 a2, .effect b1 b2 => Ty.beq a1 b1 && Ty.beq a2 b2
    | .brand n1, .brand n2 => n1 == n2
    | _, _ => false

  def Ty.beqFields : List (String × Ty) → List (String × Ty) → Bool
    | [], [] => true
    | (k1, t1) :: r1, (k2, t2) :: r2 => k1 == k2 && Ty.beq t1 t2 && Ty.beqFields r1 r2
    | _, _ => false
end

instance : BEq Ty where
  beq := Ty.beq

mutual
  theorem Ty.beq_refl (a : Ty) : Ty.beq a a = true := by
    cases a with
    | int | str | bool | unit | brand => simp [Ty.beq]
    | list e =>
        simp [Ty.beq]
        exact Ty.beq_refl e
    | record fs =>
        simp [Ty.beq]
        exact Ty.beqFields_refl fs
    | adt vs =>
        simp [Ty.beq]
        exact Ty.beqFields_refl vs
    | result o e =>
        simp [Ty.beq, Ty.beq_refl o, Ty.beq_refl e]
    | effect o e =>
        simp [Ty.beq, Ty.beq_refl o, Ty.beq_refl e]
  termination_by a.size
  decreasing_by
    all_goals (simp [Ty.size] <;> omega)

  theorem Ty.beqFields_refl (fs : List (String × Ty)) : Ty.beqFields fs fs = true := by
    cases fs with
    | nil => simp [Ty.beqFields]
    | cons hd tl =>
        rcases hd with ⟨k, t⟩
        simp [Ty.beqFields, Ty.beq_refl t, Ty.beqFields_refl tl]
  termination_by Ty.fieldsSize fs
  decreasing_by
    all_goals (simp [Ty.fieldsSize] <;> omega)
end

mutual
  theorem Ty.eq_of_beq : ∀ (a b : Ty), Ty.beq a b = true → a = b
    | .int, .int, _ => rfl
    | .str, .str, _ => rfl
    | .bool, .bool, _ => rfl
    | .unit, .unit, _ => rfl
    | .brand n1, .brand n2, h => by
        simp [Ty.beq] at h
        subst h
        rfl
    | .list a, .list b, h => by
        simp [Ty.beq] at h
        have := Ty.eq_of_beq a b h
        subst this
        rfl
    | .record as, .record bs, h => by
        simp [Ty.beq] at h
        have := Ty.eq_of_beqFields as bs h
        subst this
        rfl
    | .adt as, .adt bs, h => by
        simp [Ty.beq] at h
        have := Ty.eq_of_beqFields as bs h
        subst this
        rfl
    | .result a1 a2, .result b1 b2, h => by
        simp [Ty.beq] at h
        have h1 := Ty.eq_of_beq a1 b1 h.1
        have h2 := Ty.eq_of_beq a2 b2 h.2
        subst h1 h2
        rfl
    | .effect a1 a2, .effect b1 b2, h => by
        simp [Ty.beq] at h
        have h1 := Ty.eq_of_beq a1 b1 h.1
        have h2 := Ty.eq_of_beq a2 b2 h.2
        subst h1 h2
        rfl
    | .int, .str, h | .int, .bool, h | .int, .unit, h | .int, .list _, h | .int, .record _, h
    | .int, .adt _, h | .int, .result _ _, h | .int, .effect _ _, h | .int, .brand _, h
    | .str, .int, h | .str, .bool, h | .str, .unit, h | .str, .list _, h | .str, .record _, h
    | .str, .adt _, h | .str, .result _ _, h | .str, .effect _ _, h | .str, .brand _, h
    | .bool, .int, h | .bool, .str, h | .bool, .unit, h | .bool, .list _, h | .bool, .record _, h
    | .bool, .adt _, h | .bool, .result _ _, h | .bool, .effect _ _, h | .bool, .brand _, h
    | .unit, .int, h | .unit, .str, h | .unit, .bool, h | .unit, .list _, h | .unit, .record _, h
    | .unit, .adt _, h | .unit, .result _ _, h | .unit, .effect _ _, h | .unit, .brand _, h
    | .list _, .int, h | .list _, .str, h | .list _, .bool, h | .list _, .unit, h | .list _, .record _, h
    | .list _, .adt _, h | .list _, .result _ _, h | .list _, .effect _ _, h | .list _, .brand _, h
    | .record _, .int, h | .record _, .str, h | .record _, .bool, h | .record _, .unit, h | .record _, .list _, h
    | .record _, .adt _, h | .record _, .result _ _, h | .record _, .effect _ _, h | .record _, .brand _, h
    | .adt _, .int, h | .adt _, .str, h | .adt _, .bool, h | .adt _, .unit, h | .adt _, .list _, h
    | .adt _, .record _, h | .adt _, .result _ _, h | .adt _, .effect _ _, h | .adt _, .brand _, h
    | .result _ _, .int, h | .result _ _, .str, h | .result _ _, .bool, h | .result _ _, .unit, h
    | .result _ _, .list _, h | .result _ _, .record _, h | .result _ _, .adt _, h | .result _ _, .effect _ _, h | .result _ _, .brand _, h
    | .effect _ _, .int, h | .effect _ _, .str, h | .effect _ _, .bool, h | .effect _ _, .unit, h
    | .effect _ _, .list _, h | .effect _ _, .record _, h | .effect _ _, .adt _, h | .effect _ _, .result _ _, h | .effect _ _, .brand _, h
    | .brand _, .int, h | .brand _, .str, h | .brand _, .bool, h | .brand _, .unit, h
    | .brand _, .list _, h | .brand _, .record _, h | .brand _, .adt _, h | .brand _, .result _ _, h | .brand _, .effect _ _, h =>
        by simp [Ty.beq] at h
  termination_by a _ => a.size
  decreasing_by
    all_goals (simp [Ty.size] <;> omega)

  theorem Ty.eq_of_beqFields :
      ∀ (as bs : List (String × Ty)), Ty.beqFields as bs = true → as = bs
    | [], [], _ => rfl
    | (k1, t1) :: r1, (k2, t2) :: r2, h => by
        simp [Ty.beqFields] at h
        rcases h with ⟨⟨hk, ht⟩, hr⟩
        have ht' := Ty.eq_of_beq t1 t2 ht
        have hr' := Ty.eq_of_beqFields r1 r2 hr
        subst hk ht' hr'
        rfl
    | [], _ :: _, h | _ :: _, [], h => by simp [Ty.beqFields] at h
  termination_by as _ => Ty.fieldsSize as
  decreasing_by
    all_goals (simp [Ty.fieldsSize] <;> omega)
end

theorem Ty.beq_eq_true_iff (a b : Ty) : Ty.beq a b = true ↔ a = b :=
  ⟨Ty.eq_of_beq a b, fun h => h ▸ Ty.beq_refl a⟩

instance : LawfulBEq Ty where
  eq_of_beq h := Ty.eq_of_beq _ _ h
  rfl := Ty.beq_refl _

instance : DecidableEq Ty := fun a b =>
  if h : Ty.beq a b = true then
    isTrue (Ty.eq_of_beq a b h)
  else
    isFalse (fun heq => h (heq ▸ Ty.beq_refl a))

/-! ## Association list utilities and lemmas -/

def lookupAssoc {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else lookupAssoc rest k

def hasKey {α : Type} (xs : List (String × α)) (k : String) : Bool :=
  (lookupAssoc xs k).isSome

def noDupKeys {α : Type} : List (String × α) → Bool
  | [] => true
  | (k, _) :: rest => !hasKey rest k && noDupKeys rest

@[simp]
theorem lookupAssoc_nil {α : Type} (k : String) :
    lookupAssoc ([] : List (String × α)) k = none := rfl

@[simp]
theorem lookupAssoc_cons_eq {α : Type} (k : String) (v : α) (rest : List (String × α)) :
    lookupAssoc ((k, v) :: rest) k = some v := by
  simp [lookupAssoc]

theorem lookupAssoc_cons_ne {α : Type} {k k' : String} (v : α) (rest : List (String × α))
    (hne : k' ≠ k) :
    lookupAssoc ((k', v) :: rest) k = lookupAssoc rest k := by
  simp [lookupAssoc, hne]

theorem lookupAssoc_some_mem {α : Type} {xs : List (String × α)} {k : String} {v : α}
    (h : lookupAssoc xs k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [lookupAssoc] at h
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp [lookupAssoc] at h
      split at h
      · rename_i hkeq
        cases h
        subst hkeq
        exact List.Mem.head _
      · exact List.Mem.tail _ (ih h)

theorem lookupAssoc_mem_of_noDupKeys {α : Type} {xs : List (String × α)} {k : String} {v : α}
    (hnd : noDupKeys xs = true) (hmem : (k, v) ∈ xs) :
    lookupAssoc xs k = some v := by
  induction xs with
  | nil => simp at hmem
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp [noDupKeys] at hnd
      rcases hnd with ⟨hnot, hnd_tl⟩
      rw [List.mem_cons] at hmem
      rcases hmem with h_eq | h_tl
      · cases h_eq
        simp [lookupAssoc]
      · have hne : k' ≠ k := by
          intro heq
          subst heq
          have hlu : lookupAssoc tl k' = some v := ih hnd_tl h_tl
          simp [hasKey, hlu] at hnot
        simp [lookupAssoc, hne, ih hnd_tl h_tl]

theorem hasKey_eq_false_iff {α : Type} {xs : List (String × α)} {k : String} :
    hasKey xs k = false ↔ lookupAssoc xs k = none := by
  cases h : lookupAssoc xs k <;> simp [hasKey, h]

theorem lookupAssoc_append {α : Type} (xs ys : List (String × α)) (k : String) :
    lookupAssoc (xs ++ ys) k = match lookupAssoc xs k with | some v => some v | none => lookupAssoc ys k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h
        simp [lookupAssoc]
      · simp [lookupAssoc, h, ih]

end SoundTs
