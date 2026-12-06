import Residual.Algebra.Cert

/-!
  Toolkit/Grade.lean
  ==================
  Language-agnostic graded evidence semilattice over `Residual.Stratum` (`[P] ≤ [S] ≤ [T] ≤ [E]`)
  and `GradedCert` non-laundering theorems (imports ONLY `Residual.Algebra.Cert`).
-/

namespace Residual

/-! ## 5. Graded Evidence Semilattice over `Residual.Stratum` (`[P] ≤ [S] ≤ [T] ≤ [E]`) -/

/-- Trust-risk rank: `.platform` (`[P]`, 0) ≤ `.spec` (`[S]`, 1) ≤ `.testing` (`[T]`, 2) ≤ `.external` (`[E]`, 3). -/
def Stratum.rank : Stratum → Nat
  | .platform => 0
  | .spec     => 1
  | .testing  => 2
  | .external => 3

def Stratum.le (a b : Stratum) : Bool := decide (a.rank ≤ b.rank)

/-- Weakest-link join on trust strata: `[T] ⊔ [P] = [T]`, never laundering `[T]` or `[E]` into `[P]`. -/
def Stratum.join (a b : Stratum) : Stratum := if a.rank ≤ b.rank then b else a

def Stratum.joinList : List Stratum → Stratum
  | []      => .platform
  | s :: ss => s.join (joinList ss)

/-- Overall weakest-link trust stratum of an obligation checklist `Γ`. -/
def checklistStratum {α : Type} (stratum : α → Stratum) (Γ : List α) : Stratum :=
  Stratum.joinList (Γ.map stratum)

theorem Stratum.join_comm (a b : Stratum) : a.join b = b.join a := by cases a <;> cases b <;> rfl
theorem Stratum.join_assoc (a b c : Stratum) : (a.join b).join c = a.join (b.join c) := by cases a <;> cases b <;> cases c <;> rfl
theorem Stratum.join_idem (a : Stratum) : a.join a = a := by cases a <;> rfl
theorem Stratum.platform_join (a : Stratum) : Stratum.platform.join a = a := by cases a <;> rfl
theorem Stratum.join_platform (a : Stratum) : a.join .platform = a := by cases a <;> rfl
theorem Stratum.external_join (a : Stratum) : Stratum.external.join a = .external := by cases a <;> rfl
theorem Stratum.join_external (a : Stratum) : a.join .external = .external := by cases a <;> rfl
theorem Stratum.testing_join_platform : Stratum.testing.join .platform = .testing := rfl
theorem Stratum.platform_join_testing : Stratum.platform.join .testing = .testing := rfl
theorem Stratum.rank_join (a b : Stratum) : (a.join b).rank = max a.rank b.rank := by cases a <;> cases b <;> rfl
theorem Stratum.rank_le_join_left (a b : Stratum) : a.rank ≤ (a.join b).rank := by rw [Stratum.rank_join]; exact Nat.le_max_left ..
theorem Stratum.rank_le_join_right (a b : Stratum) : b.rank ≤ (a.join b).rank := by rw [Stratum.rank_join]; exact Nat.le_max_right ..
theorem Stratum.join_eq_platform_iff (a b : Stratum) : a.join b = .platform ↔ a = .platform ∧ b = .platform := by cases a <;> cases b <;> simp [Stratum.join, Stratum.rank]
theorem Stratum.no_launder_testing_left (a : Stratum) : Stratum.testing.join a ≠ .platform := by cases a <;> decide
theorem Stratum.no_launder_testing_right (a : Stratum) : a.join .testing ≠ .platform := by cases a <;> decide

theorem Stratum.joinList_append (xs ys : List Stratum) :
    Stratum.joinList (xs ++ ys) = (Stratum.joinList xs).join (Stratum.joinList ys) := by
  induction xs with
  | nil => simp [Stratum.joinList, Stratum.platform_join]
  | cons x rest ih => simp [Stratum.joinList, ih, Stratum.join_assoc]

theorem checklistStratum_append {α : Type} (stratum : α → Stratum) (Γ₁ Γ₂ : List α) :
    checklistStratum stratum (Γ₁ ++ Γ₂) =
      (checklistStratum stratum Γ₁).join (checklistStratum stratum Γ₂) := by
  simp [checklistStratum, List.map_append, Stratum.joinList_append]

theorem checklistStratum_mem_le {α : Type} (stratum : α → Stratum) {Γ : List α} {a : α}
    (ha : a ∈ Γ) : (stratum a).rank ≤ (checklistStratum stratum Γ).rank := by
  induction Γ with
  | nil => cases ha
  | cons _ _ ih =>
    simp only [checklistStratum, List.map_cons, Stratum.joinList]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact Stratum.rank_le_join_left ..
    · exact Nat.le_trans (ih htl) (Stratum.rank_le_join_right ..)

theorem checklistStratum_le_iff {α : Type} (stratum : α → Stratum) (Γ : List α) (g : Stratum) :
    (checklistStratum stratum Γ).rank ≤ g.rank ↔ ∀ a ∈ Γ, (stratum a).rank ≤ g.rank := by
  induction Γ with
  | nil => simp [checklistStratum, Stratum.joinList, Stratum.rank]
  | cons _ _ ih =>
    simp only [checklistStratum, List.map_cons, Stratum.joinList, Stratum.rank_join,
               Nat.max_le, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨hx, hxs⟩ => ⟨hx, ih.mp hxs⟩, fun ⟨hx, hxs⟩ => ⟨hx, ih.mpr hxs⟩⟩

theorem checklistStratum_no_launder_testing {α : Type} (stratum : α → Stratum)
    {Γ : List α} {a : α} (ha : a ∈ Γ) (hT : stratum a = .testing) :
    checklistStratum stratum Γ ≠ .platform := by
  intro hEq; have hle := checklistStratum_mem_le stratum ha; rw [hT, hEq] at hle; cases hle

theorem checklistStratum_no_launder_external {α : Type} (stratum : α → Stratum)
    {Γ : List α} {a : α} (ha : a ∈ Γ) (hE : stratum a = .external) :
    checklistStratum stratum Γ = .external := by
  have hle := checklistStratum_mem_le stratum ha; rw [hE] at hle
  cases h : checklistStratum stratum Γ with
  | external => rfl
  | platform | spec | testing => rw [h] at hle; simp [Stratum.rank] at hle

theorem checklistStratum_dedup {α : Type} [DecidableEq α] (stratum : α → Stratum) (Γ : List α) :
    checklistStratum stratum (dedup Γ) = checklistStratum stratum Γ := by
  have h₁ : (checklistStratum stratum (dedup Γ)).rank ≤ (checklistStratum stratum Γ).rank :=
    (checklistStratum_le_iff stratum (dedup Γ) _).mpr
      (fun a ha => checklistStratum_mem_le stratum ((mem_dedup Γ a).mp ha))
  have h₂ : (checklistStratum stratum Γ).rank ≤ (checklistStratum stratum (dedup Γ)).rank :=
    (checklistStratum_le_iff stratum Γ _).mpr
      (fun a ha => checklistStratum_mem_le stratum ((mem_dedup Γ a).mpr ha))
  cases c₁ : checklistStratum stratum (dedup Γ) <;>
    cases c₂ : checklistStratum stratum Γ <;>
    simp [c₁, c₂, Stratum.rank] at h₁ h₂ ⊢

theorem checklistStratum_le_spec_implies_pure {α : Type} (stratum : α → Stratum) {Γ : List α}
    (hLe : (checklistStratum stratum Γ).rank ≤ Stratum.spec.rank) :
    only stratum .testing Γ = [] ∧ only stratum .external Γ = [] := by
  have hNo : ∀ s : Stratum, Stratum.spec.rank < s.rank → only stratum s Γ = [] := by
    intro s hs
    cases ho : only stratum s Γ with
    | nil => rfl
    | cons a _ =>
      exfalso
      have hmem : a ∈ only stratum s Γ := by rw [ho]; exact List.mem_cons_self ..
      simp only [only, List.mem_filter, decide_eq_true_eq] at hmem
      have hrank := checklistStratum_mem_le stratum hmem.1
      rw [hmem.2] at hrank; omega
  exact ⟨hNo .testing (by decide), hNo .external (by decide)⟩

theorem graded_pure_spec_soundness {α : Type} {holds : α → Prop} {Γ : List α} {P : Prop}
    (stratum : α → Stratum) (c : Cert holds Γ P)
    (hLe : (checklistStratum stratum Γ).rank ≤ Stratum.spec.rank)
    (hP : AllHold holds (only stratum .platform Γ))
    (hS : AllHold holds (only stratum .spec Γ)) : P :=
  let ⟨hNoT, hNoE⟩ := checklistStratum_le_spec_implies_pure stratum hLe
  pure_spec_soundness stratum c hNoT hNoE hP hS

/-- Certificate carrying an explicit upper-bound trust grade `grade : Stratum` covering `Γ`. -/
structure GradedCert {α : Type} (holds : α → Prop) (stratum : α → Stratum)
    (Γ : List α) (grade : Stratum) (P : Prop) : Prop where
  cert         : Cert holds Γ P
  grade_covers : ∀ a ∈ Γ, (stratum a).rank ≤ grade.rank

namespace GradedCert

theorem proven {α : Type} {holds : α → Prop} {stratum : α → Stratum} {P : Prop} (h : P) :
    GradedCert holds stratum [] .platform P :=
  ⟨Cert.proven h, fun _ ha => by cases ha⟩

theorem ofCert {α : Type} {holds : α → Prop} (stratum : α → Stratum) {Γ : List α} {P : Prop}
    (c : Cert holds Γ P) : GradedCert holds stratum Γ (checklistStratum stratum Γ) P :=
  ⟨c, fun _ ha => checklistStratum_mem_le stratum ha⟩

theorem app {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ₁ Γ₂ : List α} {g₁ g₂ : Stratum} {P Q : Prop}
    (f : GradedCert holds stratum Γ₁ g₁ (P → Q))
    (x : GradedCert holds stratum Γ₂ g₂ P) :
    GradedCert holds stratum (Γ₁ ++ Γ₂) (g₁.join g₂) Q :=
  ⟨f.cert.app x.cert, fun a ha =>
    (List.mem_append.mp ha).elim
      (fun h1 => Nat.le_trans (f.grade_covers a h1) (Stratum.rank_le_join_left g₁ g₂))
      (fun h2 => Nat.le_trans (x.grade_covers a h2) (Stratum.rank_le_join_right g₁ g₂))⟩

theorem and {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ₁ Γ₂ : List α} {g₁ g₂ : Stratum} {P Q : Prop}
    (p : GradedCert holds stratum Γ₁ g₁ P)
    (q : GradedCert holds stratum Γ₂ g₂ Q) :
    GradedCert holds stratum (Γ₁ ++ Γ₂) (g₁.join g₂) (P ∧ Q) :=
  ⟨p.cert.and q.cert, fun a ha =>
    (List.mem_append.mp ha).elim
      (fun h1 => Nat.le_trans (p.grade_covers a h1) (Stratum.rank_le_join_left g₁ g₂))
      (fun h2 => Nat.le_trans (q.grade_covers a h2) (Stratum.rank_le_join_right g₁ g₂))⟩

theorem weakenGrade {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {g₁ g₂ : Stratum} {P : Prop}
    (hle : g₁.rank ≤ g₂.rank) (c : GradedCert holds stratum Γ g₁ P) :
    GradedCert holds stratum Γ g₂ P :=
  ⟨c.cert, fun a ha => Nat.le_trans (c.grade_covers a ha) hle⟩

theorem dedup {α : Type} [DecidableEq α] {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {g : Stratum} {P : Prop}
    (c : GradedCert holds stratum Γ g P) :
    GradedCert holds stratum (Residual.dedup Γ) g P :=
  ⟨c.cert.dedup, fun a ha => c.grade_covers a ((mem_dedup Γ a).mp ha)⟩

/-- Non-laundering for `GradedCert`: a certificate with any `[T]` obligation in `Γ` can never
    carry grade `.platform` (`[P]`). -/
theorem no_launder_testing {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {g : Stratum} {P : Prop}
    (c : GradedCert holds stratum Γ g P)
    {a : α} (ha : a ∈ Γ) (hT : stratum a = .testing) : g ≠ .platform := by
  intro hg; have hle := c.grade_covers a ha; rw [hT, hg] at hle; cases hle

theorem sound_platform {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {P : Prop}
    (c : GradedCert holds stratum Γ .platform P)
    (hP : AllHold holds (only stratum .platform Γ)) : P := by
  apply c.cert.sound; intro a ha
  have hle := c.grade_covers a ha
  have hs : stratum a = .platform := by
    cases h : stratum a with
    | platform => rfl
    | spec | testing | external => rw [h] at hle; simp [Stratum.rank] at hle
  exact hP a (by simp [only, List.mem_filter, ha, hs])

theorem sound_pure_spec {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {P : Prop}
    (c : GradedCert holds stratum Γ .spec P)
    (hP : AllHold holds (only stratum .platform Γ))
    (hS : AllHold holds (only stratum .spec Γ)) : P :=
  graded_pure_spec_soundness stratum c.cert
    ((checklistStratum_le_iff stratum Γ .spec).mpr c.grade_covers) hP hS

end GradedCert


end Residual
