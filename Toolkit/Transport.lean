import Residual.Kernel.Boundary

/-!
  Toolkit/Transport.lean
  ======================
  Language-agnostic `.tvar`-free transport (`RTy.noVar`, `RTy.transportNoVar`,
  `RTy.rel_iff_transportNoVar`, `denote_transportNoVar`, `transportSemEnvNoVar`) proving
  heterogeneous `ρ`-independence for `Residual.Kernel.Boundary` (zero `Effect` dependency).
-/

namespace Residual

/-! ## 7. Type-Variable-Free Transport (`RTy.noVar`, `RTy.transportNoVar`) & Heterogeneous `ρ`-Independence -/

/-- True iff `τ` contains no type variable `.tvar` anywhere (including inside function arrows). -/
def RTy.noVar {sig : PrimSig} : RTy sig → Bool
  | .int | .bool | .base _          => true
  | .tvar _                         => false
  | .pair a b | .sum a b | .arr a b => a.noVar && b.noVar
  | .list a | .box _ a              => a.noVar

theorem RTy.noVar_of_firstOrderNoVar {sig : PrimSig} :
    ∀ (τ : RTy sig), τ.firstOrderPred false (fun _ => true) = true → τ.noVar = true
  | .int, _ | .bool, _ | .base _, _ => rfl
  | .tvar _, h => by cases h
  | .pair a b, h | .sum a b, h => by
      simp only [RTy.firstOrderPred, Bool.and_eq_true] at h
      simp [RTy.noVar, RTy.noVar_of_firstOrderNoVar a h.1, RTy.noVar_of_firstOrderNoVar b h.2]
  | .list a, h => RTy.noVar_of_firstOrderNoVar a h
  | .arr _ _, h => by cases h
  | .box _ a, h => by
      simp only [RTy.firstOrderPred, Bool.true_and] at h
      exact RTy.noVar_of_firstOrderNoVar a h

/-- Canonical total computable transport between `SemTy ρ₁ τ` and `SemTy ρ₂ τ` for any
    type-variable-free type `τ` (`τ.noVar = true`), including higher-order functions `.arr`. -/
def RTy.transportNoVar {sig : PrimSig} {ρ₁ ρ₂ : String → Type} :
    (τ : RTy sig) → τ.noVar = true → SemTy ρ₁ τ → SemTy ρ₂ τ
  | .int,      _, n      => n
  | .bool,     _, b      => b
  | .base _,   _, v      => v
  | .tvar _,   h, _      => by cases h
  | .pair a b, h, (x, y) =>
      (a.transportNoVar ((Bool.and_eq_true _ _).mp h).1 x,
       b.transportNoVar ((Bool.and_eq_true _ _).mp h).2 y)
  | .sum a b,  h, .inl x => .inl (a.transportNoVar ((Bool.and_eq_true _ _).mp h).1 x)
  | .sum a b,  h, .inr y => .inr (b.transportNoVar ((Bool.and_eq_true _ _).mp h).2 y)
  | .list a,   h, xs     => xs.map (a.transportNoVar h)
  | .arr a b,  h, f      =>
      fun x => b.transportNoVar ((Bool.and_eq_true _ _).mp h).2
        (f (a.transportNoVar (ρ₁ := ρ₂) (ρ₂ := ρ₁) ((Bool.and_eq_true _ _).mp h).1 x))
  | .box _ a,  h, v      => a.transportNoVar h v

private theorem list_map_transport_inv {α β : Type} (f : α → β) (g : β → α) (h : ∀ x, g (f x) = x) :
    ∀ xs : List α, (xs.map f).map g = xs
  | [] => rfl
  | x :: xs => by simp [h x, list_map_transport_inv f g h xs]

/-- Exact left/right inverse law for `RTy.transportNoVar`. -/
theorem RTy.transportNoVar_inv {sig : PrimSig} {ρ₁ ρ₂ : String → Type} :
    ∀ (τ : RTy sig) (h : τ.noVar = true) (v : SemTy ρ₁ τ),
      τ.transportNoVar (ρ₁ := ρ₂) (ρ₂ := ρ₁) h (τ.transportNoVar h v) = v
  | .int,      _, _      => rfl
  | .bool,     _, _      => rfl
  | .base _,   _, _      => rfl
  | .tvar _,   h, _      => by cases h
  | .pair a b, h, (x, y) =>
      Prod.ext
        (RTy.transportNoVar_inv a ((Bool.and_eq_true _ _).mp h).1 x)
        (RTy.transportNoVar_inv b ((Bool.and_eq_true _ _).mp h).2 y)
  | .sum a b,  h, .inl x =>
      congrArg Sum.inl (RTy.transportNoVar_inv a ((Bool.and_eq_true _ _).mp h).1 x)
  | .sum a b,  h, .inr y =>
      congrArg Sum.inr (RTy.transportNoVar_inv b ((Bool.and_eq_true _ _).mp h).2 y)
  | .list a,   h, xs     =>
      list_map_transport_inv (a.transportNoVar h) (a.transportNoVar h)
        (RTy.transportNoVar_inv a h) xs
  | .arr a b,  h, f      => by
      funext x
      dsimp [RTy.transportNoVar]
      rw [RTy.transportNoVar_inv a ((Bool.and_eq_true _ _).mp h).1 x,
          RTy.transportNoVar_inv b ((Bool.and_eq_true _ _).mp h).2 (f x)]
  | .box _ a,  h, v      => RTy.transportNoVar_inv a h v

private theorem listRel_iff_map_eq {α β : Type} {R : α → β → Prop} {f : α → β}
    (hf : ∀ x y, R x y ↔ f x = y) :
    ∀ (xs : List α) (ys : List β), ListRel R xs ys ↔ xs.map f = ys
  | [], [] => ⟨fun _ => rfl, fun _ => .nil⟩
  | [], _ :: _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | _ :: _, [] => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | x :: xs, y :: ys => by
      constructor
      · intro h
        cases h with
        | cons hx htl =>
          simp [(hf x y).mp hx, (listRel_iff_map_eq hf xs ys).mp htl]
      · intro h
        simp only [List.map_cons, List.cons.injEq] at h
        exact .cons ((hf x y).mpr h.1) ((listRel_iff_map_eq hf xs ys).mpr h.2)

/-- For any `.tvar`-free type `τ`, the heterogeneous logical relation `Rel Rvar (fun _ _ inner => inner)`
    is **equivalent** to exact transport equality `τ.transportNoVar h v₁ = v₂` (for EVERY `Rvar`!). -/
theorem RTy.rel_iff_transportNoVar {sig : PrimSig} {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop) :
    ∀ (τ : RTy sig) (h : τ.noVar = true) (v₁ : SemTy ρ₁ τ) (v₂ : SemTy ρ₂ τ),
      Rel Rvar (fun _ _ inner => inner) τ v₁ v₂ ↔ τ.transportNoVar h v₁ = v₂
  | .int,      _, _, _ => Iff.rfl
  | .bool,     _, _, _ => Iff.rfl
  | .base _,   _, _, _ => Iff.rfl
  | .tvar _,   h, _, _ => by cases h
  | .pair a b, h, (x₁, y₁), (x₂, y₂) => by
      have ha := RTy.rel_iff_transportNoVar Rvar a ((Bool.and_eq_true _ _).mp h).1 x₁ x₂
      have hb := RTy.rel_iff_transportNoVar Rvar b ((Bool.and_eq_true _ _).mp h).2 y₁ y₂
      simp only [Rel, RTy.transportNoVar, Prod.mk.injEq, ha, hb]
  | .sum a b,  h, s₁, s₂ => by
      cases s₁ <;> cases s₂ <;> simp [Rel, RTy.transportNoVar]
      · exact RTy.rel_iff_transportNoVar Rvar a ((Bool.and_eq_true _ _).mp h).1 _ _
      · exact RTy.rel_iff_transportNoVar Rvar b ((Bool.and_eq_true _ _).mp h).2 _ _
  | .list a,   h, xs, ys =>
      listRel_iff_map_eq (RTy.rel_iff_transportNoVar Rvar a h) xs ys
  | .arr a b,  h, f₁, f₂ => by
      have ha := ((Bool.and_eq_true _ _).mp h).1
      have hb := ((Bool.and_eq_true _ _).mp h).2
      constructor
      · intro hRel
        funext x₂
        have hx : Rel Rvar (fun _ _ inner => inner) a
            (a.transportNoVar (ρ₁ := ρ₂) (ρ₂ := ρ₁) ha x₂) x₂ :=
          (RTy.rel_iff_transportNoVar Rvar a ha _ x₂).mpr (RTy.transportNoVar_inv a ha x₂)
        exact (RTy.rel_iff_transportNoVar Rvar b hb _ _).mp (hRel _ x₂ hx)
      · intro hEq x₁ x₂ hx
        have hxEq : a.transportNoVar ha x₁ = x₂ := (RTy.rel_iff_transportNoVar Rvar a ha x₁ x₂).mp hx
        have hBack : a.transportNoVar (ρ₁ := ρ₂) (ρ₂ := ρ₁) ha x₂ = x₁ := by
          rw [← hxEq, RTy.transportNoVar_inv a ha x₁]
        have hf : b.transportNoVar hb (f₁ x₁) = f₂ x₂ := by
          have := congrFun hEq x₂
          dsimp [RTy.transportNoVar] at this
          rwa [hBack] at this
        exact (RTy.rel_iff_transportNoVar Rvar b hb _ _).mpr hf
  | .box _ a,  h, v₁, v₂ => RTy.rel_iff_transportNoVar Rvar a h v₁ v₂

/-- Lift `RTy.transportNoVar` pointwise across a `.tvar`-free semantic environment `SemEnv`. -/
def transportSemEnvNoVar {sig : PrimSig} {ρ₁ ρ₂ : String → Type} :
    ∀ {Γ : List (RTy sig)}, (∀ σ ∈ Γ, σ.noVar = true) → SemEnv ρ₁ Γ → SemEnv ρ₂ Γ
  | [],     _, ()      => ()
  | τ :: _, h, (v, γ') =>
      (τ.transportNoVar (h τ (List.mem_cons_self ..)) v,
       transportSemEnvNoVar (fun σ hσ => h σ (List.mem_cons_of_mem τ hσ)) γ')

theorem relEnv_transportSemEnvNoVar {sig : PrimSig} {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop) :
    ∀ {Γ : List (RTy sig)} (hΓ : ∀ σ ∈ Γ, σ.noVar = true) (γ : SemEnv ρ₁ Γ),
      RelEnv Rvar (fun _ _ inner => inner) γ (transportSemEnvNoVar hΓ γ)
  | [],     _, ()      => trivial
  | τ :: _, h, (v, γ') =>
      ⟨(RTy.rel_iff_transportNoVar Rvar τ (h τ (List.mem_cons_self ..)) v _).mpr rfl,
       relEnv_transportSemEnvNoVar Rvar (fun σ hσ => h σ (List.mem_cons_of_mem τ hσ)) γ'⟩

/-- **Heterogeneous `ρ`-Independence Corollary of Frozen `Boundary.fundamental_theorem`**:
    evaluating ANY `Term` at `.tvar`-free context `Γ` and `.tvar`-free result type `τ` in two
    different type-variable environments `ρ₁, ρ₂` yields provably identical denotations up to
    `RTy.transportNoVar`! -/
theorem denote_transportNoVar {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ₁ ρ₂ : String → Type} {Γ : List (RTy sig)} {τ : RTy sig}
    (hΓ : ∀ σ ∈ Γ, σ.noVar = true) (hτ : τ.noVar = true)
    (e : Term sig pol m Γ τ) (γ : SemEnv ρ₁ Γ) :
    τ.transportNoVar hτ (denote (ρ := ρ₁) e γ) =
      denote (ρ := ρ₂) e (transportSemEnvNoVar hΓ γ) :=
  (RTy.rel_iff_transportNoVar (fun _ _ _ => True) τ hτ _ _).mp
    (fundamental_theorem (fun _ _ _ => True) (fun _ _ inner => inner) e
      (respectsRel_id _ e) γ _ (relEnv_transportSemEnvNoVar _ hΓ γ))


end Residual
