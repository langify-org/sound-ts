import SoundTs.Syntax

/-!
# SoundTs.Semantics

Fuel-indexed big-step operational semantics for Mini-TS pure expressions.
Every intermediate `+`, `-`, `*`, and unary `-` checks `isSafeInt53` and returns `.overflow`
immediately on any breach of `±(2^53 - 1)`.
-/

namespace SoundTs

/-- Runtime values of Mini-TS. -/
inductive Val where
  | unit      : Val
  | bool      : Bool → Val
  | str       : String → Val
  | int       : Int → Val
  | pair      : Val → Val → Val
  | inl       : Val → Val
  | inr       : Val → Val
  | list      : List Val → Val
  | sealedVal : ModuleId → String → Val → Val
  | clos      : List Val → Expr → Val
  | tclos     : List Val → Expr → Val
  deriving Repr

/-- Value environments (de Bruijn indexed). -/
abbrev ValEnv := List Val

/-- Explicit evaluation outcomes distinguishing termination, overflow, errors, and fuel exhaustion. -/
inductive EvalResult where
  | ok           : Val → EvalResult
  | overflow     : EvalResult
  | runtimeError : EvalResult
  | outOfFuel    : EvalResult
  deriving Repr

def EvalResult.andThen (r : EvalResult) (k : Val → EvalResult) : EvalResult :=
  match r with
  | .ok v         => k v
  | .overflow     => .overflow
  | .runtimeError => .runtimeError
  | .outOfFuel    => .outOfFuel

theorem EvalResult.andThen_ok_iff (r : EvalResult) (k : Val → EvalResult) (v : Val) :
    r.andThen k = .ok v ↔ ∃ x, r = .ok x ∧ k x = .ok v := by
  cases r <;> simp [EvalResult.andThen]

theorem EvalResult.andThen_mono {r₁ r₂ : EvalResult} {k₁ k₂ : Val → EvalResult} {v : Val}
    (hr : ∀ x, r₁ = .ok x → r₂ = .ok x)
    (hk : ∀ x w, k₁ x = .ok w → k₂ x = .ok w)
    (h : r₁.andThen k₁ = .ok v) : r₂.andThen k₂ = .ok v := by
  rw [EvalResult.andThen_ok_iff] at h ⊢
  rcases h with ⟨x, hx, hkx⟩
  exact ⟨x, hr x hx, hk x v hkx⟩

/-- Checked 53-bit integer lift. -/
def checkInt53 (n : Int) : EvalResult :=
  if isSafeInt53Bool n then .ok (.int n) else .overflow

def evalLit : Lit → EvalResult
  | .unit   => .ok .unit
  | .bool b => .ok (.bool b)
  | .str s  => .ok (.str s)
  | .int n  => checkInt53 n

def evalBinOp : BinOp → Val → Val → EvalResult
  | .arith op, .int a,  .int b  => checkInt53 (op.eval a b)
  | .cmp op,   .int a,  .int b  => .ok (.bool (op.eval a b))
  | .bool op,  .bool a, .bool b => .ok (.bool (op.eval a b))
  | _,         _,       _       => .runtimeError

def evalUnOp : UnOp → Val → EvalResult
  | .neg,  .int a  => checkInt53 (-a)
  | .bNot, .bool b => .ok (.bool (!b))
  | _,     _       => .runtimeError

def evalListMap (ev : ValEnv → Expr → EvalResult) (cEnv : ValEnv) (cBody : Expr) :
    List Val → EvalResult
  | [] => .ok (.list [])
  | x :: xs =>
      (ev (x :: cEnv) cBody).andThen fun y =>
        (evalListMap ev cEnv cBody xs).andThen fun
          | .list ys => .ok (.list (y :: ys))
          | _        => .runtimeError

def evalListFoldl (ev : ValEnv → Expr → EvalResult) (cEnv : ValEnv) (cBody : Expr) :
    Val → List Val → EvalResult
  | acc, [] => .ok acc
  | acc, x :: xs =>
      (ev (acc :: cEnv) cBody).andThen fun
        | .clos sEnv sBody =>
            (ev (x :: sEnv) sBody).andThen fun acc' =>
              evalListFoldl ev cEnv cBody acc' xs
        | _ => .runtimeError

def evalRepeat (ev : ValEnv → Expr → EvalResult) (cEnv : ValEnv) (cBody : Expr) :
    Nat → Val → EvalResult
  | 0, acc => .ok acc
  | k + 1, acc =>
      (ev (acc :: cEnv) cBody).andThen fun acc' =>
        evalRepeat ev cEnv cBody k acc'

/-- Fuel-indexed big-step evaluator for Mini-TS expressions. -/
def eval : Nat → ValEnv → Expr → EvalResult
  | 0, _, _ => .outOfFuel
  | fuel + 1, ρ, e =>
      match e with
      | .var idx =>
          match ρ[idx]? with
          | some v => .ok v
          | none   => .runtimeError
      | .lit l => evalLit l
      | .binOp op e₁ e₂ =>
          (eval fuel ρ e₁).andThen fun v₁ =>
            (eval fuel ρ e₂).andThen fun v₂ => evalBinOp op v₁ v₂
      | .unOp op e₁ =>
          (eval fuel ρ e₁).andThen (evalUnOp op)
      | .intSeal lo hi e₁ =>
          (eval fuel ρ e₁).andThen fun
            | .int a =>
                if decide (lo ≤ a ∧ a ≤ hi) && isSafeInt53Bool a then .ok (.int a)
                else .overflow
            | _ => .runtimeError
      | .ite c t f =>
          (eval fuel ρ c).andThen fun
            | .bool true  => eval fuel ρ t
            | .bool false => eval fuel ρ f
            | _           => .runtimeError
      | .letE e₁ e₂ =>
          (eval fuel ρ e₁).andThen fun v₁ => eval fuel (v₁ :: ρ) e₂
      | .pair e₁ e₂ =>
          (eval fuel ρ e₁).andThen fun v₁ =>
            (eval fuel ρ e₂).andThen fun v₂ => .ok (.pair v₁ v₂)
      | .fst e₁ =>
          (eval fuel ρ e₁).andThen fun
            | .pair v₁ _ => .ok v₁
            | _          => .runtimeError
      | .snd e₁ =>
          (eval fuel ρ e₁).andThen fun
            | .pair _ v₂ => .ok v₂
            | _          => .runtimeError
      | .inl _ e₁ =>
          (eval fuel ρ e₁).andThen fun v₁ => .ok (.inl v₁)
      | .inr _ e₁ =>
          (eval fuel ρ e₁).andThen fun v₁ => .ok (.inr v₁)
      | .caseSum s l r =>
          (eval fuel ρ s).andThen fun
            | .inl v => eval fuel (v :: ρ) l
            | .inr v => eval fuel (v :: ρ) r
            | _      => .runtimeError
      | .listNil _ => .ok (.list [])
      | .listCons hd tl =>
          (eval fuel ρ hd).andThen fun v =>
            (eval fuel ρ tl).andThen fun
              | .list vs => .ok (.list (v :: vs))
              | _        => .runtimeError
      | .isEmpty xs =>
          (eval fuel ρ xs).andThen fun
            | .list vs => .ok (.bool vs.isEmpty)
            | _        => .runtimeError
      | .listMap fn xs =>
          (eval fuel ρ fn).andThen fun
            | .clos cEnv cBody =>
                (eval fuel ρ xs).andThen fun
                  | .list vs => evalListMap (eval fuel) cEnv cBody vs
                  | _        => .runtimeError
            | _ => .runtimeError
      | .listFoldl step init xs =>
          (eval fuel ρ step).andThen fun
            | .clos cEnv cBody =>
                (eval fuel ρ init).andThen fun initV =>
                  (eval fuel ρ xs).andThen fun
                    | .list vs => evalListFoldl (eval fuel) cEnv cBody initV vs
                    | _        => .runtimeError
            | _ => .runtimeError
      | .repeatN nE initE stepE =>
          (eval fuel ρ nE).andThen fun
            | .int n =>
                if decide (0 ≤ n) then
                  (eval fuel ρ initE).andThen fun initV =>
                    (eval fuel ρ stepE).andThen fun
                      | .clos cEnv cBody => evalRepeat (eval fuel) cEnv cBody n.toNat initV
                      | _ => .runtimeError
                else .runtimeError
            | _ => .runtimeError
      | .sealE owner name e₁ =>
          (eval fuel ρ e₁).andThen fun v => .ok (.sealedVal owner name v)
      | .unsealE e₁ =>
          (eval fuel ρ e₁).andThen fun
            | .sealedVal _ _ v => .ok v
            | _                => .runtimeError
      | .lam _ body => .ok (.clos ρ body)
      | .app fn arg =>
          (eval fuel ρ fn).andThen fun
            | .clos cEnv cBody =>
                (eval fuel ρ arg).andThen fun v => eval fuel (v :: cEnv) cBody
            | _ => .runtimeError
      | .tlam body => .ok (.tclos ρ body)
      | .tapp e₁ _ =>
          (eval fuel ρ e₁).andThen fun
            | .tclos cEnv cBody => eval fuel cEnv cBody
            | _                 => .runtimeError
      | .hole => .runtimeError

/-! ### Fuel Monotonicity & Determinism -/

theorem evalListMap_mono {ev₁ ev₂ : ValEnv → Expr → EvalResult}
    (hmono : ∀ ρ e v, ev₁ ρ e = .ok v → ev₂ ρ e = .ok v)
    {cEnv : ValEnv} {cBody : Expr} {xs : List Val} {v : Val}
    (h : evalListMap ev₁ cEnv cBody xs = .ok v) :
    evalListMap ev₂ cEnv cBody xs = .ok v := by
  induction xs generalizing v with
  | nil => simpa [evalListMap] using h
  | cons x xs ih =>
      simp only [evalListMap] at h ⊢
      exact EvalResult.andThen_mono (hmono _ _)
        (fun _ _ hy => EvalResult.andThen_mono (fun _ => ih) (fun _ _ => id) hy) h

theorem evalListFoldl_mono {ev₁ ev₂ : ValEnv → Expr → EvalResult}
    (hmono : ∀ ρ e v, ev₁ ρ e = .ok v → ev₂ ρ e = .ok v)
    {cEnv : ValEnv} {cBody : Expr} {acc : Val} {xs : List Val} {v : Val}
    (h : evalListFoldl ev₁ cEnv cBody acc xs = .ok v) :
    evalListFoldl ev₂ cEnv cBody acc xs = .ok v := by
  induction xs generalizing acc v with
  | nil => simpa [evalListFoldl] using h
  | cons x xs ih =>
      simp only [evalListFoldl] at h ⊢
      refine EvalResult.andThen_mono (hmono _ _) ?_ h
      intro fnV _ hfn
      cases fnV with
      | clos sEnv sBody => exact EvalResult.andThen_mono (hmono _ _) (fun _ _ => ih) hfn
      | _ => cases hfn

theorem evalRepeat_mono {ev₁ ev₂ : ValEnv → Expr → EvalResult}
    (hmono : ∀ ρ e v, ev₁ ρ e = .ok v → ev₂ ρ e = .ok v)
    {cEnv : ValEnv} {cBody : Expr} {n : Nat} {acc v : Val}
    (h : evalRepeat ev₁ cEnv cBody n acc = .ok v) :
    evalRepeat ev₂ cEnv cBody n acc = .ok v := by
  induction n generalizing acc v with
  | zero => simpa [evalRepeat] using h
  | succ k ih =>
      simp only [evalRepeat] at h ⊢
      exact EvalResult.andThen_mono (hmono _ _) (fun _ _ => ih) h

/-- Fuel monotonicity: once evaluation succeeds with `.ok v`, any larger fuel gives `.ok v`. -/
theorem eval_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {ρ : ValEnv} {e : Expr} {v : Val}
    (h : eval f₁ ρ e = .ok v) : eval f₂ ρ e = .ok v := by
  induction f₁ generalizing f₂ ρ e v with
  | zero => simp [eval] at h
  | succ f₁ ih =>
      cases f₂ with
      | zero => omega
      | succ f₂ =>
          have hs : ∀ ρ' e' v', eval f₁ ρ' e' = .ok v' → eval f₂ ρ' e' = .ok v' :=
            fun _ _ _ hv => ih (Nat.le_of_succ_le_succ hle) hv
          cases e with
          | var _ | lit _ | listNil _ | lam _ _ | tlam _ =>
              simpa [eval] using h
          | hole => simp [eval] at h
          | binOp _ _ _ | pair _ _ | listCons _ _ =>
              simp only [eval] at h ⊢
              exact EvalResult.andThen_mono (hs _ _)
                (fun _ _ hx => EvalResult.andThen_mono (hs _ _) (fun _ _ => id) hx) h
          | unOp _ _ | intSeal _ _ _ | fst _ | snd _
          | inl _ _ | inr _ _ | isEmpty _ | sealE _ _ _ | unsealE _ =>
              simp only [eval] at h ⊢
              exact EvalResult.andThen_mono (hs _ _) (fun _ _ => id) h
          | ite _ _ _ =>
              simp only [eval] at h ⊢
              refine EvalResult.andThen_mono (hs _ _) ?_ h
              intro x _ hx
              cases x with
              | bool b => cases b <;> exact hs _ _ _ hx
              | _ => cases hx
          | letE _ _ =>
              simp only [eval] at h ⊢
              exact EvalResult.andThen_mono (hs _ _) (fun _ _ => hs _ _ _) h
          | caseSum _ _ _ =>
              simp only [eval] at h ⊢
              refine EvalResult.andThen_mono (hs _ _) ?_ h
              intro x _ hx
              cases x with
              | inl _ => exact hs _ _ _ hx
              | inr _ => exact hs _ _ _ hx
              | _ => cases hx
          | listMap _ _ =>
              simp only [eval] at h ⊢
              refine EvalResult.andThen_mono (hs _ _) ?_ h
              intro fnV _ hfn
              cases fnV with
              | clos _ _ =>
                  refine EvalResult.andThen_mono (hs _ _) ?_ hfn
                  intro xsV _ hxs
                  cases xsV with
                  | list _ => exact evalListMap_mono hs hxs
                  | _ => cases hxs
              | _ => cases hfn
          | listFoldl _ _ _ =>
              simp only [eval] at h ⊢
              refine EvalResult.andThen_mono (hs _ _) ?_ h
              intro fnV _ hfn
              cases fnV with
              | clos _ _ =>
                  refine EvalResult.andThen_mono (hs _ _) ?_ hfn
                  intro _ _ hinit
                  refine EvalResult.andThen_mono (hs _ _) ?_ hinit
                  intro xsV _ hxs
                  cases xsV with
                  | list _ => exact evalListFoldl_mono hs hxs
                  | _ => cases hxs
              | _ => cases hfn
          | repeatN _ _ _ =>
              simp only [eval] at h ⊢
              refine EvalResult.andThen_mono (hs _ _) ?_ h
              intro nV _ hn
              cases nV with
              | int n =>
                  by_cases hnn : 0 ≤ n
                  · simp only [hnn, decide_true, ↓reduceIte] at hn ⊢
                    refine EvalResult.andThen_mono (hs _ _) ?_ hn
                    intro _ _ hinit
                    refine EvalResult.andThen_mono (hs _ _) ?_ hinit
                    intro fnV _ hfn
                    cases fnV with
                    | clos _ _ => exact evalRepeat_mono hs hfn
                    | _ => cases hfn
                  · simp only [hnn, decide_false, Bool.false_eq_true, ↓reduceIte] at hn
                    cases hn
              | _ => cases hn
          | app _ _ =>
              simp only [eval] at h ⊢
              refine EvalResult.andThen_mono (hs _ _) ?_ h
              intro fnV _ hfn
              cases fnV with
              | clos _ _ => exact EvalResult.andThen_mono (hs _ _) (fun _ _ => hs _ _ _) hfn
              | _ => cases hfn
          | tapp _ _ =>
              simp only [eval] at h ⊢
              refine EvalResult.andThen_mono (hs _ _) ?_ h
              intro fnV _ hfn
              cases fnV with
              | tclos _ _ => exact hs _ _ _ hfn
              | _ => cases hfn

/-- Determinism of Mini-TS evaluation: any two terminating runs agree on the exact value. -/
theorem eval_deterministic {f₁ f₂ : Nat} {ρ : ValEnv} {e : Expr} {v₁ v₂ : Val}
    (h₁ : eval f₁ ρ e = .ok v₁) (h₂ : eval f₂ ρ e = .ok v₂) : v₁ = v₂ := by
  have h₁' := eval_mono (Nat.le_max_left f₁ f₂) h₁
  have h₂' := eval_mono (Nat.le_max_right f₁ f₂) h₂
  rw [h₁'] at h₂'
  injection h₂'

/-- `EvalTo ρ e v` states that `e` terminates cleanly in environment `ρ` with value `v`. -/
def EvalTo (ρ : ValEnv) (e : Expr) (v : Val) : Prop :=
  ∃ fuel : Nat, eval fuel ρ e = .ok v

theorem evalTo_deterministic {ρ : ValEnv} {e : Expr} {v₁ v₂ : Val}
    (h₁ : EvalTo ρ e v₁) (h₂ : EvalTo ρ e v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨_, hf₁⟩; rcases h₂ with ⟨_, hf₂⟩
  exact eval_deterministic hf₁ hf₂

end SoundTs
