import Residual.Kernel.Boundary
import Toolkit.Grade

/-!
  Toolkit/Obligation.lean
  =======================
  Language-agnostic function application over `SemEnv`, cast-free `appendEnv`/`splitEnv`,
  `Term.rename`/`weakenRight`, `PathFrame`/`evalPath`, `ScopedObl`, `EvalHolds`, and
  vacuity-guarded finite-domain enumeration & discharge (`RTy.enumFinite?`, `checkFiniteDomain`).
-/

namespace Residual

/-! ## 1. Function Application over `SemEnv` & `FnContract` -/

/-- Curried multi-argument function type `p₁ → p₂ → ... → ret`. -/
@[reducible] def arrs {sig : PrimSig} : List (RTy sig) → RTy sig → RTy sig
  | [],      ret => ret
  | a :: ps, ret => .arr a (arrs ps ret)

/-- Apply a curried semantic function to an argument telescope `SemEnv ρ ps`. -/
def evalAppEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {ps : List (RTy sig)} {ret : RTy sig},
      SemTy ρ (arrs ps ret) → SemEnv ρ ps → SemTy ρ ret
  | [],     _, v, ()       => v
  | _ :: _, _, f, (x, env) => evalAppEnv (f x) env

/-- Curry an environment-taking semantic function into `SemTy ρ (arrs ps ret)`. -/
def curryEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {ps : List (RTy sig)} {ret : RTy sig},
      (SemEnv ρ ps → SemTy ρ ret) → SemTy ρ (arrs ps ret)
  | [],     _, f => f ()
  | _ :: _, _, f => fun x => curryEnv (fun γ => f (x, γ))

theorem evalAppEnv_curryEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {ps : List (RTy sig)} {ret : RTy sig}
      (f : SemEnv ρ ps → SemTy ρ ret) (γ : SemEnv ρ ps),
      evalAppEnv (curryEnv f) γ = f γ
  | [],     _, _, ()     => rfl
  | _ :: _, _, f, (x, γ) => evalAppEnv_curryEnv (fun γ' => f (x, γ')) γ


/-! ## 2. Cast-Free `SemEnv` Append/Split, Term Weakening, `PathFrame` & `ContractObl` -/

/-- Cast-free concatenation of two semantic environments. -/
def appendEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)}, SemEnv ρ Γ₁ → SemEnv ρ Γ₂ → SemEnv ρ (Γ₁ ++ Γ₂)
  | [],     _, (),      γ₂ => γ₂
  | _ :: _, _, (v, γ₁), γ₂ => (v, appendEnv γ₁ γ₂)

/-- Cast-free splitting of a concatenated semantic environment. -/
def splitEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)}, SemEnv ρ (Γ₁ ++ Γ₂) → SemEnv ρ Γ₁ × SemEnv ρ Γ₂
  | [],     _, γ      => ((), γ)
  | _ :: _, _, (v, γ) => let p := splitEnv γ; ((v, p.1), p.2)

theorem splitEnv_appendEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)} (γ₁ : SemEnv ρ Γ₁) (γ₂ : SemEnv ρ Γ₂),
      splitEnv (appendEnv γ₁ γ₂) = (γ₁, γ₂)
  | [],     _, (),      _  => rfl
  | _ :: _, _, (_, γ₁), γ₂ => by simp [appendEnv, splitEnv, splitEnv_appendEnv γ₁ γ₂]

theorem appendEnv_splitEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)} (γ : SemEnv ρ (Γ₁ ++ Γ₂)),
      appendEnv (splitEnv γ).1 (splitEnv γ).2 = γ
  | [],     _, _      => rfl
  | _ :: _, _, (_, γ) => by simp [splitEnv, appendEnv, appendEnv_splitEnv γ]

/-- Lift a variable renaming under one additional binder. -/
def liftRen {sig : PrimSig} {Γ Δ : List (RTy sig)} {σ : RTy sig}
    (r : ∀ {τ}, Mem (sig := sig) τ Γ → Mem (sig := sig) τ Δ) :
    ∀ {τ}, Mem (sig := sig) τ (σ :: Γ) → Mem (sig := sig) τ (σ :: Δ)
  | _, .here    => .here
  | _, .there x => .there (r x)

/-- Total de Bruijn renaming on `Boundary.Term`. -/
def Term.rename {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ Δ : List (RTy sig)} {τ : RTy sig},
      (∀ {σ}, Mem (sig := sig) σ Γ → Mem (sig := sig) σ Δ) →
      Term sig pol m Γ τ → Term sig pol m Δ τ
  | _, _, _, _, .litInt n          => .litInt n
  | _, _, _, _, .litBool b         => .litBool b
  | _, _, _, _, .lit c             => .lit c
  | _, _, _, r, .prim1 op e        => .prim1 op (e.rename r)
  | _, _, _, r, .prim2 op e₁ e₂    => .prim2 op (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .pred1 op e        => .pred1 op (e.rename r)
  | _, _, _, r, .pred2 op e₁ e₂    => .pred2 op (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .addInt e₁ e₂      => .addInt (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .eqInt e₁ e₂       => .eqInt (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .ltInt e₁ e₂       => .ltInt (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .var x             => .var (r x)
  | _, _, _, r, .pair e₁ e₂        => .pair (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .fst e             => .fst (e.rename r)
  | _, _, _, r, .snd e             => .snd (e.rename r)
  | _, _, _, r, .inl e             => .inl (e.rename r)
  | _, _, _, r, .inr e             => .inr (e.rename r)
  | _, _, _, r, .caseSum e l r'    => .caseSum (e.rename r) (l.rename (liftRen r)) (r'.rename (liftRen r))
  | _, _, _, _, .nil               => .nil
  | _, _, _, r, .cons hd tl        => .cons (hd.rename r) (tl.rename r)
  | _, _, _, r, .foldr f z xs      => .foldr (f.rename r) (z.rename r) (xs.rename r)
  | _, _, _, r, .lam body          => .lam (body.rename (liftRen r))
  | _, _, _, r, .app f a           => .app (f.rename r) (a.rename r)
  | _, _, _, r, .ite c t f         => .ite (c.rename r) (t.rename r) (f.rename r)
  | _, _, _, r, .wrap tag h e      => .wrap tag h (e.rename r)
  | _, _, _, r, .trySeal tag h p e => .trySeal tag h p (e.rename r)
  | _, _, _, r, .unwrap tag h e    => .unwrap tag h (e.rename r)

private theorem lookup_liftRen {sig : PrimSig} {ρ : String → Type} {Γ Δ : List (RTy sig)} {σ : RTy sig}
    {r : ∀ {τ}, Mem (sig := sig) τ Γ → Mem (sig := sig) τ Δ}
    {γ : SemEnv ρ Γ} {δ : SemEnv ρ Δ}
    (h : ∀ {τ} (x : Mem (sig := sig) τ Γ), lookup (r x) δ = lookup x γ)
    (v : SemTy ρ σ) :
    ∀ {τ} (y : Mem (sig := sig) τ (σ :: Γ)), lookup (liftRen r y) (v, δ) = lookup y (v, γ)
  | _, .here    => rfl
  | _, .there y => h y

theorem denote_rename {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type} :
    ∀ {Γ Δ : List (RTy sig)} {τ : RTy sig}
      (r : ∀ {σ}, Mem (sig := sig) σ Γ → Mem (sig := sig) σ Δ)
      (e : Term sig pol m Γ τ) (γ : SemEnv ρ Γ) (δ : SemEnv ρ Δ),
      (∀ {σ} (x : Mem (sig := sig) σ Γ), lookup (r x) δ = lookup x γ) →
      denote (ρ := ρ) (e.rename r) δ = denote (ρ := ρ) e γ
  | _, _, _, _, .litInt _,         _, _, _ => rfl
  | _, _, _, _, .litBool _,        _, _, _ => rfl
  | _, _, _, _, .lit _,            _, _, _ => rfl
  | _, _, _, r, .prim1 _ e,        γ, δ, h => congrArg _ (denote_rename r e γ δ h)
  | _, _, _, r, .prim2 _ e₁ e₂,    γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .pred1 _ e,        γ, δ, h => congrArg _ (denote_rename r e γ δ h)
  | _, _, _, r, .pred2 _ e₁ e₂,    γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .addInt e₁ e₂,     γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .eqInt e₁ e₂,      γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .ltInt e₁ e₂,      γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .var x,            _, _, h => h x
  | _, _, _, r, .pair e₁ e₂,       γ, δ, h => Prod.ext (denote_rename r e₁ γ δ h) (denote_rename r e₂ γ δ h)
  | _, _, _, r, .fst e,            γ, δ, h => congrArg Prod.fst (denote_rename r e γ δ h)
  | _, _, _, r, .snd e,            γ, δ, h => congrArg Prod.snd (denote_rename r e γ δ h)
  | _, _, _, r, .inl e,            γ, δ, h => congrArg Sum.inl (denote_rename r e γ δ h)
  | _, _, _, r, .inr e,            γ, δ, h => congrArg Sum.inr (denote_rename r e γ δ h)
  | _, _, _, r, .caseSum e l r',   γ, δ, h => by
      dsimp [Term.rename, denote]; rw [denote_rename r e γ δ h]
      cases denote (ρ := ρ) e γ with
      | inl a => exact denote_rename (liftRen r) l (a, γ) (a, δ) (lookup_liftRen h a)
      | inr b => exact denote_rename (liftRen r) r' (b, γ) (b, δ) (lookup_liftRen h b)
  | _, _, _, _, .nil,              _, _, _ => rfl
  | _, _, _, r, .cons hd tl,       γ, δ, h => by simp [Term.rename, denote, denote_rename r hd γ δ h, denote_rename r tl γ δ h]
  | _, _, _, r, .foldr f z xs,     γ, δ, h => by simp [Term.rename, denote, denote_rename r f γ δ h, denote_rename r z γ δ h, denote_rename r xs γ δ h]
  | _, _, _, r, .lam body,         γ, δ, h => funext fun x => denote_rename (liftRen r) body (x, γ) (x, δ) (lookup_liftRen h x)
  | _, _, _, r, .app f a,          γ, δ, h => by dsimp [Term.rename, denote]; rw [denote_rename r f γ δ h, denote_rename r a γ δ h]
  | _, _, _, r, .ite c t f,        γ, δ, h => by dsimp [Term.rename, denote]; rw [denote_rename r c γ δ h, denote_rename r t γ δ h, denote_rename r f γ δ h]
  | _, _, _, r, .wrap _ _ e,       γ, δ, h => denote_rename r e γ δ h
  | _, _, _, r, .trySeal _ _ _ e,  γ, δ, h => by dsimp [Term.rename, denote]; rw [denote_rename r e γ δ h]
  | _, _, _, r, .unwrap _ _ e,     γ, δ, h => denote_rename r e γ δ h

/-- Weaken a context index `Mem τ Γ` into `Γ ++ Δ`. -/
def Mem.weakenRight {sig : PrimSig} {τ : RTy sig} :
    ∀ {Γ Δ : List (RTy sig)}, Mem (sig := sig) τ Γ → Mem (sig := sig) τ (Γ ++ Δ)
  | _, _, .here    => .here
  | _, _, .there x => .there x.weakenRight

theorem lookup_weakenRight {sig : PrimSig} {ρ : String → Type} {τ : RTy sig} :
    ∀ {Γ Δ : List (RTy sig)} (x : Mem (sig := sig) τ Γ)
      (γ : SemEnv ρ Γ) (δ : SemEnv ρ Δ),
      lookup (x.weakenRight (Δ := Δ)) (appendEnv γ δ) = lookup x γ
  | _, _, .here,    (_, _), _ => rfl
  | _, _, .there x, (_, γ), δ => lookup_weakenRight x γ δ

/-- Lift a term from context `Γ` into `Γ ++ Δ` without changing its denotation. -/
def Term.weakenRight {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy sig)} {τ : RTy sig}
    (e : Term sig pol m Γ τ) (Δ : List (RTy sig)) : Term sig pol m (Γ ++ Δ) τ :=
  e.rename (fun x => x.weakenRight (Δ := Δ))

theorem denote_weakenRight {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {Γ Δ : List (RTy sig)} {τ : RTy sig}
    (e : Term sig pol m Γ τ) (γ : SemEnv ρ Γ) (δ : SemEnv ρ Δ) :
    denote (ρ := ρ) (e.weakenRight Δ) (appendEnv γ δ) = denote (ρ := ρ) e γ :=
  denote_rename (fun x => x.weakenRight (Δ := Δ)) e γ (appendEnv γ δ)
    (fun x => lookup_weakenRight x γ δ)

/-- Path-conditioned telescope tracking branch guards (`assumeTrue`, `assumeFalse`),
    sum-branch narrowings (`assumeInl`, `assumeInr`), and local bindings (`bindLet`)
    from an entry context `Γ` to an obligation site context `Δ`. -/
inductive PathFrame (sig : PrimSig) (pol : BoundaryPolicy) (m : Mod) :
    List (RTy sig) → List (RTy sig) → Type where
  | nil         {Γ} : PathFrame sig pol m Γ Γ
  | assumeTrue  {Γ Δ} (cond : Term sig pol m Γ .bool)
                      (rest : PathFrame sig pol m Γ Δ) : PathFrame sig pol m Γ Δ
  | assumeFalse {Γ Δ} (cond : Term sig pol m Γ .bool)
                      (rest : PathFrame sig pol m Γ Δ) : PathFrame sig pol m Γ Δ
  | bindLet     {Γ Δ a} (rhs : Term sig pol m Γ a)
                        (rest : PathFrame sig pol m (a :: Γ) Δ) : PathFrame sig pol m Γ Δ
  | assumeInl   {Γ Δ τ₁ τ₂} (scrut : Term sig pol m Γ (.sum τ₁ τ₂))
                            (rest : PathFrame sig pol m (τ₁ :: Γ) Δ) : PathFrame sig pol m Γ Δ
  | assumeInr   {Γ Δ τ₁ τ₂} (scrut : Term sig pol m Γ (.sum τ₁ τ₂))
                            (rest : PathFrame sig pol m (τ₂ :: Γ) Δ) : PathFrame sig pol m Γ Δ

/-- Sequential composition of path telescopes. -/
def PathFrame.append {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (RTy sig)},
      PathFrame sig pol m Γ₁ Γ₂ → PathFrame sig pol m Γ₂ Γ₃ → PathFrame sig pol m Γ₁ Γ₃
  | _, _, _, .nil,                  q => q
  | _, _, _, .assumeTrue c rest,    q => .assumeTrue c (rest.append q)
  | _, _, _, .assumeFalse c rest,   q => .assumeFalse c (rest.append q)
  | _, _, _, .bindLet rhs rest,     q => .bindLet rhs (rest.append q)
  | _, _, _, .assumeInl scrut rest, q => .assumeInl scrut (rest.append q)
  | _, _, _, .assumeInr scrut rest, q => .assumeInr scrut (rest.append q)

/-- Computable total path evaluation: returns `some δ` iff every guard along the path
    is satisfied by `γ`, producing the extended environment `δ : SemEnv ρ Δ`. -/
def evalPath {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type} :
    ∀ {Γ Δ : List (RTy sig)}, PathFrame sig pol m Γ Δ → SemEnv ρ Γ → Option (SemEnv ρ Δ)
  | _, _, .nil,                  γ => some γ
  | _, _, .assumeTrue c rest,    γ => if denote (ρ := ρ) c γ = true  then evalPath rest γ else none
  | _, _, .assumeFalse c rest,   γ => if denote (ρ := ρ) c γ = false then evalPath rest γ else none
  | _, _, .bindLet rhs rest,     γ => evalPath rest (denote (ρ := ρ) rhs γ, γ)
  | _, _, .assumeInl scrut rest, γ =>
      match denote (ρ := ρ) scrut γ with
      | .inl v => evalPath rest (v, γ)
      | .inr _ => none
  | _, _, .assumeInr scrut rest, γ =>
      match denote (ρ := ρ) scrut γ with
      | .inl _ => none
      | .inr v => evalPath rest (v, γ)

theorem evalPath_append {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (RTy sig)}
      (p : PathFrame sig pol m Γ₁ Γ₂) (q : PathFrame sig pol m Γ₂ Γ₃)
      (γ : SemEnv ρ Γ₁),
      evalPath (ρ := ρ) (p.append q) γ = (evalPath (ρ := ρ) p γ).bind (evalPath (ρ := ρ) q)
  | _, _, _, .nil,                  _, _ => rfl
  | _, _, _, .assumeTrue c rest,    q, γ => by
      dsimp [PathFrame.append, evalPath]; cases denote (ρ := ρ) c γ
      · rfl
      · exact evalPath_append rest q γ
  | _, _, _, .assumeFalse c rest,   q, γ => by
      dsimp [PathFrame.append, evalPath]; cases denote (ρ := ρ) c γ
      · exact evalPath_append rest q γ
      · rfl
  | _, _, _, .bindLet rhs rest,     q, γ => evalPath_append rest q (denote (ρ := ρ) rhs γ, γ)
  | _, _, _, .assumeInl scrut rest, q, γ => by
      dsimp [PathFrame.append, evalPath]; cases denote (ρ := ρ) scrut γ
      · exact evalPath_append rest q (_, γ)
      · rfl
  | _, _, _, .assumeInr scrut rest, q, γ => by
      dsimp [PathFrame.append, evalPath]; cases denote (ρ := ρ) scrut γ
      · rfl
      · exact evalPath_append rest q (_, γ)

def Term.isLitTrue {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy sig)} : Term sig pol m Γ .bool → Bool
  | .litBool true => true
  | _             => false

def Term.isLitFalse {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy sig)} : Term sig pol m Γ .bool → Bool
  | .litBool false => true
  | _              => false

theorem Term.denote_of_isLitTrue {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type} {Γ : List (RTy sig)} (e : Term sig pol m Γ .bool)
    (h : e.isLitTrue = true) (γ : SemEnv ρ Γ) : denote (ρ := ρ) e γ = true := by
  cases e with
  | litBool b => cases b <;> first | rfl | cases h
  | _ => cases h

theorem Term.denote_of_isLitFalse {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type} {Γ : List (RTy sig)} (e : Term sig pol m Γ .bool)
    (h : e.isLitFalse = true) (γ : SemEnv ρ Γ) : denote (ρ := ρ) e γ = false := by
  cases e with
  | litBool b => cases b <;> first | rfl | cases h
  | _ => cases h

/-- Syntactic check detecting unconditionally unreachable paths (`assumeTrue false` / `assumeFalse true`). -/
def PathFrame.isStaticallyUnreachable {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ Δ : List (RTy sig)}, PathFrame sig pol m Γ Δ → Bool
  | _, _, .nil                  => false
  | _, _, .assumeTrue c rest    => c.isLitFalse || rest.isStaticallyUnreachable
  | _, _, .assumeFalse c rest   => c.isLitTrue  || rest.isStaticallyUnreachable
  | _, _, .bindLet _ rest       => rest.isStaticallyUnreachable
  | _, _, .assumeInl _ rest     => rest.isStaticallyUnreachable
  | _, _, .assumeInr _ rest     => rest.isStaticallyUnreachable

theorem PathFrame.evalPath_eq_none_of_unreachable
    {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {Γ Δ : List (RTy sig)} (p : PathFrame sig pol m Γ Δ) :
    ∀ (γ : SemEnv ρ Γ), p.isStaticallyUnreachable = true → evalPath (ρ := ρ) p γ = none := by
  induction p with
  | nil => intro _ h; cases h
  | assumeTrue c rest ih =>
    intro γ h; simp only [PathFrame.isStaticallyUnreachable, Bool.or_eq_true] at h; dsimp [evalPath]
    rcases h with hF | hR
    · rw [c.denote_of_isLitFalse hF γ]; rfl
    · split; exact ih γ hR; rfl
  | assumeFalse c rest ih =>
    intro γ h; simp only [PathFrame.isStaticallyUnreachable, Bool.or_eq_true] at h; dsimp [evalPath]
    rcases h with hT | hR
    · rw [c.denote_of_isLitTrue hT γ]; rfl
    · split; exact ih γ hR; rfl
  | bindLet rhs rest ih => intro γ h; exact ih (denote (ρ := ρ) rhs γ, γ) h
  | assumeInl scrut rest ih =>
    intro γ h; dsimp [evalPath]; cases denote (ρ := ρ) scrut γ
    · exact ih (_, γ) h
    · rfl
  | assumeInr scrut rest ih =>
    intro γ h; dsimp [evalPath]; cases denote (ρ := ρ) scrut γ
    · rfl
    · exact ih (_, γ) h


/-- Pure-syntax function-entry obligation inside a module with import context `depΓ` and
    free function parameters `paramΓ` (so `entryΓ = paramΓ ++ depΓ` with zero casts). -/
structure ScopedObl (sig : PrimSig) (pol : BoundaryPolicy) (depΓ : List (RTy sig)) where
  m      : Mod
  paramΓ : List (RTy sig)
  gateΓ  : List (RTy sig)
  path   : PathFrame sig pol m (paramΓ ++ depΓ) gateΓ
  check  : Term sig pol m gateΓ .bool

/-- Validity of `obl` at a concrete linked dependency environment `depEnv : SemEnv ρ depΓ`,
    quantifying only over the function parameters `paramEnv : SemEnv ρ obl.paramΓ`. -/
def ScopedObl.holdsAt {sig : PrimSig} {pol : BoundaryPolicy} {depΓ : List (RTy sig)}
    (ρ : String → Type) (obl : ScopedObl sig pol depΓ) (depEnv : SemEnv ρ depΓ) : Prop :=
  ∀ (paramEnv : SemEnv ρ obl.paramΓ) (δ : SemEnv ρ obl.gateΓ),
    evalPath (ρ := ρ) obl.path (appendEnv paramEnv depEnv) = some δ →
    denote (ρ := ρ) obl.check δ = true

/-- Modular Assume–Guarantee validity of `obl` over all dependency environments satisfying `P_dep`. -/
def ScopedObl.holdsUnder {sig : PrimSig} {pol : BoundaryPolicy} {depΓ : List (RTy sig)}
    (ρ : String → Type) (P_dep : SemEnv ρ depΓ → Prop) (obl : ScopedObl sig pol depΓ) : Prop :=
  ∀ (depEnv : SemEnv ρ depΓ), P_dep depEnv → obl.holdsAt ρ depEnv


/-! ### Finite-Domain Enumeration & Vacuity-Guarded Exhaustive `[P]` Discharge -/

/-- Bounded Cartesian product: returns `none` if `xs.length * ys.length > cap`,
    otherwise `some` exhaustive product list `xs × ys`. -/
def listProductCap {α β : Type} (cap : Nat) (xs : List α) (ys : List β) :
    Option (List (α × β)) :=
  if xs.length * ys.length ≤ cap then
    some (xs.flatMap fun x => ys.map fun y => (x, y))
  else
    none

theorem mem_listProductCap {α β : Type} {cap : Nat} {xs : List α} {ys : List β}
    {ps : List (α × β)} (h : listProductCap cap xs ys = some ps)
    {a : α} {b : β} (ha : a ∈ xs) (hb : b ∈ ys) :
    (a, b) ∈ ps := by
  dsimp [listProductCap] at h
  split at h
  · cases h
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  · cases h

/-- Computable finite-domain enumerator over `RTy`, parameterized by a base-type
    enumerator `baseEnum?` and state-space cap `cap`. Returns `none` for infinite,
    polymorphic, function, or over-cap domains. -/
def RTy.enumFinite? {sig : PrimSig} {ρ : String → Type}
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat) :
    (τ : RTy sig) → Option (List (SemTy ρ τ))
  | .bool =>
    if 2 ≤ cap then some [false, true] else none
  | .base b =>
    match baseEnum? b with
    | some xs => if xs.length ≤ cap then some xs else none
    | none    => none
  | .pair a b =>
    match a.enumFinite? baseEnum? cap with
    | none    => none
    | some xs =>
      match b.enumFinite? baseEnum? cap with
      | none    => none
      | some ys => listProductCap cap xs ys
  | .sum a b =>
    match a.enumFinite? baseEnum? cap with
    | none    => none
    | some xs =>
      match b.enumFinite? baseEnum? cap with
      | none    => none
      | some ys =>
        if xs.length + ys.length ≤ cap then
          some (xs.map Sum.inl ++ ys.map Sum.inr)
        else
          none
  | .box _ a =>
    a.enumFinite? baseEnum? cap
  | .int | .tvar _ | .list _ | .arr _ _ =>
    none

theorem RTy.mem_enumFinite? {sig : PrimSig} {ρ : String → Type}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs)
    {cap : Nat} :
    ∀ (τ : RTy sig) {xs : List (SemTy ρ τ)},
      τ.enumFinite? baseEnum? cap = some xs →
      ∀ v : SemTy ρ τ, v ∈ xs
  | .bool, xs, h, v => by
    dsimp [RTy.enumFinite?] at h
    split at h
    · cases h; cases v <;> simp
    · cases h
  | .base b, xs, h, v => by
    dsimp [RTy.enumFinite?] at h
    cases hb : baseEnum? b with
    | none => simp [hb] at h
    | some bs =>
      simp only [hb] at h
      split at h
      · cases h; exact hBase b xs hb v
      · cases h
  | .pair a b, xs, h, (va, vb) => by
    dsimp [RTy.enumFinite?] at h
    cases ha : a.enumFinite? (ρ := ρ) baseEnum? cap with
    | none => simp [ha] at h
    | some xsA =>
      simp only [ha] at h
      cases hb : b.enumFinite? (ρ := ρ) baseEnum? cap with
      | none => simp [hb] at h
      | some xsB =>
        simp only [hb] at h
        exact mem_listProductCap h
          (RTy.mem_enumFinite? hBase a ha va)
          (RTy.mem_enumFinite? hBase b hb vb)
  | .sum a b, xs, h, v => by
    dsimp [RTy.enumFinite?] at h
    cases ha : a.enumFinite? (ρ := ρ) baseEnum? cap with
    | none => simp [ha] at h
    | some xsA =>
      simp only [ha] at h
      cases hb : b.enumFinite? (ρ := ρ) baseEnum? cap with
      | none => simp [hb] at h
      | some xsB =>
        simp only [hb] at h
        split at h
        · cases h
          cases v with
          | inl va =>
            exact List.mem_append_left _
              (List.mem_map.mpr ⟨va, RTy.mem_enumFinite? hBase a ha va, rfl⟩)
          | inr vb =>
            exact List.mem_append_right _
              (List.mem_map.mpr ⟨vb, RTy.mem_enumFinite? hBase b hb vb, rfl⟩)
        · cases h
  | .box _ a, xs, h, v =>
    RTy.mem_enumFinite? hBase a h v
  | .int, _, h, _ | .tvar _, _, h, _ | .list _, _, h, _ | .arr _ _, _, h, _ => by
    cases h

/-- Computable finite-domain enumerator over environment contexts `List (RTy sig)`.
    Subsumes the 0-parameter unit environment `[] ↦ some [()]` whenever `1 ≤ cap`. -/
def enumEnvFinite? {sig : PrimSig} {ρ : String → Type}
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat) :
    (Γ : List (RTy sig)) → Option (List (SemEnv ρ Γ))
  | [] =>
    if 1 ≤ cap then some [()] else none
  | τ :: Γ' =>
    match τ.enumFinite? baseEnum? cap with
    | none    => none
    | some xs =>
      match enumEnvFinite? baseEnum? cap Γ' with
      | none    => none
      | some ys => listProductCap cap xs ys

theorem mem_enumEnvFinite? {sig : PrimSig} {ρ : String → Type}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs)
    {cap : Nat} :
    ∀ (Γ : List (RTy sig)) {envs : List (SemEnv ρ Γ)},
      enumEnvFinite? baseEnum? cap Γ = some envs →
      ∀ γ : SemEnv ρ Γ, γ ∈ envs
  | [], envs, h, () => by
    dsimp [enumEnvFinite?] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · cases h
  | τ :: Γ', envs, h, (v, γ') => by
    dsimp [enumEnvFinite?] at h
    cases hτ : τ.enumFinite? (ρ := ρ) baseEnum? cap with
    | none => simp [hτ] at h
    | some xs =>
      simp only [hτ] at h
      cases hΓ : enumEnvFinite? (ρ := ρ) baseEnum? cap Γ' with
      | none => simp [hΓ] at h
      | some ys =>
        simp only [hΓ] at h
        exact mem_listProductCap h
          (RTy.mem_enumFinite? hBase τ hτ v)
          (mem_enumEnvFinite? hBase Γ' hΓ γ')

/-- Universal semantic validity of an optional-boolean obligation evaluator:
    `none` = path unreachable / precondition false, `some true` = reached & holds,
    `some false` = reached & violated. -/
def EvalHolds {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    (eval : SemEnv ρ Γ → Option Bool) : Prop :=
  ∀ γ, match eval γ with
    | some b => b = true
    | none   => True

theorem EvalHolds_iff {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    (eval : SemEnv ρ Γ → Option Bool) :
    EvalHolds eval ↔ ∀ γ b, eval γ = some b → b = true := by
  constructor
  · intro h γ b hev; have hγ := h γ; rw [hev] at hγ; exact hγ
  · intro h γ; cases hev : eval γ with
    | none => trivial
    | some b => exact h γ b hev


inductive FiniteCheckResult {sig : PrimSig} (Γ : List (RTy sig)) (ρ : String → Type) where
  | proved
  | refuted (witness : SemEnv ρ Γ)
  | vacuous
  | notFinite

private def scanFiniteEnvs {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    (eval : SemEnv ρ Γ → Option Bool) :
    Bool → List (SemEnv ρ Γ) → FiniteCheckResult Γ ρ
  | seen, []      => if seen then .proved else .vacuous
  | seen, γ :: gs =>
    match eval γ with
    | some false => .refuted γ
    | some true  => scanFiniteEnvs eval true gs
    | none       => scanFiniteEnvs eval seen gs

/-- Vacuity-guarded exhaustive finite-domain checker over any evaluator `eval`. -/
def checkFiniteDomain {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat)
    (eval : SemEnv ρ Γ → Option Bool) : FiniteCheckResult Γ ρ :=
  match enumEnvFinite? (ρ := ρ) baseEnum? cap Γ with
  | none      => .notFinite
  | some envs => scanFiniteEnvs eval false envs

private theorem scanFiniteEnvs_proved {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {eval : SemEnv ρ Γ → Option Bool} :
    ∀ {seen : Bool} {envs : List (SemEnv ρ Γ)},
      scanFiniteEnvs eval seen envs = .proved →
      (∀ γ ∈ envs, match eval γ with | some b => b = true | none => True) ∧
      (seen = true ∨ ∃ γ ∈ envs, eval γ = some true)
  | true, [], _ => ⟨(fun _ h => nomatch h), Or.inl rfl⟩
  | false, [], h => by cases h
  | seen, γ :: gs, h => by
    dsimp [scanFiniteEnvs] at h
    cases hev : eval γ with
    | none =>
      rw [hev] at h
      rcases scanFiniteEnvs_proved h with ⟨hAll, hSeen⟩
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hev]; trivial
        · exact hAll x hx'
      · rcases hSeen with hs | ⟨x, hx, hxt⟩
        · exact Or.inl hs
        · exact Or.inr ⟨x, List.mem_cons_of_mem γ hx, hxt⟩
    | some b =>
      cases b with
      | false => rw [hev] at h; cases h
      | true =>
        rw [hev] at h
        rcases scanFiniteEnvs_proved h with ⟨hAll, _⟩
        refine ⟨fun x hx => ?_, Or.inr ⟨γ, List.mem_cons_self .., hev⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hev]
        · exact hAll x hx'

private theorem scanFiniteEnvs_refuted {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {eval : SemEnv ρ Γ → Option Bool} :
    ∀ {seen : Bool} {envs : List (SemEnv ρ Γ)} {w : SemEnv ρ Γ},
      scanFiniteEnvs eval seen envs = .refuted w →
      eval w = some false
  | true, [], _, h => by cases h
  | false, [], _, h => by cases h
  | seen, γ :: gs, w, h => by
    dsimp [scanFiniteEnvs] at h
    cases hev : eval γ with
    | none => rw [hev] at h; exact scanFiniteEnvs_refuted h
    | some b =>
      cases b with
      | false => rw [hev] at h; cases h; exact hev
      | true  => rw [hev] at h; exact scanFiniteEnvs_refuted h

private theorem scanFiniteEnvs_vacuous {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {eval : SemEnv ρ Γ → Option Bool} :
    ∀ {seen : Bool} {envs : List (SemEnv ρ Γ)},
      scanFiniteEnvs eval seen envs = .vacuous →
      seen = false ∧ ∀ γ ∈ envs, eval γ = none
  | true, [], h => by cases h
  | false, [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | seen, γ :: gs, h => by
    dsimp [scanFiniteEnvs] at h
    cases hev : eval γ with
    | none =>
      rw [hev] at h
      rcases scanFiniteEnvs_vacuous h with ⟨hSeen, hAll⟩
      refine ⟨hSeen, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hev
      · exact hAll x hx'
    | some b =>
      cases b with
      | false => rw [hev] at h; cases h
      | true  =>
        rw [hev] at h
        rcases scanFiniteEnvs_vacuous h with ⟨hSeen, _⟩
        cases hSeen

theorem checkFiniteDomain_proved {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs)
    {cap : Nat} {eval : SemEnv ρ Γ → Option Bool}
    (h : checkFiniteDomain baseEnum? cap eval = .proved) :
    EvalHolds eval ∧ ∃ γ : SemEnv ρ Γ, eval γ = some true := by
  dsimp [checkFiniteDomain] at h
  cases he : enumEnvFinite? (ρ := ρ) baseEnum? cap Γ with
  | none => rw [he] at h; cases h
  | some envs =>
    rw [he] at h
    rcases scanFiniteEnvs_proved h with ⟨hAll, hSeen⟩
    refine ⟨fun γ => hAll γ (mem_enumEnvFinite? hBase Γ he γ), ?_⟩
    rcases hSeen with hFalse | ⟨γ, _, hγ⟩
    · cases hFalse
    · exact ⟨γ, hγ⟩

theorem checkFiniteDomain_refuted {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    {cap : Nat} {eval : SemEnv ρ Γ → Option Bool} {γ : SemEnv ρ Γ}
    (h : checkFiniteDomain baseEnum? cap eval = .refuted γ) :
    eval γ = some false ∧ ¬ EvalHolds eval := by
  dsimp [checkFiniteDomain] at h
  cases he : enumEnvFinite? (ρ := ρ) baseEnum? cap Γ with
  | none => rw [he] at h; cases h
  | some envs =>
    rw [he] at h
    have hFalse : eval γ = some false := scanFiniteEnvs_refuted h
    refine ⟨hFalse, fun hHolds => ?_⟩
    have hγ := hHolds γ
    rw [hFalse] at hγ
    cases hγ

theorem checkFiniteDomain_vacuous {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs)
    {cap : Nat} {eval : SemEnv ρ Γ → Option Bool}
    (h : checkFiniteDomain baseEnum? cap eval = .vacuous) :
    ∀ γ : SemEnv ρ Γ, eval γ = none := by
  dsimp [checkFiniteDomain] at h
  cases he : enumEnvFinite? (ρ := ρ) baseEnum? cap Γ with
  | none => rw [he] at h; cases h
  | some envs =>
    rw [he] at h
    exact fun γ => (scanFiniteEnvs_vacuous h).2 γ (mem_enumEnvFinite? hBase Γ he γ)


end Residual
