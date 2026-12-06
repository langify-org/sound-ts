import SoundTs.Model.Contract
import SoundTs.Frontend.Ir
import SoundTs.Frontend.TypeRes

/-!
  SoundTs/Frontend/Typing.lean
  =============================
  Frontend Layer B (imports ONLY `SoundTs.Model.Contract`, `SoundTs.Frontend.Ir`, and
  `SoundTs.Frontend.TypeRes`):
  - Typing context (`CtxEntry`, `Ctx`, `CtxHit`) with predicate refinement (`Ctx.refineVar`).
  - Context renamings, `LetChain`, `mkLams`, `dropRightTerm?`, `LetChain.closeSmart`, and their
    machine-checked denotational lemmas (used by `ModContractInfo.SoundFor` proofs in `Elaborate`).
  - Indexed `RefTerm` wrapper bundling `Term ... τ.erased.toRTy` with accumulated `CallObl`s,
    indexed by `τ : RefDataTy pol`.
  - ONE single audited `coerceRefTerm` / `coerceRefTermM` coercion funnel (`subtyping_orthogonal`
    / `emitRefIntro*` kept `private` inside this module so downstream elaborators CANNOT silently
    change a `RefTerm`'s refined type from `τ₁` to `τ₂` without going through `coerceRefTerm`).
  - Union / string-enum split, inject, widen, and single + compound `&&` narrowing helpers.

  ZERO `Lean`, `Std`, `Ts.Cst`, `Extract`, `ElabExpr`, `Elaborate`, `Verify`, `Cli`.
  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Typing Context (`CtxEntry` / `Ctx`) -/

inductive CtxEntry (pol : BoundaryPolicy) where
  | val             (ty : RefDataTy pol)
  | narrowedSingle  (disc : String) (tag : String)
                    {fs : List (String × Bool × BaseTy)}
                    (fields : RefFields pol fs)
                    (origBase : BaseTy) (origRef : RefBaseTy pol origBase)
  | narrowedSub     (disc : String)
                    {vs : List (String × List (String × Bool × BaseTy))}
                    (remVariants : RefVariants pol vs)
                    (origBase : BaseTy) (origRef : RefBaseTy pol origBase)
  | narrowedStrLit  (lit : String) (origBase : BaseTy) (origRef : RefBaseTy pol origBase)
  | narrowedStrEnum (remLits : List String) (origBase : BaseTy) (origRef : RefBaseTy pol origBase)
  | hidden          (rty : RTy tsPrimSig)
  | fn              (sig : FnSig) (paramRefs : RefParams pol sig.params) (retRef : RefOf pol sig.ret)
  | modRec          (exports : List (String × ExportSig))

@[reducible] def CtxEntry.toRTy {pol : BoundaryPolicy} : CtxEntry pol → RTy tsPrimSig
  | .val d                            => d.erased.toRTy
  | .narrowedSingle _ _ (fs := fs) _ _ _ => fieldsToRTy fs
  | .narrowedSub _ (vs := vs) _ _ _   => variantsToRTy vs
  | .narrowedStrLit _ _ _             => .base .unit
  | .narrowedStrEnum ls _ _           => strEnumToRTy ls
  | .hidden r                         => r
  | .fn f _ _                         => f.toRTy
  | .modRec es                        => exportsToRTy es

inductive Ctx (pol : BoundaryPolicy) : List (RTy tsPrimSig) → Type where
  | nil  : Ctx pol []
  | cons (name : String) (entry : CtxEntry pol) {Γ : List (RTy tsPrimSig)} (rest : Ctx pol Γ) :
      Ctx pol (entry.toRTy :: Γ)

structure CtxHit (pol : BoundaryPolicy) (Γ : List (RTy tsPrimSig)) where
  entry : CtxEntry pol
  mem   : Mem entry.toRTy Γ

def Ctx.lookup {pol : BoundaryPolicy} : ∀ {Γ}, Ctx pol Γ → String → Option (CtxHit pol Γ)
  | _, .nil, _ => none
  | _, .cons n e rest, target =>
      if n == target then some ⟨e, .here⟩
      else (rest.lookup target).map (fun ⟨e', m⟩ => ⟨e', .there m⟩)

def Ctx.lookupOrigBase {pol : BoundaryPolicy} :
    ∀ {Γ}, Ctx pol Γ → String → (target : BaseTy) → Option (Mem target.toRTy Γ)
  | _, .nil, _, _ => none
  | _, .cons n (.val ⟨⟨false, b⟩, _⟩) rest, name, target =>
      if n == name then
        if h : b = target then some (h ▸ .here)
        else (rest.lookupOrigBase name target).map .there
      else (rest.lookupOrigBase name target).map .there
  | _, .cons _ _ rest, name, target =>
      (rest.lookupOrigBase name target).map .there

def Ctx.refineVar {pol : BoundaryPolicy} {carrier : RTy tsPrimSig} :
    ∀ {Γ}, Ctx pol Γ → String → PredRef pol carrier → Ctx pol Γ
  | _, .nil, _, _ => .nil
  | _, .cons n (.val τ) rest, target, pr =>
      if n == target then
        if h : τ.erased.toRTy = carrier then
          .cons n (.val (τ.addRef (h.symm ▸ pr))) rest
        else
          .cons n (.val τ) rest
      else
        .cons n (.val τ) (rest.refineVar target pr)
  | _, .cons n (.narrowedSingle d t fs ob oref) rest, target, pr =>
      if n == target then
        if h : ob.toRTy = carrier then
          .cons n (.narrowedSingle d t fs ob (oref.addRef (h.symm ▸ pr))) rest
        else
          .cons n (.narrowedSingle d t fs ob oref) rest
      else
        .cons n (.narrowedSingle d t fs ob oref) (rest.refineVar target pr)
  | _, .cons n (.narrowedSub d vs ob oref) rest, target, pr =>
      if n == target then
        if h : ob.toRTy = carrier then
          .cons n (.narrowedSub d vs ob (oref.addRef (h.symm ▸ pr))) rest
        else
          .cons n (.narrowedSub d vs ob oref) rest
      else
        .cons n (.narrowedSub d vs ob oref) (rest.refineVar target pr)
  | _, .cons n (.narrowedStrLit lit ob oref) rest, target, pr =>
      if n == target then
        if h : ob.toRTy = carrier then
          .cons n (.narrowedStrLit lit ob (oref.addRef (h.symm ▸ pr))) rest
        else
          .cons n (.narrowedStrLit lit ob oref) rest
      else
        .cons n (.narrowedStrLit lit ob oref) (rest.refineVar target pr)
  | _, .cons n (.narrowedStrEnum ls ob oref) rest, target, pr =>
      if n == target then
        if h : ob.toRTy = carrier then
          .cons n (.narrowedStrEnum ls ob (oref.addRef (h.symm ▸ pr))) rest
        else
          .cons n (.narrowedStrEnum ls ob oref) rest
      else
        .cons n (.narrowedStrEnum ls ob oref) (rest.refineVar target pr)
  | _, .cons n e rest, target, pr =>
      .cons n e (rest.refineVar target pr)

def Ctx.contains {pol : BoundaryPolicy} {Γ} (ctx : Ctx pol Γ) (name : String) : Bool :=
  (ctx.lookup name).isSome

def checkFreshBind {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ) (name : String) (sp : Span) : ElabM Unit := do
  checkValidIdent env.fp name sp
  if ctx.contains name || env.isBoundDecl name then
    elabFail env.fp "E_SHADOWING" s!"Identifier '{name}' shadows an existing binding, brand, opaque, or secret in scope." sp

def pushRefParamsForward {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ) (sp : Span) :
    (ps : List (String × RefDataTy (projectPol brands))) →
    ElabM (Ctx (projectPol brands) ((ps.map (fun p => p.2.erased)).map DataTy.toRTy ++ Γ))
  | [] => pure ctx
  | (pName, pRef) :: ps => do
      let inner ← pushRefParamsForward env ctx sp ps
      checkFreshBind env inner pName sp
      pure (.cons pName (.val pRef) inner)

/-! ## 2. Context Renamings, `LetChain`, Currying (`mkLams`) & `ArgTerms` -/

def termLetIn {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} {a b : RTy tsPrimSig}
    (rhs : Term tsPrimSig pol m Γ a) (body : Term tsPrimSig pol m (a :: Γ) b) :
    Term tsPrimSig pol m Γ b :=
  .app (.lam body) rhs

def memWeakenLeft {τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ Γ → Mem (sig := tsPrimSig) τ (ps ++ Γ)
  | [],      _, x => x
  | _ :: ps, _, x => .there (memWeakenLeft ps x)

theorem lookup_memWeakenLeft {τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)}
      (x : Mem (sig := tsPrimSig) τ Γ)
      (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ),
      lookup (memWeakenLeft ps x) (appendEnv γ δ) = lookup x δ
  | [],      _, _, (),     _ => rfl
  | _ :: ps, _, x, (_, γ), δ => lookup_memWeakenLeft ps x γ δ

def weakenLeftTerm {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (e : Term tsPrimSig pol m Γ τ) : Term tsPrimSig pol m (ps ++ Γ) τ :=
  e.rename (fun x => memWeakenLeft ps x)

theorem denote_weakenLeftTerm {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (e : Term tsPrimSig pol m Γ τ)
    (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ) :
    denote (ρ := fun _ => Unit) (weakenLeftTerm ps e) (appendEnv γ δ) =
      denote (ρ := fun _ => Unit) e δ :=
  denote_rename (fun x => memWeakenLeft ps x) e δ (appendEnv γ δ)
    (fun x => lookup_memWeakenLeft ps x γ δ)

def memMoveHeadPast {p τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ (p :: (ps ++ Γ)) → Mem (sig := tsPrimSig) τ (ps ++ (p :: Γ))
  | [],      _, m                  => m
  | _ :: ps, _, .here              => .there (memMoveHeadPast ps .here)
  | _ :: _,  _, .there .here       => .here
  | _ :: ps, _, .there (.there x)  => .there (memMoveHeadPast ps (.there x))

theorem lookup_memMoveHeadPast {p : RTy tsPrimSig} (v : SemTy (fun _ => Unit) p) :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
      (x : Mem (sig := tsPrimSig) τ (p :: (ps ++ Γ)))
      (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ),
      lookup (memMoveHeadPast ps x) (appendEnv γ (v, δ)) = lookup x (v, appendEnv γ δ)
  | [],      _, _, _,               (),       _ => rfl
  | _ :: ps, _, _, .here,           (_, γ'),  δ => lookup_memMoveHeadPast v ps .here γ' δ
  | _ :: _,  _, _, .there .here,    (_, _),   _ => rfl
  | _ :: ps, _, _, .there (.there x), (_, γ'), δ => lookup_memMoveHeadPast v ps (.there x) γ' δ

def mkLams {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} {ret : RTy tsPrimSig} :
    (ps : List DataTy) → Term tsPrimSig pol m (ps.map DataTy.toRTy ++ Γ) ret →
    Term tsPrimSig pol m Γ (paramsToRTy ps ret)
  | [],      body => body
  | _ :: ps, body =>
      .lam (mkLams ps (body.rename (fun x => memMoveHeadPast (ps.map DataTy.toRTy) x)))

private theorem evalAppEnv_cast_cons {a b : RTy tsPrimSig} {ps : List (RTy tsPrimSig)}
    {ret : RTy tsPrimSig}
    (hb : b = arrs ps ret) (f : SemTy (fun _ => Unit) (.arr a b))
    (v : SemTy (fun _ => Unit) a) (γ' : SemEnv (fun _ => Unit) ps)
    (hFull : .arr a b = arrs (a :: ps) ret) :
    evalAppEnv (ps := a :: ps) (hFull ▸ f) (v, γ') = evalAppEnv (hb ▸ f v) γ' := by
  cases hb; rfl

theorem evalAppEnv_denote_mkLams {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy tsPrimSig)} {ret : RTy tsPrimSig} :
    ∀ (ps : List DataTy)
      (body : Term tsPrimSig pol m (ps.map DataTy.toRTy ++ Γ) ret)
      (γ : SemEnv (fun _ => Unit) (ps.map DataTy.toRTy))
      (δ : SemEnv (fun _ => Unit) Γ),
      evalAppEnv (paramsToRTy_eq_arrs ps ret ▸ denote (ρ := fun _ => Unit) (mkLams ps body) δ) γ =
        denote (ρ := fun _ => Unit) body (appendEnv γ δ)
  | [], _, (), _ => rfl
  | p :: ps, body, (v, γ'), δ =>
      (evalAppEnv_cast_cons (paramsToRTy_eq_arrs ps ret)
          (denote (ρ := fun _ => Unit) (mkLams (p :: ps) body) δ) v γ'
          (paramsToRTy_eq_arrs (p :: ps) ret)).trans <|
      (evalAppEnv_denote_mkLams ps
          (body.rename (fun x => memMoveHeadPast (ps.map DataTy.toRTy) x)) γ' (v, δ)).trans <|
      denote_rename (fun x => memMoveHeadPast (ps.map DataTy.toRTy) x) body
        (v, appendEnv γ' δ) (appendEnv γ' (v, δ))
        (fun x => lookup_memMoveHeadPast v (ps.map DataTy.toRTy) x γ' δ)

def memMoveToHead {a τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ (ps ++ (a :: Γ)) → Mem (sig := tsPrimSig) τ (a :: (ps ++ Γ))
  | [],      _, m        => m
  | _ :: _,  _, .here    => .there .here
  | _ :: ps, _, .there x =>
      match memMoveToHead ps x with
      | .here    => .here
      | .there y => .there (.there y)

theorem lookup_memMoveToHead {a : RTy tsPrimSig} (va : SemTy (fun _ => Unit) a) :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
      (x : Mem (sig := tsPrimSig) τ (ps ++ (a :: Γ)))
      (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ),
      lookup (memMoveToHead ps x) (va, appendEnv γ δ) = lookup x (appendEnv γ (va, δ))
  | [],      _, _, _,        (),      _ => rfl
  | _ :: _,  _, _, .here,    (_, _),  _ => rfl
  | _ :: ps, _, _, .there x, (_, γ'), δ => by
      have ih := lookup_memMoveToHead va ps x γ' δ
      simp only [memMoveToHead, appendEnv]
      cases hm : memMoveToHead ps x with
      | here    => rw [hm] at ih; exact ih
      | there y => rw [hm] at ih; exact ih

inductive LetChain (pol : BoundaryPolicy) (m : Mod) :
    List (RTy tsPrimSig) → List (RTy tsPrimSig) → Type where
  | nil  {Γ} : LetChain pol m Γ Γ
  | bind {Γ₁ Γ₂ a} (prev : LetChain pol m Γ₁ Γ₂) (rhs : Term tsPrimSig pol m Γ₂ a) :
      LetChain pol m Γ₁ (a :: Γ₂)

def LetChain.evalEnv {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ₁ Γ₂}, LetChain pol m Γ₁ Γ₂ → SemEnv (fun _ => Unit) Γ₁ → SemEnv (fun _ => Unit) Γ₂
  | _, _, .nil,           env => env
  | _, _, .bind prev rhs, env =>
      let env' := prev.evalEnv env
      (denote (ρ := fun _ => Unit) rhs env', env')

def LetChain.closeUnder {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) :
    ∀ {Γ₁ Γ₂ τ}, LetChain pol m Γ₁ Γ₂ →
      Term tsPrimSig pol m (ps ++ Γ₂) τ →
      Term tsPrimSig pol m (ps ++ Γ₁) τ
  | _, _, _, .nil,           t => t
  | _, _, _, .bind prev rhs, t =>
      prev.closeUnder ps
        (termLetIn (weakenLeftTerm ps rhs) (t.rename (fun x => memMoveToHead ps x)))

theorem LetChain.denote_closeUnder {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) :
    ∀ {Γ₁ Γ₂ τ} (lc : LetChain pol m Γ₁ Γ₂)
      (t : Term tsPrimSig pol m (ps ++ Γ₂) τ)
      (γ : SemEnv (fun _ => Unit) ps)
      (δ : SemEnv (fun _ => Unit) Γ₁),
      denote (ρ := fun _ => Unit) (lc.closeUnder ps t) (appendEnv γ δ) =
        denote (ρ := fun _ => Unit) t (appendEnv γ (lc.evalEnv δ))
  | _, _, _, .nil,           t, γ, δ => by simp [LetChain.closeUnder, LetChain.evalEnv]
  | _, _, _, .bind prev rhs, t, γ, δ => by
      dsimp [LetChain.closeUnder, LetChain.evalEnv]
      rw [prev.denote_closeUnder ps _ γ δ]
      dsimp [termLetIn, denote]
      rw [denote_weakenLeftTerm ps rhs γ (prev.evalEnv δ)]
      exact denote_rename (fun x => memMoveToHead ps x) t
        (appendEnv γ (denote (ρ := fun _ => Unit) rhs (prev.evalEnv δ), prev.evalEnv δ))
        (denote (ρ := fun _ => Unit) rhs (prev.evalEnv δ), appendEnv γ (prev.evalEnv δ))
        (fun x => lookup_memMoveToHead (denote (ρ := fun _ => Unit) rhs (prev.evalEnv δ)) ps x γ (prev.evalEnv δ))

private def memDropRight? {τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {imp : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ (ps ++ imp) → Option (Mem (sig := tsPrimSig) τ ps)
  | [],      _, _        => none
  | _ :: _,  _, .here    => some .here
  | _ :: ps, _, .there x => (memDropRight? ps x).map .there

private theorem lookup_memDropRight? {τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)}
      (x : Mem (sig := tsPrimSig) τ (ps ++ Γ)) (y : Mem (sig := tsPrimSig) τ ps),
      memDropRight? ps x = some y →
      ∀ (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ),
        lookup y γ = lookup x (appendEnv γ δ)
  | [],      _, _,        _, h, _,       _ => by simp [memDropRight?] at h
  | _ :: _,  _, .here,    _, h, (_, _),  _ => by simp [memDropRight?] at h; subst h; rfl
  | _ :: ps, _, .there x, _, h, (_, γ'), δ => by
      simp only [memDropRight?] at h
      cases hRec : memDropRight? ps x with
      | none => simp [hRec] at h
      | some y' =>
          simp only [hRec, Option.map_some, Option.some.injEq] at h
          subst h
          exact lookup_memDropRight? ps x y' hRec γ' δ

private def dropRightTerm? {pol : BoundaryPolicy} {m : Mod} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig},
      Term tsPrimSig pol m (ps ++ Γ) τ → Option (Term tsPrimSig pol m ps τ)
  | _,  _, _, .litInt n         => some (.litInt n)
  | _,  _, _, .litBool b        => some (.litBool b)
  | _,  _, _, .lit c            => some (.lit c)
  | ps, _, _, .prim1 op e       => (dropRightTerm? ps e).map (.prim1 op)
  | ps, _, _, .prim2 op e₁ e₂   =>
      match dropRightTerm? ps e₁, dropRightTerm? ps e₂ with
      | some e₁', some e₂' => some (.prim2 op e₁' e₂')
      | _, _ => none
  | _,  _, _, .pred1 op _       => Empty.elim op
  | ps, _, _, .pred2 op e₁ e₂   =>
      match dropRightTerm? ps e₁, dropRightTerm? ps e₂ with
      | some e₁', some e₂' => some (.pred2 op e₁' e₂')
      | _, _ => none
  | ps, _, _, .addInt e₁ e₂     =>
      match dropRightTerm? ps e₁, dropRightTerm? ps e₂ with
      | some e₁', some e₂' => some (.addInt e₁' e₂')
      | _, _ => none
  | ps, _, _, .eqInt e₁ e₂      =>
      match dropRightTerm? ps e₁, dropRightTerm? ps e₂ with
      | some e₁', some e₂' => some (.eqInt e₁' e₂')
      | _, _ => none
  | ps, _, _, .ltInt e₁ e₂      =>
      match dropRightTerm? ps e₁, dropRightTerm? ps e₂ with
      | some e₁', some e₂' => some (.ltInt e₁' e₂')
      | _, _ => none
  | ps, _, _, .var x            => (memDropRight? ps x).map .var
  | ps, _, _, .pair e₁ e₂       =>
      match dropRightTerm? ps e₁, dropRightTerm? ps e₂ with
      | some e₁', some e₂' => some (.pair e₁' e₂')
      | _, _ => none
  | ps, _, _, .fst e            => (dropRightTerm? ps e).map .fst
  | ps, _, _, .snd e            => (dropRightTerm? ps e).map .snd
  | ps, _, _, .inl e            => (dropRightTerm? ps e).map .inl
  | ps, _, _, .inr e            => (dropRightTerm? ps e).map .inr
  | ps, _, _, .caseSum e l r    =>
      match dropRightTerm? ps e, dropRightTerm? (_ :: ps) l, dropRightTerm? (_ :: ps) r with
      | some e', some l', some r' => some (.caseSum e' l' r')
      | _, _, _ => none
  | _,  _, _, .nil              => some .nil
  | ps, _, _, .cons hd tl       =>
      match dropRightTerm? ps hd, dropRightTerm? ps tl with
      | some hd', some tl' => some (.cons hd' tl')
      | _, _ => none
  | ps, _, _, .foldr f z xs     =>
      match dropRightTerm? ps f, dropRightTerm? ps z, dropRightTerm? ps xs with
      | some f', some z', some xs' => some (.foldr f' z' xs')
      | _, _, _ => none
  | ps, _, _, .lam body         => (dropRightTerm? (_ :: ps) body).map .lam
  | ps, _, _, .app f a          =>
      match dropRightTerm? ps f, dropRightTerm? ps a with
      | some f', some a' => some (.app f' a')
      | _, _ => none
  | ps, _, _, .ite c t f        =>
      match dropRightTerm? ps c, dropRightTerm? ps t, dropRightTerm? ps f with
      | some c', some t', some f' => some (.ite c' t' f')
      | _, _, _ => none
  | ps, _, _, .wrap tag h e     => (dropRightTerm? ps e).map (.wrap tag h)
  | ps, _, _, .trySeal tag h p e => (dropRightTerm? ps e).map (.trySeal tag h p)
  | ps, _, _, .unwrap tag h e   => (dropRightTerm? ps e).map (.unwrap tag h)

private theorem denote_dropRightTerm? {pol : BoundaryPolicy} {m : Mod} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
      (t : Term tsPrimSig pol m (ps ++ Γ) τ) (t0 : Term tsPrimSig pol m ps τ),
      dropRightTerm? ps t = some t0 →
      ∀ (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ),
        denote (ρ := fun _ => Unit) t0 γ = denote (ρ := fun _ => Unit) t (appendEnv γ δ)
  | _, _, _, .litInt _, _, h, _, _ => by simp only [dropRightTerm?, Option.some.injEq] at h; subst h; rfl
  | _, _, _, .litBool _, _, h, _, _ => by simp only [dropRightTerm?, Option.some.injEq] at h; subst h; rfl
  | _, _, _, .lit _, _, h, _, _ => by simp only [dropRightTerm?, Option.some.injEq] at h; subst h; rfl
  | ps, _, _, .prim1 op e, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases he : dropRightTerm? ps e with
      | none => simp [he] at h
      | some e' =>
          simp only [he, Option.map_some, Option.some.injEq] at h; subst h
          exact congrArg _ (denote_dropRightTerm? ps e e' he γ δ)
  | ps, _, _, .prim2 op e₁ e₂, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps e₁ <;> cases h₂ : dropRightTerm? ps e₂ <;> simp [h₁, h₂] at h
      subst h
      simp [denote, denote_dropRightTerm? ps e₁ _ h₁ γ δ, denote_dropRightTerm? ps e₂ _ h₂ γ δ]
  | _, _, _, .pred1 op _, _, _, _, _ => Empty.elim op
  | ps, _, _, .pred2 op e₁ e₂, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps e₁ <;> cases h₂ : dropRightTerm? ps e₂ <;> simp [h₁, h₂] at h
      subst h
      simp [denote, denote_dropRightTerm? ps e₁ _ h₁ γ δ, denote_dropRightTerm? ps e₂ _ h₂ γ δ]
  | ps, _, _, .addInt e₁ e₂, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps e₁ <;> cases h₂ : dropRightTerm? ps e₂ <;> simp [h₁, h₂] at h
      subst h
      simp [denote, denote_dropRightTerm? ps e₁ _ h₁ γ δ, denote_dropRightTerm? ps e₂ _ h₂ γ δ]
  | ps, _, _, .eqInt e₁ e₂, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps e₁ <;> cases h₂ : dropRightTerm? ps e₂ <;> simp [h₁, h₂] at h
      subst h
      simp [denote, denote_dropRightTerm? ps e₁ _ h₁ γ δ, denote_dropRightTerm? ps e₂ _ h₂ γ δ]
  | ps, _, _, .ltInt e₁ e₂, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps e₁ <;> cases h₂ : dropRightTerm? ps e₂ <;> simp [h₁, h₂] at h
      subst h
      simp [denote, denote_dropRightTerm? ps e₁ _ h₁ γ δ, denote_dropRightTerm? ps e₂ _ h₂ γ δ]
  | ps, _, _, .var x, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases hx : memDropRight? ps x with
      | none => simp [hx] at h
      | some y =>
          simp only [hx, Option.map_some, Option.some.injEq] at h; subst h
          exact lookup_memDropRight? ps x y hx γ δ
  | ps, _, _, .pair e₁ e₂, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps e₁ <;> cases h₂ : dropRightTerm? ps e₂ <;> simp [h₁, h₂] at h
      subst h
      exact Prod.ext (denote_dropRightTerm? ps e₁ _ h₁ γ δ) (denote_dropRightTerm? ps e₂ _ h₂ γ δ)
  | ps, _, _, .fst e, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases he : dropRightTerm? ps e with
      | none => simp [he] at h
      | some e' =>
          simp only [he, Option.map_some, Option.some.injEq] at h; subst h
          exact congrArg Prod.fst (denote_dropRightTerm? ps e e' he γ δ)
  | ps, _, _, .snd e, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases he : dropRightTerm? ps e with
      | none => simp [he] at h
      | some e' =>
          simp only [he, Option.map_some, Option.some.injEq] at h; subst h
          exact congrArg Prod.snd (denote_dropRightTerm? ps e e' he γ δ)
  | ps, _, _, .inl e, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases he : dropRightTerm? ps e with
      | none => simp [he] at h
      | some e' =>
          simp only [he, Option.map_some, Option.some.injEq] at h; subst h
          exact congrArg Sum.inl (denote_dropRightTerm? ps e e' he γ δ)
  | ps, _, _, .inr e, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases he : dropRightTerm? ps e with
      | none => simp [he] at h
      | some e' =>
          simp only [he, Option.map_some, Option.some.injEq] at h; subst h
          exact congrArg Sum.inr (denote_dropRightTerm? ps e e' he γ δ)
  | ps, _, _, .caseSum e l r, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases he : dropRightTerm? ps e <;> cases hl : dropRightTerm? (_ :: ps) l <;>
        cases hr : dropRightTerm? (_ :: ps) r <;> simp [he, hl, hr] at h
      subst h
      dsimp [denote]
      rw [denote_dropRightTerm? ps e _ he γ δ]
      cases denote (ρ := fun _ => Unit) e (appendEnv γ δ) with
      | inl a => exact denote_dropRightTerm? (_ :: ps) l _ hl (a, γ) δ
      | inr b => exact denote_dropRightTerm? (_ :: ps) r _ hr (b, γ) δ
  | _, _, _, .nil, _, h, _, _ => by simp only [dropRightTerm?, Option.some.injEq] at h; subst h; rfl
  | ps, _, _, .cons hd tl, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps hd <;> cases h₂ : dropRightTerm? ps tl <;> simp [h₁, h₂] at h
      subst h
      simp [denote, denote_dropRightTerm? ps hd _ h₁ γ δ, denote_dropRightTerm? ps tl _ h₂ γ δ]
  | ps, _, _, .foldr f z xs, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps f <;> cases h₂ : dropRightTerm? ps z <;>
        cases h₃ : dropRightTerm? ps xs <;> simp [h₁, h₂, h₃] at h
      subst h
      simp [denote, denote_dropRightTerm? ps f _ h₁ γ δ, denote_dropRightTerm? ps z _ h₂ γ δ,
        denote_dropRightTerm? ps xs _ h₃ γ δ]
  | ps, _, _, .lam body, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases hb : dropRightTerm? (_ :: ps) body with
      | none => simp [hb] at h
      | some b' =>
          simp only [hb, Option.map_some, Option.some.injEq] at h; subst h
          exact funext fun x => denote_dropRightTerm? (_ :: ps) body b' hb (x, γ) δ
  | ps, _, _, .app f a, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps f <;> cases h₂ : dropRightTerm? ps a <;> simp [h₁, h₂] at h
      subst h
      dsimp [denote]
      rw [denote_dropRightTerm? ps f _ h₁ γ δ, denote_dropRightTerm? ps a _ h₂ γ δ]
  | ps, _, _, .ite c t f, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases h₁ : dropRightTerm? ps c <;> cases h₂ : dropRightTerm? ps t <;>
        cases h₃ : dropRightTerm? ps f <;> simp [h₁, h₂, h₃] at h
      subst h
      dsimp [denote]
      rw [denote_dropRightTerm? ps c _ h₁ γ δ, denote_dropRightTerm? ps t _ h₂ γ δ,
        denote_dropRightTerm? ps f _ h₃ γ δ]
  | ps, _, _, .wrap _ _ e, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases he : dropRightTerm? ps e with
      | none => simp [he] at h
      | some e' =>
          simp only [he, Option.map_some, Option.some.injEq] at h; subst h
          exact denote_dropRightTerm? ps e e' he γ δ
  | ps, _, _, .trySeal _ _ _ e, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases he : dropRightTerm? ps e with
      | none => simp [he] at h
      | some e' =>
          simp only [he, Option.map_some, Option.some.injEq] at h; subst h
          dsimp [denote]
          rw [denote_dropRightTerm? ps e e' he γ δ]
  | ps, _, _, .unwrap _ _ e, _, h, γ, δ => by
      simp only [dropRightTerm?] at h
      cases he : dropRightTerm? ps e with
      | none => simp [he] at h
      | some e' =>
          simp only [he, Option.map_some, Option.some.injEq] at h; subst h
          exact denote_dropRightTerm? ps e e' he γ δ

def LetChain.closeSmart {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) {Γ₁ Γ₂ τ}
    (lc : LetChain pol m Γ₁ Γ₂) (t : Term tsPrimSig pol m (ps ++ Γ₂) τ) :
    Term tsPrimSig pol m (ps ++ Γ₁) τ :=
  match dropRightTerm? ps t with
  | some t0 => t0.weakenRight Γ₁
  | none    => lc.closeUnder ps t

theorem LetChain.denote_closeSmart {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) {Γ₁ Γ₂ τ}
    (lc : LetChain pol m Γ₁ Γ₂) (t : Term tsPrimSig pol m (ps ++ Γ₂) τ)
    (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ₁) :
    denote (ρ := fun _ => Unit) (lc.closeSmart ps t) (appendEnv γ δ) =
      denote (ρ := fun _ => Unit) t (appendEnv γ (lc.evalEnv δ)) := by
  dsimp [LetChain.closeSmart]
  cases h : dropRightTerm? ps t with
  | none => exact lc.denote_closeUnder ps t γ δ
  | some t0 =>
      rw [denote_weakenRight t0 γ δ]
      exact denote_dropRightTerm? ps t t0 h γ (lc.evalEnv δ)

theorem map_append_singleton_append {α β : Type} (f : α → β) (xs : List α) (a : α) (ys : List β) :
    (xs ++ [a]).map f ++ ys = xs.map f ++ (f a :: ys) := by
  simp [List.map_append]

structure ContractInScope (pol : BoundaryPolicy) where
  calleeMod     : Mod
  calleeDepIdx? : Option Nat
  calleeName    : String
  calleeImpTys  : List (RTy tsPrimSig)
  sig           : FnSig
  hasReq        : Bool
  calleeReq     : Term tsPrimSig pol calleeMod (sig.params.map DataTy.toRTy ++ calleeImpTys) .bool

structure OblCtx (pol : BoundaryPolicy) (m : Mod)
    (impTys Γ_mod : List (RTy tsPrimSig)) where
  fnName        : String
  paramNames    : List String
  paramTys      : List DataTy
  paramRefs     : RefParams pol paramTys
  lc            : LetChain pol m impTys Γ_mod
  contractScope : List (String × ContractInScope pol)
  emitCalls     : Bool := true

inductive ArgTerms (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig)) :
    List DataTy → Type where
  | nil  : ArgTerms pol m Γ []
  | cons {p : DataTy} {ps : List DataTy}
      (hd : Term tsPrimSig pol m Γ p.toRTy) (tl : ArgTerms pol m Γ ps) :
      ArgTerms pol m Γ (p :: ps)

def applyArgTerms {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} {ret : DataTy} :
    {ps : List DataTy} → Term tsPrimSig pol m Γ (paramsToRTy ps ret.toRTy) →
    ArgTerms pol m Γ ps → Term tsPrimSig pol m Γ ret.toRTy
  | [],     fnT, .nil       => fnT
  | _ :: _, fnT, .cons a as => applyArgTerms (.app fnT a) as

def closeArgTerms {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod : List (RTy tsPrimSig)} (lc : LetChain pol m impTys Γ_mod)
    (extra : List (RTy tsPrimSig)) :
    {ps : List DataTy} → ArgTerms pol m (extra ++ Γ_mod) ps → ArgTerms pol m (extra ++ impTys) ps
  | [],     .nil       => .nil
  | _ :: _, .cons a as => .cons (lc.closeSmart extra a) (closeArgTerms lc extra as)

def argTermsToTuple {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    {ps : List DataTy} → ArgTerms pol m Γ ps → Term tsPrimSig pol m Γ (paramsTupleRTy ps)
  | [],     .nil       => .lit .unit
  | _ :: _, .cons a as => .pair a (argTermsToTuple as)

def buildParamVarArgs {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (ps : List DataTy) → ArgTerms pol m (ps.map DataTy.toRTy ++ Γ) ps
  | []      => .nil
  | _ :: ps =>
      .cons (.var .here) (liftArgTerms (buildParamVarArgs ps))
where
  liftArgTerms {a : RTy tsPrimSig} {Δ : List (RTy tsPrimSig)} :
      {qs : List DataTy} → ArgTerms pol m Δ qs → ArgTerms pol m (a :: Δ) qs
    | [],     .nil       => .nil
    | _ :: _, .cons h tl => .cons (h.rename Mem.there) (liftArgTerms tl)

/-! ## 3. Indexed `RefTerm` & Single Audited `coerceRefTerm` Funnel (`subtyping_orthogonal`) -/

/-- True iff `tag` is a transparent `Brand` (`(owner, all)`). Strictly false for `Opaque` and `Secret`,
    even inside `Opaque`'s owner module (so owner must use explicit `.unwrap(v)`). -/
def isTransparentBrand (brands : List BrandMeta) (tag : Tag) : Bool :=
  match findBrandMeta brands tag with
  | some b => b.mode == .transparent
  | none   => false

theorem canElim_of_isTransparent (brands : List BrandMeta) (tag : Tag) (m : Mod)
    (h : isTransparentBrand brands tag = true) :
    (projectPol brands).canElim tag m = true := by
  dsimp [isTransparentBrand] at h
  dsimp [projectPol]
  cases hFind : findBrandMeta brands tag with
  | none => simp [hFind] at h
  | some b =>
      simp only [hFind] at h ⊢
      have hMode : b.mode = .transparent := beq_iff_eq.mp h
      simp [hMode]

/-- Refined term indexed by its full `RefDataTy pol` alongside all `CallObl` obligations
    accumulated while constructing it. Downstream elaborators CANNOT silently change a
    `RefTerm`'s refined type from `τ₁` to `τ₂` without going through `coerceRefTerm`. -/
structure RefTerm (pol : BoundaryPolicy) (m : Mod)
    (Γ : List (RTy tsPrimSig)) (impTys : List (RTy tsPrimSig))
    (τ : RefDataTy pol) where
  term : Term tsPrimSig pol m Γ τ.erased.toRTy
  obls : List (CallObl pol impTys) := []

/-- Strip outer transparent `Brand`s to expose underlying carrier (preserving inner `RefBaseTy`);
    stops at `Opaque` and `Secret` tags. -/
def unwrapTransparent {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    {b : BaseTy} → RefBaseTy (projectPol brands) b →
    Term tsPrimSig (projectPol brands) m Γ b.toRTy →
    (Σ b' : BaseTy, RefBaseTy (projectPol brands) b' × Term tsPrimSig (projectPol brands) m Γ b'.toRTy)
  | .brand tag _, .brand _ innerRef _, t =>
      if hTrans : isTransparentBrand brands tag = true then
        unwrapTransparent innerRef (.unwrap tag (canElim_of_isTransparent brands tag m hTrans) t)
      else ⟨_, .brand tag innerRef [], t⟩
  | b, rb, t => ⟨b, rb, t⟩

def injectStrEnumTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (target : String) : (lits : List String) → Option (Term tsPrimSig pol m Γ (strEnumToRTy lits))
  | [] => none
  | [s] => if s == target then some (.lit .unit) else none
  | s :: s₂ :: rest =>
      if s == target then some (.inl (.lit .unit))
      else (injectStrEnumTerm target (s₂ :: rest)).map .inr

def strEnumToStringTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (lits : List String) →
    Term tsPrimSig pol m Γ (strEnumToRTy lits) →
    Term tsPrimSig pol m Γ (.base .str)
  | [], _ => .lit (.str "")
  | [s], _ => .lit (.str s)
  | s :: s₂ :: rest, scrut =>
      .caseSum scrut (.lit (.str s)) (strEnumToStringTerm (s₂ :: rest) (.var .here))

def widenStrEnumTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (actualLits expectedLits : List String) →
    Term tsPrimSig pol m Γ (strEnumToRTy actualLits) →
    Option (Term tsPrimSig pol m Γ (strEnumToRTy expectedLits))
  | [], _, _ => none
  | [s], expLits, _ => injectStrEnumTerm s expLits
  | s :: s₂ :: rest, expLits, scrut => do
      let l ← injectStrEnumTerm (Γ := .base .unit :: Γ) s expLits
      let r ← widenStrEnumTerm (Γ := strEnumToRTy (s₂ :: rest) :: Γ) (s₂ :: rest) expLits (.var .here)
      some (.caseSum scrut l r)

private def emitPredListObls {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (octx : OblCtx pol m impTys Γ_mod)
    (pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (carrierTy : DataTy)
    (actualRefs expectedRefs : List (PredRef pol carrierTy.toRTy))
    (valTerm : Term tsPrimSig pol m (extra ++ impTys) carrierTy.toRTy)
    (sp : Span := {}) :
    List (CallObl pol impTys) :=
  if !octx.emitCalls then []
  else
    let knownIds := actualRefs.map (·.predId)
    expectedRefs.filterMap fun pr =>
      if knownIds.contains pr.predId then none
      else some {
        callerMod     := m
        fnName        := octx.fnName
        paramNames    := octx.paramNames
        paramTys      := octx.paramTys
        paramRefs     := octx.paramRefs
        gateΓ         := extra ++ impTys
        path          := pf
        calleeMod     := pr.predMod
        calleeDepIdx? := pr.predModIdx?
        calleeName    := pr.predName
        calleeParams  := [carrierTy]
        calleeImpTys  := pr.predImpTys
        argsTerm      := .pair valTerm (.lit .unit)
        calleeReq     := pr.predTerm
        kind          := "refinement"
        spanLine      := sp.line
        spanCol       := sp.col
      }

private def memSkipHead {a b : RTy tsPrimSig} {Γ : List (RTy tsPrimSig)} :
    ∀ {σ}, Mem (sig := tsPrimSig) σ (a :: Γ) → Mem (sig := tsPrimSig) σ (a :: b :: Γ)
  | _, .here    => .here
  | _, .there x => .there (.there x)

private def memSkip2 {a b c : RTy tsPrimSig} {Γ : List (RTy tsPrimSig)} :
    ∀ {σ}, Mem (sig := tsPrimSig) σ (a :: Γ) → Mem (sig := tsPrimSig) σ (a :: b :: c :: Γ)
  | _, .here    => .here
  | _, .there x => .there (.there (.there x))

private def memPushUnder {a b : RTy tsPrimSig} {Γ : List (RTy tsPrimSig)} :
    ∀ {σ}, Mem (sig := tsPrimSig) σ (a :: Γ) → Mem (sig := tsPrimSig) σ (b :: a :: Γ)
  | _, .here    => .there .here
  | _, .there x => .there (.there x)

private def memLiftListPred {a b c : RTy tsPrimSig} {Γ : List (RTy tsPrimSig)} :
    ∀ {σ}, Mem (sig := tsPrimSig) σ (a :: Γ) → Mem (sig := tsPrimSig) σ (b :: a :: c :: Γ)
  | _, .here    => .there .here
  | _, .there x => .there (.there (.there x))

private def liftPredRefToList {pol : BoundaryPolicy} {elemRTy : RTy tsPrimSig}
    (pr : PredRef pol elemRTy) : PredRef pol (.list elemRTy) :=
  let predInStep : Term tsPrimSig pol pr.predMod (.bool :: elemRTy :: (.list elemRTy :: pr.predImpTys)) .bool :=
    pr.predTerm.rename memLiftListPred
  let step : Term tsPrimSig pol pr.predMod (.list elemRTy :: pr.predImpTys)
      (.arr elemRTy (.arr .bool .bool)) :=
    .lam (.lam (.ite predInStep (.var .here) (.litBool false)))
  { pr with predTerm := .foldr step (.litBool true) (.var .here) }

private def liftPredRefToOpt {pol : BoundaryPolicy} {b : BaseTy}
    (pr : PredRef pol b.toRTy) : PredRef pol (optRTy true b.toRTy) :=
  let predInl : Term tsPrimSig pol pr.predMod (b.toRTy :: (optRTy true b.toRTy :: pr.predImpTys)) .bool :=
    pr.predTerm.rename memSkipHead
  { pr with predTerm := .caseSum (.var .here) predInl (.litBool true) }

private def liftPredRefToPairFst {pol : BoundaryPolicy} {a b : RTy tsPrimSig}
    (pr : PredRef pol a) : PredRef pol (.pair a b) :=
  let body : Term tsPrimSig pol pr.predMod (a :: (.pair a b :: pr.predImpTys)) .bool :=
    pr.predTerm.rename memSkipHead
  { pr with predTerm := termLetIn (.fst (.var .here)) body }

private def liftPredRefToPairSnd {pol : BoundaryPolicy} {a b : RTy tsPrimSig}
    (pr : PredRef pol b) : PredRef pol (.pair a b) :=
  let body : Term tsPrimSig pol pr.predMod (b :: (.pair a b :: pr.predImpTys)) .bool :=
    pr.predTerm.rename memSkipHead
  { pr with predTerm := termLetIn (.snd (.var .here)) body }

private def liftPredRefToSumInl {pol : BoundaryPolicy} {a b : RTy tsPrimSig}
    (pr : PredRef pol a) : PredRef pol (.sum a b) :=
  let body : Term tsPrimSig pol pr.predMod (a :: (.sum a b :: pr.predImpTys)) .bool :=
    pr.predTerm.rename memSkipHead
  { pr with predTerm := .caseSum (.var .here) body (.litBool true) }

private def liftPredRefToSumInr {pol : BoundaryPolicy} {a b : RTy tsPrimSig}
    (pr : PredRef pol b) : PredRef pol (.sum a b) :=
  let body : Term tsPrimSig pol pr.predMod (b :: (.sum a b :: pr.predImpTys)) .bool :=
    pr.predTerm.rename memSkipHead
  { pr with predTerm := .caseSum (.var .here) (.litBool true) body }

private def liftPredRefToBrand {pol : BoundaryPolicy} (tag : Tag) {car : BaseTy}
    (pr : PredRef pol car.toRTy) : Option (PredRef pol (.box tag car.toRTy)) :=
  if hElim : pol.canElim tag pr.predMod = true then
    let body : Term tsPrimSig pol pr.predMod (car.toRTy :: (.box tag car.toRTy :: pr.predImpTys)) .bool :=
      pr.predTerm.rename memSkipHead
    some { pr with predTerm := termLetIn (.unwrap tag hElim (.var .here)) body }
  else none

private def filterMissingPreds {pol : BoundaryPolicy} {c : RTy tsPrimSig}
    (actualRefs expectedRefs : List (PredRef pol c)) : List (PredRef pol c) :=
  let knownIds := actualRefs.map (·.predId)
  expectedRefs.filter fun pr => !knownIds.contains pr.predId

mutual
  private def collectMissingBasePreds {pol : BoundaryPolicy} :
      ∀ {b : BaseTy}, RefBaseTy pol b → RefBaseTy pol b → List (PredRef pol b.toRTy)
    | .str, .str r₁, .str r₂ => filterMissingPreds r₁ r₂
    | .big, .big r₁, .big r₂ => filterMissingPreds r₁ r₂
    | .bool, .bool r₁, .bool r₂ => filterMissingPreds r₁ r₂
    | .strEnum _, .strEnum _ r₁, .strEnum _ r₂ => filterMissingPreds r₁ r₂
    | .list opt elemB, .list _ eb₁ eo₁ r₁, .list _ eb₂ eo₂ r₂ =>
        let elemMissing : List (PredRef pol (BaseTy.list opt elemB).toRTy) :=
          (collectMissingOptPreds opt eb₁ eo₁ eb₂ eo₂).map liftPredRefToList
        elemMissing ++ filterMissingPreds r₁ r₂
    | .record fs, .record fs₁ r₁, .record fs₂ r₂ =>
        let inner : List (PredRef pol (BaseTy.record fs).toRTy) :=
          if fs₁.coversRefs fs₂ then [] else collectMissingFieldsPreds fs₁ fs₂
        inner ++ filterMissingPreds r₁ r₂
    | .union disc vs, .union _ vs₁ r₁, .union _ vs₂ r₂ =>
        let inner : List (PredRef pol (BaseTy.union disc vs).toRTy) :=
          if vs₁.coversRefs vs₂ then [] else collectMissingVariantsPreds vs₁ vs₂
        inner ++ filterMissingPreds r₁ r₂
    | .brand tag car, .brand _ i₁ r₁, .brand _ i₂ r₂ =>
        let inner : List (PredRef pol (BaseTy.brand tag car).toRTy) :=
          if i₁.coversRefs i₂ then []
          else (collectMissingBasePreds i₁ i₂).filterMap (liftPredRefToBrand tag)
        inner ++ filterMissingPreds r₁ r₂
  termination_by b _ _ => (sizeOf b, 0)

  private def collectMissingFieldsPreds {pol : BoundaryPolicy} :
      ∀ {fs : List (String × Bool × BaseTy)},
        RefFields pol fs → RefFields pol fs → List (PredRef pol (fieldsToRTy fs))
    | [], .nil, .nil => []
    | (_, opt, _) :: _, .cons _ _ hb₁ o₁ tl₁, .cons _ _ hb₂ o₂ tl₂ =>
        (collectMissingOptPreds opt hb₁ o₁ hb₂ o₂).map liftPredRefToPairFst ++
          (collectMissingFieldsPreds tl₁ tl₂).map liftPredRefToPairSnd
  termination_by fs _ _ => (sizeOf fs, 0)

  private def collectMissingVariantsPreds {pol : BoundaryPolicy} :
      ∀ {vs : List (String × List (String × Bool × BaseTy))},
        RefVariants pol vs → RefVariants pol vs → List (PredRef pol (variantsToRTy vs))
    | [], .nil, .nil => []
    | [(_, _)], .cons _ fs₁ .nil, .cons _ fs₂ .nil =>
        collectMissingFieldsPreds fs₁ fs₂
    | (_, _) :: _ :: _, .cons _ fs₁ r₁, .cons _ fs₂ r₂ =>
        (if fs₁.coversRefs fs₂ then [] else (collectMissingFieldsPreds fs₁ fs₂).map liftPredRefToSumInl) ++
          (if r₁.coversRefs r₂ then [] else (collectMissingVariantsPreds r₁ r₂).map liftPredRefToSumInr)
  termination_by vs _ _ => (sizeOf vs, 0)

  private def collectMissingOptPreds {pol : BoundaryPolicy} :
      ∀ (opt : Bool) {b : BaseTy},
        RefBaseTy pol b → List (PredRef pol (optRTy opt b.toRTy)) →
        RefBaseTy pol b → List (PredRef pol (optRTy opt b.toRTy)) →
        List (PredRef pol (optRTy opt b.toRTy))
    | false, _, rb₁, o₁, rb₂, o₂ =>
        (if rb₁.coversRefs rb₂ then [] else collectMissingBasePreds rb₁ rb₂) ++
          filterMissingPreds o₁ o₂
    | true, _, rb₁, o₁, rb₂, o₂ =>
        (if rb₁.coversRefs rb₂ then [] else (collectMissingBasePreds rb₁ rb₂).map liftPredRefToOpt) ++
          filterMissingPreds o₁ o₂
  termination_by _ b _ _ _ _ => (sizeOf b, 1)
end

mutual
  private def emitRefIntroBase {pol : BoundaryPolicy} {m : Mod}
      {impTys Γ_mod : List (RTy tsPrimSig)}
      (octx : OblCtx pol m impTys Γ_mod) (sp : Span := {}) :
      ∀ {extra : List (RTy tsPrimSig)}
        (_pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
        {b : BaseTy},
        RefBaseTy pol b → RefBaseTy pol b →
        Term tsPrimSig pol m (extra ++ impTys) b.toRTy →
        List (CallObl pol impTys)
    | _, pf, .str, .str r₁, .str r₂, t =>
        emitPredListObls octx pf (.plain .str) r₁ r₂ t sp
    | _, pf, .big, .big r₁, .big r₂, t =>
        emitPredListObls octx pf (.plain .big) r₁ r₂ t sp
    | _, pf, .bool, .bool r₁, .bool r₂, t =>
        emitPredListObls octx pf (.plain .bool) r₁ r₂ t sp
    | _, pf, .strEnum ls, .strEnum _ r₁, .strEnum _ r₂, t =>
        emitPredListObls octx pf (.plain (.strEnum ls)) r₁ r₂ t sp
    | _, pf, .list opt b, .list _ eb₁ eo₁ r₁, .list _ eb₂ eo₂ r₂, t =>
        let elemMissing := collectMissingOptPreds opt eb₁ eo₁ eb₂ eo₂
        let liftedElemRefs := elemMissing.map liftPredRefToList
        emitPredListObls octx pf (.plain (.list opt b)) [] liftedElemRefs t sp ++
          emitPredListObls octx pf (.plain (.list opt b)) r₁ r₂ t sp
    | _, pf, .record fs, .record fs₁ r₁, .record fs₂ r₂, t =>
        (if fs₁.coversRefs fs₂ then [] else emitRefIntroFields octx sp pf fs₁ fs₂ t) ++
          emitPredListObls octx pf (.plain (.record fs)) r₁ r₂ t sp
    | _, pf, .union disc vs, .union _ vs₁ r₁, .union _ vs₂ r₂, t =>
        (if vs₁.coversRefs vs₂ then [] else emitRefIntroVariants octx sp pf vs₁ vs₂ t) ++
          emitPredListObls octx pf (.plain (.union disc vs)) r₁ r₂ t sp
    | _, pf, .brand tag car, .brand _ i₁ r₁, .brand _ i₂ r₂, t =>
        let innerObs :=
          if i₁.coversRefs i₂ then []
          else if hElim : pol.canElim tag m = true then
            emitRefIntroBase octx sp pf i₁ i₂ (.unwrap tag hElim t)
          else []
        innerObs ++ emitPredListObls octx pf (.plain (.brand tag car)) r₁ r₂ t sp
  termination_by _ _ b _ _ _ => (sizeOf b, 0)

  private def emitRefIntroFields {pol : BoundaryPolicy} {m : Mod}
      {impTys Γ_mod : List (RTy tsPrimSig)}
      (octx : OblCtx pol m impTys Γ_mod) (sp : Span := {}) :
      ∀ {extra : List (RTy tsPrimSig)}
        (_pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
        {fs : List (String × Bool × BaseTy)},
        RefFields pol fs → RefFields pol fs →
        Term tsPrimSig pol m (extra ++ impTys) (fieldsToRTy fs) →
        List (CallObl pol impTys)
    | _, _, [], .nil, .nil, _ => []
    | _, pf, (_, opt, _) :: _, .cons _ _ hb₁ o₁ tl₁, .cons _ _ hb₂ o₂ tl₂, t =>
        let headObs :=
          emitRefIntroOpt octx sp pf opt hb₁ o₁ hb₂ o₂ (.fst t)
        let tailObs :=
          emitRefIntroFields octx sp pf tl₁ tl₂ (.snd t)
        headObs ++ tailObs
  termination_by _ _ fs _ _ _ => (sizeOf fs, 0)

  private def emitRefIntroVariants {pol : BoundaryPolicy} {m : Mod}
      {impTys Γ_mod : List (RTy tsPrimSig)}
      (octx : OblCtx pol m impTys Γ_mod) (sp : Span := {}) :
      ∀ {extra : List (RTy tsPrimSig)}
        (_pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
        {vs : List (String × List (String × Bool × BaseTy))},
        RefVariants pol vs → RefVariants pol vs →
        Term tsPrimSig pol m (extra ++ impTys) (variantsToRTy vs) →
        List (CallObl pol impTys)
    | _, _, [], .nil, .nil, _ => []
    | _, pf, [(_, _)], .cons _ fs₁ .nil, .cons _ fs₂ .nil, t =>
        emitRefIntroFields octx sp pf fs₁ fs₂ t
    | extra, pf, (_, _) :: _ :: _, .cons _ fs₁ r₁, .cons _ fs₂ r₂, t =>
        let obsL :=
          if fs₁.coversRefs fs₂ then []
          else emitRefIntroFields (extra := _ :: extra) octx sp (pf.append (.assumeInl t .nil))
            fs₁ fs₂ (.var .here)
        let obsR :=
          if r₁.coversRefs r₂ then []
          else emitRefIntroVariants (extra := _ :: extra) octx sp (pf.append (.assumeInr t .nil))
            r₁ r₂ (.var .here)
        obsL ++ obsR
  termination_by _ _ vs _ _ _ => (sizeOf vs, 0)

  private def emitRefIntroOpt {pol : BoundaryPolicy} {m : Mod}
      {impTys Γ_mod : List (RTy tsPrimSig)}
      (octx : OblCtx pol m impTys Γ_mod) (sp : Span := {}) :
      ∀ {extra : List (RTy tsPrimSig)}
        (_pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
        (opt : Bool) {b : BaseTy},
        RefBaseTy pol b → List (PredRef pol (optRTy opt b.toRTy)) →
        RefBaseTy pol b → List (PredRef pol (optRTy opt b.toRTy)) →
        Term tsPrimSig pol m (extra ++ impTys) (optRTy opt b.toRTy) →
        List (CallObl pol impTys)
    | _, pf, false, b, rb₁, o₁, rb₂, o₂, t =>
        (if rb₁.coversRefs rb₂ then [] else emitRefIntroBase octx sp pf rb₁ rb₂ t) ++
          emitPredListObls octx pf ⟨false, b⟩ o₁ o₂ t sp
    | extra, pf, true, b, rb₁, o₁, rb₂, o₂, t =>
        let innerObs :=
          if rb₁.coversRefs rb₂ then []
          else emitRefIntroBase (extra := b.toRTy :: extra) octx sp (pf.append (.assumeInl t .nil))
            rb₁ rb₂ (.var .here)
        innerObs ++ emitPredListObls octx pf ⟨true, b⟩ o₁ o₂ t sp
  termination_by _ _ _ b _ _ _ _ _ => (sizeOf b, 1)
end

private def emitRefIntroOf {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (octx : OblCtx pol m impTys Γ_mod)
    (pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    {d : DataTy} (r₁ r₂ : RefOf pol d)
    (t : Term tsPrimSig pol m (extra ++ Γ_mod) d.toRTy)
    (sp : Span := {}) :
    List (CallObl pol impTys) :=
  if r₁.coversRefs r₂ then []
  else emitRefIntroOpt octx sp pf d.opt r₁.base r₁.optRefs r₂.base r₂.optRefs (octx.lc.closeSmart extra t)

def lookupRefVariant {pol : BoundaryPolicy} (targetTag : String) :
    {vs : List (String × List (String × Bool × BaseTy))} → RefVariants pol vs →
    Option (Σ fs : List (String × Bool × BaseTy), RefFields pol fs)
  | [], .nil => none
  | (t, fs) :: _, .cons _ rfs rest =>
      if t == targetTag then some ⟨fs, rfs⟩
      else lookupRefVariant targetTag rest

def injectVariantTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (targetTag : String) :
    (vs : List (String × List (String × Bool × BaseTy))) →
    (targetFs : List (String × Bool × BaseTy)) →
    Term tsPrimSig pol m Γ (fieldsToRTy targetFs) →
    Option (Term tsPrimSig pol m Γ (variantsToRTy vs))
  | [], _, _ => none
  | [(t, fs)], targetFs, payload =>
      if t == targetTag then
        if h : fs = targetFs then some (h ▸ payload) else none
      else none
  | (t, fs) :: v :: rest, targetFs, payload =>
      if t == targetTag then
        if h : fs = targetFs then some (.inl (h ▸ payload)) else none
      else
        (injectVariantTerm targetTag (v :: rest) targetFs payload).map .inr

private structure ExtractedDiscPayload (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig))
    (origFs : List (String × Bool × BaseTy)) where
  tag         : String
  payloadFs   : List (String × Bool × BaseTy)
  payloadRfs  : RefFields pol payloadFs
  payloadTerm : Term tsPrimSig pol m Γ (fieldsToRTy payloadFs)
  hSizeLt     : sizeOf payloadFs < sizeOf origFs

private def extractSingletonDiscField {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (disc : String) :
    {fs : List (String × Bool × BaseTy)} → RefFields (projectPol brands) fs →
    Term tsPrimSig (projectPol brands) m Γ (fieldsToRTy fs) →
    Option (ExtractedDiscPayload (projectPol brands) m Γ fs)
  | [], .nil, _ => none
  | (k, opt, b) :: rest, .cons _ _ hb hOpt restRfs, recT =>
      if k == disc then
        match opt with
        | false =>
            match unwrapTransparent (brands := brands) (m := m) hb (.fst recT) with
            | ⟨.strEnum [tag], _, _⟩ =>
                some ⟨tag, rest, restRfs, .snd recT, by simp; omega⟩
            | _ => none
        | true => none
      else
        match extractSingletonDiscField disc restRfs (.snd recT) with
        | none => none
        | some ⟨tag, pfs, prfs, pTerm, hLt⟩ =>
            some ⟨tag, (k, opt, b) :: pfs, .cons k opt hb hOpt prfs, .pair (.fst recT) pTerm, by simp; omega⟩

private def replaceVariantRefFields {pol : BoundaryPolicy} (targetTag : String)
    {targetFs : List (String × Bool × BaseTy)} (targetRfs : RefFields pol targetFs) :
    ∀ {vs : List (String × List (String × Bool × BaseTy))},
      RefVariants pol vs → RefVariants pol vs
  | [], .nil => .nil
  | (t, fs) :: _, .cons _ rfs rest =>
      if t == targetTag then
        if h : targetFs = fs then .cons t (h ▸ targetRfs) rest
        else .cons t rfs rest
      else
        .cons t rfs (replaceVariantRefFields targetTag targetRfs rest)

mutual
  /-- Coerce `actual` to `expected` base type (stripping outer transparent `Brand`s, widening
      string-literal enums, widening record fields covariantly, and injecting standalone
      singleton-tagged records into discriminated unions), returning the coerced term AND
      the resulting `RefBaseTy` for `expected`. -/
  private def coerceRefBase {brands : List BrandMeta} {m : Mod} :
      {Γ : List (RTy tsPrimSig)} →
      {actual : BaseTy} → (actualRef : RefBaseTy (projectPol brands) actual) →
      {expected : BaseTy} → (expectedRef : RefBaseTy (projectPol brands) expected) →
      Term tsPrimSig (projectPol brands) m Γ actual.toRTy →
      Option (RefBaseTy (projectPol brands) expected × Term tsPrimSig (projectPol brands) m Γ expected.toRTy)
    | Γ, actual, actualRef, expected, expectedRef, t =>
        if h : actual = expected then some (h ▸ actualRef, h ▸ t)
        else match actual, actualRef, t with
          | .strEnum ls, _, t =>
              match expected with
              | .str        => some (RefBaseTy.plain .str, strEnumToStringTerm ls t)
              | .strEnum l₂ => (widenStrEnumTerm ls l₂ t).map fun t' => (RefBaseTy.plain (.strEnum l₂), t')
              | _           => none
          | .list opt₁ b₁, .list _ eb₁ _ _, t =>
              match expected, expectedRef with
              | .list opt₂ b₂, .list _ eb₂ _ _ =>
                  match opt₁, opt₂ with
                  | false, false =>
                      (coerceRefBase (Γ := b₁.toRTy :: Γ) eb₁ eb₂ (.var .here)).map fun (eb', elemT) =>
                        let elemInStep : Term tsPrimSig (projectPol brands) m (.list b₂.toRTy :: b₁.toRTy :: Γ) b₂.toRTy :=
                          elemT.rename memPushUnder
                        let step : Term tsPrimSig (projectPol brands) m Γ
                            (.arr b₁.toRTy (.arr (.list b₂.toRTy) (.list b₂.toRTy))) :=
                          .lam (.lam (.cons elemInStep (.var .here)))
                        (.list false eb' [] [], .foldr step .nil t)
                  | false, true =>
                      (coerceRefBase (Γ := b₁.toRTy :: Γ) eb₁ eb₂ (.var .here)).map fun (eb', elemT) =>
                        let elemInStep : Term tsPrimSig (projectPol brands) m
                            (.list (optRTy true b₂.toRTy) :: b₁.toRTy :: Γ) b₂.toRTy :=
                          elemT.rename memPushUnder
                        let step : Term tsPrimSig (projectPol brands) m Γ
                            (.arr b₁.toRTy (.arr (.list (optRTy true b₂.toRTy)) (.list (optRTy true b₂.toRTy)))) :=
                          .lam (.lam (.cons (.inl elemInStep) (.var .here)))
                        (.list true eb' [] [], .foldr step .nil t)
                  | true, true =>
                      (coerceRefBase (Γ := b₁.toRTy :: Γ) eb₁ eb₂ (.var .here)).map fun (eb', elemT) =>
                        let elemInCase : Term tsPrimSig (projectPol brands) m
                            (b₁.toRTy :: .list (optRTy true b₂.toRTy) :: optRTy true b₁.toRTy :: Γ) b₂.toRTy :=
                          elemT.rename memSkip2
                        let mappedElem : Term tsPrimSig (projectPol brands) m
                            (.list (optRTy true b₂.toRTy) :: optRTy true b₁.toRTy :: Γ) (optRTy true b₂.toRTy) :=
                          .caseSum (.var (.there .here)) (.inl elemInCase) (.inr (.var .here))
                        let step : Term tsPrimSig (projectPol brands) m Γ
                            (.arr (optRTy true b₁.toRTy) (.arr (.list (optRTy true b₂.toRTy)) (.list (optRTy true b₂.toRTy)))) :=
                          .lam (.lam (.cons mappedElem (.var .here)))
                        (.list true eb' [] [], .foldr step .nil t)
                  | true, false => none
              | _, _ => none
          | .record fs₁, .record rfs₁ _, t =>
              match expected, expectedRef with
              | .record _, .record rfs₂ _ =>
                  (coerceRefFields (Γ := fieldsToRTy fs₁ :: Γ) rfs₁ rfs₂ (.var .here)).map fun (rfs', bodyT) =>
                    (.record rfs' [], termLetIn t bodyT)
              | .union disc vs, .union _ rvs _ =>
                  match extractSingletonDiscField (brands := brands) (m := m) (Γ := fieldsToRTy fs₁ :: Γ) disc rfs₁ (.var .here) with
                  | none => none
                  | some ⟨tag, pfs, prfs, pTerm, hSzLt⟩ =>
                      match lookupRefVariant tag rvs with
                      | none => none
                      | some ⟨expFs, expRfs⟩ =>
                          have : sizeOf pfs < sizeOf (BaseTy.record fs₁) := by simp; omega
                          match coerceRefFields (Γ := fieldsToRTy fs₁ :: Γ) prfs expRfs pTerm with
                          | none => none
                          | some (coercedRfs, coercedPayloadT) =>
                              match injectVariantTerm tag vs expFs coercedPayloadT with
                              | none => none
                              | some injT =>
                                  let resRvs := replaceVariantRefFields tag coercedRfs rvs
                                  some (.union disc resRvs [], termLetIn t injT)
              | _, _ => none
          | .brand tag _, .brand _ innerRef _, t =>
              if hTrans : isTransparentBrand brands tag = true then
                coerceRefBase innerRef expectedRef (.unwrap tag (canElim_of_isTransparent brands tag m hTrans) t)
              else none
          | _, _, _ => none
  termination_by _ actual _ _ _ _ => (sizeOf actual, 0)

  private def coerceRefOpt {brands : List BrandMeta} {m : Mod}
      {Γ : List (RTy tsPrimSig)}
      (opt₁ : Bool) {b₁ : BaseTy} (rb₁ : RefBaseTy (projectPol brands) b₁)
      (o₁ : List (PredRef (projectPol brands) (optRTy opt₁ b₁.toRTy)))
      (opt₂ : Bool) {b₂ : BaseTy} (rb₂ : RefBaseTy (projectPol brands) b₂)
      (t : Term tsPrimSig (projectPol brands) m Γ (optRTy opt₁ b₁.toRTy)) :
      Option (RefBaseTy (projectPol brands) b₂ ×
              List (PredRef (projectPol brands) (optRTy opt₂ b₂.toRTy)) ×
              Term tsPrimSig (projectPol brands) m Γ (optRTy opt₂ b₂.toRTy)) :=
    match opt₁, opt₂ with
    | false, false =>
        if h : b₁ = b₂ then some (h ▸ rb₁, h ▸ o₁, h ▸ t)
        else (coerceRefBase rb₁ rb₂ t).map fun (rb', t') => (rb', [], t')
    | false, true =>
        (coerceRefBase rb₁ rb₂ t).map fun (rb', t') => (rb', [], .inl t')
    | true, true =>
        if h : b₁ = b₂ then some (h ▸ rb₁, h ▸ o₁, h ▸ t)
        else (coerceRefBase (Γ := b₁.toRTy :: Γ) rb₁ rb₂ (.var .here)).map fun (rb', bodyT) =>
          (rb', [], .caseSum t (.inl bodyT) (.inr (.var .here)))
    | true, false => none
  termination_by (sizeOf b₁, 1)

  private def coerceRefFields {brands : List BrandMeta} {m : Mod}
      {Γ : List (RTy tsPrimSig)} :
      {fs₁ : List (String × Bool × BaseTy)} → RefFields (projectPol brands) fs₁ →
      {fs₂ : List (String × Bool × BaseTy)} → RefFields (projectPol brands) fs₂ →
      Term tsPrimSig (projectPol brands) m Γ (fieldsToRTy fs₁) →
      Option (RefFields (projectPol brands) fs₂ × Term tsPrimSig (projectPol brands) m Γ (fieldsToRTy fs₂))
    | [], .nil, fs₂, rfs₂, _ =>
        match fs₂, rfs₂ with
        | [], .nil => some (.nil, .lit .unit)
        | _ :: _, .cons _ _ _ _ _ => none
    | (k₁, opt₁, b₁) :: _, .cons _ _ hb₁ o₁ tl₁, fs₂, rfs₂, t =>
        match fs₂, rfs₂ with
        | [], .nil => none
        | (k₂, opt₂, b₂) :: _, .cons _ _ hb₂ _ tl₂ =>
            if k₁ == k₂ then
              match coerceRefOpt opt₁ hb₁ o₁ opt₂ hb₂ (.fst t),
                    coerceRefFields tl₁ tl₂ (.snd t) with
              | some (hb', o', headT), some (tl', tailT) =>
                  some (.cons k₂ opt₂ hb' o' tl', .pair headT tailT)
              | _, _ => none
            else none
  termination_by fs₁ _ _ _ _ => (sizeOf fs₁, 2)
end

/-- Single audited `RefTerm` coercion funnel (`subtyping_orthogonal`):
    allows transparent `Brand` unwrapping, `strEnum` widening, record field widening,
    standalone tagged record → union variant injection, and `T → T | undefined` widening,
    preserving all existing `rt.obls` and emitting Refinement Intro `CallObl`s for every predicate
    required by `expected` that is not already guaranteed by `actual`. -/
def coerceRefTerm {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    {actual : RefDataTy (projectPol brands)}
    (rt : RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys actual)
    (expected : RefDataTy (projectPol brands))
    (sp : Span := {}) :
    Option (RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys expected) :=
  match actual, expected, rt with
  | ⟨⟨false, _⟩, ⟨arb, _⟩⟩, ⟨⟨false, _⟩, ⟨erb, eopt⟩⟩, ⟨t, obls⟩ =>
      (coerceRefBase arb erb t).map fun (rb', t') =>
        let newObs :=
          if rb'.coversRefs erb && eopt.isEmpty then []
          else emitRefIntroOpt octx sp pf false rb' [] erb eopt (octx.lc.closeSmart extra t')
        ⟨t', obls ++ newObs⟩
  | ⟨⟨false, _⟩, ⟨arb, _⟩⟩, ⟨⟨true, eb⟩, ⟨erb, eopt⟩⟩, ⟨t, obls⟩ =>
      (coerceRefBase arb erb t).map fun (rb', t') =>
        let baseObs :=
          if rb'.coversRefs erb then []
          else emitRefIntroBase octx sp pf rb' erb (octx.lc.closeSmart extra t')
        let optT : Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) (optRTy true eb.toRTy) := .inl t'
        let optObs :=
          emitPredListObls octx pf ⟨true, eb⟩ [] eopt (octx.lc.closeSmart extra optT) sp
        ⟨optT, obls ++ baseObs ++ optObs⟩
  | ⟨⟨true, ab⟩, ⟨arb, aopt⟩⟩, ⟨⟨true, eb⟩, ⟨erb, eopt⟩⟩, ⟨t, obls⟩ =>
      if h : ab = eb then
        let t' : Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) (optRTy true eb.toRTy) :=
          h ▸ t
        let arb' : RefBaseTy (projectPol brands) eb := h ▸ arb
        let aopt' : List (PredRef (projectPol brands) (optRTy true eb.toRTy)) := h ▸ aopt
        let newObs := emitRefIntroOf octx pf (d := ⟨true, eb⟩) ⟨arb', aopt'⟩ ⟨erb, eopt⟩ t' sp
        some ⟨t', obls ++ newObs⟩
      else
        (coerceRefBase (Γ := ab.toRTy :: (extra ++ Γ_mod)) arb erb (.var .here)).map fun (rb', bodyT) =>
          let optT : Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) (optRTy true eb.toRTy) :=
            .caseSum t (.inl bodyT) (.inr (.var .here))
          let newObs := emitRefIntroOf octx pf (d := ⟨true, eb⟩) ⟨rb', []⟩ ⟨erb, eopt⟩ optT sp
          ⟨optT, obls ++ newObs⟩
  | ⟨⟨true, _⟩, _⟩, ⟨⟨false, _⟩, _⟩, _ => none

/-- Monadic wrapper around `coerceRefTerm` raising `E_TYPE_MISMATCH` on incompatible shapes. -/
def coerceRefTermM {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (fp : String) (sp : Span)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    {actual : RefDataTy (projectPol brands)}
    (rt : RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys actual)
    (expected : RefDataTy (projectPol brands)) :
    ElabM (RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys expected) :=
  match coerceRefTerm octx pf rt expected sp with
  | some coerced => pure coerced
  | none =>
      elabFail fp "E_TYPE_MISMATCH"
        s!"Expected '{expected.erased.pretty}', got '{actual.erased.pretty}'." sp


end SoundTs
