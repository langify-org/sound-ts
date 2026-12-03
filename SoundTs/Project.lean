import Residual.Bridge.ModularBoundary
import SoundTs.Types
import SoundTs.RawAst

/-!
  SoundTs/Project.lean
  =====================
  Core project structures, universal ownership policy (`projectPol`, `projectPol_intro_owner`),
  brand predicate tables (`CompiledBrand`, `declBrandPs`, `UsesDeclPreds`, `NoIntroGates`),
  proof-carrying term smart constructors (`CTerm`), first-order context (`Ctx`), and total
  acyclic topological sorting for `ModuleDAG`.

  ZERO `partial def`, ZERO `sorry`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Brand Metadata, Policy & Ownership -/

structure BrandMeta where
  localName : String
  tag       : Tag
  owner     : Mod
  carrier   : BaseTy
  span      : Span
  deriving DecidableEq

def ownerOfFromMeta (brands : List BrandMeta) (tag : Tag) : Option Mod :=
  (brands.find? (fun b => b.tag == tag)).map (·.owner)

/-- Global project `BoundaryPolicy`:
    - `canIntro tag m = true` iff `ownerOf tag = some m` (owner-only introduction).
    - `canElim  tag m = true` always (Positive Seal: structural read allowed everywhere). -/
def projectPol (brands : List BrandMeta) : BoundaryPolicy where
  canIntro tag m := ownerOfFromMeta brands tag == some m
  canElim  _   _ := true

/-- Universal ownership theorem for every SoundTS project. -/
theorem projectPol_intro_owner (brands : List BrandMeta) :
    ∀ tag owner m', ownerOfFromMeta brands tag = some owner →
      (projectPol brands).canIntro tag m' = true → m' = owner := by
  intro tag owner m' hOwn hIntro
  dsimp [projectPol] at hIntro
  rw [hOwn] at hIntro
  exact (Option.some.inj (beq_iff_eq.mp hIntro)).symm

/-! ## 2. Brand Predicate Table, `NoIntroGates`, and `UsesDeclPreds` -/

/-- A closed predicate contains NO `wrap` or `trySeal` introduction gates.
    Automatically decidable via upstream `AllGates.decidable`. -/
@[reducible] def NoIntroGates {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (e : Term tsPrimSig pol m Γ τ) : Prop :=
  AllGates (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ _ => True) e

instance {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (e : Term tsPrimSig pol m Γ τ) : Decidable (NoIntroGates e) :=
  AllGates.decidable e

structure CompiledBrand (pol : BoundaryPolicy) where
  info   : BrandMeta
  pred   : Term tsPrimSig pol info.owner [info.carrier.toRTy] .bool
  hNoInt : NoIntroGates pred

abbrev BrandTable (pol : BoundaryPolicy) := List (CompiledBrand pol)

/-- Semantic invariant family defined directly from the compiled brand declaration table. -/
@[reducible] def declBrandPs {pol : BoundaryPolicy} (decls : BrandTable pol) :
    Tag → ∀ τ : RTy tsPrimSig, SemTy (fun _ => Unit) τ → Prop :=
  fun tag τ v =>
    match decls.find? (fun b => b.info.tag == tag) with
    | some d => ∃ h : τ = d.info.carrier.toRTy, denote (ρ := fun _ => Unit) d.pred (h ▸ v, ()) = true
    | none   => False

/-- Proof-carrying `trySeal` predicate discipline carried on every elaborated term. -/
@[reducible] def UsesDeclPreds {pol : BoundaryPolicy} (ownerOf : Tag → Option Mod)
    (decls : BrandTable pol) {m : Mod} {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (e : Term tsPrimSig pol m Γ τ) : Prop :=
  AllGates
    (fun _ _ _ => True)
    (fun {a} tag _ p =>
      ownerOf tag = some m →
      ∀ v, Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds ownerOf (declBrandPs decls))) a v v →
        denote (ρ := fun _ => Unit) p (v, ()) = true → declBrandPs decls tag a v)
    (fun _ _ _ => True)
    e

theorem NoIntroGates.toUsesDeclPreds {pol : BoundaryPolicy} {ownerOf : Tag → Option Mod}
    {decls : BrandTable pol} {m : Mod} {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    {e : Term tsPrimSig pol m Γ τ} (h : NoIntroGates e) :
    UsesDeclPreds ownerOf decls e :=
  AllGates.mono (fun _ _ _ hf => False.elim hf) (fun _ _ _ hf => False.elim hf)
    (fun _ _ _ _ => True.intro) e h

/-! ## 3. Proof-Carrying Term Smart Constructors (`CTerm`) -/

abbrev CTerm {pol : BoundaryPolicy} (ownerOf : Tag → Option Mod) (decls : BrandTable pol)
    (m : Mod) (Γ : List (RTy tsPrimSig)) (τ : RTy tsPrimSig) :=
  { e : Term tsPrimSig pol m Γ τ // UsesDeclPreds ownerOf decls e }

namespace CTerm

variable {pol : BoundaryPolicy} {ownerOf : Tag → Option Mod} {decls : BrandTable pol}
  {m : Mod} {Γ : List (RTy tsPrimSig)}

def lit {b : TsBase} (c : TsLit b) : CTerm ownerOf decls m Γ (.base b) :=
  ⟨.lit c, True.intro⟩

def litBool (b : Bool) : CTerm ownerOf decls m Γ .bool :=
  ⟨.litBool b, True.intro⟩

def var {τ} (x : Mem τ Γ) : CTerm ownerOf decls m Γ τ :=
  ⟨.var x, True.intro⟩

def prim1 {a b : TsBase} (op : TsOp1 a b) (e : CTerm ownerOf decls m Γ (.base a)) :
    CTerm ownerOf decls m Γ (.base b) :=
  ⟨.prim1 op e.1, e.2⟩

def prim2 {a b c : TsBase} (op : TsOp2 a b c)
    (e₁ : CTerm ownerOf decls m Γ (.base a)) (e₂ : CTerm ownerOf decls m Γ (.base b)) :
    CTerm ownerOf decls m Γ (.base c) :=
  ⟨.prim2 op e₁.1 e₂.1, ⟨e₁.2, e₂.2⟩⟩

def pred2 {a b : TsBase} (op : TsPred2 a b)
    (e₁ : CTerm ownerOf decls m Γ (.base a)) (e₂ : CTerm ownerOf decls m Γ (.base b)) :
    CTerm ownerOf decls m Γ .bool :=
  ⟨.pred2 op e₁.1 e₂.1, ⟨e₁.2, e₂.2⟩⟩

def pair {a b} (e₁ : CTerm ownerOf decls m Γ a) (e₂ : CTerm ownerOf decls m Γ b) :
    CTerm ownerOf decls m Γ (.pair a b) :=
  ⟨.pair e₁.1 e₂.1, ⟨e₁.2, e₂.2⟩⟩

def fst {a b} (e : CTerm ownerOf decls m Γ (.pair a b)) : CTerm ownerOf decls m Γ a :=
  ⟨.fst e.1, e.2⟩

def snd {a b} (e : CTerm ownerOf decls m Γ (.pair a b)) : CTerm ownerOf decls m Γ b :=
  ⟨.snd e.1, e.2⟩

def inl {a b} (e : CTerm ownerOf decls m Γ a) : CTerm ownerOf decls m Γ (.sum a b) :=
  ⟨.inl e.1, e.2⟩

def inr {a b} (e : CTerm ownerOf decls m Γ b) : CTerm ownerOf decls m Γ (.sum a b) :=
  ⟨.inr e.1, e.2⟩

def caseSum {a b c}
    (s : CTerm ownerOf decls m Γ (.sum a b))
    (l : CTerm ownerOf decls m (a :: Γ) c)
    (r : CTerm ownerOf decls m (b :: Γ) c) : CTerm ownerOf decls m Γ c :=
  ⟨.caseSum s.1 l.1 r.1, ⟨s.2, l.2, r.2⟩⟩

def lam {a b} (body : CTerm ownerOf decls m (a :: Γ) b) : CTerm ownerOf decls m Γ (.arr a b) :=
  ⟨.lam body.1, body.2⟩

def app {a b} (f : CTerm ownerOf decls m Γ (.arr a b)) (x : CTerm ownerOf decls m Γ a) :
    CTerm ownerOf decls m Γ b :=
  ⟨.app f.1 x.1, ⟨f.2, x.2⟩⟩

def letIn {a b} (rhs : CTerm ownerOf decls m Γ a) (body : CTerm ownerOf decls m (a :: Γ) b) :
    CTerm ownerOf decls m Γ b :=
  app (lam body) rhs

def ite {a}
    (c : CTerm ownerOf decls m Γ .bool)
    (t : CTerm ownerOf decls m Γ a)
    (e : CTerm ownerOf decls m Γ a) : CTerm ownerOf decls m Γ a :=
  ⟨.ite c.1 t.1 e.1, ⟨c.2, t.2, e.2⟩⟩

def wrap {a} (tag : Tag) (h : pol.canIntro tag m = true) (e : CTerm ownerOf decls m Γ a) :
    CTerm ownerOf decls m Γ (.box tag a) :=
  ⟨.wrap tag h e.1, ⟨e.2, True.intro⟩⟩

def unwrap {a} (tag : Tag) (h : pol.canElim tag m = true)
    (e : CTerm ownerOf decls m Γ (.box tag a)) : CTerm ownerOf decls m Γ a :=
  ⟨.unwrap tag h e.1, ⟨e.2, True.intro⟩⟩

def trySeal {a} (tag : Tag) (h : pol.canIntro tag m = true)
    (p : Term tsPrimSig pol m [a] .bool) (hp : UsesDeclPreds ownerOf decls p)
    (e : CTerm ownerOf decls m Γ a)
    (hSpec : ownerOf tag = some m →
      ∀ v, Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds ownerOf (declBrandPs decls))) a v v →
        denote (ρ := fun _ => Unit) p (v, ()) = true → declBrandPs decls tag a v) :
    CTerm ownerOf decls m Γ (.sum (.box tag a) .bool) :=
  ⟨.trySeal tag h p e.1, ⟨hp, e.2, hSpec⟩⟩

end CTerm

/-! ## 4. Checked Modules & First-Order Context -/

structure ModSurfaceMeta where
  modName  : Mod
  filePath : String
  exports  : List (String × ExportSig)
  depNames : List Mod

structure CheckedMod {pol : BoundaryPolicy} (ownerOf : Tag → Option Mod) (decls : BrandTable pol) where
  base    : BoundaryMod tsPrimSig pol
  hDecl   : UsesDeclPreds ownerOf decls base.body
  surface : ModSurfaceMeta

inductive CtxEntry where
  | val    (ty : DataTy)
  | fn     (sig : FnSig)
  | modRec (exports : List (String × ExportSig))

@[reducible] def CtxEntry.toRTy : CtxEntry → RTy tsPrimSig
  | .val d     => d.toRTy
  | .fn f      => f.toRTy
  | .modRec es => exportsToRTy es

inductive Ctx : List (RTy tsPrimSig) → Type where
  | nil  : Ctx []
  | cons (name : String) (entry : CtxEntry) {Γ : List (RTy tsPrimSig)} (rest : Ctx Γ) :
      Ctx (entry.toRTy :: Γ)

structure CtxHit (Γ : List (RTy tsPrimSig)) where
  entry : CtxEntry
  mem   : Mem entry.toRTy Γ

def Ctx.lookup : ∀ {Γ}, Ctx Γ → String → Option (CtxHit Γ)
  | _, .nil, _ => none
  | _, .cons n e rest, target =>
      if n == target then some ⟨e, .here⟩
      else (rest.lookup target).map (fun ⟨e', m⟩ => ⟨e', .there m⟩)

def Ctx.contains {Γ} (ctx : Ctx Γ) (name : String) : Bool :=
  (ctx.lookup name).isSome

/-! ## 5. Total Acyclic Topological Sort for `ModuleDAG` -/

private def soundDepsOf (f : RawFile) : List String :=
  (f.imports.filter (fun imp => imp.kind == "sound-file")).map (·.resolvedMod)

private def topoSortAux : Nat → List RawFile → List RawFile → Except String (List RawFile)
  | _, [], acc => .ok acc.reverse
  | 0, rem, _ =>
      .error s!"Circular import dependency among sound modules: {String.intercalate ", " (rem.map (·.modName))}"
  | fuel + 1, rem, acc =>
      let placed := acc.map (·.modName)
      let ready := rem.filter (fun f => (soundDepsOf f).all (fun d => placed.contains d))
      if ready.isEmpty then
        .error s!"Circular or unresolved import dependency among sound modules: {String.intercalate ", " (rem.map (·.modName))}"
      else
        let readyNames := ready.map (·.modName)
        let nextRem := rem.filter (fun f => !readyNames.contains f.modName)
        topoSortAux fuel nextRem (ready.reverse ++ acc)

def topoSortSoundFiles (files : List RawFile) : Except String (List RawFile) :=
  topoSortAux (files.length + 1) files []

def buildVerifiedDeps {n : Nat} (names : List String) (i : Fin n) (depNames : List String) :
    Except String { ds : List (Fin n) // ∀ j ∈ ds, j.val < i.val } :=
  match depNames with
  | [] => .ok ⟨[], fun _ h => by cases h⟩
  | d :: rest => do
      let ⟨rs, hrs⟩ ← buildVerifiedDeps names i rest
      match names.idxOf? d with
      | none => .error s!"Unresolved sound module dependency '{d}'"
      | some idx =>
          if hlt : idx < i.val then
            let j : Fin n := ⟨idx, Nat.lt_trans hlt i.isLt⟩
            .ok ⟨j :: rs, fun k hk => by
              rcases List.mem_cons.mp hk with rfl | htail
              · exact hlt
              · exact hrs k htail⟩
          else
            .error s!"Non-acyclic dependency edge to '{d}' (index {idx} ≥ {i.val})"

end SoundTs
