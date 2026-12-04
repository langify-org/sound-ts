import Residual.Bridge.ModularBoundary
import SoundTs.Model.Types

/-!
  SoundTs/Model/Project.lean
  ===========================
  Pure verification model (ZERO dependency on `Frontend`, `Lean.Data.Json`, `IO`, or `Span`):
  - Brand metadata (`BrandMeta`), ownership policy (`projectPol`, `projectPol_intro_owner`).
  - Compiled brand predicate tables (`CompiledBrand`, `declBrandPs`, `UsesDeclPreds`, `NoIntroGates`).
  - Proof-carrying term constructors (`CTerm`, `mkTrySeal`).
  - Proof-carrying checked modules (`CheckedMod`) and `VerifiedProject.assemble`.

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
  deriving DecidableEq

def ownerOfFromMeta (brands : List BrandMeta) (tag : Tag) : Option Mod :=
  (brands.find? (fun b => b.tag == tag)).map (·.owner)

/-- Global project `BoundaryPolicy`:
    - Owned tags (`ownerOf tag = some owner`, Positive Seals): `canIntro` owner-only, `canElim` everywhere.
    - Unowned tags (`ownerOf tag = none`, Reader-Free Negative Seals / Secrets): `canIntro = false` and `canElim = false` everywhere. -/
def projectPol (brands : List BrandMeta) : BoundaryPolicy where
  canIntro tag m := ownerOfFromMeta brands tag == some m
  canElim  tag _ := (ownerOfFromMeta brands tag).isSome

/-- Universal ownership theorem for every SoundTS project. -/
theorem projectPol_intro_owner (brands : List BrandMeta) :
    ∀ tag owner m', ownerOfFromMeta brands tag = some owner →
      (projectPol brands).canIntro tag m' = true → m' = owner := by
  intro tag owner m' hOwn hIntro
  dsimp [projectPol] at hIntro
  rw [hOwn] at hIntro
  exact (Option.some.inj (beq_iff_eq.mp hIntro)).symm

/-- Universal non-eliminability theorem for unowned (Secret) tags. -/
theorem projectPol_elim_unowned (brands : List BrandMeta) (tag : Tag) (m : Mod)
    (hUnowned : ownerOfFromMeta brands tag = none) :
    (projectPol brands).canElim tag m = false := by
  dsimp [projectPol]
  rw [hUnowned]
  rfl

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

/-! ## 3. Proof-Carrying Term Smart Constructors (`CTerm`, `mkTrySeal`) -/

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

/-- Smart constructor for a declared-predicate `trySeal` gate discharging `UsesDeclPreds` by identity. -/
def mkTrySeal {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} {carRTy : RTy tsPrimSig}
    (tag : Tag) (hIntro : (projectPol brands).canIntro tag m = true)
    (cb : CompiledBrand (projectPol brands))
    (hFind : decls.find? (fun b => b.info.tag == tag) = some cb)
    (hMod : cb.info.owner = m)
    (hCar : cb.info.carrier.toRTy = carRTy)
    (arg : CTerm (ownerOfFromMeta brands) decls m Γ carRTy) :
    CTerm (ownerOfFromMeta brands) decls m Γ (.sum (.box tag carRTy) .bool) := by
  subst hMod
  subst hCar
  exact CTerm.trySeal tag hIntro cb.pred cb.hNoInt.toUsesDeclPreds arg (fun _ v _ hTrue => by
    dsimp [declBrandPs]
    rw [hFind]
    exact ⟨rfl, hTrue⟩)

/-! ## 4. Checked Modules, `VerifiedProject`, and DAG Assembly -/

structure ModSurfaceMeta where
  modName  : Mod
  filePath : String
  exports  : List (String × ExportSig)
  depNames : List Mod

structure CheckedMod {pol : BoundaryPolicy} (ownerOf : Tag → Option Mod) (decls : BrandTable pol) where
  surface : ModSurfaceMeta
  impTys  : List (RTy tsPrimSig)
  body    : Term tsPrimSig pol surface.modName impTys (exportsToRTy surface.exports)
  hDecl   : UsesDeclPreds ownerOf decls body

@[reducible] def CheckedMod.base {pol : BoundaryPolicy} {ownerOf : Tag → Option Mod}
    {decls : BrandTable pol} (cm : CheckedMod ownerOf decls) : BoundaryMod tsPrimSig pol where
  modName := cm.surface.modName
  impTys  := cm.impTys
  expTy   := exportsToRTy cm.surface.exports
  body    := cm.body

structure VerifiedProject where
  brands      : List BrandMeta
  decls       : BrandTable (projectPol brands)
  hBrandSync  : decls.map (·.info) = brands
  hUniqueTags : hasDuplicateNames (brands.map (·.tag)) = false
  numMods     : Nat
  dag         : ModuleDAG numMods (CheckedMod (ownerOfFromMeta brands) decls)
  hWellLinked : ∀ i : Fin numMods,
    dagSig (dag.mapImpl (·.base)) i = some (dag.impl i).base.expTy

@[reducible] def VerifiedProject.pol (p : VerifiedProject) : BoundaryPolicy :=
  projectPol p.brands

@[reducible] def VerifiedProject.ownerOf (p : VerifiedProject) : Tag → Option Mod :=
  ownerOfFromMeta p.brands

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

def checkAllWellLinked {pol : BoundaryPolicy} {ownerOf : Tag → Option Mod}
    {decls : BrandTable pol} {n : Nat}
    (dag : ModuleDAG n (CheckedMod ownerOf decls)) :
    Except String (PLift (∀ i : Fin n, dagSig (dag.mapImpl (·.base)) i = some (dag.impl i).base.expTy)) :=
  let rec go : (k : Nat) → (hk : k ≤ n) →
      Except String (PLift (∀ i : Fin n, i.val < k →
        dagSig (dag.mapImpl (·.base)) i = some (dag.impl i).base.expTy))
    | 0, _ => .ok ⟨fun i hi => absurd hi (Nat.not_lt_zero i.val)⟩
    | k + 1, hk => do
        let ⟨prev⟩ ← go k (Nat.le_of_succ_le hk)
        let cur : Fin n := ⟨k, hk⟩
        if heq : dagSig (dag.mapImpl (·.base)) cur = some (dag.impl cur).base.expTy then
          .ok ⟨fun i hi =>
            if hlt : i.val < k then prev i hlt
            else
              have hEqFin : i = cur := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.not_lt.mp hlt))
              hEqFin ▸ heq⟩
        else
          .error s!"DAG link signature mismatch at module '{(dag.impl cur).base.modName}'."
  do
    let ⟨all⟩ ← go n (Nat.le_refl n)
    .ok ⟨fun i => all i i.isLt⟩

/-- Front-end-independent smart constructor assembling a `VerifiedProject` from compiled brands
    and topologically ordered `CheckedMod`s. -/
def VerifiedProject.assemble
    (brands : List BrandMeta)
    (decls : BrandTable (projectPol brands))
    (hSync : decls.map (·.info) = brands)
    (hUniq : hasDuplicateNames (brands.map (·.tag)) = false)
    (checkedList : List (CheckedMod (ownerOfFromMeta brands) decls)) :
    Except String VerifiedProject := do
  let arr := checkedList.toArray
  let names := checkedList.map (·.base.modName)
  let n := arr.size
  let mut depList : List (Σ i : Fin n, { ds : List (Fin n) // ∀ j ∈ ds, j.val < i.val }) := []
  for hIdx : idx in [0:n] do
    let i : Fin n := ⟨idx, hIdx.upper⟩
    let cm := arr[i]
    let ds ← buildVerifiedDeps names i cm.surface.depNames
    depList := depList ++ [⟨i, ds⟩]
  let depsOf (i : Fin n) : { ds : List (Fin n) // ∀ j ∈ ds, j.val < i.val } :=
    match depList.find? (fun p => p.1 == i) with
    | some ⟨j, ds⟩ =>
        if hEq : j = i then hEq ▸ ds else ⟨[], fun _ h => by cases h⟩
    | none => ⟨[], fun _ h => by cases h⟩
  let dag : ModuleDAG n (CheckedMod (ownerOfFromMeta brands) decls) := {
    deps    := fun i => (depsOf i).1
    acyclic := fun i j hj => (depsOf i).2 j hj
    impl    := fun i => arr[i]
  }
  let ⟨hLinked⟩ ← checkAllWellLinked dag
  pure {
    brands      := brands
    decls       := decls
    hBrandSync  := hSync
    hUniqueTags := hUniq
    numMods     := n
    dag         := dag
    hWellLinked := hLinked
  }

end SoundTs
