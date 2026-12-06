import SoundTs.Model.Prim

/-!
  SoundTs/Model/Types.lean
  =========================
  First-order data-type core (`BaseTy` / `DataTy`), top-level function signatures (`FnSig` /
  `ExportSig`), total erasure to `Residual.RTy tsPrimSig`, and the 2-bit abstract-type
  `BoundaryPolicy` (`BrandMode`, `BrandMeta`, `projectPol`):
  - `Brand`  (`mode = .transparent`): `(owner, all)`  — owner introduces, everyone eliminates.
  - `Opaque` (`mode = .opaque`):      `(owner, owner)` — owner introduces and eliminates.
  - `Secret` (unowned, absent from `brands`): `(none, none)` — neither intro nor elim in `*.sound.ts`.

  By construction (zero separate validation passes):
  - Nested `undefined` (`(T | undefined) | undefined`) is unrepresentable (`DataTy.opt : Bool`).
  - Brand carriers cannot admit `undefined` (`BaseTy.brand` carries a `BaseTy`, never `DataTy`).
  - Functions cannot appear inside brands or data (`FnSig` is strictly top-level / module-export).
  - Record fields are canonically sorted by field name (`sortFields`) during elaboration.
-/

namespace SoundTs

open Residual

/-! ## 1. Canonical Field Sorting & Duplicate Check -/

private def insertField {α : Type} (k : String) (v : α) : List (String × α) → List (String × α)
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k < k' then (k, v) :: (k', v') :: rest
      else (k', v') :: insertField k v rest

def sortFields {α : Type} : List (String × α) → List (String × α)
  | [] => []
  | (k, v) :: rest => insertField k v (sortFields rest)

private theorem sizeOf_insertField {α : Type} [SizeOf α] (k : String) (v : α) :
    ∀ (xs : List (String × α)), sizeOf (insertField k v xs) = 1 + sizeOf (k, v) + sizeOf xs
  | [] => by simp [insertField]
  | (k', v') :: rest => by
      simp only [insertField]
      split
      · simp
      · simp [sizeOf_insertField k v rest]; omega

theorem sizeOf_sortFields {α : Type} [SizeOf α] :
    ∀ (xs : List (String × α)), sizeOf (sortFields xs) = sizeOf xs
  | [] => rfl
  | (k, v) :: rest => by
      simp only [sortFields, sizeOf_insertField, sizeOf_sortFields rest, List.cons.sizeOf_spec]

private theorem sum_insertField {α : Type} (f : α → Nat) (k : String) (v : α) :
    ∀ (xs : List (String × α)),
      ((insertField k v xs).map (fun p => f p.2)).sum = f v + (xs.map (fun p => f p.2)).sum
  | [] => by simp [insertField]
  | (k', v') :: rest => by
      simp only [insertField]
      split
      · simp
      · simp only [List.map_cons, List.sum_cons, sum_insertField f k v rest]; omega

theorem sum_sortFields {α : Type} (f : α → Nat) :
    ∀ (xs : List (String × α)),
      ((sortFields xs).map (fun p => f p.2)).sum = (xs.map (fun p => f p.2)).sum
  | [] => rfl
  | (k, v) :: rest => by
      simp only [sortFields, sum_insertField, sum_sortFields f rest, List.map_cons, List.sum_cons]

def hasDuplicateNames : List String → Bool
  | []      => false
  | x :: xs => xs.contains x || hasDuplicateNames xs

private def insertString (s : String) : List String → List String
  | [] => [s]
  | x :: rest => if s < x then s :: x :: rest else x :: insertString s rest

def sortStrings : List String → List String
  | [] => []
  | s :: rest => insertString s (sortStrings rest)

def dedupKeepFirst {α : Type} [BEq α] (xs : List α) : List α :=
  (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).reverse

/-! ## 2. First-Order Data Types & Top-Level Signatures -/

inductive BaseTy where
  | str
  | big
  | bool
  | strEnum (lits : List String)
  | list    (elemOpt : Bool) (elemBase : BaseTy)
  | record  (fields : List (String × Bool × BaseTy))
  | union   (disc : String) (variants : List (String × List (String × Bool × BaseTy)))
  | brand   (tag : Tag) (carrier : BaseTy)

structure DataTy where
  opt  : Bool
  base : BaseTy

structure FnSig where
  params     : List DataTy
  ret        : DataTy
  isBoundary : Bool := false

inductive ExportSig where
  | val (ty  : DataTy)
  | fn  (sig : FnSig)

@[reducible] def DataTy.plain (b : BaseTy) : DataTy := ⟨false, b⟩
@[reducible] def DataTy.optional (b : BaseTy) : DataTy := ⟨true, b⟩

/-- Primitive values (including string-literal enums and brands over primitives) are immutable in JS;
    lists, records, and discriminated unions are mutable heap objects. -/
def BaseTy.isImmutablePrimitive : BaseTy → Bool
  | .str | .big | .bool | .strEnum _ => true
  | .brand _ c                       => c.isImmutablePrimitive
  | .list _ _ | .record _ | .union _ _ => false

mutual
  def BaseTy.hasList : BaseTy → Bool
    | .str | .big | .bool | .strEnum _ => false
    | .list _ _                        => true
    | .record fs                       => fieldsHaveList fs
    | .union _ vs                      => variantsHaveList vs
    | .brand _ c                       => c.hasList

  def fieldsHaveList : List (String × Bool × BaseTy) → Bool
    | []                  => false
    | (_, _, b) :: rest   => b.hasList || fieldsHaveList rest

  def variantsHaveList : List (String × List (String × Bool × BaseTy)) → Bool
    | []              => false
    | (_, fs) :: rest => fieldsHaveList fs || variantsHaveList rest
end

def DataTy.hasList (d : DataTy) : Bool := d.base.hasList

/-! ## 3. Decidable Equality -/

mutual
  def BaseTy.decEq : (a b : BaseTy) → Decidable (a = b)
    | .str,  .str  => isTrue rfl
    | .big,  .big  => isTrue rfl
    | .bool, .bool => isTrue rfl
    | .strEnum ls₁, .strEnum ls₂ =>
        match decEq ls₁ ls₂ with
        | isTrue h  => isTrue (congrArg BaseTy.strEnum h)
        | isFalse h => isFalse (fun heq => h (BaseTy.strEnum.inj heq))
    | .list o₁ e₁, .list o₂ e₂ =>
        match decEq o₁ o₂, BaseTy.decEq e₁ e₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _         => isFalse (fun heq => h (BaseTy.list.inj heq).1)
        | _, isFalse h         => isFalse (fun heq => h (BaseTy.list.inj heq).2)
    | .record fs₁, .record fs₂ =>
        match fieldsDecEq fs₁ fs₂ with
        | isTrue h  => isTrue (congrArg BaseTy.record h)
        | isFalse h => isFalse (fun heq => h (BaseTy.record.inj heq))
    | .union d₁ vs₁, .union d₂ vs₂ =>
        match decEq d₁ d₂, variantsDecEq vs₁ vs₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _         => isFalse (fun heq => h (BaseTy.union.inj heq).1)
        | _, isFalse h         => isFalse (fun heq => h (BaseTy.union.inj heq).2)
    | .brand t₁ c₁, .brand t₂ c₂ =>
        match decEq t₁ t₂, BaseTy.decEq c₁ c₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _         => isFalse (fun heq => h (BaseTy.brand.inj heq).1)
        | _, isFalse h         => isFalse (fun heq => h (BaseTy.brand.inj heq).2)
    | .str,        .big        | .str,        .bool       | .str,        .strEnum _  | .str,        .list _ _   | .str,        .record _   | .str,        .union _ _  | .str,        .brand _ _
    | .big,        .str        | .big,        .bool       | .big,        .strEnum _  | .big,        .list _ _   | .big,        .record _   | .big,        .union _ _  | .big,        .brand _ _
    | .bool,       .str        | .bool,       .big        | .bool,       .strEnum _  | .bool,       .list _ _   | .bool,       .record _   | .bool,       .union _ _  | .bool,       .brand _ _
    | .strEnum _,  .str        | .strEnum _,  .big        | .strEnum _,  .bool       | .strEnum _,  .list _ _   | .strEnum _,  .record _   | .strEnum _,  .union _ _  | .strEnum _,  .brand _ _
    | .list _ _,   .str        | .list _ _,   .big        | .list _ _,   .bool       | .list _ _,   .strEnum _  | .list _ _,   .record _   | .list _ _,   .union _ _  | .list _ _,   .brand _ _
    | .record _,   .str        | .record _,   .big        | .record _,   .bool       | .record _,   .strEnum _  | .record _,   .list _ _   | .record _,   .union _ _  | .record _,   .brand _ _
    | .union _ _,  .str        | .union _ _,  .big        | .union _ _,  .bool       | .union _ _,  .strEnum _  | .union _ _,  .list _ _   | .union _ _,  .record _   | .union _ _,  .brand _ _
    | .brand _ _,  .str        | .brand _ _,  .big        | .brand _ _,  .bool       | .brand _ _,  .strEnum _  | .brand _ _,  .list _ _   | .brand _ _,  .record _   | .brand _ _,  .union _ _ =>
        isFalse (fun h => by cases h)

  def fieldsDecEq : (xs ys : List (String × Bool × BaseTy)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | (k₁, o₁, b₁) :: xs, (k₂, o₂, b₂) :: ys =>
        match decEq k₁ k₂, decEq o₁ o₂, BaseTy.decEq b₁ b₂, fieldsDecEq xs ys with
        | isTrue h₁, isTrue h₂, isTrue h₃, isTrue h₄ =>
            isTrue (by subst h₁; subst h₂; subst h₃; subst h₄; rfl)
        | isFalse h, _, _, _ => isFalse (fun heq => h (by cases heq; rfl))
        | _, isFalse h, _, _ => isFalse (fun heq => h (by cases heq; rfl))
        | _, _, isFalse h, _ => isFalse (fun heq => h (by cases heq; rfl))
        | _, _, _, isFalse h => isFalse (fun heq => h (by cases heq; rfl))

  def variantsDecEq : (xs ys : List (String × List (String × Bool × BaseTy))) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | (t₁, fs₁) :: xs, (t₂, fs₂) :: ys =>
        match decEq t₁ t₂, fieldsDecEq fs₁ fs₂, variantsDecEq xs ys with
        | isTrue h₁, isTrue h₂, isTrue h₃ =>
            isTrue (by subst h₁; subst h₂; subst h₃; rfl)
        | isFalse h, _, _ => isFalse (fun heq => h (by cases heq; rfl))
        | _, isFalse h, _ => isFalse (fun heq => h (by cases heq; rfl))
        | _, _, isFalse h => isFalse (fun heq => h (by cases heq; rfl))
end

instance : DecidableEq BaseTy := BaseTy.decEq

deriving instance DecidableEq for DataTy, FnSig, ExportSig

/-! ## 4. Total Erasure to `Residual.RTy tsPrimSig` -/

@[reducible] def optRTy (opt : Bool) (τ : RTy tsPrimSig) : RTy tsPrimSig :=
  match opt with
  | false => τ
  | true  => .sum τ .bool

/-- Tight right-nested sum erasure for string-literal enums (NO dead `.unit` tail):
    2 literals erase to `.sum unit unit`, and 3 literals erase to
    `.sum unit (.sum unit unit)` of exact cardinality 3. -/
def strEnumToRTy : List String → RTy tsPrimSig
  | []          => .base .unit
  | [_]         => .base .unit
  | _ :: s :: rest => .sum (.base .unit) (strEnumToRTy (s :: rest))

/-- Decode a tight right-nested `strEnumToRTy` runtime value back into its literal string tag. -/
def strEnumTagVal {ρ : String → Type} :
    (ls : List String) → SemTy ρ (strEnumToRTy ls) → String
  | [],          _       => ""
  | [s],         _       => s
  | s :: _ :: _, .inl _  => s
  | _ :: s :: r, .inr v  => strEnumTagVal (s :: r) v

mutual
  def BaseTy.toRTy : BaseTy → RTy tsPrimSig
    | .str        => .base .str
    | .big        => .base .big
    | .bool       => .bool
    | .strEnum ls  => strEnumToRTy ls
    | .list opt e  => .list (optRTy opt e.toRTy)
    | .record fs   => fieldsToRTy fs
    | .union _ vs => variantsToRTy vs
    | .brand t c  => .box t c.toRTy

  def fieldsToRTy : List (String × Bool × BaseTy) → RTy tsPrimSig
    | []                  => .base .unit
    | (_, opt, b) :: rest => .pair (optRTy opt b.toRTy) (fieldsToRTy rest)

  /-- Tight right-nested sum erasure for discriminated union variants (NO dead `.unit` tail):
      2 variants erase to `.sum A B`, and 3 empty-payload variants erase to
      `.sum unit (.sum unit unit)` of exact cardinality 3. -/
  def variantsToRTy : List (String × List (String × Bool × BaseTy)) → RTy tsPrimSig
    | []                   => .base .unit
    | [(_, fs)]            => fieldsToRTy fs
    | (_, fs) :: v :: rest => .sum (fieldsToRTy fs) (variantsToRTy (v :: rest))
end

@[reducible] def DataTy.toRTy (d : DataTy) : RTy tsPrimSig :=
  optRTy d.opt d.base.toRTy

def paramsToRTy : List DataTy → RTy tsPrimSig → RTy tsPrimSig
  | [],      ret => ret
  | p :: ps, ret => .arr p.toRTy (paramsToRTy ps ret)

def paramsTupleRTy : List DataTy → RTy tsPrimSig
  | []      => .base .unit
  | p :: ps => .pair p.toRTy (paramsTupleRTy ps)

@[reducible] def FnSig.toRTy (f : FnSig) : RTy tsPrimSig :=
  paramsToRTy f.params f.ret.toRTy

@[reducible] def ExportSig.toRTy : ExportSig → RTy tsPrimSig
  | .val d => d.toRTy
  | .fn  f => f.toRTy

def exportsToRTy : List (String × ExportSig) → RTy tsPrimSig
  | []            => .base .unit
  | (_, e) :: rest => .pair e.toRTy (exportsToRTy rest)

/-- Module surface metadata (exports, declared sound dependencies, and per-function referenced
    symbol upper bounds; completely contract-free and erasure-independent). -/
structure ModSurfaceMeta where
  modName         : Mod
  filePath        : String
  exports         : List (String × ExportSig)
  depNames        : List Mod
  exportedShapes  : List String := []
  exportedSecrets : List String := []
  fnDeps          : List (String × List (String × String)) := []

/-- Project a named export's semantic value out of a module's evaluated export record. -/
def projectExportSem {ρ : String → Type} (target : String) :
    (es : List (String × ExportSig)) → SemTy ρ (exportsToRTy es) →
    Option (Σ s : ExportSig, SemTy ρ s.toRTy)
  | [], _ => none
  | (k, s) :: rest, (v, r) =>
      if k == target then some ⟨s, v⟩ else projectExportSem target rest r

/-! ## 5. 2-Bit Abstract-Type Metadata & Universal Policy Theorems -/

inductive BrandMode where
  | transparent
  | opaque
  deriving DecidableEq, Repr

def BrandMode.pretty : BrandMode → String
  | .transparent => "transparent"
  | .opaque      => "opaque"

structure BrandMeta where
  localName : String
  tag       : Tag
  owner     : Mod
  mode      : BrandMode
  carrier   : BaseTy
  deriving DecidableEq

def findBrandMeta (brands : List BrandMeta) (tag : Tag) : Option BrandMeta :=
  brands.find? (fun b => b.tag == tag)

def ownerOfFromMeta (brands : List BrandMeta) (tag : Tag) : Option Mod :=
  (findBrandMeta brands tag).map (·.owner)

mutual
  def BaseTy.hasBrandTag (isOwnedBrand : Tag → Bool) : BaseTy → Bool
    | .str | .big | .bool | .strEnum _ => false
    | .list _ e                        => e.hasBrandTag isOwnedBrand
    | .record fs                       => fieldsHaveBrandTag isOwnedBrand fs
    | .union _ vs                      => variantsHaveBrandTag isOwnedBrand vs
    | .brand t c                       => isOwnedBrand t || c.hasBrandTag isOwnedBrand

  def fieldsHaveBrandTag (isOwnedBrand : Tag → Bool) : List (String × Bool × BaseTy) → Bool
    | []                => false
    | (_, _, b) :: rest => b.hasBrandTag isOwnedBrand || fieldsHaveBrandTag isOwnedBrand rest

  def variantsHaveBrandTag (isOwnedBrand : Tag → Bool) : List (String × List (String × Bool × BaseTy)) → Bool
    | []              => false
    | (_, fs) :: rest => fieldsHaveBrandTag isOwnedBrand fs || variantsHaveBrandTag isOwnedBrand rest
end

/-- Structural predicate checking whether `d` contains any owned `Brand` or `Opaque` tag
    anywhere inside `opt`, `list`, `record`, or `union` (excluding unowned `Secret` tags). -/
def DataTy.hasBrandOrOpaque (brands : List BrandMeta) (d : DataTy) : Bool :=
  d.base.hasBrandTag (fun t => (findBrandMeta brands t).isSome)

/-- Global project 2-bit `BoundaryPolicy`:
    - `Brand`  (`.transparent`, owned): `canIntro` owner-only, `canElim` everywhere.
    - `Opaque` (`.opaque`,      owned): `canIntro` owner-only, `canElim` owner-only.
    - `Secret` (unowned, `none`):       `canIntro = false`,    `canElim = false` everywhere. -/
def projectPol (brands : List BrandMeta) : BoundaryPolicy where
  canIntro tag m := (findBrandMeta brands tag).map (·.owner) == some m
  canElim  tag m :=
    match findBrandMeta brands tag with
    | some b =>
        match b.mode with
        | .transparent => true
        | .opaque      => b.owner == m
    | none => false

/-- Universal introduction-ownership theorem: only the declaring owner satisfies `canIntro`. -/
theorem projectPol_intro_owner (brands : List BrandMeta) :
    ∀ tag owner m', ownerOfFromMeta brands tag = some owner →
      (projectPol brands).canIntro tag m' = true → m' = owner := by
  intro tag owner m' hOwn hIntro
  dsimp [projectPol] at hIntro
  dsimp [ownerOfFromMeta] at hOwn
  rw [hOwn] at hIntro
  exact (Option.some.inj (beq_iff_eq.mp hIntro)).symm

/-- Universal opaque-elimination theorem: only the declaring owner satisfies `canElim` for `.opaque`. -/
theorem projectPol_elim_opaque_owner (brands : List BrandMeta) {tag : Tag} {b : BrandMeta}
    (hFind : findBrandMeta brands tag = some b) (hOpaque : b.mode = .opaque) :
    ∀ m', (projectPol brands).canElim tag m' = true → m' = b.owner := by
  intro m' hElim
  simp only [projectPol, hFind, hOpaque] at hElim
  exact (beq_iff_eq.mp hElim).symm

/-- Universal non-eliminability theorem: unowned (`Secret`) tags satisfy `canElim = false` everywhere. -/
theorem projectPol_elim_unowned (brands : List BrandMeta) (tag : Tag) (m : Mod)
    (hUnowned : findBrandMeta brands tag = none) :
    (projectPol brands).canElim tag m = false := by
  dsimp [projectPol]
  rw [hUnowned]

/-! ## 6. Deterministic Pretty-Printers -/

mutual
  def BaseTy.pretty : BaseTy → String
    | .str        => "string"
    | .big        => "bigint"
    | .bool       => "boolean"
    | .strEnum ls      => String.intercalate " | " (ls.map fun s => s!"\"{s}\"")
    | .list false elem => s!"List<{elem.pretty}>"
    | .list true  elem => s!"List<{elem.pretty} | undefined>"
    | .brand t _       => t
    | .record fs  =>
        if fs.isEmpty then "{}"
        else "{ " ++ String.intercalate "; " (fieldsPretty fs) ++ " }"
    | .union d vs =>
        String.intercalate " | " (variantsPretty d vs)

  def fieldsPretty : List (String × Bool × BaseTy) → List String
    | [] => []
    | (k, false, b) :: rest => s!"readonly {k}: {b.pretty}" :: fieldsPretty rest
    | (k, true,  b) :: rest => s!"readonly {k}: {b.pretty} | undefined" :: fieldsPretty rest

  def variantsPretty (disc : String) : List (String × List (String × Bool × BaseTy)) → List String
    | [] => []
    | (tag, fs) :: rest =>
        let allFs := s!"readonly {disc}: \"{tag}\"" :: fieldsPretty fs
        ("{ " ++ String.intercalate "; " allFs ++ " }") :: variantsPretty disc rest
end

def DataTy.pretty (d : DataTy) : String :=
  if d.opt then s!"{d.base.pretty} | undefined" else d.base.pretty

def FnSig.pretty (f : FnSig) : String :=
  let ps := String.intercalate ", " (f.params.map DataTy.pretty)
  s!"({ps}) => {f.ret.pretty}"

def ExportSig.pretty : ExportSig → String
  | .val d => d.pretty
  | .fn  f => f.pretty

end SoundTs
