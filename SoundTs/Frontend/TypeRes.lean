import SoundTs.Model.Contract
import SoundTs.Model.Effect
import SoundTs.Frontend.Ir

/-!
  SoundTs/Frontend/TypeRes.lean
  ==============================
  Frontend Layer A (imports ONLY `SoundTs.Model.Contract` and `SoundTs.Frontend.Ir`):
  - Error monad (`ElabM`), topological sort (`topoSortSoundFiles`), identifier & field hygiene.
  - Unified `TagInfo` / `PredScopeEntry` / `ElabEnv` scopes.
  - ONE unified parameterized Type & Shape resolver (`resolveRawType` / `resolveRawShape`)
    parameterized by `predRes? : Option (PredResolver pol)` — Pass 1 passes `none` (over
    `pass1Pol`) and takes `.erased` to obtain erased `DataTy`s, while Pass 2 passes `some pr`
    to obtain full structural `RefDataTy (projectPol brands)` values.

  ZERO `Lean`, `Std`, `Ts.Cst`, `Extract`, `Narrow`, `ElabExpr`, `Elaborate`, `Verify`, `Cli`.
  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Error Monad, Topological Sort & Identifier Hygiene -/

abbrev ElabM (α : Type) := Except (List Diagnostic) α

def elabFail {α : Type} (fp code msg : String) (sp : Span := {}) : ElabM α :=
  .error [{ filePath := fp, code := code, message := msg, span := sp }]

def rawSpan : RawExpr → Span
  | .strLit _ sp | .bigLit _ sp | .boolLit _ sp | .undefLit sp | .var _ sp
  | .bin _ _ _ sp | .un _ _ sp | .obj _ sp | .objSpread _ _ sp | .arrLit _ sp | .prop _ _ sp
  | .listLen _ sp | .listMap _ _ _ _ _ sp | .listFilter _ _ _ _ _ sp
  | .listSome _ _ _ _ _ sp | .listEvery _ _ _ _ _ sp | .listIncludes _ _ sp
  | .listReduce _ _ _ _ _ _ _ _ sp | .strStartsWith _ _ sp | .ite _ _ _ sp
  | .call _ _ sp | .methodCall _ _ _ sp | .wrap _ _ sp | .unwrap _ _ sp
  | .effPure _ sp | .effFail _ sp | .effBind _ _ _ _ sp | .effPar _ _ sp
  | .effBracket _ _ _ _ _ sp | .effDo _ sp | .effForEach _ _ _ _ sp | .effForbidden _ sp => sp

def reservedIdents : List String :=
  ["undefined", "this", "arguments", "eval", "Brand", "Opaque", "Secret", "Shape", "boundary",
   "Eff", "Capability", "Resource", "BigInt"]

def checkValidIdent (fp name : String) (sp : Span) : ElabM Unit :=
  if name.isEmpty || name.contains '<' || name.contains '>' || reservedIdents.contains name then
    elabFail fp "E_RESERVED_IDENT" s!"Invalid or reserved identifier '{name}'." sp
  else pure ()

def checkValidFieldName (fp name : String) (sp : Span) : ElabM Unit :=
  if name == "__proto__" then
    elabFail fp "E_FORBIDDEN_FIELD" "Record field name '__proto__' is forbidden." sp
  else pure ()

def lookupAssoc {α : Type} (xs : List (String × α)) (k : String) : Option α :=
  (xs.find? (fun p => p.1 == k)).map (·.2)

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

theorem sizeOf_filter_le {α : Type} [SizeOf α] (p : α → Bool) :
    ∀ (xs : List α), sizeOf (xs.filter p) ≤ sizeOf xs
  | [] => Nat.le_refl _
  | x :: xs => by
      have ih := sizeOf_filter_le p xs
      simp only [List.filter]
      cases p x <;> simp <;> omega

/-! ## 2. Unified Tag Scope, Predicate Scope & Resolution Context -/

/-- Empty policy used during Pass 1 erased type/shape resolution (before all global brands are known). -/
abbrev pass1Pol : BoundaryPolicy := projectPol []

inductive TagKind where
  | brand  (owner : Mod) (mode : BrandMode)
  | secret
  deriving DecidableEq

structure TagInfo where
  tag     : Tag
  carrier : BaseTy
  kind    : TagKind
  deriving DecidableEq

structure PredScopeEntry (pol : BoundaryPolicy) where
  carrierTy : DataTy
  predRef   : PredRef pol carrierTy.toRTy
  isRuntime : Bool

structure PredResolver (pol : BoundaryPolicy) where
  predScope       : List (String × PredScopeEntry pol)
  invalidPredInfo : List (String × String)

inductive RefVariantFieldTy (pol : BoundaryPolicy) where
  | data   (ty : RefDataTy pol)
  | strLit (val : String)

structure ShapeInfo (pol : BoundaryPolicy) where
  ty         : RefDataTy pol
  hasRefined : Bool := false
  topRefined : Bool := false
  isRuntime  : Bool := true

inductive ShapePredMode (pol : BoundaryPolicy) where
  | eraseRefined
  | forbidRefined (reason : String)
  | attachRefined (pr : PredResolver pol)

inductive ResolvedCapType (pol : BoundaryPolicy) where
  | cap       (capName : String) (argRef : RefDataTy pol) (resRef : RefDataTy pol)
  | res       (resName : String) (argRef : RefDataTy pol) (handleRef : RefDataTy pol)
  | capRecord (fields : List (String × ResolvedCapType pol))

inductive ResolvedCapShape (pol : BoundaryPolicy) where
  | cap       (capName : String) (resRef : RefDataTy pol)
  | res       (resName : String) (handleRef : RefDataTy pol)
  | capRecord (fields : List (String × ResolvedCapShape pol))

structure CapShapeInfo (pol : BoundaryPolicy) where
  shape     : ResolvedCapShape pol
  isRuntime : Bool := true

mutual
  def ResolvedCapShape.pinSelf {pol : BoundaryPolicy} (modIdx : Nat) :
      ResolvedCapShape pol → ResolvedCapShape pol
    | .cap n r      => .cap n (r.pinSelf modIdx)
    | .res n h      => .res n (h.pinSelf modIdx)
    | .capRecord fs => .capRecord (pinCapShapeFields modIdx fs)

  private def pinCapShapeFields {pol : BoundaryPolicy} (modIdx : Nat) :
      List (String × ResolvedCapShape pol) → List (String × ResolvedCapShape pol)
    | []           => []
    | (k, c) :: tl => (k, c.pinSelf modIdx) :: pinCapShapeFields modIdx tl
end

mutual
  def ResolvedCapShape.hasRefs {pol : BoundaryPolicy} : ResolvedCapShape pol → Bool
    | .cap _ r      => r.hasRefs
    | .res _ h      => h.hasRefs
    | .capRecord fs => capShapeFieldsHasRefs fs

  private def capShapeFieldsHasRefs {pol : BoundaryPolicy} :
      List (String × ResolvedCapShape pol) → Bool
    | []           => false
    | (_, c) :: tl => c.hasRefs || capShapeFieldsHasRefs tl
end

mutual
  def ResolvedCapShape.predMods {pol : BoundaryPolicy} : ResolvedCapShape pol → List Mod
    | .cap _ r      => r.predMods
    | .res _ h      => h.predMods
    | .capRecord fs => capShapeFieldsPredMods fs

  private def capShapeFieldsPredMods {pol : BoundaryPolicy} :
      List (String × ResolvedCapShape pol) → List Mod
    | []           => []
    | (_, c) :: tl => c.predMods ++ capShapeFieldsPredMods tl
end

def isCapRawShape (capShapeNames : List String) : RawShape → Bool
  | .cap _ _ | .res _ _ | .capRecord _ => true
  | .ref name => capShapeNames.contains name
  | _ => false

mutual
  def ResolvedCapType.pinSelf {pol : BoundaryPolicy} (modIdx : Nat) :
      ResolvedCapType pol → ResolvedCapType pol
    | .cap n a r      => .cap n (a.pinSelf modIdx) (r.pinSelf modIdx)
    | .res n a h      => .res n (a.pinSelf modIdx) (h.pinSelf modIdx)
    | .capRecord fs   => .capRecord (pinCapFields modIdx fs)

  private def pinCapFields {pol : BoundaryPolicy} (modIdx : Nat) :
      List (String × ResolvedCapType pol) → List (String × ResolvedCapType pol)
    | []           => []
    | (k, c) :: tl => (k, c.pinSelf modIdx) :: pinCapFields modIdx tl
end

mutual
  def ResolvedCapType.hasRefs {pol : BoundaryPolicy} : ResolvedCapType pol → Bool
    | .cap _ a r    => a.hasRefs || r.hasRefs
    | .res _ a h    => a.hasRefs || h.hasRefs
    | .capRecord fs => capFieldsHasRefs fs

  private def capFieldsHasRefs {pol : BoundaryPolicy} :
      List (String × ResolvedCapType pol) → Bool
    | []           => false
    | (_, c) :: tl => c.hasRefs || capFieldsHasRefs tl
end

mutual
  def ResolvedCapType.predMods {pol : BoundaryPolicy} : ResolvedCapType pol → List Mod
    | .cap _ a r    => a.predMods ++ r.predMods
    | .res _ a h    => a.predMods ++ h.predMods
    | .capRecord fs => capFieldsPredMods fs

  private def capFieldsPredMods {pol : BoundaryPolicy} :
      List (String × ResolvedCapType pol) → List Mod
    | []           => []
    | (_, c) :: tl => c.predMods ++ capFieldsPredMods tl
end

mutual
  def ResolvedCapType.collectSpecs {pol : BoundaryPolicy} :
      ResolvedCapType pol → List CapSpec × List ResSpec
    | .cap n a r    => ([⟨n, a.erased, r.erased⟩], [])
    | .res n a h    => ([], [⟨n, a.erased, h.erased⟩])
    | .capRecord fs => capFieldsCollectSpecs fs

  private def capFieldsCollectSpecs {pol : BoundaryPolicy} :
      List (String × ResolvedCapType pol) → List CapSpec × List ResSpec
    | [] => ([], [])
    | (_, c) :: tl =>
        let (cs1, rs1) := c.collectSpecs
        let (cs2, rs2) := capFieldsCollectSpecs tl
        (cs1 ++ cs2, rs1 ++ rs2)
end

/-- Parameterized type resolution environment:
    - Pass 1 uses `pol := pass1Pol`, `predRes? := none`, `pass1Names := []` (erased resolution).
    - Pass 2 uses `pol := projectPol brands`, `predRes? := some ⟨predScope, invalidPredInfo⟩`,
      `pass1Names := env.pass1TypeNames` (full refined resolution + cycle diagnostics). -/
structure TypeResCtx (pol : BoundaryPolicy) where
  typeEnv         : List (String × RefDataTy pol)
  varEnv          : List (String × List (String × RefVariantFieldTy pol))
  shapeScope      : List (String × ShapeInfo pol) := []
  capShapeScope   : List (String × CapShapeInfo pol) := []
  capTypeEnv      : List (String × ResolvedCapType pol) := []
  predRes?        : Option (PredResolver pol) := none
  pass1Names      : List String := []
  pass1ShapeNames : List String := []
  hasDataImport   : Bool := false
  hasListImport   : Bool := false
  hasEffImport    : Bool := false
  hasCapImport    : Bool := false
  hasResImport    : Bool := false
  inPredFn        : Bool := false

structure ElabEnv (brands : List BrandMeta) where
  fp              : String
  modName         : Mod
  refTypeEnv      : List (String × RefDataTy (projectPol brands))
  refVarEnv       : List (String × List (String × RefVariantFieldTy (projectPol brands)))
  shapeScope      : List (String × ShapeInfo (projectPol brands))
  capShapeScope   : List (String × CapShapeInfo (projectPol brands)) := []
  capTypeEnv      : List (String × ResolvedCapType (projectPol brands)) := []
  predScope       : List (String × PredScopeEntry (projectPol brands))
  invalidPredInfo : List (String × String)
  pass1TypeNames  : List String
  pass1ShapeNames : List String
  tagScope        : List (String × TagInfo)
  effFnNames      : List String := []
  hasDataImport   : Bool := false
  hasListImport   : Bool := false
  hasEffImport    : Bool := false
  hasCapImport    : Bool := false
  hasResImport    : Bool := false
  inPredFn        : Bool := false

def ElabEnv.isBoundDecl {brands : List BrandMeta} (env : ElabEnv brands) (name : String) : Bool :=
  (lookupAssoc env.tagScope name).isSome ||
  (lookupAssoc env.shapeScope name).isSome ||
  (lookupAssoc env.capShapeScope name).isSome

def ElabEnv.predResolver {brands : List BrandMeta} (env : ElabEnv brands) :
    PredResolver (projectPol brands) :=
  { predScope := env.predScope, invalidPredInfo := env.invalidPredInfo }

def ElabEnv.typeResCtx {brands : List BrandMeta} (env : ElabEnv brands) :
    TypeResCtx (projectPol brands) :=
  {
    typeEnv         := env.refTypeEnv
    varEnv          := env.refVarEnv
    shapeScope      := env.shapeScope
    capShapeScope   := env.capShapeScope
    capTypeEnv      := env.capTypeEnv
    predRes?        := some env.predResolver
    pass1Names      := env.pass1TypeNames
    pass1ShapeNames := env.pass1ShapeNames
    hasDataImport   := env.hasDataImport
    hasListImport   := env.hasListImport
    hasEffImport    := env.hasEffImport
    hasCapImport    := env.hasCapImport
    hasResImport    := env.hasResImport
    inPredFn        := env.inPredFn
  }

/-! ## 3. Unified Parameterized Type & Shape Resolution (`RefDataTy` / `Shape.refined`) -/

def unwrapRawData : RawType → RawType
  | .data inner => unwrapRawData inner
  | t           => t

mutual
  def rawTypeUsesData : RawType → Bool
    | .data _             => true
    | .list elem _        => rawTypeUsesData elem
    | .record fs          => rawFieldsUseData fs
    | .union ms           => rawListUsesData ms
    | .refined b _ _      => rawTypeUsesData b
    | .fnType ps ret      => rawFieldsUseData ps || rawTypeUsesData ret
    | .eff c r            => rawTypeUsesData c || rawTypeUsesData r
    | .capability n a r   => rawTypeUsesData n || rawTypeUsesData a || rawTypeUsesData r
    | .resource n a h     => rawTypeUsesData n || rawTypeUsesData a || rawTypeUsesData h
    | _                   => false

  private def rawFieldsUseData : List (String × RawType) → Bool
    | []           => false
    | (_, t) :: tl => rawTypeUsesData t || rawFieldsUseData tl

  private def rawListUsesData : List RawType → Bool
    | []      => false
    | t :: tl => rawTypeUsesData t || rawListUsesData tl
end

mutual
  def rawTypeMentionsEff (capTypeNames : List String) : RawType → Bool
    | .eff _ _ | .capability _ _ _ | .resource _ _ _ => true
    | .ref name        => capTypeNames.contains name
    | .data inner      => rawTypeMentionsEff capTypeNames inner
    | .list elem _     => rawTypeMentionsEff capTypeNames elem
    | .record fs       => rawFieldsMentionEff capTypeNames fs
    | .union ms        => rawListMentionEff capTypeNames ms
    | .refined b _ _   => rawTypeMentionsEff capTypeNames b
    | .fnType ps ret   => rawFieldsMentionEff capTypeNames ps || rawTypeMentionsEff capTypeNames ret
    | _                => false

  private def rawFieldsMentionEff (capTypeNames : List String) : List (String × RawType) → Bool
    | []           => false
    | (_, t) :: tl => rawTypeMentionsEff capTypeNames t || rawFieldsMentionEff capTypeNames tl

  private def rawListMentionEff (capTypeNames : List String) : List RawType → Bool
    | []      => false
    | t :: tl => rawTypeMentionsEff capTypeNames t || rawListMentionEff capTypeNames tl
end

def isCapRawType (capTypeNames : List String) (t : RawType) : Bool :=
  match unwrapRawData t with
  | .capability _ _ _ | .resource _ _ _ => true
  | .ref name => capTypeNames.contains name
  | .record fs => !fs.isEmpty && fs.any (fun (_, ft) => rawTypeMentionsEff capTypeNames ft)
  | _ => false

def isEffReturnRawType (t : RawType) : Bool :=
  match unwrapRawData t with
  | .eff _ _ => true
  | _ => false

def checkDataImport (fp : String) (hasDataImport : Bool) (sp : Span) : ElabM Unit :=
  if !hasDataImport then
    elabFail fp "E_UNKNOWN_TYPE"
      "Type helper 'Data<T>' requires 'import type { Data } from \"sound-ts\"'." sp
  else pure ()

def hasStrLitField (fs : List (String × RawType)) : Bool :=
  fs.any fun (_, t) => match unwrapRawData t with | .strLit _ => true | _ => false

def listToRefFields {pol : BoundaryPolicy} :
    List (String × RefDataTy pol) → Σ fs : List (String × Bool × BaseTy), RefFields pol fs
  | [] => ⟨[], .nil⟩
  | (k, τ) :: rest =>
      let ⟨fs, rfs⟩ := listToRefFields rest
      ⟨(k, τ.erased.opt, τ.erased.base) :: fs, .cons k τ.erased.opt τ.base τ.optRefs rfs⟩

def listToRefVariants {pol : BoundaryPolicy} :
    List (String × Σ fs : List (String × Bool × BaseTy), RefFields pol fs) →
    Σ vs : List (String × List (String × Bool × BaseTy)), RefVariants pol vs
  | [] => ⟨[], .nil⟩
  | (t, ⟨fs, rfs⟩) :: rest =>
      let ⟨vs, rvs⟩ := listToRefVariants rest
      ⟨(t, fs) :: vs, .cons t rfs rvs⟩

def refFieldsToVariantList {pol : BoundaryPolicy} :
    ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → List (String × RefVariantFieldTy pol)
  | _, .nil => []
  | _, .cons k false (.strEnum [s] []) [] tl =>
      (k, .strLit s) :: refFieldsToVariantList tl
  | _, .cons k opt hb hOpt tl =>
      (k, .data ⟨⟨opt, _⟩, ⟨hb, hOpt⟩⟩) :: refFieldsToVariantList tl

private def extractVariantPayload {pol : BoundaryPolicy} (fp disc : String) (sp : Span) :
    List (String × RefVariantFieldTy pol) → ElabM (List (String × RefDataTy pol))
  | [] => pure []
  | (k, vt) :: rest =>
      if k == disc then extractVariantPayload fp disc sp rest
      else match vt with
        | .data τ => do
            let rs ← extractVariantPayload fp disc sp rest
            pure ((k, τ) :: rs)
        | .strLit val => do
            let rs ← extractVariantPayload fp disc sp rest
            pure ((k, RefDataTy.plain (.plain (.strEnum [val]))) :: rs)

private def buildDiscUnion {pol : BoundaryPolicy} (fp : String) (sp : Span)
    (members : List (List (String × RefVariantFieldTy pol))) :
    ElabM (Σ b : BaseTy, RefBaseTy pol b) := do
  let firstStrLitKeys : List String := match members with
    | []     => []
    | m :: _ => m.filterMap fun (k, vt) => match vt with | .strLit _ => some k | .data _ => none
  let commonDiscKeys := firstStrLitKeys.filter fun k =>
    members.all fun m => match lookupAssoc m k with | some (.strLit _) => true | _ => false
  match commonDiscKeys with
  | [] =>
      elabFail fp "E_NO_DISCRIMINANT"
        "Discriminated union members have no common string-literal discriminant field." sp
  | [disc] =>
      if disc.isEmpty || disc == "__proto__" then
        elabFail fp "E_INVALID_DISCRIMINANT"
          "Discriminated union discriminant field must be a non-empty valid field name." sp
      let variants ← members.mapM fun (m : List (String × RefVariantFieldTy pol)) => do
        match lookupAssoc m disc with
        | some (.strLit tag) =>
            checkValidFieldName fp tag sp
            let payload ← extractVariantPayload fp disc sp m
            pure (tag, listToRefFields (sortFields payload))
        | _ =>
            elabFail fp "E_NO_DISCRIMINANT"
              s!"Union member is missing string-literal discriminant '{disc}'." sp
      if hasDuplicateNames (variants.map (·.1)) then
        elabFail fp "E_DUPLICATE_VARIANT_TAG"
          s!"Duplicate variant tag for discriminant '{disc}' in union type." sp
      let ⟨vs, rvs⟩ := listToRefVariants (sortFields variants)
      pure ⟨.union disc vs, .union disc rvs []⟩
  | _ :: _ :: _ =>
      elabFail fp "E_AMBIGUOUS_DISCRIMINANT"
        s!"Discriminated union has ambiguous discriminant fields: [{String.intercalate ", " commonDiscKeys}]." sp

private def isUndefRaw (t : RawType) : Bool :=
  match unwrapRawData t with
  | .prim "undefined" => true
  | _                 => false

private def isRawStrLit (t : RawType) : Bool :=
  match unwrapRawData t with
  | .strLit _ => true
  | _         => false

private def isRawStrEnumMember {pol : BoundaryPolicy}
    (tctx : TypeResCtx pol) (t : RawType) : Bool :=
  match unwrapRawData t with
  | .strLit _ => true
  | .ref name =>
      match lookupAssoc tctx.typeEnv name with
      | some ⟨⟨false, .strEnum _⟩, _⟩ => true
      | _ => false
  | .inferShape name =>
      match lookupAssoc tctx.shapeScope name with
      | some ⟨⟨⟨false, .strEnum _⟩, _⟩, _, _, _⟩ => true
      | _ => false
  | _ => false

private def collectStrEnumLits {pol : BoundaryPolicy} (fp : String)
    (tctx : TypeResCtx pol) (sp : Span) :
    (ms : List RawType) → ElabM (List String)
  | [] => pure []
  | .data inner :: rest => do
      checkDataImport fp tctx.hasDataImport sp
      collectStrEnumLits fp tctx sp (inner :: rest)
  | m :: rest => do
      let headLits ← match m with
        | .strLit s => pure [s]
        | .ref name =>
            match lookupAssoc tctx.typeEnv name with
            | some ⟨⟨false, .strEnum ls⟩, _⟩ => pure ls
            | some τ =>
                elabFail fp "E_UNSUPPORTED_UNION"
                  s!"Cannot mix string literals with '{τ.erased.pretty}' in a union type." sp
            | none =>
                if (lookupAssoc tctx.varEnv name).isSome then
                  elabFail fp "E_UNSUPPORTED_UNION"
                    s!"Cannot mix string literals with record variant '{name}' in a union type." sp
                else if tctx.pass1Names.contains name then
                  elabFail fp "E_REFINEMENT_CYCLE"
                    s!"Type '{name}' is referenced before its declaration in source order." sp
                else
                  elabFail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
        | .inferShape name =>
            match lookupAssoc tctx.shapeScope name with
            | some ⟨⟨⟨false, .strEnum ls⟩, _⟩, _, _, _⟩ => pure ls
            | some si =>
                elabFail fp "E_UNSUPPORTED_UNION"
                  s!"Cannot mix string literals with '{si.ty.erased.pretty}' in a union type." sp
            | none =>
                if tctx.pass1ShapeNames.contains name then
                  elabFail fp "E_SHAPE_CYCLE"
                    s!"Shape '{name}' is referenced before its declaration in source order." sp
                else
                  elabFail fp "E_UNKNOWN_SHAPE"
                    s!"Unknown Shape '{name}' in InferShape<typeof {name}>." sp
        | _ =>
            elabFail fp "E_UNSUPPORTED_UNION"
              "Cannot mix string literals with non-string-literal types in a union." sp
      let tailLits ← collectStrEnumLits fp tctx sp rest
      pure (headLits ++ tailLits)
termination_by ms => sizeOf ms

private def buildStrEnumUnion {pol : BoundaryPolicy} (fp : String)
    (tctx : TypeResCtx pol) (sp : Span) (members : List RawType) : ElabM BaseTy := do
  let allLits ← collectStrEnumLits fp tctx sp members
  if allLits.length < 2 then
    elabFail fp "E_UNSUPPORTED_UNION" "String-literal union requires at least 2 distinct literals." sp
  if hasDuplicateNames allLits then
    elabFail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate string literal in string-literal union type." sp
  pure (.strEnum (sortStrings allLits))

private def refPredCheckError
    (fp predName : String) (invalidPredInfo : List (String × String)) (sp : Span) : ElabM α :=
  match lookupAssoc invalidPredInfo predName with
  | some reason => elabFail fp "E_REFINED_PRED_PARAM" reason sp
  | none =>
      elabFail fp "E_REFINEMENT_CYCLE"
        s!"Refinement predicate '{predName}' is not declared earlier as a unary refinement-free boolean predicate." sp

mutual
  def resolveRawType {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span) :
      RawType → ElabM (RefDataTy pol)
    | .prim "string"    => pure (RefDataTy.plain (.plain .str))
    | .prim "bigint"    => pure (RefDataTy.plain (.plain .big))
    | .prim "boolean"   => pure (RefDataTy.plain (.plain .bool))
    | .prim "undefined" =>
        elabFail fp "E_UNDEF_ALONE" "'undefined' is only allowed as 'T | undefined'." sp
    | .prim "never" =>
        elabFail fp "E_UNSUPPORTED_TYPE" "'never' is only allowed as the empty capability row in 'Eff<never, T>'." sp
    | .prim other =>
        elabFail fp "E_UNSUPPORTED_TYPE" s!"Unsupported primitive type '{other}' in v0.1." sp
    | .eff _ _ =>
        if !tctx.hasEffImport then
          elabFail fp "E_UNKNOWN_TYPE" "'Eff<Cap, A>' requires importing 'Eff' from \"sound-ts\"." sp
        else
          elabFail fp (if tctx.inPredFn then "E_EFF_IN_PRED" else "E_EFF_IN_PURE")
            "'Eff<Cap, A>' cannot appear inside data types, records, pure functions, or refinement predicates." sp
    | .capability _ _ _ =>
        if !tctx.hasCapImport then
          elabFail fp "E_UNKNOWN_TYPE" "'Capability<Cap, Arg, Res>' requires 'import type { Capability } from \"sound-ts\"'." sp
        else
          elabFail fp (if tctx.inPredFn then "E_EFF_IN_PRED" else "E_EFF_IN_PURE")
            "'Capability<...>' cannot appear inside data types, pure functions, or refinement predicates." sp
    | .resource _ _ _ =>
        if !tctx.hasResImport then
          elabFail fp "E_UNKNOWN_TYPE" "'Resource<Res, Arg, Handle>' requires 'import type { Resource } from \"sound-ts\"'." sp
        else
          elabFail fp (if tctx.inPredFn then "E_EFF_IN_PRED" else "E_EFF_IN_PURE")
            "'Resource<...>' cannot appear inside data types, pure functions, or refinement predicates." sp
    | .strLit s =>
        pure (RefDataTy.plain (.plain (.strEnum [s])))
    | .ref name =>
        match lookupAssoc tctx.typeEnv name with
        | some τ => pure τ
        | none   =>
            if (lookupAssoc tctx.capTypeEnv name).isSome then
              elabFail fp (if tctx.inPredFn then "E_EFF_IN_PRED" else "E_EFF_IN_PURE")
                s!"Capability/resource type '{name}' cannot appear inside data types, pure functions, or refinement predicates." sp
            else if (lookupAssoc tctx.varEnv name).isSome then
              elabFail fp "E_STRLIT_OUTSIDE_UNION"
                s!"Variant record alias '{name}' with string-literal field(s) can only be used inside a discriminated union." sp
            else if tctx.pass1Names.contains name then
              elabFail fp "E_REFINEMENT_CYCLE"
                s!"Type '{name}' is referenced before its declaration in source order (circular or forward-referenced refinement types are forbidden)." sp
            else
              elabFail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
    | .inferShape shapeName =>
        match lookupAssoc tctx.shapeScope shapeName with
        | some si => pure si.ty
        | none =>
            if (lookupAssoc tctx.capShapeScope shapeName).isSome then
              elabFail fp "E_UNSUPPORTED_SHAPE"
                s!"Capability/resource shape '{shapeName}' cannot be used in InferShape<typeof {shapeName}>." sp
            else if tctx.pass1ShapeNames.contains shapeName then
              elabFail fp "E_SHAPE_CYCLE"
                s!"Shape '{shapeName}' is referenced before its declaration in source order (cyclic or forward-referenced Shapes are forbidden)." sp
            else
              elabFail fp "E_UNKNOWN_SHAPE"
                s!"Unknown Shape '{shapeName}' in InferShape<typeof {shapeName}>." sp
    | .data inner => do
        checkDataImport fp tctx.hasDataImport sp
        resolveRawType fp tctx sp inner
    | .list elem fromAlias => do
        if fromAlias && !tctx.hasListImport then
          elabFail fp "E_UNKNOWN_TYPE"
            "Type 'List<T>' requires 'import type { List } from \"sound-ts\"'." sp
        if rawTypeMentionsEff (tctx.capTypeEnv.map (·.1)) elem then
          elabFail fp (if tctx.inPredFn then "E_EFF_IN_PRED" else "E_EFF_IN_PURE")
            "'Eff', 'Capability', and 'Resource' cannot appear inside 'List<T>' / 'readonly T[]' (first-order data only)." sp
        let elemRef ← resolveRawType fp tctx sp elem
        pure ⟨.plain (.list elemRef.erased.opt elemRef.erased.base),
              ⟨.list elemRef.erased.opt elemRef.base elemRef.optRefs [], []⟩⟩
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          elabFail fp "E_DUPLICATE_FIELD" "Duplicate field name in record type." sp
        let resolved ← resolveRawTypeFields fp tctx sp fs
        let ⟨rfs, rrfs⟩ := listToRefFields (sortFields resolved)
        pure ⟨.plain (.record rfs), ⟨.record rrfs [], []⟩⟩
    | .refined base ensPred? reqPred? => do
        if rawTypeMentionsEff (tctx.capTypeEnv.map (·.1)) base then
          elabFail fp "E_EFF_IN_PRED"
            "Algebraic effects ('Eff' / 'Capability' / 'Resource') cannot be refined with 'Refined<...>'." sp
        if reqPred?.isSome then
          elabFail fp "E_CONTRACT_TYPE_MISMATCH"
            "Value refinement 'Refined<T, typeof pred>' takes only 2 arguments (precondition '_Req' is only valid on function types)." sp
        let some ensPred := ensPred?
          | elabFail fp "E_CONTRACT_TYPE_MISMATCH"
              "Value refinement 'Refined<T, typeof pred>' requires a predicate ('undefined' is only valid on precondition-only function types)." sp
        let baseRef ← resolveRawType fp tctx sp base
        match tctx.predRes? with
        | none => pure baseRef
        | some pr =>
            match lookupAssoc pr.predScope ensPred with
            | none => refPredCheckError fp ensPred pr.invalidPredInfo sp
            | some entry =>
                if hEq : entry.carrierTy = baseRef.erased then
                  pure (baseRef.addRef (hEq ▸ entry.predRef))
                else
                  elabFail fp "E_CONTRACT_TYPE_MISMATCH"
                    s!"Refinement predicate '{ensPred}' expects '{entry.carrierTy.pretty}', got '{baseRef.erased.pretty}'." sp
    | .fnType _ _ =>
        elabFail fp "E_FIRST_ORDER"
          "First-order types only: function types cannot appear inside data types, fields, or parameters." sp
    | .union members =>
        if members.length < 2 then
          elabFail fp "E_UNSUPPORTED_UNION" "Union type requires at least 2 members." sp
        else
          let undefs := members.filter isUndefRaw
          if undefs.any rawTypeUsesData && !tctx.hasDataImport then
            elabFail fp "E_UNKNOWN_TYPE"
              "Type helper 'Data<T>' requires 'import type { Data } from \"sound-ts\"'." sp
          else
            let nonUndefs := members.filter (fun m => !isUndefRaw m)
            have hFilt : sizeOf nonUndefs ≤ sizeOf members := sizeOf_filter_le _ members
            match undefs.length, nonUndefs, hFilt with
          | _, [], _ =>
              elabFail fp "E_UNDEF_ALONE" "'undefined' is only allowed as 'T | undefined'." sp
          | 0, _, _ => do
              if members.any isRawStrLit || members.all (isRawStrEnumMember tctx) then
                let b ← buildStrEnumUnion fp tctx sp members
                pure (RefDataTy.plain (.plain b))
              else
                let resolvedMembers ← resolveRawUnionMembers fp tctx sp members
                let ⟨ub, urb⟩ ← buildDiscUnion fp sp resolvedMembers
                pure ⟨.plain ub, ⟨urb, []⟩⟩
          | 1, [other], hF => do
              have : sizeOf other < 1 + sizeOf members := by
                have h1 : sizeOf other < sizeOf [other] := by simp; omega
                omega
              let τ ← resolveRawType fp tctx sp other
              match τ with
              | ⟨⟨true, _⟩, _⟩ =>
                  elabFail fp "E_NESTED_OPTIONAL" "Nested optional '(T | undefined) | undefined' is not allowed." sp
              | ⟨⟨false, b⟩, ⟨rb, _⟩⟩ =>
                  pure ⟨.optional b, ⟨rb, []⟩⟩
          | 1, m₁ :: m₂ :: rest, hF => do
              let ms := m₁ :: m₂ :: rest
              if ms.any isRawStrLit || ms.all (isRawStrEnumMember tctx) then
                let b ← buildStrEnumUnion fp tctx sp ms
                pure (RefDataTy.plain (.optional b))
              else
                have : sizeOf (m₁ :: m₂ :: rest) < 1 + sizeOf members := by omega
                let resolvedMembers ← resolveRawUnionMembers fp tctx sp (m₁ :: m₂ :: rest)
                let ⟨ub, urb⟩ ← buildDiscUnion fp sp resolvedMembers
                pure ⟨.optional ub, ⟨urb, []⟩⟩
          | _ + 2, _, _ =>
              elabFail fp "E_NESTED_OPTIONAL" "Nested optional '(T | undefined) | undefined' is not allowed." sp
  termination_by t => sizeOf t

  def resolveRawTypeFields {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span) :
      List (String × RawType) → ElabM (List (String × RefDataTy pol))
    | [] => pure []
    | (k, t) :: rest => do
        checkValidFieldName fp k sp
        let τ ← resolveRawType fp tctx sp t
        let rs ← resolveRawTypeFields fp tctx sp rest
        pure ((k, τ) :: rs)
  termination_by fs => sizeOf fs

  def resolveRawVariantFields {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span) :
      List (String × RawType) → ElabM (List (String × RefVariantFieldTy pol))
    | [] => pure []
    | (k, t) :: rest => do
        checkValidFieldName fp k sp
        let vt ← match unwrapRawData t with
          | .strLit val => do
              if rawTypeUsesData t then
                checkDataImport fp tctx.hasDataImport sp
              pure (.strLit val)
          | _ =>
              pure (.data (← resolveRawType fp tctx sp t))
        let rs ← resolveRawVariantFields fp tctx sp rest
        pure ((k, vt) :: rs)
  termination_by fs => sizeOf fs

  def resolveRawUnionMembers {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span) :
      List RawType → ElabM (List (List (String × RefVariantFieldTy pol)))
    | [] => pure []
    | .data inner :: rest => do
        checkDataImport fp tctx.hasDataImport sp
        resolveRawUnionMembers fp tctx sp (inner :: rest)
    | m :: rest => do
        let mFs ← match m with
          | .record fs =>
              if hasDuplicateNames (fs.map (·.1)) then
                elabFail fp "E_DUPLICATE_FIELD" "Duplicate field name in union variant record." sp
              resolveRawVariantFields fp tctx sp fs
          | .ref name =>
              match lookupAssoc tctx.varEnv name with
              | some vfs => pure vfs
              | none =>
                  match lookupAssoc tctx.typeEnv name with
                  | some ⟨⟨false, .record _⟩, ⟨.record rfs refs, _⟩⟩ =>
                      if !refs.isEmpty then
                        elabFail fp "E_UNSUPPORTED_UNION"
                          s!"Discriminated union member '{name}' cannot have a top-level record refinement." sp
                      else
                        pure (refFieldsToVariantList rfs)
                  | some τ =>
                      elabFail fp "E_UNSUPPORTED_UNION"
                        s!"Discriminated union member '{name}' has non-record type '{τ.erased.pretty}' (nested unions without 'undefined' are not allowed)." sp
                  | none =>
                      if tctx.pass1Names.contains name then
                        elabFail fp "E_REFINEMENT_CYCLE"
                          s!"Type '{name}' is referenced before its declaration in source order." sp
                      else
                        elabFail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
          | .inferShape shapeName =>
              match lookupAssoc tctx.shapeScope shapeName with
              | some si =>
                  match si.ty with
                  | ⟨⟨false, .record _⟩, ⟨.record rfs refs, _⟩⟩ =>
                      if !refs.isEmpty then
                        elabFail fp "E_UNSUPPORTED_UNION"
                          s!"Discriminated union member 'InferShape<typeof {shapeName}>' cannot have a top-level record refinement." sp
                      else
                        pure (refFieldsToVariantList rfs)
                  | _ =>
                      elabFail fp "E_UNSUPPORTED_UNION"
                        s!"Discriminated union member 'InferShape<typeof {shapeName}>' has non-record type '{si.ty.erased.pretty}'." sp
              | none =>
                  if tctx.pass1ShapeNames.contains shapeName then
                    elabFail fp "E_SHAPE_CYCLE"
                      s!"Shape '{shapeName}' is referenced before its declaration in source order." sp
                  else
                    elabFail fp "E_UNKNOWN_SHAPE"
                      s!"Unknown Shape '{shapeName}' in InferShape<typeof {shapeName}>." sp
          | _ =>
              elabFail fp "E_UNSUPPORTED_UNION"
                "Discriminated union members must be record types (or 'T | undefined' for optional types)." sp
        let rs ← resolveRawUnionMembers fp tctx sp rest
        pure (mFs :: rs)
  termination_by ms => sizeOf ms
end

private def dedupList (xs : List String) : List String :=
  (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).reverse

mutual
  /-- Unified `RawShape` resolver (data Shapes only; strictly rejects `Shape.cap`/`Shape.res`/`Shape.capRecord`):
      - `.eraseRefined` (Pass 1 `shapeDecl` / `Brand` / `Opaque`): erases `Shape.refined` while tracking `hasRefined` / `topRefined`.
      - `.forbidRefined reason` (`Secret`): rejects `Shape.refined` (both inline and via named `Shape` constants).
      - `.attachRefined pr` (Pass 2 `shapeDecl` / `Brand` / `Opaque` / `boundary`): attaches runtime predicates. -/
  def resolveRawShape {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (shapeScope : List (String × ShapeInfo pol))
      (capShapeScope : List (String × CapShapeInfo pol))
      (allShapeNames : List String)
      (mode : ShapePredMode pol) (sp : Span) :
      RawShape → ElabM (ShapeInfo pol)
    | .prim "string"  => pure { ty := RefDataTy.plain (.plain .str) }
    | .prim "bigint"  => pure { ty := RefDataTy.plain (.plain .big) }
    | .prim "boolean" => pure { ty := RefDataTy.plain (.plain .bool) }
    | .prim other     => elabFail fp "E_UNSUPPORTED_SHAPE" s!"Unsupported Shape '{other}' in v0.1." sp
    | .cap _ _ | .res _ _ | .capRecord _ =>
        elabFail fp "E_UNSUPPORTED_SHAPE"
          "Capability/resource shape ('Shape.cap' / 'Shape.res' / 'Shape.capRecord') cannot appear inside data Shapes, Brand, Opaque, or Secret." sp
    | .ref name =>
        match lookupAssoc shapeScope name with
        | some si =>
            if !si.isRuntime then
              elabFail fp "E_UNKNOWN_SHAPE"
                s!"Shape '{name}' was imported with 'import type' and cannot be used at runtime (use a value import)." sp
            else
              match mode with
              | .forbidRefined reason =>
                  if si.hasRefined then elabFail fp "E_INVALID_SECRET_CARRIER" reason sp
                  else pure { si with isRuntime := true }
              | _ => pure { si with isRuntime := true }
        | none =>
            if (lookupAssoc capShapeScope name).isSome then
              elabFail fp "E_UNSUPPORTED_SHAPE"
                s!"Capability/resource shape '{name}' cannot appear inside data Shapes, Brand, Opaque, or Secret." sp
            else if allShapeNames.contains name then
              elabFail fp "E_SHAPE_CYCLE"
                s!"Shape '{name}' is referenced before its declaration in source order (cyclic or forward-referenced Shapes are forbidden)." sp
            else
              elabFail fp "E_UNKNOWN_SHAPE"
                s!"Unknown runtime Shape '{name}' (must be declared earlier or value-imported; type-only imports are not values)." sp
    | .strLit lit =>
        if lit.isEmpty then
          elabFail fp "E_UNSUPPORTED_SHAPE" "Shape.literal requires a non-empty string literal." sp
        else
          pure { ty := RefDataTy.plain (.plain (.strEnum [lit])) }
    | .strEnum lits   => do
        if lits.length < 2 then
          elabFail fp "E_UNSUPPORTED_UNION" "Shape.enum requires at least 2 distinct string literals." sp
        if hasDuplicateNames lits then
          elabFail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate string literal in Shape.enum." sp
        pure { ty := RefDataTy.plain (.plain (.strEnum (sortStrings lits))) }
    | .enumUnion rawShapes => do
        if rawShapes.length < 2 then
          elabFail fp "E_UNSUPPORTED_UNION" "Shape.enumUnion requires at least 2 enum or literal Shapes." sp
        let allLits ← resolveRawShapeEnumUnion fp tagScope shapeScope capShapeScope allShapeNames mode sp rawShapes
        let deduped := sortStrings (dedupList allLits)
        if deduped.isEmpty then
          elabFail fp "E_UNSUPPORTED_UNION" "Shape.enumUnion produced an empty literal set." sp
        pure { ty := RefDataTy.plain (.plain (.strEnum deduped)) }
    | .flags inner => do
        let si ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames mode sp inner
        if si.hasRefined then
          elabFail fp "E_UNSUPPORTED_SHAPE" "Shape.flags requires an unrefined enum or literal Shape." sp
        match si.ty with
        | ⟨⟨false, .strEnum lits⟩, _⟩ =>
            for k in lits do
              checkValidFieldName fp k sp
            let boolRef : RefDataTy pol := RefDataTy.plain (.plain .bool)
            let fieldList := sortFields (lits.map fun k => (k, boolRef))
            let ⟨rfs, rrfs⟩ := listToRefFields fieldList
            pure { ty := ⟨.plain (.record rfs), ⟨.record rrfs [], []⟩⟩, hasRefined := false, topRefined := false }
        | _ =>
            elabFail fp "E_UNSUPPORTED_SHAPE"
              s!"Shape.flags requires an enum or literal Shape, got '{si.ty.erased.pretty}'." sp
    | .opt inner => do
        let res ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames mode sp inner
        match res.ty with
        | ⟨⟨true, _⟩, _⟩ =>
            elabFail fp "E_NESTED_OPTIONAL" "Nested 'Shape.opt(Shape.opt(...))' is not allowed." sp
        | ⟨⟨false, b⟩, ⟨rb, _⟩⟩ =>
            pure { ty := ⟨.optional b, ⟨rb, []⟩⟩, hasRefined := res.hasRefined, topRefined := false }
    | .list elem => do
        let elemRes ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames mode sp elem
        pure {
          ty := ⟨.plain (.list elemRes.ty.erased.opt elemRes.ty.erased.base),
                 ⟨.list elemRes.ty.erased.opt elemRes.ty.base elemRes.ty.optRefs [], []⟩⟩
          hasRefined := elemRes.hasRefined
          topRefined := false
        }
    | .secret sName =>
        match lookupAssoc tagScope sName with
        | some ⟨tag, car, .secret⟩ => pure { ty := RefDataTy.plain (.plain (.brand tag car)) }
        | _ =>
            elabFail fp "E_UNKNOWN_SECRET"
              s!"Unknown runtime secret '{sName}' in Shape.secret (type-only imports are not values)." sp
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          elabFail fp "E_DUPLICATE_FIELD" "Duplicate field name in Shape.record." sp
        let (resolved, anyRef) ← resolveRawShapeFields fp tagScope shapeScope capShapeScope allShapeNames mode sp fs
        let ⟨rfs, rrfs⟩ := listToRefFields (sortFields resolved)
        pure { ty := ⟨.plain (.record rfs), ⟨.record rrfs [], []⟩⟩, hasRefined := anyRef, topRefined := false }
    | .union disc rawVs => do
        if disc.isEmpty || disc == "__proto__" then
          elabFail fp "E_INVALID_DISCRIMINANT"
            "Shape.union discriminant must be a non-empty string (and not '__proto__')." sp
        if rawVs.length < 2 then
          elabFail fp "E_UNSUPPORTED_UNION" "Shape.union requires at least 2 variants." sp
        if hasDuplicateNames (rawVs.map (·.1)) then
          elabFail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate variant tag in Shape.union." sp
        let (resolved, anyRef) ← resolveRawShapeVariants fp tagScope shapeScope capShapeScope allShapeNames mode disc sp rawVs
        let ⟨vs, rvs⟩ := listToRefVariants (sortFields resolved)
        pure { ty := ⟨.plain (.union disc vs), ⟨.union disc rvs [], []⟩⟩, hasRefined := anyRef, topRefined := false }
    | .refined inner predName =>
        match mode with
        | .forbidRefined reason =>
            elabFail fp "E_INVALID_SECRET_CARRIER" reason sp
        | .eraseRefined => do
            let innerRes ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames .eraseRefined sp inner
            pure { ty := innerRes.ty, hasRefined := true, topRefined := true }
        | .attachRefined pr => do
            let innerRes ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames (.attachRefined pr) sp inner
            match lookupAssoc pr.predScope predName with
            | none => refPredCheckError fp predName pr.invalidPredInfo sp
            | some entry =>
                if !entry.isRuntime then
                  elabFail fp "E_UNKNOWN_VAR"
                    s!"Shape.refined predicate '{predName}' must be a runtime function in scope." sp
                else if hEq : entry.carrierTy = innerRes.ty.erased then
                  pure { ty := innerRes.ty.addRef (hEq ▸ entry.predRef), hasRefined := true, topRefined := true }
                else
                  elabFail fp "E_CONTRACT_TYPE_MISMATCH"
                    s!"Shape.refined predicate '{predName}' expects '{entry.carrierTy.pretty}', got '{innerRes.ty.erased.pretty}'." sp

  def resolveRawShapeEnumUnion {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (shapeScope : List (String × ShapeInfo pol))
      (capShapeScope : List (String × CapShapeInfo pol))
      (allShapeNames : List String)
      (mode : ShapePredMode pol) (sp : Span) :
      List RawShape → ElabM (List String)
    | [] => pure []
    | s :: rest => do
        let si ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames mode sp s
        if si.hasRefined then
          elabFail fp "E_UNSUPPORTED_SHAPE" "Shape.enumUnion requires unrefined enum or literal Shapes." sp
        match si.ty with
        | ⟨⟨false, .strEnum lits⟩, _⟩ =>
            let tailLits ← resolveRawShapeEnumUnion fp tagScope shapeScope capShapeScope allShapeNames mode sp rest
            pure (lits ++ tailLits)
        | _ =>
            elabFail fp "E_UNSUPPORTED_SHAPE"
              s!"Shape.enumUnion arguments must be enum or literal Shapes, got '{si.ty.erased.pretty}'." sp

  def resolveRawShapeFields {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (shapeScope : List (String × ShapeInfo pol))
      (capShapeScope : List (String × CapShapeInfo pol))
      (allShapeNames : List String)
      (mode : ShapePredMode pol) (sp : Span) :
      List (String × RawShape) → ElabM (List (String × RefDataTy pol) × Bool)
    | [] => pure ([], false)
    | (k, s) :: rest => do
        checkValidFieldName fp k sp
        let si ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames mode sp s
        let (rs, restRef) ← resolveRawShapeFields fp tagScope shapeScope capShapeScope allShapeNames mode sp rest
        pure ((k, si.ty) :: rs, si.hasRefined || restRef)

  def resolveRawShapeVariants {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (shapeScope : List (String × ShapeInfo pol))
      (capShapeScope : List (String × CapShapeInfo pol))
      (allShapeNames : List String)
      (mode : ShapePredMode pol)
      (disc : String) (sp : Span) :
      List (String × RawShape) →
      ElabM (List (String × Σ fs : List (String × Bool × BaseTy), RefFields pol fs) × Bool)
    | [] => pure ([], false)
    | (tag, vShape) :: rest => do
        checkValidFieldName fp tag sp
        let si ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames mode sp vShape
        if si.topRefined then
          elabFail fp "E_UNSUPPORTED_SHAPE"
            s!"Shape.union variant '{tag}' must be a plain Shape.record(...) (not top-level Shape.refined)." sp
        match si.ty with
        | ⟨⟨false, .record fs⟩, ⟨.record rfs _, _⟩⟩ =>
            if (fs.map (·.1)).contains disc then
              elabFail fp "E_DUPLICATE_FIELD"
                s!"Shape.union variant '{tag}' payload cannot shadow discriminant field '{disc}'." sp
            let (rs, restRef) ← resolveRawShapeVariants fp tagScope shapeScope capShapeScope allShapeNames mode disc sp rest
            pure ((tag, ⟨fs, rfs⟩) :: rs, si.hasRefined || restRef)
        | _ =>
            elabFail fp "E_UNSUPPORTED_SHAPE"
              s!"Shape.union variant '{tag}' must be a Shape.record(...)." sp
end

mutual
  /-- Capability/resource `RawShape` resolver (`Shape.cap`, `Shape.res`, `Shape.capRecord`, or named cap shape ref). -/
  def resolveRawCapShape {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (shapeScope : List (String × ShapeInfo pol))
      (capShapeScope : List (String × CapShapeInfo pol))
      (allShapeNames : List String)
      (mode : ShapePredMode pol) (sp : Span) :
      RawShape → ElabM (CapShapeInfo pol)
    | .cap capName resRaw => do
        if capName.isEmpty then
          elabFail fp "E_INVALID_CAP_NAME" "Shape.cap name must be a non-empty string literal." sp
        let resInfo ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames mode sp resRaw
        pure { shape := .cap capName resInfo.ty }
    | .res resName handleRaw => do
        if resName.isEmpty then
          elabFail fp "E_INVALID_CAP_NAME" "Shape.res name must be a non-empty string literal." sp
        let handleInfo ← resolveRawShape fp tagScope shapeScope capShapeScope allShapeNames mode sp handleRaw
        pure { shape := .res resName handleInfo.ty }
    | .capRecord fs => do
        if fs.isEmpty then
          elabFail fp "E_UNSUPPORTED_SHAPE" "Shape.capRecord cannot be empty." sp
        if hasDuplicateNames (fs.map (·.1)) then
          elabFail fp "E_DUPLICATE_FIELD" "Duplicate field name in Shape.capRecord." sp
        let resolved ← resolveRawCapShapeFields fp tagScope shapeScope capShapeScope allShapeNames mode sp fs
        pure { shape := .capRecord (sortFields resolved) }
    | .ref name =>
        match lookupAssoc capShapeScope name with
        | some csi =>
            if !csi.isRuntime then
              elabFail fp "E_UNKNOWN_SHAPE"
                s!"Capability/resource Shape '{name}' was imported with 'import type' and cannot be used at runtime (use a value import)." sp
            else pure { csi with isRuntime := true }
        | none =>
            if (lookupAssoc shapeScope name).isSome then
              elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
                s!"Data Shape '{name}' cannot be used for a capability/resource parameter; use Shape.cap / Shape.res / Shape.capRecord." sp
            else if allShapeNames.contains name then
              elabFail fp "E_SHAPE_CYCLE"
                s!"Shape '{name}' is referenced before its declaration in source order (cyclic or forward-referenced Shapes are forbidden)." sp
            else
              elabFail fp "E_UNKNOWN_SHAPE"
                s!"Unknown runtime capability/resource Shape '{name}' (must be declared earlier or value-imported)." sp
    | _ =>
        elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
          "Expected a capability/resource Shape ('Shape.cap', 'Shape.res', or 'Shape.capRecord')." sp

  def resolveRawCapShapeFields {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (shapeScope : List (String × ShapeInfo pol))
      (capShapeScope : List (String × CapShapeInfo pol))
      (allShapeNames : List String)
      (mode : ShapePredMode pol) (sp : Span) :
      List (String × RawShape) → ElabM (List (String × ResolvedCapShape pol))
    | [] => pure []
    | (k, s) :: rest => do
        checkValidFieldName fp k sp
        let csi ← resolveRawCapShape fp tagScope shapeScope capShapeScope allShapeNames mode sp s
        let rs ← resolveRawCapShapeFields fp tagScope shapeScope capShapeScope allShapeNames mode sp rest
        pure ((k, csi.shape) :: rs)
end

/-! ## 4. Parameter & Refinement Metadata Utilities -/

def RefParams.coversRefs {pol : BoundaryPolicy} :
    ∀ {ds : List DataTy}, RefParams pol ds → RefParams pol ds → Bool
  | [], .nil, .nil => true
  | _ :: _, .cons h₁ tl₁, .cons h₂ tl₂ => h₁.coversRefs h₂ && tl₁.coversRefs tl₂

def RefParams.append {pol : BoundaryPolicy} :
    ∀ {ds₁ ds₂ : List DataTy}, RefParams pol ds₁ → RefParams pol ds₂ → RefParams pol (ds₁ ++ ds₂)
  | [], _, .nil, ys => ys
  | _ :: _, _, .cons h tl, ys => .cons h (tl.append ys)

def refListToRefParams {pol : BoundaryPolicy} :
    (ps : List (String × RefDataTy pol)) → RefParams pol (ps.map (fun p => p.2.erased))
  | [] => .nil
  | (_, τ) :: rest => .cons τ.ref (refListToRefParams rest)

def lookupBrandRefBase {pol : BoundaryPolicy}
    (refTypeEnv : List (String × RefDataTy pol)) (bName : String) (tag : Tag) (car : BaseTy) :
    RefBaseTy pol car × List (PredRef pol (.box tag car.toRTy)) :=
  match lookupAssoc refTypeEnv bName with
  | some ⟨⟨false, .brand t' c'⟩, ⟨.brand _ innerRef refs, _⟩⟩ =>
      if h : t' = tag ∧ c' = car then
        (h.2 ▸ innerRef, by cases h.1; cases h.2; exact refs)
      else (RefBaseTy.plain car, [])
  | _ => (RefBaseTy.plain car, [])

def pinRefVariantList {pol : BoundaryPolicy} (modIdx : Nat) :
    List (String × RefVariantFieldTy pol) → List (String × RefVariantFieldTy pol)
  | [] => []
  | (k, .strLit s) :: rest => (k, .strLit s) :: pinRefVariantList modIdx rest
  | (k, .data τ) :: rest => (k, .data (τ.pinSelf modIdx)) :: pinRefVariantList modIdx rest

def variantListHasRefs {pol : BoundaryPolicy} :
    List (String × RefVariantFieldTy pol) → Bool
  | [] => false
  | (_, .strLit _) :: rest => variantListHasRefs rest
  | (_, .data τ) :: rest => τ.hasRefs || variantListHasRefs rest

def variantListPredMods {pol : BoundaryPolicy} :
    List (String × RefVariantFieldTy pol) → List Mod
  | [] => []
  | (_, .strLit _) :: rest => variantListPredMods rest
  | (_, .data τ) :: rest => τ.predMods ++ variantListPredMods rest

def unwrapRefinedBase : RawType → RawType
  | .refined b _ _ => unwrapRefinedBase b
  | .data b        => unwrapRefinedBase b
  | t              => t

def hasRefinedReq : RawType → Bool
  | .refined b _ req? => req?.isSome || hasRefinedReq b
  | .data b           => hasRefinedReq b
  | _                 => false

def checkBoundaryRefMatch {pol : BoundaryPolicy} (fp pName : String) (sp : Span)
    (shapeRef annRef : RefDataTy pol) : ElabM Unit := do
  if hEq : annRef.erased = shapeRef.erased then
    let annOnShape : RefOf pol shapeRef.erased := hEq ▸ annRef.ref
    if !shapeRef.ref.coversRefs annOnShape then
      elabFail fp "E_BOUNDARY_UNREFINED_SHAPE"
        s!"Boundary parameter '{pName}' has refined type requiring predicate(s) not validated by Shape.refined(...)." sp
  else
    elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
      s!"Boundary parameter '{pName}' annotation '{annRef.erased.pretty}' does not match Shape '{shapeRef.erased.pretty}'." sp

def resolveRefParams {brands : List BrandMeta} (env : ElabEnv brands)
    (isBoundary : Bool) (sp : Span) :
    List RawParam → ElabM (List (String × RefDataTy (projectPol brands)))
  | [] => pure []
  | p :: rest => do
      let tctx := env.typeResCtx
      let τ ← match isBoundary, p.shape?, p.ty? with
        | true, some rawShape, optTy => do
            let shapeInfo ← resolveRawShape env.fp env.tagScope env.shapeScope env.capShapeScope env.pass1ShapeNames
              (.attachRefined env.predResolver) sp rawShape
            let shapeRef := shapeInfo.ty
            if let some rawAnn := optTy then
              let annRef ← resolveRawType env.fp tctx sp rawAnn
              checkBoundaryRefMatch env.fp p.name sp shapeRef annRef
            if let some rawRhs := p.rhsTy? then
              let rhsRef ← resolveRawType env.fp tctx sp rawRhs
              checkBoundaryRefMatch env.fp p.name sp shapeRef rhsRef
            pure shapeRef
        | false, none, some rawTy => do
            let lhsRef ← resolveRawType env.fp tctx sp rawTy
            if let some rawRhs := p.rhsTy? then
              let rhsRef ← resolveRawType env.fp tctx sp rawRhs
              if hEq : rhsRef.erased = lhsRef.erased then
                let rhsOnLhs : RefOf (projectPol brands) lhsRef.erased := hEq ▸ rhsRef.ref
                if !(lhsRef.ref.coversRefs rhsOnLhs && rhsOnLhs.coversRefs lhsRef.ref) then
                  elabFail env.fp "E_TYPE_MISMATCH"
                    s!"Arrow parameter '{p.name}' refinement annotation does not match function type." sp
              else
                elabFail env.fp "E_TYPE_MISMATCH"
                  s!"Arrow parameter '{p.name}' type '{rhsRef.erased.pretty}' does not match expected '{lhsRef.erased.pretty}'." sp
            pure lhsRef
        | _, _, _ => elabFail env.fp "E_SYNTAX" s!"Invalid parameter specification for '{p.name}'." sp
      pure ((p.name, τ) :: (← resolveRefParams env isBoundary sp rest))

/-! ## 5. Algebraic Effect Type Resolvers (`CapRow`, `Capability`, `Resource`, `Eff`) -/

private def checkEffImport (fp : String) (hasEffImport : Bool) (sp : Span) : ElabM Unit :=
  if !hasEffImport then
    elabFail fp "E_UNKNOWN_TYPE" "'Eff<Cap, A>' requires importing 'Eff' from \"sound-ts\"." sp
  else pure ()

private def checkCapImport (fp : String) (hasCapImport : Bool) (sp : Span) : ElabM Unit :=
  if !hasCapImport then
    elabFail fp "E_UNKNOWN_TYPE"
      "'Capability<Cap, Arg, Res>' requires 'import type { Capability } from \"sound-ts\"'." sp
  else pure ()

private def checkResImport (fp : String) (hasResImport : Bool) (sp : Span) : ElabM Unit :=
  if !hasResImport then
    elabFail fp "E_UNKNOWN_TYPE"
      "'Resource<Res, Arg, Handle>' requires 'import type { Resource } from \"sound-ts\"'." sp
  else pure ()

private def collectCapRowNames {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span) :
    (t : RawType) → ElabM (List String)
  | .prim "never" => pure []
  | .strLit s => do
      if s.isEmpty then
        elabFail fp "E_INVALID_CAP_NAME" "Capability/resource name must be a non-empty string literal." sp
      else pure [s]
  | .data inner => do
      checkDataImport fp tctx.hasDataImport sp
      collectCapRowNames fp tctx sp inner
  | .ref name =>
      match lookupAssoc tctx.typeEnv name with
      | some ⟨⟨false, .strEnum ls⟩, _⟩ => pure ls
      | _ => elabFail fp "E_UNKNOWN_TYPE" s!"Capability row must be string literals or 'never', got '{name}'." sp
  | .union ms => collectCapRowList fp tctx sp ms
  | _ => elabFail fp "E_UNSUPPORTED_TYPE" "Capability row in 'Eff<CapRow, Ret>' must be string literals (e.g. '\"log\" | \"db\"') or 'never'." sp
termination_by t => sizeOf t
where
  collectCapRowList (fp : String) (tctx : TypeResCtx pol) (sp : Span) :
      (ms : List RawType) → ElabM (List String)
    | [] => pure []
    | m :: rest => do
        let h ← collectCapRowNames fp tctx sp m
        let tl ← collectCapRowList fp tctx sp rest
        pure (h ++ tl)
  termination_by ms => sizeOf ms

def resolveCapRow {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span)
    (rawRow : RawType) : ElabM (List String) := do
  let names ← collectCapRowNames fp tctx sp rawRow
  pure (dedupList names)

def resolveEffReturn {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span)
    (rawRet : RawType) : ElabM (Option (List String × RefDataTy pol)) :=
  match unwrapRawData rawRet with
  | .eff capRowRaw retRaw => do
      if rawTypeUsesData rawRet then
        checkDataImport fp tctx.hasDataImport sp
      checkEffImport fp tctx.hasEffImport sp
      let capNames ← resolveCapRow fp tctx sp capRowRaw
      let retRef ← resolveRawType fp tctx sp retRaw
      pure (some (capNames, retRef))
  | _ => pure none

mutual
  def resolveCapType {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span) :
      (t : RawType) → ElabM (ResolvedCapType pol)
    | .data inner => do
        checkDataImport fp tctx.hasDataImport sp
        resolveCapType fp tctx sp inner
    | .capability nameRaw argRaw resRaw => do
        checkCapImport fp tctx.hasCapImport sp
        let capName ← match unwrapRawData nameRaw with
          | .strLit s =>
              if s.isEmpty then
                elabFail fp "E_INVALID_CAP_NAME" "Capability name must be a non-empty string literal." sp
              else pure s
          | _ => elabFail fp "E_INVALID_CAP_NAME" "Capability first type argument must be a string literal name." sp
        let argRef ← resolveRawType fp tctx sp argRaw
        let resRef ← resolveRawType fp tctx sp resRaw
        pure (.cap capName argRef resRef)
    | .resource nameRaw argRaw handleRaw => do
        checkResImport fp tctx.hasResImport sp
        let resName ← match unwrapRawData nameRaw with
          | .strLit s =>
              if s.isEmpty then
                elabFail fp "E_INVALID_CAP_NAME" "Resource name must be a non-empty string literal." sp
              else pure s
          | _ => elabFail fp "E_INVALID_CAP_NAME" "Resource first type argument must be a string literal name." sp
        let argRef ← resolveRawType fp tctx sp argRaw
        let handleRef ← resolveRawType fp tctx sp handleRaw
        pure (.res resName argRef handleRef)
    | .record fs => do
        if fs.isEmpty then
          elabFail fp "E_UNSUPPORTED_TYPE" "Capability record cannot be empty." sp
        if hasDuplicateNames (fs.map (·.1)) then
          elabFail fp "E_DUPLICATE_FIELD" "Duplicate field name in capability record." sp
        let resolved ← resolveCapFields fp tctx sp fs
        pure (.capRecord (sortFields resolved))
    | .ref name =>
        match lookupAssoc tctx.capTypeEnv name with
        | some c => pure c
        | none =>
            elabFail fp "E_UNKNOWN_TYPE" s!"Unknown capability/resource type '{name}'." sp
    | _ =>
        elabFail fp "E_UNSUPPORTED_TYPE"
          "Expected 'Capability<...>', 'Resource<...>', or a capability record type." sp
  termination_by t => sizeOf t

  private def resolveCapFields {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span) :
      (fs : List (String × RawType)) → ElabM (List (String × ResolvedCapType pol))
    | [] => pure []
    | (k, t) :: rest => do
        checkValidFieldName fp k sp
        let c ← resolveCapType fp tctx sp t
        let rs ← resolveCapFields fp tctx sp rest
        pure ((k, c) :: rs)
  termination_by fs => sizeOf fs
end

private def refDataEq {pol : BoundaryPolicy} (a b : RefDataTy pol) : Bool :=
  if h : a.erased = b.erased then
    let bOnA : RefOf pol a.erased := h ▸ b.ref
    a.ref.coversRefs bOnA && bOnA.coversRefs a.ref
  else false

mutual
  def ResolvedCapType.equiv {pol : BoundaryPolicy} :
      ResolvedCapType pol → ResolvedCapType pol → Bool
    | .cap n₁ a₁ r₁, .cap n₂ a₂ r₂ => n₁ == n₂ && refDataEq a₁ a₂ && refDataEq r₁ r₂
    | .res n₁ a₁ h₁, .res n₂ a₂ h₂ => n₁ == n₂ && refDataEq a₁ a₂ && refDataEq h₁ h₂
    | .capRecord fs₁, .capRecord fs₂ => capFieldsEquiv fs₁ fs₂
    | _, _ => false

  private def capFieldsEquiv {pol : BoundaryPolicy} :
      List (String × ResolvedCapType pol) → List (String × ResolvedCapType pol) → Bool
    | [], [] => true
    | (k₁, c₁) :: t₁, (k₂, c₂) :: t₂ => k₁ == k₂ && c₁.equiv c₂ && capFieldsEquiv t₁ t₂
    | _, _ => false
end

mutual
  def checkBoundaryCapShapeMatch {pol : BoundaryPolicy} (fp pName : String) (sp : Span) :
      ResolvedCapShape pol → ResolvedCapType pol → ElabM Unit
    | .cap sName sResRef, .cap tName _ tResRef => do
        if sName != tName then
          elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
            s!"Boundary capability parameter '{pName}': Shape.cap name '{sName}' does not match Capability<\"{tName}\", ...>." sp
        checkBoundaryRefMatch fp s!"{pName} (capability '{tName}' response)" sp sResRef tResRef
    | .res sName sHandleRef, .res tName _ tHandleRef => do
        if sName != tName then
          elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
            s!"Boundary resource parameter '{pName}': Shape.res name '{sName}' does not match Resource<\"{tName}\", ...>." sp
        checkBoundaryRefMatch fp s!"{pName} (resource '{tName}' handle)" sp sHandleRef tHandleRef
    | .capRecord sFs, .capRecord tFs =>
        checkBoundaryCapRecordFieldsMatch fp pName sp sFs tFs
    | .cap sName _, .res tName _ _ =>
        elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
          s!"Boundary parameter '{pName}': expected Shape.res(\"{tName}\", ...) for Resource, got Shape.cap(\"{sName}\", ...)." sp
    | .res sName _, .cap tName _ _ =>
        elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
          s!"Boundary parameter '{pName}': expected Shape.cap(\"{tName}\", ...) for Capability, got Shape.res(\"{sName}\", ...)." sp
    | _, _ =>
        elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
          s!"Boundary capability/resource parameter '{pName}' Shape kind does not match parameter type." sp

  private def checkBoundaryCapRecordFieldsMatch {pol : BoundaryPolicy} (fp pName : String) (sp : Span) :
      List (String × ResolvedCapShape pol) → List (String × ResolvedCapType pol) → ElabM Unit
    | [], [] => pure ()
    | (sk, sc) :: sRest, (tk, tc) :: tRest => do
        if sk != tk then
          elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
            s!"Boundary capability record '{pName}' fields do not match Shape.capRecord (mismatch at '{sk}' vs '{tk}')." sp
        checkBoundaryCapShapeMatch fp s!"{pName}.{sk}" sp sc tc
        checkBoundaryCapRecordFieldsMatch fp pName sp sRest tRest
    | _, _ =>
        elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
          s!"Boundary capability record '{pName}' field count does not match Shape.capRecord." sp
end

private def resolveEffParamsAux {brands : List BrandMeta} (env : ElabEnv brands)
    (isBoundary seenCap : Bool) (sp : Span) :
    List RawParam →
    ElabM (List (String × RefDataTy (projectPol brands)) ×
           List (String × ResolvedCapType (projectPol brands)))
  | [] => pure ([], [])
  | p :: rest => do
      let tctx := env.typeResCtx
      let capNames := env.capTypeEnv.map (·.1)
      let capShapeNames := env.capShapeScope.map (·.1)
      if isBoundary then
        match p.shape? with
        | none =>
            match p.ty? with
            | some rawTy =>
                if isCapRawType capNames rawTy then
                  elabFail env.fp "E_BOUNDARY_TYPE_MISMATCH"
                    s!"Boundary effectful capability/resource parameter '{p.name}' requires a matching Shape.cap / Shape.res / Shape.capRecord descriptor in boundary([shapes...], ...)." sp
                else
                  elabFail env.fp "E_BOUNDARY_TYPE_MISMATCH"
                    s!"Boundary effectful data parameter '{p.name}' requires a matching Shape in boundary([shapes...], ...); all data parameters must precede capability parameters." sp
            | none =>
                elabFail env.fp "E_BOUNDARY_TYPE_MISMATCH"
                  s!"Boundary effectful parameter '{p.name}' requires a matching Shape in boundary([shapes...], ...)." sp
        | some rawShape =>
            let annIsCap := match p.ty? with | some t => isCapRawType capNames t | none => false
            let rhsIsCap := match p.rhsTy? with | some t => isCapRawType capNames t | none => false
            let shapeIsCap := isCapRawShape capShapeNames rawShape
            if annIsCap || rhsIsCap then
              let some rawTy := p.ty?
                | elabFail env.fp "E_SYNTAX"
                    s!"Boundary capability/resource parameter '{p.name}' requires an explicit Capability/Resource type annotation." sp
              if !isCapRawType capNames rawTy then
                elabFail env.fp "E_TYPE_MISMATCH"
                  s!"Arrow parameter '{p.name}' must match capability/resource type." sp
              let capShapeInfo ← resolveRawCapShape env.fp env.tagScope env.shapeScope env.capShapeScope
                env.pass1ShapeNames (.attachRefined env.predResolver) sp rawShape
              let capTy ← resolveCapType env.fp tctx sp rawTy
              if let some rawRhs := p.rhsTy? then
                if !isCapRawType capNames rawRhs then
                  elabFail env.fp "E_TYPE_MISMATCH"
                    s!"Arrow parameter '{p.name}' must match capability/resource type." sp
                let rhsCap ← resolveCapType env.fp tctx sp rawRhs
                if !capTy.equiv rhsCap then
                  elabFail env.fp "E_TYPE_MISMATCH"
                    s!"Arrow capability parameter '{p.name}' does not match function type." sp
              checkBoundaryCapShapeMatch env.fp p.name sp capShapeInfo.shape capTy
              let (restData, restCaps) ← resolveEffParamsAux env true true sp rest
              pure (restData, (p.name, capTy) :: restCaps)
            else if shapeIsCap then
              if p.ty?.isNone then
                elabFail env.fp "E_SYNTAX"
                  s!"Boundary capability/resource parameter '{p.name}' with Shape.cap/Shape.res/Shape.capRecord requires an explicit Capability/Resource type annotation." sp
              else
                elabFail env.fp "E_BOUNDARY_TYPE_MISMATCH"
                  s!"Boundary parameter '{p.name}' has a capability/resource Shape but a non-capability type annotation." sp
            else
              if seenCap then
                elabFail env.fp "E_BOUNDARY_TYPE_MISMATCH"
                  s!"Boundary effectful data parameter '{p.name}' must precede capability/resource parameters." sp
              let shapeInfo ← resolveRawShape env.fp env.tagScope env.shapeScope env.capShapeScope
                env.pass1ShapeNames (.attachRefined env.predResolver) sp rawShape
              let shapeRef := shapeInfo.ty
              if let some rawAnn := p.ty? then
                let annRef ← resolveRawType env.fp tctx sp rawAnn
                checkBoundaryRefMatch env.fp p.name sp shapeRef annRef
              if let some rawRhs := p.rhsTy? then
                let rhsRef ← resolveRawType env.fp tctx sp rawRhs
                checkBoundaryRefMatch env.fp p.name sp shapeRef rhsRef
              let (restData, restCaps) ← resolveEffParamsAux env true false sp rest
              pure ((p.name, shapeRef) :: restData, restCaps)
      else
        let some rawTy := p.ty?
          | elabFail env.fp "E_SYNTAX" s!"Parameter '{p.name}' requires an explicit type annotation." sp
        if isCapRawType capNames rawTy then
          let capTy ← resolveCapType env.fp tctx sp rawTy
          if let some rawRhs := p.rhsTy? then
            if !isCapRawType capNames rawRhs then
              elabFail env.fp "E_TYPE_MISMATCH"
                s!"Arrow parameter '{p.name}' must match capability/resource type." sp
            let rhsCap ← resolveCapType env.fp tctx sp rawRhs
            if !capTy.equiv rhsCap then
              elabFail env.fp "E_TYPE_MISMATCH"
                s!"Arrow capability parameter '{p.name}' does not match function type." sp
          let (restData, restCaps) ← resolveEffParamsAux env false true sp rest
          pure (restData, (p.name, capTy) :: restCaps)
        else
          let dataTy ← resolveRawType env.fp tctx sp rawTy
          if let some rawRhs := p.rhsTy? then
            let rhsRef ← resolveRawType env.fp tctx sp rawRhs
            if !refDataEq dataTy rhsRef then
              elabFail env.fp "E_TYPE_MISMATCH"
                s!"Arrow parameter '{p.name}' annotation does not match function type." sp
          let (restData, restCaps) ← resolveEffParamsAux env false seenCap sp rest
          pure ((p.name, dataTy) :: restData, restCaps)

def resolveEffParams {brands : List BrandMeta} (env : ElabEnv brands)
    (isBoundary : Bool) (sp : Span) (params : List RawParam) :
    ElabM (List (String × RefDataTy (projectPol brands)) ×
           List (String × ResolvedCapType (projectPol brands))) :=
  resolveEffParamsAux env isBoundary false sp params

end SoundTs
