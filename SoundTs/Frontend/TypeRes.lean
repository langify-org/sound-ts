import SoundTs.Model.Contract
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
  | .bin _ _ _ sp | .un _ _ sp | .obj _ sp | .prop _ _ sp | .ite _ _ _ sp
  | .call _ _ sp | .wrap _ _ sp | .unwrap _ _ sp => sp

def reservedIdents : List String :=
  ["undefined", "this", "arguments", "eval", "Brand", "Opaque", "Secret", "Shape", "boundary"]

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

/-- Parameterized type resolution environment:
    - Pass 1 uses `pol := pass1Pol`, `predRes? := none`, `pass1Names := []` (erased resolution).
    - Pass 2 uses `pol := projectPol brands`, `predRes? := some ⟨predScope, invalidPredInfo⟩`,
      `pass1Names := env.pass1TypeNames` (full refined resolution + cycle diagnostics). -/
structure TypeResCtx (pol : BoundaryPolicy) where
  typeEnv         : List (String × RefDataTy pol)
  varEnv          : List (String × List (String × RefVariantFieldTy pol))
  shapeScope      : List (String × ShapeInfo pol) := []
  predRes?        : Option (PredResolver pol) := none
  pass1Names      : List String := []
  pass1ShapeNames : List String := []
  hasDataImport   : Bool := false

structure ElabEnv (brands : List BrandMeta) where
  fp              : String
  modName         : Mod
  refTypeEnv      : List (String × RefDataTy (projectPol brands))
  refVarEnv       : List (String × List (String × RefVariantFieldTy (projectPol brands)))
  shapeScope      : List (String × ShapeInfo (projectPol brands))
  predScope       : List (String × PredScopeEntry (projectPol brands))
  invalidPredInfo : List (String × String)
  pass1TypeNames  : List String
  pass1ShapeNames : List String
  tagScope        : List (String × TagInfo)
  hasDataImport   : Bool := false

def ElabEnv.isBoundDecl {brands : List BrandMeta} (env : ElabEnv brands) (name : String) : Bool :=
  (lookupAssoc env.tagScope name).isSome || (lookupAssoc env.shapeScope name).isSome

def ElabEnv.predResolver {brands : List BrandMeta} (env : ElabEnv brands) :
    PredResolver (projectPol brands) :=
  { predScope := env.predScope, invalidPredInfo := env.invalidPredInfo }

def ElabEnv.typeResCtx {brands : List BrandMeta} (env : ElabEnv brands) :
    TypeResCtx (projectPol brands) :=
  {
    typeEnv         := env.refTypeEnv
    varEnv          := env.refVarEnv
    shapeScope      := env.shapeScope
    predRes?        := some env.predResolver
    pass1Names      := env.pass1TypeNames
    pass1ShapeNames := env.pass1ShapeNames
    hasDataImport   := env.hasDataImport
  }

/-! ## 3. Unified Parameterized Type & Shape Resolution (`RefDataTy` / `Shape.refined`) -/

def unwrapRawData : RawType → RawType
  | .data inner => unwrapRawData inner
  | t           => t

mutual
  def rawTypeUsesData : RawType → Bool
    | .data _        => true
    | .record fs     => rawFieldsUseData fs
    | .union ms      => rawListUsesData ms
    | .refined b _ _ => rawTypeUsesData b
    | .fnType ps ret => rawFieldsUseData ps || rawTypeUsesData ret
    | _              => false

  private def rawFieldsUseData : List (String × RawType) → Bool
    | []           => false
    | (_, t) :: tl => rawTypeUsesData t || rawFieldsUseData tl

  private def rawListUsesData : List RawType → Bool
    | []      => false
    | t :: tl => rawTypeUsesData t || rawListUsesData tl
end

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
        | .strLit _ =>
            elabFail fp "E_STRLIT_OUTSIDE_UNION"
              s!"String literal type on non-discriminant field '{k}' is not supported." sp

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
    | .prim other =>
        elabFail fp "E_UNSUPPORTED_TYPE" s!"Unsupported primitive type '{other}' in v0.1." sp
    | .strLit _ =>
        elabFail fp "E_STRLIT_OUTSIDE_UNION"
          "String literal types are only allowed as discriminant fields in discriminated union variants." sp
    | .ref name =>
        match lookupAssoc tctx.typeEnv name with
        | some τ => pure τ
        | none   =>
            if (lookupAssoc tctx.varEnv name).isSome then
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
            if tctx.pass1ShapeNames.contains shapeName then
              elabFail fp "E_SHAPE_CYCLE"
                s!"Shape '{shapeName}' is referenced before its declaration in source order (cyclic or forward-referenced Shapes are forbidden)." sp
            else
              elabFail fp "E_UNKNOWN_SHAPE"
                s!"Unknown Shape '{shapeName}' in InferShape<typeof {shapeName}>." sp
    | .data inner => do
        checkDataImport fp tctx.hasDataImport sp
        resolveRawType fp tctx sp inner
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          elabFail fp "E_DUPLICATE_FIELD" "Duplicate field name in record type." sp
        let resolved ← resolveRawTypeFields fp tctx sp fs
        let ⟨rfs, rrfs⟩ := listToRefFields (sortFields resolved)
        pure ⟨.plain (.record rfs), ⟨.record rrfs [], []⟩⟩
    | .refined base ensPred? reqPred? => do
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
                  | some ⟨⟨false, .record _⟩, ⟨.record rfs _, _⟩⟩ =>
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
          | _ =>
              elabFail fp "E_UNSUPPORTED_UNION"
                "Discriminated union members must be record types (or 'T | undefined' for optional types)." sp
        let rs ← resolveRawUnionMembers fp tctx sp rest
        pure (mFs :: rs)
  termination_by ms => sizeOf ms
end

mutual
  /-- Unified `RawShape` resolver:
      - `.eraseRefined` (Pass 1 `shapeDecl` / `Brand` / `Opaque`): erases `Shape.refined` while tracking `hasRefined` / `topRefined`.
      - `.forbidRefined reason` (`Secret`): rejects `Shape.refined` (both inline and via named `Shape` constants).
      - `.attachRefined pr` (Pass 2 `shapeDecl` / `Brand` / `Opaque` / `boundary`): attaches runtime predicates. -/
  def resolveRawShape {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (shapeScope : List (String × ShapeInfo pol))
      (allShapeNames : List String)
      (mode : ShapePredMode pol) (sp : Span) :
      RawShape → ElabM (ShapeInfo pol)
    | .prim "string"  => pure { ty := RefDataTy.plain (.plain .str) }
    | .prim "bigint"  => pure { ty := RefDataTy.plain (.plain .big) }
    | .prim "boolean" => pure { ty := RefDataTy.plain (.plain .bool) }
    | .prim other     => elabFail fp "E_UNSUPPORTED_SHAPE" s!"Unsupported Shape '{other}' in v0.1." sp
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
            if allShapeNames.contains name then
              elabFail fp "E_SHAPE_CYCLE"
                s!"Shape '{name}' is referenced before its declaration in source order (cyclic or forward-referenced Shapes are forbidden)." sp
            else
              elabFail fp "E_UNKNOWN_SHAPE"
                s!"Unknown runtime Shape '{name}' (must be declared earlier or value-imported; type-only imports are not values)." sp
    | .strEnum lits   => do
        if lits.length < 2 then
          elabFail fp "E_UNSUPPORTED_UNION" "Shape.enum requires at least 2 distinct string literals." sp
        if hasDuplicateNames lits then
          elabFail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate string literal in Shape.enum." sp
        pure { ty := RefDataTy.plain (.plain (.strEnum (sortStrings lits))) }
    | .opt inner => do
        let res ← resolveRawShape fp tagScope shapeScope allShapeNames mode sp inner
        match res.ty with
        | ⟨⟨true, _⟩, _⟩ =>
            elabFail fp "E_NESTED_OPTIONAL" "Nested 'Shape.opt(Shape.opt(...))' is not allowed." sp
        | ⟨⟨false, b⟩, ⟨rb, _⟩⟩ =>
            pure { ty := ⟨.optional b, ⟨rb, []⟩⟩, hasRefined := res.hasRefined, topRefined := false }
    | .secret sName =>
        match lookupAssoc tagScope sName with
        | some ⟨tag, car, .secret⟩ => pure { ty := RefDataTy.plain (.plain (.brand tag car)) }
        | _ =>
            elabFail fp "E_UNKNOWN_SECRET"
              s!"Unknown runtime secret '{sName}' in Shape.secret (type-only imports are not values)." sp
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          elabFail fp "E_DUPLICATE_FIELD" "Duplicate field name in Shape.record." sp
        let (resolved, anyRef) ← resolveRawShapeFields fp tagScope shapeScope allShapeNames mode sp fs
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
        let (resolved, anyRef) ← resolveRawShapeVariants fp tagScope shapeScope allShapeNames mode disc sp rawVs
        let ⟨vs, rvs⟩ := listToRefVariants (sortFields resolved)
        pure { ty := ⟨.plain (.union disc vs), ⟨.union disc rvs [], []⟩⟩, hasRefined := anyRef, topRefined := false }
    | .refined inner predName =>
        match mode with
        | .forbidRefined reason =>
            elabFail fp "E_INVALID_SECRET_CARRIER" reason sp
        | .eraseRefined => do
            let innerRes ← resolveRawShape fp tagScope shapeScope allShapeNames .eraseRefined sp inner
            pure { ty := innerRes.ty, hasRefined := true, topRefined := true }
        | .attachRefined pr => do
            let innerRes ← resolveRawShape fp tagScope shapeScope allShapeNames (.attachRefined pr) sp inner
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

  def resolveRawShapeFields {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (shapeScope : List (String × ShapeInfo pol))
      (allShapeNames : List String)
      (mode : ShapePredMode pol) (sp : Span) :
      List (String × RawShape) → ElabM (List (String × RefDataTy pol) × Bool)
    | [] => pure ([], false)
    | (k, s) :: rest => do
        checkValidFieldName fp k sp
        let si ← resolveRawShape fp tagScope shapeScope allShapeNames mode sp s
        let (rs, restRef) ← resolveRawShapeFields fp tagScope shapeScope allShapeNames mode sp rest
        pure ((k, si.ty) :: rs, si.hasRefined || restRef)

  def resolveRawShapeVariants {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (shapeScope : List (String × ShapeInfo pol))
      (allShapeNames : List String)
      (mode : ShapePredMode pol)
      (disc : String) (sp : Span) :
      List (String × RawShape) →
      ElabM (List (String × Σ fs : List (String × Bool × BaseTy), RefFields pol fs) × Bool)
    | [] => pure ([], false)
    | (tag, vShape) :: rest => do
        checkValidFieldName fp tag sp
        let si ← resolveRawShape fp tagScope shapeScope allShapeNames mode sp vShape
        if si.topRefined then
          elabFail fp "E_UNSUPPORTED_SHAPE"
            s!"Shape.union variant '{tag}' must be a plain Shape.record(...) (not top-level Shape.refined)." sp
        match si.ty with
        | ⟨⟨false, .record fs⟩, ⟨.record rfs _, _⟩⟩ =>
            if (fs.map (·.1)).contains disc then
              elabFail fp "E_DUPLICATE_FIELD"
                s!"Shape.union variant '{tag}' payload cannot shadow discriminant field '{disc}'." sp
            let (rs, restRef) ← resolveRawShapeVariants fp tagScope shapeScope allShapeNames mode disc sp rest
            pure ((tag, ⟨fs, rfs⟩) :: rs, si.hasRefined || restRef)
        | _ =>
            elabFail fp "E_UNSUPPORTED_SHAPE"
              s!"Shape.union variant '{tag}' must be a Shape.record(...)." sp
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
            let shapeInfo ← resolveRawShape env.fp env.tagScope env.shapeScope env.pass1ShapeNames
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

end SoundTs
