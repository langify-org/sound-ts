import SoundTs.Model.Project
import SoundTs.Frontend.Ir
import SoundTs.Frontend.TypeRes
import SoundTs.Frontend.Narrow
import SoundTs.Frontend.ElabExpr
import SoundTs.Frontend.ElabEff

/-!
  SoundTs/Frontend/Elaborate.lean
  ================================
  Thin top-level two-pass project driver from syntax-validated `RawProject` (`*.sound.ts` files)
  into a policy-checked `VerifiedProject` (defined in `SoundTs.Model.Project`):
  - Pass 1 (`pass1File`): Collect unique `BrandMeta`s (`Brand` / `Opaque`), unified `TagInfo`
            scopes (`brand owner mode` | `secret`), & type aliases in topological order using
            the unified erased mode (`predRes? := none`) of `SoundTs.Frontend.TypeRes`.
  - Pass 2 (`elabModule` / `elabDecls`): Drive `SoundTs.Frontend.ElabExpr` (`checkExpr` /
            `checkStmts` via indexed `RefTerm`s & `coerceRefTerm`) and `SoundTs.Frontend.ElabEff`
            (`elabEffStmts`), assemble `ensures`-only `ModObl`s, unified `CallObl`s, and
            machine-checked `ModContractInfo.SoundFor` proofs → `CheckedMod` → well-linked
            `ModuleDAG` (`checkProject`).

  Frontend DAG (strictly one-way, machine-checked by `scripts/audit_model.lean`):
    Ir → TypeRes → Narrow → ElabExpr → ElabEff → Elaborate

  ZERO `Lean`, `Std`, `Ts.Cst`, `Extract`, `Verify`, `Cli`.
  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Pass 1: Erased Types, Tags & Global Brand Collection -/

private structure Pass1Mod where
  file              : RawFile
  depNames          : List Mod
  typeEnv           : List (String × RefDataTy pass1Pol)
  varEnv            : List (String × List (String × RefVariantFieldTy pass1Pol))
  shapeScope        : List (String × ShapeInfo pass1Pol)
  capShapeScope     : List (String × CapShapeInfo pass1Pol) := []
  capTypeEnv        : List (String × ResolvedCapType pass1Pol) := []
  tagScope          : List (String × TagInfo)
  exportedTypes     : List (String × RefDataTy pass1Pol)
  exportedVarEnv    : List (String × List (String × RefVariantFieldTy pass1Pol))
  exportedShapes    : List (String × ShapeInfo pass1Pol)
  exportedCapShapes : List (String × CapShapeInfo pass1Pol) := []
  exportedCapTypes  : List (String × ResolvedCapType pass1Pol) := []
  exportedTags      : List (String × TagInfo)
  hasDataImport     : Bool := false
  hasListImport     : Bool := false
  hasEffImport      : Bool := false
  hasCapImport      : Bool := false
  hasResImport      : Bool := false

private def soundTsRuntimeImports : List String :=
  ["Brand", "Opaque", "Secret", "Shape", "boundary", "Eff"]

private def soundTsTypeImports : List String :=
  ["Infer", "InferShape", "UnionFromVariants", "BrandValue", "OpaqueValue", "SecretValue",
   "Refined", "Data", "List", "Eff", "Capability", "Resource"]

private def pass1File (prevMods : List Pass1Mod) (f : RawFile) :
    ElabM (Pass1Mod × List BrandMeta × List Tag) := do
  let allShapeNames : List String := f.decls.filterMap fun
    | .shapeDecl _ n _ _ => some n
    | _ => none
  let mut typeEnv : List (String × RefDataTy pass1Pol) := []
  let mut varEnv : List (String × List (String × RefVariantFieldTy pass1Pol)) := []
  let mut shapeScope : List (String × ShapeInfo pass1Pol) := []
  let mut capShapeScope : List (String × CapShapeInfo pass1Pol) := []
  let mut capTypeEnv : List (String × ResolvedCapType pass1Pol) := []
  let mut tagScope : List (String × TagInfo) := []
  let mut seenTop : List String := []
  let mut pendingCompanions : List String := []
  let mut depNames : List Mod := []
  let mut hasDataImport : Bool := false
  let mut hasListImport : Bool := false
  let mut hasEffImport : Bool := false
  let mut hasCapImport : Bool := false
  let mut hasResImport : Bool := false
  for imp in f.imports do
    if imp.isNamespace then
      elabFail f.filePath "E_NAMESPACE_IMPORT" "Namespace imports (`import * as ...`) are not allowed." imp.span
    match imp.kind with
    | "sound-ts" =>
        for n in imp.names do
          let ok :=
            if imp.typeOnly then
              soundTsTypeImports.contains n.imported || soundTsRuntimeImports.contains n.imported
            else
              soundTsRuntimeImports.contains n.imported
          if !ok then
            elabFail f.filePath "E_UNKNOWN_RUNTIME_IMPORT"
              s!"Unknown or type-only import '{n.imported}' from 'sound-ts' (types require 'import type')." imp.span
          if n.imported != n.localName then
            elabFail f.filePath "E_NO_RUNTIME_ALIAS"
              s!"Aliasing 'sound-ts' import '{n.imported} as {n.localName}' is not allowed." imp.span
          if seenTop.contains n.localName then
            elabFail f.filePath "E_SHADOWING" s!"Duplicate import binding '{n.localName}'." imp.span
          seenTop := n.localName :: seenTop
          if n.imported == "Data" then
            hasDataImport := true
          if n.imported == "List" then
            hasListImport := true
          if n.imported == "Eff" then
            hasEffImport := true
          if n.imported == "Capability" then
            hasCapImport := true
          if n.imported == "Resource" then
            hasResImport := true
    | "sound-file" =>
        if !imp.typeOnly && !depNames.contains imp.resolvedMod then
          depNames := depNames ++ [imp.resolvedMod]
        match prevMods.find? (fun pm => pm.file.modName == imp.resolvedMod) with
        | none =>
            elabFail f.filePath "E_UNKNOWN_MOD" s!"Unresolved sound module '{imp.resolvedMod}'." imp.span
        | some pm =>
            for n in imp.names do
              checkValidIdent f.filePath n.localName imp.span
              if seenTop.contains n.localName then
                elabFail f.filePath "E_SHADOWING" s!"Duplicate import binding '{n.localName}'." imp.span
              seenTop := n.localName :: seenTop
              if imp.typeOnly then
                if let some ty := lookupAssoc pm.exportedTypes n.imported then
                  typeEnv := (n.localName, ty) :: typeEnv
                else if let some vfs := lookupAssoc pm.exportedVarEnv n.imported then
                  varEnv := (n.localName, vfs) :: varEnv
                else if let some si := lookupAssoc pm.exportedShapes n.imported then
                  shapeScope := (n.localName, { si with isRuntime := false }) :: shapeScope
                else if let some csi := lookupAssoc pm.exportedCapShapes n.imported then
                  capShapeScope := (n.localName, { csi with isRuntime := false }) :: capShapeScope
                else if let some cty := lookupAssoc pm.exportedCapTypes n.imported then
                  capTypeEnv := (n.localName, cty) :: capTypeEnv
                else
                  elabFail f.filePath "E_UNKNOWN_TYPE_IMPORT"
                    s!"Module '{imp.resolvedMod}' does not export type '{n.imported}'." imp.span
              else
                if let some ti := lookupAssoc pm.exportedTags n.imported then
                  tagScope := (n.localName, ti) :: tagScope
                  if let some ty := lookupAssoc pm.exportedTypes n.imported then
                    typeEnv := (n.localName, ty) :: typeEnv
                else if let some si := lookupAssoc pm.exportedShapes n.imported then
                  shapeScope := (n.localName, { si with isRuntime := true }) :: shapeScope
                else if let some csi := lookupAssoc pm.exportedCapShapes n.imported then
                  capShapeScope := (n.localName, { csi with isRuntime := true }) :: capShapeScope
    | _ =>
        elabFail f.filePath "E_EXTERNAL_IMPORT"
          s!"Cannot import non-sound module '{imp.specifier}' inside '*.sound.ts'." imp.span
  let mut exportedTypes : List (String × RefDataTy pass1Pol) := []
  let mut exportedVarEnv : List (String × List (String × RefVariantFieldTy pass1Pol)) := []
  let mut exportedShapes : List (String × ShapeInfo pass1Pol) := []
  let mut exportedCapShapes : List (String × CapShapeInfo pass1Pol) := []
  let mut exportedCapTypes : List (String × ResolvedCapType pass1Pol) := []
  let mut exportedTags : List (String × TagInfo) := []
  let mut p1Brands : List BrandMeta := []
  let mut p1SecretTags : List Tag := []
  for decl in f.decls do
    match decl with
    | .shapeDecl exported name shape sp =>
        checkValidIdent f.filePath name sp
        if seenTop.contains name then
          elabFail f.filePath "E_SHADOWING" s!"Duplicate declaration, shape, or import '{name}'." sp
        if isCapRawShape (capShapeScope.map (·.1)) shape then
          let csi ← resolveRawCapShape f.filePath tagScope shapeScope capShapeScope allShapeNames .eraseRefined sp shape
          seenTop := name :: seenTop
          capShapeScope := (name, csi) :: capShapeScope
          if exported then
            exportedCapShapes := (name, csi) :: exportedCapShapes
        else
          let si ← resolveRawShape f.filePath tagScope shapeScope capShapeScope allShapeNames .eraseRefined sp shape
          seenTop := name :: seenTop
          shapeScope := (name, si) :: shapeScope
          if exported then
            exportedShapes := (name, si) :: exportedShapes
    | .typeAlias exported name rawTy sp =>
        checkValidIdent f.filePath name sp
        if hasRefinedReq rawTy then
          elabFail f.filePath "E_CONTRACT_TYPE_MISMATCH"
            "Value refinement 'Refined<T, typeof pred>' takes only 2 arguments (precondition '_Req' is only valid on function types)." sp
        let isCompanion := match unwrapRefinedBase rawTy with
          | .ref r => r == name && pendingCompanions.contains name
          | _ => false
        if isCompanion then
          if rawTypeUsesData rawTy then
            checkDataImport f.filePath hasDataImport sp
          pendingCompanions := pendingCompanions.filter (· != name)
          if exported && (lookupAssoc exportedTypes name).isNone then
            if let some ty := lookupAssoc typeEnv name then
              exportedTypes := (name, ty) :: exportedTypes
        else
          if seenTop.contains name then
            elabFail f.filePath "E_SHADOWING" s!"Duplicate declaration or type alias '{name}'." sp
          seenTop := name :: seenTop
          let tctx : TypeResCtx pass1Pol := {
            typeEnv := typeEnv, varEnv := varEnv, shapeScope := shapeScope,
            capShapeScope := capShapeScope, capTypeEnv := capTypeEnv,
            pass1ShapeNames := allShapeNames, hasDataImport := hasDataImport,
            hasListImport := hasListImport,
            hasEffImport := hasEffImport, hasCapImport := hasCapImport, hasResImport := hasResImport
          }
          if isCapRawType (capTypeEnv.map (·.1)) rawTy then
            let resolvedCap ← resolveCapType f.filePath tctx sp rawTy
            capTypeEnv := (name, resolvedCap) :: capTypeEnv
            if exported then exportedCapTypes := (name, resolvedCap) :: exportedCapTypes
          else
            match unwrapRawData rawTy with
            | .record fs =>
                if rawTypeUsesData rawTy then
                  checkDataImport f.filePath hasDataImport sp
                if hasStrLitField fs then
                  if hasDuplicateNames (fs.map (·.1)) then
                    elabFail f.filePath "E_DUPLICATE_FIELD" "Duplicate field name in record type." sp
                  let vfs ← resolveRawVariantFields f.filePath tctx sp fs
                  varEnv := (name, vfs) :: varEnv
                  if exported then exportedVarEnv := (name, vfs) :: exportedVarEnv
                else
                  let resolved ← resolveRawType f.filePath tctx sp rawTy
                  typeEnv := (name, resolved) :: typeEnv
                  if exported then exportedTypes := (name, resolved) :: exportedTypes
            | _ =>
                let resolved ← resolveRawType f.filePath tctx sp rawTy
                typeEnv := (name, resolved) :: typeEnv
                if exported then exportedTypes := (name, resolved) :: exportedTypes
    | .brandDecl isOpaque exported name tag shape sp =>
        checkValidIdent f.filePath name sp
        if tag.isEmpty then
          elabFail f.filePath "E_INVALID_TAG" "Brand/Opaque tag must be a non-empty string." sp
        if seenTop.contains name then
          elabFail f.filePath "E_SHADOWING" s!"Duplicate brand, opaque, secret, import, or type name '{name}'." sp
        let carrierInfo ← resolveRawShape f.filePath tagScope shapeScope capShapeScope allShapeNames .eraseRefined sp shape
        let carrierData := carrierInfo.ty.erased
        if carrierData.opt then
          elabFail f.filePath "E_OPTIONAL_CARRIER"
            s!"Brand/Opaque '{tag}' carrier cannot be optional ('T | undefined')." sp
        let mode : BrandMode := if isOpaque then .opaque else .transparent
        let bm : BrandMeta := {
          localName := name, tag := tag, owner := f.modName, mode := mode, carrier := carrierData.base
        }
        let ti : TagInfo := { tag := tag, carrier := carrierData.base, kind := .brand f.modName mode }
        let brandTy : RefDataTy pass1Pol := RefDataTy.plain (.plain (.brand tag carrierData.base))
        seenTop := name :: seenTop
        pendingCompanions := name :: pendingCompanions
        typeEnv := (name, brandTy) :: typeEnv
        tagScope := (name, ti) :: tagScope
        p1Brands := p1Brands ++ [bm]
        if exported then
          exportedTypes := (name, brandTy) :: exportedTypes
          exportedTags := (name, ti) :: exportedTags
    | .secretDecl exported name tag shape sp =>
        checkValidIdent f.filePath name sp
        if tag.isEmpty then
          elabFail f.filePath "E_INVALID_TAG" "Secret tag must be a non-empty string." sp
        if seenTop.contains name then
          elabFail f.filePath "E_SHADOWING" s!"Duplicate brand, opaque, secret, import, or type name '{name}'." sp
        let carrierInfo ← resolveRawShape f.filePath tagScope shapeScope capShapeScope allShapeNames
          (.forbidRefined s!"Secret '{tag}' carrier must be a plain primitive (Shape.str, Shape.big, or Shape.bool); Shape.refined(...) is not allowed.") sp shape
        let carrierData := carrierInfo.ty.erased
        let carrierBase ← match carrierData with
          | ⟨false, .str⟩  => pure BaseTy.str
          | ⟨false, .big⟩  => pure BaseTy.big
          | ⟨false, .bool⟩ => pure BaseTy.bool
          | _ =>
              elabFail f.filePath "E_INVALID_SECRET_CARRIER"
                s!"Secret '{tag}' carrier must be a plain primitive (Shape.str, Shape.big, or Shape.bool); got '{carrierData.pretty}'." sp
        let ti : TagInfo := { tag := tag, carrier := carrierBase, kind := .secret }
        let secretTy : RefDataTy pass1Pol := RefDataTy.plain (.plain (.brand tag carrierBase))
        seenTop := name :: seenTop
        pendingCompanions := name :: pendingCompanions
        typeEnv := (name, secretTy) :: typeEnv
        tagScope := (name, ti) :: tagScope
        p1SecretTags := p1SecretTags ++ [tag]
        if exported then
          exportedTypes := (name, secretTy) :: exportedTypes
          exportedTags := (name, ti) :: exportedTags
    | .fnDecl .. | .valDecl .. => pure ()
  pure ({
    file := f, depNames := depNames, typeEnv := typeEnv, varEnv := varEnv,
    shapeScope := shapeScope, capShapeScope := capShapeScope, capTypeEnv := capTypeEnv, tagScope := tagScope,
    exportedTypes := exportedTypes, exportedVarEnv := exportedVarEnv,
    exportedShapes := exportedShapes, exportedCapShapes := exportedCapShapes,
    exportedCapTypes := exportedCapTypes, exportedTags := exportedTags,
    hasDataImport := hasDataImport, hasListImport := hasListImport, hasEffImport := hasEffImport,
    hasCapImport := hasCapImport, hasResImport := hasResImport
  }, p1Brands, p1SecretTags)

/-! ## 2. Pass 2: Contract Resolution, Companion Ordering & `ModContractInfo.SoundFor` -/

private def projectExport {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} (target : String) :
    (es : List (String × ExportSig)) →
    Term tsPrimSig pol m Γ (exportsToRTy es) →
    Option (Σ s : ExportSig, Term tsPrimSig pol m Γ s.toRTy)
  | [], _ => none
  | (k, s) :: rest, e =>
      if k == target then some ⟨s, .fst e⟩
      else projectExport target rest (.snd e)

private structure FnScopeEntry (pol : BoundaryPolicy) (m : Mod) (impTys : List (RTy tsPrimSig)) where
  sig         : FnSig
  paramRefs   : RefParams pol sig.params
  retRef      : RefOf pol sig.ret
  hasReq      : Bool
  bodyClosed? : Option (Term tsPrimSig pol m (sig.params.map DataTy.toRTy ++ impTys) sig.ret.toRTy)

private def resolveReqPred {brands : List BrandMeta} {impTys Γ_mod : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ_mod)
    (lc : LetChain (projectPol brands) env.modName impTys Γ_mod)
    (fnScope : List (String × FnScopeEntry (projectPol brands) env.modName impTys))
    (fnName : String) (sig : FnSig) (paramRefs : RefParams (projectPol brands) sig.params)
    (reqName : String) (sp : Span) :
    ElabM (Term tsPrimSig (projectPol brands) env.modName (sig.params.map DataTy.toRTy ++ impTys) .bool) := do
  if env.effFnNames.contains reqName then
    elabFail env.fp "E_EFF_IN_PRED"
      s!"Effectful function '{reqName}' cannot be used as a precondition predicate." sp
  let some entry := lookupAssoc fnScope reqName
    | elabFail env.fp "E_UNKNOWN_FN"
        s!"Precondition predicate '{reqName}' for '{fnName}' must be declared earlier in scope." sp
  if hRet : entry.sig.ret = .plain .bool then
    if entry.sig.params.length != sig.params.length then
      elabFail env.fp "E_CONTRACT_ARITY"
        s!"Precondition '{reqName}' for '{fnName}' expects {sig.params.length} parameter(s), got {entry.sig.params.length}." sp
    else if hParams : entry.sig.params = sig.params then
      let reqRefsOnSig : RefParams (projectPol brands) sig.params := hParams ▸ entry.paramRefs
      if !paramRefs.coversRefs reqRefsOnSig then
        elabFail env.fp "E_CONTRACT_TYPE_MISMATCH"
          s!"Precondition '{reqName}' requires parameter refinements not guaranteed by '{fnName}'." sp
      else
        match entry.bodyClosed? with
        | some body =>
            have hCtx : entry.sig.params.map DataTy.toRTy ++ impTys = sig.params.map DataTy.toRTy ++ impTys := by
              rw [hParams]
            have hT : entry.sig.ret.toRTy = .bool := by rw [hRet]; rfl
            pure (hCtx ▸ hT ▸ body)
        | none =>
            match ctx.lookup reqName with
            | some ⟨.fn fSig _ _, mem⟩ =>
                if hF : fSig = entry.sig then
                  let fnTerm : Term tsPrimSig (projectPol brands) env.modName
                      (sig.params.map DataTy.toRTy ++ Γ_mod) (paramsToRTy sig.params .bool) :=
                    weakenLeftTerm (sig.params.map DataTy.toRTy)
                      (by
                        have hEq : fSig.toRTy = paramsToRTy sig.params .bool := by
                          rw [hF]; dsimp [FnSig.toRTy]; rw [hParams, hRet]; rfl
                        exact hEq ▸ .var mem)
                  let applied := applyArgTerms (ret := .plain .bool) fnTerm (buildParamVarArgs sig.params)
                  pure (lc.closeSmart (sig.params.map DataTy.toRTy) applied)
                else
                  elabFail env.fp "E_CONTRACT_SIG_MISMATCH" s!"Internal signature mismatch for '{reqName}'." sp
            | _ => elabFail env.fp "E_UNKNOWN_FN" s!"Unknown precondition function '{reqName}'." sp
    else
      elabFail env.fp "E_CONTRACT_TYPE_MISMATCH"
        s!"Precondition '{reqName}' parameter types do not match '{fnName}'." sp
  else
    elabFail env.fp "E_CONTRACT_TYPE_MISMATCH"
      s!"Precondition '{reqName}' for '{fnName}' must return 'boolean', got '{entry.sig.ret.pretty}'." sp

private def resolveEnsPred {brands : List BrandMeta} {impTys Γ_mod : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ_mod)
    (lc : LetChain (projectPol brands) env.modName impTys Γ_mod)
    (fnScope : List (String × FnScopeEntry (projectPol brands) env.modName impTys))
    (fnName : String) (sig : FnSig) (paramRefs : RefParams (projectPol brands) sig.params)
    (retRef : RefOf (projectPol brands) sig.ret) (ensName : String) (sp : Span) :
    ElabM (Term tsPrimSig (projectPol brands) env.modName
      (sig.ret.toRTy :: (sig.params.map DataTy.toRTy ++ impTys)) .bool) := do
  if env.effFnNames.contains ensName then
    elabFail env.fp "E_EFF_IN_PRED"
      s!"Effectful function '{ensName}' cannot be used as a postcondition predicate." sp
  let some entry := lookupAssoc fnScope ensName
    | elabFail env.fp "E_UNKNOWN_FN"
        s!"Postcondition predicate '{ensName}' for '{fnName}' must be declared earlier in scope." sp
  if hRet : entry.sig.ret = .plain .bool then
    if entry.sig.params.length != sig.params.length + 1 then
      elabFail env.fp "E_CONTRACT_ARITY"
        s!"Postcondition '{ensName}' for '{fnName}' expects {sig.params.length + 1} parameter(s) (args + return value), got {entry.sig.params.length}." sp
    else if hParams : entry.sig.params = sig.params ++ [sig.ret] then
      let allSigRefs : RefParams (projectPol brands) (sig.params ++ [sig.ret]) :=
        paramRefs.append (.cons retRef .nil)
      let ensRefsOnSig : RefParams (projectPol brands) (sig.params ++ [sig.ret]) :=
        hParams ▸ entry.paramRefs
      if !allSigRefs.coversRefs ensRefsOnSig then
        elabFail env.fp "E_CONTRACT_TYPE_MISMATCH"
          s!"Postcondition '{ensName}' requires parameter/return refinements not guaranteed by '{fnName}'." sp
      else
        match entry.bodyClosed? with
        | some body =>
            have hCtx : entry.sig.params.map DataTy.toRTy ++ impTys =
                sig.params.map DataTy.toRTy ++ (sig.ret.toRTy :: impTys) := by
              rw [hParams, map_append_singleton_append]
            have hT : entry.sig.ret.toRTy = .bool := by rw [hRet]; rfl
            let bodyCast : Term tsPrimSig (projectPol brands) env.modName
                (sig.params.map DataTy.toRTy ++ (sig.ret.toRTy :: impTys)) .bool :=
              hCtx ▸ hT ▸ body
            pure (bodyCast.rename (memMoveToHead (sig.params.map DataTy.toRTy)))
        | none =>
            match ctx.lookup ensName with
            | some ⟨.fn fSig _ _, mem⟩ =>
                if hF : fSig = entry.sig then
                  let extra := sig.ret.toRTy :: sig.params.map DataTy.toRTy
                  let fnTerm : Term tsPrimSig (projectPol brands) env.modName
                      (extra ++ Γ_mod) (paramsToRTy (sig.params ++ [sig.ret]) .bool) :=
                    weakenLeftTerm extra
                      (by
                        have hEq : fSig.toRTy = paramsToRTy (sig.params ++ [sig.ret]) .bool := by
                          rw [hF]; dsimp [FnSig.toRTy]; rw [hParams, hRet]; rfl
                        exact hEq ▸ .var mem)
                  let applied := applyArgTerms (ret := .plain .bool) fnTerm (buildEnsVarArgs sig.ret sig.params)
                  pure (lc.closeSmart extra applied)
                else
                  elabFail env.fp "E_CONTRACT_SIG_MISMATCH" s!"Internal signature mismatch for '{ensName}'." sp
            | _ => elabFail env.fp "E_UNKNOWN_FN" s!"Unknown postcondition function '{ensName}'." sp
    else
      elabFail env.fp "E_CONTRACT_TYPE_MISMATCH"
        s!"Postcondition '{ensName}' parameter/return types do not match '{fnName}'." sp
  else
    elabFail env.fp "E_CONTRACT_TYPE_MISMATCH"
      s!"Postcondition '{ensName}' for '{fnName}' must return 'boolean', got '{entry.sig.ret.pretty}'." sp

mutual
  private def collectRawTypePreds : (t : RawType) → List String
    | .refined base ens? req? =>
        collectRawTypePreds base ++ ens?.toList ++ req?.toList
    | .data inner => collectRawTypePreds inner
    | .list elem _ => collectRawTypePreds elem
    | .record fs => collectRawTypeFieldsPreds fs
    | .union ms => collectRawTypeListPreds ms
    | .fnType ps ret => collectRawTypeFieldsPreds ps ++ collectRawTypePreds ret
    | .eff c r => collectRawTypePreds c ++ collectRawTypePreds r
    | .capability n a r => collectRawTypePreds n ++ collectRawTypePreds a ++ collectRawTypePreds r
    | .resource n a h => collectRawTypePreds n ++ collectRawTypePreds a ++ collectRawTypePreds h
    | _ => []
  termination_by t => sizeOf t

  private def collectRawTypeFieldsPreds : (fs : List (String × RawType)) → List String
    | [] => []
    | (_, t) :: rest => collectRawTypePreds t ++ collectRawTypeFieldsPreds rest
  termination_by fs => sizeOf fs

  private def collectRawTypeListPreds : (ms : List RawType) → List String
    | [] => []
    | t :: rest => collectRawTypePreds t ++ collectRawTypeListPreds rest
  termination_by ms => sizeOf ms
end

mutual
  private def collectRawShapePreds : (s : RawShape) → List String
    | .opt inner => collectRawShapePreds inner
    | .list elem => collectRawShapePreds elem
    | .record fs => collectRawShapeFieldsPreds fs
    | .union _ vs => collectRawShapeFieldsPreds vs
    | .refined inner pred => pred :: collectRawShapePreds inner
    | .cap _ resShape => collectRawShapePreds resShape
    | .res _ handleShape => collectRawShapePreds handleShape
    | .capRecord fs => collectRawShapeFieldsPreds fs
    | _ => []
  termination_by s => sizeOf s

  private def collectRawShapeFieldsPreds : (fs : List (String × RawShape)) → List String
    | [] => []
    | (_, s) :: rest => collectRawShapePreds s ++ collectRawShapeFieldsPreds rest
  termination_by fs => sizeOf fs
end

private def collectReferencedPreds (decls : List RawDecl) : List String :=
  decls.flatMap fun
    | .shapeDecl _ _ shape _ => collectRawShapePreds shape
    | .typeAlias _ _ rawTy _ => collectRawTypePreds rawTy
    | .brandDecl _ _ _ _ shape _ => collectRawShapePreds shape
    | .secretDecl _ _ _ shape _ => collectRawShapePreds shape
    | .valDecl _ _ rawTy _ _ => collectRawTypePreds rawTy
    | .fnDecl _ _ _ ps ret _ _ fnRef? rhsRet? =>
        let pPreds := ps.flatMap fun p =>
          (p.ty?.map collectRawTypePreds |>.getD []) ++
          (p.rhsTy?.map collectRawTypePreds |>.getD []) ++
          (p.shape?.map collectRawShapePreds |>.getD [])
        let rPreds := collectRawTypePreds ret ++ (rhsRet?.map collectRawTypePreds |>.getD [])
        let fPreds := match fnRef? with
          | some (ens?, req?) => ens?.toList ++ req?.toList
          | none => []
        pPreds ++ rPreds ++ fPreds

private def checkNoEffPredRefs (fp : String) (effFnNames : List String)
    (predNames : List String) (sp : Span) : ElabM Unit := do
  for p in predNames do
    if effFnNames.contains p then
      elabFail fp "E_EFF_IN_PRED"
        s!"Effectful function '{p}' cannot be used as a refinement predicate." sp

mutual
  private def exprWrapsBrand (bName : String) : (e : RawExpr) → Bool
    | .wrap n arg _               => n == bName || exprWrapsBrand bName arg
    | .unwrap _ arg _             => exprWrapsBrand bName arg
    | .bin _ l r _                => exprWrapsBrand bName l || exprWrapsBrand bName r
    | .un _ a _                   => exprWrapsBrand bName a
    | .obj fs _                   => fieldExprsWrapsBrand bName fs
    | .arrLit els _               => exprsWrapsBrand bName els
    | .prop t _ _                 => exprWrapsBrand bName t
    | .listLen t _                => exprWrapsBrand bName t
    | .listMap t _ _ _ body _     => exprWrapsBrand bName t || stmtsWrapsBrand bName body
    | .listFilter t _ _ _ body _  => exprWrapsBrand bName t || stmtsWrapsBrand bName body
    | .listReduce t _ _ _ _ _ body init _ =>
        exprWrapsBrand bName t || exprWrapsBrand bName init || stmtsWrapsBrand bName body
    | .strStartsWith t p _        => exprWrapsBrand bName t || exprWrapsBrand bName p
    | .ite c t e _                => exprWrapsBrand bName c || exprWrapsBrand bName t || exprWrapsBrand bName e
    | .call _ args _              => exprsWrapsBrand bName args
    | .methodCall _ _ args _      => exprsWrapsBrand bName args
    | .effPure a _                => exprWrapsBrand bName a
    | .effFail r _                => exprWrapsBrand bName r
    | .effBind m _ _ body _       => exprWrapsBrand bName m || stmtsWrapsBrand bName body
    | .effPar e1 e2 _             => exprWrapsBrand bName e1 || exprWrapsBrand bName e2
    | .effBracket res arg _ _ b _ => exprWrapsBrand bName res || exprWrapsBrand bName arg || stmtsWrapsBrand bName b
    | .effDo body _               => stmtsWrapsBrand bName body
    | .effForEach t _ _ body _    => exprWrapsBrand bName t || stmtsWrapsBrand bName body
    | _                           => false
  termination_by e => sizeOf e

  private def exprsWrapsBrand (bName : String) : (es : List RawExpr) → Bool
    | [] => false
    | e :: rest => exprWrapsBrand bName e || exprsWrapsBrand bName rest
  termination_by es => sizeOf es

  private def fieldExprsWrapsBrand (bName : String) : (fs : List (String × RawExpr)) → Bool
    | [] => false
    | (_, e) :: rest => exprWrapsBrand bName e || fieldExprsWrapsBrand bName rest
  termination_by fs => sizeOf fs

  private def stmtsWrapsBrand (bName : String) : (ss : List RawStmt) → Bool
    | [] => false
    | s :: rest => stmtWrapsBrand bName s || stmtsWrapsBrand bName rest
  termination_by ss => sizeOf ss

  private def switchCasesWrapsBrand (bName : String) : (cs : List RawSwitchCase) → Bool
    | [] => false
    | ⟨_, stmts, _⟩ :: rest => stmtsWrapsBrand bName stmts || switchCasesWrapsBrand bName rest
  termination_by cs => sizeOf cs

  private def stmtWrapsBrand (bName : String) : (s : RawStmt) → Bool
    | .constDecl _ _ init _  => exprWrapsBrand bName init
    | .constYield _ _ init _ => exprWrapsBrand bName init
    | .yieldStmt e _         => exprWrapsBrand bName e
    | .ifStmt c t e _        => exprWrapsBrand bName c || stmtsWrapsBrand bName t || stmtsWrapsBrand bName e
    | .switchStmt scrut cs _ => exprWrapsBrand bName scrut || switchCasesWrapsBrand bName cs
    | .ret e _               => exprWrapsBrand bName e
    | .retYield e _          => exprWrapsBrand bName e
  termination_by s => sizeOf s
end

mutual
  private def baseContainsTag (tag : Tag) : BaseTy → Bool
    | .str | .big | .bool | .strEnum _ => false
    | .list _ e => baseContainsTag tag e
    | .brand t c => t == tag || baseContainsTag tag c
    | .record fs => fieldsContainsTag tag fs
    | .union _ vs => variantsContainsTag tag vs

  private def fieldsContainsTag (tag : Tag) : List (String × Bool × BaseTy) → Bool
    | [] => false
    | (_, _, b) :: rest => baseContainsTag tag b || fieldsContainsTag tag rest

  private def variantsContainsTag (tag : Tag) : List (String × List (String × Bool × BaseTy)) → Bool
    | [] => false
    | (_, fs) :: rest => fieldsContainsTag tag fs || variantsContainsTag tag rest
end

private def markUsedBrands (tagScope : List (String × TagInfo))
    (pending : List String) (used : List String)
    (retBase : BaseTy) (wrapsFn : String → Bool) : List String :=
  pending.foldl (fun acc bName =>
    let hitRet := match lookupAssoc tagScope bName with
      | some ti => baseContainsTag ti.tag retBase
      | none    => false
    if (hitRet || wrapsFn bName) && !acc.contains bName then bName :: acc else acc) used

private def dedupSymPairs (xs : List (String × String)) : List (String × String) :=
  (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).reverse

mutual
  private def refBasePredSyms {pol : BoundaryPolicy} : ∀ {b : BaseTy}, RefBaseTy pol b → List (String × String)
    | _, .str refs            => refs.map fun pr => (pr.predMod, pr.predName)
    | _, .big refs            => refs.map fun pr => (pr.predMod, pr.predName)
    | _, .bool refs           => refs.map fun pr => (pr.predMod, pr.predName)
    | _, .strEnum _ refs      => refs.map fun pr => (pr.predMod, pr.predName)
    | _, .list _ eb eo refs   =>
        (refs.map fun pr => (pr.predMod, pr.predName)) ++
        (eo.map fun pr => (pr.predMod, pr.predName)) ++
        refBasePredSyms eb
    | _, .record fs refs      =>
        (refs.map fun pr => (pr.predMod, pr.predName)) ++ refFieldsPredSyms fs
    | _, .union _ vs refs     =>
        (refs.map fun pr => (pr.predMod, pr.predName)) ++ refVariantsPredSyms vs
    | _, .brand _ inner refs  =>
        (refs.map fun pr => (pr.predMod, pr.predName)) ++ refBasePredSyms inner

  private def refFieldsPredSyms {pol : BoundaryPolicy} :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → List (String × String)
    | _, .nil => []
    | _, .cons _ _ hb hOpt tl =>
        (hOpt.map fun pr => (pr.predMod, pr.predName)) ++
        refBasePredSyms hb ++
        refFieldsPredSyms tl

  private def refVariantsPredSyms {pol : BoundaryPolicy} :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants pol vs → List (String × String)
    | _, .nil => []
    | _, .cons _ fs tl => refFieldsPredSyms fs ++ refVariantsPredSyms tl
end

private def refOfPredSyms {pol : BoundaryPolicy} {d : DataTy} (r : RefOf pol d) : List (String × String) :=
  (r.optRefs.map fun pr => (pr.predMod, pr.predName)) ++ refBasePredSyms r.base

private def refDataPredSyms {pol : BoundaryPolicy} (τ : RefDataTy pol) : List (String × String) :=
  refOfPredSyms τ.ref

private def refParamsPredSyms {pol : BoundaryPolicy} :
    ∀ {ds : List DataTy}, RefParams pol ds → List (String × String)
  | _, .nil => []
  | _, .cons h tl => refOfPredSyms h ++ refParamsPredSyms tl

private def refVariantListPredSyms {pol : BoundaryPolicy}
    (vfs : List (String × RefVariantFieldTy pol)) : List (String × String) :=
  vfs.flatMap fun (_, vt) =>
    match vt with
    | .data τ    => refDataPredSyms τ
    | .strLit _  => []

mutual
  private def capTypePredSyms {pol : BoundaryPolicy} : ResolvedCapType pol → List (String × String)
    | .cap _ a r    => refDataPredSyms a ++ refDataPredSyms r
    | .res _ a h    => refDataPredSyms a ++ refDataPredSyms h
    | .capRecord fs => capTypeFieldsPredSyms fs

  private def capTypeFieldsPredSyms {pol : BoundaryPolicy} :
      List (String × ResolvedCapType pol) → List (String × String)
    | []           => []
    | (_, c) :: tl => capTypePredSyms c ++ capTypeFieldsPredSyms tl
end

mutual
  private def capShapePredSyms {pol : BoundaryPolicy} : ResolvedCapShape pol → List (String × String)
    | .cap _ r      => refDataPredSyms r
    | .res _ h      => refDataPredSyms h
    | .capRecord fs => capShapeFieldsPredSyms fs

  private def capShapeFieldsPredSyms {pol : BoundaryPolicy} :
      List (String × ResolvedCapShape pol) → List (String × String)
    | []           => []
    | (_, c) :: tl => capShapePredSyms c ++ capShapeFieldsPredSyms tl
end

mutual
  private def collectRawTypeIdents : (t : RawType) → List String
    | .ref name               => [name]
    | .inferShape shapeName   => [shapeName]
    | .refined base ens? req? =>
        collectRawTypeIdents base ++ ens?.toList ++ req?.toList
    | .data inner             => collectRawTypeIdents inner
    | .list elem _            => collectRawTypeIdents elem
    | .record fs              => collectRawTypeFieldsIdents fs
    | .union ms               => collectRawTypeListIdents ms
    | .fnType ps ret          => collectRawTypeFieldsIdents ps ++ collectRawTypeIdents ret
    | .eff c r                => collectRawTypeIdents c ++ collectRawTypeIdents r
    | .capability n a r       => collectRawTypeIdents n ++ collectRawTypeIdents a ++ collectRawTypeIdents r
    | .resource n a h         => collectRawTypeIdents n ++ collectRawTypeIdents a ++ collectRawTypeIdents h
    | _                       => []
  termination_by t => sizeOf t

  private def collectRawTypeFieldsIdents : (fs : List (String × RawType)) → List String
    | [] => []
    | (_, t) :: rest => collectRawTypeIdents t ++ collectRawTypeFieldsIdents rest
  termination_by fs => sizeOf fs

  private def collectRawTypeListIdents : (ms : List RawType) → List String
    | [] => []
    | t :: rest => collectRawTypeIdents t ++ collectRawTypeListIdents rest
  termination_by ms => sizeOf ms
end

private def collectOptRawTypeIdents : Option RawType → List String
  | some t => collectRawTypeIdents t
  | none   => []

mutual
  private def collectRawShapeIdents : (s : RawShape) → List String
    | .ref name             => [name]
    | .secret secretName    => [secretName]
    | .opt inner            => collectRawShapeIdents inner
    | .list elem            => collectRawShapeIdents elem
    | .record fs            => collectRawShapeFieldsIdents fs
    | .union _ vs           => collectRawShapeFieldsIdents vs
    | .refined inner pred   => pred :: collectRawShapeIdents inner
    | .cap _ resShape       => collectRawShapeIdents resShape
    | .res _ handleShape    => collectRawShapeIdents handleShape
    | .capRecord fs         => collectRawShapeFieldsIdents fs
    | _                     => []
  termination_by s => sizeOf s

  private def collectRawShapeFieldsIdents : (fs : List (String × RawShape)) → List String
    | [] => []
    | (_, s) :: rest => collectRawShapeIdents s ++ collectRawShapeFieldsIdents rest
  termination_by fs => sizeOf fs
end

private def collectRawParamIdents (p : RawParam) : List String :=
  collectOptRawTypeIdents p.ty? ++
  collectOptRawTypeIdents p.rhsTy? ++
  (p.shape?.map collectRawShapeIdents |>.getD [])

mutual
  private def collectRawExprIdents : (e : RawExpr) → List String
    | .var name _                          => [name]
    | .bin _ l r _                         => collectRawExprIdents l ++ collectRawExprIdents r
    | .un _ a _                            => collectRawExprIdents a
    | .obj fs _                            => collectRawFieldExprsIdents fs
    | .arrLit els _                        => collectRawExprsIdents els
    | .prop t _ _                          => collectRawExprIdents t
    | .listLen t _                         => collectRawExprIdents t
    | .listMap t _ pTy? rTy? body _        =>
        collectRawExprIdents t ++ collectOptRawTypeIdents pTy? ++
        collectOptRawTypeIdents rTy? ++ collectRawStmtsIdents body
    | .listFilter t _ pTy? rTy? body _     =>
        collectRawExprIdents t ++ collectOptRawTypeIdents pTy? ++
        collectOptRawTypeIdents rTy? ++ collectRawStmtsIdents body
    | .listReduce t _ aTy? _ iTy? rTy? body init _ =>
        collectRawExprIdents t ++ collectOptRawTypeIdents aTy? ++
        collectOptRawTypeIdents iTy? ++ collectOptRawTypeIdents rTy? ++
        collectRawStmtsIdents body ++ collectRawExprIdents init
    | .strStartsWith t p _                 => collectRawExprIdents t ++ collectRawExprIdents p
    | .ite c t e _                         => collectRawExprIdents c ++ collectRawExprIdents t ++ collectRawExprIdents e
    | .call fnName args _                  => fnName :: collectRawExprsIdents args
    | .methodCall objName _ args _         => objName :: collectRawExprsIdents args
    | .wrap brandName arg _                => brandName :: collectRawExprIdents arg
    | .unwrap brandName arg _              => brandName :: collectRawExprIdents arg
    | .effPure a _                         => collectRawExprIdents a
    | .effFail r _                         => collectRawExprIdents r
    | .effBind m _ pTy? body _             =>
        collectRawExprIdents m ++ collectOptRawTypeIdents pTy? ++ collectRawStmtsIdents body
    | .effPar e1 e2 _                      => collectRawExprIdents e1 ++ collectRawExprIdents e2
    | .effBracket res arg _ hTy? body _    =>
        collectRawExprIdents res ++ collectRawExprIdents arg ++
        collectOptRawTypeIdents hTy? ++ collectRawStmtsIdents body
    | .effDo body _                        => collectRawStmtsIdents body
    | .effForEach t _ iTy? body _          =>
        collectRawExprIdents t ++ collectOptRawTypeIdents iTy? ++ collectRawStmtsIdents body
    | _                                    => []
  termination_by e => sizeOf e

  private def collectRawExprsIdents : (es : List RawExpr) → List String
    | [] => []
    | e :: rest => collectRawExprIdents e ++ collectRawExprsIdents rest
  termination_by es => sizeOf es

  private def collectRawFieldExprsIdents : (fs : List (String × RawExpr)) → List String
    | [] => []
    | (_, e) :: rest => collectRawExprIdents e ++ collectRawFieldExprsIdents rest
  termination_by fs => sizeOf fs

  private def collectRawStmtsIdents : (ss : List RawStmt) → List String
    | [] => []
    | s :: rest => collectRawStmtIdents s ++ collectRawStmtsIdents rest
  termination_by ss => sizeOf ss

  private def collectRawSwitchCasesIdents : (cs : List RawSwitchCase) → List String
    | [] => []
    | ⟨_, stmts, _⟩ :: rest => collectRawStmtsIdents stmts ++ collectRawSwitchCasesIdents rest
  termination_by cs => sizeOf cs

  private def collectRawStmtIdents : (s : RawStmt) → List String
    | .constDecl _ ty? init _  => collectOptRawTypeIdents ty? ++ collectRawExprIdents init
    | .constYield _ ty? eff _  => collectOptRawTypeIdents ty? ++ collectRawExprIdents eff
    | .yieldStmt eff _         => collectRawExprIdents eff
    | .ifStmt c t e _          => collectRawExprIdents c ++ collectRawStmtsIdents t ++ collectRawStmtsIdents e
    | .switchStmt scrut cs _   => collectRawExprIdents scrut ++ collectRawSwitchCasesIdents cs
    | .ret e _                 => collectRawExprIdents e
    | .retYield eff _          => collectRawExprIdents eff
  termination_by s => sizeOf s
end

private def resolveSymDeps {brands : List BrandMeta} (env : ElabEnv brands)
    (symOrigin : List (String × (String × String))) (selfName : String)
    (rawIdents : List String) (extraSyms : List (String × String)) : List (String × String) :=
  let fromIdents := rawIdents.flatMap fun id =>
    let direct := (lookupAssoc symOrigin id).toList
    let fromType := (lookupAssoc env.refTypeEnv id).map refDataPredSyms |>.getD []
    let fromVar := (lookupAssoc env.refVarEnv id).map refVariantListPredSyms |>.getD []
    let fromShape := (lookupAssoc env.shapeScope id).map (fun si => refDataPredSyms si.ty) |>.getD []
    let fromCapShape := (lookupAssoc env.capShapeScope id).map (fun csi => capShapePredSyms csi.shape) |>.getD []
    let fromCapType := (lookupAssoc env.capTypeEnv id).map capTypePredSyms |>.getD []
    direct ++ fromType ++ fromVar ++ fromShape ++ fromCapShape ++ fromCapType
  dedupSymPairs ((fromIdents ++ extraSyms).filter fun p => !(p.1 == env.modName && p.2 == selfName))

private structure DeclsElabRes (pol : BoundaryPolicy) (m : Mod)
    (impTys Γ : List (RTy tsPrimSig)) (lc : LetChain pol m impTys Γ) where
  exports          : List (String × ExportSig)
  body             : Term tsPrimSig pol m Γ (exportsToRTy exports)
  exportContracts  : List (String × Σ sig : FnSig, ExportContract pol m impTys sig)
  localObls        : List (ModObl pol impTys)
  callObls         : List (CallObl pol impTys)
  effFns            : List (EffFnDecl pol m impTys) := []
  fnDeps            : List (String × List (String × String)) := []
  exportedRefTypes  : List (String × RefDataTy pol)
  exportedRefVars   : List (String × List (String × RefVariantFieldTy pol))
  exportedShapes    : List (String × ShapeInfo pol)
  exportedCapShapes : List (String × CapShapeInfo pol) := []
  exportedCapTypes  : List (String × ResolvedCapType pol) := []
  exportedEffFns    : List String := []
  exportedSecrets   : List String := []
  exportedPreds     : List (String × Σ c : DataTy, PredRef pol c.toRTy)
  exportedValRefs   : List (String × RefDataTy pol)
  hSound           : ∀ (resolveEnv : PredEnvResolver) (depEnv : SemEnv (fun _ => Unit) impTys),
    AllHold (fun mobl => mobl.holdsAt resolveEnv depEnv) localObls →
    ∀ (name : String) (sig : FnSig) (ec : ExportContract pol m impTys sig),
      (name, ⟨sig, ec⟩) ∈ exportContracts →
      ∀ (f : SemTy (fun _ => Unit) sig.toRTy),
        projectExportSem name exports (denote (ρ := fun _ => Unit) body (lc.evalEnv depEnv)) =
          some ⟨.fn sig, f⟩ →
        ec.satisfiedAt resolveEnv depEnv f

private theorem not_mem_exportContracts_of_contains_false
    {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    {ecs : List (String × Σ sig : FnSig, ExportContract pol m impTys sig)}
    {name : String} (hNotDup : (ecs.map (·.1)).contains name = false)
    {sig : FnSig} {ec : ExportContract pol m impTys sig}
    (hMem : (name, ⟨sig, ec⟩) ∈ ecs) : False := by
  have hInMap : name ∈ ecs.map (·.1) := List.mem_map.mpr ⟨(name, ⟨sig, ec⟩), hMem, rfl⟩
  have hCt : (ecs.map (·.1)).contains name = true := List.elem_eq_true_of_mem hInMap
  rw [hNotDup] at hCt; cases hCt

private structure FnContractPack (pol : BoundaryPolicy) (m : Mod)
    (impTys Γ : List (RTy tsPrimSig)) (lc : LetChain pol m impTys Γ)
    (sig : FnSig) (fnT : Term tsPrimSig pol m Γ sig.toRTy) where
  ec?       : Option (ExportContract pol m impTys sig)
  localObls : List (ModObl pol impTys)
  callObls  : List (CallObl pol impTys)
  nextScope : List (String × ContractInScope pol)
  hEcSat    : ∀ (resolveEnv : PredEnvResolver) (depEnv : SemEnv (fun _ => Unit) impTys),
    AllHold (fun mobl => mobl.holdsAt resolveEnv depEnv) localObls →
    ∀ ec, ec? = some ec →
      ec.satisfiedAt resolveEnv depEnv (denote (ρ := fun _ => Unit) fnT (lc.evalEnv depEnv))

private def collectValidatedCapSpecs {pol : BoundaryPolicy} (brands : List BrandMeta) (fp : String) (sp : Span)
    (capParams : List (String × ResolvedCapType pol)) :
    ElabM (List CapSpec × List ResSpec) := do
  let mut caps : List CapSpec := []
  let mut ress : List ResSpec := []
  for (_, ct) in capParams do
    let (cs, rs) := ct.collectSpecs
    for c in cs do
      if c.resTy.hasBrandOrOpaque brands then
        elabFail fp "E_CAP_BRAND_RETURN"
          s!"Capability '{c.capName}' cannot return Brand/Opaque type from unverified outer JS; return the plain carrier and wrap it inside the owner module." sp
      match caps.find? (fun x => x.capName == c.capName) with
      | some prev =>
          if prev != c then
            elabFail fp "E_DUPLICATE_CAP_NAME"
              s!"Conflicting declarations for capability '{c.capName}'." sp
      | none => caps := caps ++ [c]
    for r in rs do
      if r.handleTy.hasBrandOrOpaque brands then
        elabFail fp "E_CAP_BRAND_RETURN"
          s!"Resource '{r.resName}' cannot return Brand/Opaque type from unverified outer JS; return the plain carrier and wrap it inside the owner module." sp
      match ress.find? (fun x => x.resName == r.resName) with
      | some prev =>
          if prev != r then
            elabFail fp "E_DUPLICATE_CAP_NAME"
              s!"Conflicting declarations for resource '{r.resName}'." sp
      | none => ress := ress ++ [r]
  for c in caps do
    if ress.any (fun r => r.resName == c.capName) then
      elabFail fp "E_DUPLICATE_CAP_NAME"
        s!"Name '{c.capName}' cannot be used as both a Capability and a Resource." sp
  pure (caps, ress)

private def elabDecls {brands : List BrandMeta} {impTys Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ)
    (lc : LetChain (projectPol brands) env.modName impTys Γ)
    (contractScope : List (String × ContractInScope (projectPol brands)))
    (fnScope : List (String × FnScopeEntry (projectPol brands) env.modName impTys))
    (symOrigin : List (String × (String × String)))
    (pendingCompanions : List String)
    (usedBrands : List String)
    (referencedPreds : List String) :
    List RawDecl →
    ElabM (DeclsElabRes (projectPol brands) env.modName impTys Γ lc)
  | [] => pure {
      exports          := []
      body             := .lit .unit
      exportContracts  := []
      localObls        := []
      callObls         := []
      effFns           := []
      fnDeps           := []
      exportedRefTypes := []
      exportedRefVars  := []
      exportedShapes   := []
      exportedCapTypes := []
      exportedEffFns   := []
      exportedPreds    := []
      exportedValRefs  := []
      hSound           := fun _ _ _ _ _ _ hMem => by cases hMem
    }
  | decl :: rest =>
      match decl with
      | .shapeDecl exported name shape sp => do
          checkNoEffPredRefs env.fp env.effFnNames (collectRawShapePreds shape) sp
          let symOrigin' := (name, (env.modName, name)) :: symOrigin
          if isCapRawShape (env.capShapeScope.map (·.1)) shape then
            let csi ← resolveRawCapShape env.fp env.tagScope env.shapeScope env.capShapeScope env.pass1ShapeNames
              (.attachRefined env.predResolver) sp shape
            let env' := { env with capShapeScope := (name, csi) :: env.capShapeScope }
            let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin' pendingCompanions usedBrands referencedPreds rest
            let expCapShapes :=
              if exported then (name, csi) :: tailRes.exportedCapShapes
              else tailRes.exportedCapShapes
            pure { tailRes with exportedCapShapes := expCapShapes }
          else
            let si ← resolveRawShape env.fp env.tagScope env.shapeScope env.capShapeScope env.pass1ShapeNames
              (.attachRefined env.predResolver) sp shape
            let env' := { env with shapeScope := (name, si) :: env.shapeScope }
            let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin' pendingCompanions usedBrands referencedPreds rest
            let expShapes :=
              if exported then (name, si) :: tailRes.exportedShapes
              else tailRes.exportedShapes
            pure { tailRes with exportedShapes := expShapes }
      | .brandDecl _ exported name tag shape sp => do
          checkNoEffPredRefs env.fp env.effFnNames (collectRawShapePreds shape) sp
          let carrierInfo ← resolveRawShape env.fp env.tagScope env.shapeScope env.capShapeScope env.pass1ShapeNames
            (.attachRefined env.predResolver) sp shape
          if carrierInfo.ty.erased.opt then
            elabFail env.fp "E_OPTIONAL_CARRIER"
              s!"Brand/Opaque '{tag}' carrier cannot be optional ('T | undefined')." sp
          let brandRef : RefDataTy (projectPol brands) :=
            ⟨.plain (.brand tag carrierInfo.ty.erased.base), ⟨.brand tag carrierInfo.ty.base [], []⟩⟩
          let env' := { env with refTypeEnv := (name, brandRef) :: env.refTypeEnv }
          let symOrigin' := (name, (env.modName, name)) :: symOrigin
          let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin'
            (name :: pendingCompanions) usedBrands referencedPreds rest
          let expTypes :=
            if exported then
              if (lookupAssoc tailRes.exportedRefTypes name).isSome then tailRes.exportedRefTypes
              else (name, brandRef) :: tailRes.exportedRefTypes
            else tailRes.exportedRefTypes
          pure { tailRes with exportedRefTypes := expTypes }
      | .secretDecl exported name tag shape sp => do
          let carrierInfo ← resolveRawShape env.fp env.tagScope env.shapeScope env.capShapeScope env.pass1ShapeNames
            (.forbidRefined s!"Secret '{tag}' carrier must be a plain primitive (Shape.str, Shape.big, or Shape.bool); Shape.refined(...) is not allowed.") sp shape
          let secretRef : RefDataTy (projectPol brands) :=
            RefDataTy.plain (.plain (.brand tag carrierInfo.ty.erased.base))
          let env' := { env with refTypeEnv := (name, secretRef) :: env.refTypeEnv }
          let symOrigin' := (name, (env.modName, name)) :: symOrigin
          let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin'
            (name :: pendingCompanions) usedBrands referencedPreds rest
          let expTypes :=
            if exported then (name, secretRef) :: tailRes.exportedRefTypes
            else tailRes.exportedRefTypes
          let expSecrets :=
            if exported then name :: tailRes.exportedSecrets
            else tailRes.exportedSecrets
          pure { tailRes with exportedRefTypes := expTypes, exportedSecrets := expSecrets }
      | .typeAlias exported name rawTy sp => do
          checkNoEffPredRefs env.fp env.effFnNames (collectRawTypePreds rawTy) sp
          let symOrigin' := (name, (env.modName, name)) :: symOrigin
          let isCompanion := match unwrapRefinedBase rawTy with
            | .ref r => r == name && pendingCompanions.contains name
            | _ => false
          if isCompanion then
            let resolved ← resolveRawType env.fp env.typeResCtx sp rawTy
            if resolved.hasRefs then
              if usedBrands.contains name then
                elabFail env.fp "E_COMPANION_ORDER"
                  s!"Companion refinement 'type {name} = Refined<Infer<typeof {name}>, ...>' must appear before any function/value wrapping or returning '{name}'." sp
              match lookupAssoc env.tagScope name with
              | some ⟨_, _, .secret⟩ =>
                  elabFail env.fp "E_SECRET_OP"
                    s!"Secret '{name}' cannot have a value refinement predicate inside '*.sound.ts'." sp
              | _ => pure ()
            let env' := { env with refTypeEnv := (name, resolved) :: env.refTypeEnv }
            let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin'
              (pendingCompanions.filter (· != name)) usedBrands referencedPreds rest
            let expTypes :=
              if exported then (name, resolved) :: tailRes.exportedRefTypes
              else tailRes.exportedRefTypes
            pure { tailRes with exportedRefTypes := expTypes }
          else if isCapRawType (env.capTypeEnv.map (·.1)) rawTy then
            let resolvedCap ← resolveCapType env.fp env.typeResCtx sp rawTy
            let env' := { env with capTypeEnv := (name, resolvedCap) :: env.capTypeEnv }
            let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin' pendingCompanions usedBrands referencedPreds rest
            let expCaps :=
              if exported then (name, resolvedCap) :: tailRes.exportedCapTypes
              else tailRes.exportedCapTypes
            pure { tailRes with exportedCapTypes := expCaps }
          else
            match unwrapRawData rawTy with
            | .record fs =>
                if rawTypeUsesData rawTy then
                  checkDataImport env.fp env.hasDataImport sp
                if hasStrLitField fs then
                  if hasDuplicateNames (fs.map (·.1)) then
                    elabFail env.fp "E_DUPLICATE_FIELD" "Duplicate field name in record type." sp
                  let vfs ← resolveRawVariantFields env.fp env.typeResCtx sp fs
                  let env' := { env with refVarEnv := (name, vfs) :: env.refVarEnv }
                  let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin' pendingCompanions usedBrands referencedPreds rest
                  let expVars :=
                    if exported then (name, vfs) :: tailRes.exportedRefVars
                    else tailRes.exportedRefVars
                  pure { tailRes with exportedRefVars := expVars }
                else
                  let resolved ← resolveRawType env.fp env.typeResCtx sp rawTy
                  let env' := { env with refTypeEnv := (name, resolved) :: env.refTypeEnv }
                  let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin' pendingCompanions usedBrands referencedPreds rest
                  let expTypes :=
                    if exported then (name, resolved) :: tailRes.exportedRefTypes
                    else tailRes.exportedRefTypes
                  pure { tailRes with exportedRefTypes := expTypes }
            | _ =>
                let resolved ← resolveRawType env.fp env.typeResCtx sp rawTy
                let env' := { env with refTypeEnv := (name, resolved) :: env.refTypeEnv }
                let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin' pendingCompanions usedBrands referencedPreds rest
                let expTypes :=
                  if exported then (name, resolved) :: tailRes.exportedRefTypes
                  else tailRes.exportedRefTypes
                pure { tailRes with exportedRefTypes := expTypes }
      | .valDecl exported name rawTy init sp => do
          checkFreshBind env ctx name sp
          checkNoEffPredRefs env.fp env.effFnNames (collectRawTypePreds rawTy) sp
          let dRef ← resolveRawType env.fp env.typeResCtx sp rawTy
          if !dRef.erased.base.isImmutablePrimitive then
            elabFail env.fp "E_MUTABLE_TOP_LEVEL"
              s!"Top-level const '{name}' cannot have mutable object type '{dRef.erased.pretty}'; use a 0-arg function instead." sp
          let valOctx : OblCtx (projectPol brands) env.modName impTys Γ := {
            fnName := name, paramNames := [], paramTys := [], paramRefs := .nil,
            lc := lc, contractScope := contractScope, emitCalls := true
          }
          let rhsRt ← checkExpr (extra := []) env valOctx .nil ctx dRef init
          let rhs := rhsRt.term
          let initObs := rhsRt.obls
          let valDeps := resolveSymDeps env symOrigin name
            (collectRawTypeIdents rawTy ++ collectRawExprIdents init)
            (refDataPredSyms dRef ++ initObs.map fun c => (c.calleeMod, c.calleeName))
          let symOrigin' := (name, (env.modName, name)) :: symOrigin
          let used' := markUsedBrands env.tagScope pendingCompanions usedBrands dRef.erased.base
            (fun b => exprWrapsBrand b init)
          let lc' : LetChain (projectPol brands) env.modName impTys (dRef.erased.toRTy :: Γ) := .bind lc rhs
          let tailRes ← elabDecls env (.cons name (.val dRef) ctx) lc' contractScope fnScope symOrigin'
            pendingCompanions used' referencedPreds rest
          let nextFnDeps :=
            if !valDeps.isEmpty || !initObs.isEmpty then (name, valDeps) :: tailRes.fnDeps
            else tailRes.fnDeps
          if exported then
            pure {
              exports           := (name, .val dRef.erased) :: tailRes.exports
              body              := termLetIn rhs (.pair (.var .here) tailRes.body)
              exportContracts   := tailRes.exportContracts
              localObls         := tailRes.localObls
              callObls          := initObs ++ tailRes.callObls
              effFns            := tailRes.effFns
              fnDeps            := nextFnDeps
              exportedRefTypes  := tailRes.exportedRefTypes
              exportedRefVars   := tailRes.exportedRefVars
              exportedShapes    := tailRes.exportedShapes
              exportedCapShapes := tailRes.exportedCapShapes
              exportedCapTypes  := tailRes.exportedCapTypes
              exportedEffFns    := tailRes.exportedEffFns
              exportedSecrets   := tailRes.exportedSecrets
              exportedPreds     := tailRes.exportedPreds
              exportedValRefs   := (name, dRef) :: tailRes.exportedValRefs
              hSound            := fun resolveEnv depEnv hAll target sig ec hMem f hProj => by
                dsimp only [projectExportSem, termLetIn, denote, lookup] at hProj
                split at hProj
                · cases hProj
                · exact tailRes.hSound resolveEnv depEnv hAll target sig ec hMem f hProj
            }
          else
            pure {
              exports           := tailRes.exports
              body              := termLetIn rhs tailRes.body
              exportContracts   := tailRes.exportContracts
              localObls         := tailRes.localObls
              callObls          := initObs ++ tailRes.callObls
              effFns            := tailRes.effFns
              fnDeps            := nextFnDeps
              exportedRefTypes  := tailRes.exportedRefTypes
              exportedRefVars   := tailRes.exportedRefVars
              exportedShapes    := tailRes.exportedShapes
              exportedCapShapes := tailRes.exportedCapShapes
              exportedCapTypes  := tailRes.exportedCapTypes
              exportedEffFns    := tailRes.exportedEffFns
              exportedSecrets   := tailRes.exportedSecrets
              exportedPreds     := tailRes.exportedPreds
              exportedValRefs   := tailRes.exportedValRefs
              hSound            := tailRes.hSound
            }
      | .fnDecl exported isBoundary name rawParams rawRet body sp fnRef? rhsRetTy? => do
          checkFreshBind env ctx name sp
          if env.effFnNames.contains name then
            elabFail env.fp "E_SHADOWING" s!"Duplicate declaration '{name}'." sp
          let isPredTarget := referencedPreds.contains name
          let fnEnv : ElabEnv brands := { env with inPredFn := isPredTarget }
          if isEffReturnRawType rawRet then
            if fnEnv.inPredFn then
              elabFail fnEnv.fp "E_EFF_IN_PRED"
                s!"Refinement predicate '{name}' cannot return 'Eff<...>'." sp
            if fnRef?.isSome then
              elabFail fnEnv.fp "E_EFF_IN_PRED"
                s!"Refined function contract cannot wrap effectful function '{name}'." sp
            for p in rawParams do
              if let some sh := p.shape? then
                checkNoEffPredRefs fnEnv.fp fnEnv.effFnNames (collectRawShapePreds sh) sp
              if let some t := p.ty? then
                checkNoEffPredRefs fnEnv.fp fnEnv.effFnNames (collectRawTypePreds t) sp
            checkNoEffPredRefs fnEnv.fp fnEnv.effFnNames (collectRawTypePreds rawRet) sp
            let some (rowNames, retRef) ← resolveEffReturn fnEnv.fp fnEnv.typeResCtx sp rawRet
              | elabFail fnEnv.fp "E_TYPE_MISMATCH"
                  s!"Expected 'Eff<CapRow, Ret>' return type on '{name}'." sp
            if let some rawRhsRet := rhsRetTy? then
              match ← resolveEffReturn fnEnv.fp fnEnv.typeResCtx sp rawRhsRet with
              | some (rhsRow, rhsRetRef) =>
                  if rhsRow != rowNames then
                    elabFail fnEnv.fp "E_TYPE_MISMATCH"
                      s!"Arrow return capability row on '{name}' does not match function type." sp
                  if hEq : rhsRetRef.erased = retRef.erased then
                    let rhsOnLhs : RefOf (projectPol brands) retRef.erased := hEq ▸ rhsRetRef.ref
                    if !(retRef.ref.coversRefs rhsOnLhs && rhsOnLhs.coversRefs retRef.ref) then
                      elabFail fnEnv.fp "E_TYPE_MISMATCH"
                        s!"Arrow return refinement on '{name}' does not match function type." sp
                  else
                    elabFail fnEnv.fp "E_TYPE_MISMATCH"
                      s!"Arrow return type '{rhsRetRef.erased.pretty}' on '{name}' does not match expected '{retRef.erased.pretty}'." sp
              | none =>
                  elabFail fnEnv.fp "E_TYPE_MISMATCH"
                    s!"Arrow return type on '{name}' must match 'Eff<...>'." sp
            if hasDuplicateNames (rawParams.map (·.name)) then
              elabFail fnEnv.fp "E_SHADOWING" s!"Duplicate parameter name in effectful function '{name}'." sp
            for p in rawParams do
              checkFreshBind fnEnv ctx p.name sp
            let (dataParams, capParams) ← resolveEffParams fnEnv isBoundary sp rawParams
            let (capSpecs, resSpecs) ← collectValidatedCapSpecs brands fnEnv.fp sp capParams
            let resNames := resSpecs.map (·.resName)
            let allowedRes := rowNames.filter (fun n => resNames.contains n)
            let allowedCaps := rowNames.filter (fun n => !resNames.contains n)
            let paramTys := dataParams.map (fun p => p.2.erased)
            let paramNames := dataParams.map (·.1)
            let paramRefs : RefParams (projectPol brands) paramTys := refListToRefParams dataParams
            let fnCtx ← pushRefParamsForward fnEnv ctx sp dataParams
            let fnOctx : OblCtx (projectPol brands) env.modName impTys Γ := {
              fnName := name, paramNames := paramNames, paramTys := paramTys, paramRefs := paramRefs,
              lc := lc, contractScope := contractScope, emitCalls := true
            }
            let initPf : PathFrame tsPrimSig (projectPol brands) env.modName
                (fnOctx.paramTys.map DataTy.toRTy ++ impTys) (([] ++ fnOctx.paramTys.map DataTy.toRTy) ++ impTys) := .nil
            let fnCtx0 : Ctx (projectPol brands) (([] ++ fnOctx.paramTys.map DataTy.toRTy) ++ Γ) :=
              (by simp [fnOctx, paramTys] : (dataParams.map (fun p => p.2.erased)).map DataTy.toRTy ++ Γ =
                ([] ++ fnOctx.paramTys.map DataTy.toRTy) ++ Γ) ▸ fnCtx
            let effRes ← elabEffStmts (loc := []) (effΓ := [])
              (allowedCaps := allowedCaps) (allowedRes := allowedRes)
              false fnEnv capParams fnOctx initPf fnCtx0 .nil (some retRef) body sp
            let pRTys := paramTys.map DataTy.toRTy
            let sRTys := effRes.slots.map EffSlot.toRTy
            have hAssoc : ([] ++ pRTys) ++ ([] ++ (sRTys ++ Γ)) = (pRTys ++ sRTys) ++ Γ := by
              simp [List.append_assoc]
            let closedPS : Term tsPrimSig (projectPol brands) env.modName ((pRTys ++ sRTys) ++ impTys) (.tvar "Eff") :=
              lc.closeSmart (pRTys ++ sRTys) (hAssoc ▸ effRes.term)
            let effBody : Term tsPrimSig (projectPol brands) env.modName ((sRTys ++ pRTys) ++ impTys) (.tvar "Eff") :=
              closedPS.rename (memSwapToEffBody pRTys sRTys)
            let effDecl : EffFnDecl (projectPol brands) env.modName impTys := {
              fnName        := name
              isBoundary    := isBoundary
              isExported    := exported
              paramNames    := paramNames
              paramTys      := paramTys
              paramRefs     := paramRefs
              allowedCaps   := allowedCaps
              allowedRes    := allowedRes
              retTy         := retRef.erased
              capSpecs      := capSpecs
              resSpecs      := resSpecs
              slots         := effRes.slots
              hSlotsAllowed := effRes.hSlotsAllowed
              body          := effBody
              callObls      := effRes.obls
            }
            let effRawIds :=
              rawParams.flatMap collectRawParamIdents ++
              collectRawTypeIdents rawRet ++
              collectOptRawTypeIdents rhsRetTy? ++
              collectRawStmtsIdents body
            let effExtraSyms :=
              refParamsPredSyms paramRefs ++
              refDataPredSyms retRef ++
              capParams.flatMap (fun (_, ct) => capTypePredSyms ct) ++
              effRes.obls.map fun c => (c.calleeMod, c.calleeName)
            let effFnDepList := resolveSymDeps fnEnv symOrigin name effRawIds effExtraSyms
            let symOrigin' := (name, (env.modName, name)) :: symOrigin
            let env' := { env with effFnNames := name :: env.effFnNames }
            let used' := markUsedBrands env.tagScope pendingCompanions usedBrands retRef.erased.base
              (fun b => stmtsWrapsBrand b body)
            let tailRes ← elabDecls env' ctx lc contractScope fnScope symOrigin'
              pendingCompanions used' referencedPreds rest
            pure {
              tailRes with
              effFns         := effDecl :: tailRes.effFns
              fnDeps         := (name, effFnDepList) :: tailRes.fnDeps
              callObls       := effRes.obls ++ tailRes.callObls
              exportedEffFns := if exported then name :: tailRes.exportedEffFns else tailRes.exportedEffFns
            }
          else
            let psRef ← resolveRefParams fnEnv isBoundary sp rawParams
            let retRefData ← resolveRawType fnEnv.fp fnEnv.typeResCtx sp rawRet
            if let some rawRhsRet := rhsRetTy? then
              let rhsRetRef ← resolveRawType fnEnv.fp fnEnv.typeResCtx sp rawRhsRet
              if hEq : rhsRetRef.erased = retRefData.erased then
                let rhsOnLhs : RefOf (projectPol brands) retRefData.erased := hEq ▸ rhsRetRef.ref
                if !(retRefData.ref.coversRefs rhsOnLhs && rhsOnLhs.coversRefs retRefData.ref) then
                  elabFail fnEnv.fp "E_TYPE_MISMATCH"
                    s!"Arrow return refinement on '{name}' does not match function type." sp
              else
                elabFail fnEnv.fp "E_TYPE_MISMATCH"
                  s!"Arrow return type '{rhsRetRef.erased.pretty}' on '{name}' does not match expected '{retRefData.erased.pretty}'." sp
            let paramTys := psRef.map (fun p => p.2.erased)
            let paramRefs : RefParams (projectPol brands) paramTys := refListToRefParams psRef
            let sig : FnSig := ⟨paramTys, retRefData.erased, isBoundary⟩
            let paramNames := psRef.map (·.1)
            let fnCtx ← pushRefParamsForward fnEnv ctx sp psRef
            let fnOctx : OblCtx (projectPol brands) env.modName impTys Γ := {
              fnName := name, paramNames := paramNames, paramTys := sig.params, paramRefs := paramRefs,
              lc := lc, contractScope := contractScope, emitCalls := true
            }
            let (reqClosed, ensClosed) ← match fnRef? with
              | none => pure (.litBool true, .litBool true)
              | some (none, none) =>
                  elabFail fnEnv.fp "E_CONTRACT_TYPE_MISMATCH"
                    s!"Refined function '{name}' with 'undefined' postcondition requires a precondition '_Req'." sp
              | some (ensName?, reqName?) => do
                  let reqC ← match reqName? with
                    | none => pure (.litBool true)
                    | some reqName =>
                        if isBoundary then
                          elabFail fnEnv.fp "E_BOUNDARY_REQUIRES"
                            s!"boundary(...) function '{name}' cannot have a static _Req precondition ('{reqName}'); validate inputs with Shape.refined(...) instead." sp
                        else
                          resolveReqPred fnEnv ctx lc fnScope name sig paramRefs reqName sp
                  let ensC ← match ensName? with
                    | none => pure (.litBool true)
                    | some ensName =>
                        resolveEnsPred fnEnv ctx lc fnScope name sig paramRefs retRefData.ref ensName sp
                  pure (reqC, ensC)
            let initPf : PathFrame tsPrimSig (projectPol brands) env.modName
                (sig.params.map DataTy.toRTy ++ impTys) (sig.params.map DataTy.toRTy ++ impTys) :=
              if reqClosed.isLitTrue then .nil else .assumeTrue reqClosed .nil
            let bodyRt ← checkStmts fnEnv fnOctx initPf fnCtx retRefData body sp
            let fnBodyRaw := bodyRt.term
            let bodyObs := bodyRt.obls
            let fnT := mkLams sig.params fnBodyRaw
            let fnBodyClosed := lc.closeSmart (sig.params.map DataTy.toRTy) fnBodyRaw
            let hasAnyContractOrRef : Bool :=
              !reqClosed.isLitTrue || !ensClosed.isLitTrue || paramRefs.hasRefs || retRefData.hasRefs
            let pack : FnContractPack (projectPol brands) env.modName impTys Γ lc sig fnT :=
              if !hasAnyContractOrRef then
                {
                  ec?       := none
                  localObls := []
                  callObls  := bodyObs
                  nextScope := contractScope
                  hEcSat    := fun _ _ _ _ h => by cases h
                }
              else
                let ec : ExportContract (projectPol brands) env.modName impTys sig := {
                  paramRefs := paramRefs
                  retRef    := retRefData.ref
                  req       := reqClosed
                  ens       := ensClosed
                }
                let ensObl := ModContractInfo.ensuresOblFor name paramNames ec fnBodyClosed sp.line sp.col
                let allLocal := if ec.ens.isLitTrue then [] else [ensObl]
                let cis : ContractInScope (projectPol brands) := {
                  calleeMod     := env.modName
                  calleeDepIdx? := none
                  calleeName    := name
                  calleeImpTys  := impTys
                  sig           := sig
                  hasReq        := !ec.req.isLitTrue
                  calleeReq     := ec.req
                }
                let nextScope := if cis.hasReq then (name, cis) :: contractScope else contractScope
                {
                  ec?       := some ec
                  localObls := allLocal
                  callObls  := bodyObs
                  nextScope := nextScope
                  hEcSat    := fun resolveEnv depEnv hAll ec' hEq => by
                    cases Option.some.inj hEq
                    by_cases hTriv : ec.ens.isLitTrue = true
                    · intro γ _ _
                      exact ec.ens.denote_of_isLitTrue hTriv _
                    · have hOblMem : ensObl ∈ allLocal := by simp [allLocal, hTriv]
                      have hHolds := hAll ensObl hOblMem
                      exact (ModContractInfo.ensuresOblFor_holdsAt_iff name paramNames ec fnBodyClosed
                        resolveEnv depEnv (denote (ρ := fun _ => Unit) fnT (lc.evalEnv depEnv))
                        (fun γ => by
                          rw [evalAppEnv_denote_mkLams sig.params fnBodyRaw γ (lc.evalEnv depEnv)]
                          exact (lc.denote_closeSmart (sig.params.map DataTy.toRTy) fnBodyRaw γ depEnv).symm)
                        sp.line sp.col).mp hHolds
                }
            -- Register unary refinement-free boolean function as a value-refinement predicate
            let (nextPredScope, nextInvalidPred, newExpPreds) :
                List (String × PredScopeEntry (projectPol brands)) ×
                List (String × String) ×
                List (String × Σ c : DataTy, PredRef (projectPol brands) c.toRTy) :=
              match hPs : sig.params, hRet : sig.ret with
              | [p], ⟨false, .bool⟩ =>
                  if paramRefs.hasRefs then
                    (env.predScope,
                     (name, s!"Value-refinement predicate '{name}' must take a refinement-free base parameter.") :: env.invalidPredInfo,
                     [])
                  else if !reqClosed.isLitTrue then
                    (env.predScope,
                     (name, s!"Value-refinement predicate '{name}' cannot have a precondition '_Req'.") :: env.invalidPredInfo,
                     [])
                  else if retRefData.hasRefs then
                    (env.predScope,
                     (name, s!"Value-refinement predicate '{name}' must return plain 'boolean'.") :: env.invalidPredInfo,
                     [])
                  else
                    have hCtx : sig.params.map DataTy.toRTy ++ impTys = p.toRTy :: impTys := by rw [hPs]; rfl
                    have hR : sig.ret.toRTy = .bool := by rw [hRet]; rfl
                    let predTerm : Term tsPrimSig (projectPol brands) env.modName (p.toRTy :: impTys) .bool :=
                      hCtx ▸ hR ▸ fnBodyClosed
                    let pr : PredRef (projectPol brands) p.toRTy := {
                      predId      := env.modName ++ ":" ++ name
                      predName    := name
                      predMod     := env.modName
                      predModIdx? := none
                      predImpTys  := impTys
                      predTerm    := predTerm
                    }
                    let entry : PredScopeEntry (projectPol brands) := {
                      carrierTy := p, predRef := pr, isRuntime := true
                    }
                    ((name, entry) :: env.predScope, env.invalidPredInfo,
                     if exported then [(name, ⟨p, pr⟩)] else [])
              | _, _ =>
                  (env.predScope,
                   (name, s!"Value-refinement predicate '{name}' must be a unary boolean function.") :: env.invalidPredInfo,
                   [])
            let fnEntry : FnScopeEntry (projectPol brands) env.modName impTys := {
              sig         := sig
              paramRefs   := paramRefs
              retRef      := retRefData.ref
              hasReq      := !reqClosed.isLitTrue
              bodyClosed? := some fnBodyClosed
            }
            let fnRefIds := match fnRef? with
              | some (e?, r?) => e?.toList ++ r?.toList
              | none => []
            let fnRawIds :=
              rawParams.flatMap collectRawParamIdents ++
              collectRawTypeIdents rawRet ++
              collectOptRawTypeIdents rhsRetTy? ++
              fnRefIds ++
              collectRawStmtsIdents body
            let fnExtraSyms :=
              refParamsPredSyms paramRefs ++
              refDataPredSyms retRefData ++
              pack.callObls.map fun c => (c.calleeMod, c.calleeName)
            let pureFnDepList := resolveSymDeps fnEnv symOrigin name fnRawIds fnExtraSyms
            let symOrigin' := (name, (env.modName, name)) :: symOrigin
            let env' := { env with predScope := nextPredScope, invalidPredInfo := nextInvalidPred }
            let used' := markUsedBrands env.tagScope pendingCompanions usedBrands sig.ret.base
              (fun b => stmtsWrapsBrand b body)
            let lc' : LetChain (projectPol brands) env.modName impTys (sig.toRTy :: Γ) := .bind lc fnT
            let tailRes ← elabDecls env' (.cons name (.fn sig paramRefs retRefData.ref) ctx) lc'
              pack.nextScope ((name, fnEntry) :: fnScope) symOrigin' pendingCompanions used' referencedPreds rest
            if exported then
              if hDup : (tailRes.exportContracts.map (·.1)).contains name = true then
                elabFail env.fp "E_SHADOWING" s!"Duplicate exported declaration '{name}'." sp
              else
                have hNotDup : (tailRes.exportContracts.map (·.1)).contains name = false :=
                  Bool.eq_false_iff.mpr hDup
                let newContracts := match pack.ec? with
                  | some ec => (name, ⟨sig, ec⟩) :: tailRes.exportContracts
                  | none    => tailRes.exportContracts
                pure {
                  exports           := (name, .fn sig) :: tailRes.exports
                  body              := termLetIn fnT (.pair (.var .here) tailRes.body)
                  exportContracts   := newContracts
                  localObls         := pack.localObls ++ tailRes.localObls
                  callObls          := pack.callObls ++ tailRes.callObls
                  effFns            := tailRes.effFns
                  fnDeps            := (name, pureFnDepList) :: tailRes.fnDeps
                  exportedRefTypes  := tailRes.exportedRefTypes
                  exportedRefVars   := tailRes.exportedRefVars
                  exportedShapes    := tailRes.exportedShapes
                  exportedCapShapes := tailRes.exportedCapShapes
                  exportedCapTypes  := tailRes.exportedCapTypes
                  exportedEffFns    := tailRes.exportedEffFns
                  exportedSecrets   := tailRes.exportedSecrets
                  exportedPreds     := newExpPreds ++ tailRes.exportedPreds
                  exportedValRefs   := tailRes.exportedValRefs
                  hSound            := fun resolveEnv depEnv hAll target sig' ec' hMem f hProj => by
                    dsimp only [projectExportSem, termLetIn, denote, lookup] at hProj
                    split at hProj
                    · rename_i hEq
                      have hTarget : name = target := beq_iff_eq.mp hEq
                      subst hTarget
                      cases hEc : pack.ec? with
                      | none =>
                          dsimp [newContracts] at hMem
                          rw [hEc] at hMem
                          exact False.elim (not_mem_exportContracts_of_contains_false hNotDup hMem)
                      | some ec =>
                          dsimp [newContracts] at hMem
                          rw [hEc] at hMem
                          rcases List.mem_cons.mp hMem with hHead | hTail
                          · cases hHead
                            have hInj := Option.some.inj hProj
                            have hfEq : f = denote (ρ := fun _ => Unit) fnT (lc.evalEnv depEnv) :=
                              (eq_of_heq (Sigma.mk.inj hInj).2).symm
                            subst hfEq
                            exact pack.hEcSat resolveEnv depEnv
                              (fun mobl hm => hAll mobl (List.mem_append_left _ hm)) ec hEc
                          · exact False.elim (not_mem_exportContracts_of_contains_false hNotDup hTail)
                    · rename_i hNe
                      have hTailMem : (target, ⟨sig', ec'⟩) ∈ tailRes.exportContracts := by
                        cases hEc : pack.ec? with
                        | none =>
                            dsimp [newContracts] at hMem
                            rw [hEc] at hMem
                            exact hMem
                        | some ec =>
                            dsimp [newContracts] at hMem
                            rw [hEc] at hMem
                            rcases List.mem_cons.mp hMem with hHead | hTail
                            · cases hHead; simp at hNe
                            · exact hTail
                      exact tailRes.hSound resolveEnv depEnv
                        (fun mobl hm => hAll mobl (List.mem_append_right _ hm))
                        target sig' ec' hTailMem f hProj
                }
            else
              pure {
                exports           := tailRes.exports
                body              := termLetIn fnT tailRes.body
                exportContracts   := tailRes.exportContracts
                localObls         := pack.localObls ++ tailRes.localObls
                callObls          := pack.callObls ++ tailRes.callObls
                effFns            := tailRes.effFns
                fnDeps            := (name, pureFnDepList) :: tailRes.fnDeps
                exportedRefTypes  := tailRes.exportedRefTypes
                exportedRefVars   := tailRes.exportedRefVars
                exportedShapes    := tailRes.exportedShapes
                exportedCapShapes := tailRes.exportedCapShapes
                exportedCapTypes  := tailRes.exportedCapTypes
                exportedEffFns    := tailRes.exportedEffFns
                exportedSecrets   := tailRes.exportedSecrets
                exportedPreds     := tailRes.exportedPreds
                exportedValRefs   := tailRes.exportedValRefs
                hSound            := fun resolveEnv depEnv hAll target sig' ec' hMem f hProj =>
                  tailRes.hSound resolveEnv depEnv
                    (fun mobl hm => hAll mobl (List.mem_append_right _ hm))
                    target sig' ec' hMem f hProj
              }

private structure Pass2ModInfo (pol : BoundaryPolicy) where
  modIdx            : Nat
  cm                : CheckedMod pol
  exportedRefTypes  : List (String × RefDataTy pol)
  exportedRefVars   : List (String × List (String × RefVariantFieldTy pol))
  exportedShapes    : List (String × ShapeInfo pol)
  exportedCapShapes : List (String × CapShapeInfo pol) := []
  exportedCapTypes  : List (String × ResolvedCapType pol) := []
  exportedEffFns    : List String := []
  exportedPreds     : List (String × Σ c : DataTy, PredRef pol c.toRTy)
  exportedValRefs   : List (String × RefDataTy pol)

private def lookupImportedFnInfo {pol : BoundaryPolicy}
    (fp : String) (sp : Span) (dep : Pass2ModInfo pol) (importedName : String) (sig : FnSig) :
    ElabM (RefParams pol sig.params × RefOf pol sig.ret × Option (ContractInScope pol)) :=
  match dep.cm.contracts.exportContracts.find? (fun p => p.1 == importedName) with
  | none => pure (RefParams.plain sig.params, RefOf.plain sig.ret, none)
  | some (_, ⟨depSig, depEc⟩) =>
      if hSig : depSig = sig then
        let depImpTys := dep.cm.impTys
        let reqTerm : Term tsPrimSig pol dep.cm.surface.modName (sig.params.map DataTy.toRTy ++ depImpTys) .bool :=
          hSig ▸ depEc.req
        let paramRefs : RefParams pol sig.params := (hSig ▸ depEc.paramRefs).pinSelf dep.modIdx
        let retRef : RefOf pol sig.ret := (hSig ▸ depEc.retRef).pinSelf dep.modIdx
        let cis? : Option (ContractInScope pol) :=
          if !depEc.req.isLitTrue then
            some {
              calleeMod     := dep.cm.surface.modName
              calleeDepIdx? := some dep.modIdx
              calleeName    := importedName
              calleeImpTys  := depImpTys
              sig           := sig
              hasReq        := true
              calleeReq     := reqTerm
            }
          else none
        pure (paramRefs, retRef, cis?)
      else
        elabFail fp "E_CONTRACT_SIG_MISMATCH"
          s!"Imported contract signature mismatch for '{dep.cm.surface.modName}.{importedName}': expected '{sig.pretty}', got '{depSig.pretty}'." sp

private def bindImports {brands : List BrandMeta} {impTys Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands)
    (depInfos : List (Pass2ModInfo (projectPol brands)))
    (ctx : Ctx (projectPol brands) Γ)
    (lc : LetChain (projectPol brands) env.modName impTys Γ)
    (contractScope : List (String × ContractInScope (projectPol brands)))
    (fnScope : List (String × FnScopeEntry (projectPol brands) env.modName impTys))
    (symOrigin : List (String × (String × String)))
    (referencedPreds : List String)
    (remDecls : List RawDecl) :
    List (Mod × String × String × Span) →
    ElabM (DeclsElabRes (projectPol brands) env.modName impTys Γ lc)
  | [] => elabDecls env ctx lc contractScope fnScope symOrigin [] [] referencedPreds remDecls
  | (depMod, imported, localName, sp) :: rest =>
      match ctx.lookup s!"<mod:{depMod}>" with
      | some ⟨.modRec depExps, mem⟩ =>
          match projectExport imported depExps (.var mem) with
          | some ⟨sig, rhs⟩ => do
              checkFreshBind env ctx localName sp
              let depInfo ← match depInfos.find? (fun d => d.cm.surface.modName == depMod) with
                | some d => pure d
                | none => elabFail env.fp "E_UNKNOWN_MOD" s!"Missing dependency metadata for '{depMod}'." sp
              match sig, rhs with
              | .val d, rhs =>
                  let valRefOf : RefOf (projectPol brands) d :=
                    match lookupAssoc depInfo.exportedValRefs imported with
                    | some r =>
                        if h : r.erased = d then h ▸ r.ref
                        else RefOf.plain d
                    | none => RefOf.plain d
                  let valRef : RefDataTy (projectPol brands) := ⟨d, valRefOf⟩
                  let lc' : LetChain (projectPol brands) env.modName impTys (d.toRTy :: Γ) := .bind lc rhs
                  let tailRes ← bindImports env depInfos (.cons localName (.val valRef) ctx) lc'
                    contractScope fnScope symOrigin referencedPreds remDecls rest
                  pure {
                    exports           := tailRes.exports
                    body              := termLetIn rhs tailRes.body
                    exportContracts   := tailRes.exportContracts
                    localObls         := tailRes.localObls
                    callObls          := tailRes.callObls
                    effFns            := tailRes.effFns
                    fnDeps            := tailRes.fnDeps
                    exportedRefTypes  := tailRes.exportedRefTypes
                    exportedRefVars   := tailRes.exportedRefVars
                    exportedShapes    := tailRes.exportedShapes
                    exportedCapShapes := tailRes.exportedCapShapes
                    exportedCapTypes  := tailRes.exportedCapTypes
                    exportedEffFns    := tailRes.exportedEffFns
                    exportedSecrets   := tailRes.exportedSecrets
                    exportedPreds     := tailRes.exportedPreds
                    exportedValRefs   := tailRes.exportedValRefs
                    hSound            := tailRes.hSound
                  }
              | .fn f, rhs =>
                  let (paramRefs, retRef, cis?) ← lookupImportedFnInfo env.fp sp depInfo imported f
                  let nextScope := match cis? with
                    | some cis => (localName, cis) :: contractScope
                    | none     => contractScope
                  let fnEntry : FnScopeEntry (projectPol brands) env.modName impTys := {
                    sig         := f
                    paramRefs   := paramRefs
                    retRef      := retRef
                    hasReq      := cis?.isSome
                    bodyClosed? := none
                  }
                  let nextPredScope :=
                    match lookupAssoc depInfo.exportedPreds imported with
                    | some ⟨c, pr⟩ =>
                        (localName, { carrierTy := c, predRef := pr, isRuntime := true }) :: env.predScope
                    | none => env.predScope
                  let env' := { env with predScope := nextPredScope }
                  let lc' : LetChain (projectPol brands) env.modName impTys (f.toRTy :: Γ) := .bind lc rhs
                  let tailRes ← bindImports env' depInfos (.cons localName (.fn f paramRefs retRef) ctx)
                    lc' nextScope ((localName, fnEntry) :: fnScope) symOrigin referencedPreds remDecls rest
                  pure {
                    exports           := tailRes.exports
                    body              := termLetIn rhs tailRes.body
                    exportContracts   := tailRes.exportContracts
                    localObls         := tailRes.localObls
                    callObls          := tailRes.callObls
                    effFns            := tailRes.effFns
                    fnDeps            := tailRes.fnDeps
                    exportedRefTypes  := tailRes.exportedRefTypes
                    exportedRefVars   := tailRes.exportedRefVars
                    exportedShapes    := tailRes.exportedShapes
                    exportedCapShapes := tailRes.exportedCapShapes
                    exportedCapTypes  := tailRes.exportedCapTypes
                    exportedEffFns    := tailRes.exportedEffFns
                    exportedSecrets   := tailRes.exportedSecrets
                    exportedPreds     := tailRes.exportedPreds
                    exportedValRefs   := tailRes.exportedValRefs
                    hSound            := tailRes.hSound
                  }
          | none => do
              let depInfo? := depInfos.find? (fun d => d.cm.surface.modName == depMod)
              let isEffExport := match depInfo? with
                | some d => d.exportedEffFns.contains imported
                | none   => false
              if isEffExport then
                let env' := { env with effFnNames := localName :: env.effFnNames }
                bindImports env' depInfos ctx lc contractScope fnScope symOrigin referencedPreds remDecls rest
              else if env.isBoundDecl localName then
                bindImports env depInfos ctx lc contractScope fnScope symOrigin referencedPreds remDecls rest
              else
                elabFail env.fp "E_UNKNOWN_IMPORT"
                  s!"Module '{depMod}' does not export value '{imported}' (types require 'import type')." sp
      | _ => elabFail env.fp "E_UNKNOWN_MOD" s!"Missing dependency record for '{depMod}'." sp

private def buildDepCtx {pol : BoundaryPolicy} :
    (deps : List (Pass2ModInfo pol)) →
    Ctx pol (deps.map (fun d => exportsToRTy d.cm.surface.exports))
  | [] => .nil
  | d :: rest => .cons s!"<mod:{d.cm.surface.modName}>" (.modRec d.cm.surface.exports) (buildDepCtx rest)

private def addSpecDeps (selfMod : Mod) (rtDeps : List Mod) (acc : List Mod) (cands : List Mod) : List Mod :=
  cands.foldl (fun a m =>
    if m == selfMod || rtDeps.contains m || a.contains m then a else a ++ [m]) acc

private def elabModule {brands : List BrandMeta}
    (curModIdx : Nat)
    (prev : List (Pass2ModInfo (projectPol brands))) (pm : Pass1Mod) :
    ElabM (Pass2ModInfo (projectPol brands)) := do
  let depInfos ← pm.depNames.mapM fun depMod =>
    match prev.find? (fun info => info.cm.base.modName == depMod) with
    | some info => pure info
    | none      => elabFail pm.file.filePath "E_UNKNOWN_MOD" s!"Dependency '{depMod}' not elaborated."
  -- Populate initial refTypeEnv / refVarEnv / shapeScope / capShapeScope / capTypeEnv / specDepNames from sound-file imports
  let mut initRefTypeEnv : List (String × RefDataTy (projectPol brands)) := []
  let mut initRefVarEnv : List (String × List (String × RefVariantFieldTy (projectPol brands))) := []
  let mut initShapeScope : List (String × ShapeInfo (projectPol brands)) := []
  let mut initCapShapeScope : List (String × CapShapeInfo (projectPol brands)) := []
  let mut initCapTypeEnv : List (String × ResolvedCapType (projectPol brands)) := []
  let mut specDepNames : List Mod := []
  for imp in pm.file.imports do
    if imp.kind == "sound-file" then
      let some srcInfo := prev.find? (fun info => info.cm.base.modName == imp.resolvedMod)
        | elabFail pm.file.filePath "E_UNKNOWN_MOD" s!"Unresolved sound module '{imp.resolvedMod}'." imp.span
      for n in imp.names do
        if imp.typeOnly then
          if let some refTy := lookupAssoc srcInfo.exportedRefTypes n.imported then
            initRefTypeEnv := (n.localName, refTy) :: initRefTypeEnv
            if refTy.hasRefs then
              specDepNames := addSpecDeps pm.file.modName pm.depNames specDepNames
                (imp.resolvedMod :: refTy.predMods)
          else if let some refVfs := lookupAssoc srcInfo.exportedRefVars n.imported then
            initRefVarEnv := (n.localName, refVfs) :: initRefVarEnv
            if variantListHasRefs refVfs then
              specDepNames := addSpecDeps pm.file.modName pm.depNames specDepNames
                (imp.resolvedMod :: variantListPredMods refVfs)
          else if let some si := lookupAssoc srcInfo.exportedShapes n.imported then
            initShapeScope := (n.localName, { si with isRuntime := false }) :: initShapeScope
            if si.ty.hasRefs then
              specDepNames := addSpecDeps pm.file.modName pm.depNames specDepNames
                (imp.resolvedMod :: si.ty.predMods)
          else if let some csi := lookupAssoc srcInfo.exportedCapShapes n.imported then
            initCapShapeScope := (n.localName, { csi with isRuntime := false }) :: initCapShapeScope
            if csi.shape.hasRefs then
              specDepNames := addSpecDeps pm.file.modName pm.depNames specDepNames
                (imp.resolvedMod :: csi.shape.predMods)
          else if let some cty := lookupAssoc srcInfo.exportedCapTypes n.imported then
            initCapTypeEnv := (n.localName, cty) :: initCapTypeEnv
            if cty.hasRefs then
              specDepNames := addSpecDeps pm.file.modName pm.depNames specDepNames
                (imp.resolvedMod :: cty.predMods)
          else
            elabFail pm.file.filePath "E_UNKNOWN_TYPE_IMPORT"
              s!"Module '{imp.resolvedMod}' does not export type '{n.imported}'." imp.span
        else
          -- Value-imported Brand/Opaque/Secret also brings its refined companion type into scope
          if let some _ := lookupAssoc pm.tagScope n.localName then
            if let some refTy := lookupAssoc srcInfo.exportedRefTypes n.imported then
              initRefTypeEnv := (n.localName, refTy) :: initRefTypeEnv
              if refTy.hasRefs then
                specDepNames := addSpecDeps pm.file.modName pm.depNames specDepNames refTy.predMods
          else if let some si := lookupAssoc srcInfo.exportedShapes n.imported then
            initShapeScope := (n.localName, { si with isRuntime := true }) :: initShapeScope
            if si.ty.hasRefs then
              specDepNames := addSpecDeps pm.file.modName pm.depNames specDepNames
                (imp.resolvedMod :: si.ty.predMods)
          else if let some csi := lookupAssoc srcInfo.exportedCapShapes n.imported then
            initCapShapeScope := (n.localName, { csi with isRuntime := true }) :: initCapShapeScope
            if csi.shape.hasRefs then
              specDepNames := addSpecDeps pm.file.modName pm.depNames specDepNames
                (imp.resolvedMod :: csi.shape.predMods)
  let pass1TypeNames := pm.typeEnv.map (·.1) ++ pm.varEnv.map (·.1)
  let pass1ShapeNames := pm.file.decls.filterMap fun
    | .shapeDecl _ n _ _ => some n
    | _ => none
  let env : ElabEnv brands := {
    fp              := pm.file.filePath
    modName         := pm.file.modName
    refTypeEnv      := initRefTypeEnv
    refVarEnv       := initRefVarEnv
    shapeScope      := initShapeScope
    capShapeScope   := initCapShapeScope
    capTypeEnv      := initCapTypeEnv
    predScope       := []
    invalidPredInfo := []
    pass1TypeNames  := pass1TypeNames
    pass1ShapeNames := pass1ShapeNames
    tagScope        := pm.tagScope
    hasDataImport   := pm.hasDataImport
    hasListImport   := pm.hasListImport
    hasEffImport    := pm.hasEffImport
    hasCapImport    := pm.hasCapImport
    hasResImport    := pm.hasResImport
    effFnNames      := []
    inPredFn        := false
  }
  let depCtx := buildDepCtx depInfos
  let valueImps : List (Mod × String × String × Span) :=
    pm.file.imports.foldl (fun acc imp =>
      if imp.kind == "sound-file" && !imp.typeOnly then
        acc ++ imp.names.map (fun n => (imp.resolvedMod, n.imported, n.localName, imp.span))
      else acc) []
  let initSymOrigin : List (String × (String × String)) :=
    pm.file.imports.foldl (fun acc imp =>
      if imp.kind == "sound-file" then
        acc ++ imp.names.map (fun n => (n.localName, (imp.resolvedMod, n.imported)))
      else acc) []
  let referencedPreds := collectReferencedPreds pm.file.decls
  let res ← bindImports env depInfos depCtx .nil [] [] initSymOrigin referencedPreds pm.file.decls valueImps
  let surface : ModSurfaceMeta := {
    modName         := pm.file.modName
    filePath        := pm.file.filePath
    exports         := res.exports
    depNames        := pm.depNames
    exportedShapes  := res.exportedShapes.map (·.1) ++ res.exportedCapShapes.map (·.1)
    exportedSecrets := res.exportedSecrets
    fnDeps          := res.fnDeps
  }
  let impTys := depInfos.map (fun d => exportsToRTy d.cm.surface.exports)
  let contracts : ModContractInfo (projectPol brands) surface impTys := {
    exportContracts := res.exportContracts
    localObls       := res.localObls
    callObls        := res.callObls
    specDepNames    := specDepNames
  }
  let cm : CheckedMod (projectPol brands) := {
    surface    := surface
    impTys     := impTys
    body       := res.body
    contracts  := contracts
    hContracts := fun resolveEnv depEnv hAll name sig ec hMem f hProj =>
      res.hSound resolveEnv depEnv hAll name sig ec hMem f (by simpa [LetChain.evalEnv, surface] using hProj)
    effFns     := res.effFns
  }
  pure {
    modIdx            := curModIdx
    cm                := cm
    exportedRefTypes  := res.exportedRefTypes.map fun (k, τ) => (k, τ.pinSelf curModIdx)
    exportedRefVars   := res.exportedRefVars.map fun (k, vfs) => (k, pinRefVariantList curModIdx vfs)
    exportedShapes    := res.exportedShapes.map fun (k, si) => (k, { si with ty := si.ty.pinSelf curModIdx })
    exportedCapShapes := res.exportedCapShapes.map fun (k, csi) => (k, { csi with shape := csi.shape.pinSelf curModIdx })
    exportedCapTypes  := res.exportedCapTypes.map fun (k, c) => (k, c.pinSelf curModIdx)
    exportedEffFns    := res.exportedEffFns
    exportedPreds     := res.exportedPreds.map fun (k, ⟨c, pr⟩) => (k, ⟨c, pr.pinSelf curModIdx⟩)
    exportedValRefs   := res.exportedValRefs.map fun (k, τ) => (k, τ.pinSelf curModIdx)
  }

/-! ## 3. Entrypoint `checkProject` -/

def checkProject (req : RawProject) : ElabM VerifiedProject := do
  if req.files.isEmpty then
    elabFail "<project>" "E_EMPTY_PROJECT" "No '*.sound.ts' files provided."
  if hasDuplicateNames (req.files.map (·.modName)) then
    elabFail "<project>" "E_DUPLICATE_MOD" "Duplicate sound module name in project."
  let sorted ← match topoSortSoundFiles req.files with
    | .ok fs   => pure fs
    | .error e => elabFail "<project>" "E_IMPORT_CYCLE" e
  -- Pass 1: resolve Brand / Opaque / Secret & erased types in topological order
  let mut p1Mods : List Pass1Mod := []
  let mut allBrands : List BrandMeta := []
  let mut p1SecretTags : List Tag := []
  for f in sorted do
    let (pm, bs, stags) ← pass1File p1Mods f
    p1Mods := p1Mods ++ [pm]
    allBrands := allBrands ++ bs
    p1SecretTags := p1SecretTags ++ stags
  -- CRITICAL: enforce global tag uniqueness across ALL Brand, Opaque, AND Secret declarations so
  -- every declared Secret tag is strictly disjoint from `allBrands` (`findBrandMeta = none`).
  if hasDuplicateNames (allBrands.map (·.tag) ++ p1SecretTags) then
    elabFail "<project>" "E_DUPLICATE_BRAND_TAG"
      "Duplicate Brand, Opaque, or Secret tag in project (all tags must be globally unique and disjoint)."
  if hUniq : hasDuplicateNames (allBrands.map (·.tag)) = false then
    -- Pass 2: elaborate every module in topological order
    let mut pass2List : List (Pass2ModInfo (projectPol allBrands)) := []
    for pm in p1Mods do
      let info ← elabModule pass2List.length pass2List pm
      pass2List := pass2List ++ [info]
    match VerifiedProject.assemble allBrands hUniq (pass2List.map (·.cm)) with
    | .ok vp   => pure vp
    | .error e => elabFail "<project>" "E_LINK_MISMATCH" e
  else
    elabFail "<project>" "E_DUPLICATE_BRAND_TAG" "Duplicate Brand/Opaque tag declared in project."

end SoundTs
