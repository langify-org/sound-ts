import SoundTs.Model.Contract
import SoundTs.Model.Effect
import SoundTs.Frontend.Ir
import SoundTs.Frontend.TypeRes
import SoundTs.Frontend.Typing
import SoundTs.Frontend.Narrow

/-!
  SoundTs/Frontend/EffCtx.lean
  ============================
  Algebraic-effect Frontend resolvers (`CapRow`, `Capability`, `Resource`, `Eff`),
  `EffVarCtx`, `EffTermRes`, and effectful branch narrowing helpers (isolating
  `SoundTs.Model.Effect` cleanly from pure `TypeRes`, `Typing`, `Narrow`, and `ElabExpr`).
-/

namespace SoundTs

open Residual

def ResolvedCapType.collectSpecs {pol : BoundaryPolicy} (c : ResolvedCapType pol) :
    List CapSpec × List ResSpec :=
  c.fold ([], []) (fun (c₁, r₁) (c₂, r₂) => (c₁ ++ c₂, r₁ ++ r₂))
    (fun n a r => ([⟨n, a.erased, r.erased⟩], []))
    (fun n a h => ([], [⟨n, a.erased, h.erased⟩]))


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

private def checkCapRowNamesNonEmpty (fp : String) (sp : Span) (ls : List String) : ElabM (List String) :=
  if ls.any String.isEmpty then
    elabFail fp "E_INVALID_CAP_NAME" "Capability/resource name must be a non-empty string literal." sp
  else pure ls

private def collectCapRowNames {pol : BoundaryPolicy} (fp : String) (tctx : TypeResCtx pol) (sp : Span) :
    (t : RawType) → ElabM (List String)
  | .prim "never" => pure []
  | .strLit s => checkCapRowNamesNonEmpty fp sp [s]
  | .data inner => do
      checkDataImport fp tctx.hasDataImport sp
      collectCapRowNames fp tctx sp inner
  | .ref name =>
      match lookupAssoc tctx.typeEnv name with
      | some ⟨⟨false, .strEnum ls⟩, _⟩ => checkCapRowNamesNonEmpty fp sp ls
      | some _ => elabFail fp "E_UNSUPPORTED_TYPE" s!"Capability row must be string literals or 'never', got '{name}'." sp
      | none =>
          if tctx.pass1Names.contains name then
            elabFail fp "E_REFINEMENT_CYCLE"
              s!"Type '{name}' is referenced before its declaration in source order (circular or forward-referenced refinement types are forbidden)." sp
          else
            elabFail fp "E_UNKNOWN_TYPE" s!"Capability row must be string literals or 'never', got '{name}'." sp
  | .inferShape shapeName =>
      match lookupAssoc tctx.shapeScope shapeName with
      | some si =>
          match si.ty with
          | ⟨⟨false, .strEnum ls⟩, _⟩ => checkCapRowNamesNonEmpty fp sp ls
          | _ => elabFail fp "E_UNSUPPORTED_TYPE"
              s!"Capability row in 'Eff<CapRow, Ret>' must be string literals or 'never', got 'InferShape<typeof {shapeName}>'." sp
      | none =>
          if tctx.pass1ShapeNames.contains shapeName then
            elabFail fp "E_SHAPE_CYCLE"
              s!"Shape '{shapeName}' is referenced before its declaration in source order (cyclic or forward-referenced Shapes are forbidden)." sp
          else
            elabFail fp "E_UNKNOWN_SHAPE" s!"Unknown Shape '{shapeName}' in InferShape<typeof {shapeName}>." sp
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
    | .cap sName () sResRef, .cap tName _ tResRef => do
        if sName != tName then
          elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
            s!"Boundary capability parameter '{pName}': Shape.cap name '{sName}' does not match Capability<\"{tName}\", ...>." sp
        checkBoundaryRefMatch fp s!"{pName} (capability '{tName}' response)" sp sResRef tResRef
    | .res sName () sHandleRef, .res tName _ tHandleRef => do
        if sName != tName then
          elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
            s!"Boundary resource parameter '{pName}': Shape.res name '{sName}' does not match Resource<\"{tName}\", ...>." sp
        checkBoundaryRefMatch fp s!"{pName} (resource '{tName}' handle)" sp sHandleRef tHandleRef
    | .capRecord sFs, .capRecord tFs =>
        checkBoundaryCapRecordFieldsMatch fp pName sp sFs tFs
    | .cap sName () _, .res tName _ _ =>
        elabFail fp "E_BOUNDARY_TYPE_MISMATCH"
          s!"Boundary parameter '{pName}': expected Shape.res(\"{tName}\", ...) for Resource, got Shape.cap(\"{sName}\", ...)." sp
    | .res sName () _, .cap tName _ _ =>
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


/-! ## 6. Algebraic Effect Context, Renamings, `EffTermRes`, & Branch Narrowing Helpers -/

def memInsertList {τ : RTy tsPrimSig} :
    ∀ (pre mid : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ (pre ++ Γ) → Mem (sig := tsPrimSig) τ (pre ++ (mid ++ Γ))
  | [],      mid, _, x        => memWeakenLeft mid x
  | _ :: _,  _,   _, .here    => .here
  | _ :: ps, mid, _, .there x => .there (memInsertList ps mid x)

def memHereAfter {a : RTy tsPrimSig} :
    ∀ (pre : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) a (pre ++ a :: Γ)
  | [],      _ => .here
  | _ :: ps, _ => .there (memHereAfter ps)

def memWeakenMiddleRight {τ : RTy tsPrimSig} :
    ∀ (pre xs ys : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ (pre ++ (xs ++ Γ)) →
      Mem (sig := tsPrimSig) τ (pre ++ ((xs ++ ys) ++ Γ))
  | [],      [],      ys, _, x        => memWeakenLeft ys x
  | [],      _ :: _,  _,  _, .here    => .here
  | [],      _ :: xs, ys, _, .there x => .there (memWeakenMiddleRight [] xs ys x)
  | _ :: _,  _,       _,  _, .here    => .here
  | _ :: ps, xs,      ys, _, .there x => .there (memWeakenMiddleRight ps xs ys x)

def memWeakenMiddleLeft {τ : RTy tsPrimSig} :
    ∀ (pre xs ys : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ (pre ++ (ys ++ Γ)) →
      Mem (sig := tsPrimSig) τ (pre ++ ((xs ++ ys) ++ Γ))
  | [],      xs, ys, Γ, x =>
      have h : xs ++ (ys ++ Γ) = (xs ++ ys) ++ Γ := (List.append_assoc xs ys Γ).symm
      h ▸ memWeakenLeft xs x
  | _ :: _,  _,  _,  _, .here    => .here
  | _ :: ps, xs, ys, _, .there x => .there (memWeakenMiddleLeft ps xs ys x)

def memSwapToEffBody {τ : RTy tsPrimSig} :
    ∀ (ps ss : List (RTy tsPrimSig)) {imp : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ ((ps ++ ss) ++ imp) →
      Mem (sig := tsPrimSig) τ ((ss ++ ps) ++ imp)
  | [], _, _, x => by simpa using x
  | p :: ps, ss, imp, x =>
      match x with
      | .here =>
          have h : ss ++ (τ :: (ps ++ imp)) = (ss ++ (τ :: ps)) ++ imp := by simp [List.append_assoc]
          h ▸ memHereAfter ss
      | .there x' =>
          let x'' : Mem τ ((ss ++ ps) ++ imp) := memSwapToEffBody ps ss x'
          have h1 : (ss ++ ps) ++ imp = ss ++ (ps ++ imp) := by simp [List.append_assoc]
          have h2 : ss ++ (p :: (ps ++ imp)) = (ss ++ (p :: ps)) ++ imp := by simp [List.append_assoc]
          h2 ▸ memInsertAt ss (h1 ▸ x'')

/-- Local typing context for cold `Eff` variables (`const job = Eff.do(...)`), kept strictly
    separate from pure `Ctx` so `.tvar "Eff"` never leaks into pure `CallObl`s.
    Each binding records both its return type and its capability/resource row so local
    `Eff<Row, T>` annotations cannot silently launder effects through intermediate variables. -/
inductive EffVarCtx (pol : BoundaryPolicy) : List (RTy tsPrimSig) → Type where
  | nil  : EffVarCtx pol []
  | cons (name : String) (retTy : RefDataTy pol) (effRow : List String)
      {Γ : List (RTy tsPrimSig)} (rest : EffVarCtx pol Γ) :
      EffVarCtx pol (.tvar "Eff" :: Γ)

def EffVarCtx.lookup {pol : BoundaryPolicy} :
    ∀ {Γ}, EffVarCtx pol Γ → String → Option (RefDataTy pol × List String × Mem (sig := tsPrimSig) (.tvar "Eff") Γ)
  | _, .nil, _ => none
  | _, .cons n r row rest, target =>
      if n == target then some (r, row, .here)
      else (rest.lookup target).map fun (r', row', m) => (r', row', .there m)

def EffVarCtx.contains {pol : BoundaryPolicy} {Γ} (ev : EffVarCtx pol Γ) (name : String) : Bool :=
  (ev.lookup name).isSome

/-- Result of elaborating an algebraic effect expression or `Eff.do` block in local pure context
    `extra`, cold effect-variable context `effΓ`, and module context `Γ_mod`. -/
structure EffTermRes (pol : BoundaryPolicy) (m : Mod)
    (extra effΓ Γ_mod impTys : List (RTy tsPrimSig))
    (allowedCaps allowedRes : List String) where
  retTy         : RefDataTy pol
  slots         : List EffSlot
  hSlotsAllowed : ∀ s ∈ slots, s.allowedIn allowedCaps allowedRes
  term          : Term tsPrimSig pol m (extra ++ (effΓ ++ (slots.map EffSlot.toRTy ++ Γ_mod))) (.tvar "Eff")
  obls          : List (CallObl pol impTys)
  varRow        : List String := []

def EffTermRes.usedEffRow {pol : BoundaryPolicy} {m : Mod}
    {extra effΓ Γ_mod impTys : List (RTy tsPrimSig)} {allowedCaps allowedRes : List String}
    (r : EffTermRes pol m extra effΓ Γ_mod impTys allowedCaps allowedRes) : List String :=
  let slotNames := r.slots.filterMap fun
    | .cap s => some s.capName
    | .res s => some s.resName
    | _ => none
  dedupList (slotNames ++ r.varRow)

def EffTermRes.weakenAllowed {pol : BoundaryPolicy} {m : Mod}
    {extra effΓ Γ_mod impTys : List (RTy tsPrimSig)}
    {subCaps subRes allowedCaps allowedRes : List String}
    (hCaps : ∀ c ∈ subCaps, c ∈ allowedCaps)
    (hRes : ∀ r ∈ subRes, r ∈ allowedRes)
    (r : EffTermRes pol m extra effΓ Γ_mod impTys subCaps subRes) :
    EffTermRes pol m extra effΓ Γ_mod impTys allowedCaps allowedRes :=
  { r with
    hSlotsAllowed := fun s hs =>
      match s, r.hSlotsAllowed s hs with
      | .pure _,    _  => trivial
      | .fail,      _  => trivial
      | .bind _,    _  => trivial
      | .par,       _  => trivial
      | .forEach _, _  => trivial
      | .cap sc,    hc => hCaps sc.capName hc
      | .res sr,    hr => hRes sr.resName hr }

def mergeEffRetTy {pol : BoundaryPolicy} (fp : String) (sp : Span)
    (τ₁ τ₂ : RefDataTy pol) : ElabM (RefDataTy pol) :=
  if hEq : τ₁.erased = τ₂.erased then
    let r₂ : RefOf pol τ₁.erased := hEq ▸ τ₂.ref
    if r₂.coversRefs τ₁.ref then pure τ₁
    else if τ₁.ref.coversRefs r₂ then pure τ₂
    else pure (RefDataTy.plain τ₁.erased)
  else
    elabFail fp "E_TYPE_MISMATCH"
      s!"Effect branches have incompatible return types '{τ₁.erased.pretty}' and '{τ₂.erased.pretty}'." sp

def liftPureTermToEff {pol : BoundaryPolicy} {m : Mod}
    (extra effΓ : List (RTy tsPrimSig)) (slots : List EffSlot)
    {Γ_mod : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (t : Term tsPrimSig pol m (extra ++ Γ_mod) τ) :
    Term tsPrimSig pol m (extra ++ (effΓ ++ (slots.map EffSlot.toRTy ++ Γ_mod))) τ :=
  t.rename fun x =>
    have h : extra ++ ((effΓ ++ slots.map EffSlot.toRTy) ++ Γ_mod) =
             extra ++ (effΓ ++ (slots.map EffSlot.toRTy ++ Γ_mod)) := by
      simp [List.append_assoc]
    h ▸ memInsertList extra (effΓ ++ slots.map EffSlot.toRTy) x

def EffTermRes.weakenSlotsRight {pol : BoundaryPolicy} {m : Mod}
    {extra effΓ Γ_mod impTys : List (RTy tsPrimSig)} {allowedCaps allowedRes : List String}
    (r : EffTermRes pol m extra effΓ Γ_mod impTys allowedCaps allowedRes)
    (slots₂ : List EffSlot) :
    Term tsPrimSig pol m
      (extra ++ (effΓ ++ ((r.slots ++ slots₂).map EffSlot.toRTy ++ Γ_mod))) (.tvar "Eff") :=
  have h1 : extra ++ (effΓ ++ (r.slots.map EffSlot.toRTy ++ Γ_mod)) =
            (extra ++ effΓ) ++ (r.slots.map EffSlot.toRTy ++ Γ_mod) := by
    simp [List.append_assoc]
  have h2 : (extra ++ effΓ) ++ ((r.slots.map EffSlot.toRTy ++ slots₂.map EffSlot.toRTy) ++ Γ_mod) =
            extra ++ (effΓ ++ ((r.slots ++ slots₂).map EffSlot.toRTy ++ Γ_mod)) := by
    simp [List.append_assoc, List.map_append]
  (h1 ▸ r.term).rename fun x => h2 ▸ memWeakenMiddleRight (extra ++ effΓ) (r.slots.map EffSlot.toRTy) (slots₂.map EffSlot.toRTy) x

def EffTermRes.weakenSlotsLeft {pol : BoundaryPolicy} {m : Mod}
    {extra effΓ Γ_mod impTys : List (RTy tsPrimSig)} {allowedCaps allowedRes : List String}
    (slots₁ : List EffSlot)
    (r : EffTermRes pol m extra effΓ Γ_mod impTys allowedCaps allowedRes) :
    Term tsPrimSig pol m
      (extra ++ (effΓ ++ ((slots₁ ++ r.slots).map EffSlot.toRTy ++ Γ_mod))) (.tvar "Eff") :=
  have h1 : extra ++ (effΓ ++ (r.slots.map EffSlot.toRTy ++ Γ_mod)) =
            (extra ++ effΓ) ++ (r.slots.map EffSlot.toRTy ++ Γ_mod) := by
    simp [List.append_assoc]
  have h2 : (extra ++ effΓ) ++ ((slots₁.map EffSlot.toRTy ++ r.slots.map EffSlot.toRTy) ++ Γ_mod) =
            extra ++ (effΓ ++ ((slots₁ ++ r.slots).map EffSlot.toRTy ++ Γ_mod)) := by
    simp [List.append_assoc, List.map_append]
  (h1 ▸ r.term).rename fun x => h2 ▸ memWeakenMiddleLeft (extra ++ effΓ) (slots₁.map EffSlot.toRTy) (r.slots.map EffSlot.toRTy) x

theorem hSlotsAllowed_append {allowedCaps allowedRes : List String} {s₁ s₂ : List EffSlot}
    (h₁ : ∀ s ∈ s₁, s.allowedIn allowedCaps allowedRes)
    (h₂ : ∀ s ∈ s₂, s.allowedIn allowedCaps allowedRes) :
    ∀ s ∈ s₁ ++ s₂, s.allowedIn allowedCaps allowedRes :=
  fun s hm => (List.mem_append.mp hm).elim (h₁ s) (h₂ s)

theorem hSlotsAllowed_cons {allowedCaps allowedRes : List String} {hd : EffSlot} {tl : List EffSlot}
    (hh : hd.allowedIn allowedCaps allowedRes)
    (ht : ∀ s ∈ tl, s.allowedIn allowedCaps allowedRes) :
    ∀ s ∈ hd :: tl, s.allowedIn allowedCaps allowedRes :=
  fun s hm => (List.mem_cons.mp hm).elim (fun heq => heq ▸ hh) (ht s)

private def effBranchAlg {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod effΓ : List (RTy tsPrimSig)} {allowedCaps allowedRes : List String}
    (paramΓ : List (RTy tsPrimSig)) (fp : String) (sp : Span) :
    BranchAlgebra pol m impTys Γ_mod (fun loc => loc ++ paramΓ)
      (fun loc => EffTermRes pol m (loc ++ paramΓ) effΓ Γ_mod impTys allowedCaps allowedRes) where
  mkCaseSum {loc _ _} scrut extraObls inlRes inrRes := do
    let retTy ← mergeEffRetTy fp sp inlRes.retTy inrRes.retTy
    let s := liftPureTermToEff (loc ++ paramΓ) effΓ (inlRes.slots ++ inrRes.slots) scrut
    pure {
      retTy         := retTy
      slots         := inlRes.slots ++ inrRes.slots
      hSlotsAllowed := hSlotsAllowed_append inlRes.hSlotsAllowed inrRes.hSlotsAllowed
      term          := .caseSum s (inlRes.weakenSlotsRight inrRes.slots) (inrRes.weakenSlotsLeft inlRes.slots)
      obls          := extraObls ++ inlRes.obls ++ inrRes.obls
      varRow        := inlRes.varRow ++ inrRes.varRow
    }
  mkIte {loc} condT extraObls thnRes elsRes := do
    let retTy ← mergeEffRetTy fp sp thnRes.retTy elsRes.retTy
    let c := liftPureTermToEff (loc ++ paramΓ) effΓ (thnRes.slots ++ elsRes.slots) condT
    pure {
      retTy         := retTy
      slots         := thnRes.slots ++ elsRes.slots
      hSlotsAllowed := hSlotsAllowed_append thnRes.hSlotsAllowed elsRes.hSlotsAllowed
      term          := .ite c (thnRes.weakenSlotsRight elsRes.slots) (elsRes.weakenSlotsLeft thnRes.slots)
      obls          := extraObls ++ thnRes.obls ++ elsRes.obls
      varRow        := thnRes.varRow ++ elsRes.varRow
    }
  mkUnpackPair innerRes :=
    pure {
      innerRes with
      term := termLetIn (.fst (.var .here)) (termLetIn (.snd (.var (.there .here))) innerRes.term)
    }

/-- Single-condition narrowing branch combinator for algebraic effect branches (`EffTermRes`),
    delegating to the unified `elabSingleNarrowBranchWith` + `effBranchAlg`. -/
def elabSingleNarrowBranchEff {brands : List BrandMeta}
    {impTys Γ_mod loc effΓ : List (RTy tsPrimSig)}
    {allowedCaps allowedRes : List String}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) env.modName
      (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ impTys))
    (ctx : Ctx (projectPol brands) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod))
    (cond : RawExpr)
    (fallbackCond : ElabM (RefTerm (projectPol brands) env.modName
      ((loc ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool))))
    (elabThn : ∀ {loc' : List (RTy tsPrimSig)},
      PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ impTys) →
      Ctx (projectPol brands) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) →
      ElabM (EffTermRes (projectPol brands) env.modName
        (loc' ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes))
    (elabEls : ∀ {loc' : List (RTy tsPrimSig)},
      PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ impTys) →
      Ctx (projectPol brands) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) →
      ElabM (EffTermRes (projectPol brands) env.modName
        (loc' ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes)) :
    ElabM (EffTermRes (projectPol brands) env.modName
      (loc ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes) :=
  elabSingleNarrowBranchWith (fun l => l ++ octx.paramTys.map DataTy.toRTy) (fun _ _ => rfl) _
    (effBranchAlg (octx.paramTys.map DataTy.toRTy) env.fp (rawSpan cond))
    env octx pf ctx cond fallbackCond elabThn elabEls

def finishAndBranchEff {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod loc effΓ : List (RTy tsPrimSig)} {allowedCaps allowedRes : List String}
    (fp : String) (sp : Span)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m
      (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ impTys))
    (ctx : Ctx (projectPol brands) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod))
    (andRes : AndRes (projectPol brands) m ((loc ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod))
    (condObs : List (CallObl (projectPol brands) impTys))
    (elabThn : ∀ {loc' : List (RTy tsPrimSig)},
      PathFrame tsPrimSig (projectPol brands) m
        (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ impTys) →
      Ctx (projectPol brands) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) →
      ElabM (EffTermRes (projectPol brands) m
        (loc' ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes))
    (elabEls : ∀ {loc' : List (RTy tsPrimSig)},
      PathFrame tsPrimSig (projectPol brands) m
        (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ impTys) →
      Ctx (projectPol brands) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) →
      ElabM (EffTermRes (projectPol brands) m
        (loc' ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes)) :
    ElabM (EffTermRes (projectPol brands) m
      (loc ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes) :=
  finishAndBranchWith (fun l => l ++ octx.paramTys.map DataTy.toRTy) (fun _ _ => rfl) _
    (effBranchAlg (octx.paramTys.map DataTy.toRTy) fp sp)
    octx pf ctx andRes condObs elabThn elabEls

end SoundTs
