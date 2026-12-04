import SoundTs.Model.Project
import SoundTs.Frontend.Ir

/-!
  SoundTs/Frontend/Elaborate.lean
  ================================
  Minimal 2-pass bidirectional elaborator from syntax-validated `RawProject` (`*.sound.ts` files)
  into a policy-checked `VerifiedProject` (defined in `SoundTs.Model.Project`):
  - Pass 1: Collect unique `BrandMeta`s (`Brand` / `Opaque`), unified `TagInfo` scopes
            (`brand owner mode` | `secret`), & type aliases in topological order with strict
            `seenTop` & single-companion hygiene.
  - Pass 2: Bidirectional elaboration (`checkExpr` / `synthExpr` / `checkStmts`) directly into
            `Residual.Term tsPrimSig (projectPol brands)` with `ensures`-only `ModObl`s, unified
            `CallObl` `callRequires` extraction, and machine-checked `ModContractInfo.SoundFor`
            proofs → `CheckedMod` → well-linked `ModuleDAG`.

  2-bit abstract type discipline:
  - `Brand`  (`.transparent`, `(owner, all)`): owner calls `.wrap(v)`; any module transparently reads
    the carrier (auto-unwrapped in carrier ops/fields/coercion); `.unwrap(v)` is rejected.
  - `Opaque` (`.opaque`, `(owner, owner)`): ONLY owner may call `.wrap(v)` and `.unwrap(v)`. Neither
    owner nor non-owners may transparently treat `Opaque` as its carrier without explicit `.unwrap(v)`.
  - `Secret` (unowned, `(none, none)`): neither `.wrap` nor `.unwrap` inside `*.sound.ts`.

  Imports ONLY `SoundTs.Model.Project` and `SoundTs.Frontend.Ir` (ZERO `Ts.Cst`, `Verify`, `Json`, `IO`).
  ZERO `partial def`, ZERO `sorry`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Error Monad, Context, Topological Sort & Identifier Hygiene -/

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

abbrev ElabM (α : Type) := Except (List Diagnostic) α

private def fail {α : Type} (fp code msg : String) (sp : Span := {}) : ElabM α :=
  .error [{ filePath := fp, code := code, message := msg, span := sp }]

private def reservedIdents : List String :=
  ["undefined", "this", "arguments", "eval", "Brand", "Opaque", "Secret", "Shape", "boundary"]

private def checkValidIdent (fp name : String) (sp : Span) : ElabM Unit :=
  if name.isEmpty || name.contains '<' || name.contains '>' || reservedIdents.contains name then
    fail fp "E_RESERVED_IDENT" s!"Invalid or reserved identifier '{name}'." sp
  else pure ()

private def checkValidFieldName (fp name : String) (sp : Span) : ElabM Unit :=
  if name == "__proto__" then
    fail fp "E_FORBIDDEN_FIELD" "Record field name '__proto__' is forbidden." sp
  else pure ()

private def lookupAssoc {α : Type} (xs : List (String × α)) (k : String) : Option α :=
  (xs.find? (fun p => p.1 == k)).map (·.2)

/-! ## 2. Unified Tag Scope & Type/Shape Resolution -/

private inductive TagKind where
  | brand  (owner : Mod) (mode : BrandMode)
  | secret
  deriving DecidableEq

private structure TagInfo where
  tag     : Tag
  carrier : BaseTy
  kind    : TagKind
  deriving DecidableEq

private inductive VariantFieldTy where
  | data   (ty : DataTy)
  | strLit (val : String)
  deriving DecidableEq

private def hasStrLitField (fs : List (String × RawType)) : Bool :=
  fs.any fun (_, t) => match t with | .strLit _ => true | _ => false

private def extractVariantPayload (fp disc : String) (sp : Span) :
    List (String × VariantFieldTy) → ElabM (List (String × Bool × BaseTy))
  | [] => pure []
  | (k, vt) :: rest =>
      if k == disc then extractVariantPayload fp disc sp rest
      else match vt with
        | .data ⟨opt, b⟩ => do
            let rs ← extractVariantPayload fp disc sp rest
            pure ((k, (opt, b)) :: rs)
        | .strLit _ =>
            fail fp "E_STRLIT_OUTSIDE_UNION"
              s!"String literal type on non-discriminant field '{k}' is not supported." sp

private def buildDiscUnion (fp : String) (sp : Span)
    (members : List (List (String × VariantFieldTy))) : ElabM BaseTy := do
  let firstStrLitKeys : List String := match members with
    | []     => []
    | m :: _ => m.filterMap fun (k, vt) => match vt with | .strLit _ => some k | .data _ => none
  let commonDiscKeys := firstStrLitKeys.filter fun k =>
    members.all fun m => match lookupAssoc m k with | some (.strLit _) => true | _ => false
  match commonDiscKeys with
  | [] =>
      fail fp "E_NO_DISCRIMINANT"
        "Discriminated union members have no common string-literal discriminant field." sp
  | [disc] =>
      if disc.isEmpty || disc == "__proto__" then
        fail fp "E_INVALID_DISCRIMINANT"
          "Discriminated union discriminant field must be a non-empty valid field name." sp
      let variants ← members.mapM fun (m : List (String × VariantFieldTy)) => do
        match lookupAssoc m disc with
        | some (.strLit tag) =>
            checkValidFieldName fp tag sp
            let payload ← extractVariantPayload fp disc sp m
            pure (tag, sortFields payload)
        | _ =>
            fail fp "E_NO_DISCRIMINANT"
              s!"Union member is missing string-literal discriminant '{disc}'." sp
      if hasDuplicateNames (variants.map (·.1)) then
        fail fp "E_DUPLICATE_VARIANT_TAG"
          s!"Duplicate variant tag for discriminant '{disc}' in union type." sp
      pure (.union disc (sortFields variants))
  | _ :: _ :: _ =>
      fail fp "E_AMBIGUOUS_DISCRIMINANT"
        s!"Discriminated union has ambiguous discriminant fields: [{String.intercalate ", " commonDiscKeys}]." sp

private def isUndefRaw : RawType → Bool
  | .prim "undefined" => true
  | _                 => false

private def isRawStrLit : RawType → Bool
  | .strLit _ => true
  | _         => false

private def isRawStrEnumMember (typeEnv : List (String × DataTy)) : RawType → Bool
  | .strLit _ => true
  | .ref name =>
      match lookupAssoc typeEnv name with
      | some ⟨false, .strEnum _⟩ => true
      | _ => false
  | _ => false

private def collectStrEnumLits (fp : String) (typeEnv : List (String × DataTy))
    (varEnv : List (String × List (String × VariantFieldTy))) (sp : Span) :
    List RawType → ElabM (List String)
  | [] => pure []
  | m :: rest => do
      let headLits ← match m with
        | .strLit s => pure [s]
        | .ref name =>
            match lookupAssoc typeEnv name with
            | some ⟨false, .strEnum ls⟩ => pure ls
            | some d =>
                fail fp "E_UNSUPPORTED_UNION"
                  s!"Cannot mix string literals with '{d.pretty}' in a union type." sp
            | none =>
                if (lookupAssoc varEnv name).isSome then
                  fail fp "E_UNSUPPORTED_UNION"
                    s!"Cannot mix string literals with record variant '{name}' in a union type." sp
                else
                  fail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
        | _ =>
            fail fp "E_UNSUPPORTED_UNION"
              "Cannot mix string literals with non-string-literal types in a union." sp
      let tailLits ← collectStrEnumLits fp typeEnv varEnv sp rest
      pure (headLits ++ tailLits)

private def buildStrEnumUnion (fp : String) (typeEnv : List (String × DataTy))
    (varEnv : List (String × List (String × VariantFieldTy))) (sp : Span)
    (members : List RawType) : ElabM BaseTy := do
  let allLits ← collectStrEnumLits fp typeEnv varEnv sp members
  if allLits.length < 2 then
    fail fp "E_UNSUPPORTED_UNION" "String-literal union requires at least 2 distinct literals." sp
  if hasDuplicateNames allLits then
    fail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate string literal in string-literal union type." sp
  pure (.strEnum (sortStrings allLits))

private theorem sizeOf_filter_le {α : Type} [SizeOf α] (p : α → Bool) :
    ∀ (xs : List α), sizeOf (xs.filter p) ≤ sizeOf xs
  | [] => Nat.le_refl _
  | x :: xs => by
      have ih := sizeOf_filter_le p xs
      simp only [List.filter]
      cases p x <;> simp <;> omega

mutual
  private def resolveRawType (fp : String) (typeEnv : List (String × DataTy))
      (varEnv : List (String × List (String × VariantFieldTy))) (sp : Span) :
      RawType → ElabM DataTy
    | .prim "string"    => pure (.plain .str)
    | .prim "bigint"    => pure (.plain .big)
    | .prim "boolean"   => pure (.plain .bool)
    | .prim "undefined" =>
        fail fp "E_UNDEF_ALONE" "'undefined' is only allowed as 'T | undefined'." sp
    | .prim other =>
        fail fp "E_UNSUPPORTED_TYPE" s!"Unsupported primitive type '{other}' in v0.1." sp
    | .strLit _ =>
        fail fp "E_STRLIT_OUTSIDE_UNION"
          "String literal types are only allowed as discriminant fields in discriminated union variants." sp
    | .ref name =>
        match lookupAssoc typeEnv name with
        | some d => pure d
        | none   =>
            if (lookupAssoc varEnv name).isSome then
              fail fp "E_STRLIT_OUTSIDE_UNION"
                s!"Variant record alias '{name}' with string-literal field(s) can only be used inside a discriminated union." sp
            else
              fail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          fail fp "E_DUPLICATE_FIELD" "Duplicate field name in record type." sp
        let resolved ← resolveRawTypeFields fp typeEnv varEnv sp fs
        pure (.plain (.record (sortFields resolved)))
    | .refined base _ reqPred? => do
        if reqPred?.isSome then
          fail fp "E_CONTRACT_TYPE_MISMATCH"
            "Value refinement 'Refined<T, typeof pred>' takes only 2 arguments (precondition '_Req' is only valid on function types)." sp
        resolveRawType fp typeEnv varEnv sp base
    | .fnType _ _ =>
        fail fp "E_FIRST_ORDER"
          "First-order types only: function types cannot appear inside data types, fields, or parameters." sp
    | .union members =>
        if members.length < 2 then
          fail fp "E_UNSUPPORTED_UNION" "Union type requires at least 2 members." sp
        else
          let undefs := members.filter isUndefRaw
          let nonUndefs := members.filter (fun m => !isUndefRaw m)
          have hFilt : sizeOf nonUndefs ≤ sizeOf members := sizeOf_filter_le _ members
          match undefs.length, nonUndefs, hFilt with
          | _, [], _ =>
              fail fp "E_UNDEF_ALONE" "'undefined' is only allowed as 'T | undefined'." sp
          | 0, _, _ => do
              if members.any isRawStrLit || members.all (isRawStrEnumMember typeEnv) then
                pure (.plain (← buildStrEnumUnion fp typeEnv varEnv sp members))
              else
                let resolvedMembers ← resolveRawUnionMembers fp typeEnv varEnv sp members
                pure (.plain (← buildDiscUnion fp sp resolvedMembers))
          | 1, [other], hF => do
              have : sizeOf other < 1 + sizeOf members := by
                have h1 : sizeOf other < sizeOf [other] := by simp; omega
                omega
              let d ← resolveRawType fp typeEnv varEnv sp other
              if d.opt then
                fail fp "E_NESTED_OPTIONAL" "Nested optional '(T | undefined) | undefined' is not allowed." sp
              else pure (.optional d.base)
          | 1, m₁ :: m₂ :: rest, hF => do
              let ms := m₁ :: m₂ :: rest
              if ms.any isRawStrLit || ms.all (isRawStrEnumMember typeEnv) then
                pure (.optional (← buildStrEnumUnion fp typeEnv varEnv sp ms))
              else
                have : sizeOf (m₁ :: m₂ :: rest) < 1 + sizeOf members := by omega
                let resolvedMembers ← resolveRawUnionMembers fp typeEnv varEnv sp (m₁ :: m₂ :: rest)
                pure (.optional (← buildDiscUnion fp sp resolvedMembers))
          | _ + 2, _, _ =>
              fail fp "E_NESTED_OPTIONAL" "Nested optional '(T | undefined) | undefined' is not allowed." sp
  termination_by t => sizeOf t

  private def resolveRawTypeFields (fp : String) (typeEnv : List (String × DataTy))
      (varEnv : List (String × List (String × VariantFieldTy))) (sp : Span) :
      List (String × RawType) → ElabM (List (String × Bool × BaseTy))
    | [] => pure []
    | (k, t) :: rest => do
        checkValidFieldName fp k sp
        let d ← resolveRawType fp typeEnv varEnv sp t
        let rs ← resolveRawTypeFields fp typeEnv varEnv sp rest
        pure ((k, (d.opt, d.base)) :: rs)
  termination_by fs => sizeOf fs

  private def resolveRawVariantFields (fp : String) (typeEnv : List (String × DataTy))
      (varEnv : List (String × List (String × VariantFieldTy))) (sp : Span) :
      List (String × RawType) → ElabM (List (String × VariantFieldTy))
    | [] => pure []
    | (k, t) :: rest => do
        checkValidFieldName fp k sp
        let vt ← match t with
          | .strLit val => pure (.strLit val)
          | other       => pure (.data (← resolveRawType fp typeEnv varEnv sp other))
        let rs ← resolveRawVariantFields fp typeEnv varEnv sp rest
        pure ((k, vt) :: rs)
  termination_by fs => sizeOf fs

  private def resolveRawUnionMembers (fp : String) (typeEnv : List (String × DataTy))
      (varEnv : List (String × List (String × VariantFieldTy))) (sp : Span) :
      List RawType → ElabM (List (List (String × VariantFieldTy)))
    | [] => pure []
    | m :: rest => do
        let mFs ← match m with
          | .record fs =>
              if hasDuplicateNames (fs.map (·.1)) then
                fail fp "E_DUPLICATE_FIELD" "Duplicate field name in union variant record." sp
              resolveRawVariantFields fp typeEnv varEnv sp fs
          | .ref name =>
              match lookupAssoc varEnv name with
              | some vfs => pure vfs
              | none =>
                  match lookupAssoc typeEnv name with
                  | some ⟨false, .record fs⟩ =>
                      pure (fs.map fun (k, o, b) => (k, .data ⟨o, b⟩))
                  | some d =>
                      fail fp "E_UNSUPPORTED_UNION"
                        s!"Discriminated union member '{name}' has non-record type '{d.pretty}' (nested unions without 'undefined' are not allowed)." sp
                  | none =>
                      fail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
          | _ =>
              fail fp "E_UNSUPPORTED_UNION"
                "Discriminated union members must be record types (or 'T | undefined' for optional types)." sp
        let rs ← resolveRawUnionMembers fp typeEnv varEnv sp rest
        pure (mFs :: rs)
  termination_by ms => sizeOf ms
end

mutual
  private def resolveRawShape (fp : String) (tagScope : List (String × TagInfo)) (sp : Span) :
      RawShape → ElabM DataTy
    | .prim "string"  => pure (.plain .str)
    | .prim "bigint"  => pure (.plain .big)
    | .prim "boolean" => pure (.plain .bool)
    | .prim other     => fail fp "E_UNSUPPORTED_SHAPE" s!"Unsupported Shape '{other}' in v0.1." sp
    | .strEnum lits   => do
        if lits.length < 2 then
          fail fp "E_UNSUPPORTED_UNION" "Shape.enum requires at least 2 distinct string literals." sp
        if hasDuplicateNames lits then
          fail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate string literal in Shape.enum." sp
        pure (.plain (.strEnum (sortStrings lits)))
    | .opt inner => do
        let d ← resolveRawShape fp tagScope sp inner
        if d.opt then
          fail fp "E_NESTED_OPTIONAL" "Nested 'Shape.opt(Shape.opt(...))' is not allowed." sp
        else pure (.optional d.base)
    | .secret sName =>
        match lookupAssoc tagScope sName with
        | some ⟨tag, car, .secret⟩ => pure (.plain (.brand tag car))
        | _ =>
            fail fp "E_UNKNOWN_SECRET"
              s!"Unknown runtime secret '{sName}' in Shape.secret (type-only imports are not values)." sp
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          fail fp "E_DUPLICATE_FIELD" "Duplicate field name in Shape.record." sp
        let resolved ← resolveRawShapeFields fp tagScope sp fs
        pure (.plain (.record (sortFields resolved)))
    | .union disc rawVs => do
        if disc.isEmpty || disc == "__proto__" then
          fail fp "E_INVALID_DISCRIMINANT"
            "Shape.union discriminant must be a non-empty string (and not '__proto__')." sp
        if rawVs.length < 2 then
          fail fp "E_UNSUPPORTED_UNION" "Shape.union requires at least 2 variants." sp
        if hasDuplicateNames (rawVs.map (·.1)) then
          fail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate variant tag in Shape.union." sp
        let resolved ← resolveRawShapeVariants fp tagScope disc sp rawVs
        pure (.plain (.union disc (sortFields resolved)))
    | .refined _ _ =>
        fail fp "E_UNSUPPORTED_SHAPE"
          "Shape.refined(...) is only allowed inside boundary(...); for Brand/Opaque invariants use 'export type X = Refined<Infer<typeof X>, typeof pred>;'." sp

  private def resolveRawShapeFields (fp : String) (tagScope : List (String × TagInfo)) (sp : Span) :
      List (String × RawShape) → ElabM (List (String × Bool × BaseTy))
    | [] => pure []
    | (k, s) :: rest => do
        checkValidFieldName fp k sp
        let d ← resolveRawShape fp tagScope sp s
        let rs ← resolveRawShapeFields fp tagScope sp rest
        pure ((k, (d.opt, d.base)) :: rs)

  private def resolveRawShapeVariants (fp : String) (tagScope : List (String × TagInfo))
      (disc : String) (sp : Span) :
      List (String × RawShape) → ElabM (List (String × List (String × Bool × BaseTy)))
    | [] => pure []
    | (tag, vShape) :: rest => do
        checkValidFieldName fp tag sp
        match vShape with
        | .record fs =>
            if hasDuplicateNames (fs.map (·.1)) then
              fail fp "E_DUPLICATE_FIELD" s!"Duplicate field name in Shape.union variant '{tag}'." sp
            if (fs.map (·.1)).contains disc then
              fail fp "E_DUPLICATE_FIELD"
                s!"Shape.union variant '{tag}' payload cannot shadow discriminant field '{disc}'." sp
            let resolvedFs ← resolveRawShapeFields fp tagScope sp fs
            let rs ← resolveRawShapeVariants fp tagScope disc sp rest
            pure ((tag, sortFields resolvedFs) :: rs)
        | _ =>
            fail fp "E_UNSUPPORTED_SHAPE"
              s!"Shape.union variant '{tag}' must be a Shape.record(...)." sp
end

/-! ## 2b. Pass-2 Refined Type & Shape Resolution (`RefDataTy` / `Shape.refined`) -/

private structure PredScopeEntry (pol : BoundaryPolicy) where
  carrierTy : DataTy
  predRef   : PredRef pol carrierTy.toRTy
  isRuntime : Bool

private inductive RefVariantFieldTy (pol : BoundaryPolicy) where
  | data   (ty : RefDataTy pol)
  | strLit (val : String)

private def listToRefFields {pol : BoundaryPolicy} :
    List (String × RefDataTy pol) → Σ fs : List (String × Bool × BaseTy), RefFields pol fs
  | [] => ⟨[], .nil⟩
  | (k, τ) :: rest =>
      let ⟨fs, rfs⟩ := listToRefFields rest
      ⟨(k, τ.erased.opt, τ.erased.base) :: fs, .cons k τ.erased.opt τ.base τ.optRefs rfs⟩

private def listToRefVariants {pol : BoundaryPolicy} :
    List (String × Σ fs : List (String × Bool × BaseTy), RefFields pol fs) →
    Σ vs : List (String × List (String × Bool × BaseTy)), RefVariants pol vs
  | [] => ⟨[], .nil⟩
  | (t, ⟨fs, rfs⟩) :: rest =>
      let ⟨vs, rvs⟩ := listToRefVariants rest
      ⟨(t, fs) :: vs, .cons t rfs rvs⟩

private def extractRefVariantPayload {pol : BoundaryPolicy} (fp disc : String) (sp : Span) :
    List (String × RefVariantFieldTy pol) → ElabM (List (String × RefDataTy pol))
  | [] => pure []
  | (k, vt) :: rest =>
      if k == disc then extractRefVariantPayload fp disc sp rest
      else match vt with
        | .data τ => do
            let rs ← extractRefVariantPayload fp disc sp rest
            pure ((k, τ) :: rs)
        | .strLit _ =>
            fail fp "E_STRLIT_OUTSIDE_UNION"
              s!"String literal type on non-discriminant field '{k}' is not supported." sp

private def buildRefDiscUnion {pol : BoundaryPolicy} (fp : String) (sp : Span)
    (members : List (List (String × RefVariantFieldTy pol))) :
    ElabM (Σ b : BaseTy, RefBaseTy pol b) := do
  let firstStrLitKeys : List String := match members with
    | []     => []
    | m :: _ => m.filterMap fun (k, vt) => match vt with | .strLit _ => some k | .data _ => none
  let commonDiscKeys := firstStrLitKeys.filter fun k =>
    members.all fun m => match lookupAssoc m k with | some (.strLit _) => true | _ => false
  match commonDiscKeys with
  | [] =>
      fail fp "E_NO_DISCRIMINANT"
        "Discriminated union members have no common string-literal discriminant field." sp
  | [disc] =>
      if disc.isEmpty || disc == "__proto__" then
        fail fp "E_INVALID_DISCRIMINANT"
          "Discriminated union discriminant field must be a non-empty valid field name." sp
      let variants ← members.mapM fun (m : List (String × RefVariantFieldTy pol)) => do
        match lookupAssoc m disc with
        | some (.strLit tag) =>
            checkValidFieldName fp tag sp
            let payload ← extractRefVariantPayload fp disc sp m
            pure (tag, listToRefFields (sortFields payload))
        | _ =>
            fail fp "E_NO_DISCRIMINANT"
              s!"Union member is missing string-literal discriminant '{disc}'." sp
      if hasDuplicateNames (variants.map (·.1)) then
        fail fp "E_DUPLICATE_VARIANT_TAG"
          s!"Duplicate variant tag for discriminant '{disc}' in union type." sp
      let ⟨vs, rvs⟩ := listToRefVariants (sortFields variants)
      pure ⟨.union disc vs, .union disc rvs []⟩
  | _ :: _ :: _ =>
      fail fp "E_AMBIGUOUS_DISCRIMINANT"
        s!"Discriminated union has ambiguous discriminant fields: [{String.intercalate ", " commonDiscKeys}]." sp

private def isRawStrEnumRefMember {pol : BoundaryPolicy}
    (refTypeEnv : List (String × RefDataTy pol)) : RawType → Bool
  | .strLit _ => true
  | .ref name =>
      match lookupAssoc refTypeEnv name with
      | some ⟨⟨false, .strEnum _⟩, _⟩ => true
      | _ => false
  | _ => false

private def collectStrEnumRefLits {pol : BoundaryPolicy} (fp : String)
    (refTypeEnv : List (String × RefDataTy pol))
    (refVarEnv : List (String × List (String × RefVariantFieldTy pol)))
    (pass1Names : List String) (sp : Span) :
    List RawType → ElabM (List String)
  | [] => pure []
  | m :: rest => do
      let headLits ← match m with
        | .strLit s => pure [s]
        | .ref name =>
            match lookupAssoc refTypeEnv name with
            | some ⟨⟨false, .strEnum ls⟩, _⟩ => pure ls
            | some τ =>
                fail fp "E_UNSUPPORTED_UNION"
                  s!"Cannot mix string literals with '{τ.erased.pretty}' in a union type." sp
            | none =>
                if (lookupAssoc refVarEnv name).isSome then
                  fail fp "E_UNSUPPORTED_UNION"
                    s!"Cannot mix string literals with record variant '{name}' in a union type." sp
                else if pass1Names.contains name then
                  fail fp "E_REFINEMENT_CYCLE"
                    s!"Type '{name}' is referenced before its declaration in source order." sp
                else
                  fail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
        | _ =>
            fail fp "E_UNSUPPORTED_UNION"
              "Cannot mix string literals with non-string-literal types in a union." sp
      let tailLits ← collectStrEnumRefLits fp refTypeEnv refVarEnv pass1Names sp rest
      pure (headLits ++ tailLits)

private def buildStrEnumRefUnion {pol : BoundaryPolicy} (fp : String)
    (refTypeEnv : List (String × RefDataTy pol))
    (refVarEnv : List (String × List (String × RefVariantFieldTy pol)))
    (pass1Names : List String) (sp : Span) (members : List RawType) : ElabM BaseTy := do
  let allLits ← collectStrEnumRefLits fp refTypeEnv refVarEnv pass1Names sp members
  if allLits.length < 2 then
    fail fp "E_UNSUPPORTED_UNION" "String-literal union requires at least 2 distinct literals." sp
  if hasDuplicateNames allLits then
    fail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate string literal in string-literal union type." sp
  pure (.strEnum (sortStrings allLits))

private def refFieldsToVariantList {pol : BoundaryPolicy} :
    ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → List (String × RefVariantFieldTy pol)
  | _, .nil => []
  | _, .cons k opt hb hOpt tl =>
      (k, .data ⟨⟨opt, _⟩, ⟨hb, hOpt⟩⟩) :: refFieldsToVariantList tl

private def refPredCheckError
    (fp predName : String) (invalidPredInfo : List (String × String)) (sp : Span) : ElabM α :=
  match lookupAssoc invalidPredInfo predName with
  | some reason => fail fp "E_REFINED_PRED_PARAM" reason sp
  | none =>
      fail fp "E_REFINEMENT_CYCLE"
        s!"Refinement predicate '{predName}' is not declared earlier as a unary refinement-free boolean predicate." sp

mutual
  private def resolveRawRefType {pol : BoundaryPolicy} (fp : String)
      (refTypeEnv : List (String × RefDataTy pol))
      (refVarEnv : List (String × List (String × RefVariantFieldTy pol)))
      (predScope : List (String × PredScopeEntry pol))
      (invalidPredInfo : List (String × String))
      (pass1Names : List String) (sp : Span) :
      RawType → ElabM (RefDataTy pol)
    | .prim "string"    => pure (RefDataTy.plain (.plain .str))
    | .prim "bigint"    => pure (RefDataTy.plain (.plain .big))
    | .prim "boolean"   => pure (RefDataTy.plain (.plain .bool))
    | .prim "undefined" =>
        fail fp "E_UNDEF_ALONE" "'undefined' is only allowed as 'T | undefined'." sp
    | .prim other =>
        fail fp "E_UNSUPPORTED_TYPE" s!"Unsupported primitive type '{other}' in v0.1." sp
    | .strLit _ =>
        fail fp "E_STRLIT_OUTSIDE_UNION"
          "String literal types are only allowed as discriminant fields in discriminated union variants." sp
    | .ref name =>
        match lookupAssoc refTypeEnv name with
        | some τ => pure τ
        | none   =>
            if (lookupAssoc refVarEnv name).isSome then
              fail fp "E_STRLIT_OUTSIDE_UNION"
                s!"Variant record alias '{name}' with string-literal field(s) can only be used inside a discriminated union." sp
            else if pass1Names.contains name then
              fail fp "E_REFINEMENT_CYCLE"
                s!"Type '{name}' is referenced before its declaration in source order (circular or forward-referenced refinement types are forbidden)." sp
            else
              fail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          fail fp "E_DUPLICATE_FIELD" "Duplicate field name in record type." sp
        let resolved ← resolveRawRefTypeFields fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp fs
        let ⟨rfs, rrfs⟩ := listToRefFields (sortFields resolved)
        pure ⟨.plain (.record rfs), ⟨.record rrfs [], []⟩⟩
    | .refined base ensPred reqPred? => do
        if reqPred?.isSome then
          fail fp "E_CONTRACT_TYPE_MISMATCH"
            "Value refinement 'Refined<T, typeof pred>' takes only 2 arguments (precondition '_Req' is only valid on function types)." sp
        let baseRef ← resolveRawRefType fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp base
        match lookupAssoc predScope ensPred with
        | none => refPredCheckError fp ensPred invalidPredInfo sp
        | some entry =>
            if hEq : entry.carrierTy = baseRef.erased then
              pure (baseRef.addRef (hEq ▸ entry.predRef))
            else
              fail fp "E_CONTRACT_TYPE_MISMATCH"
                s!"Refinement predicate '{ensPred}' expects '{entry.carrierTy.pretty}', got '{baseRef.erased.pretty}'." sp
    | .fnType _ _ =>
        fail fp "E_FIRST_ORDER"
          "First-order types only: function types cannot appear inside data types, fields, or parameters." sp
    | .union members =>
        if members.length < 2 then
          fail fp "E_UNSUPPORTED_UNION" "Union type requires at least 2 members." sp
        else
          let undefs := members.filter isUndefRaw
          let nonUndefs := members.filter (fun m => !isUndefRaw m)
          have hFilt : sizeOf nonUndefs ≤ sizeOf members := sizeOf_filter_le _ members
          match undefs.length, nonUndefs, hFilt with
          | _, [], _ =>
              fail fp "E_UNDEF_ALONE" "'undefined' is only allowed as 'T | undefined'." sp
          | 0, _, _ => do
              if members.any isRawStrLit || members.all (isRawStrEnumRefMember refTypeEnv) then
                let b ← buildStrEnumRefUnion fp refTypeEnv refVarEnv pass1Names sp members
                pure (RefDataTy.plain (.plain b))
              else
                let resolvedMembers ← resolveRawRefUnionMembers fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp members
                let ⟨ub, urb⟩ ← buildRefDiscUnion fp sp resolvedMembers
                pure ⟨.plain ub, ⟨urb, []⟩⟩
          | 1, [other], hF => do
              have : sizeOf other < 1 + sizeOf members := by
                have h1 : sizeOf other < sizeOf [other] := by simp; omega
                omega
              let τ ← resolveRawRefType fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp other
              match τ with
              | ⟨⟨true, _⟩, _⟩ =>
                  fail fp "E_NESTED_OPTIONAL" "Nested optional '(T | undefined) | undefined' is not allowed." sp
              | ⟨⟨false, b⟩, ⟨rb, _⟩⟩ =>
                  pure ⟨.optional b, ⟨rb, []⟩⟩
          | 1, m₁ :: m₂ :: rest, hF => do
              let ms := m₁ :: m₂ :: rest
              if ms.any isRawStrLit || ms.all (isRawStrEnumRefMember refTypeEnv) then
                let b ← buildStrEnumRefUnion fp refTypeEnv refVarEnv pass1Names sp ms
                pure (RefDataTy.plain (.optional b))
              else
                have : sizeOf (m₁ :: m₂ :: rest) < 1 + sizeOf members := by omega
                let resolvedMembers ← resolveRawRefUnionMembers fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp (m₁ :: m₂ :: rest)
                let ⟨ub, urb⟩ ← buildRefDiscUnion fp sp resolvedMembers
                pure ⟨.optional ub, ⟨urb, []⟩⟩
          | _ + 2, _, _ =>
              fail fp "E_NESTED_OPTIONAL" "Nested optional '(T | undefined) | undefined' is not allowed." sp
  termination_by t => sizeOf t

  private def resolveRawRefTypeFields {pol : BoundaryPolicy} (fp : String)
      (refTypeEnv : List (String × RefDataTy pol))
      (refVarEnv : List (String × List (String × RefVariantFieldTy pol)))
      (predScope : List (String × PredScopeEntry pol))
      (invalidPredInfo : List (String × String))
      (pass1Names : List String) (sp : Span) :
      List (String × RawType) → ElabM (List (String × RefDataTy pol))
    | [] => pure []
    | (k, t) :: rest => do
        checkValidFieldName fp k sp
        let τ ← resolveRawRefType fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp t
        let rs ← resolveRawRefTypeFields fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp rest
        pure ((k, τ) :: rs)
  termination_by fs => sizeOf fs

  private def resolveRawRefVariantFields {pol : BoundaryPolicy} (fp : String)
      (refTypeEnv : List (String × RefDataTy pol))
      (refVarEnv : List (String × List (String × RefVariantFieldTy pol)))
      (predScope : List (String × PredScopeEntry pol))
      (invalidPredInfo : List (String × String))
      (pass1Names : List String) (sp : Span) :
      List (String × RawType) → ElabM (List (String × RefVariantFieldTy pol))
    | [] => pure []
    | (k, t) :: rest => do
        checkValidFieldName fp k sp
        let vt ← match t with
          | .strLit val => pure (.strLit val)
          | other =>
              pure (.data (← resolveRawRefType fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp other))
        let rs ← resolveRawRefVariantFields fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp rest
        pure ((k, vt) :: rs)
  termination_by fs => sizeOf fs

  private def resolveRawRefUnionMembers {pol : BoundaryPolicy} (fp : String)
      (refTypeEnv : List (String × RefDataTy pol))
      (refVarEnv : List (String × List (String × RefVariantFieldTy pol)))
      (predScope : List (String × PredScopeEntry pol))
      (invalidPredInfo : List (String × String))
      (pass1Names : List String) (sp : Span) :
      List RawType → ElabM (List (List (String × RefVariantFieldTy pol)))
    | [] => pure []
    | m :: rest => do
        let mFs ← match m with
          | .record fs =>
              if hasDuplicateNames (fs.map (·.1)) then
                fail fp "E_DUPLICATE_FIELD" "Duplicate field name in union variant record." sp
              resolveRawRefVariantFields fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp fs
          | .ref name =>
              match lookupAssoc refVarEnv name with
              | some vfs => pure vfs
              | none =>
                  match lookupAssoc refTypeEnv name with
                  | some ⟨⟨false, .record _⟩, ⟨.record rfs _, _⟩⟩ =>
                      pure (refFieldsToVariantList rfs)
                  | some τ =>
                      fail fp "E_UNSUPPORTED_UNION"
                        s!"Discriminated union member '{name}' has non-record type '{τ.erased.pretty}' (nested unions without 'undefined' are not allowed)." sp
                  | none =>
                      if pass1Names.contains name then
                        fail fp "E_REFINEMENT_CYCLE"
                          s!"Type '{name}' is referenced before its declaration in source order." sp
                      else
                        fail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
          | _ =>
              fail fp "E_UNSUPPORTED_UNION"
                "Discriminated union members must be record types (or 'T | undefined' for optional types)." sp
        let rs ← resolveRawRefUnionMembers fp refTypeEnv refVarEnv predScope invalidPredInfo pass1Names sp rest
        pure (mFs :: rs)
  termination_by ms => sizeOf ms
end

mutual
  private def resolveRawRefShape {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (predScope : List (String × PredScopeEntry pol))
      (invalidPredInfo : List (String × String)) (sp : Span) :
      RawShape → ElabM (RefDataTy pol)
    | .prim "string"  => pure (RefDataTy.plain (.plain .str))
    | .prim "bigint"  => pure (RefDataTy.plain (.plain .big))
    | .prim "boolean" => pure (RefDataTy.plain (.plain .bool))
    | .prim other     => fail fp "E_UNSUPPORTED_SHAPE" s!"Unsupported Shape '{other}' in v0.1." sp
    | .strEnum lits   => do
        if lits.length < 2 then
          fail fp "E_UNSUPPORTED_UNION" "Shape.enum requires at least 2 distinct string literals." sp
        if hasDuplicateNames lits then
          fail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate string literal in Shape.enum." sp
        pure (RefDataTy.plain (.plain (.strEnum (sortStrings lits))))
    | .opt inner => do
        let τ ← resolveRawRefShape fp tagScope predScope invalidPredInfo sp inner
        match τ with
        | ⟨⟨true, _⟩, _⟩ =>
            fail fp "E_NESTED_OPTIONAL" "Nested 'Shape.opt(Shape.opt(...))' is not allowed." sp
        | ⟨⟨false, b⟩, ⟨rb, _⟩⟩ =>
            pure ⟨.optional b, ⟨rb, []⟩⟩
    | .secret sName =>
        match lookupAssoc tagScope sName with
        | some ⟨tag, car, .secret⟩ => pure (RefDataTy.plain (.plain (.brand tag car)))
        | _ =>
            fail fp "E_UNKNOWN_SECRET"
              s!"Unknown runtime secret '{sName}' in Shape.secret (type-only imports are not values)." sp
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          fail fp "E_DUPLICATE_FIELD" "Duplicate field name in Shape.record." sp
        let resolved ← resolveRawRefShapeFields fp tagScope predScope invalidPredInfo sp fs
        let ⟨rfs, rrfs⟩ := listToRefFields (sortFields resolved)
        pure ⟨.plain (.record rfs), ⟨.record rrfs [], []⟩⟩
    | .union disc rawVs => do
        if disc.isEmpty || disc == "__proto__" then
          fail fp "E_INVALID_DISCRIMINANT"
            "Shape.union discriminant must be a non-empty string (and not '__proto__')." sp
        if rawVs.length < 2 then
          fail fp "E_UNSUPPORTED_UNION" "Shape.union requires at least 2 variants." sp
        if hasDuplicateNames (rawVs.map (·.1)) then
          fail fp "E_DUPLICATE_VARIANT_TAG" "Duplicate variant tag in Shape.union." sp
        let resolved ← resolveRawRefShapeVariants fp tagScope predScope invalidPredInfo disc sp rawVs
        let ⟨vs, rvs⟩ := listToRefVariants (sortFields resolved)
        pure ⟨.plain (.union disc vs), ⟨.union disc rvs [], []⟩⟩
    | .refined inner predName => do
        let innerRef ← resolveRawRefShape fp tagScope predScope invalidPredInfo sp inner
        match lookupAssoc predScope predName with
        | none => refPredCheckError fp predName invalidPredInfo sp
        | some entry =>
            if !entry.isRuntime then
              fail fp "E_UNKNOWN_VAR"
                s!"Shape.refined predicate '{predName}' must be a runtime function in scope." sp
            else if hEq : entry.carrierTy = innerRef.erased then
              pure (innerRef.addRef (hEq ▸ entry.predRef))
            else
              fail fp "E_CONTRACT_TYPE_MISMATCH"
                s!"Shape.refined predicate '{predName}' expects '{entry.carrierTy.pretty}', got '{innerRef.erased.pretty}'." sp

  private def resolveRawRefShapeFields {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (predScope : List (String × PredScopeEntry pol))
      (invalidPredInfo : List (String × String)) (sp : Span) :
      List (String × RawShape) → ElabM (List (String × RefDataTy pol))
    | [] => pure []
    | (k, s) :: rest => do
        checkValidFieldName fp k sp
        let τ ← resolveRawRefShape fp tagScope predScope invalidPredInfo sp s
        let rs ← resolveRawRefShapeFields fp tagScope predScope invalidPredInfo sp rest
        pure ((k, τ) :: rs)

  private def resolveRawRefShapeVariants {pol : BoundaryPolicy} (fp : String)
      (tagScope : List (String × TagInfo))
      (predScope : List (String × PredScopeEntry pol))
      (invalidPredInfo : List (String × String))
      (disc : String) (sp : Span) :
      List (String × RawShape) → ElabM (List (String × Σ fs : List (String × Bool × BaseTy), RefFields pol fs))
    | [] => pure []
    | (tag, vShape) :: rest => do
        checkValidFieldName fp tag sp
        match vShape with
        | .record fs =>
            if hasDuplicateNames (fs.map (·.1)) then
              fail fp "E_DUPLICATE_FIELD" s!"Duplicate field name in Shape.union variant '{tag}'." sp
            if (fs.map (·.1)).contains disc then
              fail fp "E_DUPLICATE_FIELD"
                s!"Shape.union variant '{tag}' payload cannot shadow discriminant field '{disc}'." sp
            let resolvedFs ← resolveRawRefShapeFields fp tagScope predScope invalidPredInfo sp fs
            let rs ← resolveRawRefShapeVariants fp tagScope predScope invalidPredInfo disc sp rest
            pure ((tag, listToRefFields (sortFields resolvedFs)) :: rs)
        | _ =>
            fail fp "E_UNSUPPORTED_SHAPE"
              s!"Shape.union variant '{tag}' must be a Shape.record(...)." sp
end

private def RefParams.coversRefs {pol : BoundaryPolicy} :
    ∀ {ds : List DataTy}, RefParams pol ds → RefParams pol ds → Bool
  | [], .nil, .nil => true
  | _ :: _, .cons h₁ tl₁, .cons h₂ tl₂ => h₁.coversRefs h₂ && tl₁.coversRefs tl₂

private def RefParams.append {pol : BoundaryPolicy} :
    ∀ {ds₁ ds₂ : List DataTy}, RefParams pol ds₁ → RefParams pol ds₂ → RefParams pol (ds₁ ++ ds₂)
  | [], _, .nil, ys => ys
  | _ :: _, _, .cons h tl, ys => .cons h (tl.append ys)

private def refListToRefParams {pol : BoundaryPolicy} :
    (ps : List (String × RefDataTy pol)) → RefParams pol (ps.map (fun p => p.2.erased))
  | [] => .nil
  | (_, τ) :: rest => .cons τ.ref (refListToRefParams rest)

/-! ## 3. Context Renamings, `LetChain`, & Currying (`mkLams`) -/

private def termLetIn {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} {a b : RTy tsPrimSig}
    (rhs : Term tsPrimSig pol m Γ a) (body : Term tsPrimSig pol m (a :: Γ) b) :
    Term tsPrimSig pol m Γ b :=
  .app (.lam body) rhs

private def memWeakenLeft {τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ Γ → Mem (sig := tsPrimSig) τ (ps ++ Γ)
  | [],      _, x => x
  | _ :: ps, _, x => .there (memWeakenLeft ps x)

private theorem lookup_memWeakenLeft {τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)}
      (x : Mem (sig := tsPrimSig) τ Γ)
      (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ),
      lookup (memWeakenLeft ps x) (appendEnv γ δ) = lookup x δ
  | [],      _, _, (),     _ => rfl
  | _ :: ps, _, x, (_, γ), δ => lookup_memWeakenLeft ps x γ δ

private def weakenLeftTerm {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (e : Term tsPrimSig pol m Γ τ) : Term tsPrimSig pol m (ps ++ Γ) τ :=
  e.rename (fun x => memWeakenLeft ps x)

private theorem denote_weakenLeftTerm {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (e : Term tsPrimSig pol m Γ τ)
    (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ) :
    denote (ρ := fun _ => Unit) (weakenLeftTerm ps e) (appendEnv γ δ) =
      denote (ρ := fun _ => Unit) e δ :=
  denote_rename (fun x => memWeakenLeft ps x) e δ (appendEnv γ δ)
    (fun x => lookup_memWeakenLeft ps x γ δ)

private def memMoveHeadPast {p τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ (p :: (ps ++ Γ)) → Mem (sig := tsPrimSig) τ (ps ++ (p :: Γ))
  | [],      _, m                  => m
  | _ :: ps, _, .here              => .there (memMoveHeadPast ps .here)
  | _ :: _,  _, .there .here       => .here
  | _ :: ps, _, .there (.there x)  => .there (memMoveHeadPast ps (.there x))

private theorem lookup_memMoveHeadPast {p : RTy tsPrimSig} (v : SemTy (fun _ => Unit) p) :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
      (x : Mem (sig := tsPrimSig) τ (p :: (ps ++ Γ)))
      (γ : SemEnv (fun _ => Unit) ps) (δ : SemEnv (fun _ => Unit) Γ),
      lookup (memMoveHeadPast ps x) (appendEnv γ (v, δ)) = lookup x (v, appendEnv γ δ)
  | [],      _, _, _,               (),       _ => rfl
  | _ :: ps, _, _, .here,           (_, γ'),  δ => lookup_memMoveHeadPast v ps .here γ' δ
  | _ :: _,  _, _, .there .here,    (_, _),   _ => rfl
  | _ :: ps, _, _, .there (.there x), (_, γ'), δ => lookup_memMoveHeadPast v ps (.there x) γ' δ

private def mkLams {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} {ret : RTy tsPrimSig} :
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

private theorem evalAppEnv_denote_mkLams {pol : BoundaryPolicy} {m : Mod}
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

private def memMoveToHead {a τ : RTy tsPrimSig} :
    ∀ (ps : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ (ps ++ (a :: Γ)) → Mem (sig := tsPrimSig) τ (a :: (ps ++ Γ))
  | [],      _, m        => m
  | _ :: _,  _, .here    => .there .here
  | _ :: ps, _, .there x =>
      match memMoveToHead ps x with
      | .here    => .here
      | .there y => .there (.there y)

private theorem lookup_memMoveToHead {a : RTy tsPrimSig} (va : SemTy (fun _ => Unit) a) :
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

private inductive LetChain (pol : BoundaryPolicy) (m : Mod) :
    List (RTy tsPrimSig) → List (RTy tsPrimSig) → Type where
  | nil  {Γ} : LetChain pol m Γ Γ
  | bind {Γ₁ Γ₂ a} (prev : LetChain pol m Γ₁ Γ₂) (rhs : Term tsPrimSig pol m Γ₂ a) :
      LetChain pol m Γ₁ (a :: Γ₂)

private def LetChain.evalEnv {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ₁ Γ₂}, LetChain pol m Γ₁ Γ₂ → SemEnv (fun _ => Unit) Γ₁ → SemEnv (fun _ => Unit) Γ₂
  | _, _, .nil,           env => env
  | _, _, .bind prev rhs, env =>
      let env' := prev.evalEnv env
      (denote (ρ := fun _ => Unit) rhs env', env')

private def LetChain.closeUnder {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) :
    ∀ {Γ₁ Γ₂ τ}, LetChain pol m Γ₁ Γ₂ →
      Term tsPrimSig pol m (ps ++ Γ₂) τ →
      Term tsPrimSig pol m (ps ++ Γ₁) τ
  | _, _, _, .nil,           t => t
  | _, _, _, .bind prev rhs, t =>
      prev.closeUnder ps
        (termLetIn (weakenLeftTerm ps rhs) (t.rename (fun x => memMoveToHead ps x)))

private theorem LetChain.denote_closeUnder {pol : BoundaryPolicy} {m : Mod}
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

private def LetChain.closeSmart {pol : BoundaryPolicy} {m : Mod}
    (ps : List (RTy tsPrimSig)) {Γ₁ Γ₂ τ}
    (lc : LetChain pol m Γ₁ Γ₂) (t : Term tsPrimSig pol m (ps ++ Γ₂) τ) :
    Term tsPrimSig pol m (ps ++ Γ₁) τ :=
  match dropRightTerm? ps t with
  | some t0 => t0.weakenRight Γ₁
  | none    => lc.closeUnder ps t

private theorem LetChain.denote_closeSmart {pol : BoundaryPolicy} {m : Mod}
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

private theorem map_append_singleton_append {α β : Type} (f : α → β) (xs : List α) (a : α) (ys : List β) :
    (xs ++ [a]).map f ++ ys = xs.map f ++ (f a :: ys) := by
  simp [List.map_append]

/-! ## 4. Bidirectional Expression & Statement Elaborator with Refinement Intro & Path Obligations -/

private structure ContractInScope (pol : BoundaryPolicy) where
  calleeMod     : Mod
  calleeDepIdx? : Option Nat
  calleeName    : String
  calleeImpTys  : List (RTy tsPrimSig)
  sig           : FnSig
  hasReq        : Bool
  calleeReq     : Term tsPrimSig pol calleeMod (sig.params.map DataTy.toRTy ++ calleeImpTys) .bool

private structure OblCtx (pol : BoundaryPolicy) (m : Mod)
    (impTys Γ_mod : List (RTy tsPrimSig)) where
  fnName        : String
  paramNames    : List String
  paramTys      : List DataTy
  paramRefs     : RefParams pol paramTys
  lc            : LetChain pol m impTys Γ_mod
  contractScope : List (String × ContractInScope pol)
  emitCalls     : Bool := true

private inductive ArgTerms (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig)) :
    List DataTy → Type where
  | nil  : ArgTerms pol m Γ []
  | cons {p : DataTy} {ps : List DataTy}
      (hd : Term tsPrimSig pol m Γ p.toRTy) (tl : ArgTerms pol m Γ ps) :
      ArgTerms pol m Γ (p :: ps)

private def applyArgTerms {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} {ret : DataTy} :
    {ps : List DataTy} → Term tsPrimSig pol m Γ (paramsToRTy ps ret.toRTy) →
    ArgTerms pol m Γ ps → Term tsPrimSig pol m Γ ret.toRTy
  | [],     fnT, .nil       => fnT
  | _ :: _, fnT, .cons a as => applyArgTerms (.app fnT a) as

private def closeArgTerms {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod : List (RTy tsPrimSig)} (lc : LetChain pol m impTys Γ_mod)
    (extra : List (RTy tsPrimSig)) :
    {ps : List DataTy} → ArgTerms pol m (extra ++ Γ_mod) ps → ArgTerms pol m (extra ++ impTys) ps
  | [],     .nil       => .nil
  | _ :: _, .cons a as => .cons (lc.closeSmart extra a) (closeArgTerms lc extra as)

private def argTermsToTuple {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    {ps : List DataTy} → ArgTerms pol m Γ ps → Term tsPrimSig pol m Γ (paramsTupleRTy ps)
  | [],     .nil       => .lit .unit
  | _ :: _, .cons a as => .pair a (argTermsToTuple as)

private structure ElabEnv (brands : List BrandMeta) where
  fp              : String
  modName         : Mod
  refTypeEnv      : List (String × RefDataTy (projectPol brands))
  refVarEnv       : List (String × List (String × RefVariantFieldTy (projectPol brands)))
  predScope       : List (String × PredScopeEntry (projectPol brands))
  invalidPredInfo : List (String × String)
  pass1TypeNames  : List String
  tagScope        : List (String × TagInfo)

private def ElabEnv.isBoundDecl {brands : List BrandMeta} (env : ElabEnv brands) (name : String) : Bool :=
  (lookupAssoc env.tagScope name).isSome

private def checkFreshBind {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ) (name : String) (sp : Span) : ElabM Unit := do
  checkValidIdent env.fp name sp
  if ctx.contains name || env.isBoundDecl name then
    fail env.fp "E_SHADOWING" s!"Identifier '{name}' shadows an existing binding, brand, opaque, or secret in scope." sp

/-- True iff `tag` is a transparent `Brand` (`(owner, all)`). Strictly false for `Opaque` and `Secret`,
    even inside `Opaque`'s owner module (so owner must use explicit `.unwrap(v)`). -/
private def isTransparentBrand (brands : List BrandMeta) (tag : Tag) : Bool :=
  match findBrandMeta brands tag with
  | some b => b.mode == .transparent
  | none   => false

private theorem canElim_of_isTransparent (brands : List BrandMeta) (tag : Tag) (m : Mod)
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

/-! ### 4a. Refinement Intro (`subtyping_orthogonal`), Coercion & Field/Variant Helpers -/

private def emitPredListObls {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (octx : OblCtx pol m impTys Γ_mod)
    (pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (carrierTy : DataTy)
    (actualRefs expectedRefs : List (PredRef pol carrierTy.toRTy))
    (valTerm : Term tsPrimSig pol m (extra ++ impTys) carrierTy.toRTy) :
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
      }

mutual
  private def emitRefIntroBase {pol : BoundaryPolicy} {m : Mod}
      {impTys Γ_mod : List (RTy tsPrimSig)}
      (octx : OblCtx pol m impTys Γ_mod) :
      ∀ {extra : List (RTy tsPrimSig)}
        (_pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
        {b : BaseTy},
        RefBaseTy pol b → RefBaseTy pol b →
        Term tsPrimSig pol m (extra ++ impTys) b.toRTy →
        List (CallObl pol impTys)
    | _, pf, .str, .str r₁, .str r₂, t =>
        emitPredListObls octx pf (.plain .str) r₁ r₂ t
    | _, pf, .big, .big r₁, .big r₂, t =>
        emitPredListObls octx pf (.plain .big) r₁ r₂ t
    | _, pf, .bool, .bool r₁, .bool r₂, t =>
        emitPredListObls octx pf (.plain .bool) r₁ r₂ t
    | _, pf, .strEnum ls, .strEnum _ r₁, .strEnum _ r₂, t =>
        emitPredListObls octx pf (.plain (.strEnum ls)) r₁ r₂ t
    | _, pf, .record fs, .record fs₁ r₁, .record fs₂ r₂, t =>
        emitRefIntroFields octx pf fs₁ fs₂ t ++
          emitPredListObls octx pf (.plain (.record fs)) r₁ r₂ t
    | _, pf, .union disc vs, .union _ vs₁ r₁, .union _ vs₂ r₂, t =>
        emitRefIntroVariants octx pf vs₁ vs₂ t ++
          emitPredListObls octx pf (.plain (.union disc vs)) r₁ r₂ t
    | _, pf, .brand tag car, .brand _ i₁ r₁, .brand _ i₂ r₂, t =>
        let innerObs :=
          if i₁.coversRefs i₂ then []
          else if hElim : pol.canElim tag m = true then
            emitRefIntroBase octx pf i₁ i₂ (.unwrap tag hElim t)
          else []
        innerObs ++ emitPredListObls octx pf (.plain (.brand tag car)) r₁ r₂ t
  termination_by _ _ b _ _ _ => (sizeOf b, 0)

  private def emitRefIntroFields {pol : BoundaryPolicy} {m : Mod}
      {impTys Γ_mod : List (RTy tsPrimSig)}
      (octx : OblCtx pol m impTys Γ_mod) :
      ∀ {extra : List (RTy tsPrimSig)}
        (_pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
        {fs : List (String × Bool × BaseTy)},
        RefFields pol fs → RefFields pol fs →
        Term tsPrimSig pol m (extra ++ impTys) (fieldsToRTy fs) →
        List (CallObl pol impTys)
    | _, _, [], .nil, .nil, _ => []
    | _, pf, (_, opt, _) :: _, .cons _ _ hb₁ o₁ tl₁, .cons _ _ hb₂ o₂ tl₂, t =>
        let headObs :=
          emitRefIntroOpt octx pf opt hb₁ o₁ hb₂ o₂ (.fst t)
        let tailObs :=
          emitRefIntroFields octx pf tl₁ tl₂ (.snd t)
        headObs ++ tailObs
  termination_by _ _ fs _ _ _ => (sizeOf fs, 0)

  private def emitRefIntroVariants {pol : BoundaryPolicy} {m : Mod}
      {impTys Γ_mod : List (RTy tsPrimSig)}
      (octx : OblCtx pol m impTys Γ_mod) :
      ∀ {extra : List (RTy tsPrimSig)}
        (_pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
        {vs : List (String × List (String × Bool × BaseTy))},
        RefVariants pol vs → RefVariants pol vs →
        Term tsPrimSig pol m (extra ++ impTys) (variantsToRTy vs) →
        List (CallObl pol impTys)
    | _, _, [], .nil, .nil, _ => []
    | _, pf, [(_, _)], .cons _ fs₁ .nil, .cons _ fs₂ .nil, t =>
        emitRefIntroFields octx pf fs₁ fs₂ t
    | extra, pf, (_, _) :: _ :: _, .cons _ fs₁ r₁, .cons _ fs₂ r₂, t =>
        let obsL :=
          if fs₁.coversRefs fs₂ then []
          else emitRefIntroFields (extra := _ :: extra) octx (pf.append (.assumeInl t .nil))
            fs₁ fs₂ (.var .here)
        let obsR :=
          if r₁.coversRefs r₂ then []
          else emitRefIntroVariants (extra := _ :: extra) octx (pf.append (.assumeInr t .nil))
            r₁ r₂ (.var .here)
        obsL ++ obsR
  termination_by _ _ vs _ _ _ => (sizeOf vs, 0)

  private def emitRefIntroOpt {pol : BoundaryPolicy} {m : Mod}
      {impTys Γ_mod : List (RTy tsPrimSig)}
      (octx : OblCtx pol m impTys Γ_mod) :
      ∀ {extra : List (RTy tsPrimSig)}
        (_pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
        (opt : Bool) {b : BaseTy},
        RefBaseTy pol b → List (PredRef pol (optRTy opt b.toRTy)) →
        RefBaseTy pol b → List (PredRef pol (optRTy opt b.toRTy)) →
        Term tsPrimSig pol m (extra ++ impTys) (optRTy opt b.toRTy) →
        List (CallObl pol impTys)
    | _, pf, false, b, rb₁, o₁, rb₂, o₂, t =>
        (if rb₁.coversRefs rb₂ then [] else emitRefIntroBase octx pf rb₁ rb₂ t) ++
          emitPredListObls octx pf ⟨false, b⟩ o₁ o₂ t
    | extra, pf, true, b, rb₁, o₁, rb₂, o₂, t =>
        let innerObs :=
          if rb₁.coversRefs rb₂ then []
          else emitRefIntroBase (extra := b.toRTy :: extra) octx (pf.append (.assumeInl t .nil))
            rb₁ rb₂ (.var .here)
        innerObs ++ emitPredListObls octx pf ⟨true, b⟩ o₁ o₂ t
  termination_by _ _ _ b _ _ _ _ _ => (sizeOf b, 1)
end

private def emitRefIntroOf {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (octx : OblCtx pol m impTys Γ_mod)
    (pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    {d : DataTy} (r₁ r₂ : RefOf pol d)
    (t : Term tsPrimSig pol m (extra ++ Γ_mod) d.toRTy) :
    List (CallObl pol impTys) :=
  if r₁.coversRefs r₂ then []
  else emitRefIntroOpt octx pf d.opt r₁.base r₁.optRefs r₂.base r₂.optRefs (octx.lc.closeSmart extra t)

/-- Strip outer transparent `Brand`s to expose underlying carrier (preserving inner `RefBaseTy`);
    stops at `Opaque` and `Secret` tags. -/
private def unwrapTransparent {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    {b : BaseTy} → RefBaseTy (projectPol brands) b →
    Term tsPrimSig (projectPol brands) m Γ b.toRTy →
    (Σ b' : BaseTy, RefBaseTy (projectPol brands) b' × Term tsPrimSig (projectPol brands) m Γ b'.toRTy)
  | .brand tag _, .brand _ innerRef _, t =>
      if hTrans : isTransparentBrand brands tag = true then
        unwrapTransparent innerRef (.unwrap tag (canElim_of_isTransparent brands tag m hTrans) t)
      else ⟨_, .brand tag innerRef [], t⟩
  | b, rb, t => ⟨b, rb, t⟩

private def injectStrEnumTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (target : String) : (lits : List String) → Option (Term tsPrimSig pol m Γ (strEnumToRTy lits))
  | [] => none
  | [s] => if s == target then some (.lit .unit) else none
  | s :: s₂ :: rest =>
      if s == target then some (.inl (.lit .unit))
      else (injectStrEnumTerm target (s₂ :: rest)).map .inr

private def strEnumToStringTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (lits : List String) →
    Term tsPrimSig pol m Γ (strEnumToRTy lits) →
    Term tsPrimSig pol m Γ (.base .str)
  | [], _ => .lit (.str "")
  | [s], _ => .lit (.str s)
  | s :: s₂ :: rest, scrut =>
      .caseSum scrut (.lit (.str s)) (strEnumToStringTerm (s₂ :: rest) (.var .here))

private def widenStrEnumTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (actualLits expectedLits : List String) →
    Term tsPrimSig pol m Γ (strEnumToRTy actualLits) →
    Option (Term tsPrimSig pol m Γ (strEnumToRTy expectedLits))
  | [], _, _ => none
  | [s], expLits, _ => injectStrEnumTerm s expLits
  | s :: s₂ :: rest, expLits, scrut => do
      let l ← injectStrEnumTerm (Γ := .base .unit :: Γ) s expLits
      let r ← widenStrEnumTerm (Γ := strEnumToRTy (s₂ :: rest) :: Γ) (s₂ :: rest) expLits (.var .here)
      some (.caseSum scrut l r)

/-- Coerce `actual` to `expected` base type (stripping outer transparent `Brand`s and widening
    string-literal enums), returning the coerced term AND the resulting `RefBaseTy` for `expected`. -/
private def coerceRefBase {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    {actual : BaseTy} → (actualRef : RefBaseTy (projectPol brands) actual) →
    (expected : BaseTy) → Term tsPrimSig (projectPol brands) m Γ actual.toRTy →
    Option (RefBaseTy (projectPol brands) expected × Term tsPrimSig (projectPol brands) m Γ expected.toRTy)
  | actual, actualRef, expected, t =>
      if h : actual = expected then some (h ▸ actualRef, h ▸ t)
      else match actual, actualRef, t with
        | .strEnum ls, _, t =>
            match expected with
            | .str        => some (RefBaseTy.plain .str, strEnumToStringTerm ls t)
            | .strEnum l₂ => (widenStrEnumTerm ls l₂ t).map fun t' => (RefBaseTy.plain (.strEnum l₂), t')
            | _           => none
        | .brand tag _, .brand _ innerRef _, t =>
            if hTrans : isTransparentBrand brands tag = true then
              coerceRefBase innerRef expected (.unwrap tag (canElim_of_isTransparent brands tag m hTrans) t)
            else none
        | _, _, _ => none

/-- Coerce `RefDataTy` allowing transparent `Brand` unwrapping, `strEnum` widening, and
    `T → T | undefined` widening, emitting Refinement Intro `CallObl`s for newly required predicates. -/
private def coerceRefData {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (actual expected : RefDataTy (projectPol brands))
    (t : Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) actual.erased.toRTy) :
    Option (Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) expected.erased.toRTy ×
      List (CallObl (projectPol brands) impTys)) :=
  match actual, expected, t with
  | ⟨⟨false, _⟩, ⟨arb, _⟩⟩, ⟨⟨false, eb⟩, ⟨erb, eopt⟩⟩, t =>
      (coerceRefBase arb eb t).map fun (rb', t') =>
        let obs :=
          if rb'.coversRefs erb && eopt.isEmpty then []
          else emitRefIntroOpt octx pf false rb' [] erb eopt (octx.lc.closeSmart extra t')
        (t', obs)
  | ⟨⟨false, _⟩, ⟨arb, _⟩⟩, ⟨⟨true, eb⟩, ⟨erb, eopt⟩⟩, t =>
      (coerceRefBase arb eb t).map fun (rb', t') =>
        let baseObs :=
          if rb'.coversRefs erb then []
          else emitRefIntroBase octx pf rb' erb (octx.lc.closeSmart extra t')
        let optT : Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) (optRTy true eb.toRTy) := .inl t'
        let optObs :=
          emitPredListObls octx pf ⟨true, eb⟩ [] eopt (octx.lc.closeSmart extra optT)
        (optT, baseObs ++ optObs)
  | ⟨⟨true, ab⟩, ⟨arb, aopt⟩⟩, ⟨⟨true, eb⟩, ⟨erb, eopt⟩⟩, t =>
      if h : ab = eb then
        let t' : Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) (optRTy true eb.toRTy) :=
          h ▸ t
        let arb' : RefBaseTy (projectPol brands) eb := h ▸ arb
        let aopt' : List (PredRef (projectPol brands) (optRTy true eb.toRTy)) := h ▸ aopt
        let obs := emitRefIntroOf octx pf (d := ⟨true, eb⟩) ⟨arb', aopt'⟩ ⟨erb, eopt⟩ t'
        some (t', obs)
      else none
  | ⟨⟨true, _⟩, _⟩, ⟨⟨false, _⟩, _⟩, _ => none

private def projectRefField {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} (target : String) :
    {fs : List (String × Bool × BaseTy)} → RefFields pol fs →
    Term tsPrimSig pol m Γ (fieldsToRTy fs) →
    Option (Σ τ : RefDataTy pol, Term tsPrimSig pol m Γ τ.erased.toRTy)
  | [], .nil, _ => none
  | (k, opt, b) :: _, .cons _ _ hb hOpt rest, e =>
      if k == target then some ⟨⟨⟨opt, b⟩, ⟨hb, hOpt⟩⟩, .fst e⟩
      else projectRefField target rest (.snd e)

private def lookupRefVariant {pol : BoundaryPolicy} (targetTag : String) :
    {vs : List (String × List (String × Bool × BaseTy))} → RefVariants pol vs →
    Option (Σ fs : List (String × Bool × BaseTy), RefFields pol fs)
  | [], .nil => none
  | (t, fs) :: _, .cons _ rfs rest =>
      if t == targetTag then some ⟨fs, rfs⟩
      else lookupRefVariant targetTag rest

private def injectVariantTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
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

private def readDiscriminantTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (vs : List (String × List (String × Bool × BaseTy))) →
    Term tsPrimSig pol m Γ (variantsToRTy vs) →
    Term tsPrimSig pol m Γ (.base .str)
  | [], _ => .lit (.str "")
  | [(tag, _)], _ => .lit (.str tag)
  | (tag, _) :: v :: rest, scrut =>
      .caseSum scrut (.lit (.str tag)) (readDiscriminantTerm (v :: rest) (.var .here))

private structure SplitRefVariantRes (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  targetFs     : List (String × Bool × BaseTy)
  targetRefFs  : RefFields pol targetFs
  remVs        : List (String × List (String × Bool × BaseTy))
  remRefVs     : RefVariants pol remVs
  hRemNonEmpty : remVs ≠ []
  term         : Term tsPrimSig pol m Γ (.sum (fieldsToRTy targetFs) (variantsToRTy remVs))

private def splitRefVariantTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (targetTag : String) :
    {vs : List (String × List (String × Bool × BaseTy))} → RefVariants pol vs →
    Term tsPrimSig pol m Γ (variantsToRTy vs) →
    Option (SplitRefVariantRes pol m Γ)
  | [], .nil, _ | [_], .cons _ _ .nil, _ => none
  | [(t₁, fs₁), (t₂, fs₂)], .cons _ rfs₁ (.cons _ rfs₂ .nil), scrut =>
      if t₁ == targetTag then
        some ⟨fs₁, rfs₁, [(t₂, fs₂)], .cons t₂ rfs₂ .nil, by simp, scrut⟩
      else if t₂ == targetTag then
        some ⟨fs₂, rfs₂, [(t₁, fs₁)], .cons t₁ rfs₁ .nil, by simp,
          .caseSum scrut (.inr (.var .here)) (.inl (.var .here))⟩
      else none
  | (t, fs) :: v₁ :: v₂ :: rest, .cons _ rfs rTail, scrut =>
      if t == targetTag then
        some ⟨fs, rfs, v₁ :: v₂ :: rest, rTail, by simp, scrut⟩
      else
        match splitRefVariantTerm targetTag rTail (.var .here) with
        | none => none
        | some ⟨tFs, tRfs, remTail, remRefTail, hNe, subSplit⟩ =>
            match remTail, remRefTail, hNe, subSplit with
            | [], _, hNe, _ => False.elim (hNe rfl)
            | (rHeadTag, _) :: rRest', .cons _ rHeadFs rRestRef, _, subSplit' =>
                some ⟨tFs, tRfs, (t, fs) :: (rHeadTag, _) :: rRest',
                  .cons t rfs (.cons rHeadTag rHeadFs rRestRef), by simp,
                  .caseSum scrut
                    (.inr (.inl (.var .here)))
                    (.caseSum subSplit'
                      (.inl (.var .here))
                      (.inr (.inr (.var .here))))⟩

private def extractUndefTest : RawExpr → Option (String × Bool)
  | .bin "===" (.var n _) (.undefLit _) _ | .bin "===" (.undefLit _) (.var n _) _ => some (n, true)
  | .bin "!==" (.var n _) (.undefLit _) _ | .bin "!==" (.undefLit _) (.var n _) _ => some (n, false)
  | .un "!" inner _ => (extractUndefTest inner).map fun (n, eq) => (n, !eq)
  | _ => none

private structure UndefNarrow (pol : BoundaryPolicy) (Γ : List (RTy tsPrimSig)) where
  name      : String
  base      : BaseTy
  baseRef   : RefBaseTy pol base
  isEqUndef : Bool
  mem       : Mem (DataTy.optional base).toRTy Γ

private def findUndefNarrow {pol : BoundaryPolicy} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx pol Γ) (cond : RawExpr) : Option (UndefNarrow pol Γ) := do
  let (vName, isEqUndef) ← extractUndefTest cond
  match ctx.lookup vName with
  | some ⟨.val ⟨⟨true, base⟩, ⟨baseRef, _⟩⟩, mem⟩ => some ⟨vName, base, baseRef, isEqUndef, mem⟩
  | _ => none

private def extractDiscTest : RawExpr → Option (String × String × String × Bool)
  | .bin "===" (.prop (.var vName _) field _) (.strLit tag _) _
  | .bin "===" (.strLit tag _) (.prop (.var vName _) field _) _ => some (vName, field, tag, true)
  | .bin "!==" (.prop (.var vName _) field _) (.strLit tag _) _
  | .bin "!==" (.strLit tag _) (.prop (.var vName _) field _) _ => some (vName, field, tag, false)
  | .un "!" inner _ => (extractDiscTest inner).map fun (v, f, t, eq) => (v, f, t, !eq)
  | _ => none

private structure DiscNarrow (brands : List BrandMeta) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  name     : String
  disc     : String
  tag      : String
  isEq     : Bool
  origBase : BaseTy
  origRef  : RefBaseTy (projectPol brands) origBase
  split    : SplitRefVariantRes (projectPol brands) m Γ

private def unwrapBaseUnion (brands : List BrandMeta) : BaseTy →
    Option (String × List (String × List (String × Bool × BaseTy)))
  | .union disc vs => some (disc, vs)
  | .brand tag inner =>
      if isTransparentBrand brands tag then unwrapBaseUnion brands inner else none
  | _ => none

private inductive DiscLitCmpRes where
  | fold           (b : Bool)
  | unknownVariant (disc tag : String)
  | passthrough

private def checkVarDiscLitCmp {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx (projectPol brands) Γ) (vName field tag : String) (negate : Bool) : DiscLitCmpRes :=
  match ctx.lookup vName with
  | some ⟨.narrowedSingle disc curTag _ origBase _, _⟩ =>
      if field == disc then
        match unwrapBaseUnion brands origBase with
        | some (origDisc, origVs) =>
            if origDisc == disc && (lookupAssoc origVs tag).isNone then
              .unknownVariant disc tag
            else
              let eq := curTag == tag
              .fold (if negate then !eq else eq)
        | none =>
            let eq := curTag == tag
            .fold (if negate then !eq else eq)
      else .passthrough
  | some ⟨.narrowedSub disc (vs := remVs) _ origBase _, _⟩ =>
      if field == disc then
        match unwrapBaseUnion brands origBase with
        | some (origDisc, origVs) =>
            if origDisc == disc && (lookupAssoc origVs tag).isNone then
              .unknownVariant disc tag
            else if (lookupAssoc remVs tag).isNone then
              .fold negate
            else .passthrough
        | none => .passthrough
      else .passthrough
  | some ⟨.val ⟨⟨false, origBase⟩, _⟩, _⟩ =>
      match unwrapBaseUnion brands origBase with
      | some (disc, vs) =>
          if field == disc && (lookupAssoc vs tag).isNone then
            .unknownVariant disc tag
          else .passthrough
      | none => .passthrough
  | _ => .passthrough

private def findDiscNarrow {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx (projectPol brands) Γ) (cond : RawExpr) : Option (DiscNarrow brands m Γ) := do
  let (vName, field, tag, isEq) ← extractDiscTest cond
  match ctx.lookup vName with
  | some ⟨.val ⟨⟨false, origBase⟩, ⟨origRef, _⟩⟩, mem⟩ =>
      match unwrapTransparent (brands := brands) (m := m) origRef (.var mem) with
      | ⟨.union disc _, .union _ rvs _, scrut⟩ =>
          if field == disc then
            (splitRefVariantTerm tag rvs scrut).map fun sp =>
              ⟨vName, disc, tag, isEq, origBase, origRef, sp⟩
          else none
      | _ => none
  | some ⟨.narrowedSub disc remRefVs origBase origRef, mem⟩ =>
      if field == disc then
        (splitRefVariantTerm tag remRefVs (.var mem)).map fun sp =>
          ⟨vName, disc, tag, isEq, origBase, origRef, sp⟩
      else none
  | _ => none

private structure SplitStrEnumRes (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  remLits      : List String
  hRemNonEmpty : remLits ≠ []
  term         : Term tsPrimSig pol m Γ (.sum (.base .unit) (strEnumToRTy remLits))

private def splitStrEnumTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (target : String) :
    (lits : List String) →
    Term tsPrimSig pol m Γ (strEnumToRTy lits) →
    Option (SplitStrEnumRes pol m Γ)
  | [], _ | [_], _ => none
  | [s₁, s₂], scrut =>
      if s₁ == target then
        some ⟨[s₂], by simp, scrut⟩
      else if s₂ == target then
        some ⟨[s₁], by simp,
          .caseSum scrut (.inr (.var .here)) (.inl (.var .here))⟩
      else none
  | s :: s₁ :: s₂ :: rest, scrut =>
      if s == target then
        some ⟨s₁ :: s₂ :: rest, by simp, scrut⟩
      else
        match splitStrEnumTerm target (s₁ :: s₂ :: rest) (.var .here) with
        | none => none
        | some ⟨remTail, hNe, subSplit⟩ =>
            match remTail, hNe, subSplit with
            | [], hNe, _ => False.elim (hNe rfl)
            | rHead :: rRest, _, subSplit' =>
                some ⟨s :: rHead :: rRest, by simp,
                  .caseSum scrut
                    (.inr (.inl (.var .here)))
                    (.caseSum subSplit'
                      (.inl (.var .here))
                      (.inr (.inr (.var .here))))⟩

private def extractStrEnumTest : RawExpr → Option (String × String × Bool)
  | .bin "===" (.var vName _) (.strLit lit _) _
  | .bin "===" (.strLit lit _) (.var vName _) _ => some (vName, lit, true)
  | .bin "!==" (.var vName _) (.strLit lit _) _
  | .bin "!==" (.strLit lit _) (.var vName _) _ => some (vName, lit, false)
  | .un "!" inner _ => (extractStrEnumTest inner).map fun (v, l, eq) => (v, l, !eq)
  | _ => none

private structure StrEnumNarrow (brands : List BrandMeta) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  name     : String
  lit      : String
  isEq     : Bool
  origBase : BaseTy
  origRef  : RefBaseTy (projectPol brands) origBase
  split    : SplitStrEnumRes (projectPol brands) m Γ

private def unwrapBaseStrEnum (brands : List BrandMeta) : BaseTy → Option (List String)
  | .strEnum lits => some lits
  | .brand tag inner =>
      if isTransparentBrand brands tag then unwrapBaseStrEnum brands inner else none
  | _ => none

private def checkVarStrEnumLitCmp {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx (projectPol brands) Γ) (vName lit : String) (negate : Bool) : DiscLitCmpRes :=
  match ctx.lookup vName with
  | some ⟨.narrowedStrLit curLit origBase _, _⟩ =>
      match unwrapBaseStrEnum brands origBase with
      | some origLits =>
          if !origLits.contains lit then
            .unknownVariant (BaseTy.strEnum origLits).pretty lit
          else
            let eq := curLit == lit
            .fold (if negate then !eq else eq)
      | none =>
          let eq := curLit == lit
          .fold (if negate then !eq else eq)
  | some ⟨.narrowedStrEnum remLits origBase _, _⟩ =>
      match unwrapBaseStrEnum brands origBase with
      | some origLits =>
          if !origLits.contains lit then
            .unknownVariant (BaseTy.strEnum origLits).pretty lit
          else if !remLits.contains lit then
            .fold negate
          else .passthrough
      | none => .passthrough
  | some ⟨.val ⟨⟨false, origBase⟩, _⟩, _⟩ =>
      match unwrapBaseStrEnum brands origBase with
      | some lits =>
          if !lits.contains lit then
            .unknownVariant (BaseTy.strEnum lits).pretty lit
          else .passthrough
      | none => .passthrough
  | _ => .passthrough

private def findStrEnumNarrow {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx (projectPol brands) Γ) (cond : RawExpr) : Option (StrEnumNarrow brands m Γ) := do
  let (vName, lit, isEq) ← extractStrEnumTest cond
  match ctx.lookup vName with
  | some ⟨.val ⟨⟨false, origBase⟩, ⟨origRef, _⟩⟩, mem⟩ =>
      match unwrapTransparent (brands := brands) (m := m) origRef (.var mem) with
      | ⟨.strEnum lits, _, scrut⟩ =>
          (splitStrEnumTerm lit lits scrut).map fun sp =>
            ⟨vName, lit, isEq, origBase, origRef, sp⟩
      | _ => none
  | some ⟨.narrowedStrEnum remLits origBase origRef, mem⟩ =>
      (splitStrEnumTerm lit remLits (.var mem)).map fun sp =>
        ⟨vName, lit, isEq, origBase, origRef, sp⟩
  | _ => none

private def extractPredCall : RawExpr → Option (String × String × Bool)
  | .call predName [.var vName _] _ => some (predName, vName, true)
  | .un "!" inner _ => (extractPredCall inner).map fun (p, v, isPos) => (p, v, !isPos)
  | _ => none

private structure PredNarrow (pol : BoundaryPolicy) where
  vName     : String
  isPos     : Bool
  carrierTy : RTy tsPrimSig
  predRef   : PredRef pol carrierTy

private def findPredNarrow {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ) (cond : RawExpr) :
    Option (PredNarrow (projectPol brands)) := do
  let (predName, vName, isPos) ← extractPredCall cond
  let entry ← lookupAssoc env.predScope predName
  if !entry.isRuntime then none
  else
    match ctx.lookup vName with
    | some ⟨.val τ, _⟩ =>
        if h : entry.carrierTy = τ.erased then
          some ⟨vName, isPos, τ.erased.toRTy, h ▸ entry.predRef⟩
        else none
    | some ⟨.narrowedSingle _ _ _ origBase _, _⟩
    | some ⟨.narrowedSub _ _ origBase _, _⟩
    | some ⟨.narrowedStrLit _ origBase _, _⟩
    | some ⟨.narrowedStrEnum _ origBase _, _⟩ =>
        if h : entry.carrierTy = .plain origBase then
          have hR : entry.carrierTy.toRTy = origBase.toRTy := by rw [h]
          some ⟨vName, isPos, origBase.toRTy, hR ▸ entry.predRef⟩
        else none
    | _ => none

private def elabSingleNarrowBranch {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) (cond : RawExpr)
    (elabCond : ElabM (Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) .bool ×
      List (CallObl (projectPol brands) impTys)))
    (elabThn : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (Term tsPrimSig (projectPol brands) m (extra' ++ Γ_mod) τ ×
        List (CallObl (projectPol brands) impTys)))
    (elabEls : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (Term tsPrimSig (projectPol brands) m (extra' ++ Γ_mod) τ ×
        List (CallObl (projectPol brands) impTys))) :
    ElabM (Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) τ ×
      List (CallObl (projectPol brands) impTys)) := do
  match findUndefNarrow ctx cond with
  | some ⟨vName, base, baseRef, isEqUndef, mem⟩ =>
      let scrutC := octx.lc.closeSmart extra (.var mem)
      let pfVal := pf.append (.assumeInl scrutC .nil)
      let pfUndef := pf.append (.assumeInr scrutC .nil)
      let ctxVal : Ctx (projectPol brands) ((base.toRTy :: extra) ++ Γ_mod) :=
        Ctx.cons vName (.val ⟨.plain base, ⟨baseRef, []⟩⟩) ctx
      let ctxUndef : Ctx (projectPol brands) ((.bool :: extra) ++ Γ_mod) :=
        Ctx.cons "<undef>" (.val (RefDataTy.plain (.plain .bool))) ctx
      if isEqUndef then
        let (elsT, elsObs) ← elabEls pfVal ctxVal
        let (thnT, thnObs) ← elabThn pfUndef ctxUndef
        pure (.caseSum (.var mem) elsT thnT, elsObs ++ thnObs)
      else
        let (thnT, thnObs) ← elabThn pfVal ctxVal
        let (elsT, elsObs) ← elabEls pfUndef ctxUndef
        pure (.caseSum (.var mem) thnT elsT, thnObs ++ elsObs)
  | none =>
      match findDiscNarrow (brands := brands) (m := m) ctx cond with
      | some ⟨vName, disc, tag, isEq, origBase, origRef,
              ⟨targetFs, targetRefFs, remVs, remRefVs, hRemNe, splitTerm⟩⟩ =>
          let splitC := octx.lc.closeSmart extra splitTerm
          let pfHit := pf.append (.assumeInl splitC .nil)
          let pfMiss := pf.append (.assumeInr splitC .nil)
          let ctxHit : Ctx (projectPol brands) ((fieldsToRTy targetFs :: extra) ++ Γ_mod) :=
            Ctx.cons vName (.narrowedSingle disc tag targetRefFs origBase origRef) ctx
          let ctxMiss : Ctx (projectPol brands) ((variantsToRTy remVs :: extra) ++ Γ_mod) :=
            match remVs, remRefVs, hRemNe with
            | [], _, hNe => False.elim (hNe rfl)
            | [(otherTag, _)], .cons _ otherRefFs .nil, _ =>
                Ctx.cons vName (.narrowedSingle disc otherTag otherRefFs origBase origRef) ctx
            | _ :: _ :: _, rvs, _ =>
                Ctx.cons vName (.narrowedSub disc rvs origBase origRef) ctx
          if isEq then
            let (thnT, thnObs) ← elabThn pfHit ctxHit
            let (elsT, elsObs) ← elabEls pfMiss ctxMiss
            pure (.caseSum splitTerm thnT elsT, thnObs ++ elsObs)
          else
            let (thnT, thnObs) ← elabThn pfMiss ctxMiss
            let (elsT, elsObs) ← elabEls pfHit ctxHit
            pure (.caseSum splitTerm elsT thnT, elsObs ++ thnObs)
      | none =>
          match findStrEnumNarrow (brands := brands) (m := m) ctx cond with
          | some ⟨vName, lit, isEq, origBase, origRef, ⟨remLits, hRemNe, splitTerm⟩⟩ =>
              let splitC := octx.lc.closeSmart extra splitTerm
              let pfHit := pf.append (.assumeInl splitC .nil)
              let pfMiss := pf.append (.assumeInr splitC .nil)
              let ctxHit : Ctx (projectPol brands) ((.base .unit :: extra) ++ Γ_mod) :=
                Ctx.cons vName (.narrowedStrLit lit origBase origRef) ctx
              let ctxMiss : Ctx (projectPol brands) ((strEnumToRTy remLits :: extra) ++ Γ_mod) :=
                match remLits, hRemNe with
                | [], hNe => False.elim (hNe rfl)
                | [otherLit], _ =>
                    Ctx.cons vName (.narrowedStrLit otherLit origBase origRef) ctx
                | l₁ :: l₂ :: rest, _ =>
                    Ctx.cons vName (.narrowedStrEnum (l₁ :: l₂ :: rest) origBase origRef) ctx
              if isEq then
                let (thnT, thnObs) ← elabThn pfHit ctxHit
                let (elsT, elsObs) ← elabEls pfMiss ctxMiss
                pure (.caseSum splitTerm thnT elsT, thnObs ++ elsObs)
              else
                let (thnT, thnObs) ← elabThn pfMiss ctxMiss
                let (elsT, elsObs) ← elabEls pfHit ctxHit
                pure (.caseSum splitTerm elsT thnT, elsObs ++ thnObs)
          | none =>
              let (condT, condObs) ← elabCond
              let condC := octx.lc.closeSmart extra condT
              let (ctxThn, ctxEls) := match findPredNarrow env ctx cond with
                | some ⟨vName, true, _, pr⟩  => (ctx.refineVar vName pr, ctx)
                | some ⟨vName, false, _, pr⟩ => (ctx, ctx.refineVar vName pr)
                | none                       => (ctx, ctx)
              let (thnT, thnObs) ← elabThn (pf.append (.assumeTrue condC .nil)) ctxThn
              let (elsT, elsObs) ← elabEls (pf.append (.assumeFalse condC .nil)) ctxEls
              pure (.ite condT thnT elsT, condObs ++ thnObs ++ elsObs)

private theorem list_len_lt_sizeOf {α : Type} [SizeOf α] :
    ∀ (xs : List α), xs.length < sizeOf xs
  | []      => by simp
  | _ :: xs => by
      have ih := list_len_lt_sizeOf xs
      simp; omega

private theorem span_sizeOf_pos (sp : Span) : 0 < sizeOf sp := by
  cases sp; simp; omega

private theorem rawExpr_bin_sizeOf_gt (op : String) (l r : RawExpr) (sp : Span) :
    sizeOf l + sizeOf r + 1 < sizeOf (RawExpr.bin op l r sp) := by
  have hsp := span_sizeOf_pos sp
  simp; omega

private def flattenAndAux : (e : RawExpr) → (acc : List RawExpr) →
    { xs : List RawExpr // sizeOf xs + acc.length ≤ sizeOf e + sizeOf acc + xs.length }
  | .bin "&&" l r sp, acc =>
      let ⟨rAcc, hr⟩ := flattenAndAux r acc
      let ⟨lAcc, hl⟩ := flattenAndAux l rAcc
      ⟨lAcc, by have hBin := rawExpr_bin_sizeOf_gt "&&" l r sp; omega⟩
  | e, acc =>
      ⟨e :: acc, by simp; omega⟩

private def flattenAndPair (l r : RawExpr) (sp : Span) :
    { xs : List RawExpr // sizeOf xs - xs.length < sizeOf (RawExpr.bin "&&" l r sp) } :=
  let ⟨rAcc, hr⟩ := flattenAndAux r []
  let ⟨lAcc, hl⟩ := flattenAndAux l rAcc
  ⟨lAcc, by
    have hBin := rawExpr_bin_sizeOf_gt "&&" l r sp
    simp at hr
    omega⟩

private def flattenOrAux : (e : RawExpr) → (acc : List RawExpr) →
    { xs : List RawExpr // sizeOf xs + acc.length ≤ sizeOf e + sizeOf acc + xs.length }
  | .bin "||" l r sp, acc =>
      let ⟨rAcc, hr⟩ := flattenOrAux r acc
      let ⟨lAcc, hl⟩ := flattenOrAux l rAcc
      ⟨lAcc, by have hBin := rawExpr_bin_sizeOf_gt "||" l r sp; omega⟩
  | e, acc =>
      ⟨e :: acc, by simp; omega⟩

private def flattenOrPair (l r : RawExpr) (sp : Span) :
    { xs : List RawExpr // sizeOf xs - xs.length < sizeOf (RawExpr.bin "||" l r sp) } :=
  let ⟨rAcc, hr⟩ := flattenOrAux r []
  let ⟨lAcc, hl⟩ := flattenOrAux l rAcc
  ⟨lAcc, by
    have hBin := rawExpr_bin_sizeOf_gt "||" l r sp
    simp at hr
    omega⟩

private def discMissEntry {pol : BoundaryPolicy} (disc : String) (origBase : BaseTy)
    (origRef : RefBaseTy pol origBase) :
    {remVs : List (String × List (String × Bool × BaseTy))} →
    RefVariants pol remVs → remVs ≠ [] →
    { e : CtxEntry pol // e.toRTy = variantsToRTy remVs }
  | [], _, hNe => False.elim (hNe rfl)
  | [(otherTag, _)], .cons _ otherRefFs .nil, _ =>
      ⟨.narrowedSingle disc otherTag otherRefFs origBase origRef, rfl⟩
  | _ :: _ :: _, rvs, _ =>
      ⟨.narrowedSub disc rvs origBase origRef, rfl⟩

private def strEnumMissEntry {pol : BoundaryPolicy} (origBase : BaseTy)
    (origRef : RefBaseTy pol origBase) :
    (remLits : List String) → remLits ≠ [] →
    { e : CtxEntry pol // e.toRTy = strEnumToRTy remLits }
  | [], hNe => False.elim (hNe rfl)
  | [otherLit], _ => ⟨.narrowedStrLit otherLit origBase origRef, rfl⟩
  | l₁ :: l₂ :: rest, _ => ⟨.narrowedStrEnum (l₁ :: l₂ :: rest) origBase origRef, rfl⟩

private def bundleRTy {pol : BoundaryPolicy} : List (String × CtxEntry pol) → RTy tsPrimSig
  | []           => .base .unit
  | (_, e) :: rs => .pair e.toRTy (bundleRTy rs)

private abbrev RefinedVarList (pol : BoundaryPolicy) :=
  List (String × Σ c : RTy tsPrimSig, PredRef pol c)

private def applyRefinedVars {pol : BoundaryPolicy} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx pol Γ) : RefinedVarList pol → Ctx pol Γ
  | []                  => ctx
  | (v, ⟨_, pr⟩) :: rs => applyRefinedVars (ctx.refineVar v pr) rs

private inductive AndRes (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  | plain  (cond : Term tsPrimSig pol m Γ .bool) (refs : RefinedVarList pol)
  | narrow (bindings : List (String × CtxEntry pol))
           (refs : RefinedVarList pol)
           (bundle : Term tsPrimSig pol m Γ (.sum (bundleRTy bindings) .bool))

private def wrapAndPlain {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (condT : Term tsPrimSig pol m Γ .bool) (extraRefs : RefinedVarList pol)
    (restRes : AndRes pol m Γ) : AndRes pol m Γ :=
  match condT, restRes with
  | .litBool false, .narrow bindings refs _ => .narrow bindings (extraRefs ++ refs) (.inr (.litBool false))
  | .litBool false, .plain _ _              => .plain (.litBool false) []
  | .litBool true,  .plain r refs           => .plain r (extraRefs ++ refs)
  | .litBool true,  .narrow bs refs bT      => .narrow bs (extraRefs ++ refs) bT
  | c, .plain (.litBool true) refs          => .plain c (extraRefs ++ refs)
  | _, .plain (.litBool false) _            => .plain (.litBool false) []
  | c, .plain restBool refs                 => .plain (.ite c restBool (.litBool false)) (extraRefs ++ refs)
  | c, .narrow bindings refs bundleT        =>
      .narrow bindings (extraRefs ++ refs) (.ite c bundleT (.inr (.litBool false)))

private def wrapAndNarrowInl {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    {rightTy : RTy tsPrimSig}
    (vName : String) (entry : CtxEntry pol)
    (splitTerm : Term tsPrimSig pol m Γ (.sum entry.toRTy rightTy))
    (restRes : AndRes pol m (entry.toRTy :: Γ)) :
    AndRes pol m Γ :=
  match restRes with
  | .plain (.litBool false) _ => .plain (.litBool false) []
  | .plain (.litBool true) refs =>
      .narrow [(vName, entry)] refs
        (.caseSum splitTerm
          (.inl (.pair (.var .here) (.lit .unit)))
          (.inr (.litBool false)))
  | .plain restBool refs =>
      .narrow [(vName, entry)] refs
        (.caseSum splitTerm
          (.ite restBool (.inl (.pair (.var .here) (.lit .unit))) (.inr (.litBool false)))
          (.inr (.litBool false)))
  | .narrow tailBindings refs restBundle =>
      .narrow ((vName, entry) :: tailBindings) refs
        (.caseSum splitTerm
          (.caseSum restBundle
            (.inl (.pair (.var (.there .here)) (.var .here)))
            (.inr (.litBool false)))
          (.inr (.litBool false)))

private def wrapAndNarrowInr {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    {leftTy : RTy tsPrimSig}
    (vName : String) (entry : CtxEntry pol)
    (splitTerm : Term tsPrimSig pol m Γ (.sum leftTy entry.toRTy))
    (restRes : AndRes pol m (entry.toRTy :: Γ)) :
    AndRes pol m Γ :=
  match restRes with
  | .plain (.litBool false) _ => .plain (.litBool false) []
  | .plain (.litBool true) refs =>
      .narrow [(vName, entry)] refs
        (.caseSum splitTerm
          (.inr (.litBool false))
          (.inl (.pair (.var .here) (.lit .unit))))
  | .plain restBool refs =>
      .narrow [(vName, entry)] refs
        (.caseSum splitTerm
          (.inr (.litBool false))
          (.ite restBool (.inl (.pair (.var .here) (.lit .unit))) (.inr (.litBool false))))
  | .narrow tailBindings refs restBundle =>
      .narrow ((vName, entry) :: tailBindings) refs
        (.caseSum splitTerm
          (.inr (.litBool false))
          (.caseSum restBundle
            (.inl (.pair (.var (.there .here)) (.var .here)))
            (.inr (.litBool false))))

private def unpackAndBundle {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (octx : OblCtx (projectPol brands) m impTys Γ_mod) :
    (remBindings : List (String × CtxEntry (projectPol brands))) →
    {extraBase : List (RTy tsPrimSig)} →
    PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys)
      ((bundleRTy remBindings :: extraBase) ++ impTys) →
    Ctx (projectPol brands) ((bundleRTy remBindings :: extraBase) ++ Γ_mod) →
    (∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (Term tsPrimSig (projectPol brands) m (extra' ++ Γ_mod) τ ×
        List (CallObl (projectPol brands) impTys))) →
    ElabM (Term tsPrimSig (projectPol brands) m ((bundleRTy remBindings :: extraBase) ++ Γ_mod) τ ×
      List (CallObl (projectPol brands) impTys))
  | [], _, pfCur, ctxCur, k => k pfCur ctxCur
  | (vName, entry) :: rest, extraBase, pfCur, ctxCur, k => do
      let pf1 := pfCur.append (.bindLet (.fst (.var .here)) .nil)
      let ctx1 : Ctx (projectPol brands) ((entry.toRTy :: bundleRTy ((vName, entry) :: rest) :: extraBase) ++ Γ_mod) :=
        Ctx.cons vName entry ctxCur
      let pf2 := pf1.append (.bindLet (.snd (.var (.there .here))) .nil)
      let ctx2 : Ctx (projectPol brands) ((bundleRTy rest :: entry.toRTy :: bundleRTy ((vName, entry) :: rest) :: extraBase) ++ Γ_mod) :=
        Ctx.cons "<bundle>" (.hidden (bundleRTy rest)) ctx1
      let (innerT, obs) ←
        unpackAndBundle (extraBase := entry.toRTy :: bundleRTy ((vName, entry) :: rest) :: extraBase)
          octx rest pf2 ctx2 k
      pure (termLetIn (.fst (.var .here)) (termLetIn (.snd (.var (.there .here))) innerT), obs)

private def finishAndBranch {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (andRes : AndRes (projectPol brands) m (extra ++ Γ_mod))
    (condObs : List (CallObl (projectPol brands) impTys))
    (elabThn : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (Term tsPrimSig (projectPol brands) m (extra' ++ Γ_mod) τ ×
        List (CallObl (projectPol brands) impTys)))
    (elabEls : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (Term tsPrimSig (projectPol brands) m (extra' ++ Γ_mod) τ ×
        List (CallObl (projectPol brands) impTys))) :
    ElabM (Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) τ ×
      List (CallObl (projectPol brands) impTys)) := do
  match andRes with
  | .plain condT refs =>
      let condC := octx.lc.closeSmart extra condT
      let (thnT, thnObs) ← elabThn (pf.append (.assumeTrue condC .nil)) (applyRefinedVars ctx refs)
      let (elsT, elsObs) ← elabEls (pf.append (.assumeFalse condC .nil)) ctx
      pure (.ite condT thnT elsT, condObs ++ thnObs ++ elsObs)
  | .narrow bindings refs bundleT =>
      let bundleC := octx.lc.closeSmart extra bundleT
      let pfThn0 := match bundleT with
        | .inr _ => pf.append (.assumeTrue (.litBool false) (.assumeInl bundleC .nil))
        | _      => pf.append (.assumeInl bundleC .nil)
      let ctxThn0 : Ctx (projectPol brands) ((bundleRTy bindings :: extra) ++ Γ_mod) :=
        Ctx.cons "<bundle>" (.hidden (bundleRTy bindings)) ctx
      let (thnT, thnObs) ← unpackAndBundle octx bindings pfThn0 ctxThn0 fun pf' ctx' =>
        elabThn pf' (applyRefinedVars ctx' refs)
      let pfEls := pf.append (.assumeInr bundleC .nil)
      let ctxEls : Ctx (projectPol brands) ((.bool :: extra) ++ Γ_mod) :=
        Ctx.cons "<and-else>" (.val (RefDataTy.plain (.plain .bool))) ctx
      let (elsT, elsObs) ← elabEls pfEls ctxEls
      pure (.caseSum bundleT thnT elsT, condObs ++ thnObs ++ elsObs)

private def bigArithOp? : String → Option (TsOp2 .big .big .big)
  | "-" => some .bigSub
  | "*" => some .bigMul
  | _   => none

private def bigCmpOp? : String → Option (TsPred2 .big .big × Bool)
  | "<"  => some (.bigLt, false)
  | "<=" => some (.bigLe, false)
  | ">"  => some (.bigLt, true)
  | ">=" => some (.bigLe, true)
  | _    => none

private theorem rawExpr_sizeOf_pos (r : RawExpr) : 0 < sizeOf r := by
  cases r <;> simp <;> omega

private def checkValidRawFields (fp : String) (fs : List (String × RawExpr)) (sp : Span) :
    ElabM { sorted : List (String × RawExpr) // sizeOf sorted = sizeOf fs } := do
  if hasDuplicateNames (fs.map (·.1)) then
    fail fp "E_DUPLICATE_FIELD" "Duplicate property name in object literal." sp
  for (k, _) in fs do
    checkValidFieldName fp k sp
  pure ⟨sortFields fs, sizeOf_sortFields fs⟩

/-! ### 4b. Bidirectional Expression & Statement Elaborator (`synthExpr` / `checkExpr` / `checkStmts`) -/

private def lookupBrandRefBase {pol : BoundaryPolicy}
    (refTypeEnv : List (String × RefDataTy pol)) (bName : String) (tag : Tag) (car : BaseTy) :
    RefBaseTy pol car × List (PredRef pol (.box tag car.toRTy)) :=
  match lookupAssoc refTypeEnv bName with
  | some ⟨⟨false, .brand t' c'⟩, ⟨.brand _ innerRef refs, _⟩⟩ =>
      if h : t' = tag ∧ c' = car then
        (h.2 ▸ innerRef, by cases h.1; cases h.2; exact refs)
      else (RefBaseTy.plain car, [])
  | _ => (RefBaseTy.plain car, [])

mutual
  private def synthExpr {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (raw : RawExpr) →
      ElabM ((Σ τ : RefDataTy (projectPol brands),
        Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) τ.erased.toRTy) ×
        List (CallObl (projectPol brands) impTys))
    | .strLit s _   => pure (⟨RefDataTy.plain (.plain .str),  .lit (.str s)⟩, [])
    | .bigLit n _   => pure (⟨RefDataTy.plain (.plain .big),  .lit (.big n)⟩, [])
    | .boolLit b _  => pure (⟨RefDataTy.plain (.plain .bool), .litBool b⟩, [])
    | .undefLit sp  =>
        fail env.fp "E_UNDEF_NEEDS_TYPE" "'undefined' requires an expected 'T | undefined' type." sp
    | .var name sp  =>
        match ctx.lookup name with
        | some ⟨.val τ, mem⟩ => pure (⟨τ, .var mem⟩, [])
        | some ⟨.narrowedSingle _ _ _ origBase origRef, _⟩
        | some ⟨.narrowedSub _ _ origBase origRef, _⟩
        | some ⟨.narrowedStrLit _ origBase origRef, _⟩
        | some ⟨.narrowedStrEnum _ origBase origRef, _⟩ =>
            match ctx.lookupOrigBase name origBase with
            | some origMem => pure (⟨⟨.plain origBase, ⟨origRef, []⟩⟩, .var origMem⟩, [])
            | none => fail env.fp "E_UNKNOWN_VAR" s!"Unknown identifier '{name}'." sp
        | some ⟨.fn _ _ _, _⟩ =>
            fail env.fp "E_FIRST_ORDER" s!"Function '{name}' is first-order and cannot be used as a value." sp
        | _ => fail env.fp "E_UNKNOWN_VAR" s!"Unknown identifier '{name}'." sp
    | .un "!" a _ => do
        let (t, obs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) a
        let res := match t with
          | .litBool b => .litBool (!b)
          | _          => .ite t (.litBool false) (.litBool true)
        pure (⟨RefDataTy.plain (.plain .bool), res⟩, obs)
    | .un "-" a _ => do
        let (t, obs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) a
        pure (⟨RefDataTy.plain (.plain .big), .prim1 .bigNeg t⟩, obs)
    | .un op _ sp => fail env.fp "E_UNSUPPORTED_OP" s!"Unsupported unary operator '{op}'." sp
    | .bin "&&" l r sp => do
        let ⟨es, _hSz⟩ := flattenAndPair l r sp
        let (t, obs) ← elabAndChainBool env octx pf ctx es
        pure (⟨RefDataTy.plain (.plain .bool), t⟩, obs)
    | .bin "||" l r sp => do
        let ⟨es, _hSz⟩ := flattenOrPair l r sp
        let (t, obs) ← elabOrChainBool env octx pf ctx es
        pure (⟨RefDataTy.plain (.plain .bool), t⟩, obs)
    | .bin "+" l r sp => do
        let (⟨τl, lt⟩, lObs) ← synthExpr env octx pf ctx l
        match τl, lt with
        | ⟨⟨true, _⟩, _⟩, _ => fail env.fp "E_TYPE_MISMATCH" "Cannot apply '+' to optional value." sp
        | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, lt =>
            match unwrapTransparent rb lt with
            | ⟨.str, _, ls⟩ =>
                let (rs, rObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .str)) r
                pure (⟨RefDataTy.plain (.plain .str), .prim2 .strConcat ls rs⟩, lObs ++ rObs)
            | ⟨.strEnum lits, _, le⟩ =>
                let (rs, rObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .str)) r
                pure (⟨RefDataTy.plain (.plain .str), .prim2 .strConcat (strEnumToStringTerm lits le) rs⟩, lObs ++ rObs)
            | ⟨.big, _, lb⟩ =>
                let (rb', rObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) r
                pure (⟨RefDataTy.plain (.plain .big), .prim2 .bigAdd lb rb'⟩, lObs ++ rObs)
            | ⟨other, _, _⟩ =>
                fail env.fp "E_TYPE_MISMATCH" s!"Operator '+' requires string or bigint, got '{other.pretty}'." sp
    | .bin "===" (.undefLit _) e sp | .bin "===" e (.undefLit _) sp =>
        synthUndefCmp env octx pf ctx e true sp
    | .bin "!==" (.undefLit _) e sp | .bin "!==" e (.undefLit _) sp =>
        synthUndefCmp env octx pf ctx e false sp
    | .bin "===" l r sp => synthEq env octx pf ctx l r false sp
    | .bin "!==" l r sp => synthEq env octx pf ctx l r true sp
    | .bin op l r sp =>
        if let some aop := bigArithOp? op then do
          let (lt, lObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) l
          let (rt, rObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) r
          pure (⟨RefDataTy.plain (.plain .big), .prim2 aop lt rt⟩, lObs ++ rObs)
        else if let some (cop, flip) := bigCmpOp? op then do
          let (lt, lObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) l
          let (rt, rObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) r
          pure (⟨RefDataTy.plain (.plain .bool), if flip then .pred2 cop rt lt else .pred2 cop lt rt⟩, lObs ++ rObs)
        else fail env.fp "E_UNSUPPORTED_OP" s!"Unsupported binary operator '{op}'." sp
    | .obj fs sp => do
        let ⟨sorted, hSz⟩ ← checkValidRawFields env.fp fs sp
        have : sizeOf sorted < 1 + sizeOf fs + sizeOf sp := by rw [hSz]; omega
        let (⟨fields, rfs, t⟩, obs) ← synthRecordFields env octx pf ctx sorted
        pure (⟨⟨.plain (.record fields), ⟨.record rfs [], []⟩⟩, t⟩, obs)
    | .prop target field sp => do
        let narrowedHit? : Option (ElabM ((Σ τ : RefDataTy (projectPol brands),
            Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) τ.erased.toRTy) ×
            List (CallObl (projectPol brands) impTys))) :=
          match target with
          | .var vName _ =>
              match ctx.lookup vName with
              | some ⟨.narrowedSingle disc tag rfs _ _, mem⟩ =>
                  some (
                    if field == disc then
                      pure (⟨RefDataTy.plain (.plain .str), .lit (.str tag)⟩, [])
                    else
                      match projectRefField field rfs (.var mem) with
                      | some hit => pure (hit, [])
                      | none => fail env.fp "E_UNKNOWN_FIELD"
                          s!"Variant '{tag}' has no field '.{field}'." sp)
              | some ⟨.narrowedSub disc (vs := remVs) _ _ _, mem⟩ =>
                  some (
                    if field == disc then
                      pure (⟨RefDataTy.plain (.plain .str), readDiscriminantTerm remVs (.var mem)⟩, [])
                    else
                      fail env.fp "E_UNKNOWN_FIELD"
                        s!"Cannot read property '.{field}' on union before narrowing on '.{disc}'." sp)
              | _ => none
          | _ => none
        if let some res := narrowedHit? then
          res
        else
          let (⟨τ, t⟩, obs) ← synthExpr env octx pf ctx target
          match τ, t with
          | ⟨⟨true, b⟩, _⟩, _ =>
              fail env.fp "E_NULLABLE_DEREF"
                s!"Cannot read property '.{field}' on optional '{b.pretty} | undefined' before narrowing." sp
          | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, t =>
              match unwrapTransparent rb t with
              | ⟨.record _, .record rfs _, rt⟩ =>
                  match projectRefField field rfs rt with
                  | some hit => pure (hit, obs)
                  | none => fail env.fp "E_UNKNOWN_FIELD" s!"Record has no field '.{field}'." sp
              | ⟨.union disc vs, _, ut⟩ =>
                  if field == disc then
                    pure (⟨RefDataTy.plain (.plain .str), readDiscriminantTerm vs ut⟩, obs)
                  else
                    fail env.fp "E_UNKNOWN_FIELD"
                      s!"Cannot read property '.{field}' on union before narrowing on '.{disc}'." sp
              | ⟨other, _, _⟩ =>
                  fail env.fp "E_NOT_RECORD" s!"Cannot read property '.{field}' on '{other.pretty}'." sp
    | .ite _ _ _ sp =>
        fail env.fp "E_ITE_NEEDS_TYPE"
          "Ternary expression requires an expected type (return, typed const, argument, or typed field)." sp
    | .call fnName args sp =>
        match ctx.lookup fnName with
        | some ⟨.fn sig paramRefs retRef, mem⟩ => do
            let (argTerms, argObs) ← checkArgTerms env octx pf ctx paramRefs args sp
            let res := applyArgTerms (.var mem) argTerms
            let callObs : List (CallObl (projectPol brands) impTys) ←
              if octx.emitCalls then
                match lookupAssoc octx.contractScope fnName with
                | some cis =>
                    if cis.hasReq then
                      if hSig : cis.sig = sig then
                        let closedArgs := closeArgTerms octx.lc extra (hSig ▸ argTerms)
                        let cobl : CallObl (projectPol brands) impTys := {
                          callerMod     := env.modName
                          fnName        := octx.fnName
                          paramNames    := octx.paramNames
                          paramTys      := octx.paramTys
                          paramRefs     := octx.paramRefs
                          gateΓ         := extra ++ impTys
                          path          := pf
                          calleeMod     := cis.calleeMod
                          calleeDepIdx? := cis.calleeDepIdx?
                          calleeName    := cis.calleeName
                          calleeParams  := cis.sig.params
                          calleeImpTys  := cis.calleeImpTys
                          argsTerm      := argTermsToTuple closedArgs
                          calleeReq     := cis.calleeReq
                          kind          := "callRequires"
                        }
                        pure [cobl]
                      else
                        fail env.fp "E_CONTRACT_SIG_MISMATCH"
                          s!"Internal contract signature mismatch for '{fnName}'." sp
                    else pure []
                | none => pure []
              else pure []
            pure (⟨⟨sig.ret, retRef⟩, res⟩, argObs ++ callObs)
        | some ⟨.val τ, _⟩ =>
            fail env.fp "E_NOT_CALLABLE" s!"Value '{fnName}' of type '{τ.erased.pretty}' is not callable." sp
        | _ => fail env.fp "E_UNKNOWN_FN" s!"Unknown function '{fnName}'." sp
    | .wrap bName arg sp =>
        match lookupAssoc env.tagScope bName with
        | some ⟨tag, car, .brand owner _⟩ =>
            if hIntro : (projectPol brands).canIntro tag env.modName = true then do
              let (innerRef, brandRefs) := lookupBrandRefBase env.refTypeEnv bName tag car
              let (argT, obs) ← checkExpr env octx pf ctx ⟨.plain car, ⟨innerRef, []⟩⟩ arg
              let wrappedT : Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (.box tag car.toRTy) :=
                .wrap tag hIntro argT
              let wrapRefObs :=
                emitPredListObls octx pf (.plain (.brand tag car)) [] brandRefs
                  (octx.lc.closeSmart extra wrappedT)
              pure (⟨⟨.plain (.brand tag car), ⟨.brand tag innerRef brandRefs, []⟩⟩, wrappedT⟩,
                obs ++ wrapRefObs)
            else
              fail env.fp "E_UNAUTHORIZED_WRAP"
                s!"Module '{env.modName}' does not own '{tag}' (owner: '{owner}')." sp
        | some ⟨tag, _, .secret⟩ =>
            fail env.fp "E_SECRET_OP"
              s!"Secret '{tag}' cannot be wrapped inside '*.sound.ts'." sp
        | none =>
            fail env.fp "E_UNKNOWN_BRAND"
              s!"Unknown runtime Brand/Opaque '{bName}' (type-only imports are not values)." sp
    | .unwrap bName arg sp =>
        match lookupAssoc env.tagScope bName with
        | some ⟨tag, car, .brand owner .opaque⟩ =>
            if hElim : (projectPol brands).canElim tag env.modName = true then do
              let (innerRef, brandRefs) := lookupBrandRefBase env.refTypeEnv bName tag car
              let (argT, obs) ← checkExpr env octx pf ctx
                ⟨.plain (.brand tag car), ⟨.brand tag innerRef brandRefs, []⟩⟩ arg
              pure (⟨⟨.plain car, ⟨innerRef, []⟩⟩, .unwrap tag hElim argT⟩, obs)
            else
              fail env.fp "E_UNAUTHORIZED_UNWRAP"
                s!"Module '{env.modName}' cannot unwrap Opaque '{tag}' (owner: '{owner}')." sp
        | some ⟨tag, _, .brand _ .transparent⟩ =>
            fail env.fp "E_NOT_OPAQUE"
              s!"Cannot call '.unwrap' on transparent Brand '{tag}'; transparent brands expose their carrier directly." sp
        | some ⟨tag, _, .secret⟩ =>
            fail env.fp "E_SECRET_OP"
              s!"Secret '{tag}' cannot be unwrapped inside '*.sound.ts'." sp
        | none =>
            fail env.fp "E_UNKNOWN_BRAND"
              s!"Unknown runtime Opaque '{bName}' (type-only imports are not values)." sp
  termination_by raw => (sizeOf raw, 0)

  private def synthUndefCmp {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (e : RawExpr) (isEq : Bool) (sp : Span) :
      ElabM ((Σ τ : RefDataTy (projectPol brands),
        Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) τ.erased.toRTy) ×
        List (CallObl (projectPol brands) impTys)) := do
    let (⟨τ, t⟩, obs) ← synthExpr env octx pf ctx e
    match τ, t with
    | ⟨⟨true, _⟩, _⟩, t =>
        pure (⟨RefDataTy.plain (.plain .bool), .caseSum t (.litBool (!isEq)) (.litBool isEq)⟩, obs)
    | ⟨⟨false, b⟩, _⟩, _ =>
        fail env.fp "E_TYPE_MISMATCH" s!"Cannot compare non-optional '{b.pretty}' to undefined." sp
  termination_by (sizeOf e, 1)

  private def synthPropStrLitEq {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (target : RawExpr) (field : String) (spProp : Span) (tag : String) (negate : Bool) (sp : Span) :
      ElabM ((Σ τ : RefDataTy (projectPol brands),
        Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) τ.erased.toRTy) ×
        List (CallObl (projectPol brands) impTys)) := do
    let (⟨τ, t⟩, obs) ← synthExpr env octx pf ctx target
    match τ, t with
    | ⟨⟨true, b⟩, _⟩, _ =>
        fail env.fp "E_NULLABLE_DEREF"
          s!"Cannot read property '.{field}' on optional '{b.pretty} | undefined' before narrowing." spProp
    | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, t =>
        match unwrapTransparent rb t with
        | ⟨.union disc vs, _, ut⟩ =>
            if field == disc then
              if (lookupAssoc vs tag).isNone then
                fail env.fp "E_UNKNOWN_VARIANT"
                  s!"Unknown variant tag '{tag}' for union discriminant '{disc}'." sp
              else
                let eqTerm := .pred2 .strEq (readDiscriminantTerm vs ut) (.lit (.str tag))
                let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
                pure (⟨RefDataTy.plain (.plain .bool), res⟩, obs)
            else
              fail env.fp "E_UNKNOWN_FIELD"
                s!"Cannot read property '.{field}' on union before narrowing on '.{disc}'." spProp
        | ⟨.record _, .record rfs _, rt⟩ =>
            match projectRefField field rfs rt with
            | some ⟨⟨⟨true, _⟩, _⟩, _⟩ =>
                fail env.fp "E_TYPE_MISMATCH"
                  "Cannot use '===' / '!==' on optional values except against undefined." sp
            | some ⟨⟨⟨false, _⟩, ⟨frb, _⟩⟩, ft⟩ =>
                match unwrapTransparent frb ft with
                | ⟨.str, _, ls⟩ =>
                    let eqTerm := .pred2 .strEq ls (.lit (.str tag))
                    let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
                    pure (⟨RefDataTy.plain (.plain .bool), res⟩, obs)
                | ⟨.strEnum lits, _, et⟩ =>
                    if !lits.contains tag then
                      fail env.fp "E_UNKNOWN_VARIANT"
                        s!"Unknown string literal '{tag}' for enum type '{(BaseTy.strEnum lits).pretty}'." sp
                    else
                      let eqTerm := .pred2 .strEq (strEnumToStringTerm lits et) (.lit (.str tag))
                      let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
                      pure (⟨RefDataTy.plain (.plain .bool), res⟩, obs)
                | ⟨other, _, _⟩ =>
                    fail env.fp "E_TYPE_MISMATCH" s!"Expected 'string', got '{other.pretty}'." sp
            | none =>
                fail env.fp "E_UNKNOWN_FIELD" s!"Record has no field '.{field}'." spProp
        | ⟨other, _, _⟩ =>
            fail env.fp "E_NOT_RECORD" s!"Cannot read property '.{field}' on '{other.pretty}'." spProp
  termination_by (sizeOf target, 1)

  private def synthExprStrLitEq {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (e : RawExpr) (tag : String) (negate : Bool) (sp : Span) :
      ElabM ((Σ τ : RefDataTy (projectPol brands),
        Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) τ.erased.toRTy) ×
        List (CallObl (projectPol brands) impTys)) := do
    let (⟨τ, t⟩, obs) ← synthExpr env octx pf ctx e
    match τ, t with
    | ⟨⟨true, _⟩, _⟩, _ =>
        fail env.fp "E_TYPE_MISMATCH" "Cannot use '===' / '!==' on optional values except against undefined." sp
    | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, t =>
        match unwrapTransparent rb t with
        | ⟨.str, _, ls⟩ =>
            let eqTerm := .pred2 .strEq ls (.lit (.str tag))
            let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
            pure (⟨RefDataTy.plain (.plain .bool), res⟩, obs)
        | ⟨.strEnum lits, _, et⟩ =>
            if !lits.contains tag then
              fail env.fp "E_UNKNOWN_VARIANT"
                s!"Unknown string literal '{tag}' for enum type '{(BaseTy.strEnum lits).pretty}'." sp
            else
              let eqTerm := .pred2 .strEq (strEnumToStringTerm lits et) (.lit (.str tag))
              let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
              pure (⟨RefDataTy.plain (.plain .bool), res⟩, obs)
        | ⟨other, _, _⟩ =>
            fail env.fp "E_TYPE_MISMATCH" s!"Expected 'string', got '{other.pretty}'." sp
  termination_by (sizeOf e, 1)

  private def synthEqCore {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (l r : RawExpr) (negate : Bool) (sp : Span) :
      ElabM ((Σ τ : RefDataTy (projectPol brands),
        Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) τ.erased.toRTy) ×
        List (CallObl (projectPol brands) impTys)) := do
    have := rawExpr_sizeOf_pos l
    have := rawExpr_sizeOf_pos r
    let (⟨τl, lt⟩, lObs) ← synthExpr env octx pf ctx l
    match τl, lt with
    | ⟨⟨true, _⟩, _⟩, _ =>
        fail env.fp "E_TYPE_MISMATCH" "Cannot use '===' / '!==' on optional values except against undefined." sp
    | ⟨⟨false, _⟩, ⟨lrb, _⟩⟩, lt =>
        let (eqTerm, rObs) ← match unwrapTransparent lrb lt with
          | ⟨.str, _, ls⟩ => do
              let (rs, rObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .str)) r
              pure (.pred2 .strEq ls rs, rObs)
          | ⟨.strEnum lits, _, le⟩ => do
              let (⟨τr, rt⟩, rObs) ← synthExpr env octx pf ctx r
              match τr, rt with
              | ⟨⟨true, _⟩, _⟩, _ =>
                  fail env.fp "E_TYPE_MISMATCH"
                    "Cannot use '===' / '!==' on optional values except against undefined." sp
              | ⟨⟨false, _⟩, ⟨rrb, _⟩⟩, rt =>
                  match unwrapTransparent rrb rt with
                  | ⟨.str, _, rs⟩ =>
                      pure (.pred2 .strEq (strEnumToStringTerm lits le) rs, rObs)
                  | ⟨.strEnum lits₂, _, re⟩ =>
                      if lits.any (fun s => lits₂.contains s) then
                        pure (.pred2 .strEq (strEnumToStringTerm lits le) (strEnumToStringTerm lits₂ re), rObs)
                      else
                        fail env.fp "E_TYPE_MISMATCH"
                          s!"Cannot compare disjoint enum types '{(BaseTy.strEnum lits).pretty}' and '{(BaseTy.strEnum lits₂).pretty}'." sp
                  | ⟨other, _, _⟩ =>
                      fail env.fp "E_TYPE_MISMATCH"
                        s!"Expected '{(BaseTy.strEnum lits).pretty}' or 'string', got '{other.pretty}'." sp
          | ⟨.big, _, lb⟩ => do
              let (rb, rObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) r
              pure (.pred2 .bigEq lb rb, rObs)
          | ⟨.bool, _, lb⟩ => do
              let (rb, rObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) r
              pure (.ite lb rb (.ite rb (.litBool false) (.litBool true)), rObs)
          | ⟨other, _, _⟩ =>
              fail env.fp "E_TYPE_MISMATCH" s!"Equality only supported on string, bigint, boolean; got '{other.pretty}'." sp
        let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
        pure (⟨RefDataTy.plain (.plain .bool), res⟩, lObs ++ rObs)
  termination_by (sizeOf l + sizeOf r, 1)

  private def synthEq {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (l r : RawExpr) (negate : Bool) (sp : Span) :
      ElabM ((Σ τ : RefDataTy (projectPol brands),
        Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) τ.erased.toRTy) ×
        List (CallObl (projectPol brands) impTys)) := do
    match l, r with
    | .prop (.var vName spVar) field spProp, .strLit tag spLit =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        match checkVarDiscLitCmp (brands := brands) ctx vName field tag negate with
        | .fold b => pure (⟨RefDataTy.plain (.plain .bool), .litBool b⟩, [])
        | .unknownVariant disc badTag =>
            fail env.fp "E_UNKNOWN_VARIANT"
              s!"Unknown variant tag '{badTag}' for union discriminant '{disc}'." sp
        | .passthrough =>
            synthExprStrLitEq env octx pf ctx (.prop (.var vName spVar) field spProp) tag negate sp
    | .strLit tag spLit, .prop (.var vName spVar) field spProp =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        match checkVarDiscLitCmp (brands := brands) ctx vName field tag negate with
        | .fold b => pure (⟨RefDataTy.plain (.plain .bool), .litBool b⟩, [])
        | .unknownVariant disc badTag =>
            fail env.fp "E_UNKNOWN_VARIANT"
              s!"Unknown variant tag '{badTag}' for union discriminant '{disc}'." sp
        | .passthrough =>
            synthExprStrLitEq env octx pf ctx (.prop (.var vName spVar) field spProp) tag negate sp
    | .var vName spVar, .strLit tag spLit =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        match checkVarStrEnumLitCmp (brands := brands) ctx vName tag negate with
        | .fold b => pure (⟨RefDataTy.plain (.plain .bool), .litBool b⟩, [])
        | .unknownVariant expectedStr badTag =>
            fail env.fp "E_UNKNOWN_VARIANT"
              s!"Unknown string literal '{badTag}' for enum type '{expectedStr}'." sp
        | .passthrough =>
            synthExprStrLitEq env octx pf ctx (.var vName spVar) tag negate sp
    | .strLit tag spLit, .var vName spVar =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        match checkVarStrEnumLitCmp (brands := brands) ctx vName tag negate with
        | .fold b => pure (⟨RefDataTy.plain (.plain .bool), .litBool b⟩, [])
        | .unknownVariant expectedStr badTag =>
            fail env.fp "E_UNKNOWN_VARIANT"
              s!"Unknown string literal '{badTag}' for enum type '{expectedStr}'." sp
        | .passthrough =>
            synthExprStrLitEq env octx pf ctx (.var vName spVar) tag negate sp
    | .prop target field spProp, .strLit tag _
    | .strLit tag _, .prop target field spProp =>
        synthPropStrLitEq env octx pf ctx target field spProp tag negate sp
    | e, .strLit tag spLit =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        synthExprStrLitEq env octx pf ctx e tag negate sp
    | .strLit tag spLit, e =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        synthExprStrLitEq env octx pf ctx e tag negate sp
    | l', r' =>
        synthEqCore env octx pf ctx l' r' negate sp
  termination_by (sizeOf l + sizeOf r, 2)

  private def elabAndChainBool {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (es : List RawExpr) →
      ElabM (Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) .bool ×
        List (CallObl (projectPol brands) impTys))
    | [] => pure (.litBool true, [])
    | [e] => checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e
    | e :: e₂ :: rest =>
        have := rawExpr_sizeOf_pos e
        have := rawExpr_sizeOf_pos e₂
        have := list_len_lt_sizeOf rest
        elabSingleNarrowBranch env octx pf ctx e
          (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e)
          (fun pf' ctx' => elabAndChainBool env octx pf' ctx' (e₂ :: rest))
          (fun _ _ => pure (.litBool false, []))
  termination_by es => (sizeOf es - es.length, 2)

  private def elabOrChainBool {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (es : List RawExpr) →
      ElabM (Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) .bool ×
        List (CallObl (projectPol brands) impTys))
    | [] => pure (.litBool false, [])
    | [e] => checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e
    | e :: e₂ :: rest =>
        have := rawExpr_sizeOf_pos e
        have := rawExpr_sizeOf_pos e₂
        have := list_len_lt_sizeOf rest
        elabSingleNarrowBranch env octx pf ctx e
          (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e)
          (fun _ _ => pure (.litBool true, []))
          (fun pf' ctx' => elabOrChainBool env octx pf' ctx' (e₂ :: rest))
  termination_by es => (sizeOf es - es.length, 2)

  private def elabAndBundle {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (es : List RawExpr) →
      ElabM (AndRes (projectPol brands) env.modName (extra ++ Γ_mod) ×
        List (CallObl (projectPol brands) impTys))
    | [] => pure (.plain (.litBool true) [], [])
    | e :: rest => do
        have := rawExpr_sizeOf_pos e
        have := list_len_lt_sizeOf rest
        match findUndefNarrow ctx e with
        | some ⟨vName, base, baseRef, false, mem⟩ =>
            let splitC := octx.lc.closeSmart extra (.var mem)
            let pfPos := pf.append (.assumeInl splitC .nil)
            let entry : CtxEntry (projectPol brands) := .val ⟨.plain base, ⟨baseRef, []⟩⟩
            let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
            let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
            pure (wrapAndNarrowInl vName entry (.var mem) restRes, restObs)
        | _ =>
            match findDiscNarrow (brands := brands) (m := env.modName) ctx e with
            | some ⟨vName, disc, tag, isEq, origBase, origRef,
                    ⟨targetFs, targetRefFs, remVs, remRefVs, hRemNe, splitTerm⟩⟩ =>
                if isEq then
                  let splitC := octx.lc.closeSmart extra splitTerm
                  let pfPos := pf.append (.assumeInl splitC .nil)
                  let entry : CtxEntry (projectPol brands) := .narrowedSingle disc tag targetRefFs origBase origRef
                  let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
                  let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
                  pure (wrapAndNarrowInl vName entry splitTerm restRes, restObs)
                else
                  let ⟨entry, hEntry⟩ := discMissEntry disc origBase origRef remRefVs hRemNe
                  let splitTerm' : Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod)
                      (.sum (fieldsToRTy targetFs) entry.toRTy) := hEntry.symm ▸ splitTerm
                  let splitC := octx.lc.closeSmart extra splitTerm'
                  let pfPos := pf.append (.assumeInr splitC .nil)
                  let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
                  let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
                  pure (wrapAndNarrowInr vName entry splitTerm' restRes, restObs)
            | none =>
                match findStrEnumNarrow (brands := brands) (m := env.modName) ctx e with
                | some ⟨vName, lit, isEq, origBase, origRef, ⟨remLits, hRemNe, splitTerm⟩⟩ =>
                    if isEq then
                      let splitC := octx.lc.closeSmart extra splitTerm
                      let pfPos := pf.append (.assumeInl splitC .nil)
                      let entry : CtxEntry (projectPol brands) := .narrowedStrLit lit origBase origRef
                      let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
                      let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
                      pure (wrapAndNarrowInl vName entry splitTerm restRes, restObs)
                    else
                      let ⟨entry, hEntry⟩ := strEnumMissEntry origBase origRef remLits hRemNe
                      let splitTerm' : Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod)
                          (.sum (.base .unit) entry.toRTy) := hEntry.symm ▸ splitTerm
                      let splitC := octx.lc.closeSmart extra splitTerm'
                      let pfPos := pf.append (.assumeInr splitC .nil)
                      let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
                      let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
                      pure (wrapAndNarrowInr vName entry splitTerm' restRes, restObs)
                | none =>
                    let (condT, condObs) ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e
                    let condC := octx.lc.closeSmart extra condT
                    let (ctxNext, addedRefs) := match findPredNarrow env ctx e with
                      | some ⟨vName, true, c, pr⟩ => (ctx.refineVar vName pr, [(vName, ⟨c, pr⟩)])
                      | _                         => (ctx, [])
                    let (restRes, restObs) ← elabAndBundle env octx (pf.append (.assumeTrue condC .nil)) ctxNext rest
                    pure (wrapAndPlain condT addedRefs restRes, condObs ++ restObs)
  termination_by es => (sizeOf es - es.length, 2)

  private def checkIte {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (expected : RefDataTy (projectPol brands)) (c t e : RawExpr) :
      ElabM (Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) expected.erased.toRTy ×
        List (CallObl (projectPol brands) impTys)) :=
    have := rawExpr_sizeOf_pos c
    have := rawExpr_sizeOf_pos t
    have := rawExpr_sizeOf_pos e
    match c with
    | .bin "&&" l r sp => do
        let ⟨es, hSz⟩ := flattenAndPair l r sp
        have : sizeOf es - es.length < sizeOf (RawExpr.bin "&&" l r sp) + sizeOf t + sizeOf e := by omega
        let (andRes, condObs) ← elabAndBundle env octx pf ctx es
        finishAndBranch octx pf ctx andRes condObs
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected t)
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected e)
    | c' =>
        elabSingleNarrowBranch env octx pf ctx c'
          (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) c')
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected t)
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected e)
  termination_by (sizeOf c + sizeOf t + sizeOf e, 2)

  private def synthRecordFields {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (rawFs : List (String × RawExpr)) →
      ElabM ((Σ fs : List (String × Bool × BaseTy),
        RefFields (projectPol brands) fs ×
        Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (fieldsToRTy fs)) ×
        List (CallObl (projectPol brands) impTys))
    | [] => pure (⟨[], .nil, .lit .unit⟩, [])
    | (k, rawE) :: rest => do
        let (⟨τ, t⟩, obs1) ← synthExpr env octx pf ctx rawE
        let (⟨fs', rfs', t'⟩, obs2) ← synthRecordFields env octx pf ctx rest
        pure (⟨(k, τ.erased.opt, τ.erased.base) :: fs',
          .cons k τ.erased.opt τ.base τ.optRefs rfs', .pair t t'⟩, obs1 ++ obs2)
  termination_by rawFs => (sizeOf rawFs, 0)

  private def checkExpr {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (expected : RefDataTy (projectPol brands)) (raw : RawExpr) :
      ElabM (Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) expected.erased.toRTy ×
        List (CallObl (projectPol brands) impTys)) :=
    let fallback (exp : RefDataTy (projectPol brands)) :
        ElabM (Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) exp.erased.toRTy ×
          List (CallObl (projectPol brands) impTys)) := do
      let (⟨actual, t⟩, obs) ← synthExpr env octx pf ctx raw
      match coerceRefData octx pf actual exp t with
      | some (coerced, cObs) => pure (coerced, obs ++ cObs)
      | none =>
          fail env.fp "E_TYPE_MISMATCH"
            s!"Expected '{exp.erased.pretty}', got '{actual.erased.pretty}'." (rawSpan raw)
    match raw with
    | .undefLit _ =>
        match expected with
        | ⟨⟨true, b⟩, ⟨_, optRefs⟩⟩ =>
            let t : Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (optRTy true b.toRTy) :=
              .inr (.litBool false)
            let obs := emitPredListObls octx pf ⟨true, b⟩ [] optRefs (octx.lc.closeSmart extra t)
            pure (t, obs)
        | exp => fallback exp
    | .strLit s sp =>
        match expected with
        | ⟨⟨opt, .strEnum lits⟩, ⟨.strEnum _ baseRefs, optRefs⟩⟩ =>
            match injectStrEnumTerm s lits with
            | some enumT =>
                let baseObs := emitPredListObls octx pf (.plain (.strEnum lits)) [] baseRefs
                  (octx.lc.closeSmart extra enumT)
                let wrapOpt : (o : Bool) → Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (strEnumToRTy lits) →
                    Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (optRTy o (strEnumToRTy lits))
                  | false, t => t
                  | true,  t => .inl t
                let outT := wrapOpt opt enumT
                let optObs := emitPredListObls octx pf ⟨opt, .strEnum lits⟩ [] optRefs
                  (octx.lc.closeSmart extra outT)
                pure (outT, baseObs ++ optObs)
            | none =>
                fail env.fp "E_UNKNOWN_VARIANT"
                  s!"Unknown string literal '{s}' for enum type '{(BaseTy.strEnum lits).pretty}'." sp
        | exp => fallback exp
    | .obj rawFs sp =>
        match expected with
        | ⟨⟨opt, .record expFs⟩, ⟨.record expRfs baseRefs, optRefs⟩⟩ => do
            let ⟨sorted, hSz⟩ ← checkValidRawFields env.fp rawFs sp
            if sorted.map (·.1) != expFs.map (·.1) then
              fail env.fp "E_FIELD_MISMATCH"
                s!"Object literal keys [{String.intercalate ", " (sorted.map (·.1))}] do not match expected [{String.intercalate ", " (expFs.map (·.1))}]." sp
            else
              have : sizeOf sorted < 1 + sizeOf rawFs + sizeOf sp := by rw [hSz]; omega
              let (inner, obs) ← checkRecordFields env octx pf ctx expRfs sorted sp
              let baseObs := emitPredListObls octx pf (.plain (.record expFs)) [] baseRefs
                (octx.lc.closeSmart extra inner)
              let wrapOpt : (o : Bool) → Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (fieldsToRTy expFs) →
                  Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (optRTy o (fieldsToRTy expFs))
                | false, t => t
                | true,  t => .inl t
              let outT := wrapOpt opt inner
              let optObs := emitPredListObls octx pf ⟨opt, .record expFs⟩ [] optRefs
                (octx.lc.closeSmart extra outT)
              pure (outT, obs ++ baseObs ++ optObs)
        | ⟨⟨opt, .union disc variants⟩, ⟨.union _ expRvs baseRefs, optRefs⟩⟩ => do
            let ⟨sorted, hSz⟩ ← checkValidRawFields env.fp rawFs sp
            let some discExpr := lookupAssoc sorted disc
              | fail env.fp "E_FIELD_MISMATCH"
                  s!"Union object literal is missing discriminant field '{disc}'." sp
            let tag ← match discExpr with
              | .strLit s _ => pure s
              | _ =>
                  fail env.fp "E_INVALID_DISCRIMINANT"
                    s!"Discriminant field '{disc}' in union literal must be a string literal." sp
            let some ⟨expFs, expRfs⟩ := lookupRefVariant tag expRvs
              | fail env.fp "E_UNKNOWN_VARIANT"
                  s!"Unknown variant tag '{tag}' for union discriminant '{disc}'." sp
            let payloadRawFs := sorted.filter (fun p => p.1 != disc)
            if payloadRawFs.map (·.1) != expFs.map (·.1) then
              fail env.fp "E_FIELD_MISMATCH"
                s!"Union variant '{tag}' keys [{String.intercalate ", " (payloadRawFs.map (·.1))}] do not match expected [{String.intercalate ", " (expFs.map (·.1))}]." sp
            else
              have hFilt : sizeOf payloadRawFs ≤ sizeOf sorted := sizeOf_filter_le _ sorted
              have : sizeOf payloadRawFs < 1 + sizeOf rawFs + sizeOf sp := by rw [hSz] at hFilt; omega
              let (payloadT, obs) ← checkRecordFields env octx pf ctx expRfs payloadRawFs sp
              let some unionT := injectVariantTerm tag variants expFs payloadT
                | fail env.fp "E_UNKNOWN_VARIANT"
                    s!"Internal variant injection failure for '{tag}'." sp
              let baseObs := emitPredListObls octx pf (.plain (.union disc variants)) [] baseRefs
                (octx.lc.closeSmart extra unionT)
              let wrapOpt : (o : Bool) → Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (variantsToRTy variants) →
                  Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (optRTy o (variantsToRTy variants))
                | false, t => t
                | true,  t => .inl t
              let outT := wrapOpt opt unionT
              let optObs := emitPredListObls octx pf ⟨opt, .union disc variants⟩ [] optRefs
                (octx.lc.closeSmart extra outT)
              pure (outT, obs ++ baseObs ++ optObs)
        | exp => fallback exp
    | .ite c t e _ => checkIte env octx pf ctx expected c t e
    | .var name sp => do
        match ctx.lookup name with
        | some ⟨.narrowedSub disc (vs := remVs) remRefVs _ _, mem⟩ =>
            match coerceRefData octx pf ⟨.plain (.union disc remVs), ⟨.union disc remRefVs [], []⟩⟩ expected (.var mem) with
            | some res => pure res
            | none =>
                let (⟨actual, t⟩, obs) ← synthExpr env octx pf ctx (.var name sp)
                match coerceRefData octx pf actual expected t with
                | some (coerced, cObs) => pure (coerced, obs ++ cObs)
                | none =>
                    fail env.fp "E_TYPE_MISMATCH"
                      s!"Expected '{expected.erased.pretty}', got '{actual.erased.pretty}'." sp
        | some ⟨.narrowedSingle disc tag (fs := fs) refFs origBase origRef, mem⟩ =>
            let origHit? := do
              let origMem ← ctx.lookupOrigBase name origBase
              coerceRefData octx pf ⟨.plain origBase, ⟨origRef, []⟩⟩ expected (.var origMem)
            match origHit? with
            | some res => pure res
            | none =>
                match hExp : expected with
                | ⟨⟨opt2, .union disc2 vs2⟩, ⟨.union _ rvs2 baseRefs2, optRefs2⟩⟩ =>
                    if disc2 == disc then
                      match lookupRefVariant tag rvs2 with
                      | some ⟨expFs2, expRfs2⟩ =>
                          if hFs : fs = expFs2 then
                            let payloadT : Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (fieldsToRTy expFs2) :=
                              hFs ▸ (.var mem)
                            let fieldObs :=
                              if (hFs ▸ refFs).coversRefs expRfs2 then []
                              else emitRefIntroFields octx pf (hFs ▸ refFs) expRfs2
                                (octx.lc.closeSmart extra payloadT)
                            match injectVariantTerm tag vs2 expFs2 payloadT with
                            | some inj =>
                                let baseObs := emitPredListObls octx pf (.plain (.union disc2 vs2)) [] baseRefs2
                                  (octx.lc.closeSmart extra inj)
                                let wrapOpt : (o : Bool) → Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (variantsToRTy vs2) →
                                    Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (optRTy o (variantsToRTy vs2))
                                  | false, t => t
                                  | true,  t => .inl t
                                let outT := wrapOpt opt2 inj
                                let optObs := emitPredListObls octx pf ⟨opt2, .union disc2 vs2⟩ [] optRefs2
                                  (octx.lc.closeSmart extra outT)
                                pure (hExp ▸ outT, fieldObs ++ baseObs ++ optObs)
                            | none =>
                                fail env.fp "E_TYPE_MISMATCH"
                                  s!"Expected '{expected.erased.pretty}', got variant '{tag}' of '{origBase.pretty}'." sp
                          else
                            fail env.fp "E_TYPE_MISMATCH"
                              s!"Expected '{expected.erased.pretty}', got variant '{tag}' of '{origBase.pretty}'." sp
                      | none =>
                          fail env.fp "E_TYPE_MISMATCH"
                            s!"Expected '{expected.erased.pretty}', got variant '{tag}' of '{origBase.pretty}'." sp
                    else
                      fail env.fp "E_TYPE_MISMATCH"
                        s!"Expected '{expected.erased.pretty}', got '{origBase.pretty}'." sp
                | _ =>
                    fail env.fp "E_TYPE_MISMATCH"
                      s!"Expected '{expected.erased.pretty}', got '{origBase.pretty}'." sp
        | some ⟨.narrowedStrLit lit origBase origRef, _⟩ =>
            match hExp : expected with
            | ⟨⟨opt, .str⟩, ⟨.str baseRefs, optRefs⟩⟩ =>
                let litT : Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (.base .str) :=
                  .lit (.str lit)
                let baseObs := emitPredListObls octx pf (.plain .str) [] baseRefs (octx.lc.closeSmart extra litT)
                let wrapOpt : (o : Bool) → Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (.base .str) →
                    Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (optRTy o (.base .str))
                  | false, t => t
                  | true,  t => .inl t
                let outT := wrapOpt opt litT
                let optObs := emitPredListObls octx pf ⟨opt, .str⟩ [] optRefs (octx.lc.closeSmart extra outT)
                pure (hExp ▸ outT, baseObs ++ optObs)
            | ⟨⟨opt, .strEnum expLits⟩, ⟨.strEnum _ baseRefs, optRefs⟩⟩ =>
                let origHit? := do
                  let origMem ← ctx.lookupOrigBase name origBase
                  coerceRefData octx pf ⟨.plain origBase, ⟨origRef, []⟩⟩
                    ⟨⟨opt, .strEnum expLits⟩, ⟨.strEnum expLits baseRefs, optRefs⟩⟩ (.var origMem)
                match origHit? with
                | some (coerced, cObs) => pure (hExp ▸ coerced, cObs)
                | none =>
                    match injectStrEnumTerm lit expLits with
                    | some inj =>
                        let baseObs := emitPredListObls octx pf (.plain (.strEnum expLits)) [] baseRefs
                          (octx.lc.closeSmart extra inj)
                        let wrapOpt : (o : Bool) → Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (strEnumToRTy expLits) →
                            Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (optRTy o (strEnumToRTy expLits))
                          | false, t => t
                          | true,  t => .inl t
                        let outT := wrapOpt opt inj
                        let optObs := emitPredListObls octx pf ⟨opt, .strEnum expLits⟩ [] optRefs
                          (octx.lc.closeSmart extra outT)
                        pure (hExp ▸ outT, baseObs ++ optObs)
                    | none =>
                        fail env.fp "E_TYPE_MISMATCH"
                          s!"Expected '{(⟨opt, .strEnum expLits⟩ : DataTy).pretty}', got literal '\"{lit}\"' of '{origBase.pretty}'." sp
            | _ =>
                let origHit? := do
                  let origMem ← ctx.lookupOrigBase name origBase
                  coerceRefData octx pf ⟨.plain origBase, ⟨origRef, []⟩⟩ expected (.var origMem)
                match origHit? with
                | some res => pure res
                | none =>
                    fail env.fp "E_TYPE_MISMATCH"
                      s!"Expected '{expected.erased.pretty}', got '{origBase.pretty}'." sp
        | some ⟨.narrowedStrEnum remLits origBase origRef, mem⟩ =>
            let exactOrStr? :=
              if expected.erased.base == .str || expected.erased.base == .strEnum remLits then
                coerceRefData octx pf (RefDataTy.plain (.plain (.strEnum remLits))) expected (.var mem)
              else none
            match exactOrStr? with
            | some res => pure res
            | none =>
                let origHit? := do
                  let origMem ← ctx.lookupOrigBase name origBase
                  coerceRefData octx pf ⟨.plain origBase, ⟨origRef, []⟩⟩ expected (.var origMem)
                match origHit? with
                | some res => pure res
                | none =>
                    match coerceRefData octx pf (RefDataTy.plain (.plain (.strEnum remLits))) expected (.var mem) with
                    | some res => pure res
                    | none =>
                        fail env.fp "E_TYPE_MISMATCH"
                          s!"Expected '{expected.erased.pretty}', got '{(BaseTy.strEnum remLits).pretty}'." sp
        | _ =>
            let (⟨actual, t⟩, obs) ← synthExpr env octx pf ctx (.var name sp)
            match coerceRefData octx pf actual expected t with
            | some (coerced, cObs) => pure (coerced, obs ++ cObs)
            | none =>
                fail env.fp "E_TYPE_MISMATCH"
                  s!"Expected '{expected.erased.pretty}', got '{actual.erased.pretty}'." sp
    | _ => fallback expected
  termination_by (sizeOf raw, 1)

  private def rawSpan : RawExpr → Span
    | .strLit _ sp | .bigLit _ sp | .boolLit _ sp | .undefLit sp | .var _ sp
    | .bin _ _ _ sp | .un _ _ sp | .obj _ sp | .prop _ _ sp | .ite _ _ _ sp
    | .call _ _ sp | .wrap _ _ sp | .unwrap _ _ sp => sp

  private def checkRecordFields {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      {expFs : List (String × Bool × BaseTy)} (expRfs : RefFields (projectPol brands) expFs)
      (rawFs : List (String × RawExpr)) (sp : Span) :
      ElabM (Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (fieldsToRTy expFs) ×
        List (CallObl (projectPol brands) impTys)) :=
    match expFs, expRfs with
    | [], .nil =>
        match rawFs with
        | [] => pure (.lit .unit, [])
        | _  => fail env.fp "E_FIELD_MISMATCH" "Record field count mismatch." sp
    | (_, opt, b) :: _, .cons _ _ hb hOpt restE =>
        match rawFs with
        | (_, rawE) :: restR => do
            let (v, obs1) ← checkExpr env octx pf ctx ⟨⟨opt, b⟩, ⟨hb, hOpt⟩⟩ rawE
            let (r, obs2) ← checkRecordFields env octx pf ctx restE restR sp
            pure (.pair v r, obs1 ++ obs2)
        | [] => fail env.fp "E_FIELD_MISMATCH" "Record field count mismatch." sp
  termination_by (sizeOf rawFs, 0)

  private def checkArgTerms {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      {ps : List DataTy} (psRef : RefParams (projectPol brands) ps)
      (args : List RawExpr) (sp : Span) :
      ElabM (ArgTerms (projectPol brands) env.modName (extra ++ Γ_mod) ps ×
        List (CallObl (projectPol brands) impTys)) :=
    match ps, psRef with
    | [], .nil =>
        match args with
        | [] => pure (.nil, [])
        | _  => fail env.fp "E_ARITY_MISMATCH" s!"Expected 0 argument(s), got {args.length}." sp
    | p :: tail, .cons pRef psRef =>
        match args with
        | a :: rest => do
            let (aT, aObs) ← checkExpr env octx pf ctx ⟨p, pRef⟩ a
            let (restT, restObs) ← checkArgTerms env octx pf ctx psRef rest sp
            pure (.cons aT restT, aObs ++ restObs)
        | [] =>
            fail env.fp "E_ARITY_MISMATCH" s!"Expected {tail.length + 1} argument(s), got 0." sp
  termination_by (sizeOf args, 0)
end

private def checkStmts {brands : List BrandMeta}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) env.modName
      (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (ret : RefDataTy (projectPol brands)) (stmts : List RawStmt) (spFallback : Span) :
    ElabM (Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) ret.erased.toRTy ×
      List (CallObl (projectPol brands) impTys)) :=
  match stmts with
  | [] => fail env.fp "E_MISSING_RETURN" "Control path reaches end of block without returning." spFallback
  | [.ret expr _] => checkExpr env octx pf ctx ret expr
  | .ret _ sp :: _ :: _ => fail env.fp "E_UNREACHABLE_CODE" "Unreachable statement after 'return'." sp
  | .constDecl name ty? init sp :: rest => do
      checkFreshBind env ctx name sp
      let (⟨τ, rhs⟩, initObs) ← match ty? with
        | some rawTy => do
            let τ ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
              env.invalidPredInfo env.pass1TypeNames sp rawTy
            let (t, obs) ← checkExpr env octx pf ctx τ init
            pure (⟨τ, t⟩, obs)
        | none => synthExpr env octx pf ctx init
      let rhsC := octx.lc.closeSmart extra rhs
      let pfNext := pf.append (.bindLet rhsC .nil)
      let ctxNext : Ctx (projectPol brands) ((τ.erased.toRTy :: extra) ++ Γ_mod) := .cons name (.val τ) ctx
      let (body, restObs) ← checkStmts env octx pfNext ctxNext ret rest sp
      pure (termLetIn rhs body, initObs ++ restObs)
  | .ifStmt cond thn els sp :: rest => do
      if !els.isEmpty && !rest.isEmpty then
        fail env.fp "E_TRAILING_STMT"
          "Statements after an if/else block are not supported; place them inside the branches or use early return." sp
      else
        let ⟨elsStmts, _hEls⟩ :
            { s : List RawStmt // sizeOf s < 1 + (1 + sizeOf cond + sizeOf thn + sizeOf els + sizeOf sp) + sizeOf rest } :=
          match hE : els with
          | []           => ⟨rest, by omega⟩
          | eHead :: eTl => ⟨eHead :: eTl, by rw [← hE]; omega⟩
        match hCond : cond with
        | .bin "&&" l r spAnd =>
            have : sizeOf elsStmts <
                1 + (1 + sizeOf (RawExpr.bin "&&" l r spAnd) + sizeOf thn + sizeOf els + sizeOf sp) + sizeOf rest := by
              rw [← hCond]; exact _hEls
            let ⟨es, _⟩ := flattenAndPair l r spAnd
            let (andRes, condObs) ← elabAndBundle env octx pf ctx es
            finishAndBranch octx pf ctx andRes condObs
              (fun pf' ctx' => checkStmts env octx pf' ctx' ret thn sp)
              (fun pf' ctx' => checkStmts env octx pf' ctx' ret elsStmts sp)
        | _ =>
            elabSingleNarrowBranch env octx pf ctx cond
              (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
              (fun pf' ctx' => checkStmts env octx pf' ctx' ret thn sp)
              (fun pf' ctx' => checkStmts env octx pf' ctx' ret elsStmts sp)
termination_by sizeOf stmts

private def pushRefParamsForward {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ) (sp : Span) :
    (ps : List (String × RefDataTy (projectPol brands))) →
    ElabM (Ctx (projectPol brands) ((ps.map (fun p => p.2.erased)).map DataTy.toRTy ++ Γ))
  | [] => pure ctx
  | (pName, pRef) :: ps => do
      let inner ← pushRefParamsForward env ctx sp ps
      checkFreshBind env inner pName sp
      pure (.cons pName (.val pRef) inner)

/-! ## 5. Two-Pass Project Elaboration & Machine-Checked `ModContractInfo.SoundFor` -/

private structure Pass1Mod where
  file            : RawFile
  depNames        : List Mod
  typeEnv         : List (String × DataTy)
  varEnv          : List (String × List (String × VariantFieldTy))
  tagScope        : List (String × TagInfo)
  exportedTypes   : List (String × DataTy)
  exportedVarEnv  : List (String × List (String × VariantFieldTy))
  exportedTags    : List (String × TagInfo)

private def soundTsRuntimeImports : List String :=
  ["Brand", "Opaque", "Secret", "Shape", "boundary"]

private def soundTsTypeImports : List String :=
  ["Infer", "InferShape", "UnionFromVariants", "BrandValue", "OpaqueValue", "SecretValue", "Refined"]

private def unwrapRefinedBase : RawType → RawType
  | .refined b _ _ => unwrapRefinedBase b
  | t              => t

private def hasRefinedReq : RawType → Bool
  | .refined b _ req? => req?.isSome || hasRefinedReq b
  | _                 => false

private def pass1File (prevMods : List Pass1Mod) (f : RawFile) :
    ElabM (Pass1Mod × List BrandMeta × List Tag) := do
  let mut typeEnv : List (String × DataTy) := []
  let mut varEnv : List (String × List (String × VariantFieldTy)) := []
  let mut tagScope : List (String × TagInfo) := []
  let mut seenTop : List String := []
  let mut pendingCompanions : List String := []
  let mut depNames : List Mod := []
  for imp in f.imports do
    if imp.isNamespace then
      fail f.filePath "E_NAMESPACE_IMPORT" "Namespace imports (`import * as ...`) are not allowed." imp.span
    match imp.kind with
    | "sound-ts" =>
        for n in imp.names do
          let ok :=
            if imp.typeOnly then
              soundTsTypeImports.contains n.imported || soundTsRuntimeImports.contains n.imported
            else
              soundTsRuntimeImports.contains n.imported
          if !ok then
            fail f.filePath "E_UNKNOWN_RUNTIME_IMPORT"
              s!"Unknown or type-only import '{n.imported}' from 'sound-ts' (types require 'import type')." imp.span
          if n.imported != n.localName then
            fail f.filePath "E_NO_RUNTIME_ALIAS"
              s!"Aliasing 'sound-ts' import '{n.imported} as {n.localName}' is not allowed." imp.span
          if seenTop.contains n.localName then
            fail f.filePath "E_SHADOWING" s!"Duplicate import binding '{n.localName}'." imp.span
          seenTop := n.localName :: seenTop
    | "sound-file" =>
        if !imp.typeOnly && !depNames.contains imp.resolvedMod then
          depNames := depNames ++ [imp.resolvedMod]
        match prevMods.find? (fun pm => pm.file.modName == imp.resolvedMod) with
        | none =>
            fail f.filePath "E_UNKNOWN_MOD" s!"Unresolved sound module '{imp.resolvedMod}'." imp.span
        | some pm =>
            for n in imp.names do
              checkValidIdent f.filePath n.localName imp.span
              if seenTop.contains n.localName then
                fail f.filePath "E_SHADOWING" s!"Duplicate import binding '{n.localName}'." imp.span
              seenTop := n.localName :: seenTop
              if imp.typeOnly then
                if let some ty := lookupAssoc pm.exportedTypes n.imported then
                  typeEnv := (n.localName, ty) :: typeEnv
                else if let some vfs := lookupAssoc pm.exportedVarEnv n.imported then
                  varEnv := (n.localName, vfs) :: varEnv
                else
                  fail f.filePath "E_UNKNOWN_TYPE_IMPORT"
                    s!"Module '{imp.resolvedMod}' does not export type '{n.imported}'." imp.span
              else
                if let some ti := lookupAssoc pm.exportedTags n.imported then
                  tagScope := (n.localName, ti) :: tagScope
                  if let some ty := lookupAssoc pm.exportedTypes n.imported then
                    typeEnv := (n.localName, ty) :: typeEnv
    | _ =>
        fail f.filePath "E_EXTERNAL_IMPORT"
          s!"Cannot import non-sound module '{imp.specifier}' inside '*.sound.ts'." imp.span
  let mut exportedTypes : List (String × DataTy) := []
  let mut exportedVarEnv : List (String × List (String × VariantFieldTy)) := []
  let mut exportedTags : List (String × TagInfo) := []
  let mut p1Brands : List BrandMeta := []
  let mut p1SecretTags : List Tag := []
  for decl in f.decls do
    match decl with
    | .typeAlias exported name rawTy sp =>
        checkValidIdent f.filePath name sp
        if hasRefinedReq rawTy then
          fail f.filePath "E_CONTRACT_TYPE_MISMATCH"
            "Value refinement 'Refined<T, typeof pred>' takes only 2 arguments (precondition '_Req' is only valid on function types)." sp
        let isCompanion := match unwrapRefinedBase rawTy with
          | .ref r => r == name && pendingCompanions.contains name
          | _ => false
        if isCompanion then
          pendingCompanions := pendingCompanions.filter (· != name)
          if exported && (lookupAssoc exportedTypes name).isNone then
            if let some ty := lookupAssoc typeEnv name then
              exportedTypes := (name, ty) :: exportedTypes
        else
          if seenTop.contains name then
            fail f.filePath "E_SHADOWING" s!"Duplicate declaration or type alias '{name}'." sp
          seenTop := name :: seenTop
          match rawTy with
          | .record fs =>
              if hasStrLitField fs then
                if hasDuplicateNames (fs.map (·.1)) then
                  fail f.filePath "E_DUPLICATE_FIELD" "Duplicate field name in record type." sp
                let vfs ← resolveRawVariantFields f.filePath typeEnv varEnv sp fs
                varEnv := (name, vfs) :: varEnv
                if exported then exportedVarEnv := (name, vfs) :: exportedVarEnv
              else
                let resolved ← resolveRawType f.filePath typeEnv varEnv sp (.record fs)
                typeEnv := (name, resolved) :: typeEnv
                if exported then exportedTypes := (name, resolved) :: exportedTypes
          | _ =>
              let resolved ← resolveRawType f.filePath typeEnv varEnv sp rawTy
              typeEnv := (name, resolved) :: typeEnv
              if exported then exportedTypes := (name, resolved) :: exportedTypes
    | .brandDecl isOpaque exported name tag shape sp =>
        checkValidIdent f.filePath name sp
        if tag.isEmpty then
          fail f.filePath "E_INVALID_TAG" "Brand/Opaque tag must be a non-empty string." sp
        if seenTop.contains name then
          fail f.filePath "E_SHADOWING" s!"Duplicate brand, opaque, secret, import, or type name '{name}'." sp
        let carrierData ← resolveRawShape f.filePath tagScope sp shape
        if carrierData.opt then
          fail f.filePath "E_OPTIONAL_CARRIER"
            s!"Brand/Opaque '{tag}' carrier cannot be optional ('T | undefined')." sp
        let mode : BrandMode := if isOpaque then .opaque else .transparent
        let bm : BrandMeta := {
          localName := name, tag := tag, owner := f.modName, mode := mode, carrier := carrierData.base
        }
        let ti : TagInfo := { tag := tag, carrier := carrierData.base, kind := .brand f.modName mode }
        let brandTy : DataTy := .plain (.brand tag carrierData.base)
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
          fail f.filePath "E_INVALID_TAG" "Secret tag must be a non-empty string." sp
        if seenTop.contains name then
          fail f.filePath "E_SHADOWING" s!"Duplicate brand, opaque, secret, import, or type name '{name}'." sp
        let carrierData ← resolveRawShape f.filePath tagScope sp shape
        let carrierBase ← match carrierData with
          | ⟨false, .str⟩  => pure BaseTy.str
          | ⟨false, .big⟩  => pure BaseTy.big
          | ⟨false, .bool⟩ => pure BaseTy.bool
          | _ =>
              fail f.filePath "E_INVALID_SECRET_CARRIER"
                s!"Secret '{tag}' carrier must be a plain primitive (Shape.str, Shape.big, or Shape.bool); got '{carrierData.pretty}'." sp
        let ti : TagInfo := { tag := tag, carrier := carrierBase, kind := .secret }
        let secretTy : DataTy := .plain (.brand tag carrierBase)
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
    file := f, depNames := depNames, typeEnv := typeEnv, varEnv := varEnv, tagScope := tagScope,
    exportedTypes := exportedTypes, exportedVarEnv := exportedVarEnv, exportedTags := exportedTags
  }, p1Brands, p1SecretTags)

private def checkBoundaryRefMatch {pol : BoundaryPolicy} (fp pName : String) (sp : Span)
    (shapeRef annRef : RefDataTy pol) : ElabM Unit := do
  if hEq : annRef.erased = shapeRef.erased then
    let annOnShape : RefOf pol shapeRef.erased := hEq ▸ annRef.ref
    if !shapeRef.ref.coversRefs annOnShape then
      fail fp "E_BOUNDARY_UNREFINED_SHAPE"
        s!"Boundary parameter '{pName}' has refined type requiring predicate(s) not validated by Shape.refined(...)." sp
  else
    fail fp "E_BOUNDARY_TYPE_MISMATCH"
      s!"Boundary parameter '{pName}' annotation '{annRef.erased.pretty}' does not match Shape '{shapeRef.erased.pretty}'." sp

private def resolveRefParams {brands : List BrandMeta} (env : ElabEnv brands)
    (isBoundary : Bool) (sp : Span) :
    List RawParam → ElabM (List (String × RefDataTy (projectPol brands)))
  | [] => pure []
  | p :: rest => do
      let τ ← match isBoundary, p.shape?, p.ty? with
        | true, some rawShape, optTy => do
            let shapeRef ← resolveRawRefShape env.fp env.tagScope env.predScope env.invalidPredInfo sp rawShape
            if let some rawAnn := optTy then
              let annRef ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
                env.invalidPredInfo env.pass1TypeNames sp rawAnn
              checkBoundaryRefMatch env.fp p.name sp shapeRef annRef
            if let some rawRhs := p.rhsTy? then
              let rhsRef ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
                env.invalidPredInfo env.pass1TypeNames sp rawRhs
              checkBoundaryRefMatch env.fp p.name sp shapeRef rhsRef
            pure shapeRef
        | false, none, some rawTy => do
            let lhsRef ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
              env.invalidPredInfo env.pass1TypeNames sp rawTy
            if let some rawRhs := p.rhsTy? then
              let rhsRef ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
                env.invalidPredInfo env.pass1TypeNames sp rawRhs
              if hEq : rhsRef.erased = lhsRef.erased then
                let rhsOnLhs : RefOf (projectPol brands) lhsRef.erased := hEq ▸ rhsRef.ref
                if !(lhsRef.ref.coversRefs rhsOnLhs && rhsOnLhs.coversRefs lhsRef.ref) then
                  fail env.fp "E_TYPE_MISMATCH"
                    s!"Arrow parameter '{p.name}' refinement annotation does not match function type." sp
              else
                fail env.fp "E_TYPE_MISMATCH"
                  s!"Arrow parameter '{p.name}' type '{rhsRef.erased.pretty}' does not match expected '{lhsRef.erased.pretty}'." sp
            pure lhsRef
        | _, _, _ => fail env.fp "E_SYNTAX" s!"Invalid parameter specification for '{p.name}'." sp
      pure ((p.name, τ) :: (← resolveRefParams env isBoundary sp rest))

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

private def buildParamVarArgs {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (ps : List DataTy) → ArgTerms pol m (ps.map DataTy.toRTy ++ Γ) ps
  | []      => .nil
  | _ :: ps =>
      .cons (.var .here) (liftArgTerms (buildParamVarArgs ps))
where
  liftArgTerms {a : RTy tsPrimSig} {Δ : List (RTy tsPrimSig)} :
      {qs : List DataTy} → ArgTerms pol m Δ qs → ArgTerms pol m (a :: Δ) qs
    | [],     .nil       => .nil
    | _ :: _, .cons h tl => .cons (h.rename Mem.there) (liftArgTerms tl)

private def buildEnsVarArgs {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (ret : DataTy) (ps : List DataTy) :
    ArgTerms pol m (ret.toRTy :: (ps.map DataTy.toRTy ++ Γ)) (ps ++ [ret]) :=
  go ps (.cons (.var .here) .nil)
where
  liftArgTerms {a : RTy tsPrimSig} {Δ : List (RTy tsPrimSig)} :
      {qs : List DataTy} → ArgTerms pol m Δ qs → ArgTerms pol m (a :: Δ) qs
    | [],     .nil       => .nil
    | _ :: _, .cons h tl => .cons (h.rename Mem.there) (liftArgTerms tl)

  go {Δ : List (RTy tsPrimSig)} :
      (qs : List DataTy) → ArgTerms pol m (ret.toRTy :: Δ) [ret] →
      ArgTerms pol m (ret.toRTy :: (qs.map DataTy.toRTy ++ Δ)) (qs ++ [ret])
    | [],     retArg => retArg
    | _ :: qs, retArg =>
        let inner := go qs retArg
        let shifted : ArgTerms pol m (_ :: ret.toRTy :: (qs.map DataTy.toRTy ++ Δ)) (qs ++ [ret]) :=
          liftArgTerms inner
        let swapped := swapFirstTwoArgs shifted
        .cons (.var (.there .here)) swapped

  swapMem {a b τ : RTy tsPrimSig} {Δ : List (RTy tsPrimSig)} :
      Mem τ (a :: b :: Δ) → Mem τ (b :: a :: Δ)
    | .here           => .there .here
    | .there .here    => .here
    | .there (.there m) => .there (.there m)

  swapFirstTwoArgs {a b : RTy tsPrimSig} {Δ : List (RTy tsPrimSig)} :
      {qs : List DataTy} → ArgTerms pol m (a :: b :: Δ) qs → ArgTerms pol m (b :: a :: Δ) qs
    | [],     .nil       => .nil
    | _ :: _, .cons h tl => .cons (h.rename swapMem) (swapFirstTwoArgs tl)

private def resolveReqPred {brands : List BrandMeta} {impTys Γ_mod : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ_mod)
    (lc : LetChain (projectPol brands) env.modName impTys Γ_mod)
    (fnScope : List (String × FnScopeEntry (projectPol brands) env.modName impTys))
    (fnName : String) (sig : FnSig) (paramRefs : RefParams (projectPol brands) sig.params)
    (reqName : String) (sp : Span) :
    ElabM (Term tsPrimSig (projectPol brands) env.modName (sig.params.map DataTy.toRTy ++ impTys) .bool) := do
  let some entry := lookupAssoc fnScope reqName
    | fail env.fp "E_UNKNOWN_FN"
        s!"Precondition predicate '{reqName}' for '{fnName}' must be declared earlier in scope." sp
  if hRet : entry.sig.ret = .plain .bool then
    if entry.sig.params.length != sig.params.length then
      fail env.fp "E_CONTRACT_ARITY"
        s!"Precondition '{reqName}' for '{fnName}' expects {sig.params.length} parameter(s), got {entry.sig.params.length}." sp
    else if hParams : entry.sig.params = sig.params then
      let reqRefsOnSig : RefParams (projectPol brands) sig.params := hParams ▸ entry.paramRefs
      if !paramRefs.coversRefs reqRefsOnSig then
        fail env.fp "E_CONTRACT_TYPE_MISMATCH"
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
                  fail env.fp "E_CONTRACT_SIG_MISMATCH" s!"Internal signature mismatch for '{reqName}'." sp
            | _ => fail env.fp "E_UNKNOWN_FN" s!"Unknown precondition function '{reqName}'." sp
    else
      fail env.fp "E_CONTRACT_TYPE_MISMATCH"
        s!"Precondition '{reqName}' parameter types do not match '{fnName}'." sp
  else
    fail env.fp "E_CONTRACT_TYPE_MISMATCH"
      s!"Precondition '{reqName}' for '{fnName}' must return 'boolean', got '{entry.sig.ret.pretty}'." sp

private def resolveEnsPred {brands : List BrandMeta} {impTys Γ_mod : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ_mod)
    (lc : LetChain (projectPol brands) env.modName impTys Γ_mod)
    (fnScope : List (String × FnScopeEntry (projectPol brands) env.modName impTys))
    (fnName : String) (sig : FnSig) (paramRefs : RefParams (projectPol brands) sig.params)
    (retRef : RefOf (projectPol brands) sig.ret) (ensName : String) (sp : Span) :
    ElabM (Term tsPrimSig (projectPol brands) env.modName
      (sig.ret.toRTy :: (sig.params.map DataTy.toRTy ++ impTys)) .bool) := do
  let some entry := lookupAssoc fnScope ensName
    | fail env.fp "E_UNKNOWN_FN"
        s!"Postcondition predicate '{ensName}' for '{fnName}' must be declared earlier in scope." sp
  if hRet : entry.sig.ret = .plain .bool then
    if entry.sig.params.length != sig.params.length + 1 then
      fail env.fp "E_CONTRACT_ARITY"
        s!"Postcondition '{ensName}' for '{fnName}' expects {sig.params.length + 1} parameter(s) (args + return value), got {entry.sig.params.length}." sp
    else if hParams : entry.sig.params = sig.params ++ [sig.ret] then
      let allSigRefs : RefParams (projectPol brands) (sig.params ++ [sig.ret]) :=
        paramRefs.append (.cons retRef .nil)
      let ensRefsOnSig : RefParams (projectPol brands) (sig.params ++ [sig.ret]) :=
        hParams ▸ entry.paramRefs
      if !allSigRefs.coversRefs ensRefsOnSig then
        fail env.fp "E_CONTRACT_TYPE_MISMATCH"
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
                  fail env.fp "E_CONTRACT_SIG_MISMATCH" s!"Internal signature mismatch for '{ensName}'." sp
            | _ => fail env.fp "E_UNKNOWN_FN" s!"Unknown postcondition function '{ensName}'." sp
    else
      fail env.fp "E_CONTRACT_TYPE_MISMATCH"
        s!"Postcondition '{ensName}' parameter/return types do not match '{fnName}'." sp
  else
    fail env.fp "E_CONTRACT_TYPE_MISMATCH"
      s!"Postcondition '{ensName}' for '{fnName}' must return 'boolean', got '{entry.sig.ret.pretty}'." sp

mutual
  private def exprWrapsBrand (bName : String) : RawExpr → Bool
    | .wrap n arg _   => n == bName || exprWrapsBrand bName arg
    | .unwrap _ arg _ => exprWrapsBrand bName arg
    | .bin _ l r _    => exprWrapsBrand bName l || exprWrapsBrand bName r
    | .un _ a _       => exprWrapsBrand bName a
    | .obj fs _       => fieldExprsWrapsBrand bName fs
    | .prop t _ _     => exprWrapsBrand bName t
    | .ite c t e _    => exprWrapsBrand bName c || exprWrapsBrand bName t || exprWrapsBrand bName e
    | .call _ args _  => exprsWrapsBrand bName args
    | _               => false

  private def exprsWrapsBrand (bName : String) : List RawExpr → Bool
    | [] => false
    | e :: rest => exprWrapsBrand bName e || exprsWrapsBrand bName rest

  private def fieldExprsWrapsBrand (bName : String) : List (String × RawExpr) → Bool
    | [] => false
    | (_, e) :: rest => exprWrapsBrand bName e || fieldExprsWrapsBrand bName rest
end

mutual
  private def stmtsWrapsBrand (bName : String) : List RawStmt → Bool
    | [] => false
    | s :: rest => stmtWrapsBrand bName s || stmtsWrapsBrand bName rest

  private def stmtWrapsBrand (bName : String) : RawStmt → Bool
    | .constDecl _ _ init _ => exprWrapsBrand bName init
    | .ifStmt c t e _       => exprWrapsBrand bName c || stmtsWrapsBrand bName t || stmtsWrapsBrand bName e
    | .ret e _              => exprWrapsBrand bName e
end

mutual
  private def baseContainsTag (tag : Tag) : BaseTy → Bool
    | .str | .big | .bool | .strEnum _ => false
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

private structure DeclsElabRes (pol : BoundaryPolicy) (m : Mod)
    (impTys Γ : List (RTy tsPrimSig)) (lc : LetChain pol m impTys Γ) where
  exports          : List (String × ExportSig)
  body             : Term tsPrimSig pol m Γ (exportsToRTy exports)
  exportContracts  : List (String × Σ sig : FnSig, ExportContract pol m impTys sig)
  localObls        : List (ModObl pol impTys)
  callObls         : List (CallObl pol impTys)
  exportedRefTypes : List (String × RefDataTy pol)
  exportedRefVars  : List (String × List (String × RefVariantFieldTy pol))
  exportedPreds    : List (String × Σ c : DataTy, PredRef pol c.toRTy)
  exportedValRefs  : List (String × RefDataTy pol)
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

private def elabDecls {brands : List BrandMeta} {impTys Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ)
    (lc : LetChain (projectPol brands) env.modName impTys Γ)
    (contractScope : List (String × ContractInScope (projectPol brands)))
    (fnScope : List (String × FnScopeEntry (projectPol brands) env.modName impTys))
    (pendingCompanions : List String)
    (usedBrands : List String) :
    List RawDecl →
    ElabM (DeclsElabRes (projectPol brands) env.modName impTys Γ lc)
  | [] => pure {
      exports          := []
      body             := .lit .unit
      exportContracts  := []
      localObls        := []
      callObls         := []
      exportedRefTypes := []
      exportedRefVars  := []
      exportedPreds    := []
      exportedValRefs  := []
      hSound           := fun _ _ _ _ _ _ hMem => by cases hMem
    }
  | decl :: rest =>
      match decl with
      | .brandDecl _ exported name tag shape sp => do
          let carrierData ← resolveRawShape env.fp env.tagScope sp shape
          let brandRef : RefDataTy (projectPol brands) :=
            RefDataTy.plain (.plain (.brand tag carrierData.base))
          let env' := { env with refTypeEnv := (name, brandRef) :: env.refTypeEnv }
          let tailRes ← elabDecls env' ctx lc contractScope fnScope
            (name :: pendingCompanions) usedBrands rest
          let expTypes :=
            if exported then
              -- If a companion alias later refined `name`, `tailRes.exportedRefTypes` already has it first
              if (lookupAssoc tailRes.exportedRefTypes name).isSome then tailRes.exportedRefTypes
              else (name, brandRef) :: tailRes.exportedRefTypes
            else tailRes.exportedRefTypes
          pure { tailRes with exportedRefTypes := expTypes }
      | .secretDecl exported name tag shape sp => do
          let carrierData ← resolveRawShape env.fp env.tagScope sp shape
          let secretRef : RefDataTy (projectPol brands) :=
            RefDataTy.plain (.plain (.brand tag carrierData.base))
          let env' := { env with refTypeEnv := (name, secretRef) :: env.refTypeEnv }
          let tailRes ← elabDecls env' ctx lc contractScope fnScope
            (name :: pendingCompanions) usedBrands rest
          let expTypes :=
            if exported then (name, secretRef) :: tailRes.exportedRefTypes
            else tailRes.exportedRefTypes
          pure { tailRes with exportedRefTypes := expTypes }
      | .typeAlias exported name rawTy sp => do
          let isCompanion := match unwrapRefinedBase rawTy with
            | .ref r => r == name && pendingCompanions.contains name
            | _ => false
          if isCompanion then
            let resolved ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
              env.invalidPredInfo env.pass1TypeNames sp rawTy
            if resolved.hasRefs then
              if usedBrands.contains name then
                fail env.fp "E_COMPANION_ORDER"
                  s!"Companion refinement 'type {name} = Refined<Infer<typeof {name}>, ...>' must appear before any function/value wrapping or returning '{name}'." sp
              match lookupAssoc env.tagScope name with
              | some ⟨_, _, .secret⟩ =>
                  fail env.fp "E_SECRET_OP"
                    s!"Secret '{name}' cannot have a value refinement predicate inside '*.sound.ts'." sp
              | _ => pure ()
            let env' := { env with refTypeEnv := (name, resolved) :: env.refTypeEnv }
            let tailRes ← elabDecls env' ctx lc contractScope fnScope
              (pendingCompanions.filter (· != name)) usedBrands rest
            let expTypes :=
              if exported then (name, resolved) :: tailRes.exportedRefTypes
              else tailRes.exportedRefTypes
            pure { tailRes with exportedRefTypes := expTypes }
          else
            match rawTy with
            | .record fs =>
                if hasStrLitField fs then
                  if hasDuplicateNames (fs.map (·.1)) then
                    fail env.fp "E_DUPLICATE_FIELD" "Duplicate field name in record type." sp
                  let vfs ← resolveRawRefVariantFields env.fp env.refTypeEnv env.refVarEnv env.predScope
                    env.invalidPredInfo env.pass1TypeNames sp fs
                  let env' := { env with refVarEnv := (name, vfs) :: env.refVarEnv }
                  let tailRes ← elabDecls env' ctx lc contractScope fnScope pendingCompanions usedBrands rest
                  let expVars :=
                    if exported then (name, vfs) :: tailRes.exportedRefVars
                    else tailRes.exportedRefVars
                  pure { tailRes with exportedRefVars := expVars }
                else
                  let resolved ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
                    env.invalidPredInfo env.pass1TypeNames sp (.record fs)
                  let env' := { env with refTypeEnv := (name, resolved) :: env.refTypeEnv }
                  let tailRes ← elabDecls env' ctx lc contractScope fnScope pendingCompanions usedBrands rest
                  let expTypes :=
                    if exported then (name, resolved) :: tailRes.exportedRefTypes
                    else tailRes.exportedRefTypes
                  pure { tailRes with exportedRefTypes := expTypes }
            | _ =>
                let resolved ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
                  env.invalidPredInfo env.pass1TypeNames sp rawTy
                let env' := { env with refTypeEnv := (name, resolved) :: env.refTypeEnv }
                let tailRes ← elabDecls env' ctx lc contractScope fnScope pendingCompanions usedBrands rest
                let expTypes :=
                  if exported then (name, resolved) :: tailRes.exportedRefTypes
                  else tailRes.exportedRefTypes
                pure { tailRes with exportedRefTypes := expTypes }
      | .valDecl exported name rawTy init sp => do
          checkFreshBind env ctx name sp
          let dRef ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
            env.invalidPredInfo env.pass1TypeNames sp rawTy
          if !dRef.erased.base.isImmutablePrimitive then
            fail env.fp "E_MUTABLE_TOP_LEVEL"
              s!"Top-level const '{name}' cannot have mutable object type '{dRef.erased.pretty}'; use a 0-arg function instead." sp
          let valOctx : OblCtx (projectPol brands) env.modName impTys Γ := {
            fnName := name, paramNames := [], paramTys := [], paramRefs := .nil,
            lc := lc, contractScope := contractScope, emitCalls := true
          }
          let (rhs, initObs) ← checkExpr (extra := []) env valOctx .nil ctx dRef init
          let used' := markUsedBrands env.tagScope pendingCompanions usedBrands dRef.erased.base
            (fun b => exprWrapsBrand b init)
          let lc' : LetChain (projectPol brands) env.modName impTys (dRef.erased.toRTy :: Γ) := .bind lc rhs
          let tailRes ← elabDecls env (.cons name (.val dRef) ctx) lc' contractScope fnScope
            pendingCompanions used' rest
          if exported then
            pure {
              exports          := (name, .val dRef.erased) :: tailRes.exports
              body             := termLetIn rhs (.pair (.var .here) tailRes.body)
              exportContracts  := tailRes.exportContracts
              localObls        := tailRes.localObls
              callObls         := initObs ++ tailRes.callObls
              exportedRefTypes := tailRes.exportedRefTypes
              exportedRefVars  := tailRes.exportedRefVars
              exportedPreds    := tailRes.exportedPreds
              exportedValRefs  := (name, dRef) :: tailRes.exportedValRefs
              hSound           := fun resolveEnv depEnv hAll target sig ec hMem f hProj => by
                dsimp only [projectExportSem, termLetIn, denote, lookup] at hProj
                split at hProj
                · cases hProj
                · exact tailRes.hSound resolveEnv depEnv hAll target sig ec hMem f hProj
            }
          else
            pure {
              exports          := tailRes.exports
              body             := termLetIn rhs tailRes.body
              exportContracts  := tailRes.exportContracts
              localObls        := tailRes.localObls
              callObls         := initObs ++ tailRes.callObls
              exportedRefTypes := tailRes.exportedRefTypes
              exportedRefVars  := tailRes.exportedRefVars
              exportedPreds    := tailRes.exportedPreds
              exportedValRefs  := tailRes.exportedValRefs
              hSound           := tailRes.hSound
            }
      | .fnDecl exported isBoundary name rawParams rawRet body sp fnRef? rhsRetTy? => do
          checkFreshBind env ctx name sp
          let psRef ← resolveRefParams env isBoundary sp rawParams
          let retRefData ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
            env.invalidPredInfo env.pass1TypeNames sp rawRet
          if let some rawRhsRet := rhsRetTy? then
            let rhsRetRef ← resolveRawRefType env.fp env.refTypeEnv env.refVarEnv env.predScope
              env.invalidPredInfo env.pass1TypeNames sp rawRhsRet
            if hEq : rhsRetRef.erased = retRefData.erased then
              let rhsOnLhs : RefOf (projectPol brands) retRefData.erased := hEq ▸ rhsRetRef.ref
              if !(retRefData.ref.coversRefs rhsOnLhs && rhsOnLhs.coversRefs retRefData.ref) then
                fail env.fp "E_TYPE_MISMATCH"
                  s!"Arrow return refinement on '{name}' does not match function type." sp
            else
              fail env.fp "E_TYPE_MISMATCH"
                s!"Arrow return type '{rhsRetRef.erased.pretty}' on '{name}' does not match expected '{retRefData.erased.pretty}'." sp
          let paramTys := psRef.map (fun p => p.2.erased)
          let paramRefs : RefParams (projectPol brands) paramTys := refListToRefParams psRef
          let sig : FnSig := ⟨paramTys, retRefData.erased, isBoundary⟩
          let paramNames := psRef.map (·.1)
          let fnCtx ← pushRefParamsForward env ctx sp psRef
          let fnOctx : OblCtx (projectPol brands) env.modName impTys Γ := {
            fnName := name, paramNames := paramNames, paramTys := sig.params, paramRefs := paramRefs,
            lc := lc, contractScope := contractScope, emitCalls := true
          }
          let (reqClosed, ensClosed) ← match fnRef? with
            | none => pure (.litBool true, .litBool true)
            | some (ensName, reqName?) => do
                let reqC ← match reqName? with
                  | none => pure (.litBool true)
                  | some reqName =>
                      if isBoundary then
                        fail env.fp "E_BOUNDARY_REQUIRES"
                          s!"boundary(...) function '{name}' cannot have a static _Req precondition ('{reqName}'); validate inputs with Shape.refined(...) instead." sp
                      else
                        resolveReqPred env ctx lc fnScope name sig paramRefs reqName sp
                let ensC ← resolveEnsPred env ctx lc fnScope name sig paramRefs retRefData.ref ensName sp
                pure (reqC, ensC)
          let initPf : PathFrame tsPrimSig (projectPol brands) env.modName
              (sig.params.map DataTy.toRTy ++ impTys) (sig.params.map DataTy.toRTy ++ impTys) :=
            if reqClosed.isLitTrue then .nil else .assumeTrue reqClosed .nil
          let (fnBodyRaw, bodyObs) ← checkStmts env fnOctx initPf fnCtx retRefData body sp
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
              let ensObl := ModContractInfo.ensuresOblFor name paramNames ec fnBodyClosed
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
                        exact (lc.denote_closeSmart (sig.params.map DataTy.toRTy) fnBodyRaw γ depEnv).symm)).mp hHolds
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
          let env' := { env with predScope := nextPredScope, invalidPredInfo := nextInvalidPred }
          let used' := markUsedBrands env.tagScope pendingCompanions usedBrands sig.ret.base
            (fun b => stmtsWrapsBrand b body)
          let lc' : LetChain (projectPol brands) env.modName impTys (sig.toRTy :: Γ) := .bind lc fnT
          let tailRes ← elabDecls env' (.cons name (.fn sig paramRefs retRefData.ref) ctx) lc'
            pack.nextScope ((name, fnEntry) :: fnScope) pendingCompanions used' rest
          if exported then
            if hDup : (tailRes.exportContracts.map (·.1)).contains name = true then
              fail env.fp "E_SHADOWING" s!"Duplicate exported declaration '{name}'." sp
            else
              have hNotDup : (tailRes.exportContracts.map (·.1)).contains name = false :=
                Bool.eq_false_iff.mpr hDup
              let newContracts := match pack.ec? with
                | some ec => (name, ⟨sig, ec⟩) :: tailRes.exportContracts
                | none    => tailRes.exportContracts
              pure {
                exports          := (name, .fn sig) :: tailRes.exports
                body             := termLetIn fnT (.pair (.var .here) tailRes.body)
                exportContracts  := newContracts
                localObls        := pack.localObls ++ tailRes.localObls
                callObls         := pack.callObls ++ tailRes.callObls
                exportedRefTypes := tailRes.exportedRefTypes
                exportedRefVars  := tailRes.exportedRefVars
                exportedPreds    := newExpPreds ++ tailRes.exportedPreds
                exportedValRefs  := tailRes.exportedValRefs
                hSound           := fun resolveEnv depEnv hAll target sig' ec' hMem f hProj => by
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
              exports          := tailRes.exports
              body             := termLetIn fnT tailRes.body
              exportContracts  := tailRes.exportContracts
              localObls        := pack.localObls ++ tailRes.localObls
              callObls         := pack.callObls ++ tailRes.callObls
              exportedRefTypes := tailRes.exportedRefTypes
              exportedRefVars  := tailRes.exportedRefVars
              exportedPreds    := tailRes.exportedPreds
              exportedValRefs  := tailRes.exportedValRefs
              hSound           := fun resolveEnv depEnv hAll target sig' ec' hMem f hProj =>
                tailRes.hSound resolveEnv depEnv
                  (fun mobl hm => hAll mobl (List.mem_append_right _ hm))
                  target sig' ec' hMem f hProj
            }

private structure Pass2ModInfo (pol : BoundaryPolicy) where
  modIdx           : Nat
  cm               : CheckedMod pol
  exportedRefTypes : List (String × RefDataTy pol)
  exportedRefVars  : List (String × List (String × RefVariantFieldTy pol))
  exportedPreds    : List (String × Σ c : DataTy, PredRef pol c.toRTy)
  exportedValRefs  : List (String × RefDataTy pol)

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
        fail fp "E_CONTRACT_SIG_MISMATCH"
          s!"Imported contract signature mismatch for '{dep.cm.surface.modName}.{importedName}': expected '{sig.pretty}', got '{depSig.pretty}'." sp

private def bindImports {brands : List BrandMeta} {impTys Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands)
    (depInfos : List (Pass2ModInfo (projectPol brands)))
    (ctx : Ctx (projectPol brands) Γ)
    (lc : LetChain (projectPol brands) env.modName impTys Γ)
    (contractScope : List (String × ContractInScope (projectPol brands)))
    (fnScope : List (String × FnScopeEntry (projectPol brands) env.modName impTys))
    (remDecls : List RawDecl) :
    List (Mod × String × String × Span) →
    ElabM (DeclsElabRes (projectPol brands) env.modName impTys Γ lc)
  | [] => elabDecls env ctx lc contractScope fnScope [] [] remDecls
  | (depMod, imported, localName, sp) :: rest =>
      match ctx.lookup s!"<mod:{depMod}>" with
      | some ⟨.modRec depExps, mem⟩ =>
          match projectExport imported depExps (.var mem) with
          | some ⟨sig, rhs⟩ => do
              checkFreshBind env ctx localName sp
              let depInfo ← match depInfos.find? (fun d => d.cm.surface.modName == depMod) with
                | some d => pure d
                | none => fail env.fp "E_UNKNOWN_MOD" s!"Missing dependency metadata for '{depMod}'." sp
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
                    contractScope fnScope remDecls rest
                  pure {
                    exports          := tailRes.exports
                    body             := termLetIn rhs tailRes.body
                    exportContracts  := tailRes.exportContracts
                    localObls        := tailRes.localObls
                    callObls         := tailRes.callObls
                    exportedRefTypes := tailRes.exportedRefTypes
                    exportedRefVars  := tailRes.exportedRefVars
                    exportedPreds    := tailRes.exportedPreds
                    exportedValRefs  := tailRes.exportedValRefs
                    hSound           := tailRes.hSound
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
                    lc' nextScope ((localName, fnEntry) :: fnScope) remDecls rest
                  pure {
                    exports          := tailRes.exports
                    body             := termLetIn rhs tailRes.body
                    exportContracts  := tailRes.exportContracts
                    localObls        := tailRes.localObls
                    callObls         := tailRes.callObls
                    exportedRefTypes := tailRes.exportedRefTypes
                    exportedRefVars  := tailRes.exportedRefVars
                    exportedPreds    := tailRes.exportedPreds
                    exportedValRefs  := tailRes.exportedValRefs
                    hSound           := tailRes.hSound
                  }
          | none =>
              if env.isBoundDecl localName then
                bindImports env depInfos ctx lc contractScope fnScope remDecls rest
              else
                fail env.fp "E_UNKNOWN_IMPORT"
                  s!"Module '{depMod}' does not export value '{imported}' (types require 'import type')." sp
      | _ => fail env.fp "E_UNKNOWN_MOD" s!"Missing dependency record for '{depMod}'." sp

private def buildDepCtx {pol : BoundaryPolicy} :
    (deps : List (Pass2ModInfo pol)) →
    Ctx pol (deps.map (fun d => exportsToRTy d.cm.surface.exports))
  | [] => .nil
  | d :: rest => .cons s!"<mod:{d.cm.surface.modName}>" (.modRec d.cm.surface.exports) (buildDepCtx rest)

private def pinRefVariantList {pol : BoundaryPolicy} (modIdx : Nat) :
    List (String × RefVariantFieldTy pol) → List (String × RefVariantFieldTy pol)
  | [] => []
  | (k, .strLit s) :: rest => (k, .strLit s) :: pinRefVariantList modIdx rest
  | (k, .data τ) :: rest => (k, .data (τ.pinSelf modIdx)) :: pinRefVariantList modIdx rest

private def variantListHasRefs {pol : BoundaryPolicy} :
    List (String × RefVariantFieldTy pol) → Bool
  | [] => false
  | (_, .strLit _) :: rest => variantListHasRefs rest
  | (_, .data τ) :: rest => τ.hasRefs || variantListHasRefs rest

private def variantListPredMods {pol : BoundaryPolicy} :
    List (String × RefVariantFieldTy pol) → List Mod
  | [] => []
  | (_, .strLit _) :: rest => variantListPredMods rest
  | (_, .data τ) :: rest => τ.predMods ++ variantListPredMods rest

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
    | none      => fail pm.file.filePath "E_UNKNOWN_MOD" s!"Dependency '{depMod}' not elaborated."
  -- Populate initial refTypeEnv / refVarEnv / specDepNames from sound-file imports
  let mut initRefTypeEnv : List (String × RefDataTy (projectPol brands)) := []
  let mut initRefVarEnv : List (String × List (String × RefVariantFieldTy (projectPol brands))) := []
  let mut specDepNames : List Mod := []
  for imp in pm.file.imports do
    if imp.kind == "sound-file" then
      let some srcInfo := prev.find? (fun info => info.cm.base.modName == imp.resolvedMod)
        | fail pm.file.filePath "E_UNKNOWN_MOD" s!"Unresolved sound module '{imp.resolvedMod}'." imp.span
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
          else
            fail pm.file.filePath "E_UNKNOWN_TYPE_IMPORT"
              s!"Module '{imp.resolvedMod}' does not export type '{n.imported}'." imp.span
        else
          -- Value-imported Brand/Opaque/Secret also brings its refined companion type into scope
          if let some _ := lookupAssoc pm.tagScope n.localName then
            if let some refTy := lookupAssoc srcInfo.exportedRefTypes n.imported then
              initRefTypeEnv := (n.localName, refTy) :: initRefTypeEnv
              if refTy.hasRefs then
                specDepNames := addSpecDeps pm.file.modName pm.depNames specDepNames refTy.predMods
  let pass1TypeNames := pm.typeEnv.map (·.1) ++ pm.varEnv.map (·.1)
  let env : ElabEnv brands := {
    fp              := pm.file.filePath
    modName         := pm.file.modName
    refTypeEnv      := initRefTypeEnv
    refVarEnv       := initRefVarEnv
    predScope       := []
    invalidPredInfo := []
    pass1TypeNames  := pass1TypeNames
    tagScope        := pm.tagScope
  }
  let depCtx := buildDepCtx depInfos
  let valueImps : List (Mod × String × String × Span) :=
    pm.file.imports.foldl (fun acc imp =>
      if imp.kind == "sound-file" && !imp.typeOnly then
        acc ++ imp.names.map (fun n => (imp.resolvedMod, n.imported, n.localName, imp.span))
      else acc) []
  let res ← bindImports env depInfos depCtx .nil [] [] pm.file.decls valueImps
  let surface : ModSurfaceMeta := {
    modName  := pm.file.modName
    filePath := pm.file.filePath
    exports  := res.exports
    depNames := pm.depNames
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
  }
  pure {
    modIdx           := curModIdx
    cm               := cm
    exportedRefTypes := res.exportedRefTypes.map fun (k, τ) => (k, τ.pinSelf curModIdx)
    exportedRefVars  := res.exportedRefVars.map fun (k, vfs) => (k, pinRefVariantList curModIdx vfs)
    exportedPreds    := res.exportedPreds.map fun (k, ⟨c, pr⟩) => (k, ⟨c, pr.pinSelf curModIdx⟩)
    exportedValRefs  := res.exportedValRefs.map fun (k, τ) => (k, τ.pinSelf curModIdx)
  }

/-! ## 6. Entrypoint `checkProject` -/

def checkProject (req : RawProject) : ElabM VerifiedProject := do
  if req.files.isEmpty then
    fail "<project>" "E_EMPTY_PROJECT" "No '*.sound.ts' files provided."
  if hasDuplicateNames (req.files.map (·.modName)) then
    fail "<project>" "E_DUPLICATE_MOD" "Duplicate sound module name in project."
  let sorted ← match topoSortSoundFiles req.files with
    | .ok fs   => pure fs
    | .error e => fail "<project>" "E_IMPORT_CYCLE" e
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
    fail "<project>" "E_DUPLICATE_BRAND_TAG"
      "Duplicate Brand, Opaque, or Secret tag in project (all tags must be globally unique and disjoint)."
  if hUniq : hasDuplicateNames (allBrands.map (·.tag)) = false then
    -- Pass 2: elaborate every module in topological order
    let mut pass2List : List (Pass2ModInfo (projectPol allBrands)) := []
    for pm in p1Mods do
      let info ← elabModule pass2List.length pass2List pm
      pass2List := pass2List ++ [info]
    match VerifiedProject.assemble allBrands hUniq (pass2List.map (·.cm)) with
    | .ok vp   => pure vp
    | .error e => fail "<project>" "E_LINK_MISMATCH" e
  else
    fail "<project>" "E_DUPLICATE_BRAND_TAG" "Duplicate Brand/Opaque tag declared in project."

end SoundTs
