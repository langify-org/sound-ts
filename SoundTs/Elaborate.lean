import SoundTs.Project

/-!
  SoundTs/Elaborate.lean
  =======================
  Minimal bidirectional elaborator from untrusted `RawProject` (`*.sound.ts` files only) into a
  proof-carrying `VerifiedProject`:
  - Pass 1: Collect unique `BrandMeta`s (carriers derived directly from `RawShape`) & type aliases
            in topological order.
  - Pass 2: Compile every brand predicate as a closed term and prove `NoIntroGates` via upstream
            `AllGates.decidable`.
  - Pass 3: Bidirectional elaboration (`checkExpr` / `synthExpr` / `checkStmts`) using `CTerm`
            smart constructors into `CheckedMod` and a well-linked `ModuleDAG`.

  ZERO `partial def`, ZERO `sorry`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Error Monad & Identifier Hygiene -/

abbrev ElabM (α : Type) := Except (List Diagnostic) α

private def fail {α : Type} (fp code msg : String) (sp : Span := {}) : ElabM α :=
  .error [{ filePath := fp, code := code, message := msg, span := sp }]

private def reservedIdents : List String :=
  ["undefined", "Sealed", "Shape", "boundary"]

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

/-! ## 2. Type & Shape Resolution (Single Source of Truth) -/

mutual
  private def resolveRawType (fp : String) (typeEnv : List (String × DataTy)) (sp : Span) :
      RawType → ElabM DataTy
    | .prim "string"    => pure (.plain .str)
    | .prim "bigint"    => pure (.plain .big)
    | .prim "boolean"   => pure (.plain .bool)
    | .prim "undefined" =>
        fail fp "E_UNDEF_ALONE" "'undefined' is only allowed as 'T | undefined'." sp
    | .prim other =>
        fail fp "E_UNSUPPORTED_TYPE" s!"Unsupported primitive type '{other}' in v0.1." sp
    | .ref name =>
        match lookupAssoc typeEnv name with
        | some d => pure d
        | none   => fail fp "E_UNKNOWN_TYPE" s!"Unknown type reference '{name}'." sp
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          fail fp "E_DUPLICATE_FIELD" "Duplicate field name in record type." sp
        let resolved ← resolveRawTypeFields fp typeEnv sp fs
        pure (.plain (.record (sortFields resolved)))
    | .union [a, b] => do
        match a, b with
        | .prim "undefined", other | other, .prim "undefined" =>
            let d ← resolveRawType fp typeEnv sp other
            if d.opt then
              fail fp "E_NESTED_OPTIONAL" "Nested optional '(T | undefined) | undefined' is not allowed." sp
            else pure (.optional d.base)
        | _, _ =>
            fail fp "E_UNSUPPORTED_UNION" "Only 'T | undefined' unions are supported in v0.1." sp
    | .union _ =>
        fail fp "E_UNSUPPORTED_UNION" "Only 'T | undefined' unions are supported in v0.1." sp
    | .bad reason => fail fp "E_SYNTAX" reason sp

  private def resolveRawTypeFields (fp : String) (typeEnv : List (String × DataTy)) (sp : Span) :
      List (String × RawType) → ElabM (List (String × Bool × BaseTy))
    | [] => pure []
    | (k, t) :: rest => do
        checkValidFieldName fp k sp
        let d ← resolveRawType fp typeEnv sp t
        let rs ← resolveRawTypeFields fp typeEnv sp rest
        pure ((k, (d.opt, d.base)) :: rs)
end

mutual
  private def resolveRawShape (fp : String) (brandScope : List (String × BrandMeta)) (sp : Span) :
      RawShape → ElabM DataTy
    | .prim "string"  => pure (.plain .str)
    | .prim "bigint"  => pure (.plain .big)
    | .prim "boolean" => pure (.plain .bool)
    | .prim other     => fail fp "E_UNSUPPORTED_SHAPE" s!"Unsupported Shape '{other}' in v0.1." sp
    | .opt inner => do
        let d ← resolveRawShape fp brandScope sp inner
        if d.opt then
          fail fp "E_NESTED_OPTIONAL" "Nested 'Shape.opt(Shape.opt(...))' is not allowed." sp
        else pure (.optional d.base)
    | .brand bName =>
        match lookupAssoc brandScope bName with
        | some bm => pure (.plain (.brand bm.tag bm.carrier))
        | none    =>
            fail fp "E_UNKNOWN_BRAND"
              s!"Unknown runtime brand '{bName}' in Shape.brand (type-only imports are not values)." sp
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          fail fp "E_DUPLICATE_FIELD" "Duplicate field name in Shape.record." sp
        let resolved ← resolveRawShapeFields fp brandScope sp fs
        pure (.plain (.record (sortFields resolved)))
    | .bad reason => fail fp "E_SYNTAX" reason sp

  private def resolveRawShapeFields (fp : String) (brandScope : List (String × BrandMeta)) (sp : Span) :
      List (String × RawShape) → ElabM (List (String × Bool × BaseTy))
    | [] => pure []
    | (k, s) :: rest => do
        checkValidFieldName fp k sp
        let d ← resolveRawShape fp brandScope sp s
        let rs ← resolveRawShapeFields fp brandScope sp rest
        pure ((k, (d.opt, d.base)) :: rs)
end

/-! ## 3. Bidirectional Expression & Statement Elaborator -/

private structure ElabEnv (brands : List BrandMeta) (decls : BrandTable (projectPol brands)) where
  fp         : String
  modName    : Mod
  typeEnv    : List (String × DataTy)
  brandScope : List (String × BrandMeta)

private def mkTrySeal {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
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

/-- Strip outer Positive-Seal brands to expose underlying carrier (`canElim` is always `true`). -/
private def unwrapBrands {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (b : BaseTy) → CTerm (ownerOfFromMeta brands) decls m Γ b.toRTy →
    (Σ b' : BaseTy, CTerm (ownerOfFromMeta brands) decls m Γ b'.toRTy)
  | .brand tag inner, t => unwrapBrands inner (CTerm.unwrap tag rfl t)
  | b, t                => ⟨b, t⟩

/-- Coerce `actual` to `expected` by stripping zero or more outer Positive-Seal brands (never introduces). -/
private def coerceBase {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (actual expected : BaseTy) → CTerm (ownerOfFromMeta brands) decls m Γ actual.toRTy →
    Option (CTerm (ownerOfFromMeta brands) decls m Γ expected.toRTy)
  | actual, expected, t =>
      if h : actual = expected then some (h ▸ t)
      else match actual with
        | .brand tag inner => coerceBase inner expected (CTerm.unwrap tag rfl t)
        | _ => none

/-- Coerce `DataTy` allowing Positive-Seal unwrapping and `T → T | undefined` widening. -/
private def coerceData {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)}
    (actual expected : DataTy) (t : CTerm (ownerOfFromMeta brands) decls m Γ actual.toRTy) :
    Option (CTerm (ownerOfFromMeta brands) decls m Γ expected.toRTy) :=
  match actual, expected, t with
  | ⟨false, ab⟩, ⟨false, eb⟩, t => coerceBase ab eb t
  | ⟨false, ab⟩, ⟨true,  eb⟩, t => (coerceBase ab eb t).map CTerm.inl
  | ⟨true,  ab⟩, ⟨true,  eb⟩, t =>
      if h : ab = eb then some (h ▸ t) else none
  | ⟨true,  _⟩,  ⟨false, _⟩,  _ => none

private def projectField {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} (target : String) :
    (fs : List (String × Bool × BaseTy)) →
    CTerm (ownerOfFromMeta brands) decls m Γ (fieldsToRTy fs) →
    Option (Σ d : DataTy, CTerm (ownerOfFromMeta brands) decls m Γ d.toRTy)
  | [], _ => none
  | (k, opt, b) :: rest, e =>
      if k == target then some ⟨⟨opt, b⟩, CTerm.fst e⟩
      else projectField target rest (CTerm.snd e)

private def extractUndefTest : RawExpr → Option (String × Bool)
  | .bin "===" (.var n _) (.undefLit _) _ | .bin "===" (.undefLit _) (.var n _) _ => some (n, true)
  | .bin "!==" (.var n _) (.undefLit _) _ | .bin "!==" (.undefLit _) (.var n _) _ => some (n, false)
  | _ => none

private structure UndefNarrow (Γ : List (RTy tsPrimSig)) where
  name      : String
  base      : BaseTy
  isEqUndef : Bool
  mem       : Mem (DataTy.optional base).toRTy Γ

private def findUndefNarrow {Γ : List (RTy tsPrimSig)} (ctx : Ctx Γ) (cond : RawExpr) :
    Option (UndefNarrow Γ) := do
  let (vName, isEqUndef) ← extractUndefTest cond
  match ctx.lookup vName with
  | some ⟨.val ⟨true, base⟩, mem⟩ => some ⟨vName, base, isEqUndef, mem⟩
  | _ => none

private theorem rawExpr_sizeOf_pos (r : RawExpr) : 0 < sizeOf r := by
  cases r <;> simp <;> omega

private def checkValidRawFields (fp : String) (fs : List (String × RawExpr)) (sp : Span) :
    ElabM { sorted : List (String × RawExpr) // sizeOf sorted = sizeOf fs } := do
  if hasDuplicateNames (fs.map (·.1)) then
    fail fp "E_DUPLICATE_FIELD" "Duplicate property name in object literal." sp
  for (k, _) in fs do
    checkValidFieldName fp k sp
  pure ⟨sortFields fs, sizeOf_sortFields fs⟩

mutual
  private def synthExpr {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
      {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ) :
      (raw : RawExpr) → ElabM (Σ d : DataTy, CTerm (ownerOfFromMeta brands) decls env.modName Γ d.toRTy)
    | .strLit s _   => pure ⟨.plain .str,  CTerm.lit (.str s)⟩
    | .bigLit n _   => pure ⟨.plain .big,  CTerm.lit (.big n)⟩
    | .boolLit b _  => pure ⟨.plain .bool, CTerm.litBool b⟩
    | .undefLit sp  =>
        fail env.fp "E_UNDEF_NEEDS_TYPE" "'undefined' requires an expected 'T | undefined' type." sp
    | .var name sp  =>
        match ctx.lookup name with
        | some ⟨.val d, mem⟩ => pure ⟨d, CTerm.var mem⟩
        | some ⟨.fn _, _⟩ =>
            fail env.fp "E_FIRST_ORDER" s!"Function '{name}' is first-order and cannot be used as a value." sp
        | _ => fail env.fp "E_UNKNOWN_VAR" s!"Unknown identifier '{name}'." sp
    | .un "!" a _ => do
        let t ← checkExpr env ctx (.plain .bool) a
        pure ⟨.plain .bool, CTerm.ite t (CTerm.litBool false) (CTerm.litBool true)⟩
    | .un "-" a _ => do
        let t ← checkExpr env ctx (.plain .big) a
        pure ⟨.plain .big, CTerm.prim1 .bigNeg t⟩
    | .un op _ sp => fail env.fp "E_UNSUPPORTED_OP" s!"Unsupported unary operator '{op}'." sp
    | .bin "&&" l r _ => do
        let lt ← checkExpr env ctx (.plain .bool) l
        let rt ← checkExpr env ctx (.plain .bool) r
        pure ⟨.plain .bool, CTerm.ite lt rt (CTerm.litBool false)⟩
    | .bin "||" l r _ => do
        let lt ← checkExpr env ctx (.plain .bool) l
        let rt ← checkExpr env ctx (.plain .bool) r
        pure ⟨.plain .bool, CTerm.ite lt (CTerm.litBool true) rt⟩
    | .bin "+" l r sp => do
        let ⟨dl, lt⟩ ← synthExpr env ctx l
        match dl, lt with
        | ⟨true, _⟩, _ => fail env.fp "E_TYPE_MISMATCH" "Cannot apply '+' to optional value." sp
        | ⟨false, b⟩, lt =>
            match unwrapBrands b lt with
            | ⟨.str, ls⟩ =>
                let rs ← checkExpr env ctx (.plain .str) r
                pure ⟨.plain .str, CTerm.prim2 .strConcat ls rs⟩
            | ⟨.big, lb⟩ =>
                let rb ← checkExpr env ctx (.plain .big) r
                pure ⟨.plain .big, CTerm.prim2 .bigAdd lb rb⟩
            | ⟨other, _⟩ =>
                fail env.fp "E_TYPE_MISMATCH" s!"Operator '+' requires string or bigint, got '{other.pretty}'." sp
    | .bin "-" l r _ => do
        let lt ← checkExpr env ctx (.plain .big) l
        let rt ← checkExpr env ctx (.plain .big) r
        pure ⟨.plain .big, CTerm.prim2 .bigSub lt rt⟩
    | .bin "*" l r _ => do
        let lt ← checkExpr env ctx (.plain .big) l
        let rt ← checkExpr env ctx (.plain .big) r
        pure ⟨.plain .big, CTerm.prim2 .bigMul lt rt⟩
    | .bin "<" l r _ => do
        let lt ← checkExpr env ctx (.plain .big) l
        let rt ← checkExpr env ctx (.plain .big) r
        pure ⟨.plain .bool, CTerm.pred2 .bigLt lt rt⟩
    | .bin "<=" l r _ => do
        let lt ← checkExpr env ctx (.plain .big) l
        let rt ← checkExpr env ctx (.plain .big) r
        pure ⟨.plain .bool, CTerm.pred2 .bigLe lt rt⟩
    | .bin ">" l r _ => do
        let lt ← checkExpr env ctx (.plain .big) l
        let rt ← checkExpr env ctx (.plain .big) r
        pure ⟨.plain .bool, CTerm.pred2 .bigLt rt lt⟩
    | .bin ">=" l r _ => do
        let lt ← checkExpr env ctx (.plain .big) l
        let rt ← checkExpr env ctx (.plain .big) r
        pure ⟨.plain .bool, CTerm.pred2 .bigLe rt lt⟩
    | .bin "===" (.undefLit _) e sp | .bin "===" e (.undefLit _) sp => do
        let ⟨d, t⟩ ← synthExpr env ctx e
        match d, t with
        | ⟨true, _⟩, t =>
            pure ⟨.plain .bool, CTerm.caseSum t (CTerm.litBool false) (CTerm.litBool true)⟩
        | ⟨false, b⟩, _ =>
            fail env.fp "E_TYPE_MISMATCH" s!"Cannot compare non-optional '{b.pretty}' to undefined." sp
    | .bin "!==" (.undefLit _) e sp | .bin "!==" e (.undefLit _) sp => do
        let ⟨d, t⟩ ← synthExpr env ctx e
        match d, t with
        | ⟨true, _⟩, t =>
            pure ⟨.plain .bool, CTerm.caseSum t (CTerm.litBool true) (CTerm.litBool false)⟩
        | ⟨false, b⟩, _ =>
            fail env.fp "E_TYPE_MISMATCH" s!"Cannot compare non-optional '{b.pretty}' to undefined." sp
    | .bin "===" l r sp => synthEq env ctx l r false sp
    | .bin "!==" l r sp => synthEq env ctx l r true sp
    | .bin op _ _ sp => fail env.fp "E_UNSUPPORTED_OP" s!"Unsupported binary operator '{op}'." sp
    | .obj fs sp => do
        let ⟨sorted, hSz⟩ ← checkValidRawFields env.fp fs sp
        have : sizeOf sorted < 1 + sizeOf fs + sizeOf sp := by rw [hSz]; omega
        let ⟨fields, t⟩ ← synthRecordFields env ctx sorted
        pure ⟨.plain (.record fields), t⟩
    | .prop target field sp => do
        let ⟨d, t⟩ ← synthExpr env ctx target
        match d, t with
        | ⟨true, b⟩, _ =>
            fail env.fp "E_NULLABLE_DEREF"
              s!"Cannot read property '.{field}' on optional '{b.pretty} | undefined' before narrowing." sp
        | ⟨false, b⟩, t =>
            match unwrapBrands b t with
            | ⟨.record fs, rt⟩ =>
                match projectField field fs rt with
                | some hit => pure hit
                | none => fail env.fp "E_UNKNOWN_FIELD" s!"Record has no field '.{field}'." sp
            | ⟨other, _⟩ =>
                fail env.fp "E_NOT_RECORD" s!"Cannot read property '.{field}' on '{other.pretty}'." sp
    | .ite _ _ _ sp =>
        fail env.fp "E_ITE_NEEDS_TYPE"
          "Ternary expression requires an expected type (return, typed const, argument, or typed field)." sp
    | .call fnName args sp =>
        match ctx.lookup fnName with
        | some ⟨.fn sig, mem⟩ => do
            let res ← applyFnArgs env ctx sig.ret sig.params (CTerm.var mem) args sp
            pure ⟨sig.ret, res⟩
        | some ⟨.val d, _⟩ =>
            fail env.fp "E_NOT_CALLABLE" s!"Value '{fnName}' of type '{d.pretty}' is not callable." sp
        | _ => fail env.fp "E_UNKNOWN_FN" s!"Unknown function '{fnName}'." sp
    | .trySeal bName arg sp =>
        match lookupAssoc env.brandScope bName with
        | none => fail env.fp "E_UNKNOWN_BRAND" s!"Unknown runtime brand '{bName}'." sp
        | some bm =>
            if hIntro : (projectPol brands).canIntro bm.tag env.modName = true then
              match hFind : decls.find? (fun b => b.info.tag == bm.tag) with
              | none =>
                  fail env.fp "E_GATE_IN_PRED"
                    s!"Cannot invoke '{bName}.trySeal' inside a brand predicate." sp
              | some cb =>
                  if hMod : cb.info.owner = env.modName then
                    if hCar : cb.info.carrier.toRTy = bm.carrier.toRTy then do
                      let argT ← checkExpr env ctx (.plain bm.carrier) arg
                      pure ⟨.optional (.brand bm.tag bm.carrier),
                            mkTrySeal bm.tag hIntro cb hFind hMod hCar argT⟩
                    else fail env.fp "E_BRAND_MISMATCH" s!"Carrier mismatch for brand '{bm.tag}'." sp
                  else fail env.fp "E_UNAUTHORIZED_SEAL" s!"Only owner '{bm.owner}' may call '{bName}.trySeal'." sp
            else
              fail env.fp "E_UNAUTHORIZED_SEAL"
                s!"Module '{env.modName}' does not own brand '{bm.tag}' (owner: '{bm.owner}')." sp
    | .seal bName arg sp =>
        match lookupAssoc env.brandScope bName with
        | none => fail env.fp "E_UNKNOWN_BRAND" s!"Unknown runtime brand '{bName}'." sp
        | some bm =>
            if hIntro : (projectPol brands).canIntro bm.tag env.modName = true then do
              let argT ← checkExpr env ctx (.plain bm.carrier) arg
              pure ⟨.plain (.brand bm.tag bm.carrier), CTerm.wrap bm.tag hIntro argT⟩
            else
              fail env.fp "E_UNAUTHORIZED_SEAL"
                s!"Module '{env.modName}' does not own brand '{bm.tag}' (owner: '{bm.owner}')." sp
    | .bad reason sp => fail env.fp "E_SYNTAX" reason sp
  termination_by raw => (sizeOf raw, 0)

  private def synthEq {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
      {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ)
      (l r : RawExpr) (negate : Bool) (sp : Span) :
      ElabM (Σ d : DataTy, CTerm (ownerOfFromMeta brands) decls env.modName Γ d.toRTy) := do
    have := rawExpr_sizeOf_pos l
    have := rawExpr_sizeOf_pos r
    let ⟨dl, lt⟩ ← synthExpr env ctx l
    match dl, lt with
    | ⟨true, _⟩, _ =>
        fail env.fp "E_TYPE_MISMATCH" "Cannot use '===' / '!==' on optional values except against undefined." sp
    | ⟨false, b⟩, lt =>
        let eqTerm ← match unwrapBrands b lt with
          | ⟨.str, ls⟩ => do
              let rs ← checkExpr env ctx (.plain .str) r
              pure (CTerm.pred2 .strEq ls rs)
          | ⟨.big, lb⟩ => do
              let rb ← checkExpr env ctx (.plain .big) r
              pure (CTerm.pred2 .bigEq lb rb)
          | ⟨.bool, lb⟩ => do
              let rb ← checkExpr env ctx (.plain .bool) r
              pure (CTerm.ite lb rb (CTerm.ite rb (CTerm.litBool false) (CTerm.litBool true)))
          | ⟨other, _⟩ =>
              fail env.fp "E_TYPE_MISMATCH" s!"Equality only supported on string, bigint, boolean; got '{other.pretty}'." sp
        let res := if negate then CTerm.ite eqTerm (CTerm.litBool false) (CTerm.litBool true) else eqTerm
        pure ⟨.plain .bool, res⟩
  termination_by (sizeOf l + sizeOf r, 1)

  private def checkIte {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
      {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ)
      (expected : DataTy) (c t e : RawExpr) :
      ElabM (CTerm (ownerOfFromMeta brands) decls env.modName Γ expected.toRTy) := do
    have := rawExpr_sizeOf_pos c
    have := rawExpr_sizeOf_pos t
    have := rawExpr_sizeOf_pos e
    match findUndefNarrow ctx c with
    | some ⟨vName, base, isEqUndef, mem⟩ =>
        if isEqUndef then
          pure (CTerm.caseSum (CTerm.var mem)
            (← checkExpr env (.cons vName (.val (.plain base)) ctx) expected e)
            (← checkExpr env (.cons "<undef>" (.val (.plain .bool)) ctx) expected t))
        else
          pure (CTerm.caseSum (CTerm.var mem)
            (← checkExpr env (.cons vName (.val (.plain base)) ctx) expected t)
            (← checkExpr env (.cons "<undef>" (.val (.plain .bool)) ctx) expected e))
    | none =>
        pure (CTerm.ite (← checkExpr env ctx (.plain .bool) c)
          (← checkExpr env ctx expected t) (← checkExpr env ctx expected e))
  termination_by (sizeOf c + sizeOf t + sizeOf e, 2)

  private def synthRecordFields {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
      {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ) :
      (rawFs : List (String × RawExpr)) →
      ElabM (Σ fs : List (String × Bool × BaseTy),
        CTerm (ownerOfFromMeta brands) decls env.modName Γ (fieldsToRTy fs))
    | [] => pure ⟨[], CTerm.lit .unit⟩
    | (k, rawE) :: rest => do
        let ⟨d, t⟩ ← synthExpr env ctx rawE
        let ⟨fs', t'⟩ ← synthRecordFields env ctx rest
        pure ⟨(k, d.opt, d.base) :: fs', CTerm.pair t t'⟩
  termination_by rawFs => (sizeOf rawFs, 0)

  private def checkExpr {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
      {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ)
      (expected : DataTy) (raw : RawExpr) :
      ElabM (CTerm (ownerOfFromMeta brands) decls env.modName Γ expected.toRTy) :=
    match expected, raw with
    | ⟨true, _⟩, .undefLit _ =>
        pure (CTerm.inr (CTerm.litBool false))
    | ⟨opt, .record expFs⟩, .obj rawFs sp => do
        let ⟨sorted, hSz⟩ ← checkValidRawFields env.fp rawFs sp
        if sorted.map (·.1) != expFs.map (·.1) then
          fail env.fp "E_FIELD_MISMATCH"
            s!"Object literal keys [{String.intercalate ", " (sorted.map (·.1))}] do not match expected [{String.intercalate ", " (expFs.map (·.1))}]." sp
        else
          have : sizeOf sorted < 1 + sizeOf rawFs + sizeOf sp := by rw [hSz]; omega
          let inner ← checkRecordFields env ctx expFs sorted sp
          let wrapOpt : (o : Bool) → CTerm (ownerOfFromMeta brands) decls env.modName Γ (fieldsToRTy expFs) →
              CTerm (ownerOfFromMeta brands) decls env.modName Γ (optRTy o (fieldsToRTy expFs))
            | false, t => t
            | true,  t => CTerm.inl t
          pure (wrapOpt opt inner)
    | expected, .ite c t e _ => checkIte env ctx expected c t e
    | expected, raw => do
        let ⟨actual, t⟩ ← synthExpr env ctx raw
        match coerceData actual expected t with
        | some coerced => pure coerced
        | none =>
            fail env.fp "E_TYPE_MISMATCH"
              s!"Expected '{expected.pretty}', got '{actual.pretty}'." (rawSpan raw)
  termination_by (sizeOf raw, 1)

  private def rawSpan : RawExpr → Span
    | .strLit _ sp | .bigLit _ sp | .boolLit _ sp | .undefLit sp | .var _ sp
    | .bin _ _ _ sp | .un _ _ sp | .obj _ sp | .prop _ _ sp | .ite _ _ _ sp
    | .call _ _ sp | .trySeal _ _ sp | .seal _ _ sp | .bad _ sp => sp

  private def checkRecordFields {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
      {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ) :
      (expFs : List (String × Bool × BaseTy)) → (rawFs : List (String × RawExpr)) → Span →
      ElabM (CTerm (ownerOfFromMeta brands) decls env.modName Γ (fieldsToRTy expFs))
    | [], [], _ => pure (CTerm.lit .unit)
    | (_, opt, b) :: restE, (_, rawE) :: restR, sp => do
        let v ← checkExpr env ctx ⟨opt, b⟩ rawE
        let r ← checkRecordFields env ctx restE restR sp
        pure (CTerm.pair v r)
    | _, _, sp => fail env.fp "E_FIELD_MISMATCH" "Record field count mismatch." sp
  termination_by _ rawFs _ => (sizeOf rawFs, 0)

  private def applyFnArgs {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
      {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ) (ret : DataTy) :
      (ps : List DataTy) →
      CTerm (ownerOfFromMeta brands) decls env.modName Γ (paramsToRTy ps ret.toRTy) →
      (args : List RawExpr) → Span →
      ElabM (CTerm (ownerOfFromMeta brands) decls env.modName Γ ret.toRTy)
    | [], fnT, [], _ => pure (CTerm.app fnT (CTerm.lit .unit))
    | [p], fnT, [a], _ => do
        let aT ← checkExpr env ctx p a
        pure (CTerm.app fnT aT)
    | p :: p2 :: ps, fnT, a :: a2 :: rest, sp => do
        let aT ← checkExpr env ctx p a
        applyFnArgs env ctx ret (p2 :: ps) (CTerm.app fnT aT) (a2 :: rest) sp
    | ps, _, args, sp =>
        fail env.fp "E_ARITY_MISMATCH" s!"Expected {ps.length} argument(s), got {args.length}." sp
  termination_by _ _ args _ => (sizeOf args, 0)
end

private def checkStmts {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ)
    (ret : DataTy) (stmts : List RawStmt) (spFallback : Span) :
    ElabM (CTerm (ownerOfFromMeta brands) decls env.modName Γ ret.toRTy) :=
  match stmts with
  | [] => fail env.fp "E_MISSING_RETURN" "Control path reaches end of block without returning." spFallback
  | [.ret expr _] => checkExpr env ctx ret expr
  | .ret _ sp :: _ :: _ => fail env.fp "E_UNREACHABLE_CODE" "Unreachable statement after 'return'." sp
  | .constDecl name ty? init sp :: rest => do
      checkValidIdent env.fp name sp
      if ctx.contains name || (lookupAssoc env.brandScope name).isSome then
        fail env.fp "E_SHADOWING" s!"Variable '{name}' shadows an existing binding or brand in scope." sp
      else
        match ty? with
        | some rawTy =>
            let d ← resolveRawType env.fp env.typeEnv sp rawTy
            let rhs ← checkExpr env ctx d init
            let body ← checkStmts env (.cons name (.val d) ctx) ret rest sp
            pure (CTerm.letIn rhs body)
        | none =>
            let ⟨d, rhs⟩ ← synthExpr env ctx init
            let body ← checkStmts env (.cons name (.val d) ctx) ret rest sp
            pure (CTerm.letIn rhs body)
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
        match findUndefNarrow ctx cond with
        | some ⟨vName, base, isEqUndef, mem⟩ =>
            if isEqUndef then
              pure (CTerm.caseSum (CTerm.var mem)
                (← checkStmts env (.cons vName (.val (.plain base)) ctx) ret elsStmts sp)
                (← checkStmts env (.cons "<undef>" (.val (.plain .bool)) ctx) ret thn sp))
            else
              pure (CTerm.caseSum (CTerm.var mem)
                (← checkStmts env (.cons vName (.val (.plain base)) ctx) ret thn sp)
                (← checkStmts env (.cons "<undef>" (.val (.plain .bool)) ctx) ret elsStmts sp))
        | none =>
            pure (CTerm.ite (← checkExpr env ctx (.plain .bool) cond)
              (← checkStmts env ctx ret thn sp) (← checkStmts env ctx ret elsStmts sp))
  | .bad reason sp :: _ => fail env.fp "E_SYNTAX" reason sp
termination_by sizeOf stmts

private def checkFnBody {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ)
    (ret : DataTy) (body : List RawStmt) (sp : Span) :
    (ps : List (String × DataTy)) →
    ElabM (CTerm (ownerOfFromMeta brands) decls env.modName Γ (paramsToRTy (ps.map (·.2)) ret.toRTy))
  | [] => do
      let bT ← checkStmts env (.cons "<unit>" (.val (.plain (.record []))) ctx) ret body sp
      pure (CTerm.lam bT)
  | [(pName, pTy)] => do
      checkValidIdent env.fp pName sp
      if ctx.contains pName || (lookupAssoc env.brandScope pName).isSome then
        fail env.fp "E_SHADOWING" s!"Parameter '{pName}' shadows an existing binding or brand in scope." sp
      else
        let bT ← checkStmts env (.cons pName (.val pTy) ctx) ret body sp
        pure (CTerm.lam bT)
  | (pName, pTy) :: p2 :: ps => do
      checkValidIdent env.fp pName sp
      if ctx.contains pName || (lookupAssoc env.brandScope pName).isSome then
        fail env.fp "E_SHADOWING" s!"Parameter '{pName}' shadows an existing binding or brand in scope." sp
      else
        let restT ← checkFnBody env (.cons pName (.val pTy) ctx) ret body sp (p2 :: ps)
        pure (CTerm.lam restT)

/-! ## 4. Three-Pass Project Elaboration & `VerifiedProject` -/

private structure Pass1Brand where
  info       : BrandMeta
  fp         : String
  typeEnv    : List (String × DataTy)
  brandScope : List (String × BrandMeta)
  paramName  : String
  paramTy?   : Option RawType
  predBody   : List RawStmt

private structure Pass1Mod where
  file            : RawFile
  depNames        : List Mod
  typeEnv         : List (String × DataTy)
  brandScope      : List (String × BrandMeta)
  exportedTypes   : List (String × DataTy)
  exportedBrands  : List (String × BrandMeta)

private def allowedSoundTsImports : List String :=
  ["Sealed", "Shape", "boundary", "Infer", "InferShape", "SealedValue"]

private def pass1File (prevMods : List Pass1Mod) (f : RawFile) :
    ElabM (Pass1Mod × List Pass1Brand) := do
  let mut typeEnv : List (String × DataTy) := []
  let mut brandScope : List (String × BrandMeta) := []
  let mut depNames : List Mod := []
  for imp in f.imports do
    if imp.isNamespace then
      fail f.filePath "E_NAMESPACE_IMPORT" "Namespace imports (`import * as ...`) are not allowed." imp.span
    match imp.kind with
    | "sound-ts" =>
        for n in imp.names do
          if !allowedSoundTsImports.contains n.imported then
            fail f.filePath "E_UNKNOWN_RUNTIME_IMPORT"
              s!"Unknown import '{n.imported}' from 'sound-ts'." imp.span
          if n.imported != n.localName then
            fail f.filePath "E_NO_RUNTIME_ALIAS"
              s!"Aliasing 'sound-ts' import '{n.imported} as {n.localName}' is not allowed." imp.span
    | "sound-file" =>
        if !imp.typeOnly && !depNames.contains imp.resolvedMod then
          depNames := depNames ++ [imp.resolvedMod]
        match prevMods.find? (fun pm => pm.file.modName == imp.resolvedMod) with
        | none =>
            fail f.filePath "E_UNKNOWN_MOD" s!"Unresolved sound module '{imp.resolvedMod}'." imp.span
        | some pm =>
            for n in imp.names do
              checkValidIdent f.filePath n.localName imp.span
              if let some ty := lookupAssoc pm.exportedTypes n.imported then
                typeEnv := (n.localName, ty) :: typeEnv
              else if imp.typeOnly then
                fail f.filePath "E_UNKNOWN_TYPE_IMPORT"
                  s!"Module '{imp.resolvedMod}' does not export type '{n.imported}'." imp.span
              if !imp.typeOnly then
                if let some bm := lookupAssoc pm.exportedBrands n.imported then
                  brandScope := (n.localName, bm) :: brandScope
    | _ =>
        fail f.filePath "E_EXTERNAL_IMPORT"
          s!"Cannot import non-sound module '{imp.specifier}' inside '*.sound.ts'." imp.span
  let mut exportedTypes : List (String × DataTy) := []
  let mut exportedBrands : List (String × BrandMeta) := []
  let mut p1Brands : List Pass1Brand := []
  for decl in f.decls do
    match decl with
    | .typeAlias exported name rawTy sp =>
        checkValidIdent f.filePath name sp
        let isCompanion := match rawTy with
          | .ref r => r == name && (lookupAssoc brandScope name).isSome
          | _ => false
        if !isCompanion && (lookupAssoc typeEnv name).isSome then
          fail f.filePath "E_SHADOWING" s!"Duplicate type alias '{name}'." sp
        -- Companion alias `export type Foo = Infer<typeof Foo>` lowers to `.ref name`
        let resolved ← if isCompanion then
          match lookupAssoc brandScope name with
          | some bm => pure (.plain (.brand bm.tag bm.carrier))
          | none    => resolveRawType f.filePath typeEnv sp rawTy
        else resolveRawType f.filePath typeEnv sp rawTy
        typeEnv := (name, resolved) :: typeEnv
        if exported then exportedTypes := (name, resolved) :: exportedTypes
    | .brandDecl exported name tag shape paramName paramTy? predBody sp =>
        checkValidIdent f.filePath name sp
        checkValidIdent f.filePath paramName sp
        if (lookupAssoc brandScope name).isSome || (lookupAssoc typeEnv name).isSome then
          fail f.filePath "E_SHADOWING" s!"Duplicate brand or type name '{name}'." sp
        let carrierData ← resolveRawShape f.filePath brandScope sp shape
        if carrierData.opt then
          fail f.filePath "E_OPTIONAL_CARRIER"
            s!"Brand '{tag}' carrier cannot be optional ('T | undefined')." sp
        let bm : BrandMeta := {
          localName := name, tag := tag, owner := f.modName,
          carrier := carrierData.base, span := sp
        }
        let brandTy : DataTy := .plain (.brand tag carrierData.base)
        typeEnv := (name, brandTy) :: typeEnv
        brandScope := (name, bm) :: brandScope
        p1Brands := p1Brands ++ [{
          info := bm, fp := f.filePath, typeEnv := typeEnv, brandScope := brandScope,
          paramName := paramName, paramTy? := paramTy?, predBody := predBody
        }]
        if exported then
          exportedTypes := (name, brandTy) :: exportedTypes
          exportedBrands := (name, bm) :: exportedBrands
    | .bad reason sp => fail f.filePath "E_SYNTAX" reason sp
    | _ => pure ()
  pure ({
    file := f, depNames := depNames, typeEnv := typeEnv, brandScope := brandScope,
    exportedTypes := exportedTypes, exportedBrands := exportedBrands
  }, p1Brands)

private def pass2CompileBrand (allBrands : List BrandMeta) (b : Pass1Brand) :
    ElabM { cb : CompiledBrand (projectPol allBrands) // cb.info = b.info } := do
  if let some rawAnn := b.paramTy? then
    let annTy ← resolveRawType b.fp b.typeEnv b.info.span rawAnn
    if annTy != DataTy.plain b.info.carrier then
      fail b.fp "E_CARRIER_MISMATCH"
        s!"Predicate parameter annotation '{annTy.pretty}' does not match Shape carrier '{b.info.carrier.pretty}'."
        b.info.span
  let env : ElabEnv allBrands ([] : BrandTable (projectPol allBrands)) := {
    fp := b.fp, modName := b.info.owner, typeEnv := b.typeEnv, brandScope := b.brandScope
  }
  let ctx : Ctx [b.info.carrier.toRTy] := .cons b.paramName (.val (.plain b.info.carrier)) .nil
  let predT ← checkStmts env ctx (.plain .bool) b.predBody b.info.span
  if hNo : NoIntroGates predT.1 then
    pure ⟨{ info := b.info, pred := predT.1, hNoInt := hNo }, rfl⟩
  else
    fail b.fp "E_GATE_IN_PRED"
      s!"Brand '{b.info.tag}' predicate cannot contain '.seal' or '.trySeal' gates." b.info.span

private def pass2CompileAll (allBrands : List BrandMeta) :
    (bs : List Pass1Brand) →
    ElabM { ds : BrandTable (projectPol allBrands) // ds.map (·.info) = bs.map (·.info) }
  | [] => pure ⟨[], rfl⟩
  | b :: rest => do
      let ⟨cb, hcb⟩ ← pass2CompileBrand allBrands b
      let ⟨ds, hds⟩ ← pass2CompileAll allBrands rest
      pure ⟨cb :: ds, by simp [hcb, hds]⟩

private def resolveParams (fp : String) (typeEnv : List (String × DataTy))
    (brandScope : List (String × BrandMeta)) (isBoundary : Bool) (sp : Span) :
    List RawParam → ElabM (List (String × DataTy))
  | [] => pure []
  | p :: rest => do
      let d ← match isBoundary, p.shape?, p.ty? with
        | true, some rawShape, optTy => do
            let sd ← resolveRawShape fp brandScope sp rawShape
            if let some rawAnn := optTy then
              let ann ← resolveRawType fp typeEnv sp rawAnn
              if ann != sd then
                fail fp "E_BOUNDARY_TYPE_MISMATCH"
                  s!"Boundary parameter '{p.name}' annotation '{ann.pretty}' does not match Shape '{sd.pretty}'." sp
            pure sd
        | false, none, some rawTy => resolveRawType fp typeEnv sp rawTy
        | _, _, _ => fail fp "E_SYNTAX" s!"Invalid parameter specification for '{p.name}'." sp
      pure ((p.name, d) :: (← resolveParams fp typeEnv brandScope isBoundary sp rest))

private def projectExport {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} (target : String) :
    (es : List (String × ExportSig)) →
    CTerm (ownerOfFromMeta brands) decls m Γ (exportsToRTy es) →
    Option (Σ s : ExportSig, CTerm (ownerOfFromMeta brands) decls m Γ s.toRTy)
  | [], _ => none
  | (k, s) :: rest, e =>
      if k == target then some ⟨s, CTerm.fst e⟩
      else projectExport target rest (CTerm.snd e)

private def elabDecls {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ) :
    List RawDecl →
    ElabM (Σ es : List (String × ExportSig),
      CTerm (ownerOfFromMeta brands) decls env.modName Γ (exportsToRTy es))
  | [] => pure ⟨[], CTerm.lit .unit⟩
  | decl :: rest =>
      match decl with
      | .typeAlias .. | .brandDecl .. => elabDecls env ctx rest
      | .valDecl exported name rawTy init sp => do
          checkValidIdent env.fp name sp
          if ctx.contains name || (lookupAssoc env.brandScope name).isSome then
            fail env.fp "E_SHADOWING" s!"Duplicate declaration '{name}'." sp
          else
            let d ← resolveRawType env.fp env.typeEnv sp rawTy
            if !d.base.isImmutablePrimitive then
              fail env.fp "E_MUTABLE_TOP_LEVEL"
                s!"Top-level const '{name}' cannot have mutable record type '{d.pretty}'; use a 0-arg function instead." sp
            let rhs ← checkExpr env ctx d init
            let ⟨es, tail⟩ ← elabDecls env (.cons name (.val d) ctx) rest
            if exported then
              pure ⟨(name, .val d) :: es, CTerm.letIn rhs (CTerm.pair (CTerm.var .here) tail)⟩
            else
              pure ⟨es, CTerm.letIn rhs tail⟩
      | .fnDecl exported isBoundary name rawParams rawRet body sp => do
          checkValidIdent env.fp name sp
          if ctx.contains name || (lookupAssoc env.brandScope name).isSome then
            fail env.fp "E_SHADOWING" s!"Duplicate declaration '{name}'." sp
          else
            let ps ← resolveParams env.fp env.typeEnv env.brandScope isBoundary sp rawParams
            let ret ← resolveRawType env.fp env.typeEnv sp rawRet
            let sig : FnSig := ⟨ps.map (·.2), ret, isBoundary⟩
            let fnT ← checkFnBody env ctx ret body sp ps
            let ⟨es, tail⟩ ← elabDecls env (.cons name (.fn sig) ctx) rest
            if exported then
              pure ⟨(name, .fn sig) :: es, CTerm.letIn fnT (CTerm.pair (CTerm.var .here) tail)⟩
            else
              pure ⟨es, CTerm.letIn fnT tail⟩
      | .bad reason sp => fail env.fp "E_SYNTAX" reason sp

private def bindImports {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ)
    (remDecls : List RawDecl) :
    List (Mod × String × String × Span) →
    ElabM (Σ es : List (String × ExportSig),
      CTerm (ownerOfFromMeta brands) decls env.modName Γ (exportsToRTy es))
  | [] => elabDecls env ctx remDecls
  | (depMod, imported, localName, sp) :: rest =>
      match ctx.lookup s!"<mod:{depMod}>" with
      | some ⟨.modRec depExps, mem⟩ =>
          match projectExport imported depExps (CTerm.var mem) with
          | some ⟨sig, rhs⟩ => do
              checkValidIdent env.fp localName sp
              if ctx.contains localName then
                fail env.fp "E_SHADOWING" s!"Import '{localName}' shadows an existing binding." sp
              else
                match sig, rhs with
                | .val d, rhs =>
                    let ⟨es, body⟩ ← bindImports env (.cons localName (.val d) ctx) remDecls rest
                    pure ⟨es, CTerm.letIn rhs body⟩
                | .fn f, rhs =>
                    let ⟨es, body⟩ ← bindImports env (.cons localName (.fn f) ctx) remDecls rest
                    pure ⟨es, CTerm.letIn rhs body⟩
          | none =>
              if (lookupAssoc env.brandScope localName).isSome || (lookupAssoc env.typeEnv localName).isSome then
                bindImports env ctx remDecls rest
              else
                fail env.fp "E_UNKNOWN_IMPORT"
                  s!"Module '{depMod}' does not export '{imported}'." sp
      | _ => fail env.fp "E_UNKNOWN_MOD" s!"Missing dependency record for '{depMod}'." sp

private def buildDepCtx :
    (deps : List (Mod × List (String × ExportSig))) →
    Ctx (deps.map (fun d => exportsToRTy d.2))
  | [] => .nil
  | (m, es) :: rest => .cons s!"<mod:{m}>" (.modRec es) (buildDepCtx rest)

private def elabModule {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    (prev : List (CheckedMod (ownerOfFromMeta brands) decls)) (pm : Pass1Mod) :
    ElabM (CheckedMod (ownerOfFromMeta brands) decls) := do
  let depPairs ← pm.depNames.mapM fun depMod =>
    match prev.find? (fun cm => cm.base.modName == depMod) with
    | some cm => pure (depMod, cm.surface.exports)
    | none    => fail pm.file.filePath "E_UNKNOWN_MOD" s!"Dependency '{depMod}' not elaborated."
  let env : ElabEnv brands decls := {
    fp := pm.file.filePath, modName := pm.file.modName,
    typeEnv := pm.typeEnv, brandScope := pm.brandScope
  }
  let depCtx := buildDepCtx depPairs
  let valueImps : List (Mod × String × String × Span) :=
    pm.file.imports.foldl (fun acc imp =>
      if imp.kind == "sound-file" && !imp.typeOnly then
        acc ++ imp.names.map (fun n => (imp.resolvedMod, n.imported, n.localName, imp.span))
      else acc) []
  let ⟨modExports, bodyCT⟩ ← bindImports env depCtx pm.file.decls valueImps
  pure {
    base := {
      modName := pm.file.modName
      impTys  := depPairs.map (fun d => exportsToRTy d.2)
      expTy   := exportsToRTy modExports
      body    := bodyCT.1
    }
    hDecl := bodyCT.2
    surface := {
      modName  := pm.file.modName
      filePath := pm.file.filePath
      exports  := modExports
      depNames := pm.depNames
    }
  }

/-! ## 5. `VerifiedProject` & Entrypoint `checkProject` -/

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

private def checkAllWellLinked {pol : BoundaryPolicy} {ownerOf : Tag → Option Mod}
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

def checkProject (req : RawProject) : ElabM VerifiedProject := do
  if req.files.isEmpty then
    fail "<project>" "E_EMPTY_PROJECT" "No '*.sound.ts' files provided."
  if hasDuplicateNames (req.files.map (·.modName)) then
    fail "<project>" "E_DUPLICATE_MOD" "Duplicate sound module name in project."
  let sorted ← match topoSortSoundFiles req.files with
    | .ok fs   => pure fs
    | .error e => fail "<project>" "E_IMPORT_CYCLE" e
  -- Pass 1: resolve brands & types in topological order
  let mut p1Mods : List Pass1Mod := []
  let mut p1Brands : List Pass1Brand := []
  for f in sorted do
    let (pm, bs) ← pass1File p1Mods f
    p1Mods := p1Mods ++ [pm]
    p1Brands := p1Brands ++ bs
  let allBrands : List BrandMeta := p1Brands.map (·.info)
  if hUniq : hasDuplicateNames (allBrands.map (·.tag)) = false then
    -- Pass 2: compile all brand predicates & verify NoIntroGates via AllGates.decidable
    let ⟨decls, hSync⟩ ← pass2CompileAll allBrands p1Brands
    -- Pass 3: elaborate every module in topological order
    let mut checkedList : List (CheckedMod (ownerOfFromMeta allBrands) decls) := []
    for pm in p1Mods do
      let cm ← elabModule checkedList pm
      checkedList := checkedList ++ [cm]
    let arr := checkedList.toArray
    let names := checkedList.map (·.base.modName)
    let n := arr.size
    let mut depList : List (Σ i : Fin n, { ds : List (Fin n) // ∀ j ∈ ds, j.val < i.val }) := []
    for hIdx : idx in [0:n] do
      let i : Fin n := ⟨idx, hIdx.upper⟩
      let cm := arr[i]
      match buildVerifiedDeps names i cm.surface.depNames with
      | .ok ds   => depList := depList ++ [⟨i, ds⟩]
      | .error e => fail cm.surface.filePath "E_DEP_ORDER" e
    -- Build ModuleDAG directly from indexed lookup
    let depsOf (i : Fin n) : { ds : List (Fin n) // ∀ j ∈ ds, j.val < i.val } :=
      match depList.find? (fun p => p.1 == i) with
      | some ⟨j, ds⟩ =>
          if hEq : j = i then hEq ▸ ds else ⟨[], fun _ h => by cases h⟩
      | none => ⟨[], fun _ h => by cases h⟩
    let dag : ModuleDAG n (CheckedMod (ownerOfFromMeta allBrands) decls) := {
      deps    := fun i => (depsOf i).1
      acyclic := fun i j hj => (depsOf i).2 j hj
      impl    := fun i => arr[i]
    }
    match checkAllWellLinked dag with
    | .ok ⟨hLinked⟩ =>
        pure {
          brands      := allBrands
          decls       := decls
          hBrandSync  := hSync
          hUniqueTags := hUniq
          numMods     := n
          dag         := dag
          hWellLinked := hLinked
        }
    | .error e => fail "<project>" "E_LINK_MISMATCH" e
  else
    fail "<project>" "E_DUPLICATE_BRAND_TAG" "Duplicate brand tag declared in project."

end SoundTs
