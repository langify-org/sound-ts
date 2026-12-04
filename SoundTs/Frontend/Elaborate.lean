import SoundTs.Model.Project
import SoundTs.Frontend.SafeIr

/-!
  SoundTs/Frontend/Elaborate.lean
  ================================
  Minimal bidirectional elaborator from syntax-validated `RawProject` (`*.sound.ts` files only)
  into a proof-carrying `VerifiedProject` (defined in `SoundTs.Model.Project`):
  - Pass 1: Collect unique `BrandMeta`s, unified `TagInfo` scopes (`owner? : Option Mod`), & type
            aliases in topological order with strict `seenTop` & single-companion hygiene.
  - Pass 2: Compile every brand predicate as a closed term and prove `NoIntroGates` via upstream
            `AllGates.decidable`.
  - Pass 3: Bidirectional elaboration (`checkExpr` / `synthExpr` / `checkStmts`) using `CTerm`
            smart constructors into `CheckedMod` and a well-linked `ModuleDAG`.

  Imports ONLY `SoundTs.Model.Project` and `SoundTs.Frontend.SafeIr` (ZERO `Ts.Cst`, `Json`, `IO`).
  ZERO `partial def`, ZERO `sorry`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Error Monad, Context, Topological Sort & Identifier Hygiene -/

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
  ["undefined", "this", "arguments", "eval", "Sealed", "Secret", "Shape", "boundary"]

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

/-- Unified runtime tag metadata: `owner? = some m` for `Sealed` Positive Seals,
    `owner? = none` for reader-free `Secret` Negative Seals. -/
private structure TagInfo where
  tag     : Tag
  carrier : BaseTy
  owner?  : Option Mod
  deriving DecidableEq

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
  private def resolveRawShape (fp : String) (tagScope : List (String × TagInfo)) (sp : Span) :
      RawShape → ElabM DataTy
    | .prim "string"  => pure (.plain .str)
    | .prim "bigint"  => pure (.plain .big)
    | .prim "boolean" => pure (.plain .bool)
    | .prim other     => fail fp "E_UNSUPPORTED_SHAPE" s!"Unsupported Shape '{other}' in v0.1." sp
    | .opt inner => do
        let d ← resolveRawShape fp tagScope sp inner
        if d.opt then
          fail fp "E_NESTED_OPTIONAL" "Nested 'Shape.opt(Shape.opt(...))' is not allowed." sp
        else pure (.optional d.base)
    | .brand bName =>
        match lookupAssoc tagScope bName with
        | some ⟨tag, car, some _⟩ => pure (.plain (.brand tag car))
        | _ =>
            fail fp "E_UNKNOWN_BRAND"
              s!"Unknown runtime brand '{bName}' in Shape.brand (type-only imports are not values)." sp
    | .secret sName =>
        match lookupAssoc tagScope sName with
        | some ⟨tag, car, none⟩ => pure (.plain (.brand tag car))
        | _ =>
            fail fp "E_UNKNOWN_SECRET"
              s!"Unknown runtime secret '{sName}' in Shape.secret (type-only imports are not values)." sp
    | .record fs => do
        if hasDuplicateNames (fs.map (·.1)) then
          fail fp "E_DUPLICATE_FIELD" "Duplicate field name in Shape.record." sp
        let resolved ← resolveRawShapeFields fp tagScope sp fs
        pure (.plain (.record (sortFields resolved)))

  private def resolveRawShapeFields (fp : String) (tagScope : List (String × TagInfo)) (sp : Span) :
      List (String × RawShape) → ElabM (List (String × Bool × BaseTy))
    | [] => pure []
    | (k, s) :: rest => do
        checkValidFieldName fp k sp
        let d ← resolveRawShape fp tagScope sp s
        let rs ← resolveRawShapeFields fp tagScope sp rest
        pure ((k, (d.opt, d.base)) :: rs)
end

/-! ## 3. Bidirectional Expression & Statement Elaborator -/

private structure ElabEnv (brands : List BrandMeta) (decls : BrandTable (projectPol brands)) where
  fp       : String
  modName  : Mod
  typeEnv  : List (String × DataTy)
  tagScope : List (String × TagInfo)

private def ElabEnv.isBoundDecl {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    (env : ElabEnv brands decls) (name : String) : Bool :=
  (lookupAssoc env.tagScope name).isSome

private def checkFreshBind {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ)
    (name : String) (sp : Span) : ElabM Unit := do
  checkValidIdent env.fp name sp
  if ctx.contains name || env.isBoundDecl name then
    fail env.fp "E_SHADOWING" s!"Identifier '{name}' shadows an existing binding, brand, or secret in scope." sp

/-- Strip outer eliminable (Positive-Seal) brands to expose underlying carrier; stops at opaque/unowned tags. -/
private def unwrapBrands {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (b : BaseTy) → CTerm (ownerOfFromMeta brands) decls m Γ b.toRTy →
    (Σ b' : BaseTy, CTerm (ownerOfFromMeta brands) decls m Γ b'.toRTy)
  | .brand tag inner, t =>
      if hElim : (projectPol brands).canElim tag m = true then
        unwrapBrands inner (CTerm.unwrap tag hElim t)
      else ⟨.brand tag inner, t⟩
  | b, t => ⟨b, t⟩

/-- Coerce `actual` to `expected` by stripping zero or more outer eliminable brands (never introduces or unwraps opaque tags). -/
private def coerceBase {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (actual expected : BaseTy) → CTerm (ownerOfFromMeta brands) decls m Γ actual.toRTy →
    Option (CTerm (ownerOfFromMeta brands) decls m Γ expected.toRTy)
  | actual, expected, t =>
      if h : actual = expected then some (h ▸ t)
      else match actual with
        | .brand tag inner =>
            if hElim : (projectPol brands).canElim tag m = true then
              coerceBase inner expected (CTerm.unwrap tag hElim t)
            else none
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

private def elabNarrowBranch {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (ctx : Ctx Γ) (cond : RawExpr)
    (elabCond : ElabM (CTerm (ownerOfFromMeta brands) decls m Γ .bool))
    (elabThn : ∀ {Γ'}, Ctx Γ' → ElabM (CTerm (ownerOfFromMeta brands) decls m Γ' τ))
    (elabEls : ∀ {Γ'}, Ctx Γ' → ElabM (CTerm (ownerOfFromMeta brands) decls m Γ' τ)) :
    ElabM (CTerm (ownerOfFromMeta brands) decls m Γ τ) := do
  match findUndefNarrow ctx cond with
  | some ⟨vName, base, isEqUndef, mem⟩ =>
      let ctxVal := Ctx.cons vName (.val (.plain base)) ctx
      let ctxUndef := Ctx.cons "<undef>" (.val (.plain .bool)) ctx
      if isEqUndef then
        pure (CTerm.caseSum (CTerm.var mem) (← elabEls ctxVal) (← elabThn ctxUndef))
      else
        pure (CTerm.caseSum (CTerm.var mem) (← elabThn ctxVal) (← elabEls ctxUndef))
  | none =>
      pure (CTerm.ite (← elabCond) (← elabThn ctx) (← elabEls ctx))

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

private def resolveOwnedBrand {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    (env : ElabEnv brands decls) (bName : String) (sp : Span) :
    ElabM { ti : TagInfo // (projectPol brands).canIntro ti.tag env.modName = true } :=
  match lookupAssoc env.tagScope bName with
  | some ⟨tag, car, some owner⟩ =>
      if hIntro : (projectPol brands).canIntro tag env.modName = true then
        pure ⟨⟨tag, car, some owner⟩, hIntro⟩
      else
        fail env.fp "E_UNAUTHORIZED_SEAL"
          s!"Module '{env.modName}' does not own brand '{tag}' (owner: '{owner}')." sp
  | _ => fail env.fp "E_UNKNOWN_BRAND" s!"Unknown runtime brand '{bName}'." sp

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
    | .bin "===" (.undefLit _) e sp | .bin "===" e (.undefLit _) sp =>
        synthUndefCmp env ctx e true sp
    | .bin "!==" (.undefLit _) e sp | .bin "!==" e (.undefLit _) sp =>
        synthUndefCmp env ctx e false sp
    | .bin "===" l r sp => synthEq env ctx l r false sp
    | .bin "!==" l r sp => synthEq env ctx l r true sp
    | .bin op l r sp =>
        if let some aop := bigArithOp? op then do
          let lt ← checkExpr env ctx (.plain .big) l
          let rt ← checkExpr env ctx (.plain .big) r
          pure ⟨.plain .big, CTerm.prim2 aop lt rt⟩
        else if let some (cop, flip) := bigCmpOp? op then do
          let lt ← checkExpr env ctx (.plain .big) l
          let rt ← checkExpr env ctx (.plain .big) r
          pure ⟨.plain .bool, if flip then CTerm.pred2 cop rt lt else CTerm.pred2 cop lt rt⟩
        else fail env.fp "E_UNSUPPORTED_OP" s!"Unsupported binary operator '{op}'." sp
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
    | .trySeal bName arg sp => do
        let ⟨⟨tag, car, _⟩, hIntro⟩ ← resolveOwnedBrand env bName sp
        match hFind : decls.find? (fun b => b.info.tag == tag) with
        | none =>
            fail env.fp "E_GATE_IN_PRED"
              s!"Cannot invoke '{bName}.trySeal' inside a brand predicate." sp
        | some cb =>
            if hMod : cb.info.owner = env.modName then
              if hCar : cb.info.carrier.toRTy = car.toRTy then do
                let argT ← checkExpr env ctx (.plain car) arg
                pure ⟨.optional (.brand tag car),
                      mkTrySeal tag hIntro cb hFind hMod hCar argT⟩
              else fail env.fp "E_BRAND_MISMATCH" s!"Carrier mismatch for brand '{tag}'." sp
            else fail env.fp "E_UNAUTHORIZED_SEAL" s!"Only owner '{cb.info.owner}' may call '{bName}.trySeal'." sp
    | .seal bName arg sp => do
        let ⟨⟨tag, car, _⟩, hIntro⟩ ← resolveOwnedBrand env bName sp
        let argT ← checkExpr env ctx (.plain car) arg
        pure ⟨.plain (.brand tag car), CTerm.wrap tag hIntro argT⟩
  termination_by raw => (sizeOf raw, 0)

  private def synthUndefCmp {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
      {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ)
      (e : RawExpr) (isEq : Bool) (sp : Span) :
      ElabM (Σ d : DataTy, CTerm (ownerOfFromMeta brands) decls env.modName Γ d.toRTy) := do
    let ⟨d, t⟩ ← synthExpr env ctx e
    match d, t with
    | ⟨true, _⟩, t =>
        pure ⟨.plain .bool, CTerm.caseSum t (CTerm.litBool (!isEq)) (CTerm.litBool isEq)⟩
    | ⟨false, b⟩, _ =>
        fail env.fp "E_TYPE_MISMATCH" s!"Cannot compare non-optional '{b.pretty}' to undefined." sp
  termination_by (sizeOf e, 1)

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
      ElabM (CTerm (ownerOfFromMeta brands) decls env.modName Γ expected.toRTy) :=
    have := rawExpr_sizeOf_pos c
    have := rawExpr_sizeOf_pos t
    have := rawExpr_sizeOf_pos e
    elabNarrowBranch ctx c
      (checkExpr env ctx (.plain .bool) c)
      (fun ctx' => checkExpr env ctx' expected t)
      (fun ctx' => checkExpr env ctx' expected e)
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
    | .call _ _ sp | .trySeal _ _ sp | .seal _ _ sp => sp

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
    | [], fnT, [], _ => pure fnT
    | p :: ps, fnT, a :: rest, sp => do
        let aT ← checkExpr env ctx p a
        applyFnArgs env ctx ret ps (CTerm.app fnT aT) rest sp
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
      checkFreshBind env ctx name sp
      let ⟨d, rhs⟩ ← match ty? with
        | some rawTy => do
            let d ← resolveRawType env.fp env.typeEnv sp rawTy
            pure ⟨d, ← checkExpr env ctx d init⟩
        | none => synthExpr env ctx init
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
        elabNarrowBranch ctx cond
          (checkExpr env ctx (.plain .bool) cond)
          (fun ctx' => checkStmts env ctx' ret thn sp)
          (fun ctx' => checkStmts env ctx' ret elsStmts sp)
termination_by sizeOf stmts

private def checkFnBody {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ)
    (ret : DataTy) (body : List RawStmt) (sp : Span) :
    (ps : List (String × DataTy)) →
    ElabM (CTerm (ownerOfFromMeta brands) decls env.modName Γ (paramsToRTy (ps.map (·.2)) ret.toRTy))
  | [] => checkStmts env ctx ret body sp
  | (pName, pTy) :: ps => do
      checkFreshBind env ctx pName sp
      let restT ← checkFnBody env (.cons pName (.val pTy) ctx) ret body sp ps
      pure (CTerm.lam restT)

/-! ## 4. Three-Pass Project Elaboration & `VerifiedProject` -/

private structure Pass1Brand where
  info      : BrandMeta
  span      : Span
  fp        : String
  typeEnv   : List (String × DataTy)
  tagScope  : List (String × TagInfo)
  paramName : String
  paramTy?  : Option RawType
  predBody  : List RawStmt

private structure Pass1Mod where
  file          : RawFile
  depNames      : List Mod
  typeEnv       : List (String × DataTy)
  tagScope      : List (String × TagInfo)
  exportedTypes : List (String × DataTy)
  exportedTags  : List (String × TagInfo)

private def soundTsRuntimeImports : List String :=
  ["Sealed", "Secret", "Shape", "boundary"]

private def soundTsTypeImports : List String :=
  ["Infer", "InferShape", "SealedValue", "SecretValue"]

private def pass1File (prevMods : List Pass1Mod) (f : RawFile) :
    ElabM (Pass1Mod × List Pass1Brand × List Tag) := do
  let mut typeEnv : List (String × DataTy) := []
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
              if let some ty := lookupAssoc pm.exportedTypes n.imported then
                typeEnv := (n.localName, ty) :: typeEnv
              else if imp.typeOnly then
                fail f.filePath "E_UNKNOWN_TYPE_IMPORT"
                  s!"Module '{imp.resolvedMod}' does not export type '{n.imported}'." imp.span
              if !imp.typeOnly then
                if let some ti := lookupAssoc pm.exportedTags n.imported then
                  tagScope := (n.localName, ti) :: tagScope
    | _ =>
        fail f.filePath "E_EXTERNAL_IMPORT"
          s!"Cannot import non-sound module '{imp.specifier}' inside '*.sound.ts'." imp.span
  let mut exportedTypes : List (String × DataTy) := []
  let mut exportedTags : List (String × TagInfo) := []
  let mut p1Brands : List Pass1Brand := []
  let mut p1SecretTags : List Tag := []
  for decl in f.decls do
    match decl with
    | .typeAlias exported name rawTy sp =>
        checkValidIdent f.filePath name sp
        -- Single companion alias `export type Foo = Infer<typeof Foo>` for a local brand/secret
        let isCompanion := match rawTy with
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
          let resolved ← resolveRawType f.filePath typeEnv sp rawTy
          typeEnv := (name, resolved) :: typeEnv
          if exported then exportedTypes := (name, resolved) :: exportedTypes
    | .brandDecl exported name tag shape paramName paramTy? predBody sp =>
        checkValidIdent f.filePath name sp
        checkValidIdent f.filePath paramName sp
        if tag.isEmpty then
          fail f.filePath "E_INVALID_TAG" "Brand tag must be a non-empty string." sp
        if seenTop.contains name then
          fail f.filePath "E_SHADOWING" s!"Duplicate brand, secret, import, or type name '{name}'." sp
        let carrierData ← resolveRawShape f.filePath tagScope sp shape
        if carrierData.opt then
          fail f.filePath "E_OPTIONAL_CARRIER"
            s!"Brand '{tag}' carrier cannot be optional ('T | undefined')." sp
        let bm : BrandMeta := {
          localName := name, tag := tag, owner := f.modName, carrier := carrierData.base
        }
        let ti : TagInfo := { tag := tag, carrier := carrierData.base, owner? := some f.modName }
        let brandTy : DataTy := .plain (.brand tag carrierData.base)
        seenTop := name :: seenTop
        pendingCompanions := name :: pendingCompanions
        typeEnv := (name, brandTy) :: typeEnv
        tagScope := (name, ti) :: tagScope
        p1Brands := p1Brands ++ [{
          info := bm, span := sp, fp := f.filePath, typeEnv := typeEnv, tagScope := tagScope,
          paramName := paramName, paramTy? := paramTy?, predBody := predBody
        }]
        if exported then
          exportedTypes := (name, brandTy) :: exportedTypes
          exportedTags := (name, ti) :: exportedTags
    | .secretDecl exported name tag shape sp =>
        checkValidIdent f.filePath name sp
        if tag.isEmpty then
          fail f.filePath "E_INVALID_TAG" "Secret tag must be a non-empty string." sp
        if seenTop.contains name then
          fail f.filePath "E_SHADOWING" s!"Duplicate brand, secret, import, or type name '{name}'." sp
        let carrierData ← resolveRawShape f.filePath tagScope sp shape
        let carrierBase ← match carrierData with
          | ⟨false, .str⟩  => pure BaseTy.str
          | ⟨false, .big⟩  => pure BaseTy.big
          | ⟨false, .bool⟩ => pure BaseTy.bool
          | _ =>
              fail f.filePath "E_INVALID_SECRET_CARRIER"
                s!"Secret '{tag}' carrier must be a plain primitive (Shape.str, Shape.big, or Shape.bool); got '{carrierData.pretty}'." sp
        let ti : TagInfo := { tag := tag, carrier := carrierBase, owner? := none }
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
    file := f, depNames := depNames, typeEnv := typeEnv, tagScope := tagScope,
    exportedTypes := exportedTypes, exportedTags := exportedTags
  }, p1Brands, p1SecretTags)

private def pass2CompileBrand (allBrands : List BrandMeta) (b : Pass1Brand) :
    ElabM { cb : CompiledBrand (projectPol allBrands) // cb.info = b.info } := do
  if let some rawAnn := b.paramTy? then
    let annTy ← resolveRawType b.fp b.typeEnv b.span rawAnn
    if annTy != DataTy.plain b.info.carrier then
      fail b.fp "E_CARRIER_MISMATCH"
        s!"Predicate parameter annotation '{annTy.pretty}' does not match Shape carrier '{b.info.carrier.pretty}'."
        b.span
  let env : ElabEnv allBrands ([] : BrandTable (projectPol allBrands)) := {
    fp := b.fp, modName := b.info.owner, typeEnv := b.typeEnv, tagScope := b.tagScope
  }
  let ctx : Ctx [b.info.carrier.toRTy] := .cons b.paramName (.val (.plain b.info.carrier)) .nil
  let predT ← checkStmts env ctx (.plain .bool) b.predBody b.span
  if hNo : NoIntroGates predT.1 then
    pure ⟨{ info := b.info, pred := predT.1, hNoInt := hNo }, rfl⟩
  else
    fail b.fp "E_GATE_IN_PRED"
      s!"Brand '{b.info.tag}' predicate cannot contain '.seal' or '.trySeal' gates." b.span

private def pass2CompileAll (allBrands : List BrandMeta) :
    (bs : List Pass1Brand) →
    ElabM { ds : BrandTable (projectPol allBrands) // ds.map (·.info) = bs.map (·.info) }
  | [] => pure ⟨[], rfl⟩
  | b :: rest => do
      let ⟨cb, hcb⟩ ← pass2CompileBrand allBrands b
      let ⟨ds, hds⟩ ← pass2CompileAll allBrands rest
      pure ⟨cb :: ds, by simp [hcb, hds]⟩

private def resolveParams (fp : String) (typeEnv : List (String × DataTy))
    (tagScope : List (String × TagInfo)) (isBoundary : Bool) (sp : Span) :
    List RawParam → ElabM (List (String × DataTy))
  | [] => pure []
  | p :: rest => do
      let d ← match isBoundary, p.shape?, p.ty? with
        | true, some rawShape, optTy => do
            let sd ← resolveRawShape fp tagScope sp rawShape
            if let some rawAnn := optTy then
              let ann ← resolveRawType fp typeEnv sp rawAnn
              if ann != sd then
                fail fp "E_BOUNDARY_TYPE_MISMATCH"
                  s!"Boundary parameter '{p.name}' annotation '{ann.pretty}' does not match Shape '{sd.pretty}'." sp
            pure sd
        | false, none, some rawTy => resolveRawType fp typeEnv sp rawTy
        | _, _, _ => fail fp "E_SYNTAX" s!"Invalid parameter specification for '{p.name}'." sp
      pure ((p.name, d) :: (← resolveParams fp typeEnv tagScope isBoundary sp rest))

private def projectExport {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} (target : String) :
    (es : List (String × ExportSig)) →
    CTerm (ownerOfFromMeta brands) decls m Γ (exportsToRTy es) →
    Option (Σ s : ExportSig, CTerm (ownerOfFromMeta brands) decls m Γ s.toRTy)
  | [], _ => none
  | (k, s) :: rest, e =>
      if k == target then some ⟨s, CTerm.fst e⟩
      else projectExport target rest (CTerm.snd e)

private def wrapTopDecl {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {m : Mod} {Γ : List (RTy tsPrimSig)} {es : List (String × ExportSig)}
    (exported : Bool) (name : String) (sig : ExportSig)
    (rhs : CTerm (ownerOfFromMeta brands) decls m Γ sig.toRTy)
    (tail : CTerm (ownerOfFromMeta brands) decls m (sig.toRTy :: Γ) (exportsToRTy es)) :
    Σ es' : List (String × ExportSig),
      CTerm (ownerOfFromMeta brands) decls m Γ (exportsToRTy es') :=
  if exported then ⟨(name, sig) :: es, CTerm.letIn rhs (CTerm.pair (CTerm.var .here) tail)⟩
  else ⟨es, CTerm.letIn rhs tail⟩

private def elabDecls {brands : List BrandMeta} {decls : BrandTable (projectPol brands)}
    {Γ : List (RTy tsPrimSig)} (env : ElabEnv brands decls) (ctx : Ctx Γ) :
    List RawDecl →
    ElabM (Σ es : List (String × ExportSig),
      CTerm (ownerOfFromMeta brands) decls env.modName Γ (exportsToRTy es))
  | [] => pure ⟨[], CTerm.lit .unit⟩
  | decl :: rest =>
      match decl with
      | .typeAlias .. | .brandDecl .. | .secretDecl .. => elabDecls env ctx rest
      | .valDecl exported name rawTy init sp => do
          checkFreshBind env ctx name sp
          let d ← resolveRawType env.fp env.typeEnv sp rawTy
          if !d.base.isImmutablePrimitive then
            fail env.fp "E_MUTABLE_TOP_LEVEL"
              s!"Top-level const '{name}' cannot have mutable record type '{d.pretty}'; use a 0-arg function instead." sp
          let rhs ← checkExpr env ctx d init
          let ⟨_, tail⟩ ← elabDecls env (.cons name (.val d) ctx) rest
          pure (wrapTopDecl exported name (.val d) rhs tail)
      | .fnDecl exported isBoundary name rawParams rawRet body sp => do
          checkFreshBind env ctx name sp
          let ps ← resolveParams env.fp env.typeEnv env.tagScope isBoundary sp rawParams
          let ret ← resolveRawType env.fp env.typeEnv sp rawRet
          let sig : FnSig := ⟨ps.map (·.2), ret, isBoundary⟩
          let fnT ← checkFnBody env ctx ret body sp ps
          let ⟨_, tail⟩ ← elabDecls env (.cons name (.fn sig) ctx) rest
          pure (wrapTopDecl exported name (.fn sig) fnT tail)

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
              checkFreshBind env ctx localName sp
              match sig, rhs with
              | .val d, rhs =>
                  let ⟨es, body⟩ ← bindImports env (.cons localName (.val d) ctx) remDecls rest
                  pure ⟨es, CTerm.letIn rhs body⟩
              | .fn f, rhs =>
                  let ⟨es, body⟩ ← bindImports env (.cons localName (.fn f) ctx) remDecls rest
                  pure ⟨es, CTerm.letIn rhs body⟩
          | none =>
              if env.isBoundDecl localName || (lookupAssoc env.typeEnv localName).isSome then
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
    typeEnv := pm.typeEnv, tagScope := pm.tagScope
  }
  let depCtx := buildDepCtx depPairs
  let valueImps : List (Mod × String × String × Span) :=
    pm.file.imports.foldl (fun acc imp =>
      if imp.kind == "sound-file" && !imp.typeOnly then
        acc ++ imp.names.map (fun n => (imp.resolvedMod, n.imported, n.localName, imp.span))
      else acc) []
  let ⟨modExports, bodyCT⟩ ← bindImports env depCtx pm.file.decls valueImps
  pure {
    surface := {
      modName  := pm.file.modName
      filePath := pm.file.filePath
      exports  := modExports
      depNames := pm.depNames
    }
    impTys := depPairs.map (fun d => exportsToRTy d.2)
    body   := bodyCT.1
    hDecl  := bodyCT.2
  }

/-! ## 5. Entrypoint `checkProject` -/

def checkProject (req : RawProject) : ElabM VerifiedProject := do
  if req.files.isEmpty then
    fail "<project>" "E_EMPTY_PROJECT" "No '*.sound.ts' files provided."
  if hasDuplicateNames (req.files.map (·.modName)) then
    fail "<project>" "E_DUPLICATE_MOD" "Duplicate sound module name in project."
  let sorted ← match topoSortSoundFiles req.files with
    | .ok fs   => pure fs
    | .error e => fail "<project>" "E_IMPORT_CYCLE" e
  -- Pass 1: resolve brands, secrets & types in topological order
  let mut p1Mods : List Pass1Mod := []
  let mut p1Brands : List Pass1Brand := []
  let mut p1SecretTags : List Tag := []
  for f in sorted do
    let (pm, bs, stags) ← pass1File p1Mods f
    p1Mods := p1Mods ++ [pm]
    p1Brands := p1Brands ++ bs
    p1SecretTags := p1SecretTags ++ stags
  let allBrands : List BrandMeta := p1Brands.map (·.info)
  -- CRITICAL: enforce global tag uniqueness across ALL Sealed brands AND ALL Secrets so
  -- every declared Secret tag is strictly disjoint from `allBrands` (`ownerOf tag = none`).
  if hasDuplicateNames (allBrands.map (·.tag) ++ p1SecretTags) then
    fail "<project>" "E_DUPLICATE_BRAND_TAG"
      "Duplicate Sealed brand or Secret tag in project (Sealed and Secret tags must be globally unique and disjoint)."
  if hUniq : hasDuplicateNames (allBrands.map (·.tag)) = false then
    -- Pass 2: compile all brand predicates & verify NoIntroGates via AllGates.decidable
    let ⟨decls, hSync⟩ ← pass2CompileAll allBrands p1Brands
    -- Pass 3: elaborate every module in topological order
    let mut checkedList : List (CheckedMod (ownerOfFromMeta allBrands) decls) := []
    for pm in p1Mods do
      let cm ← elabModule checkedList pm
      checkedList := checkedList ++ [cm]
    match VerifiedProject.assemble allBrands decls hSync hUniq checkedList with
    | .ok vp   => pure vp
    | .error e => fail "<project>" "E_LINK_MISMATCH" e
  else
    fail "<project>" "E_DUPLICATE_BRAND_TAG" "Duplicate brand tag declared in project."

end SoundTs
