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
            `Residual.Term tsPrimSig (projectPol brands)` → `CheckedMod` → well-linked `ModuleDAG`.

  2-bit abstract type discipline:
  - `Brand`  (`.transparent`, `(owner, all)`): owner calls `.wrap(v)`; any module transparently reads
    the carrier (auto-unwrapped in carrier ops/fields/coercion); `.unwrap(v)` is rejected.
  - `Opaque` (`.opaque`, `(owner, owner)`): ONLY owner may call `.wrap(v)` and `.unwrap(v)`. Neither
    owner nor non-owners may transparently treat `Opaque` as its carrier without explicit `.unwrap(v)`.
  - `Secret` (unowned, `(none, none)`): neither `.wrap` nor `.unwrap` inside `*.sound.ts`.

  Imports ONLY `SoundTs.Model.Project` and `SoundTs.Frontend.Ir` (ZERO `Ts.Cst`, `Json`, `IO`).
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

private structure ElabEnv (brands : List BrandMeta) where
  fp       : String
  modName  : Mod
  typeEnv  : List (String × DataTy)
  tagScope : List (String × TagInfo)

private def ElabEnv.isBoundDecl {brands : List BrandMeta} (env : ElabEnv brands) (name : String) : Bool :=
  (lookupAssoc env.tagScope name).isSome

private def checkFreshBind {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx Γ) (name : String) (sp : Span) : ElabM Unit := do
  checkValidIdent env.fp name sp
  if ctx.contains name || env.isBoundDecl name then
    fail env.fp "E_SHADOWING" s!"Identifier '{name}' shadows an existing binding, brand, opaque, or secret in scope." sp

private def termLetIn {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} {a b : RTy tsPrimSig}
    (rhs : Term tsPrimSig pol m Γ a) (body : Term tsPrimSig pol m (a :: Γ) b) :
    Term tsPrimSig pol m Γ b :=
  .app (.lam body) rhs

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

/-- Strip outer transparent `Brand`s to expose underlying carrier; stops at `Opaque` and `Secret` tags. -/
private def unwrapTransparent {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (b : BaseTy) → Term tsPrimSig (projectPol brands) m Γ b.toRTy →
    (Σ b' : BaseTy, Term tsPrimSig (projectPol brands) m Γ b'.toRTy)
  | .brand tag inner, t =>
      if hTrans : isTransparentBrand brands tag = true then
        unwrapTransparent inner (.unwrap tag (canElim_of_isTransparent brands tag m hTrans) t)
      else ⟨.brand tag inner, t⟩
  | b, t => ⟨b, t⟩

/-- Coerce `actual` to `expected` by stripping zero or more outer transparent `Brand`s
    (never introduces brands and never auto-unwraps `Opaque` or `Secret` tags). -/
private def coerceBase {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (actual expected : BaseTy) → Term tsPrimSig (projectPol brands) m Γ actual.toRTy →
    Option (Term tsPrimSig (projectPol brands) m Γ expected.toRTy)
  | actual, expected, t =>
      if h : actual = expected then some (h ▸ t)
      else match actual with
        | .brand tag inner =>
            if hTrans : isTransparentBrand brands tag = true then
              coerceBase inner expected (.unwrap tag (canElim_of_isTransparent brands tag m hTrans) t)
            else none
        | _ => none

/-- Coerce `DataTy` allowing transparent `Brand` unwrapping and `T → T | undefined` widening. -/
private def coerceData {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (actual expected : DataTy) (t : Term tsPrimSig (projectPol brands) m Γ actual.toRTy) :
    Option (Term tsPrimSig (projectPol brands) m Γ expected.toRTy) :=
  match actual, expected, t with
  | ⟨false, ab⟩, ⟨false, eb⟩, t => coerceBase ab eb t
  | ⟨false, ab⟩, ⟨true,  eb⟩, t => (coerceBase ab eb t).map .inl
  | ⟨true,  ab⟩, ⟨true,  eb⟩, t =>
      if h : ab = eb then some (h ▸ t) else none
  | ⟨true,  _⟩,  ⟨false, _⟩,  _ => none

private def projectField {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} (target : String) :
    (fs : List (String × Bool × BaseTy)) →
    Term tsPrimSig pol m Γ (fieldsToRTy fs) →
    Option (Σ d : DataTy, Term tsPrimSig pol m Γ d.toRTy)
  | [], _ => none
  | (k, opt, b) :: rest, e =>
      if k == target then some ⟨⟨opt, b⟩, .fst e⟩
      else projectField target rest (.snd e)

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

private def elabNarrowBranch {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} {τ : RTy tsPrimSig}
    (ctx : Ctx Γ) (cond : RawExpr)
    (elabCond : ElabM (Term tsPrimSig pol m Γ .bool))
    (elabThn : ∀ {Γ'}, Ctx Γ' → ElabM (Term tsPrimSig pol m Γ' τ))
    (elabEls : ∀ {Γ'}, Ctx Γ' → ElabM (Term tsPrimSig pol m Γ' τ)) :
    ElabM (Term tsPrimSig pol m Γ τ) := do
  match findUndefNarrow ctx cond with
  | some ⟨vName, base, isEqUndef, mem⟩ =>
      let ctxVal := Ctx.cons vName (.val (.plain base)) ctx
      let ctxUndef := Ctx.cons "<undef>" (.val (.plain .bool)) ctx
      if isEqUndef then
        pure (.caseSum (.var mem) (← elabEls ctxVal) (← elabThn ctxUndef))
      else
        pure (.caseSum (.var mem) (← elabThn ctxVal) (← elabEls ctxUndef))
  | none =>
      pure (.ite (← elabCond) (← elabThn ctx) (← elabEls ctx))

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

mutual
  private def synthExpr {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
      (env : ElabEnv brands) (ctx : Ctx Γ) :
      (raw : RawExpr) → ElabM (Σ d : DataTy, Term tsPrimSig (projectPol brands) env.modName Γ d.toRTy)
    | .strLit s _   => pure ⟨.plain .str,  .lit (.str s)⟩
    | .bigLit n _   => pure ⟨.plain .big,  .lit (.big n)⟩
    | .boolLit b _  => pure ⟨.plain .bool, .litBool b⟩
    | .undefLit sp  =>
        fail env.fp "E_UNDEF_NEEDS_TYPE" "'undefined' requires an expected 'T | undefined' type." sp
    | .var name sp  =>
        match ctx.lookup name with
        | some ⟨.val d, mem⟩ => pure ⟨d, .var mem⟩
        | some ⟨.fn _, _⟩ =>
            fail env.fp "E_FIRST_ORDER" s!"Function '{name}' is first-order and cannot be used as a value." sp
        | _ => fail env.fp "E_UNKNOWN_VAR" s!"Unknown identifier '{name}'." sp
    | .un "!" a _ => do
        let t ← checkExpr env ctx (.plain .bool) a
        pure ⟨.plain .bool, .ite t (.litBool false) (.litBool true)⟩
    | .un "-" a _ => do
        let t ← checkExpr env ctx (.plain .big) a
        pure ⟨.plain .big, .prim1 .bigNeg t⟩
    | .un op _ sp => fail env.fp "E_UNSUPPORTED_OP" s!"Unsupported unary operator '{op}'." sp
    | .bin "&&" l r _ => do
        let lt ← checkExpr env ctx (.plain .bool) l
        let rt ← checkExpr env ctx (.plain .bool) r
        pure ⟨.plain .bool, .ite lt rt (.litBool false)⟩
    | .bin "||" l r _ => do
        let lt ← checkExpr env ctx (.plain .bool) l
        let rt ← checkExpr env ctx (.plain .bool) r
        pure ⟨.plain .bool, .ite lt (.litBool true) rt⟩
    | .bin "+" l r sp => do
        let ⟨dl, lt⟩ ← synthExpr env ctx l
        match dl, lt with
        | ⟨true, _⟩, _ => fail env.fp "E_TYPE_MISMATCH" "Cannot apply '+' to optional value." sp
        | ⟨false, b⟩, lt =>
            match unwrapTransparent b lt with
            | ⟨.str, ls⟩ =>
                let rs ← checkExpr env ctx (.plain .str) r
                pure ⟨.plain .str, .prim2 .strConcat ls rs⟩
            | ⟨.big, lb⟩ =>
                let rb ← checkExpr env ctx (.plain .big) r
                pure ⟨.plain .big, .prim2 .bigAdd lb rb⟩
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
          pure ⟨.plain .big, .prim2 aop lt rt⟩
        else if let some (cop, flip) := bigCmpOp? op then do
          let lt ← checkExpr env ctx (.plain .big) l
          let rt ← checkExpr env ctx (.plain .big) r
          pure ⟨.plain .bool, if flip then .pred2 cop rt lt else .pred2 cop lt rt⟩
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
            match unwrapTransparent b t with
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
            let res ← applyFnArgs env ctx sig.ret sig.params (.var mem) args sp
            pure ⟨sig.ret, res⟩
        | some ⟨.val d, _⟩ =>
            fail env.fp "E_NOT_CALLABLE" s!"Value '{fnName}' of type '{d.pretty}' is not callable." sp
        | _ => fail env.fp "E_UNKNOWN_FN" s!"Unknown function '{fnName}'." sp
    | .wrap bName arg sp =>
        match lookupAssoc env.tagScope bName with
        | some ⟨tag, car, .brand owner _⟩ =>
            if hIntro : (projectPol brands).canIntro tag env.modName = true then do
              let argT ← checkExpr env ctx (.plain car) arg
              pure ⟨.plain (.brand tag car), .wrap tag hIntro argT⟩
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
              let argT ← checkExpr env ctx (.plain (.brand tag car)) arg
              pure ⟨.plain car, .unwrap tag hElim argT⟩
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

  private def synthUndefCmp {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
      (env : ElabEnv brands) (ctx : Ctx Γ)
      (e : RawExpr) (isEq : Bool) (sp : Span) :
      ElabM (Σ d : DataTy, Term tsPrimSig (projectPol brands) env.modName Γ d.toRTy) := do
    let ⟨d, t⟩ ← synthExpr env ctx e
    match d, t with
    | ⟨true, _⟩, t =>
        pure ⟨.plain .bool, .caseSum t (.litBool (!isEq)) (.litBool isEq)⟩
    | ⟨false, b⟩, _ =>
        fail env.fp "E_TYPE_MISMATCH" s!"Cannot compare non-optional '{b.pretty}' to undefined." sp
  termination_by (sizeOf e, 1)

  private def synthEq {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
      (env : ElabEnv brands) (ctx : Ctx Γ)
      (l r : RawExpr) (negate : Bool) (sp : Span) :
      ElabM (Σ d : DataTy, Term tsPrimSig (projectPol brands) env.modName Γ d.toRTy) := do
    have := rawExpr_sizeOf_pos l
    have := rawExpr_sizeOf_pos r
    let ⟨dl, lt⟩ ← synthExpr env ctx l
    match dl, lt with
    | ⟨true, _⟩, _ =>
        fail env.fp "E_TYPE_MISMATCH" "Cannot use '===' / '!==' on optional values except against undefined." sp
    | ⟨false, b⟩, lt =>
        let eqTerm ← match unwrapTransparent b lt with
          | ⟨.str, ls⟩ => do
              let rs ← checkExpr env ctx (.plain .str) r
              pure (.pred2 .strEq ls rs)
          | ⟨.big, lb⟩ => do
              let rb ← checkExpr env ctx (.plain .big) r
              pure (.pred2 .bigEq lb rb)
          | ⟨.bool, lb⟩ => do
              let rb ← checkExpr env ctx (.plain .bool) r
              pure (.ite lb rb (.ite rb (.litBool false) (.litBool true)))
          | ⟨other, _⟩ =>
              fail env.fp "E_TYPE_MISMATCH" s!"Equality only supported on string, bigint, boolean; got '{other.pretty}'." sp
        let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
        pure ⟨.plain .bool, res⟩
  termination_by (sizeOf l + sizeOf r, 1)

  private def checkIte {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
      (env : ElabEnv brands) (ctx : Ctx Γ)
      (expected : DataTy) (c t e : RawExpr) :
      ElabM (Term tsPrimSig (projectPol brands) env.modName Γ expected.toRTy) :=
    have := rawExpr_sizeOf_pos c
    have := rawExpr_sizeOf_pos t
    have := rawExpr_sizeOf_pos e
    elabNarrowBranch ctx c
      (checkExpr env ctx (.plain .bool) c)
      (fun ctx' => checkExpr env ctx' expected t)
      (fun ctx' => checkExpr env ctx' expected e)
  termination_by (sizeOf c + sizeOf t + sizeOf e, 2)

  private def synthRecordFields {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
      (env : ElabEnv brands) (ctx : Ctx Γ) :
      (rawFs : List (String × RawExpr)) →
      ElabM (Σ fs : List (String × Bool × BaseTy),
        Term tsPrimSig (projectPol brands) env.modName Γ (fieldsToRTy fs))
    | [] => pure ⟨[], .lit .unit⟩
    | (k, rawE) :: rest => do
        let ⟨d, t⟩ ← synthExpr env ctx rawE
        let ⟨fs', t'⟩ ← synthRecordFields env ctx rest
        pure ⟨(k, d.opt, d.base) :: fs', .pair t t'⟩
  termination_by rawFs => (sizeOf rawFs, 0)

  private def checkExpr {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
      (env : ElabEnv brands) (ctx : Ctx Γ)
      (expected : DataTy) (raw : RawExpr) :
      ElabM (Term tsPrimSig (projectPol brands) env.modName Γ expected.toRTy) :=
    match expected, raw with
    | ⟨true, _⟩, .undefLit _ =>
        pure (.inr (.litBool false))
    | ⟨opt, .record expFs⟩, .obj rawFs sp => do
        let ⟨sorted, hSz⟩ ← checkValidRawFields env.fp rawFs sp
        if sorted.map (·.1) != expFs.map (·.1) then
          fail env.fp "E_FIELD_MISMATCH"
            s!"Object literal keys [{String.intercalate ", " (sorted.map (·.1))}] do not match expected [{String.intercalate ", " (expFs.map (·.1))}]." sp
        else
          have : sizeOf sorted < 1 + sizeOf rawFs + sizeOf sp := by rw [hSz]; omega
          let inner ← checkRecordFields env ctx expFs sorted sp
          let wrapOpt : (o : Bool) → Term tsPrimSig (projectPol brands) env.modName Γ (fieldsToRTy expFs) →
              Term tsPrimSig (projectPol brands) env.modName Γ (optRTy o (fieldsToRTy expFs))
            | false, t => t
            | true,  t => .inl t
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
    | .call _ _ sp | .wrap _ _ sp | .unwrap _ _ sp => sp

  private def checkRecordFields {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
      (env : ElabEnv brands) (ctx : Ctx Γ) :
      (expFs : List (String × Bool × BaseTy)) → (rawFs : List (String × RawExpr)) → Span →
      ElabM (Term tsPrimSig (projectPol brands) env.modName Γ (fieldsToRTy expFs))
    | [], [], _ => pure (.lit .unit)
    | (_, opt, b) :: restE, (_, rawE) :: restR, sp => do
        let v ← checkExpr env ctx ⟨opt, b⟩ rawE
        let r ← checkRecordFields env ctx restE restR sp
        pure (.pair v r)
    | _, _, sp => fail env.fp "E_FIELD_MISMATCH" "Record field count mismatch." sp
  termination_by _ rawFs _ => (sizeOf rawFs, 0)

  private def applyFnArgs {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
      (env : ElabEnv brands) (ctx : Ctx Γ) (ret : DataTy) :
      (ps : List DataTy) →
      Term tsPrimSig (projectPol brands) env.modName Γ (paramsToRTy ps ret.toRTy) →
      (args : List RawExpr) → Span →
      ElabM (Term tsPrimSig (projectPol brands) env.modName Γ ret.toRTy)
    | [], fnT, [], _ => pure fnT
    | p :: ps, fnT, a :: rest, sp => do
        let aT ← checkExpr env ctx p a
        applyFnArgs env ctx ret ps (.app fnT aT) rest sp
    | ps, _, args, sp =>
        fail env.fp "E_ARITY_MISMATCH" s!"Expected {ps.length} argument(s), got {args.length}." sp
  termination_by _ _ args _ => (sizeOf args, 0)
end

private def checkStmts {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx Γ)
    (ret : DataTy) (stmts : List RawStmt) (spFallback : Span) :
    ElabM (Term tsPrimSig (projectPol brands) env.modName Γ ret.toRTy) :=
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
      pure (termLetIn rhs body)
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

private def checkFnBody {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx Γ)
    (ret : DataTy) (body : List RawStmt) (sp : Span) :
    (ps : List (String × DataTy)) →
    ElabM (Term tsPrimSig (projectPol brands) env.modName Γ (paramsToRTy (ps.map (·.2)) ret.toRTy))
  | [] => checkStmts env ctx ret body sp
  | (pName, pTy) :: ps => do
      checkFreshBind env ctx pName sp
      let restT ← checkFnBody env (.cons pName (.val pTy) ctx) ret body sp ps
      pure (.lam restT)

/-! ## 4. Two-Pass Project Elaboration & `VerifiedProject` -/

private structure Pass1Mod where
  file          : RawFile
  depNames      : List Mod
  typeEnv       : List (String × DataTy)
  tagScope      : List (String × TagInfo)
  exportedTypes : List (String × DataTy)
  exportedTags  : List (String × TagInfo)

private def soundTsRuntimeImports : List String :=
  ["Brand", "Opaque", "Secret", "Shape", "boundary"]

private def soundTsTypeImports : List String :=
  ["Infer", "InferShape", "BrandValue", "OpaqueValue", "SecretValue"]

private def pass1File (prevMods : List Pass1Mod) (f : RawFile) :
    ElabM (Pass1Mod × List BrandMeta × List Tag) := do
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
  let mut p1Brands : List BrandMeta := []
  let mut p1SecretTags : List Tag := []
  for decl in f.decls do
    match decl with
    | .typeAlias exported name rawTy sp =>
        checkValidIdent f.filePath name sp
        -- Single companion alias `export type Foo = Infer<typeof Foo>` for a local brand/opaque/secret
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
    file := f, depNames := depNames, typeEnv := typeEnv, tagScope := tagScope,
    exportedTypes := exportedTypes, exportedTags := exportedTags
  }, p1Brands, p1SecretTags)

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

private def projectExport {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} (target : String) :
    (es : List (String × ExportSig)) →
    Term tsPrimSig pol m Γ (exportsToRTy es) →
    Option (Σ s : ExportSig, Term tsPrimSig pol m Γ s.toRTy)
  | [], _ => none
  | (k, s) :: rest, e =>
      if k == target then some ⟨s, .fst e⟩
      else projectExport target rest (.snd e)

private def wrapTopDecl {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    {es : List (String × ExportSig)}
    (exported : Bool) (name : String) (sig : ExportSig)
    (rhs : Term tsPrimSig pol m Γ sig.toRTy)
    (tail : Term tsPrimSig pol m (sig.toRTy :: Γ) (exportsToRTy es)) :
    Σ es' : List (String × ExportSig),
      Term tsPrimSig pol m Γ (exportsToRTy es') :=
  if exported then ⟨(name, sig) :: es, termLetIn rhs (.pair (.var .here) tail)⟩
  else ⟨es, termLetIn rhs tail⟩

private def elabDecls {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx Γ) :
    List RawDecl →
    ElabM (Σ es : List (String × ExportSig),
      Term tsPrimSig (projectPol brands) env.modName Γ (exportsToRTy es))
  | [] => pure ⟨[], .lit .unit⟩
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

private def bindImports {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx Γ) (remDecls : List RawDecl) :
    List (Mod × String × String × Span) →
    ElabM (Σ es : List (String × ExportSig),
      Term tsPrimSig (projectPol brands) env.modName Γ (exportsToRTy es))
  | [] => elabDecls env ctx remDecls
  | (depMod, imported, localName, sp) :: rest =>
      match ctx.lookup s!"<mod:{depMod}>" with
      | some ⟨.modRec depExps, mem⟩ =>
          match projectExport imported depExps (.var mem) with
          | some ⟨sig, rhs⟩ => do
              checkFreshBind env ctx localName sp
              match sig, rhs with
              | .val d, rhs =>
                  let ⟨es, body⟩ ← bindImports env (.cons localName (.val d) ctx) remDecls rest
                  pure ⟨es, termLetIn rhs body⟩
              | .fn f, rhs =>
                  let ⟨es, body⟩ ← bindImports env (.cons localName (.fn f) ctx) remDecls rest
                  pure ⟨es, termLetIn rhs body⟩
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

private def elabModule {brands : List BrandMeta}
    (prev : List (CheckedMod (projectPol brands))) (pm : Pass1Mod) :
    ElabM (CheckedMod (projectPol brands)) := do
  let depPairs ← pm.depNames.mapM fun depMod =>
    match prev.find? (fun cm => cm.base.modName == depMod) with
    | some cm => pure (depMod, cm.surface.exports)
    | none    => fail pm.file.filePath "E_UNKNOWN_MOD" s!"Dependency '{depMod}' not elaborated."
  let env : ElabEnv brands := {
    fp := pm.file.filePath, modName := pm.file.modName,
    typeEnv := pm.typeEnv, tagScope := pm.tagScope
  }
  let depCtx := buildDepCtx depPairs
  let valueImps : List (Mod × String × String × Span) :=
    pm.file.imports.foldl (fun acc imp =>
      if imp.kind == "sound-file" && !imp.typeOnly then
        acc ++ imp.names.map (fun n => (imp.resolvedMod, n.imported, n.localName, imp.span))
      else acc) []
  let ⟨modExports, bodyTerm⟩ ← bindImports env depCtx pm.file.decls valueImps
  pure {
    surface := {
      modName  := pm.file.modName
      filePath := pm.file.filePath
      exports  := modExports
      depNames := pm.depNames
    }
    impTys := depPairs.map (fun d => exportsToRTy d.2)
    body   := bodyTerm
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
  -- Pass 1: resolve Brand / Opaque / Secret & types in topological order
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
    let mut checkedList : List (CheckedMod (projectPol allBrands)) := []
    for pm in p1Mods do
      let cm ← elabModule checkedList pm
      checkedList := checkedList ++ [cm]
    match VerifiedProject.assemble allBrands hUniq checkedList with
    | .ok vp   => pure vp
    | .error e => fail "<project>" "E_LINK_MISMATCH" e
  else
    fail "<project>" "E_DUPLICATE_BRAND_TAG" "Duplicate Brand/Opaque tag declared in project."

end SoundTs
