/-
  SoundTs.Checker — Proof-Carrying Decidable Type & Safety Checker + PBT Coverage Checker
-/
import SoundTs.Syntax
import SoundTs.Semantics

namespace SoundTs

abbrev TyEnv := List (String × Ty)

/-! ## Decidable Type Well-Formedness -/

mutual
  /-- Verify a `Ty` has unique record/adt keys, non-empty ADTs, and only declared Brand names. -/
  def checkTy (schemas : List SchemaDecl) : Ty → Bool
    | .int | .str | .bool | .unit => true
    | .list elem => checkTy schemas elem
    | .record fields => noDupKeys fields && checkTyFields schemas fields
    | .adt variants => !variants.isEmpty && noDupKeys variants && checkTyFields schemas variants
    | .result okTy errTy => checkTy schemas okTy && checkTy schemas errTy
    | .brand name => hasSchemaName schemas name

  def checkTyFields (schemas : List SchemaDecl) : List (String × Ty) → Bool
    | [] => true
    | (_, t) :: rest => checkTy schemas t && checkTyFields schemas rest
end

theorem checkTyFields_mem {schemas : List SchemaDecl} {fs : List (String × Ty)}
    (h : checkTyFields schemas fs = true) {k : String} {t : Ty} (hmem : (k, t) ∈ fs) :
    checkTy schemas t = true := by
  induction fs with
  | nil => simp at hmem
  | cons hd tl ih =>
      rcases hd with ⟨k', t'⟩
      simp [checkTyFields] at h
      rw [List.mem_cons] at hmem
      rcases hmem with heq | htl
      · cases heq
        exact h.1
      · exact ih h.2 htl

mutual
  /-- Extending `schemas` preserves `checkTy` monotonicity. -/
  theorem checkTy_cons (s : SchemaDecl) (ss : List SchemaDecl) :
      ∀ (τ : Ty), checkTy ss τ = true → checkTy (s :: ss) τ = true
    | .int, _ | .str, _ | .bool, _ | .unit, _ => by simp [checkTy]
    | .list elem, h => by
        simp only [checkTy] at h ⊢
        exact checkTy_cons s ss elem h
    | .record fields, h => by
        simp only [checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, checkTyFields_cons s ss fields h.2⟩
    | .adt variants, h => by
        simp only [checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, checkTyFields_cons s ss variants h.2⟩
    | .result okTy errTy, h => by
        simp only [checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨checkTy_cons s ss okTy h.1, checkTy_cons s ss errTy h.2⟩
    | .brand name, h => by
        simp only [checkTy, hasSchemaName] at h ⊢
        cases hlu : lookupSchema ss name with
        | none => simp [hlu] at h
        | some _ =>
            by_cases heq : s.name = name
            · simp [lookupSchema, lookupSchemaWithRest, heq]
            · simp [lookupSchema, lookupSchemaWithRest, heq] at h ⊢
              exact h
  termination_by τ _ => τ.size
  decreasing_by
    all_goals (simp [Ty.size] <;> omega)

  theorem checkTyFields_cons (s : SchemaDecl) (ss : List SchemaDecl) :
      ∀ (fs : List (String × Ty)), checkTyFields ss fs = true → checkTyFields (s :: ss) fs = true
    | [], _ => by simp [checkTyFields]
    | (_, t) :: tl, h => by
        simp only [checkTyFields, Bool.and_eq_true] at h ⊢
        exact ⟨checkTy_cons s ss t h.1, checkTyFields_cons s ss tl h.2⟩
  termination_by fs _ => Ty.fieldsSize fs
  decreasing_by
    all_goals (simp [Ty.fieldsSize] <;> omega)
end

/-! ## Unary / Binary operator typing -/

def checkUnOp (op : UnOp) (argTy : Ty) : Option Ty :=
  match op, argTy with
  | .negInt, .int => some .int
  | .notBool, .bool => some .bool
  | .strLen, .str => some .int
  | _, _ => none

def checkBinOp (op : BinOp) (lhsTy rhsTy : Ty) : Option Ty :=
  match op, lhsTy, rhsTy with
  | .add, .int, .int => some .int
  | .sub, .int, .int => some .int
  | .mul, .int, .int => some .int
  | .strConcat, .str, .str => some .str
  | .eqInt, .int, .int => some .bool
  | .eqStr, .str, .str => some .bool
  | .eqBool, .bool, .bool => some .bool
  | .ltInt, .int, .int => some .bool
  | .andBool, .bool, .bool => some .bool
  | .orBool, .bool, .bool => some .bool
  | .safeDiv, .int, .int => some (.result .int .str)
  | _, _, _ => none

/-! ## Decidable Expression Type Checker (Rejects all Dirty TS constructs) -/

mutual
  /-- Type-check `e` in `prog` and `Γ`, rejecting all Dirty TS constructs (`none`). -/
  def checkExpr (prog : Program) (Γ : TyEnv) (e : Expr) : Option Ty :=
    match e with
    | .intLit _ => some .int
    | .strLit _ => some .str
    | .boolLit _ => some .bool
    | .unitLit => some .unit
    | .var x => lookupAssoc Γ x
    | .letConst x annTy rhs body =>
        if checkTy prog.schemas annTy then
          match checkExpr prog Γ rhs with
          | some rhsTy =>
              if rhsTy == annTy then checkExpr prog ((x, annTy) :: Γ) body
              else none
          | none => none
        else none
    | .unOp op arg =>
        match checkExpr prog Γ arg with
        | some argTy => checkUnOp op argTy
        | none => none
    | .binOp op lhs rhs =>
        match checkExpr prog Γ lhs, checkExpr prog Γ rhs with
        | some lTy, some rTy => checkBinOp op lTy rTy
        | _, _ => none
    | .ifElse cond thenBr elseBr =>
        match checkExpr prog Γ cond with
        | some .bool =>
            match checkExpr prog Γ thenBr, checkExpr prog Γ elseBr with
            | some t1, some t2 => if t1 == t2 then some t1 else none
            | _, _ => none
        | _ => none
    | .recordLit fields =>
        if noDupKeys fields then
          match checkRecordFields prog Γ fields with
          | some ftys => some (.record ftys)
          | none => none
        else none
    | .fieldGet target field =>
        match checkExpr prog Γ target with
        | some (.record ftys) => lookupAssoc ftys field
        | _ => none
    | .adtCtor tag payload adtTy =>
        if checkTy prog.schemas adtTy then
          match adtTy with
          | .adt variants =>
              match lookupAssoc variants tag, checkExpr prog Γ payload with
              | some payloadTy, some actualTy =>
                  if actualTy == payloadTy then some adtTy else none
              | _, _ => none
          | _ => none
        else none
    | .switch scrut cases =>
        match checkExpr prog Γ scrut with
        | some (.adt variants) => checkSwitchBody prog Γ variants cases
        | _ => none
    | .ok val errTy =>
        if checkTy prog.schemas errTy then
          match checkExpr prog Γ val with
          | some okTy => some (.result okTy errTy)
          | none => none
        else none
    | .err val okTy =>
        if checkTy prog.schemas okTy then
          match checkExpr prog Γ val with
          | some errTy => some (.result okTy errTy)
          | none => none
        else none
    | .matchResult scrut okVar okBr errVar errBr =>
        match checkExpr prog Γ scrut with
        | some (.result okTy errTy) =>
            match checkExpr prog ((okVar, okTy) :: Γ) okBr,
                  checkExpr prog ((errVar, errTy) :: Γ) errBr with
            | some t1, some t2 => if t1 == t2 then some t1 else none
            | _, _ => none
        | _ => none
    | .schemaDecode schemaName raw =>
        match lookupSchema prog.schemas schemaName, checkExpr prog Γ raw with
        | some decl, some rawTy =>
            if rawTy == decl.baseTy then some (.result (.brand schemaName) .str) else none
        | _, _ => none
    | .brandUnwrap target =>
        match checkExpr prog Γ target with
        | some (.brand schemaName) =>
            match lookupSchema prog.schemas schemaName with
            | some decl => some decl.baseTy
            | none => none
        | _ => none
    | .listLit elemTy elems =>
        if checkTy prog.schemas elemTy then
          if checkListElems prog Γ elemTy elems then some (.list elemTy) else none
        else none
    | .listMap xs elemVar body =>
        match checkExpr prog Γ xs with
        | some (.list elemTy) =>
            match checkExpr prog ((elemVar, elemTy) :: Γ) body with
            | some outTy => some (.list outTy)
            | none => none
        | _ => none
    | .listFilter xs elemVar pred =>
        match checkExpr prog Γ xs with
        | some (.list elemTy) =>
            match checkExpr prog ((elemVar, elemTy) :: Γ) pred with
            | some .bool => some (.list elemTy)
            | _ => none
        | _ => none
    | .listReduce xs init accVar elemVar body =>
        match checkExpr prog Γ xs, checkExpr prog Γ init with
        | some (.list elemTy), some accTy =>
            match checkExpr prog ((elemVar, elemTy) :: (accVar, accTy) :: Γ) body with
            | some nextTy => if nextTy == accTy then some accTy else none
            | none => none
        | _, _ => none
    | .callFunc fnName args =>
        match lookupFunc prog.funcs fnName with
        | some f =>
            if checkArgList prog Γ args f.params then some f.retTy else none
        | none => none
    -- All Dirty TS constructs are unconditionally rejected
    | .throwExpr _ => none
    | .whileLoop _ _ => none
    | .mutateHeap _ _ => none
    | .readHeap _ => none
    | .impureGlobal _ => none
    | .unsafeCast _ _ => none
    | .forgeBrand _ _ => none
    | .switchWithDefault _ _ _ => none

  def checkRecordFields (prog : Program) (Γ : TyEnv) :
      List (String × Expr) → Option (List (String × Ty))
    | [] => some []
    | (k, e) :: rest =>
        match checkExpr prog Γ e, checkRecordFields prog Γ rest with
        | some t, some ts => some ((k, t) :: ts)
        | _, _ => none

  def checkSwitchBody (prog : Program) (Γ : TyEnv) (variants : List (String × Ty)) :
      List (String × String × Expr) → Option Ty
    | [] => none
    | (t0, b0, e0) :: rest =>
        if !variants.isEmpty && noDupKeys variants && noDupKeys ((t0, b0, e0) :: rest) &&
            variants.all (fun v => hasKey ((t0, b0, e0) :: rest) v.1) then
          match lookupAssoc variants t0 with
          | none => none
          | some pty0 =>
              match checkExpr prog ((b0, pty0) :: Γ) e0 with
              | none => none
              | some resTy =>
                  if checkSwitchCases prog Γ variants resTy rest then some resTy else none
        else none

  def checkSwitchCases (prog : Program) (Γ : TyEnv) (variants : List (String × Ty))
      (expectedTy : Ty) : List (String × String × Expr) → Bool
    | [] => true
    | (tag, binder, body) :: rest =>
        match lookupAssoc variants tag with
        | none => false
        | some payloadTy =>
            (checkExpr prog ((binder, payloadTy) :: Γ) body == some expectedTy) &&
              checkSwitchCases prog Γ variants expectedTy rest

  def checkListElems (prog : Program) (Γ : TyEnv) (elemTy : Ty) : List Expr → Bool
    | [] => true
    | e :: es => (checkExpr prog Γ e == some elemTy) && checkListElems prog Γ elemTy es

  def checkArgList (prog : Program) (Γ : TyEnv) : List Expr → List (String × Ty) → Bool
    | [], [] => true
    | e :: es, (_, pTy) :: ps => (checkExpr prog Γ e == some pTy) && checkArgList prog Γ es ps
    | _, _ => false
end

/-! ## Module DAG Checkers -/

/-- Validate schema declarations in stack order (no duplicates, non-cyclic DAG, pure bool predicates). -/
def checkSchemas : List SchemaDecl → Bool
  | [] => true
  | s :: rest =>
      !hasSchemaName rest s.name &&
        checkTy rest s.baseTy &&
        (checkExpr { schemas := rest, funcs := [] } [(s.param, s.baseTy)] s.pred == some .bool) &&
        checkSchemas rest

/-- Validate function declarations in stack order (no duplicates, non-cyclic DAG, matching return types). -/
def checkFuncs (schemas : List SchemaDecl) : List FuncDecl → Bool
  | [] => true
  | f :: rest =>
      !hasFuncName rest f.name &&
        noDupKeys f.params &&
        f.params.all (fun p => checkTy schemas p.2) &&
        checkTy schemas f.retTy &&
        (checkExpr { schemas := schemas, funcs := rest } f.params f.body == some f.retTy) &&
        checkFuncs schemas rest

/-- Top-level program verifier. -/
def checkProgram (prog : Program) : Bool :=
  checkSchemas prog.schemas && checkFuncs prog.schemas prog.funcs

/-! ## PBT Coverage Checker -/

structure PbtEntry where
  targetFunc : String
  seed       : Nat
  usesMock   : Bool
  numRuns    : Nat
  inputs     : List (List Val)
  deriving Repr

abbrev PbtSuite := List PbtEntry

/-- Verify every exported function in `prog` has a mock-free, positive-run deterministic-seed PBT entry. -/
def checkPbtCoverage (prog : Program) (suite : PbtSuite) : Bool :=
  prog.funcs.all fun f =>
    !f.exported || suite.any fun entry =>
      (entry.targetFunc == f.name) && !entry.usesMock && decide (0 < entry.numRuns)

end SoundTs
