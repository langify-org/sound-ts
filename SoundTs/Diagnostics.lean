/-
  SoundTs.Diagnostics — Proof-Carrying Multi-Error Linter (`diagnoseProgram`)
  Zero `sorry` / Zero Custom Axioms

  Theorem 12a (`diagnoseProgram_empty_iff`): `diagnoseProgram prog = [] ↔ checkProgram prog = true`
  Theorem 12b (`soundness_of_zero_diagnostics`): Zero diagnostics implies full Core soundness & non-interference
-/
import SoundTs.MetaTheory

namespace SoundTs

inductive DiagCode where
  | DuplicateSchema
  | InvalidSchemaBaseTy
  | InvalidSchemaPred
  | DuplicateFfi
  | InvalidFfiParamNames
  | InvalidFfiBoundaryTy
  | DuplicateFunc
  | InvalidFuncParamNames
  | InvalidFuncTy
  | ForbiddenThrow
  | ForbiddenWhile
  | ForbiddenMutation
  | ForbiddenReadHeap
  | ForbiddenImpureGlobal
  | ForbiddenUnsafeCast
  | ForbiddenForgeBrand
  | ForbiddenSwitchDefault
  | UncheckedSafeIntArith
  | SafeIntOutOfRange
  | ClosureLayerViolation
  | CoreUsesEffect
  | CoreCallsFfi
  | CoreCallsShell
  | CycleOrForwardCall
  | UnknownFunc
  | UnknownFfi
  | UnknownSchema
  | UnknownVar
  | NonExhaustiveSwitch
  | DuplicateKey
  | TypeMismatch
  deriving Repr, BEq, DecidableEq

structure Diagnostic where
  code     : DiagCode
  declKind : String
  declName : String
  span     : Option SourceSpan
  message  : String
  deriving Repr, BEq

private def mkDiag (code : DiagCode) (declKind declName : String)
    (span : Option SourceSpan) (message : String) : Diagnostic :=
  { code, declKind, declName, span, message }

private def guardNonEmpty (ok : Bool) (diags : List Diagnostic) (fallback : Diagnostic) : List Diagnostic :=
  if ok then [] else if diags.isEmpty then [fallback] else diags

private theorem guardNonEmpty_eq_nil_iff (ok : Bool) (diags : List Diagnostic) (fallback : Diagnostic) :
    guardNonEmpty ok diags fallback = [] ↔ ok = true := by
  cases ok <;> cases diags <;> simp [guardNonEmpty]

private theorem append_eq_nil_iff {α : Type} (xs ys : List α) :
    xs ++ ys = [] ↔ xs = [] ∧ ys = [] :=
  List.append_eq_nil_iff

/-! ## Granular Expression Diagnostic Collector -/

mutual
  /-- Recursively collect ALL static errors / Dirty TS patterns / layer violations inside `e`. -/
  def diagnoseExpr (declKind declName : String) (span : Option SourceSpan)
      (layer : Layer) (fullFuncs : List FuncDecl) (prog : Program) (Γ : TyEnv) : Expr → List Diagnostic
    | .intLit _ | .strLit _ | .boolLit _ | .unitLit => []
    | .safeIntLit n =>
        if inSafeIntRange n then []
        else [mkDiag .SafeIntOutOfRange declKind declName span
          s!"safe integer literal '{n}' outside 53-bit IEEE-754 range (±(2^53 - 1))"]
    | .var x =>
        match lookupAssoc Γ x with
        | some _ => []
        | none => [mkDiag .UnknownVar declKind declName span s!"unbound variable '{x}'"]
    | .letConst x annTy rhs body =>
        let tyD := if checkTy (allowEffectOfLayer layer) prog.schemas annTy then []
                   else [mkDiag .TypeMismatch declKind declName span s!"invalid type annotation for '{x}'"]
        let rhsD := diagnoseExpr declKind declName span layer fullFuncs prog Γ rhs
        let mismatchD :=
          match checkExpr layer prog Γ rhs with
          | some rhsTy =>
              if subTy rhsTy annTy then []
              else [mkDiag .TypeMismatch declKind declName span s!"type mismatch on let '{x}'"]
          | none => []
        let bodyD := diagnoseExpr declKind declName span layer fullFuncs prog ((x, annTy) :: Γ) body
        tyD ++ rhsD ++ mismatchD ++ bodyD
    | .intToSafeInt arg =>
        let argD := diagnoseExpr declKind declName span layer fullFuncs prog Γ arg
        let tyD :=
          match checkExpr layer prog Γ arg with
          | some .int => []
          | some _ => [mkDiag .TypeMismatch declKind declName span "intToSafeInt expects bigint (Int) argument"]
          | none => []
        argD ++ tyD
    | .unOp op arg =>
        let argD := diagnoseExpr declKind declName span layer fullFuncs prog Γ arg
        let opD :=
          match checkExpr layer prog Γ arg with
          | some argTy =>
              if (checkUnOp op argTy).isSome then []
              else [mkDiag .TypeMismatch declKind declName span "invalid unary operator operand type"]
          | none => []
        argD ++ opD
    | .binOp op lhs rhs =>
        let lD := diagnoseExpr declKind declName span layer fullFuncs prog Γ lhs
        let rD := diagnoseExpr declKind declName span layer fullFuncs prog Γ rhs
        let opD :=
          match checkExpr layer prog Γ lhs, checkExpr layer prog Γ rhs with
          | some lTy, some rTy =>
              if (checkBinOp op lTy rTy).isSome then []
              else [mkDiag .TypeMismatch declKind declName span "invalid binary operator operand types"]
          | _, _ => []
        lD ++ rD ++ opD
    | .ifElse cond thenBr elseBr =>
        diagnoseExpr declKind declName span layer fullFuncs prog Γ cond ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ thenBr ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ elseBr
    | .recordLit fields =>
        let dupD := if noDupKeys fields then []
                    else [mkDiag .DuplicateKey declKind declName span "duplicate field in record literal"]
        dupD ++ diagnoseRecordFields declKind declName span layer fullFuncs prog Γ fields
    | .fieldGet target field =>
        let tD := diagnoseExpr declKind declName span layer fullFuncs prog Γ target
        let fD :=
          match checkExpr layer prog Γ target with
          | some (.record ftys) =>
              if (lookupAssoc ftys field).isSome then []
              else [mkDiag .TypeMismatch declKind declName span s!"missing field '{field}' on record"]
          | some _ => [mkDiag .TypeMismatch declKind declName span s!"field access '.{field}' on non-record"]
          | none => []
        tD ++ fD
    | .adtCtor tag payload adtTy =>
        let tyD := if checkTy (allowEffectOfLayer layer) prog.schemas adtTy then []
                   else [mkDiag .TypeMismatch declKind declName span s!"invalid ADT type on tag '{tag}'"]
        let pD := diagnoseExpr declKind declName span layer fullFuncs prog Γ payload
        tyD ++ pD
    | .switch scrut cases =>
        let sD := diagnoseExpr declKind declName span layer fullFuncs prog Γ scrut
        let covD :=
          match checkExpr layer prog Γ scrut with
          | some (.adt variants) =>
              let missing := (variants.filter (fun v => !hasKey cases v.1)).map Prod.fst
              let dupD := if noDupKeys cases then []
                          else [mkDiag .DuplicateKey declKind declName span "duplicate switch case tag"]
              let missD := if variants.isEmpty || missing.isEmpty then []
                           else [mkDiag .NonExhaustiveSwitch declKind declName span
                             s!"non-exhaustive switch (missing cases: {String.intercalate ", " missing})"]
              dupD ++ missD ++ diagnoseSwitchCases declKind declName span layer fullFuncs prog Γ variants cases
          | some _ => [mkDiag .TypeMismatch declKind declName span "switch scrutinee is not an ADT"]
          | none => diagnoseSwitchCaseBodies declKind declName span layer fullFuncs prog Γ cases
        sD ++ covD
    | .optNone elemTy =>
        if checkTy (allowEffectOfLayer layer) prog.schemas elemTy then []
        else [mkDiag .TypeMismatch declKind declName span "invalid element type on None"]
    | .optSome val =>
        diagnoseExpr declKind declName span layer fullFuncs prog Γ val
    | .matchOpt scrut someVar someBr noneBr =>
        let sD := diagnoseExpr declKind declName span layer fullFuncs prog Γ scrut
        match checkExpr layer prog Γ scrut with
        | some (.option elemTy) =>
            sD ++
            diagnoseExpr declKind declName span layer fullFuncs prog ((someVar, elemTy) :: Γ) someBr ++
            diagnoseExpr declKind declName span layer fullFuncs prog Γ noneBr
        | some _ =>
            sD ++
            [mkDiag .TypeMismatch declKind declName span "matchOpt scrutinee is not an Option"] ++
            diagnoseExpr declKind declName span layer fullFuncs prog Γ someBr ++
            diagnoseExpr declKind declName span layer fullFuncs prog Γ noneBr
        | none =>
            sD ++
            diagnoseExpr declKind declName span layer fullFuncs prog Γ someBr ++
            diagnoseExpr declKind declName span layer fullFuncs prog Γ noneBr
    | .ok val errTy =>
        let tyD := if checkTy (allowEffectOfLayer layer) prog.schemas errTy then []
                   else [mkDiag .TypeMismatch declKind declName span "invalid error type on Ok"]
        tyD ++ diagnoseExpr declKind declName span layer fullFuncs prog Γ val
    | .err val okTy =>
        let tyD := if checkTy (allowEffectOfLayer layer) prog.schemas okTy then []
                   else [mkDiag .TypeMismatch declKind declName span "invalid ok type on Err"]
        tyD ++ diagnoseExpr declKind declName span layer fullFuncs prog Γ val
    | .matchResult scrut okVar okBr errVar errBr =>
        let sD := diagnoseExpr declKind declName span layer fullFuncs prog Γ scrut
        match checkExpr layer prog Γ scrut with
        | some (.result okTy errTy) =>
            sD ++
            diagnoseExpr declKind declName span layer fullFuncs prog ((okVar, okTy) :: Γ) okBr ++
            diagnoseExpr declKind declName span layer fullFuncs prog ((errVar, errTy) :: Γ) errBr
        | _ =>
            sD ++
            diagnoseExpr declKind declName span layer fullFuncs prog Γ okBr ++
            diagnoseExpr declKind declName span layer fullFuncs prog Γ errBr
    | .schemaDecode schemaName raw =>
        let sD := if (lookupSchema prog.schemas schemaName).isSome then []
                  else [mkDiag .UnknownSchema declKind declName span s!"unknown schema '{schemaName}'"]
        sD ++ diagnoseExpr declKind declName span layer fullFuncs prog Γ raw
    | .brandUnwrap target =>
        diagnoseExpr declKind declName span layer fullFuncs prog Γ target
    | .listLit elemTy elems =>
        let tyD := if checkTy (allowEffectOfLayer layer) prog.schemas elemTy then []
                   else [mkDiag .TypeMismatch declKind declName span "invalid list element type"]
        tyD ++ diagnoseExprList declKind declName span layer fullFuncs prog Γ elems
    | .listMap xs elemVar body =>
        let xD := diagnoseExpr declKind declName span layer fullFuncs prog Γ xs
        match checkExpr layer prog Γ xs with
        | some (.list elemTy) => xD ++ diagnoseExpr declKind declName span layer fullFuncs prog ((elemVar, elemTy) :: Γ) body
        | _ => xD ++ diagnoseExpr declKind declName span layer fullFuncs prog Γ body
    | .listFilter xs elemVar pred =>
        let xD := diagnoseExpr declKind declName span layer fullFuncs prog Γ xs
        match checkExpr layer prog Γ xs with
        | some (.list elemTy) => xD ++ diagnoseExpr declKind declName span layer fullFuncs prog ((elemVar, elemTy) :: Γ) pred
        | _ => xD ++ diagnoseExpr declKind declName span layer fullFuncs prog Γ pred
    | .listReduce xs init accVar elemVar body =>
        let xD := diagnoseExpr declKind declName span layer fullFuncs prog Γ xs
        let iD := diagnoseExpr declKind declName span layer fullFuncs prog Γ init
        match checkExpr layer prog Γ xs, checkExpr layer prog Γ init with
        | some (.list elemTy), some accTy =>
            xD ++ iD ++ diagnoseExpr declKind declName span layer fullFuncs prog ((elemVar, elemTy) :: (accVar, accTy) :: Γ) body
        | _, _ => xD ++ iD
    | .callFunc fnName args =>
        let argsD := diagnoseExprList declKind declName span layer fullFuncs prog Γ args
        let callD :=
          match lookupFunc prog.funcs fnName with
          | some f =>
              match layer, f.layer with
              | .core, .shell =>
                  [mkDiag .CoreCallsShell declKind declName span
                    s!"pure core cannot call shell function '{fnName}'"]
              | _, _ => []
          | none =>
              match lookupFunc fullFuncs fnName with
              | some _ =>
                  [mkDiag .CycleOrForwardCall declKind declName span
                    s!"recursive or forward call to '{fnName}' violates DAG termination"]
              | none =>
                  [mkDiag .UnknownFunc declKind declName span s!"unknown function '{fnName}'"]
        callD ++ argsD
    | .lam isShell params retTy body =>
        let layerD :=
          if layer == .core && isShell then
            [mkDiag .ClosureLayerViolation declKind declName span "pure core cannot construct shell closure"]
          else []
        let lamLayer := if isShell then Layer.shell else Layer.core
        let allowEff := allowEffectOfLayer lamLayer
        let paramNameD :=
          if noDupKeys params then []
          else [mkDiag .InvalidFuncParamNames declKind declName span "duplicate parameter name in lambda"]
        let tyD :=
          if params.all (fun p => checkTy allowEff prog.schemas p.2) &&
              checkTy allowEff prog.schemas retTy then []
          else [mkDiag .InvalidFuncTy declKind declName span "invalid parameter or return type in lambda"]
        let lamProg : Program := if isShell then prog else { schemas := prog.schemas, ffis := [], funcs := prog.funcs }
        let bodyD := diagnoseExpr declKind declName span lamLayer fullFuncs lamProg (params ++ Γ) body
        let retD :=
          match checkExpr lamLayer lamProg (params ++ Γ) body with
          | some bodyTy =>
              if subTy bodyTy retTy then []
              else [mkDiag .TypeMismatch declKind declName span "lambda body type does not match return type"]
          | none => []
        layerD ++ paramNameD ++ tyD ++ bodyD ++ retD
    | .callClosure callee args =>
        let calD := diagnoseExpr declKind declName span layer fullFuncs prog Γ callee
        let argsD := diagnoseExprList declKind declName span layer fullFuncs prog Γ args
        let extraD :=
          match checkExpr layer prog Γ callee with
          | some (.fn isShell _ _) =>
              match layer, isShell with
              | .core, true =>
                  [mkDiag .ClosureLayerViolation declKind declName span "pure core cannot call shell closure"]
              | _, _ => []
          | some _ => [mkDiag .TypeMismatch declKind declName span "callClosure target is not a function"]
          | none => []
        calD ++ argsD ++ extraD
    -- Effect & FFI constructs
    | .effectSucceed val _ =>
        let layerD := match layer with
          | .core => [mkDiag .CoreUsesEffect declKind declName span "pure core cannot use Effect.succeed"]
          | .shell => []
        layerD ++ diagnoseExpr declKind declName span .shell fullFuncs prog Γ val
    | .effectFail errExpr _ =>
        let layerD := match layer with
          | .core => [mkDiag .CoreUsesEffect declKind declName span "pure core cannot use Effect.fail"]
          | .shell => []
        layerD ++ diagnoseExpr declKind declName span .shell fullFuncs prog Γ errExpr
    | .effectBind eff varName cont =>
        let layerD := match layer with
          | .core => [mkDiag .CoreUsesEffect declKind declName span "pure core cannot use Effect.flatMap"]
          | .shell => []
        let eD := diagnoseExpr declKind declName span .shell fullFuncs prog Γ eff
        let contΓ :=
          match checkExpr .shell prog Γ eff with
          | some (.effect aTy _) => (varName, aTy) :: Γ
          | _ => Γ
        layerD ++ eD ++ diagnoseExpr declKind declName span .shell fullFuncs prog contΓ cont
    | .effectCatch eff errVar handler =>
        let layerD := match layer with
          | .core => [mkDiag .CoreUsesEffect declKind declName span "pure core cannot use Effect.catchAll"]
          | .shell => []
        let eD := diagnoseExpr declKind declName span .shell fullFuncs prog Γ eff
        let hΓ :=
          match checkExpr .shell prog Γ eff with
          | some (.effect _ eTy) => (errVar, eTy) :: Γ
          | _ => Γ
        layerD ++ eD ++ diagnoseExpr declKind declName span .shell fullFuncs prog hΓ handler
    | .ffiCall ffiName args =>
        let layerD := match layer with
          | .core => [mkDiag .CoreCallsFfi declKind declName span s!"pure core cannot call FFI '{ffiName}'"]
          | .shell =>
              if (lookupFfi prog.ffis ffiName).isSome then []
              else [mkDiag .UnknownFfi declKind declName span s!"unknown FFI declaration '{ffiName}'"]
        layerD ++ diagnoseExprList declKind declName span layer fullFuncs prog Γ args
    -- Dirty TS constructs
    | .throwExpr msg =>
        [mkDiag .ForbiddenThrow declKind declName span s!"forbidden throw expression ('{msg}')"]
    | .whileLoop cond body =>
        [mkDiag .ForbiddenWhile declKind declName span "forbidden unbounded while loop"] ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ cond ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ body
    | .mutateHeap key val =>
        [mkDiag .ForbiddenMutation declKind declName span s!"forbidden mutable state / heap mutation ('{key}')"] ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ val
    | .readHeap key =>
        [mkDiag .ForbiddenReadHeap declKind declName span s!"forbidden mutable heap read ('{key}')"]
    | .impureGlobal key =>
        [mkDiag .ForbiddenImpureGlobal declKind declName span s!"forbidden impure ambient global '{key}'"]
    | .unsafeCast target _ =>
        [mkDiag .ForbiddenUnsafeCast declKind declName span "forbidden unsafe 'as' type cast"] ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ target
    | .forgeBrand schemaName raw =>
        [mkDiag .ForbiddenForgeBrand declKind declName span s!"forbidden unverified Brand coercion for '{schemaName}'"] ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ raw
    | .switchWithDefault scrut cases d =>
        [mkDiag .ForbiddenSwitchDefault declKind declName span "forbidden non-exhaustive 'default' switch branch"] ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ scrut ++
        diagnoseSwitchCaseBodies declKind declName span layer fullFuncs prog Γ cases ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ d
    | .uncheckedSafeIntArith op lhs rhs =>
        [mkDiag .UncheckedSafeIntArith declKind declName span
          s!"unguarded 53-bit number arithmetic ('{op}') is forbidden; use safeAdd/safeSub/safeMul/safeDiv53 or bigint"] ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ lhs ++
        diagnoseExpr declKind declName span layer fullFuncs prog Γ rhs

  def diagnoseRecordFields (declKind declName : String) (span : Option SourceSpan)
      (layer : Layer) (fullFuncs : List FuncDecl) (prog : Program) (Γ : TyEnv) :
      List (String × Expr) → List Diagnostic
    | [] => []
    | (_, e) :: rest =>
        diagnoseExpr declKind declName span layer fullFuncs prog Γ e ++
        diagnoseRecordFields declKind declName span layer fullFuncs prog Γ rest

  def diagnoseSwitchCaseBodies (declKind declName : String) (span : Option SourceSpan)
      (layer : Layer) (fullFuncs : List FuncDecl) (prog : Program) (Γ : TyEnv) :
      List (String × String × Expr) → List Diagnostic
    | [] => []
    | (_, _, body) :: rest =>
        diagnoseExpr declKind declName span layer fullFuncs prog Γ body ++
        diagnoseSwitchCaseBodies declKind declName span layer fullFuncs prog Γ rest

  def diagnoseSwitchCases (declKind declName : String) (span : Option SourceSpan)
      (layer : Layer) (fullFuncs : List FuncDecl) (prog : Program) (Γ : TyEnv)
      (variants : List (String × Ty)) : List (String × String × Expr) → List Diagnostic
    | [] => []
    | (tag, binder, body) :: rest =>
        let bodyD :=
          match lookupAssoc variants tag with
          | some payloadTy => diagnoseExpr declKind declName span layer fullFuncs prog ((binder, payloadTy) :: Γ) body
          | none =>
              [mkDiag .TypeMismatch declKind declName span s!"unknown switch case tag '{tag}'"] ++
              diagnoseExpr declKind declName span layer fullFuncs prog Γ body
        bodyD ++ diagnoseSwitchCases declKind declName span layer fullFuncs prog Γ variants rest

  def diagnoseExprList (declKind declName : String) (span : Option SourceSpan)
      (layer : Layer) (fullFuncs : List FuncDecl) (prog : Program) (Γ : TyEnv) :
      List Expr → List Diagnostic
    | [] => []
    | e :: es =>
        diagnoseExpr declKind declName span layer fullFuncs prog Γ e ++
        diagnoseExprList declKind declName span layer fullFuncs prog Γ es
end

/-! ## Declaration & Program Diagnostic Collectors -/

def diagnoseSchemas : List SchemaDecl → List Diagnostic
  | [] => []
  | s :: rest =>
      let ok := !hasSchemaName rest s.name &&
                checkDataTy rest s.baseTy &&
                (checkExpr .core { schemas := rest, ffis := [], funcs := [] } [(s.param, s.baseTy)] s.pred == some .bool)
      let dupD := if !hasSchemaName rest s.name then []
                  else [mkDiag .DuplicateSchema "schema" s.name s.span s!"duplicate schema '{s.name}'"]
      let baseD := if checkDataTy rest s.baseTy then []
                   else [mkDiag .InvalidSchemaBaseTy "schema" s.name s.span s!"invalid base type in schema '{s.name}'"]
      let bodyD := diagnoseExpr "schema" s.name s.span .core [] { schemas := rest, ffis := [], funcs := [] } [(s.param, s.baseTy)] s.pred
      let fallback := mkDiag .InvalidSchemaPred "schema" s.name s.span s!"schema '{s.name}' predicate must be well-typed boolean"
      guardNonEmpty ok (dupD ++ baseD ++ bodyD) fallback ++ diagnoseSchemas rest

def diagnoseFfis (schemas : List SchemaDecl) : List FfiDecl → List Diagnostic
  | [] => []
  | d :: rest =>
      let ok := !hasFfiName rest d.name &&
                noDupKeys d.params &&
                d.params.all (fun p => checkDataTy schemas p.2) &&
                checkDataTy schemas d.okTy &&
                checkDataTy schemas d.errTy
      let dupD := if !hasFfiName rest d.name then []
                  else [mkDiag .DuplicateFfi "ffi" d.name d.span s!"duplicate FFI declaration '{d.name}'"]
      let paramD := if noDupKeys d.params then []
                    else [mkDiag .InvalidFfiParamNames "ffi" d.name d.span s!"duplicate parameter name in FFI '{d.name}'"]
      let fallback := mkDiag .InvalidFfiBoundaryTy "ffi" d.name d.span s!"invalid boundary type in FFI '{d.name}' (must be pure serializable types)"
      guardNonEmpty ok (dupD ++ paramD) fallback ++ diagnoseFfis schemas rest

def diagnoseFuncs (schemas : List SchemaDecl) (ffis : List FfiDecl) (fullFuncs : List FuncDecl) :
    List FuncDecl → List Diagnostic
  | [] => []
  | f :: rest =>
      let allowEff := allowEffectOfLayer f.layer
      let bodyProg : Program :=
        match f.layer with
        | .core => { schemas := schemas, ffis := [], funcs := rest }
        | .shell => { schemas := schemas, ffis := ffis, funcs := rest }
      let bodyOk :=
        match checkExpr f.layer bodyProg f.params f.body with
        | some bodyTy => subTy bodyTy f.retTy
        | none => false
      let ok := !hasFuncName rest f.name &&
                noDupKeys f.params &&
                f.params.all (fun p => checkTy allowEff schemas p.2) &&
                checkTy allowEff schemas f.retTy &&
                bodyOk
      let dupD := if !hasFuncName rest f.name then []
                  else [mkDiag .DuplicateFunc "func" f.name f.span s!"duplicate function '{f.name}'"]
      let paramD := if noDupKeys f.params then []
                    else [mkDiag .InvalidFuncParamNames "func" f.name f.span s!"duplicate parameter name in '{f.name}'"]
      let tyD := if f.params.all (fun p => checkTy allowEff schemas p.2) && checkTy allowEff schemas f.retTy then []
                 else [mkDiag .InvalidFuncTy "func" f.name f.span s!"invalid parameter or return type in '{f.name}' for layer '{repr f.layer}'"]
      let bodyD := diagnoseExpr "func" f.name f.span f.layer fullFuncs bodyProg f.params f.body
      let fallback := mkDiag .TypeMismatch "func" f.name f.span s!"function '{f.name}' body type does not match declared return type"
      guardNonEmpty ok (dupD ++ paramD ++ tyD ++ bodyD) fallback ++ diagnoseFuncs schemas ffis fullFuncs rest

/-- Top-level multi-error program linter returning all diagnostics across schemas, FFIs, and functions. -/
def diagnoseProgram (prog : Program) : List Diagnostic :=
  diagnoseSchemas prog.schemas ++
  diagnoseFfis prog.schemas prog.ffis ++
  diagnoseFuncs prog.schemas prog.ffis prog.funcs prog.funcs

/-! ## Soundness & Completeness Equivalence Theorems (Zero `sorry`) -/

private theorem diagnoseSchemas_empty_iff (ss : List SchemaDecl) :
    diagnoseSchemas ss = [] ↔ checkSchemas ss = true := by
  induction ss with
  | nil => simp [diagnoseSchemas, checkSchemas]
  | cons s rest ih =>
      simp only [diagnoseSchemas, checkSchemas, append_eq_nil_iff, Bool.and_eq_true, guardNonEmpty_eq_nil_iff, ih]

private theorem diagnoseFfis_empty_iff (schemas : List SchemaDecl) (ds : List FfiDecl) :
    diagnoseFfis schemas ds = [] ↔ checkFfis schemas ds = true := by
  induction ds with
  | nil => simp [diagnoseFfis, checkFfis]
  | cons d rest ih =>
      simp only [diagnoseFfis, checkFfis, append_eq_nil_iff, Bool.and_eq_true, guardNonEmpty_eq_nil_iff, ih]

private theorem diagnoseFuncs_empty_iff (schemas : List SchemaDecl) (ffis : List FfiDecl)
    (fullFuncs fs : List FuncDecl) :
    diagnoseFuncs schemas ffis fullFuncs fs = [] ↔ checkFuncs schemas ffis fs = true := by
  induction fs with
  | nil => simp [diagnoseFuncs, checkFuncs]
  | cons f rest ih =>
      simp only [diagnoseFuncs, checkFuncs, append_eq_nil_iff, Bool.and_eq_true, guardNonEmpty_eq_nil_iff, ih]
      rfl

/--
  Theorem 12a (Diagnostics Equivalence):
  The multi-error linter produces zero diagnostics (`diagnoseProgram prog = []`)
  if and only if `checkProgram prog = true`.
-/
theorem diagnoseProgram_empty_iff (prog : Program) :
    diagnoseProgram prog = [] ↔ checkProgram prog = true := by
  simp only [diagnoseProgram, checkProgram, append_eq_nil_iff, Bool.and_eq_true,
    diagnoseSchemas_empty_iff, diagnoseFfis_empty_iff, diagnoseFuncs_empty_iff, and_assoc]

/--
  Theorem 12b (Zero-Diagnostic Soundness & Core Non-Interference):
  If `diagnoseProgram prog = []`, every Core-checked expression terminates cleanly with a well-typed
  value across arbitrary `ffi`, worlds, and heaps, never getting `.stuck`, throwing, or mutating heap.
-/
theorem soundness_of_zero_diagnostics {prog : Program} (hdiag : diagnoseProgram prog = [])
    {Γ : TyEnv} {env : Env} {e : Expr} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some τ) :
    ∃ v f0,
      ValHasType prog prog.schemas v τ ∧
      ∀ fuel ≥ f0, ∀ ffi1 ffi2 w1 w2 h1 h2,
        evalFuel fuel prog ffi1 w1 h1 env e = .ok v h1 ∧
        evalFuel fuel prog ffi2 w2 h2 env e = .ok v h2 ∧
        evalFuel fuel prog ffi1 w1 h1 env e ≠ .stuck ∧
        evalFuel fuel prog ffi1 w1 h1 env e ≠ .outOfFuel ∧
        ∀ msg h', evalFuel fuel prog ffi1 w1 h1 env e ≠ .thrown msg h' := by
  have hchk : checkProgram prog = true := (diagnoseProgram_empty_iff prog).mp hdiag
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, hv, hev⟩
  refine ⟨v, f0, hv, ?_⟩
  intro fuel hf ffi1 ffi2 w1 w2 h1 h2
  have h1ok := (hev fuel hf ffi1 w1 h1).1
  have h2ok := (hev fuel hf ffi2 w2 h2).1
  refine ⟨h1ok, h2ok, (hev fuel hf ffi1 w1 h1).2.1, ?_, (hev fuel hf ffi1 w1 h1).2.2⟩
  intro hcon
  rw [h1ok] at hcon
  cases hcon

end SoundTs
