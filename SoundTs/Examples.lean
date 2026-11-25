/-
  SoundTs.Examples — Executable Proofs for Safe Subset, All 8+ Dirty TS Rejections, and Mutation Showcase
-/
import SoundTs.MetaTheory

namespace SoundTs.Examples

def emptyWorld : ExtWorld := fun _ => .vUnit

/-! ## 1. Valid Pure Subset Program (`okProgram`) -/

def nonEmptyStrSchema : SchemaDecl :=
  { name := "NonEmptyStr"
    baseTy := .str
    param := "s"
    pred := .binOp .ltInt (.intLit 0) (.unOp .strLen (.var "s")) }

def posIntSchema : SchemaDecl :=
  { name := "PositiveInt"
    baseTy := .int
    param := "n"
    pred := .binOp .ltInt (.intLit 0) (.var "n") }

def statusAdtTy : Ty :=
  .adt [("ok", .int), ("err", .str)]

def parsePositiveFn : FuncDecl :=
  { name := "parsePositive"
    params := [("raw", .int)]
    retTy := .result (.brand "PositiveInt") .str
    body := .schemaDecode "PositiveInt" (.var "raw")
    exported := true }

def unwrapDoublePosFn : FuncDecl :=
  { name := "unwrapDoublePos"
    params := [("p", .brand "PositiveInt")]
    retTy := .int
    body := .letConst "raw" .int (.brandUnwrap (.var "p")) (.binOp .mul (.var "raw") (.intLit 2))
    exported := true }

def doubleIfPositiveFn : FuncDecl :=
  { name := "doubleIfPositive"
    params := [("raw", .int)]
    retTy := .result .int .str
    body := .matchResult (.callFunc "parsePositive" [.var "raw"])
              "p" (.ok (.callFunc "unwrapDoublePos" [.var "p"]) .str)
              "e" (.err (.var "e") .int)
    exported := true }

def safeRatioFn : FuncDecl :=
  { name := "safeRatio"
    params := [("num", .int), ("den", .int)]
    retTy := .result .int .str
    body := .binOp .safeDiv (.var "num") (.var "den")
    exported := true }

def classifyStatusFn : FuncDecl :=
  { name := "classifyStatus"
    params := [("st", statusAdtTy)]
    retTy := .str
    body := .switch (.var "st")
              [ ("ok", "x", .ifElse (.binOp .ltInt (.intLit 0) (.var "x"))
                              (.strLit "positive") (.strLit "non_positive"))
              , ("err", "msg", .binOp .strConcat (.strLit "error:") (.var "msg")) ]
    exported := true }

def sumPositivesFn : FuncDecl :=
  { name := "sumPositives"
    params := [("xs", .list .int)]
    retTy := .int
    body := .listReduce
              (.listFilter (.listMap (.var "xs") "n" (.binOp .mul (.var "n") (.intLit 1)))
                "m" (.binOp .ltInt (.intLit 0) (.var "m")))
              (.intLit 0) "acc" "v" (.binOp .add (.var "acc") (.var "v"))
    exported := true }

def summaryRecordFn : FuncDecl :=
  { name := "summaryRecord"
    params := [("xs", .list .int)]
    retTy := .int
    body := .fieldGet (.recordLit [("total", .callFunc "sumPositives" [.var "xs"]), ("tag", .strLit "ok")]) "total"
    exported := true }

/-- DAG-ordered valid program exercising Schemas, Brands, ADTs, switch, Result, records, lists, calls. -/
def okProgram : Program :=
  { schemas := [posIntSchema, nonEmptyStrSchema]
    funcs :=
      [ summaryRecordFn
      , sumPositivesFn
      , classifyStatusFn
      , safeRatioFn
      , doubleIfPositiveFn
      , unwrapDoublePosFn
      , parsePositiveFn ] }

theorem okProgram_checked : checkProgram okProgram = true := by decide

def okPbtSuite : PbtSuite :=
  [ { targetFunc := "summaryRecord", seed := 101, usesMock := false, numRuns := 50
      inputs := [[.vList [.vInt 1, .vInt (-2), .vInt 4]]] }
  , { targetFunc := "sumPositives", seed := 102, usesMock := false, numRuns := 100
      inputs := [[.vList []], [.vList [.vInt (-3), .vInt 5, .vInt 7]]] }
  , { targetFunc := "classifyStatus", seed := 103, usesMock := false, numRuns := 100
      inputs := [[.vAdt "ok" (.vInt 1)], [.vAdt "err" (.vStr "bad")]] }
  , { targetFunc := "safeRatio", seed := 104, usesMock := false, numRuns := 100
      inputs := [[.vInt 10, .vInt 2], [.vInt 10, .vInt 0]] }
  , { targetFunc := "doubleIfPositive", seed := 105, usesMock := false, numRuns := 100
      inputs := [[.vInt 3], [.vInt (-1)]] }
  , { targetFunc := "unwrapDoublePos", seed := 106, usesMock := false, numRuns := 50
      inputs := [[.vBrand "PositiveInt" (.vInt 5)]] }
  , { targetFunc := "parsePositive", seed := 107, usesMock := false, numRuns := 100
      inputs := [[.vInt 1], [.vInt 0]] } ]

theorem okPbtSuite_valid : checkPbtCoverage okProgram okPbtSuite = true := by decide

theorem okProgram_doublePos_ok :
    evalFuncCall 20 okProgram emptyFfi emptyWorld [] "doubleIfPositive" [.vInt 6] = .ok (.vOk (.vInt 12)) [] := by
  rfl

theorem okProgram_doubleNeg_err :
    evalFuncCall 20 okProgram emptyFfi emptyWorld [] "doubleIfPositive" [.vInt (-3)] =
      .ok (.vErr (.vStr "schema_failed:PositiveInt")) [] := by
  rfl

/-! ## 2. All 8 Dirty TS Anti-Patterns + Missing Switch Case + Recursion (Rejected + Unsafe Runtime Proof) -/

private def mkSingleFuncProg (schemas : List SchemaDecl) (name : String) (params : List (String × Ty))
    (retTy : Ty) (body : Expr) : Program :=
  { schemas := schemas
    funcs := [{ name := name, params := params, retTy := retTy, body := body }] }

-- (1) throwExpr
def ngThrowProg : Program :=
  mkSingleFuncProg [] "badThrow" [] .int (.throwExpr "boom")

theorem ngThrow_rejected : checkProgram ngThrowProg = false := by decide
theorem ngThrow_runtime :
    evalFuncCall 10 ngThrowProg emptyFfi emptyWorld [] "badThrow" [] = .thrown "boom" [] := by rfl

-- (2) whileLoop (diverges to outOfFuel for ALL ffi and ALL fuel)
def ngWhileProg : Program :=
  mkSingleFuncProg [] "badWhile" [] .unit (.whileLoop (.boolLit true) .unitLit)

theorem ngWhile_rejected : checkProgram ngWhileProg = false := by decide
theorem ngWhile_diverges :
    ∀ (ffi : FfiImpl) (fuel : Nat),
      evalFuel fuel ngWhileProg ffi emptyWorld [] [] (.whileLoop (.boolLit true) .unitLit) = .outOfFuel := by
  intro ffi fuel
  induction fuel with
  | zero => rfl
  | succ k ih =>
      simp only [evalFuel]
      cases k with
      | zero => rfl
      | succ k' => simpa [evalFuel] using ih

-- (3) mutateHeap
def ngMutateHeapProg : Program :=
  mkSingleFuncProg [] "badMutate" [] .unit (.mutateHeap "counter" (.intLit 42))

theorem ngMutateHeap_rejected : checkProgram ngMutateHeapProg = false := by decide
theorem ngMutateHeap_runtime :
    evalFuncCall 10 ngMutateHeapProg emptyFfi emptyWorld [] "badMutate" [] = .ok .vUnit [("counter", .vInt 42)] := by
  rfl

-- (4) readHeap
def ngReadHeapProg : Program :=
  mkSingleFuncProg [] "badRead" [] .int (.readHeap "secret")

theorem ngReadHeap_rejected : checkProgram ngReadHeapProg = false := by decide
theorem ngReadHeap_depends_on_heap :
    evalFuncCall 10 ngReadHeapProg emptyFfi emptyWorld [("secret", .vInt 1)] "badRead" [] ≠
    evalFuncCall 10 ngReadHeapProg emptyFfi emptyWorld [("secret", .vInt 99)] "badRead" [] := by
  intro h
  simp [evalFuncCall, lookupFunc, lookupFuncWithRest, ngReadHeapProg, mkSingleFuncProg, bindParams,
    evalFuel, lookupAssoc] at h

-- (5) impureGlobal
def ngImpureGlobalProg : Program :=
  mkSingleFuncProg [] "badGlobal" [] .int (.impureGlobal "Math.random")

def worldA : ExtWorld := fun _ => .vInt 1
def worldB : ExtWorld := fun _ => .vInt 2

theorem ngImpureGlobal_rejected : checkProgram ngImpureGlobalProg = false := by decide
theorem ngImpureGlobal_depends_on_world :
    evalFuncCall 10 ngImpureGlobalProg emptyFfi worldA [] "badGlobal" [] ≠
    evalFuncCall 10 ngImpureGlobalProg emptyFfi worldB [] "badGlobal" [] := by
  intro h
  simp [evalFuncCall, lookupFunc, lookupFuncWithRest, ngImpureGlobalProg, mkSingleFuncProg, bindParams,
    evalFuel, worldA, worldB] at h

-- (6) unsafeCast leading to runtime stuck
def ngUnsafeCastProg : Program :=
  mkSingleFuncProg [] "badCast" [] .int
    (.fieldGet (.unsafeCast (.intLit 7) (.record [("x", .int)])) "x")

theorem ngUnsafeCast_rejected : checkProgram ngUnsafeCastProg = false := by decide
theorem ngUnsafeCast_stuck :
    evalFuncCall 10 ngUnsafeCastProg emptyFfi emptyWorld [] "badCast" [] = .stuck := by rfl

-- (7) forgeBrand bypassing schema predicate
def ngForgeBrandProg : Program :=
  mkSingleFuncProg [posIntSchema] "badForge" [] (.brand "PositiveInt")
    (.forgeBrand "PositiveInt" (.intLit (-5)))

theorem ngForgeBrand_rejected : checkProgram ngForgeBrandProg = false := by decide
theorem ngForgeBrand_forges_invalid :
    evalFuncCall 10 ngForgeBrandProg emptyFfi emptyWorld [] "badForge" [] =
      .ok (.vBrand "PositiveInt" (.vInt (-5))) [] ∧
    evalFuel 10 ngForgeBrandProg emptyFfi emptyWorld [] [(posIntSchema.param, .vInt (-5))] posIntSchema.pred =
      .ok (.vBool false) [] := by
  exact ⟨rfl, rfl⟩

-- (8) switchWithDefault
def ngSwitchDefaultProg : Program :=
  mkSingleFuncProg [] "badDefault" [] .int
    (.switchWithDefault (.adtCtor "err" (.strLit "x") statusAdtTy) [("ok", "n", .var "n")] (.intLit 0))

theorem ngSwitchDefault_rejected : checkProgram ngSwitchDefaultProg = false := by decide

-- (9) non-exhaustive switch without default
def ngMissingCaseProg : Program :=
  mkSingleFuncProg [] "badMissingCase" [] .int
    (.switch (.adtCtor "err" (.strLit "x") statusAdtTy) [("ok", "n", .var "n")])

theorem ngMissingCase_rejected : checkProgram ngMissingCaseProg = false := by decide
theorem ngMissingCase_stuck :
    evalFuncCall 10 ngMissingCaseProg emptyFfi emptyWorld [] "badMissingCase" [] = .stuck := by rfl

-- (10) cyclic self-recursion
def ngRecursionProg : Program :=
  mkSingleFuncProg [] "badRec" [("n", .int)] .int (.callFunc "badRec" [.var "n"])

theorem ngRecursion_rejected : checkProgram ngRecursionProg = false := by decide

/-! ## 3. Mutation Testing Showcase (Weak `sorry` PBT vs Spec PBT) -/

def mutatedSafeRatioFn : FuncDecl :=
  { name := "safeRatio"
    params := [("num", .int), ("den", .int)]
    retTy := .result .int .str
    body := .ok (.binOp .add (.var "num") (.var "den")) .str
    exported := true }

def mutatedSafeRatioProg : Program :=
  { schemas := okProgram.schemas
    funcs :=
      [ summaryRecordFn
      , sumPositivesFn
      , classifyStatusFn
      , mutatedSafeRatioFn
      , doubleIfPositiveFn
      , unwrapDoublePosFn
      , parsePositiveFn ] }

theorem mutatedSafeRatio_checked : checkProgram mutatedSafeRatioProg = true := by decide

def safeRatioInputs : List (List Val) :=
  [[.vInt 10, .vInt 2], [.vInt 10, .vInt 0]]

def weakSorryProp (_args : List Val) (_out : Val) : Bool := true

theorem weak_pbt_misses_mutant :
    safeRatioInputs.all (fun args =>
      match evalFuncCall 20 mutatedSafeRatioProg emptyFfi emptyWorld [] "safeRatio" args with
      | .ok v _ => weakSorryProp args v
      | _ => false) = true := by
  decide

theorem spec_pbt_kills_mutant :
    killsMutantFuel 20 okProgram mutatedSafeRatioProg "safeRatio" emptyFfi emptyWorld [] safeRatioInputs = true := by
  decide

/-! ## 4. v0.2 Effect Monad & FFI Layered Boundary Showcase -/

def fetchCountFfi : FfiDecl :=
  { name := "fetchCount"
    params := [("key", .str)]
    okTy := .int
    errTy := .str }

def saveAuditFfi : FfiDecl :=
  { name := "saveAudit"
    params := [("msg", .str)]
    okTy := .unit
    errTy := .str }

def syncPositiveCountFn : FuncDecl :=
  { name := "syncPositiveCount"
    params := [("key", .str)]
    retTy := .effect .int .str
    layer := .shell
    exported := true
    body :=
      .effectBind (.ffiCall "fetchCount" [.var "key"]) "rawCount"
        (.matchResult (.callFunc "parsePositive" [.var "rawCount"])
          "p" (.effectBind (.ffiCall "saveAudit" [.strLit "ok"]) "_audit"
                (.effectSucceed (.callFunc "unwrapDoublePos" [.var "p"]) .str))
          "e" (.effectFail (.var "e") .int)) }

def syncPositiveSafeFn : FuncDecl :=
  { name := "syncPositiveSafe"
    params := [("key", .str)]
    retTy := .effect .int .str
    layer := .shell
    exported := true
    body :=
      .effectCatch (.callFunc "syncPositiveCount" [.var "key"])
        "_errMsg" (.effectSucceed (.intLit 0) .str) }

def okLayeredProgram : Program :=
  { schemas := [posIntSchema, nonEmptyStrSchema]
    ffis := [fetchCountFfi, saveAuditFfi]
    funcs :=
      [ syncPositiveSafeFn
      , syncPositiveCountFn
      , unwrapDoublePosFn
      , parsePositiveFn ] }

theorem okLayeredProgram_checked : checkProgram okLayeredProgram = true := by decide

def mockFfi : FfiImpl
  | "fetchCount", _w, h, [.vStr "valid"] => .ok (.vEffOk (.vInt 5)) h
  | "fetchCount", _w, h, [.vStr "neg"]   => .ok (.vEffOk (.vInt (-3))) h
  | "fetchCount", _w, h, _               => .ok (.vEffFail (.vStr "ffi_io_error")) h
  | "saveAudit", _w, h, [.vStr msg]      => .ok (.vEffOk .vUnit) (("audit", .vStr msg) :: h)
  | _, _, _, _                           => .stuck

theorem okLayered_syncValid_ok :
    evalFuncCall 30 okLayeredProgram mockFfi emptyWorld [] "syncPositiveCount" [.vStr "valid"] =
      .ok (.vEffOk (.vInt 10)) [("audit", .vStr "ok")] := by
  rfl

theorem okLayered_syncNeg_fail :
    evalFuncCall 30 okLayeredProgram mockFfi emptyWorld [] "syncPositiveCount" [.vStr "neg"] =
      .ok (.vEffFail (.vStr "schema_failed:PositiveInt")) [] := by
  rfl

theorem okLayered_syncDown_catch_ok :
    evalFuncCall 30 okLayeredProgram mockFfi emptyWorld [] "syncPositiveSafe" [.vStr "down"] =
      .ok (.vEffOk (.vInt 0)) [] := by
  rfl

-- Layer-violation rejections (v0.2)

def ngCoreCallsFfi : Program :=
  { schemas := []
    ffis := [fetchCountFfi]
    funcs :=
      [ { name := "badCoreFfi"
          params := [("k", .str)]
          retTy := .effect .int .str
          layer := .core
          body := .ffiCall "fetchCount" [.var "k"] } ] }

theorem ngCoreCallsFfi_rejected : checkProgram ngCoreCallsFfi = false := by decide

def ngCoreUsesEffect : Program :=
  { schemas := []
    funcs :=
      [ { name := "badCoreEffect"
          params := []
          retTy := .effect .int .str
          layer := .core
          body := .effectSucceed (.intLit 1) .str } ] }

theorem ngCoreUsesEffect_rejected : checkProgram ngCoreUsesEffect = false := by decide

def ngCoreCallsShell : Program :=
  { schemas := [posIntSchema, nonEmptyStrSchema]
    ffis := [fetchCountFfi, saveAuditFfi]
    funcs :=
      [ { name := "badCoreCaller"
          params := [("k", .str)]
          retTy := .effect .int .str
          layer := .core
          body := .callFunc "syncPositiveCount" [.var "k"] }
      , syncPositiveCountFn
      , unwrapDoublePosFn
      , parsePositiveFn ] }

theorem ngCoreCallsShell_rejected : checkProgram ngCoreCallsShell = false := by decide

def ngShellThrows : Program :=
  { schemas := []
    funcs :=
      [ { name := "badShellThrow"
          params := []
          retTy := .effect .int .str
          layer := .shell
          body := .throwExpr "shell_boom" } ] }

theorem ngShellThrows_rejected : checkProgram ngShellThrows = false := by decide

def ngShellForgesBrand : Program :=
  { schemas := [posIntSchema]
    funcs :=
      [ { name := "badShellForge"
          params := []
          retTy := .brand "PositiveInt"
          layer := .shell
          body := .forgeBrand "PositiveInt" (.intLit (-5)) } ] }

theorem ngShellForgesBrand_rejected : checkProgram ngShellForgesBrand = false := by decide

/-! ## 5. v0.5 Structural Subtyping, First-Class Closures, Option & 53-bit SafeInt vs BigInt -/

def wideRecordTy : Ty :=
  .record [("id", .str), ("score", .safeInt), ("extra", .bool)]

def narrowRecordTy : Ty :=
  .record [("id", .str), ("score", .safeInt)]

def higherOrderSubFn : FuncDecl :=
  { name := "higherOrderSub"
    params := [("base", .safeInt), ("optDelta", .option .safeInt)]
    retTy := .safeInt
    layer := .core
    exported := true
    body :=
      .letConst "delta" .safeInt
        (.matchOpt (.var "optDelta") "d" (.var "d") (.safeIntLit 1))
        (.letConst "fn" (.fn false [narrowRecordTy] .safeInt)
          (.lam false [("r", narrowRecordTy)] .safeInt (.fieldGet (.var "r") "score"))
          (.letConst "wide" narrowRecordTy
            (.recordLit [("extra", .boolLit true), ("score", .var "base"), ("id", .strLit "item")])
            (.matchResult (.binOp .safeAdd (.callClosure (.var "fn") [.var "wide"]) (.var "delta"))
              "okV" (.var "okV")
              "errMsg" (.safeIntLit 0)))) }

def promotionShellFn : FuncDecl :=
  { name := "promotePureClosure"
    params := [("x", .safeInt)]
    retTy := .effect .safeInt .str
    layer := .shell
    exported := true
    body :=
      .letConst "cb" (.fn true [.safeInt] .safeInt)
        (.lam false [("n", .safeInt)] .safeInt
          (.matchResult (.binOp .safeAdd (.var "n") (.safeIntLit 10))
            "okN" (.var "okN")
            "e" (.safeIntLit 0)))
        (.effectSucceed (.callClosure (.var "cb") [.var "x"]) .str) }

def bigIntPowFn : FuncDecl :=
  { name := "bigIntMul100"
    params := [("x", .int), ("y", .int)]
    retTy := .int
    layer := .core
    exported := true
    body := .binOp .mul (.var "x") (.var "y") }

def okSubtypingClosureProgram : Program :=
  { schemas := [posIntSchema]
    funcs := [higherOrderSubFn, promotionShellFn, bigIntPowFn] }

theorem okSubtypingClosureProgram_checked : checkProgram okSubtypingClosureProgram = true := by decide

theorem okSubtypingClosure_eval :
    evalFuncCall 30 okSubtypingClosureProgram emptyFfi emptyWorld [] "higherOrderSub"
      [.vSafeInt 40, .vSome (.vSafeInt 2)] = .ok (.vSafeInt 42) [] := by
  rfl

theorem okSubtypingClosure_promoted_eval :
    evalFuncCall 30 okSubtypingClosureProgram emptyFfi emptyWorld [] "promotePureClosure"
      [.vSafeInt 32] = .ok (.vEffOk (.vSafeInt 42)) [] := by
  rfl

def ngSafeIntOverflowLitProg : Program :=
  mkSingleFuncProg [] "badOverflowLit" [] .safeInt (.safeIntLit (MAX_SAFE_INT + 1))

theorem ngSafeIntOverflowLit_rejected : checkProgram ngSafeIntOverflowLitProg = false := by decide

def ngUncheckedArithProg : Program :=
  mkSingleFuncProg [] "badUncheckedArith" [("a", .safeInt), ("b", .safeInt)] .safeInt
    (.uncheckedSafeIntArith "+" (.var "a") (.var "b"))

theorem ngUncheckedArith_rejected : checkProgram ngUncheckedArithProg = false := by decide

def ngCoreCallsShellClosureProg : Program :=
  mkSingleFuncProg [] "badCoreShellClosure" [("f", .fn true [.int] .int)] .int
    (.callClosure (.var "f") [.intLit 1])

theorem ngCoreCallsShellClosure_rejected : checkProgram ngCoreCallsShellClosureProg = false := by decide

end SoundTs.Examples
