import SoundTs

open SoundTs SoundTs.Examples

def checkAssertion (label : String) (cond : Bool) : IO Bool := do
  IO.println s!"[{if cond then "PASS" else "FAIL"}] {label}"
  return cond

def main : IO UInt32 := do
  let emptyW := emptyWorld
  let results ← [
    checkAssertion "OK program accepted by checkProgram" (checkProgram okProgram),
    checkAssertion "OK PBT suite covers all exported functions" (checkPbtCoverage okProgram okPbtSuite),
    checkAssertion "OK doubleIfPositive(6) == Ok(12)"
      (evalFuncCall 20 okProgram emptyFfi emptyW [] "doubleIfPositive" [.vInt 6] == .ok (.vOk (.vInt 12)) []),
    checkAssertion "OK doubleIfPositive(-3) == Err(schema_failed:PositiveInt)"
      (evalFuncCall 20 okProgram emptyFfi emptyW [] "doubleIfPositive" [.vInt (-3)] == .ok (.vErr (.vStr "schema_failed:PositiveInt")) []),
    checkAssertion "NG throwExpr rejected" (!checkProgram ngThrowProg),
    checkAssertion "NG whileLoop rejected" (!checkProgram ngWhileProg),
    checkAssertion "NG mutateHeap rejected" (!checkProgram ngMutateHeapProg),
    checkAssertion "NG readHeap rejected" (!checkProgram ngReadHeapProg),
    checkAssertion "NG impureGlobal rejected" (!checkProgram ngImpureGlobalProg),
    checkAssertion "NG unsafeCast rejected" (!checkProgram ngUnsafeCastProg),
    checkAssertion "NG forgeBrand rejected" (!checkProgram ngForgeBrandProg),
    checkAssertion "NG switchWithDefault rejected" (!checkProgram ngSwitchDefaultProg),
    checkAssertion "NG missing switch case rejected" (!checkProgram ngMissingCaseProg),
    checkAssertion "NG cyclic recursion rejected" (!checkProgram ngRecursionProg),
    checkAssertion "Mutation safeRatio killed by spec inputs"
      (killsMutantFuel 20 okProgram mutatedSafeRatioProg "safeRatio" emptyFfi emptyW [] safeRatioInputs),
    checkAssertion "OK layered Core/Shell/FFI program accepted" (checkProgram okLayeredProgram),
    checkAssertion "OK Effect+FFI syncPositiveCount(\"valid\") == EffOk(10) with audit heap"
      (evalFuncCall 30 okLayeredProgram mockFfi emptyW [] "syncPositiveCount" [.vStr "valid"] ==
        .ok (.vEffOk (.vInt 10)) [("audit", .vStr "ok")]),
    checkAssertion "OK Effect+FFI syncPositiveCount(\"neg\") == EffFail(schema_failed:PositiveInt)"
      (evalFuncCall 30 okLayeredProgram mockFfi emptyW [] "syncPositiveCount" [.vStr "neg"] ==
        .ok (.vEffFail (.vStr "schema_failed:PositiveInt")) []),
    checkAssertion "OK Effect catch syncPositiveSafe(\"down\") == EffOk(0)"
      (evalFuncCall 30 okLayeredProgram mockFfi emptyW [] "syncPositiveSafe" [.vStr "down"] ==
        .ok (.vEffOk (.vInt 0)) []),
    checkAssertion "NG Core calling FFI rejected" (!checkProgram ngCoreCallsFfi),
    checkAssertion "NG Core using Effect rejected" (!checkProgram ngCoreUsesEffect),
    checkAssertion "NG Core calling Shell rejected" (!checkProgram ngCoreCallsShell),
    checkAssertion "NG Shell throwing exception rejected" (!checkProgram ngShellThrows),
    checkAssertion "NG Shell forging Brand rejected" (!checkProgram ngShellForgesBrand)
  ].mapM id

  if results.all id then
    IO.println "sound-ts self-verification complete: all checks passed."
    return 0
  else
    IO.eprintln "sound-ts self-verification failed."
    return 1
