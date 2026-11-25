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
      (evalFuncCall 20 okProgram emptyW [] "doubleIfPositive" [.vInt 6] == .ok (.vOk (.vInt 12)) []),
    checkAssertion "OK doubleIfPositive(-3) == Err(schema_failed:PositiveInt)"
      (evalFuncCall 20 okProgram emptyW [] "doubleIfPositive" [.vInt (-3)] == .ok (.vErr (.vStr "schema_failed:PositiveInt")) []),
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
      (killsMutantFuel 20 okProgram mutatedSafeRatioProg "safeRatio" emptyW [] safeRatioInputs)
  ].mapM id

  if results.all id then
    IO.println "sound-ts self-verification complete: all checks passed."
    return 0
  else
    IO.eprintln "sound-ts self-verification failed."
    return 1
