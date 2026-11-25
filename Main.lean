import SoundTs

open SoundTs SoundTs.Examples SoundTs.JsonCodec Lean

def checkAssertion (label : String) (cond : Bool) : IO Bool := do
  IO.println s!"[{if cond then "PASS" else "FAIL"}] {label}"
  return cond

def runSelfTest : IO UInt32 := do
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
    checkAssertion "NG Shell forging Brand rejected" (!checkProgram ngShellForgesBrand),
    checkAssertion "Diagnostics okProgram == []" ((diagnoseProgram okProgram).isEmpty),
    checkAssertion "Diagnostics okLayeredProgram == []" ((diagnoseProgram okLayeredProgram).isEmpty),
    checkAssertion "Diagnostics multi-violation collects both throwExpr and impureGlobal"
      (let multiProg : Program :=
        { schemas := []
          funcs := [{
            name := "multiBad", params := [], retTy := .int, layer := .core,
            span := some { file := "multi.ts", line := 10, col := 3 },
            body := .letConst "a" .int (.throwExpr "boom") (.impureGlobal "Date.now")
          }] }
       let codes := (diagnoseProgram multiProg).map (·.code)
       codes.contains .ForbiddenThrow && codes.contains .ForbiddenImpureGlobal &&
         (diagnoseProgram multiProg).all (fun d => d.span == some { file := "multi.ts", line := 10, col := 3 })),
    checkAssertion "Diagnostics ngRecursionProg reports CycleOrForwardCall"
      ((diagnoseProgram ngRecursionProg).any (fun d => d.code == .CycleOrForwardCall)),
    checkAssertion "Diagnostics ngCoreCallsFfi reports CoreCallsFfi"
      ((diagnoseProgram ngCoreCallsFfi).any (fun d => d.code == .CoreCallsFfi)),
    checkAssertion "Diagnostics ngMissingCaseProg reports NonExhaustiveSwitch"
      ((diagnoseProgram ngMissingCaseProg).any (fun d => d.code == .NonExhaustiveSwitch)),
    checkAssertion "v0.5 Subtyping + Closures + Option + SafeInt program accepted"
      (checkProgram okSubtypingClosureProgram && (diagnoseProgram okSubtypingClosureProgram).isEmpty),
    checkAssertion "v0.5 higherOrderSub(40, some 2) == vSafeInt 42"
      (evalFuncCall 30 okSubtypingClosureProgram emptyFfi emptyW [] "higherOrderSub" [.vSafeInt 40, .vSome (.vSafeInt 2)] ==
        .ok (.vSafeInt 42) []),
    checkAssertion "v0.5 promotePureClosure(32) == vEffOk (vSafeInt 42)"
      (evalFuncCall 30 okSubtypingClosureProgram emptyFfi emptyW [] "promotePureClosure" [.vSafeInt 32] ==
        .ok (.vEffOk (.vSafeInt 42)) []),
    checkAssertion "v0.5 arbitrary-precision 2^100 BigInt preserved identically"
      (let p100 : Int := (2 : Int) ^ 100
       evalFuncCall 20 okSubtypingClosureProgram emptyFfi emptyW [] "bigIntMul100" [.vInt p100, .vInt 2] ==
         .ok (.vInt (p100 * 2)) []),
    checkAssertion "v0.5 SafeInt overflow literal rejected with SafeIntOutOfRange"
      (!checkProgram ngSafeIntOverflowLitProg &&
        (diagnoseProgram ngSafeIntOverflowLitProg).any (fun d => d.code == .SafeIntOutOfRange)),
    checkAssertion "v0.5 unchecked 53-bit arithmetic rejected with UncheckedSafeIntArith"
      (!checkProgram ngUncheckedArithProg &&
        (diagnoseProgram ngUncheckedArithProg).any (fun d => d.code == .UncheckedSafeIntArith)),
    checkAssertion "v0.5 Core calling shell closure rejected with ClosureLayerViolation"
      (!checkProgram ngCoreCallsShellClosureProg &&
        (diagnoseProgram ngCoreCallsShellClosureProg).any (fun d => d.code == .ClosureLayerViolation)),
    checkAssertion "v0.7 checkGate accepts valid okProgram + okPbtSuite + locked spec"
      (let validSpec : SpecCommitment := {
        specId := "safeRatio.spec"
        specDigest := "sha256:abc"
        lockedDigest := "sha256:abc"
        targetFunc := "safeRatio"
        hasWitness := true
        usesMock := false
        numRuns := 200
      }
      checkGate { prog := okProgram, suite := okPbtSuite, specs := [validSpec] }),
    checkAssertion "v0.7 checkSpecLock rejects tampered spec digest"
      (let tamperedSpec : SpecCommitment := {
        specId := "safeRatio.spec"
        specDigest := "sha256:tampered"
        lockedDigest := "sha256:abc"
        targetFunc := "safeRatio"
        hasWitness := true
        usesMock := false
        numRuns := 200
      }
      !checkSpecLock [tamperedSpec]),
    checkAssertion "v0.7 checkGate rejects spec missing witness or using mock"
      (let noWit : SpecCommitment := {
        specId := "safeRatio.spec"
        specDigest := "sha256:abc"
        lockedDigest := "sha256:abc"
        targetFunc := "safeRatio"
        hasWitness := false
        usesMock := false
        numRuns := 200
      }
      let mockSpec : SpecCommitment := { noWit with hasWitness := true, usesMock := true }
      !checkGate { prog := okProgram, suite := okPbtSuite, specs := [noWit] } &&
      !checkGate { prog := okProgram, suite := okPbtSuite, specs := [mockSpec] }),
    checkAssertion "v0.7 allMutantsKilled kills mutant suite for safeRatio"
      (allMutantsKilled 20 okProgram [mutatedSafeRatioProg] "safeRatio" emptyFfi emptyW [] safeRatioInputs),
    checkAssertion "v1.1 TrustModel finiteSpec tier does NOT depend on A7_FaultCoupling"
      (!(requiredAssumptions .finiteSpec).contains .A7_FaultCoupling),
    checkAssertion "v1.2 TrustModel coreSafety tier depends strictly on [A1, A2, A3, A8]"
      (requiredAssumptions .coreSafety ==
        [.A1_LeanKernel, .A2_ExtractorFaithful, .A3_RuntimeEquiv, .A8_CallerInputWellTyped]),
    checkAssertion "v1.1 TrustModel infiniteSpec tier explicitly includes A5, A6, A7"
      (let reqs := requiredAssumptions .infiniteSpec
       reqs.contains .A5_SpecLockIntegrity && reqs.contains .A6_SpecAdequacy && reqs.contains .A7_FaultCoupling),
    checkAssertion "v1.2 TrustModel includes A8_CallerInputWellTyped in all 4 GuaranteeTiers"
      ([.coreSafety, .shellSafety, .finiteSpec, .infiniteSpec].all fun t =>
        (requiredAssumptions t).contains .A8_CallerInputWellTyped),
    checkAssertion "v1.2 Audit backdoorProg passes diagnoseProgram & finite inputs yet returns 999999 at 777777"
      ((diagnoseProgram backdoorProg).isEmpty &&
        allMutantsKilled 20 backdoorProg [mutatedBackdoorProg] "f" emptyFfi emptyWorld [] auditBackdoorInputs &&
        evalFuncCall 20 backdoorProg emptyFfi emptyWorld [] "f" [.vSafeInt 777777] == .ok (.vSafeInt 999999) []),
    checkAssertion "v1.2 Audit evilFfi breaks Shell safety on okLayeredProgram when A4 violated"
      (evalFuncCall 30 okLayeredProgram auditEvilFfi emptyWorld [] "syncPositiveCount" [.vStr "valid"] ==
        .thrown "uncaught_ffi_boom" []),
    checkAssertion "v1.2 Audit ill-typed caller arg causes .stuck on okProgram when A8 violated"
      (evalFuncCall 20 okProgram emptyFfi emptyWorld [] "unwrapDoublePos" [.vStr "not_a_brand"] == .stuck)
  ].mapM id

  if results.all id then
    IO.println "sound-ts self-verification complete: all checks passed."
    return 0
  else
    IO.eprintln "sound-ts self-verification failed."
    return 1

private def parseJsonFile {α : Type} [FromJson α] (path : String) : IO (Except String α) := do
  let contents ← IO.FS.readFile path
  match Json.parse contents with
  | .error e => return .error s!"JSON parse error in {path}: {e}"
  | .ok j => return fromJson? j

private def runEvalCmd (progPath fnName argsPath : String) (fuel : Nat) : IO UInt32 := do
  match ← parseJsonFile (α := Program) progPath, ← parseJsonFile (α := List Val) argsPath with
  | .error e, _ | _, .error e =>
      IO.eprintln e
      return 2
  | .ok prog, .ok argVals =>
      let checked := checkProgram prog
      let outcome := evalFuncCall fuel prog emptyFfi emptyWorld [] fnName argVals
      let out := Json.mkObj [
        ("checked", toJson checked),
        ("outcome", toJson outcome)
      ]
      IO.println out.compress
      return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["self-test"] => runSelfTest
  | ["check", progPath] =>
      match ← parseJsonFile (α := Program) progPath with
      | .error e =>
          IO.eprintln e
          return 2
      | .ok prog =>
          let ok := checkProgram prog
          let out := Json.mkObj [
            ("ok", toJson ok),
            ("schemas", toJson prog.schemas.length),
            ("ffis", toJson prog.ffis.length),
            ("funcs", toJson prog.funcs.length)
          ]
          IO.println out.compress
          return if ok then 0 else 1
  | ["lint", progPath] =>
      match ← parseJsonFile (α := Program) progPath with
      | .error e =>
          IO.eprintln e
          return 2
      | .ok prog =>
          let diags := diagnoseProgram prog
          let out := Json.mkObj [
            ("ok", toJson diags.isEmpty),
            ("diagnostics", Json.arr (diags.map toJson).toArray)
          ]
          IO.println out.compress
          return if diags.isEmpty then 0 else 1
  | ["eval", progPath, fnName, argsPath] =>
      runEvalCmd progPath fnName argsPath 200
  | ["eval", progPath, fnName, argsPath, fuelStr] =>
      match fuelStr.toNat? with
      | none =>
          IO.eprintln s!"invalid fuel: {fuelStr}"
          return 2
      | some fuel =>
          runEvalCmd progPath fnName argsPath fuel
  | ["batch", batchPath] =>
      match ← parseJsonFile (α := Array BatchReq) batchPath with
      | .error e =>
          IO.eprintln e
          return 2
      | .ok reqs =>
          match reqs.mapM runBatchReq with
          | .error e =>
              IO.eprintln e
              return 2
          | .ok resps =>
              IO.println (Json.arr resps).compress
              return 0
  | _ =>
      IO.eprintln "Usage: Main.lean [self-test | check <prog.json> | lint <prog.json> | eval <prog.json> <fn> <args.json> [fuel] | batch <batch.json>]"
      return 2
