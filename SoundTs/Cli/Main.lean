import Lean.Data.Json
import SoundTs.Frontend.Elaborate
import SoundTs.Cli.Manifest
import SoundTs.Cli.Oracle

/-!
  SoundTs/Cli/Main.lean (`sound-ts-kernel` CLI Binary)
  =====================================================
  JSON-over-stdin/stdout kernel executing:
  - `check`: `SoundTs.checkProject` + manifest report (`verifiedProject_sound`).
  - `eval`: `SoundTs.evalProjectExport` (Term-seam oracle running `Residual.evalDAG`).
  - `validate`: `SoundTs.validateProjectBrand` (Value-seam oracle running `checkDataRel`).
  - `validateBoundary`: `SoundTs.validateProjectBoundary` (Value-seam oracle for `boundary` args).
-/

open Lean (Json toJson)
open SoundTs

private def getStrOpt (j : Json) (k : String) : String :=
  (j.getObjVal? k >>= Json.getStr?).toOption.getD ""

private def getArrOpt (j : Json) (k : String) : List Json :=
  match j.getObjVal? k with
  | .ok aj => (aj.getArr?).toOption.map Array.toList |>.getD []
  | .error _ => []

private def handleRequest (input : String) : Json :=
  match Json.parse input with
  | .error e =>
      Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"JSON parse error: {e}")]
  | .ok j =>
      let kind := match j.getObjVal? "kind" with
        | .ok v => (v.getStr?).toOption.getD "check"
        | .error _ => "check"
      match j.getObjVal? "project" with
      | .error e =>
          Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"Missing 'project': {e}")]
      | .ok projJ =>
          match decodeRawProject projJ with
          | .error e =>
              Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"RawProject decode error: {e}")]
          | .ok proj =>
              match checkProject proj with
              | .error diags =>
                  Json.mkObj [("ok", Json.bool false), ("diagnostics", toJson diags)]
              | .ok verified =>
                  match kind with
                  | "check" => toJson (buildCheckReport verified)
                  | "eval" =>
                      match evalProjectExport verified (getStrOpt j "rootMod") (getStrOpt j "exportName") (getArrOpt j "args") with
                      | .ok valJ => Json.mkObj [("ok", Json.bool true), ("value", valJ)]
                      | .error e => Json.mkObj [("ok", Json.bool false), ("error", Json.str e)]
                  | "validate" =>
                      let valJ := (j.getObjVal? "value").toOption.getD Json.null
                      match validateProjectBrand verified (getStrOpt j "brandTag") valJ with
                      | .ok (valid, stage) =>
                          Json.mkObj [("ok", Json.bool true), ("valid", Json.bool valid), ("stage", Json.str stage)]
                      | .error e => Json.mkObj [("ok", Json.bool false), ("error", Json.str e)]
                  | "validateBoundary" =>
                      match validateProjectBoundary verified (getStrOpt j "rootMod") (getStrOpt j "exportName") (getArrOpt j "args") with
                      | .ok (valid, stage) =>
                          Json.mkObj [("ok", Json.bool true), ("valid", Json.bool valid), ("stage", Json.str stage)]
                      | .error e => Json.mkObj [("ok", Json.bool false), ("error", Json.str e)]
                  | other =>
                      Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"Unknown kind '{other}'")]

def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  IO.println (handleRequest input).compress
