import Lean.Data.Json
import SoundTs.Model.Cert

/-!
  SoundTs/Cli/Oracle.lean
  ========================
  Differential test oracles (JS↔JSON test wire format):
  - `evalProjectExport`: Term-seam oracle running `Residual.evalDAG` (uses `CheckedMod.hExpTy`).
  - `validateProjectBrand` / `validateProjectBoundary`: Value-seam oracles running `decodeDataVal`
    + `checkDataRel` (proved `↔ Rel` by `checkDataRel_iff_rel`).
-/

namespace SoundTs

open Residual
open Lean (Json)

/-! ## 1. Tagged JS↔JSON Value Codec over `DataTy` (Differential Test Wire Format) -/

private def mkUndefJson : Json :=
  Json.mkObj [("$soundts", Json.str "undefined")]

private def mkBigIntJson (n : Int) : Json :=
  Json.mkObj [("$soundts", Json.str "bigint"), ("v", Json.str (toString n))]

private def isUndefJson (j : Json) : Bool :=
  match j with
  | .obj kvs => kvs.toList == [("$soundts", Json.str "undefined")]
  | _ => false

private def decodeBigIntJson (j : Json) : Except String Int :=
  match j with
  | .obj kvs =>
      if kvs.toList.length != 2 then .error "expected tagged bigint object"
      else
        match j.getObjVal? "$soundts", j.getObjVal? "v" with
        | .ok (.str "bigint"), .ok (.str s) =>
            match s.toInt? with
            | some n => .ok n
            | none   => .error s!"invalid bigint string '{s}'"
        | _, _ => .error "expected tagged bigint object"
  | _ => .error "expected tagged bigint object"

mutual
  def decodeBaseVal : (b : BaseTy) → Json → Except String (SemTy (fun _ => Unit) b.toRTy)
    | .str,  j => j.getStr?
    | .big,  j => decodeBigIntJson j
    | .bool, j => j.getBool?
    | .brand _ c, j => decodeBaseVal c j
    | .record fs, j =>
        match j with
        | .obj kvs =>
            if kvs.toList.length != fs.length then
              .error s!"record key count mismatch: expected {fs.length}, got {kvs.toList.length}"
            else
              decodeFieldsVal fs j
        | _ => .error "expected JSON object for record"

  def decodeFieldsVal : (fs : List (String × Bool × BaseTy)) → Json →
      Except String (SemTy (fun _ => Unit) (fieldsToRTy fs))
    | [], _ => .ok ()
    | (k, opt, b) :: rest, j => do
        let v ← decodeOptBaseVal opt b (← j.getObjVal? k)
        let r ← decodeFieldsVal rest j
        return (v, r)

  def decodeOptBaseVal : (opt : Bool) → (b : BaseTy) → Json →
      Except String (SemTy (fun _ => Unit) (optRTy opt b.toRTy))
    | false, b, j => decodeBaseVal b j
    | true,  b, j =>
        if isUndefJson j then .ok (.inr false)
        else do return .inl (← decodeBaseVal b j)
end

@[reducible] def decodeDataVal (d : DataTy) (j : Json) :
    Except String (SemTy (fun _ => Unit) d.toRTy) :=
  decodeOptBaseVal d.opt d.base j

mutual
  def encodeBaseVal : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → Json
    | .str,  s => Json.str s
    | .big,  n => mkBigIntJson n
    | .bool, b => Json.bool b
    | .brand _ c, v => encodeBaseVal c v
    | .record fs, v => Json.mkObj (encodeFieldsVal fs v)

  def encodeFieldsVal : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → List (String × Json)
    | [], _ => []
    | (k, opt, b) :: rest, (v, r) =>
        (k, encodeOptBaseVal opt b v) :: encodeFieldsVal rest r

  def encodeOptBaseVal : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → Json
    | false, b, v => encodeBaseVal b v
    | true,  b, .inl x => encodeBaseVal b x
    | true,  _, .inr _ => mkUndefJson
end

@[reducible] def encodeDataVal (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) : Json :=
  encodeOptBaseVal d.opt d.base v

/-! ## 2. Term-Seam (`eval`) & Value-Seam (`validate`) Differential Oracles -/

private def projectSemExport (target : String) :
    (es : List (String × ExportSig)) → SemTy (fun _ => Unit) (exportsToRTy es) →
    Except String (Σ s : ExportSig, SemTy (fun _ => Unit) s.toRTy)
  | [], _ => .error s!"Export '{target}' not found."
  | (k, s) :: rest, (v, r) =>
      if k == target then .ok ⟨s, v⟩ else projectSemExport target rest r

private def applySemFn (ret : DataTy) :
    (ps : List DataTy) → SemTy (fun _ => Unit) (paramsToRTy ps ret.toRTy) →
    List Json → Except String (SemTy (fun _ => Unit) ret.toRTy)
  | [], f, [] => .ok (f ())
  | [p], f, [argJ] => do return f (← decodeDataVal p argJ)
  | p :: p2 :: ps, f, argJ :: rest => do
      let a ← decodeDataVal p argJ
      applySemFn ret (p2 :: ps) (f a) rest
  | _, _, _ => .error "Argument count mismatch."

def evalProjectExport (p : VerifiedProject) (rootMod exportName : String) (args : List Json) :
    Except String Json := do
  let some i := (List.finRange p.numMods).find? (fun i => (p.dag.impl i).base.modName == rootMod)
    | .error s!"Sound module '{rootMod}' not found."
  let cm := p.dag.impl i
  match evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) i with
  | none => .error s!"DAG link evaluation failed at module '{rootMod}'."
  | some ⟨τ, val⟩ =>
      if hEq : τ = cm.base.expTy then
        let recVal : SemTy (fun _ => Unit) (exportsToRTy cm.surface.exports) :=
          (hEq.trans cm.hExpTy) ▸ val
        let ⟨sig, expVal⟩ ← projectSemExport exportName cm.surface.exports recVal
        match sig, expVal with
        | .fn f, fnVal =>
            let out ← applySemFn f.ret f.params fnVal args
            .ok (encodeDataVal f.ret out)
        | .val d, v =>
            if args.isEmpty then .ok (encodeDataVal d v)
            else .error s!"Export '{exportName}' is not a function."
      else .error "Internal export type mismatch in evalDAG."

def validateProjectBrand (p : VerifiedProject) (brandTag : String) (valJ : Json) :
    Except String (Bool × String) := do
  let some cb := p.decls.find? (fun b => b.info.tag == brandTag)
    | .error s!"Unknown brand tag '{brandTag}'."
  let d : DataTy := .plain (.brand cb.info.tag cb.info.carrier)
  match decodeDataVal d valJ with
  | .error _ => .ok (false, "shape")
  | .ok v    =>
      if checkDataRel p.decls d v then .ok (true, "ok")
      else .ok (false, "predicate")

private def validateArgList (p : VerifiedProject) : List DataTy → List Json → Bool × String
  | [], [] => (true, "ok")
  | d :: ds, j :: js =>
      match decodeDataVal d j with
      | .error _ => (false, "shape")
      | .ok v =>
          if checkDataRel p.decls d v then validateArgList p ds js
          else (false, "predicate")
  | _, _ => (false, "arity")

def validateProjectBoundary (p : VerifiedProject) (rootMod exportName : String) (args : List Json) :
    Except String (Bool × String) := do
  let some i := (List.finRange p.numMods).find? (fun i => (p.dag.impl i).base.modName == rootMod)
    | .error s!"Sound module '{rootMod}' not found."
  let cm := p.dag.impl i
  match cm.surface.exports.find? (fun e => e.1 == exportName) with
  | some (_, .fn f) =>
      if f.isBoundary then .ok (validateArgList p f.params args)
      else .error s!"Export '{exportName}' is an internal function, not wrapped in boundary(...)."
  | some (_, .val _) => .error s!"Export '{exportName}' is not a function."
  | none => .error s!"Export '{exportName}' not found in '{rootMod}'."

end SoundTs
