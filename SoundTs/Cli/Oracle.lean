import Lean.Data.Json
import SoundTs.Model.Cert

/-!
  SoundTs/Cli/Oracle.lean
  ========================
  Differential test oracle (JS↔JSON wire format):
  - `evalProjectExport`: Term-seam & Non-Interference oracle running computable `VerifiedProject.eval`.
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

private def decodeStrEnumVal : (ls : List String) → String →
    Except String (SemTy (fun _ => Unit) (strEnumToRTy ls))
  | [], s => .error s!"unknown string enum literal '{s}'"
  | [x], s =>
      if x == s then .ok ()
      else .error s!"unknown string enum literal '{s}'"
  | x :: x₂ :: rest, s =>
      if x == s then .ok (.inl ())
      else do return .inr (← decodeStrEnumVal (x₂ :: rest) s)

mutual
  def decodeBaseVal : (b : BaseTy) → Json → Except String (SemTy (fun _ => Unit) b.toRTy)
    | .str,  j => j.getStr?
    | .big,  j => decodeBigIntJson j
    | .bool, j => j.getBool?
    | .strEnum ls, j => do
        let s ← j.getStr?
        decodeStrEnumVal ls s
    | .brand _ c, j => decodeBaseVal c j
    | .record fs, j =>
        match j with
        | .obj kvs =>
            if kvs.toList.length != fs.length then
              .error s!"record key count mismatch: expected {fs.length}, got {kvs.toList.length}"
            else
              decodeFieldsVal fs j
        | _ => .error "expected JSON object for record"
    | .union disc vs, j =>
        match j with
        | .obj kvs =>
            match j.getObjVal? disc with
            | .ok (.str tag) => decodeVariantsVal disc tag kvs.toList.length vs j
            | _ => .error s!"expected string discriminant '{disc}' in union JSON object"
        | _ => .error "expected JSON object for union"

  def decodeFieldsVal : (fs : List (String × Bool × BaseTy)) → Json →
      Except String (SemTy (fun _ => Unit) (fieldsToRTy fs))
    | [], _ => .ok ()
    | (k, opt, b) :: rest, j => do
        let v ← decodeOptBaseVal opt b (← j.getObjVal? k)
        let r ← decodeFieldsVal rest j
        return (v, r)

  def decodeVariantsVal (disc tag : String) (keyCount : Nat) :
      (vs : List (String × List (String × Bool × BaseTy))) → Json →
      Except String (SemTy (fun _ => Unit) (variantsToRTy vs))
    | [], _ => .error s!"unknown union variant '{tag}' for discriminant '{disc}'"
    | [(t, fs)], j =>
        if t == tag then
          if keyCount != fs.length + 1 then
            .error s!"union variant '{tag}' key count mismatch: expected {fs.length + 1}, got {keyCount}"
          else
            decodeFieldsVal fs j
        else
          .error s!"unknown union variant '{tag}' for discriminant '{disc}'"
    | (t, fs) :: v :: rest, j =>
        if t == tag then
          if keyCount != fs.length + 1 then
            .error s!"union variant '{tag}' key count mismatch: expected {fs.length + 1}, got {keyCount}"
          else do
            return .inl (← decodeFieldsVal fs j)
        else do
          return .inr (← decodeVariantsVal disc tag keyCount (v :: rest) j)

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

private def encodeStrEnumVal : (ls : List String) →
    SemTy (fun _ => Unit) (strEnumToRTy ls) → String
  | [], ()                  => ""
  | [x], ()                 => x
  | x :: _ :: _, .inl ()    => x
  | _ :: x₂ :: rest, .inr r => encodeStrEnumVal (x₂ :: rest) r

mutual
  def encodeBaseVal : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → Json
    | .str,  s => Json.str s
    | .big,  n => mkBigIntJson n
    | .bool, b => Json.bool b
    | .strEnum ls, v => Json.str (encodeStrEnumVal ls v)
    | .brand _ c, v => encodeBaseVal c v
    | .record fs, v => Json.mkObj (encodeFieldsVal fs v)
    | .union disc vs, v => Json.mkObj (encodeVariantsVal disc vs v)

  def encodeFieldsVal : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → List (String × Json)
    | [], _ => []
    | (k, opt, b) :: rest, (v, r) =>
        (k, encodeOptBaseVal opt b v) :: encodeFieldsVal rest r

  def encodeVariantsVal (disc : String) :
      (vs : List (String × List (String × Bool × BaseTy))) →
      SemTy (fun _ => Unit) (variantsToRTy vs) → List (String × Json)
    | [], () => []
    | [(t, fs)], v => (disc, Json.str t) :: encodeFieldsVal fs v
    | (t, fs) :: _ :: _, .inl v => (disc, Json.str t) :: encodeFieldsVal fs v
    | _ :: v :: rest, .inr r => encodeVariantsVal disc (v :: rest) r

  def encodeOptBaseVal : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → Json
    | false, b, v => encodeBaseVal b v
    | true,  b, .inl x => encodeBaseVal b x
    | true,  _, .inr _ => mkUndefJson
end

@[reducible] def encodeDataVal (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) : Json :=
  encodeOptBaseVal d.opt d.base v

/-! ## 2. Term-Seam & Non-Interference Differential Oracle (`evalProjectExport`) -/

private def applySemFn (ret : DataTy) :
    (ps : List DataTy) → SemTy (fun _ => Unit) (paramsToRTy ps ret.toRTy) →
    List Json → Except String (SemTy (fun _ => Unit) ret.toRTy)
  | [], v, [] => .ok v
  | p :: ps, f, argJ :: rest => do
      let a ← decodeDataVal p argJ
      applySemFn ret ps (f a) rest
  | _, _, _ => .error "Argument count mismatch."

def evalProjectExport (p : VerifiedProject) (rootMod exportName : String) (args : List Json) :
    Except String Json := do
  let some i := (List.finRange p.numMods).find? (fun i => (p.dag.impl i).base.modName == rootMod)
    | .error s!"Sound module '{rootMod}' not found."
  let cm := p.dag.impl i
  let some ⟨sig, expVal⟩ := projectExportSem exportName cm.surface.exports (p.eval i)
    | .error s!"Export '{exportName}' not found."
  match sig, expVal with
  | .fn f, fnVal =>
      let out ← applySemFn f.ret f.params fnVal args
      .ok (encodeDataVal f.ret out)
  | .val d, v =>
      if args.isEmpty then .ok (encodeDataVal d v)
      else .error s!"Export '{exportName}' is not a function."

end SoundTs
