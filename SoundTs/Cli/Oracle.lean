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
  def decodeJsonBaseVal : (b : BaseTy) → Json → Except String (SemTy (fun _ => Unit) b.toRTy)
    | .str,  j => j.getStr?
    | .big,  j => decodeBigIntJson j
    | .bool, j => j.getBool?
    | .strEnum ls, j => do
        let s ← j.getStr?
        decodeStrEnumVal ls s
    | .list opt b, j =>
        match j with
        | .arr xs => decodeJsonListVal opt b xs.toList
        | _ => .error "expected JSON array for list"
    | .brand _ c, j => decodeJsonBaseVal c j
    | .record fs, j =>
        match j with
        | .obj kvs =>
            if kvs.toList.length != fs.length then
              .error s!"record key count mismatch: expected {fs.length}, got {kvs.toList.length}"
            else
              decodeJsonFieldsVal fs j
        | _ => .error "expected JSON object for record"
    | .union disc vs, j =>
        match j with
        | .obj kvs =>
            match j.getObjVal? disc with
            | .ok (.str tag) => decodeJsonVariantsVal disc tag kvs.toList.length vs j
            | _ => .error s!"expected string discriminant '{disc}' in union JSON object"
        | _ => .error "expected JSON object for union"
  termination_by b _ => (sizeOf b, 0)

  def decodeJsonFieldsVal : (fs : List (String × Bool × BaseTy)) → Json →
      Except String (SemTy (fun _ => Unit) (fieldsToRTy fs))
    | [], _ => .ok ()
    | (k, opt, b) :: rest, j => do
        let v ← decodeJsonOptBaseVal opt b (← j.getObjVal? k)
        let r ← decodeJsonFieldsVal rest j
        return (v, r)
  termination_by fs _ => (sizeOf fs, 0)

  def decodeJsonVariantsVal (disc tag : String) (keyCount : Nat) :
      (vs : List (String × List (String × Bool × BaseTy))) → Json →
      Except String (SemTy (fun _ => Unit) (variantsToRTy vs))
    | [], _ => .error s!"unknown union variant '{tag}' for discriminant '{disc}'"
    | [(t, fs)], j =>
        if t == tag then
          if keyCount != fs.length + 1 then
            .error s!"union variant '{tag}' key count mismatch: expected {fs.length + 1}, got {keyCount}"
          else
            decodeJsonFieldsVal fs j
        else
          .error s!"unknown union variant '{tag}' for discriminant '{disc}'"
    | (t, fs) :: v :: rest, j =>
        if t == tag then
          if keyCount != fs.length + 1 then
            .error s!"union variant '{tag}' key count mismatch: expected {fs.length + 1}, got {keyCount}"
          else do
            return .inl (← decodeJsonFieldsVal fs j)
        else do
          return .inr (← decodeJsonVariantsVal disc tag keyCount (v :: rest) j)
  termination_by vs _ => (sizeOf vs, 0)

  def decodeJsonOptBaseVal : (opt : Bool) → (b : BaseTy) → Json →
      Except String (SemTy (fun _ => Unit) (optRTy opt b.toRTy))
    | false, b, j => decodeJsonBaseVal b j
    | true,  b, j =>
        if isUndefJson j then .ok (.inr false)
        else do return .inl (← decodeJsonBaseVal b j)
  termination_by _ b _ => (sizeOf b, 1)

  def decodeJsonListVal (opt : Bool) (b : BaseTy) :
      List Json → Except String (List (SemTy (fun _ => Unit) (optRTy opt b.toRTy)))
    | []        => .ok []
    | j :: rest => do
        let x ← decodeJsonOptBaseVal opt b j
        let xs ← decodeJsonListVal opt b rest
        return x :: xs
  termination_by js => (sizeOf b, 2 + sizeOf js)
end

@[reducible] def decodeJsonDataVal (d : DataTy) (j : Json) :
    Except String (SemTy (fun _ => Unit) d.toRTy) :=
  decodeJsonOptBaseVal d.opt d.base j

private def encodeStrEnumVal : (ls : List String) →
    SemTy (fun _ => Unit) (strEnumToRTy ls) → String
  | [], ()                  => ""
  | [x], ()                 => x
  | x :: _ :: _, .inl ()    => x
  | _ :: x₂ :: rest, .inr r => encodeStrEnumVal (x₂ :: rest) r

mutual
  def encodeJsonBaseVal : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → Json
    | .str,  s => Json.str s
    | .big,  n => mkBigIntJson n
    | .bool, b => Json.bool b
    | .strEnum ls, v => Json.str (encodeStrEnumVal ls v)
    | .list opt b, xs => Json.arr (encodeJsonListVal opt b xs).toArray
    | .brand _ c, v => encodeJsonBaseVal c v
    | .record fs, v => Json.mkObj (encodeJsonFieldsVal fs v)
    | .union disc vs, v => Json.mkObj (encodeJsonVariantsVal disc vs v)
  termination_by b _ => (sizeOf b, 0)

  def encodeJsonFieldsVal : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → List (String × Json)
    | [], _ => []
    | (k, opt, b) :: rest, (v, r) =>
        (k, encodeJsonOptBaseVal opt b v) :: encodeJsonFieldsVal rest r
  termination_by fs _ => (sizeOf fs, 0)

  def encodeJsonVariantsVal (disc : String) :
      (vs : List (String × List (String × Bool × BaseTy))) →
      SemTy (fun _ => Unit) (variantsToRTy vs) → List (String × Json)
    | [], () => []
    | [(t, fs)], v => (disc, Json.str t) :: encodeJsonFieldsVal fs v
    | (t, fs) :: _ :: _, .inl v => (disc, Json.str t) :: encodeJsonFieldsVal fs v
    | _ :: v :: rest, .inr r => encodeJsonVariantsVal disc (v :: rest) r
  termination_by vs _ => (sizeOf vs, 0)

  def encodeJsonOptBaseVal : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → Json
    | false, b, v => encodeJsonBaseVal b v
    | true,  b, .inl x => encodeJsonBaseVal b x
    | true,  _, .inr _ => mkUndefJson
  termination_by _ b _ => (sizeOf b, 1)

  def encodeJsonListVal (opt : Bool) (b : BaseTy) :
      List (SemTy (fun _ => Unit) (optRTy opt b.toRTy)) → List Json
    | []        => []
    | x :: rest => encodeJsonOptBaseVal opt b x :: encodeJsonListVal opt b rest
  termination_by xs => (sizeOf b, 2 + xs.length)
end

@[reducible] def encodeJsonDataVal (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) : Json :=
  encodeJsonOptBaseVal d.opt d.base v

/-! ## 2. Term-Seam & Non-Interference Differential Oracle (`evalProjectExport`) -/

private def applySemFn (ret : DataTy) :
    (ps : List DataTy) → SemTy (fun _ => Unit) (paramsToRTy ps ret.toRTy) →
    List Json → Except String (SemTy (fun _ => Unit) ret.toRTy)
  | [], v, [] => .ok v
  | p :: ps, f, argJ :: rest => do
      let a ← decodeJsonDataVal p argJ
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
      .ok (encodeJsonDataVal f.ret out)
  | .val d, v =>
      if args.isEmpty then .ok (encodeJsonDataVal d v)
      else .error s!"Export '{exportName}' is not a function."

/-! ## 3. Algebraic Effect Differential Oracle (`runProjectEff`) -/

private def decodeEffArgs :
    (ps : List DataTy) → List Json →
    Except String (SemEnv tsEffTypeEnv (ps.map DataTy.toRTy))
  | [], [] => .ok ()
  | p :: ps, argJ :: rest => do
      let v ← decodeJsonDataVal p argJ
      let tl ← decodeEffArgs ps rest
      pure (liftSemData p v, tl)
  | _, _ => .error "Effect function argument count mismatch."

private def decodeScriptedResp (resTy : DataTy) (j : Json) :
    Except String (Except TsVal TsVal) := do
  let kind ← j.getObjVal? "kind" >>= Json.getStr?
  match kind with
  | "ok" =>
      let valJ ← j.getObjVal? "value"
      let v ← decodeJsonDataVal resTy valJ
      pure (.ok (encodeDataVal (ρ := fun _ => Unit) resTy v))
  | "err" =>
      let reason ← j.getObjVal? "reason" >>= Json.getStr?
      pure (.error (.str reason))
  | other => .error s!"Unknown scripted response kind '{other}' (expected 'ok' or 'err')."

private structure DecodedEffHandler where
  cases    : List (TsVal × Except TsVal TsVal)
  fallback : Except TsVal TsVal

private def decodeSingleHandler (label : String) (argTy resTy : DataTy) (tableJ : Json) :
    Except String DecodedEffHandler :=
  match tableJ.getObjVal? label with
  | .error _ =>
      .ok { cases := [], fallback := .error (.str s!"No scripted handler provided for '{label}'.") }
  | .ok hJ =>
      match hJ.getObjVal? "cases" with
      | .ok casesJ => do
          let arr ← casesJ.getArr?
          let cases ← arr.toList.mapM fun entryJ => do
            let aJ ← entryJ.getObjVal? "arg"
            let rJ ← entryJ.getObjVal? "response"
            let a ← decodeJsonDataVal argTy aJ
            let r ← decodeScriptedResp resTy rJ
            pure (encodeDataVal (ρ := fun _ => Unit) argTy a, r)
          let fb ← match hJ.getObjVal? "default" with
            | .ok dJ => decodeScriptedResp resTy dJ
            | .error _ => pure (.error (.str s!"No matching scripted case for '{label}'."))
          pure { cases := cases, fallback := fb }
      | .error _ => do
          let fb ← decodeScriptedResp resTy hJ
          pure { cases := [], fallback := fb }

private def evalDecodedHandler (tbl : List (String × DecodedEffHandler))
    (name : String) (arg : TsVal) : Except TsVal TsVal :=
  match tbl.find? (fun p => p.1 == name) with
  | none => .error (.str s!"Unknown capability/resource '{name}'.")
  | some (_, h) =>
      match h.cases.find? (fun p => p.1 == arg) with
      | some (_, r) => r
      | none        => h.fallback

private def encodeTsValJson (d : DataTy) (v : TsVal) : Json :=
  encodeJsonDataVal d (decodeDataVal (ρ := fun _ => Unit) d v)

private def encodeEffOutcome (retTy : DataTy) : ValOutcome TsVal → Json
  | .ok v =>
      Json.mkObj [("kind", Json.str "ok"), ("value", encodeTsValJson retTy v)]
  | .err (.str reason) =>
      Json.mkObj [("kind", Json.str "err"), ("reason", Json.str reason)]
  | .err _ =>
      Json.mkObj [("kind", Json.str "err"), ("reason", Json.str "<non-string error>")]
  | .cancelled =>
      Json.mkObj [("kind", Json.str "err"), ("reason", Json.str "cancelled")]

private def encodeEffEvent (capSpecs : List CapSpec) (resSpecs : List ResSpec) :
    ValEvent String String TsVal → Json
  | .ext name arg resp =>
      let (argJ, respJ) := match capSpecs.find? (fun c => c.capName == name) with
        | some c => (encodeTsValJson c.argTy arg, encodeTsValJson c.resTy resp)
        | none   => (Json.null, Json.null)
      Json.mkObj [
        ("kind", Json.str "ext"),
        ("name", Json.str name),
        ("arg",  argJ),
        ("resp", respJ)
      ]
  | .acquire res h =>
      let hJ := match resSpecs.find? (fun r => r.resName == res) with
        | some r => encodeTsValJson r.handleTy h
        | none   => Json.null
      Json.mkObj [
        ("kind",     Json.str "acquire"),
        ("resource", Json.str res),
        ("handle",   hJ)
      ]
  | .release res h =>
      let hJ := match resSpecs.find? (fun r => r.resName == res) with
        | some r => encodeTsValJson r.handleTy h
        | none   => Json.null
      Json.mkObj [
        ("kind",     Json.str "release"),
        ("resource", Json.str res),
        ("handle",   hJ)
      ]

def runProjectEff (p : VerifiedProject) (rootMod fnName : String)
    (args : List Json) (extHandlers resHandlers : Json) :
    Except String Json := do
  let some i := (List.finRange p.numMods).find? (fun i => (p.dag.impl i).base.modName == rootMod)
    | .error s!"Sound module '{rootMod}' not found."
  let cm := p.dag.impl i
  let some fn := cm.effFns.find? (fun f => f.fnName == fnName)
    | .error s!"Effectful function '{fnName}' not found in module '{rootMod}'."
  let argEnv ← decodeEffArgs fn.paramTys args
  let extTbl ← fn.capSpecs.mapM fun c => do
    let h ← decodeSingleHandler c.capName c.argTy c.resTy extHandlers
    pure (c.capName, h)
  let resTbl ← fn.resSpecs.mapM fun r => do
    let h ← decodeSingleHandler r.resName r.argTy r.handleTy resHandlers
    pure (r.resName, h)
  let (outcome, trace) := fn.runScripted
    (evalDecodedHandler extTbl)
    (evalDecodedHandler resTbl)
    (p.evalDepEnvEff i)
    argEnv
  let traceJ := Json.arr (trace.map (encodeEffEvent fn.capSpecs fn.resSpecs)).toArray
  pure (Json.mkObj [
    ("ok",      Json.bool true),
    ("outcome", encodeEffOutcome fn.retTy outcome),
    ("trace",   traceJ)
  ])

end SoundTs
