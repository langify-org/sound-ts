/-
  SoundTs.JsonCodec — JSON serialization / deserialization for `SoundTs` AST, Programs, Values, Outcomes, and Batch CLI
  (Kept separate from `SoundTs.Soundness` / `SoundTs.MetaTheory` so verified proofs remain minimal & pure.)
-/
import Lean.Data.Json
import SoundTs.MetaTheory
import SoundTs.Diagnostics

namespace SoundTs.JsonCodec

open Lean

private def getOptField {α : Type} [FromJson α] (j : Json) (k : String) : Except String (Option α) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v => (fromJson? v : Except String α).map some

private def parseArrayMap {α : Type} (j : Json) (f : Json → Except String α) : Except String (List α) := do
  let arr ← j.getArr?
  let xs ← arr.toList.mapM f
  return xs

private def parseKvPair {α : Type} (j : Json) (f : Json → Except String α) : Except String (String × α) := do
  let arr ← j.getArr?
  if h : arr.size = 2 then
    let k ← fromJson? (arr[0]'(by omega))
    let v ← f (arr[1]'(by omega))
    return (k, v)
  else
    throw s!"expected 2-element array [key, val], got {j.compress}"

private def parseCaseTriple {α : Type} (j : Json) (f : Json → Except String α) :
    Except String (String × String × α) := do
  let arr ← j.getArr?
  if h : arr.size = 3 then
    let tag ← fromJson? (arr[0]'(by omega))
    let binder ← fromJson? (arr[1]'(by omega))
    let body ← f (arr[2]'(by omega))
    return (tag, binder, body)
  else
    throw s!"expected 3-element array [tag, binder, expr], got {j.compress}"

private def kvPairToJson {α : Type} (f : α → Json) (kv : String × α) : Json :=
  Json.arr #[toJson kv.1, f kv.2]

private def caseTripleToJson {α : Type} (f : α → Json) (c : String × String × α) : Json :=
  Json.arr #[toJson c.1, toJson c.2.1, f c.2.2]

private def parseIntJson (j : Json) : Except String Int :=
  match j with
  | .str s =>
      match s.toInt? with
      | some n => .ok n
      | none => .error s!"invalid decimal integer string: {s}"
  | _ => (fromJson? j : Except String Int)

/-! ## UnOp, BinOp, Layer -/

instance : ToJson UnOp where
  toJson
    | .negInt => Json.str "negInt"
    | .negSafeInt => Json.str "negSafeInt"
    | .safeIntToInt => Json.str "safeIntToInt"
    | .notBool => Json.str "notBool"
    | .strLen => Json.str "strLen"

instance : FromJson UnOp where
  fromJson? j := do
    match ← j.getStr? with
    | "negInt" | "neg" => return .negInt
    | "negSafeInt" => return .negSafeInt
    | "safeIntToInt" => return .safeIntToInt
    | "notBool" | "not" => return .notBool
    | "strLen" => return .strLen
    | s => throw s!"unknown UnOp: {s}"

instance : ToJson BinOp where
  toJson
    | .add => Json.str "add"
    | .sub => Json.str "sub"
    | .mul => Json.str "mul"
    | .strConcat => Json.str "strConcat"
    | .eqInt => Json.str "eqInt"
    | .eqStr => Json.str "eqStr"
    | .eqBool => Json.str "eqBool"
    | .ltInt => Json.str "ltInt"
    | .andBool => Json.str "andBool"
    | .orBool => Json.str "orBool"
    | .safeDiv => Json.str "safeDiv"
    | .safeAdd => Json.str "safeAdd"
    | .safeSub => Json.str "safeSub"
    | .safeMul => Json.str "safeMul"
    | .safeDiv53 => Json.str "safeDiv53"
    | .eqSafeInt => Json.str "eqSafeInt"
    | .ltSafeInt => Json.str "ltSafeInt"

instance : FromJson BinOp where
  fromJson? j := do
    match ← j.getStr? with
    | "add" => return .add
    | "sub" => return .sub
    | "mul" => return .mul
    | "strConcat" => return .strConcat
    | "eqInt" => return .eqInt
    | "eqStr" => return .eqStr
    | "eqBool" => return .eqBool
    | "ltInt" => return .ltInt
    | "andBool" => return .andBool
    | "orBool" => return .orBool
    | "safeDiv" => return .safeDiv
    | "safeAdd" => return .safeAdd
    | "safeSub" => return .safeSub
    | "safeMul" => return .safeMul
    | "safeDiv53" => return .safeDiv53
    | "eqSafeInt" => return .eqSafeInt
    | "ltSafeInt" => return .ltSafeInt
    | s => throw s!"unknown BinOp: {s}"

instance : ToJson Layer where
  toJson
    | .core => Json.str "core"
    | .shell => Json.str "shell"

instance : FromJson Layer where
  fromJson? j := do
    match ← j.getStr? with
    | "core" => return .core
    | "shell" => return .shell
    | s => throw s!"unknown Layer: {s}"

/-! ## Ty -/

partial def tyToJson : Ty → Json
  | .int => Json.mkObj [("tag", Json.str "int")]
  | .safeInt => Json.mkObj [("tag", Json.str "safeInt")]
  | .str => Json.mkObj [("tag", Json.str "str")]
  | .bool => Json.mkObj [("tag", Json.str "bool")]
  | .unit => Json.mkObj [("tag", Json.str "unit")]
  | .list elem => Json.mkObj [("tag", Json.str "list"), ("elem", tyToJson elem)]
  | .option elem => Json.mkObj [("tag", Json.str "option"), ("elem", tyToJson elem)]
  | .record fields =>
      Json.mkObj [("tag", Json.str "record"), ("fields", Json.arr (fields.map (kvPairToJson tyToJson)).toArray)]
  | .adt variants =>
      Json.mkObj [("tag", Json.str "adt"), ("variants", Json.arr (variants.map (kvPairToJson tyToJson)).toArray)]
  | .result okTy errTy =>
      Json.mkObj [("tag", Json.str "result"), ("ok", tyToJson okTy), ("err", tyToJson errTy)]
  | .effect okTy errTy =>
      Json.mkObj [("tag", Json.str "effect"), ("ok", tyToJson okTy), ("err", tyToJson errTy)]
  | .fn isShell params retTy =>
      Json.mkObj [
        ("tag", Json.str "fn"), ("isShell", toJson isShell),
        ("params", Json.arr (params.map tyToJson).toArray), ("retTy", tyToJson retTy)
      ]
  | .brand name =>
      Json.mkObj [("tag", Json.str "brand"), ("name", toJson name)]

partial def tyFromJson (j : Json) : Except String Ty := do
  let tag ← j.getObjValAs? String "tag"
  match tag with
  | "int" => return .int
  | "safeInt" => return .safeInt
  | "str" => return .str
  | "bool" => return .bool
  | "unit" => return .unit
  | "list" =>
      let elem ← tyFromJson (← j.getObjVal? "elem")
      return .list elem
  | "option" =>
      let elem ← tyFromJson (← j.getObjVal? "elem")
      return .option elem
  | "record" =>
      let fields ← parseArrayMap (← j.getObjVal? "fields") (fun p => parseKvPair p tyFromJson)
      return .record fields
  | "adt" =>
      let variants ← parseArrayMap (← j.getObjVal? "variants") (fun p => parseKvPair p tyFromJson)
      return .adt variants
  | "result" =>
      let okTy ← tyFromJson (← j.getObjVal? "ok")
      let errTy ← tyFromJson (← j.getObjVal? "err")
      return .result okTy errTy
  | "effect" =>
      let okTy ← tyFromJson (← j.getObjVal? "ok")
      let errTy ← tyFromJson (← j.getObjVal? "err")
      return .effect okTy errTy
  | "fn" =>
      let isShell ← j.getObjValAs? Bool "isShell"
      let params ← parseArrayMap (← j.getObjVal? "params") tyFromJson
      let retTy ← tyFromJson (← j.getObjVal? "retTy")
      return .fn isShell params retTy
  | "brand" =>
      let name ← j.getObjValAs? String "name"
      return .brand name
  | _ => throw s!"unknown Ty tag: {tag}"

instance : ToJson Ty := ⟨tyToJson⟩
instance : FromJson Ty := ⟨tyFromJson⟩

/-! ## Expr -/

partial def exprToJson : Expr → Json
  | .intLit n => Json.mkObj [("tag", Json.str "intLit"), ("val", toJson (toString n))]
  | .safeIntLit n => Json.mkObj [("tag", Json.str "safeIntLit"), ("val", toJson n)]
  | .strLit s => Json.mkObj [("tag", Json.str "strLit"), ("val", toJson s)]
  | .boolLit b => Json.mkObj [("tag", Json.str "boolLit"), ("val", toJson b)]
  | .unitLit => Json.mkObj [("tag", Json.str "unitLit")]
  | .var x => Json.mkObj [("tag", Json.str "var"), ("name", toJson x)]
  | .letConst x annTy rhs body =>
      Json.mkObj [
        ("tag", Json.str "letConst"), ("name", toJson x), ("ty", tyToJson annTy),
        ("rhs", exprToJson rhs), ("body", exprToJson body)
      ]
  | .unOp op arg =>
      Json.mkObj [("tag", Json.str "unOp"), ("op", toJson op), ("arg", exprToJson arg)]
  | .binOp op lhs rhs =>
      Json.mkObj [("tag", Json.str "binOp"), ("op", toJson op), ("lhs", exprToJson lhs), ("rhs", exprToJson rhs)]
  | .intToSafeInt arg =>
      Json.mkObj [("tag", Json.str "intToSafeInt"), ("arg", exprToJson arg)]
  | .ifElse c t e =>
      Json.mkObj [("tag", Json.str "ifElse"), ("cond", exprToJson c), ("thenBr", exprToJson t), ("elseBr", exprToJson e)]
  | .recordLit fields =>
      Json.mkObj [("tag", Json.str "recordLit"), ("fields", Json.arr (fields.map (kvPairToJson exprToJson)).toArray)]
  | .fieldGet target field =>
      Json.mkObj [("tag", Json.str "fieldGet"), ("target", exprToJson target), ("field", toJson field)]
  | .adtCtor tag payload adtTy =>
      Json.mkObj [("tag", Json.str "adtCtor"), ("ctorTag", toJson tag), ("payload", exprToJson payload), ("adtTy", tyToJson adtTy)]
  | .switch scrut cases =>
      Json.mkObj [("tag", Json.str "switch"), ("scrut", exprToJson scrut), ("cases", Json.arr (cases.map (caseTripleToJson exprToJson)).toArray)]
  | .optNone elemTy =>
      Json.mkObj [("tag", Json.str "optNone"), ("elemTy", tyToJson elemTy)]
  | .optSome val =>
      Json.mkObj [("tag", Json.str "optSome"), ("val", exprToJson val)]
  | .matchOpt scrut someVar someBr noneBr =>
      Json.mkObj [
        ("tag", Json.str "matchOpt"), ("scrut", exprToJson scrut),
        ("someVar", toJson someVar), ("someBr", exprToJson someBr), ("noneBr", exprToJson noneBr)
      ]
  | .ok val errTy =>
      Json.mkObj [("tag", Json.str "ok"), ("val", exprToJson val), ("errTy", tyToJson errTy)]
  | .err val okTy =>
      Json.mkObj [("tag", Json.str "err"), ("val", exprToJson val), ("okTy", tyToJson okTy)]
  | .matchResult scrut okVar okBr errVar errBr =>
      Json.mkObj [
        ("tag", Json.str "matchResult"), ("scrut", exprToJson scrut),
        ("okVar", toJson okVar), ("okBr", exprToJson okBr),
        ("errVar", toJson errVar), ("errBr", exprToJson errBr)
      ]
  | .schemaDecode schemaName raw =>
      Json.mkObj [("tag", Json.str "schemaDecode"), ("schemaName", toJson schemaName), ("raw", exprToJson raw)]
  | .brandUnwrap target =>
      Json.mkObj [("tag", Json.str "brandUnwrap"), ("target", exprToJson target)]
  | .listLit elemTy elems =>
      Json.mkObj [("tag", Json.str "listLit"), ("elemTy", tyToJson elemTy), ("elems", Json.arr (elems.map exprToJson).toArray)]
  | .listMap xs elemVar body =>
      Json.mkObj [("tag", Json.str "listMap"), ("xs", exprToJson xs), ("elemVar", toJson elemVar), ("body", exprToJson body)]
  | .listFilter xs elemVar pred =>
      Json.mkObj [("tag", Json.str "listFilter"), ("xs", exprToJson xs), ("elemVar", toJson elemVar), ("pred", exprToJson pred)]
  | .listReduce xs init accVar elemVar body =>
      Json.mkObj [
        ("tag", Json.str "listReduce"), ("xs", exprToJson xs), ("init", exprToJson init),
        ("accVar", toJson accVar), ("elemVar", toJson elemVar), ("body", exprToJson body)
      ]
  | .callFunc fnName args =>
      Json.mkObj [("tag", Json.str "callFunc"), ("fnName", toJson fnName), ("args", Json.arr (args.map exprToJson).toArray)]
  | .lam isShell params retTy body =>
      Json.mkObj [
        ("tag", Json.str "lam"), ("isShell", toJson isShell),
        ("params", Json.arr (params.map (kvPairToJson tyToJson)).toArray),
        ("retTy", tyToJson retTy), ("body", exprToJson body)
      ]
  | .callClosure callee args =>
      Json.mkObj [("tag", Json.str "callClosure"), ("callee", exprToJson callee), ("args", Json.arr (args.map exprToJson).toArray)]
  | .effectSucceed val errTy =>
      Json.mkObj [("tag", Json.str "effectSucceed"), ("val", exprToJson val), ("errTy", tyToJson errTy)]
  | .effectFail errExpr okTy =>
      Json.mkObj [("tag", Json.str "effectFail"), ("err", exprToJson errExpr), ("okTy", tyToJson okTy)]
  | .effectBind eff varName cont =>
      Json.mkObj [("tag", Json.str "effectBind"), ("eff", exprToJson eff), ("varName", toJson varName), ("cont", exprToJson cont)]
  | .effectCatch eff errVar handler =>
      Json.mkObj [("tag", Json.str "effectCatch"), ("eff", exprToJson eff), ("errVar", toJson errVar), ("handler", exprToJson handler)]
  | .ffiCall ffiName args =>
      Json.mkObj [("tag", Json.str "ffiCall"), ("ffiName", toJson ffiName), ("args", Json.arr (args.map exprToJson).toArray)]
  | .throwExpr msg =>
      Json.mkObj [("tag", Json.str "throwExpr"), ("msg", toJson msg)]
  | .whileLoop cond body =>
      Json.mkObj [("tag", Json.str "whileLoop"), ("cond", exprToJson cond), ("body", exprToJson body)]
  | .mutateHeap key val =>
      Json.mkObj [("tag", Json.str "mutateHeap"), ("key", toJson key), ("val", exprToJson val)]
  | .readHeap key =>
      Json.mkObj [("tag", Json.str "readHeap"), ("key", toJson key)]
  | .impureGlobal key =>
      Json.mkObj [("tag", Json.str "impureGlobal"), ("key", toJson key)]
  | .unsafeCast target asTy =>
      Json.mkObj [("tag", Json.str "unsafeCast"), ("target", exprToJson target), ("asTy", tyToJson asTy)]
  | .forgeBrand schemaName raw =>
      Json.mkObj [("tag", Json.str "forgeBrand"), ("schemaName", toJson schemaName), ("raw", exprToJson raw)]
  | .switchWithDefault scrut cases defaultBr =>
      Json.mkObj [
        ("tag", Json.str "switchWithDefault"), ("scrut", exprToJson scrut),
        ("cases", Json.arr (cases.map (caseTripleToJson exprToJson)).toArray),
        ("defaultBr", exprToJson defaultBr)
      ]
  | .uncheckedSafeIntArith op lhs rhs =>
      Json.mkObj [("tag", Json.str "uncheckedSafeIntArith"), ("op", toJson op), ("lhs", exprToJson lhs), ("rhs", exprToJson rhs)]

partial def exprFromJson (j : Json) : Except String Expr := do
  let tag ← j.getObjValAs? String "tag"
  match tag with
  | "intLit" =>
      let n ← parseIntJson (← j.getObjVal? "val")
      return .intLit n
  | "safeIntLit" =>
      let n ← parseIntJson (← j.getObjVal? "val")
      return .safeIntLit n
  | "strLit" =>
      let s ← j.getObjValAs? String "val"
      return .strLit s
  | "boolLit" =>
      let b ← j.getObjValAs? Bool "val"
      return .boolLit b
  | "unitLit" => return .unitLit
  | "var" =>
      let name ← j.getObjValAs? String "name"
      return .var name
  | "letConst" =>
      let x ← j.getObjValAs? String "name"
      let annTy ← tyFromJson (← j.getObjVal? "ty")
      let rhs ← exprFromJson (← j.getObjVal? "rhs")
      let body ← exprFromJson (← j.getObjVal? "body")
      return .letConst x annTy rhs body
  | "unOp" =>
      let op ← j.getObjValAs? UnOp "op"
      let arg ← exprFromJson (← j.getObjVal? "arg")
      return .unOp op arg
  | "binOp" =>
      let op ← j.getObjValAs? BinOp "op"
      let lhs ← exprFromJson (← j.getObjVal? "lhs")
      let rhs ← exprFromJson (← j.getObjVal? "rhs")
      return .binOp op lhs rhs
  | "intToSafeInt" =>
      let arg ← exprFromJson (← j.getObjVal? "arg")
      return .intToSafeInt arg
  | "ifElse" =>
      let c ← exprFromJson (← j.getObjVal? "cond")
      let t ← exprFromJson (← j.getObjVal? "thenBr")
      let e ← exprFromJson (← j.getObjVal? "elseBr")
      return .ifElse c t e
  | "recordLit" =>
      let fields ← parseArrayMap (← j.getObjVal? "fields") (fun p => parseKvPair p exprFromJson)
      return .recordLit fields
  | "fieldGet" =>
      let target ← exprFromJson (← j.getObjVal? "target")
      let field ← j.getObjValAs? String "field"
      return .fieldGet target field
  | "adtCtor" =>
      let ctorTag ← j.getObjValAs? String "ctorTag"
      let payload ← exprFromJson (← j.getObjVal? "payload")
      let adtTy ← tyFromJson (← j.getObjVal? "adtTy")
      return .adtCtor ctorTag payload adtTy
  | "switch" =>
      let scrut ← exprFromJson (← j.getObjVal? "scrut")
      let cases ← parseArrayMap (← j.getObjVal? "cases") (fun c => parseCaseTriple c exprFromJson)
      return .switch scrut cases
  | "optNone" =>
      let elemTy ← tyFromJson (← j.getObjVal? "elemTy")
      return .optNone elemTy
  | "optSome" =>
      let val ← exprFromJson (← j.getObjVal? "val")
      return .optSome val
  | "matchOpt" =>
      let scrut ← exprFromJson (← j.getObjVal? "scrut")
      let someVar ← j.getObjValAs? String "someVar"
      let someBr ← exprFromJson (← j.getObjVal? "someBr")
      let noneBr ← exprFromJson (← j.getObjVal? "noneBr")
      return .matchOpt scrut someVar someBr noneBr
  | "ok" =>
      let val ← exprFromJson (← j.getObjVal? "val")
      let errTy ← tyFromJson (← j.getObjVal? "errTy")
      return .ok val errTy
  | "err" =>
      let val ← exprFromJson (← j.getObjVal? "val")
      let okTy ← tyFromJson (← j.getObjVal? "okTy")
      return .err val okTy
  | "matchResult" =>
      let scrut ← exprFromJson (← j.getObjVal? "scrut")
      let okVar ← j.getObjValAs? String "okVar"
      let okBr ← exprFromJson (← j.getObjVal? "okBr")
      let errVar ← j.getObjValAs? String "errVar"
      let errBr ← exprFromJson (← j.getObjVal? "errBr")
      return .matchResult scrut okVar okBr errVar errBr
  | "schemaDecode" =>
      let schemaName ← j.getObjValAs? String "schemaName"
      let raw ← exprFromJson (← j.getObjVal? "raw")
      return .schemaDecode schemaName raw
  | "brandUnwrap" =>
      let target ← exprFromJson (← j.getObjVal? "target")
      return .brandUnwrap target
  | "listLit" =>
      let elemTy ← tyFromJson (← j.getObjVal? "elemTy")
      let elems ← parseArrayMap (← j.getObjVal? "elems") exprFromJson
      return .listLit elemTy elems
  | "listMap" =>
      let xs ← exprFromJson (← j.getObjVal? "xs")
      let elemVar ← j.getObjValAs? String "elemVar"
      let body ← exprFromJson (← j.getObjVal? "body")
      return .listMap xs elemVar body
  | "listFilter" =>
      let xs ← exprFromJson (← j.getObjVal? "xs")
      let elemVar ← j.getObjValAs? String "elemVar"
      let pred ← exprFromJson (← j.getObjVal? "pred")
      return .listFilter xs elemVar pred
  | "listReduce" =>
      let xs ← exprFromJson (← j.getObjVal? "xs")
      let init ← exprFromJson (← j.getObjVal? "init")
      let accVar ← j.getObjValAs? String "accVar"
      let elemVar ← j.getObjValAs? String "elemVar"
      let body ← exprFromJson (← j.getObjVal? "body")
      return .listReduce xs init accVar elemVar body
  | "callFunc" =>
      let fnName ← j.getObjValAs? String "fnName"
      let args ← parseArrayMap (← j.getObjVal? "args") exprFromJson
      return .callFunc fnName args
  | "lam" =>
      let isShell ← j.getObjValAs? Bool "isShell"
      let params ← parseArrayMap (← j.getObjVal? "params") (fun p => parseKvPair p tyFromJson)
      let retTy ← tyFromJson (← j.getObjVal? "retTy")
      let body ← exprFromJson (← j.getObjVal? "body")
      return .lam isShell params retTy body
  | "callClosure" =>
      let callee ← exprFromJson (← j.getObjVal? "callee")
      let args ← parseArrayMap (← j.getObjVal? "args") exprFromJson
      return .callClosure callee args
  | "effectSucceed" =>
      let val ← exprFromJson (← j.getObjVal? "val")
      let errTy ← tyFromJson (← j.getObjVal? "errTy")
      return .effectSucceed val errTy
  | "effectFail" =>
      let errExpr ← exprFromJson (← j.getObjVal? "err")
      let okTy ← tyFromJson (← j.getObjVal? "okTy")
      return .effectFail errExpr okTy
  | "effectBind" =>
      let eff ← exprFromJson (← j.getObjVal? "eff")
      let varName ← j.getObjValAs? String "varName"
      let cont ← exprFromJson (← j.getObjVal? "cont")
      return .effectBind eff varName cont
  | "effectCatch" =>
      let eff ← exprFromJson (← j.getObjVal? "eff")
      let errVar ← j.getObjValAs? String "errVar"
      let handler ← exprFromJson (← j.getObjVal? "handler")
      return .effectCatch eff errVar handler
  | "ffiCall" =>
      let ffiName ← j.getObjValAs? String "ffiName"
      let args ← parseArrayMap (← j.getObjVal? "args") exprFromJson
      return .ffiCall ffiName args
  | "throwExpr" =>
      let msg ← j.getObjValAs? String "msg"
      return .throwExpr msg
  | "whileLoop" =>
      let cond ← exprFromJson (← j.getObjVal? "cond")
      let body ← exprFromJson (← j.getObjVal? "body")
      return .whileLoop cond body
  | "mutateHeap" =>
      let key ← j.getObjValAs? String "key"
      let val ← exprFromJson (← j.getObjVal? "val")
      return .mutateHeap key val
  | "readHeap" =>
      let key ← j.getObjValAs? String "key"
      return .readHeap key
  | "impureGlobal" =>
      let key ← j.getObjValAs? String "key"
      return .impureGlobal key
  | "unsafeCast" =>
      let target ← exprFromJson (← j.getObjVal? "target")
      let asTy ← tyFromJson (← j.getObjVal? "asTy")
      return .unsafeCast target asTy
  | "forgeBrand" =>
      let schemaName ← j.getObjValAs? String "schemaName"
      let raw ← exprFromJson (← j.getObjVal? "raw")
      return .forgeBrand schemaName raw
  | "switchWithDefault" =>
      let scrut ← exprFromJson (← j.getObjVal? "scrut")
      let cases ← parseArrayMap (← j.getObjVal? "cases") (fun c => parseCaseTriple c exprFromJson)
      let defaultBr ← exprFromJson (← j.getObjVal? "defaultBr")
      return .switchWithDefault scrut cases defaultBr
  | "uncheckedSafeIntArith" =>
      let op ← j.getObjValAs? String "op"
      let lhs ← exprFromJson (← j.getObjVal? "lhs")
      let rhs ← exprFromJson (← j.getObjVal? "rhs")
      return .uncheckedSafeIntArith op lhs rhs
  | _ => throw s!"unknown Expr tag: {tag}"

instance : ToJson Expr := ⟨exprToJson⟩
instance : FromJson Expr := ⟨exprFromJson⟩

/-! ## SourceSpan, Module Declarations & Program -/

instance : ToJson SourceSpan where
  toJson sp := Json.mkObj [
    ("file", toJson sp.file),
    ("line", toJson sp.line),
    ("col", toJson sp.col)
  ]

instance : FromJson SourceSpan where
  fromJson? j := do
    let file ← j.getObjValAs? String "file"
    let line ← j.getObjValAs? Nat "line"
    let col ← j.getObjValAs? Nat "col"
    return { file, line, col }

private def diagCodeToString : DiagCode → String
  | .DuplicateSchema => "DuplicateSchema"
  | .InvalidSchemaBaseTy => "InvalidSchemaBaseTy"
  | .InvalidSchemaPred => "InvalidSchemaPred"
  | .DuplicateFfi => "DuplicateFfi"
  | .InvalidFfiParamNames => "InvalidFfiParamNames"
  | .InvalidFfiBoundaryTy => "InvalidFfiBoundaryTy"
  | .DuplicateFunc => "DuplicateFunc"
  | .InvalidFuncParamNames => "InvalidFuncParamNames"
  | .InvalidFuncTy => "InvalidFuncTy"
  | .ForbiddenThrow => "ForbiddenThrow"
  | .ForbiddenWhile => "ForbiddenWhile"
  | .ForbiddenMutation => "ForbiddenMutation"
  | .ForbiddenReadHeap => "ForbiddenReadHeap"
  | .ForbiddenImpureGlobal => "ForbiddenImpureGlobal"
  | .ForbiddenUnsafeCast => "ForbiddenUnsafeCast"
  | .ForbiddenForgeBrand => "ForbiddenForgeBrand"
  | .ForbiddenSwitchDefault => "ForbiddenSwitchDefault"
  | .UncheckedSafeIntArith => "UncheckedSafeIntArith"
  | .SafeIntOutOfRange => "SafeIntOutOfRange"
  | .ClosureLayerViolation => "ClosureLayerViolation"
  | .CoreUsesEffect => "CoreUsesEffect"
  | .CoreCallsFfi => "CoreCallsFfi"
  | .CoreCallsShell => "CoreCallsShell"
  | .CycleOrForwardCall => "CycleOrForwardCall"
  | .UnknownFunc => "UnknownFunc"
  | .UnknownFfi => "UnknownFfi"
  | .UnknownSchema => "UnknownSchema"
  | .UnknownVar => "UnknownVar"
  | .NonExhaustiveSwitch => "NonExhaustiveSwitch"
  | .DuplicateKey => "DuplicateKey"
  | .TypeMismatch => "TypeMismatch"

instance : ToJson DiagCode where
  toJson c := Json.str (diagCodeToString c)

instance : ToJson Diagnostic where
  toJson d := Json.mkObj [
    ("code", toJson d.code),
    ("declKind", toJson d.declKind),
    ("declName", toJson d.declName),
    ("span", toJson d.span),
    ("message", toJson d.message)
  ]

instance : ToJson SchemaDecl where
  toJson s := Json.mkObj [
    ("name", toJson s.name),
    ("baseTy", tyToJson s.baseTy),
    ("param", toJson s.param),
    ("pred", exprToJson s.pred),
    ("span", toJson s.span)
  ]

instance : FromJson SchemaDecl where
  fromJson? j := do
    let name ← j.getObjValAs? String "name"
    let baseTy ← tyFromJson (← j.getObjVal? "baseTy")
    let param ← j.getObjValAs? String "param"
    let pred ← exprFromJson (← j.getObjVal? "pred")
    let span ← getOptField (α := SourceSpan) j "span"
    return { name, baseTy, param, pred, span }

instance : ToJson FfiDecl where
  toJson d := Json.mkObj [
    ("name", toJson d.name),
    ("params", Json.arr (d.params.map (kvPairToJson tyToJson)).toArray),
    ("okTy", tyToJson d.okTy),
    ("errTy", tyToJson d.errTy),
    ("span", toJson d.span)
  ]

instance : FromJson FfiDecl where
  fromJson? j := do
    let name ← j.getObjValAs? String "name"
    let params ← parseArrayMap (← j.getObjVal? "params") (fun p => parseKvPair p tyFromJson)
    let okTy ← tyFromJson (← j.getObjVal? "okTy")
    let errTy ← tyFromJson (← j.getObjVal? "errTy")
    let span ← getOptField (α := SourceSpan) j "span"
    return { name, params, okTy, errTy, span }

instance : ToJson FuncDecl where
  toJson f := Json.mkObj [
    ("name", toJson f.name),
    ("params", Json.arr (f.params.map (kvPairToJson tyToJson)).toArray),
    ("retTy", tyToJson f.retTy),
    ("body", exprToJson f.body),
    ("exported", toJson f.exported),
    ("layer", toJson f.layer),
    ("span", toJson f.span)
  ]

instance : FromJson FuncDecl where
  fromJson? j := do
    let name ← j.getObjValAs? String "name"
    let params ← parseArrayMap (← j.getObjVal? "params") (fun p => parseKvPair p tyFromJson)
    let retTy ← tyFromJson (← j.getObjVal? "retTy")
    let body ← exprFromJson (← j.getObjVal? "body")
    let exported := (← getOptField j "exported").getD true
    let layer := (← getOptField j "layer").getD .core
    let span ← getOptField (α := SourceSpan) j "span"
    return { name, params, retTy, body, exported, layer, span }

instance : ToJson Program where
  toJson p := Json.mkObj [
    ("schemas", Json.arr (p.schemas.map toJson).toArray),
    ("ffis", Json.arr (p.ffis.map toJson).toArray),
    ("funcs", Json.arr (p.funcs.map toJson).toArray)
  ]

instance : FromJson Program where
  fromJson? j := do
    let schemas ← parseArrayMap (← j.getObjVal? "schemas") fromJson?
    let ffis ← match j.getObjVal? "ffis" with
      | .error _ => pure []
      | .ok .null => pure []
      | .ok arrJson => parseArrayMap arrJson fromJson?
    let funcs ← parseArrayMap (← j.getObjVal? "funcs") fromJson?
    return { schemas, ffis, funcs }

/-! ## Val & Outcome -/

partial def valToJson : Val → Json
  | .vInt n => Json.mkObj [("tag", Json.str "vInt"), ("val", toJson (toString n))]
  | .vSafeInt n => Json.mkObj [("tag", Json.str "vSafeInt"), ("val", toJson n)]
  | .vStr s => Json.mkObj [("tag", Json.str "vStr"), ("val", toJson s)]
  | .vBool b => Json.mkObj [("tag", Json.str "vBool"), ("val", toJson b)]
  | .vUnit => Json.mkObj [("tag", Json.str "vUnit")]
  | .vNone => Json.mkObj [("tag", Json.str "vNone")]
  | .vSome v => Json.mkObj [("tag", Json.str "vSome"), ("val", valToJson v)]
  | .vList xs => Json.mkObj [("tag", Json.str "vList"), ("elems", Json.arr (xs.map valToJson).toArray)]
  | .vRecord fs => Json.mkObj [("tag", Json.str "vRecord"), ("fields", Json.arr (fs.map (kvPairToJson valToJson)).toArray)]
  | .vAdt ctorTag p => Json.mkObj [("tag", Json.str "vAdt"), ("ctorTag", toJson ctorTag), ("payload", valToJson p)]
  | .vOk v => Json.mkObj [("tag", Json.str "vOk"), ("val", valToJson v)]
  | .vErr v => Json.mkObj [("tag", Json.str "vErr"), ("val", valToJson v)]
  | .vEffOk v => Json.mkObj [("tag", Json.str "vEffOk"), ("val", valToJson v)]
  | .vEffFail e => Json.mkObj [("tag", Json.str "vEffFail"), ("val", valToJson e)]
  | .vBrand name raw => Json.mkObj [("tag", Json.str "vBrand"), ("name", toJson name), ("raw", valToJson raw)]
  | .vClosure _ _ _ => Json.mkObj [("tag", Json.str "vClosure")]

partial def valFromJson (j : Json) : Except String Val := do
  let tag ← j.getObjValAs? String "tag"
  match tag with
  | "vInt" => return .vInt (← parseIntJson (← j.getObjVal? "val"))
  | "vSafeInt" => return .vSafeInt (← parseIntJson (← j.getObjVal? "val"))
  | "vStr" => return .vStr (← j.getObjValAs? String "val")
  | "vBool" => return .vBool (← j.getObjValAs? Bool "val")
  | "vUnit" => return .vUnit
  | "vNone" => return .vNone
  | "vSome" => return .vSome (← valFromJson (← j.getObjVal? "val"))
  | "vList" => return .vList (← parseArrayMap (← j.getObjVal? "elems") valFromJson)
  | "vRecord" => return .vRecord (← parseArrayMap (← j.getObjVal? "fields") (fun p => parseKvPair p valFromJson))
  | "vAdt" =>
      let ctorTag ← j.getObjValAs? String "ctorTag"
      let p ← valFromJson (← j.getObjVal? "payload")
      return .vAdt ctorTag p
  | "vOk" => return .vOk (← valFromJson (← j.getObjVal? "val"))
  | "vErr" => return .vErr (← valFromJson (← j.getObjVal? "val"))
  | "vEffOk" => return .vEffOk (← valFromJson (← j.getObjVal? "val"))
  | "vEffFail" => return .vEffFail (← valFromJson (← j.getObjVal? "val"))
  | "vBrand" =>
      let name ← j.getObjValAs? String "name"
      let raw ← valFromJson (← j.getObjVal? "raw")
      return .vBrand name raw
  | "vClosure" => throw "cannot deserialize opaque closure value"
  | _ => throw s!"unknown Val tag: {tag}"

instance : ToJson Val := ⟨valToJson⟩
instance : FromJson Val := ⟨valFromJson⟩

instance : ToJson Outcome where
  toJson
    | .ok v h =>
        Json.mkObj [("tag", Json.str "ok"), ("val", valToJson v), ("heap", Json.arr (h.map (kvPairToJson valToJson)).toArray)]
    | .thrown msg h =>
        Json.mkObj [("tag", Json.str "thrown"), ("msg", toJson msg), ("heap", Json.arr (h.map (kvPairToJson valToJson)).toArray)]
    | .stuck => Json.mkObj [("tag", Json.str "stuck")]
    | .outOfFuel => Json.mkObj [("tag", Json.str "outOfFuel")]

/-! ## Batch CLI Request / Response -/

structure BatchReq where
  id      : String
  kind    : String
  program : Program
  fn      : Option String := none
  args    : Option (List Val) := none
  fuel    : Option Nat := none

instance : FromJson BatchReq where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let kind ← j.getObjValAs? String "kind"
    let program ← j.getObjValAs? Program "program"
    let fn ← getOptField (α := String) j "fn"
    let args ← match j.getObjVal? "args" with
      | .error _ => pure none
      | .ok .null => pure none
      | .ok arrJson => (parseArrayMap arrJson valFromJson).map some
    let fuel ← getOptField (α := Nat) j "fuel"
    return { id, kind, program, fn, args, fuel }

def runBatchReq (req : BatchReq) : Except String Json :=
  let checked := checkProgram req.program
  match req.kind with
  | "check" =>
      .ok (Json.mkObj [
        ("id", toJson req.id),
        ("checked", toJson checked)
      ])
  | "lint" =>
      let diags := diagnoseProgram req.program
      .ok (Json.mkObj [
        ("id", toJson req.id),
        ("checked", toJson diags.isEmpty),
        ("diagnostics", Json.arr (diags.map toJson).toArray)
      ])
  | "eval" =>
      match req.fn with
      | none => .error s!"batch item {req.id}: kind 'eval' requires 'fn'"
      | some fnName =>
          let args := req.args.getD []
          let fuel := req.fuel.getD 200
          let out := evalFuncCall fuel req.program emptyFfi (fun _ => .vUnit) [] fnName args
          .ok (Json.mkObj [
            ("id", toJson req.id),
            ("checked", toJson checked),
            ("outcome", toJson out)
          ])
  | other => .error s!"batch item {req.id}: unknown kind '{other}'"

end SoundTs.JsonCodec
