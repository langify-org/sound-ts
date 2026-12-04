import Lean.Data.Json

/-!
  SoundTs/RawAst.lean
  ====================
  Minimal untrusted syntax-only JSON IR dumped by `parser.ts` (`ts.createSourceFile` on
  `*.sound.ts` files ONLY; ZERO `ts.TypeChecker` or policy logic on the JS side).
  All JSON decoding is total (fuel-bounded, zero `partial def`).
-/

namespace SoundTs

open Lean (Json ToJson FromJson)

structure Span where
  line : Nat := 0
  col  : Nat := 0
  deriving Repr, DecidableEq, ToJson, FromJson

structure Diagnostic where
  filePath : String
  code     : String
  message  : String
  span     : Span := {}
  deriving Repr, DecidableEq, ToJson

inductive RawType where
  | prim   (name : String)
  | ref    (name : String)
  | record (fields : List (String × RawType))
  | union  (members : List RawType)
  | bad    (reason : String)
  deriving Repr

inductive RawShape where
  | prim   (name : String)
  | opt    (inner : RawShape)
  | brand  (brandName : String)
  | secret (secretName : String)
  | record (fields : List (String × RawShape))
  | bad    (reason : String)
  deriving Repr

inductive RawExpr where
  | strLit   (val : String) (span : Span)
  | bigLit   (val : Int) (span : Span)
  | boolLit  (val : Bool) (span : Span)
  | undefLit (span : Span)
  | var      (name : String) (span : Span)
  | bin      (op : String) (lhs rhs : RawExpr) (span : Span)
  | un       (op : String) (arg : RawExpr) (span : Span)
  | obj      (fields : List (String × RawExpr)) (span : Span)
  | prop     (target : RawExpr) (field : String) (span : Span)
  | ite      (cond thn els : RawExpr) (span : Span)
  | call     (fnName : String) (args : List RawExpr) (span : Span)
  | trySeal  (brandName : String) (arg : RawExpr) (span : Span)
  | seal     (brandName : String) (arg : RawExpr) (span : Span)
  | bad      (reason : String) (span : Span)
  deriving Repr

inductive RawStmt where
  | constDecl (name : String) (ty? : Option RawType) (init : RawExpr) (span : Span)
  | ifStmt    (cond : RawExpr) (thn els : List RawStmt) (span : Span)
  | ret       (expr : RawExpr) (span : Span)
  | bad       (reason : String) (span : Span)
  deriving Repr

structure RawParam where
  name   : String
  ty?    : Option RawType := none
  shape? : Option RawShape := none
  deriving Repr

inductive RawDecl where
  | typeAlias  (exported : Bool) (name : String) (ty : RawType) (span : Span)
  | brandDecl  (exported : Bool) (name : String) (tag : String) (shape : RawShape)
               (paramName : String) (paramTy? : Option RawType)
               (predBody : List RawStmt) (span : Span)
  | secretDecl (exported : Bool) (name : String) (tag : String) (shape : RawShape) (span : Span)
  | fnDecl     (exported : Bool) (isBoundary : Bool) (name : String) (params : List RawParam)
               (retTy : RawType) (body : List RawStmt) (span : Span)
  | valDecl    (exported : Bool) (name : String) (ty : RawType) (init : RawExpr) (span : Span)
  | bad        (reason : String) (span : Span)
  deriving Repr

structure RawImportName where
  imported  : String
  localName : String
  deriving Repr, FromJson

structure RawImport where
  specifier   : String
  resolvedMod : String
  kind        : String -- "sound-ts" | "sound-file" | "other"
  names       : List RawImportName
  typeOnly    : Bool := false
  isNamespace : Bool := false
  span        : Span := {}
  deriving Repr, FromJson

structure RawFile where
  modName  : String
  filePath : String
  imports  : List RawImport
  decls    : List RawDecl
  deriving Repr

structure RawProject where
  files : List RawFile
  deriving Repr

/-! ### Total Fuel-Bounded JSON Decoders -/

private def getField? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok v => some v | .error _ => none

private def getStr (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with | .ok v => v.getStr? | .error e => .error s!"missing '{k}': {e}"

private def getBool (j : Json) (k : String) : Except String Bool :=
  match j.getObjVal? k with | .ok v => v.getBool? | .error e => .error s!"missing '{k}': {e}"

private def getInt (j : Json) (k : String) : Except String Int :=
  match j.getObjVal? k with
  | .error e => .error s!"missing '{k}': {e}"
  | .ok v =>
      match v.getInt? with
      | .ok n => .ok n
      | .error _ =>
          match v.getStr? with
          | .ok s => match s.toInt? with | some n => .ok n | none => .error s!"invalid int '{s}'"
          | .error e => .error s!"expected int in '{k}': {e}"

private def getSpan (j : Json) : Span :=
  match getField? j "span" with
  | some sj => (Lean.fromJson? (α := Span) sj).toOption.getD {}
  | none    => {}

private def getArr (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjVal? k with
  | .ok v    => return (← v.getArr?).toList
  | .error e => .error s!"missing array '{k}': {e}"

def decodeRawType : Nat → Json → Except String RawType
  | 0, _ => .error "RawType nesting exceeded fuel limit"
  | fuel + 1, j => do
    match ← getStr j "kind" with
    | "prim"   => return .prim (← getStr j "name")
    | "ref"    => return .ref (← getStr j "name")
    | "record" =>
        let fs ← getArr j "fields"
        return .record (← fs.mapM fun fj => do
          return (← getStr fj "name", ← decodeRawType fuel (← fj.getObjVal? "ty")))
    | "union"  =>
        return .union (← (← getArr j "members").mapM (decodeRawType fuel))
    | "bad"    => return .bad (← getStr j "reason")
    | other    => .error s!"unknown RawType kind '{other}'"

private def decodeOptRawType (fuel : Nat) (j : Json) (k : String) : Except String (Option RawType) :=
  match getField? j k with
  | none | some .null => .ok none
  | some tj           => return some (← decodeRawType fuel tj)

def decodeRawShape : Nat → Json → Except String RawShape
  | 0, _ => .error "RawShape nesting exceeded fuel limit"
  | fuel + 1, j => do
    match ← getStr j "kind" with
    | "prim"   => return .prim (← getStr j "name")
    | "opt"    => return .opt (← decodeRawShape fuel (← j.getObjVal? "inner"))
    | "brand"  => return .brand (← getStr j "brandName")
    | "secret" => return .secret (← getStr j "secretName")
    | "record" =>
        let fs ← getArr j "fields"
        return .record (← fs.mapM fun fj => do
          return (← getStr fj "name", ← decodeRawShape fuel (← fj.getObjVal? "shape")))
    | "bad"    => return .bad (← getStr j "reason")
    | other    => .error s!"unknown RawShape kind '{other}'"

def decodeRawExpr : Nat → Json → Except String RawExpr
  | 0, _ => .error "RawExpr nesting exceeded fuel limit"
  | fuel + 1, j => do
    let sp := getSpan j
    match ← getStr j "kind" with
    | "strLit"   => return .strLit (← getStr j "val") sp
    | "bigLit"   => return .bigLit (← getInt j "val") sp
    | "boolLit"  => return .boolLit (← getBool j "val") sp
    | "undefLit" => return .undefLit sp
    | "var"      => return .var (← getStr j "name") sp
    | "bin"      =>
        return .bin (← getStr j "op") (← decodeRawExpr fuel (← j.getObjVal? "lhs"))
          (← decodeRawExpr fuel (← j.getObjVal? "rhs")) sp
    | "un"       =>
        return .un (← getStr j "op") (← decodeRawExpr fuel (← j.getObjVal? "arg")) sp
    | "obj"      =>
        let fs ← getArr j "fields"
        return .obj (← fs.mapM fun fj => do
          return (← getStr fj "name", ← decodeRawExpr fuel (← fj.getObjVal? "val"))) sp
    | "prop"     =>
        return .prop (← decodeRawExpr fuel (← j.getObjVal? "target")) (← getStr j "field") sp
    | "ite"      =>
        return .ite (← decodeRawExpr fuel (← j.getObjVal? "cond"))
          (← decodeRawExpr fuel (← j.getObjVal? "thn"))
          (← decodeRawExpr fuel (← j.getObjVal? "els")) sp
    | "call"     =>
        return .call (← getStr j "fnName")
          (← (← getArr j "args").mapM (decodeRawExpr fuel)) sp
    | "trySeal"  =>
        return .trySeal (← getStr j "brandName") (← decodeRawExpr fuel (← j.getObjVal? "arg")) sp
    | "seal"     =>
        return .seal (← getStr j "brandName") (← decodeRawExpr fuel (← j.getObjVal? "arg")) sp
    | "bad"      => return .bad (← getStr j "reason") sp
    | other      => .error s!"unknown RawExpr kind '{other}'"

def decodeRawStmt : Nat → Json → Except String RawStmt
  | 0, _ => .error "RawStmt nesting exceeded fuel limit"
  | fuel + 1, j => do
    let sp := getSpan j
    match ← getStr j "kind" with
    | "constDecl" =>
        return .constDecl (← getStr j "name") (← decodeOptRawType fuel j "ty")
          (← decodeRawExpr fuel (← j.getObjVal? "init")) sp
    | "ifStmt" =>
        return .ifStmt (← decodeRawExpr fuel (← j.getObjVal? "cond"))
          (← (← getArr j "thn").mapM (decodeRawStmt fuel))
          (← (← getArr j "els").mapM (decodeRawStmt fuel)) sp
    | "ret" => return .ret (← decodeRawExpr fuel (← j.getObjVal? "expr")) sp
    | "bad" => return .bad (← getStr j "reason") sp
    | other => .error s!"unknown RawStmt kind '{other}'"

private def decodeOptRawShape (fuel : Nat) (j : Json) (k : String) : Except String (Option RawShape) :=
  match getField? j k with
  | none | some .null => .ok none
  | some sj           => return some (← decodeRawShape fuel sj)

def decodeRawDecl (fuel : Nat) (j : Json) : Except String RawDecl := do
  let sp := getSpan j
  match ← getStr j "kind" with
  | "typeAlias" =>
      return .typeAlias (← getBool j "exported") (← getStr j "name")
        (← decodeRawType fuel (← j.getObjVal? "ty")) sp
  | "brandDecl" =>
      return .brandDecl (← getBool j "exported") (← getStr j "name") (← getStr j "tag")
        (← decodeRawShape fuel (← j.getObjVal? "shape"))
        (← getStr j "paramName") (← decodeOptRawType fuel j "paramTy")
        (← (← getArr j "predBody").mapM (decodeRawStmt fuel)) sp
  | "secretDecl" =>
      return .secretDecl (← getBool j "exported") (← getStr j "name") (← getStr j "tag")
        (← decodeRawShape fuel (← j.getObjVal? "shape")) sp
  | "fnDecl" =>
      let isBoundary := (getBool j "isBoundary").toOption.getD false
      let ps ← (← getArr j "params").mapM fun pj => do
        return {
          name   := ← getStr pj "name"
          ty?    := ← decodeOptRawType fuel pj "ty"
          shape? := ← decodeOptRawShape fuel pj "shape"
        }
      return .fnDecl (← getBool j "exported") isBoundary (← getStr j "name") ps
        (← decodeRawType fuel (← j.getObjVal? "retTy"))
        (← (← getArr j "body").mapM (decodeRawStmt fuel)) sp
  | "valDecl" =>
      return .valDecl (← getBool j "exported") (← getStr j "name")
        (← decodeRawType fuel (← j.getObjVal? "ty"))
        (← decodeRawExpr fuel (← j.getObjVal? "init")) sp
  | "bad" => return .bad (← getStr j "reason") sp
  | other => .error s!"unknown RawDecl kind '{other}'"

def decodeRawFile (fuel : Nat) (j : Json) : Except String RawFile := do
  return {
    modName  := ← getStr j "modName"
    filePath := ← getStr j "filePath"
    imports  := ← (← getArr j "imports").mapM (Lean.fromJson? (α := RawImport))
    decls    := ← (← getArr j "decls").mapM (decodeRawDecl fuel)
  }

def decodeRawProject (j : Json) (fuel : Nat := 128) : Except String RawProject := do
  return { files := ← (← getArr j "files").mapM (decodeRawFile fuel) }

end SoundTs
