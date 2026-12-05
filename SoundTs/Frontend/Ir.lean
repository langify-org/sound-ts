/-!
  SoundTs/Frontend/Ir.lean
  =========================
  Pure syntax-validated SoundTS intermediate representation between
  `SoundTs.Frontend.Extract` (CST → Ir) and `SoundTs.Frontend.Elaborate`
  (Ir → `VerifiedProject`).

  Imports NOTHING (only `Init`). ZERO `.bad` constructors, ZERO `Json` imports.
-/

namespace SoundTs

structure Span where
  line : Nat := 0
  col  : Nat := 0
  deriving Repr, DecidableEq

structure Diagnostic where
  filePath : String
  code     : String
  message  : String
  span     : Span := {}
  deriving Repr, DecidableEq

inductive RawType where
  | prim       (name : String)
  | strLit     (val : String)
  | ref        (name : String)
  | inferShape (shapeName : String)
  | data       (inner : RawType)
  | list       (elem : RawType) (fromAlias : Bool := false)
  | record     (fields : List (String × RawType))
  | union      (members : List RawType)
  | refined    (base : RawType) (ensPred? : Option String) (reqPred? : Option String)
  | fnType     (params : List (String × RawType)) (ret : RawType)
  | eff        (capRow : RawType) (ret : RawType)
  | capability (capName : RawType) (argTy : RawType) (resTy : RawType)
  | resource   (resName : RawType) (argTy : RawType) (handleTy : RawType)
  deriving Repr

inductive RawShape where
  | prim      (name : String)
  | ref       (name : String)
  | strLit    (lit : String)
  | strEnum   (lits : List String)
  | enumUnion (shapes : List RawShape)
  | flags     (inner : RawShape)
  | opt       (inner : RawShape)
  | list      (elem : RawShape)
  | secret    (secretName : String)
  | record    (fields : List (String × RawShape))
  | union     (disc : String) (variants : List (String × RawShape))
  | refined   (inner : RawShape) (predName : String)
  | cap       (capName : String) (resShape : RawShape)
  | res       (resName : String) (handleShape : RawShape)
  | capRecord (fields : List (String × RawShape))
  deriving Repr

mutual
  inductive RawExpr where
    | strLit       (val : String) (span : Span)
    | bigLit       (val : Int) (span : Span)
    | boolLit      (val : Bool) (span : Span)
    | undefLit     (span : Span)
    | var          (name : String) (span : Span)
    | bin          (op : String) (lhs rhs : RawExpr) (span : Span)
    | un           (op : String) (arg : RawExpr) (span : Span)
    | obj          (fields : List (String × RawExpr)) (span : Span)
    | objSpread    (base : RawExpr) (overrides : List (String × RawExpr)) (span : Span)
    | arrLit       (elems : List RawExpr) (span : Span)
    | prop         (target : RawExpr) (field : String) (span : Span)
    | listLen      (target : RawExpr) (span : Span)
    | listMap      (target : RawExpr) (paramName : String) (paramTy? : Option RawType)
                   (retTy? : Option RawType) (body : List RawStmt) (span : Span)
    | listFilter   (target : RawExpr) (paramName : String) (paramTy? : Option RawType)
                   (retTy? : Option RawType) (body : List RawStmt) (span : Span)
    | listSome     (target : RawExpr) (paramName : String) (paramTy? : Option RawType)
                   (retTy? : Option RawType) (body : List RawStmt) (span : Span)
    | listEvery    (target : RawExpr) (paramName : String) (paramTy? : Option RawType)
                   (retTy? : Option RawType) (body : List RawStmt) (span : Span)
    | listIncludes (target : RawExpr) (arg : RawExpr) (span : Span)
    | listReduce   (target : RawExpr) (accName : String) (accTy? : Option RawType)
                   (itemName : String) (itemTy? : Option RawType)
                   (retTy? : Option RawType) (body : List RawStmt) (init : RawExpr) (span : Span)
    | strStartsWith (target : RawExpr) (prefixExpr : RawExpr) (span : Span)
    | ite          (cond thn els : RawExpr) (span : Span)
    | call         (fnName : String) (args : List RawExpr) (span : Span)
    | methodCall   (objName : String) (methName : String) (args : List RawExpr) (span : Span)
    | wrap         (brandName : String) (arg : RawExpr) (span : Span)
    | unwrap       (brandName : String) (arg : RawExpr) (span : Span)
    | effPure      (arg : RawExpr) (span : Span)
    | effFail      (reason : RawExpr) (span : Span)
    | effBind      (m : RawExpr) (paramName : String) (paramTy? : Option RawType)
                   (body : List RawStmt) (span : Span)
    | effPar       (e1 e2 : RawExpr) (span : Span)
    | effBracket   (res : RawExpr) (arg : RawExpr) (handleName : String)
                   (handleTy? : Option RawType) (body : List RawStmt) (span : Span)
    | effDo        (stmts : List RawStmt) (span : Span)
    | effForEach   (target : RawExpr) (itemName : String) (itemTy? : Option RawType)
                   (body : List RawStmt) (span : Span)
    | effForbidden (meth : String) (span : Span)
    deriving Repr

  structure RawSwitchCase where
    labels : List String -- empty list = `default:` clause; non-empty = one or more stacked `case "lit":` labels
    stmts  : List RawStmt
    span   : Span
    deriving Repr

  inductive RawStmt where
    | constDecl  (name : String) (ty? : Option RawType) (init : RawExpr) (span : Span)
    | constYield (name : String) (ty? : Option RawType) (eff : RawExpr) (span : Span)
    | yieldStmt  (eff : RawExpr) (span : Span)
    | ifStmt     (cond : RawExpr) (thn els : List RawStmt) (span : Span)
    | switchStmt (scrut : RawExpr) (cases : List RawSwitchCase) (span : Span)
    | ret        (expr : RawExpr) (span : Span)
    | retYield   (eff : RawExpr) (span : Span)
    deriving Repr
end

structure RawParam where
  name   : String
  ty?    : Option RawType := none
  rhsTy? : Option RawType := none
  shape? : Option RawShape := none
  deriving Repr

inductive RawDecl where
  | typeAlias  (exported : Bool) (name : String) (ty : RawType) (span : Span)
  | shapeDecl  (exported : Bool) (name : String) (shape : RawShape) (span : Span)
  | brandDecl  (isOpaque : Bool) (exported : Bool) (name : String) (tag : String)
               (shape : RawShape) (span : Span)
  | secretDecl (exported : Bool) (name : String) (tag : String) (shape : RawShape) (span : Span)
  | fnDecl     (exported : Bool) (isBoundary : Bool) (name : String) (params : List RawParam)
               (retTy : RawType) (body : List RawStmt) (span : Span)
               (fnRef? : Option (Option String × Option String) := none)
               (rhsRetTy? : Option RawType := none)
  | valDecl    (exported : Bool) (name : String) (ty : RawType) (init : RawExpr) (span : Span)
  deriving Repr

structure RawImportName where
  imported  : String
  localName : String
  deriving Repr, DecidableEq

structure RawImport where
  specifier   : String
  resolvedMod : String
  kind        : String -- "sound-ts" | "sound-file" | "other"
  names       : List RawImportName
  typeOnly    : Bool := false
  isNamespace : Bool := false
  span        : Span := {}
  deriving Repr, DecidableEq

structure RawFile where
  modName  : String
  filePath : String
  imports  : List RawImport
  decls    : List RawDecl
  deriving Repr

structure RawProject where
  files : List RawFile
  deriving Repr

end SoundTs
