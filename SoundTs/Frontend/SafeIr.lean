/-!
  SoundTs/Frontend/SafeIr.lean
  =============================
  Pure syntax-validated SoundTS v0.1 intermediate representation between
  `SoundTs.Frontend.Extract` (CST → SafeIr) and `SoundTs.Frontend.Elaborate`
  (SafeIr → `VerifiedProject`).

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
  | prim   (name : String)
  | ref    (name : String)
  | record (fields : List (String × RawType))
  | union  (members : List RawType)
  deriving Repr

inductive RawShape where
  | prim   (name : String)
  | opt    (inner : RawShape)
  | brand  (brandName : String)
  | secret (secretName : String)
  | record (fields : List (String × RawShape))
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
  deriving Repr

inductive RawStmt where
  | constDecl (name : String) (ty? : Option RawType) (init : RawExpr) (span : Span)
  | ifStmt    (cond : RawExpr) (thn els : List RawStmt) (span : Span)
  | ret       (expr : RawExpr) (span : Span)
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
