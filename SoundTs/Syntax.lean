/-
  SoundTs.Syntax — Dirty TS AST (Safe Core Subset + Banned Dirty Constructs) and DAG Declarations
-/
import SoundTs.Types

namespace SoundTs

inductive UnOp where
  | negInt
  | negSafeInt
  | safeIntToInt
  | notBool
  | strLen
  deriving Repr, BEq, DecidableEq

inductive BinOp where
  | add
  | sub
  | mul
  | strConcat
  | eqInt
  | eqStr
  | eqBool
  | ltInt
  | andBool
  | orBool
  | safeDiv
  | safeAdd
  | safeSub
  | safeMul
  | safeDiv53
  | eqSafeInt
  | ltSafeInt
  deriving Repr, BEq, DecidableEq

/-- Architectural layer separating Pure Core (`core`) from Effectful Shell (`shell`). -/
inductive Layer where
  | core
  | shell
  deriving Repr, BEq, DecidableEq

/-- Full expression AST covering safe Core, Effect/FFI Shell, and banned Dirty TS patterns. -/
inductive Expr where
  -- Safe pure core subset
  | intLit (n : Int)
  | safeIntLit (n : Int)
  | strLit (s : String)
  | boolLit (b : Bool)
  | unitLit
  | var (x : String)
  | letConst (x : String) (annTy : Ty) (rhs : Expr) (body : Expr)
  | unOp (op : UnOp) (arg : Expr)
  | binOp (op : BinOp) (lhs : Expr) (rhs : Expr)
  | intToSafeInt (arg : Expr)
  | ifElse (cond : Expr) (thenBr : Expr) (elseBr : Expr)
  | recordLit (fields : List (String × Expr))
  | fieldGet (target : Expr) (field : String)
  | adtCtor (tag : String) (payload : Expr) (adtTy : Ty)
  | switch (scrut : Expr) (cases : List (String × String × Expr))
  | optNone (elemTy : Ty)
  | optSome (val : Expr)
  | matchOpt (scrut : Expr) (someVar : String) (someBr : Expr) (noneBr : Expr)
  | ok (val : Expr) (errTy : Ty)
  | err (val : Expr) (okTy : Ty)
  | matchResult (scrut : Expr) (okVar : String) (okBr : Expr) (errVar : String) (errBr : Expr)
  | schemaDecode (schemaName : String) (raw : Expr)
  | brandUnwrap (target : Expr)
  | listLit (elemTy : Ty) (elems : List Expr)
  | listMap (xs : Expr) (elemVar : String) (body : Expr)
  | listFilter (xs : Expr) (elemVar : String) (pred : Expr)
  | listReduce (xs : Expr) (init : Expr) (accVar : String) (elemVar : String) (body : Expr)
  | callFunc (fnName : String) (args : List Expr)
  | lam (isShell : Bool) (params : List (String × Ty)) (retTy : Ty) (body : Expr)
  | callClosure (callee : Expr) (args : List Expr)
  -- Effect & FFI Shell constructs (allowed only in `Layer.shell`)
  | effectSucceed (val : Expr) (errTy : Ty)
  | effectFail (err : Expr) (okTy : Ty)
  | effectBind (eff : Expr) (varName : String) (cont : Expr)
  | effectCatch (eff : Expr) (errVar : String) (handler : Expr)
  | ffiCall (ffiName : String) (args : List Expr)
  -- Dirty TS constructs (intentionally modeled so we can prove the checker rejects them)
  | throwExpr (msg : String)
  | whileLoop (cond : Expr) (body : Expr)
  | mutateHeap (key : String) (val : Expr)
  | readHeap (key : String)
  | impureGlobal (key : String)
  | unsafeCast (target : Expr) (asTy : Ty)
  | forgeBrand (schemaName : String) (raw : Expr)
  | switchWithDefault (scrut : Expr) (cases : List (String × String × Expr)) (defaultBr : Expr)
  | uncheckedSafeIntArith (op : String) (lhs : Expr) (rhs : Expr)
  deriving Repr

mutual
  /-- Explicit structural size for well-founded recursion on `Expr`. -/
  def Expr.size : Expr → Nat
    | .intLit _ | .safeIntLit _ | .strLit _ | .boolLit _ | .unitLit | .var _
    | .optNone _ | .throwExpr _ | .readHeap _ | .impureGlobal _ => 1
    | .letConst _ _ rhs body => 1 + rhs.size + body.size
    | .unOp _ arg | .intToSafeInt arg | .optSome arg => 1 + arg.size
    | .binOp _ lhs rhs | .uncheckedSafeIntArith _ lhs rhs => 1 + lhs.size + rhs.size
    | .ifElse c t e => 1 + c.size + t.size + e.size
    | .recordLit fields => 1 + Expr.fieldsSize fields
    | .fieldGet target _ => 1 + target.size
    | .adtCtor _ payload _ => 1 + payload.size
    | .switch scrut cases => 1 + scrut.size + Expr.casesSize cases
    | .matchOpt scrut _ sBr nBr => 1 + scrut.size + sBr.size + nBr.size
    | .ok val _ => 1 + val.size
    | .err val _ => 1 + val.size
    | .matchResult scrut _ okBr _ errBr => 1 + scrut.size + okBr.size + errBr.size
    | .schemaDecode _ raw => 1 + raw.size
    | .brandUnwrap target => 1 + target.size
    | .listLit _ elems => 1 + Expr.listSize elems
    | .listMap xs _ body => 1 + xs.size + body.size
    | .listFilter xs _ pred => 1 + xs.size + pred.size
    | .listReduce xs init _ _ body => 1 + xs.size + init.size + body.size
    | .callFunc _ args => 1 + Expr.listSize args
    | .lam _ _ _ body => 1 + body.size
    | .callClosure callee args => 1 + callee.size + Expr.listSize args
    | .effectSucceed val _ => 1 + val.size
    | .effectFail errExpr _ => 1 + errExpr.size
    | .effectBind eff _ cont => 1 + eff.size + cont.size
    | .effectCatch eff _ handler => 1 + eff.size + handler.size
    | .ffiCall _ args => 1 + Expr.listSize args
    | .whileLoop cond body => 1 + cond.size + body.size
    | .mutateHeap _ val => 1 + val.size
    | .unsafeCast target _ => 1 + target.size
    | .forgeBrand _ raw => 1 + raw.size
    | .switchWithDefault scrut cases d => 1 + scrut.size + Expr.casesSize cases + d.size

  def Expr.listSize : List Expr → Nat
    | [] => 0
    | e :: es => 1 + e.size + Expr.listSize es

  def Expr.fieldsSize : List (String × Expr) → Nat
    | [] => 0
    | (_, e) :: rest => 1 + e.size + Expr.fieldsSize rest

  def Expr.casesSize : List (String × String × Expr) → Nat
    | [] => 0
    | (_, _, e) :: rest => 1 + e.size + Expr.casesSize rest
end

theorem Expr.listSize_mem {es : List Expr} {e : Expr} (h : e ∈ es) :
    e.size < Expr.listSize es := by
  induction es with
  | nil => simp at h
  | cons hd tl ih =>
      rw [List.mem_cons] at h
      rcases h with rfl | htl
      · simp [Expr.listSize]; omega
      · have := ih htl
        simp [Expr.listSize]; omega

theorem Expr.fieldsSize_mem {fs : List (String × Expr)} {k : String} {e : Expr}
    (h : (k, e) ∈ fs) : e.size < Expr.fieldsSize fs := by
  induction fs with
  | nil => simp at h
  | cons hd tl ih =>
      rcases hd with ⟨k', e'⟩
      rw [List.mem_cons] at h
      rcases h with heq | htl
      · cases heq
        simp [Expr.fieldsSize]; omega
      · have := ih htl
        simp [Expr.fieldsSize]; omega

theorem Expr.casesSize_mem {cs : List (String × String × Expr)}
    {tag binder : String} {e : Expr} (h : (tag, binder, e) ∈ cs) :
    e.size < Expr.casesSize cs := by
  induction cs with
  | nil => simp at h
  | cons hd tl ih =>
      rcases hd with ⟨t', b', e'⟩
      rw [List.mem_cons] at h
      rcases h with heq | htl
      · cases heq
        simp [Expr.casesSize]; omega
      · have := ih htl
        simp [Expr.casesSize]; omega

/-! ## Module declarations (DAG stack: head = newer, tail = earlier) -/

/-- Optional source location tracked from TypeScript AST extraction. -/
structure SourceSpan where
  file : String
  line : Nat
  col  : Nat
  deriving Repr, BEq, DecidableEq

structure SchemaDecl where
  name   : String
  baseTy : Ty
  param  : String
  pred   : Expr
  span   : Option SourceSpan := none
  deriving Repr

structure FfiDecl where
  name   : String
  params : List (String × Ty)
  okTy   : Ty
  errTy  : Ty
  span   : Option SourceSpan := none
  deriving Repr

structure FuncDecl where
  name     : String
  params   : List (String × Ty)
  retTy    : Ty
  body     : Expr
  exported : Bool := true
  layer    : Layer := .core
  span     : Option SourceSpan := none
  deriving Repr

structure Program where
  schemas : List SchemaDecl
  ffis    : List FfiDecl := []
  funcs   : List FuncDecl
  deriving Repr

def lookupSchemaWithRest : List SchemaDecl → String → Option (SchemaDecl × List SchemaDecl)
  | [], _ => none
  | s :: rest, name => if s.name == name then some (s, rest) else lookupSchemaWithRest rest name

def lookupSchema (ss : List SchemaDecl) (name : String) : Option SchemaDecl :=
  (lookupSchemaWithRest ss name).map Prod.fst

def hasSchemaName (ss : List SchemaDecl) (name : String) : Bool :=
  (lookupSchema ss name).isSome

def lookupFuncWithRest : List FuncDecl → String → Option (FuncDecl × List FuncDecl)
  | [], _ => none
  | f :: rest, name => if f.name == name then some (f, rest) else lookupFuncWithRest rest name

def lookupFunc (fs : List FuncDecl) (name : String) : Option FuncDecl :=
  (lookupFuncWithRest fs name).map Prod.fst

def hasFuncName (fs : List FuncDecl) (name : String) : Bool :=
  (lookupFunc fs name).isSome

def lookupFfi : List FfiDecl → String → Option FfiDecl
  | [], _ => none
  | d :: rest, name => if d.name == name then some d else lookupFfi rest name

def hasFfiName (ds : List FfiDecl) (name : String) : Bool :=
  (lookupFfi ds name).isSome

theorem lookupFfi_cons_ne {d : FfiDecl} {rest : List FfiDecl} {name : String}
    (hne : d.name ≠ name) :
    lookupFfi (d :: rest) name = lookupFfi rest name := by
  simp [lookupFfi, hne]

theorem lookupSchemaWithRest_length_lt {ss : List SchemaDecl} {name : String}
    {decl : SchemaDecl} {rest : List SchemaDecl}
    (h : lookupSchemaWithRest ss name = some (decl, rest)) :
    rest.length < ss.length := by
  induction ss with
  | nil => simp [lookupSchemaWithRest] at h
  | cons hd tl ih =>
      simp [lookupSchemaWithRest] at h
      split at h
      · cases h
        simp [List.length]
      · have := ih h
        simp [List.length]
        omega

theorem lookupSchemaWithRest_name {ss : List SchemaDecl} {name : String}
    {decl : SchemaDecl} {rest : List SchemaDecl}
    (h : lookupSchemaWithRest ss name = some (decl, rest)) :
    decl.name = name := by
  induction ss with
  | nil => simp [lookupSchemaWithRest] at h
  | cons hd tl ih =>
      simp [lookupSchemaWithRest] at h
      split at h
      · rename_i heq
        cases h
        exact heq
      · exact ih h

theorem lookupSchemaWithRest_some_of_lookupSchema {ss : List SchemaDecl} {name : String}
    {decl : SchemaDecl} (h : lookupSchema ss name = some decl) :
    ∃ rest, lookupSchemaWithRest ss name = some (decl, rest) := by
  unfold lookupSchema at h
  cases hwr : lookupSchemaWithRest ss name with
  | none => simp [hwr] at h
  | some p =>
      simp [hwr] at h
      cases h
      exact ⟨p.2, rfl⟩

theorem lookupSchema_of_lookupSchemaWithRest {ss : List SchemaDecl} {name : String}
    {decl : SchemaDecl} {rest : List SchemaDecl}
    (h : lookupSchemaWithRest ss name = some (decl, rest)) :
    lookupSchema ss name = some decl := by
  simp [lookupSchema, h]

theorem hasSchemaName_false_iff {ss : List SchemaDecl} {name : String} :
    hasSchemaName ss name = false ↔ lookupSchema ss name = none := by
  cases h : lookupSchema ss name <;> simp [hasSchemaName, h]

theorem lookupFuncWithRest_name {fs : List FuncDecl} {name : String}
    {f : FuncDecl} {rest : List FuncDecl}
    (h : lookupFuncWithRest fs name = some (f, rest)) :
    f.name = name := by
  induction fs with
  | nil => simp [lookupFuncWithRest] at h
  | cons hd tl ih =>
      simp [lookupFuncWithRest] at h
      split at h
      · rename_i heq
        cases h
        exact heq
      · exact ih h

theorem lookupFuncWithRest_some_of_lookupFunc {fs : List FuncDecl} {name : String}
    {f : FuncDecl} (h : lookupFunc fs name = some f) :
    ∃ rest, lookupFuncWithRest fs name = some (f, rest) := by
  unfold lookupFunc at h
  cases hwr : lookupFuncWithRest fs name with
  | none => simp [hwr] at h
  | some p =>
      simp [hwr] at h
      cases h
      exact ⟨p.2, rfl⟩

theorem lookupFunc_of_lookupFuncWithRest {fs : List FuncDecl} {name : String}
    {f : FuncDecl} {rest : List FuncDecl}
    (h : lookupFuncWithRest fs name = some (f, rest)) :
    lookupFunc fs name = some f := by
  simp [lookupFunc, h]

theorem hasFuncName_false_iff {fs : List FuncDecl} {name : String} :
    hasFuncName fs name = false ↔ lookupFunc fs name = none := by
  cases h : lookupFunc fs name <;> simp [hasFuncName, h]

theorem lookupSchemaWithRest_cons_ne {s : SchemaDecl} {rest : List SchemaDecl} {name : String}
    (hne : s.name ≠ name) :
    lookupSchemaWithRest (s :: rest) name = lookupSchemaWithRest rest name := by
  simp [lookupSchemaWithRest, hne]

theorem lookupSchema_cons_ne {s : SchemaDecl} {rest : List SchemaDecl} {name : String}
    (hne : s.name ≠ name) :
    lookupSchema (s :: rest) name = lookupSchema rest name := by
  simp [lookupSchema, lookupSchemaWithRest_cons_ne hne]

theorem lookupFunc_cons_ne {f : FuncDecl} {rest : List FuncDecl} {name : String}
    (hne : f.name ≠ name) :
    lookupFunc (f :: rest) name = lookupFunc rest name := by
  simp [lookupFunc, lookupFuncWithRest, hne]

end SoundTs
