/-
  SoundTs.Semantics — Fuel-bounded Operational Semantics with Heap, ExtWorld, Exceptions, and Fuel Monotonicity
-/
import SoundTs.Syntax

namespace SoundTs

/-- Runtime values of `ts_mini`. -/
inductive Val where
  | vInt (n : Int)
  | vStr (s : String)
  | vBool (b : Bool)
  | vUnit
  | vList (elems : List Val)
  | vRecord (fields : List (String × Val))
  | vAdt (tag : String) (payload : Val)
  | vOk (v : Val)
  | vErr (v : Val)
  | vEffOk (v : Val)
  | vEffFail (e : Val)
  | vBrand (name : String) (raw : Val)
  deriving Repr

mutual
  def Val.size : Val → Nat
    | .vInt _ | .vStr _ | .vBool _ | .vUnit => 1
    | .vList xs => 1 + Val.listSize xs
    | .vRecord fs => 1 + Val.fieldsSize fs
    | .vAdt _ p => 1 + p.size
    | .vOk v => 1 + v.size
    | .vErr v => 1 + v.size
    | .vEffOk v => 1 + v.size
    | .vEffFail e => 1 + e.size
    | .vBrand _ raw => 1 + raw.size

  def Val.listSize : List Val → Nat
    | [] => 0
    | x :: xs => 1 + x.size + Val.listSize xs

  def Val.fieldsSize : List (String × Val) → Nat
    | [] => 0
    | (_, v) :: rest => 1 + v.size + Val.fieldsSize rest
end

mutual
  def Val.beq : Val → Val → Bool
    | .vInt a, .vInt b => a == b
    | .vStr a, .vStr b => a == b
    | .vBool a, .vBool b => a == b
    | .vUnit, .vUnit => true
    | .vList xs, .vList ys => Val.beqList xs ys
    | .vRecord xs, .vRecord ys => Val.beqFields xs ys
    | .vAdt t1 p1, .vAdt t2 p2 => t1 == t2 && Val.beq p1 p2
    | .vOk a, .vOk b => Val.beq a b
    | .vErr a, .vErr b => Val.beq a b
    | .vEffOk a, .vEffOk b => Val.beq a b
    | .vEffFail a, .vEffFail b => Val.beq a b
    | .vBrand n1 r1, .vBrand n2 r2 => n1 == n2 && Val.beq r1 r2
    | _, _ => false

  def Val.beqList : List Val → List Val → Bool
    | [], [] => true
    | x :: xs, y :: ys => Val.beq x y && Val.beqList xs ys
    | _, _ => false

  def Val.beqFields : List (String × Val) → List (String × Val) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => k1 == k2 && Val.beq v1 v2 && Val.beqFields xs ys
    | _, _ => false
end

instance : BEq Val where
  beq := Val.beq

mutual
  theorem Val.beq_refl (a : Val) : Val.beq a a = true := by
    cases a with
    | vInt | vStr | vBool | vUnit => simp [Val.beq]
    | vList xs =>
        simp [Val.beq]
        exact Val.beqList_refl xs
    | vRecord fs =>
        simp [Val.beq]
        exact Val.beqFields_refl fs
    | vAdt _ p =>
        simp [Val.beq, Val.beq_refl p]
    | vOk v =>
        simp [Val.beq, Val.beq_refl v]
    | vErr v =>
        simp [Val.beq, Val.beq_refl v]
    | vEffOk v =>
        simp [Val.beq, Val.beq_refl v]
    | vEffFail e =>
        simp [Val.beq, Val.beq_refl e]
    | vBrand _ r =>
        simp [Val.beq, Val.beq_refl r]
  termination_by a.size
  decreasing_by
    all_goals (simp [Val.size] <;> omega)

  theorem Val.beqList_refl (xs : List Val) : Val.beqList xs xs = true := by
    cases xs with
    | nil => simp [Val.beqList]
    | cons x rest =>
        simp [Val.beqList, Val.beq_refl x, Val.beqList_refl rest]
  termination_by Val.listSize xs
  decreasing_by
    all_goals (simp [Val.listSize] <;> omega)

  theorem Val.beqFields_refl (fs : List (String × Val)) : Val.beqFields fs fs = true := by
    cases fs with
    | nil => simp [Val.beqFields]
    | cons hd rest =>
        rcases hd with ⟨k, v⟩
        simp [Val.beqFields, Val.beq_refl v, Val.beqFields_refl rest]
  termination_by Val.fieldsSize fs
  decreasing_by
    all_goals (simp [Val.fieldsSize] <;> omega)
end

mutual
  theorem Val.eq_of_beq : ∀ (a b : Val), Val.beq a b = true → a = b
    | .vInt x, .vInt y, h => by simp [Val.beq] at h; subst h; rfl
    | .vStr x, .vStr y, h => by simp [Val.beq] at h; subst h; rfl
    | .vBool x, .vBool y, h => by simp [Val.beq] at h; subst h; rfl
    | .vUnit, .vUnit, _ => rfl
    | .vList xs, .vList ys, h => by
        simp [Val.beq] at h
        have := Val.eq_of_beqList xs ys h
        subst this
        rfl
    | .vRecord xs, .vRecord ys, h => by
        simp [Val.beq] at h
        have := Val.eq_of_beqFields xs ys h
        subst this
        rfl
    | .vAdt t1 p1, .vAdt t2 p2, h => by
        simp [Val.beq] at h
        rcases h with ⟨ht, hp⟩
        have hp' := Val.eq_of_beq p1 p2 hp
        subst ht hp'
        rfl
    | .vOk x, .vOk y, h => by
        simp [Val.beq] at h
        have := Val.eq_of_beq x y h
        subst this
        rfl
    | .vErr x, .vErr y, h => by
        simp [Val.beq] at h
        have := Val.eq_of_beq x y h
        subst this
        rfl
    | .vEffOk x, .vEffOk y, h => by
        simp [Val.beq] at h
        have := Val.eq_of_beq x y h
        subst this
        rfl
    | .vEffFail x, .vEffFail y, h => by
        simp [Val.beq] at h
        have := Val.eq_of_beq x y h
        subst this
        rfl
    | .vBrand n1 r1, .vBrand n2 r2, h => by
        simp [Val.beq] at h
        rcases h with ⟨hn, hr⟩
        have hr' := Val.eq_of_beq r1 r2 hr
        subst hn hr'
        rfl
    | .vInt _, .vStr _, h | .vInt _, .vBool _, h | .vInt _, .vUnit, h | .vInt _, .vList _, h
    | .vInt _, .vRecord _, h | .vInt _, .vAdt _ _, h | .vInt _, .vOk _, h | .vInt _, .vErr _, h | .vInt _, .vEffOk _, h | .vInt _, .vEffFail _, h | .vInt _, .vBrand _ _, h
    | .vStr _, .vInt _, h | .vStr _, .vBool _, h | .vStr _, .vUnit, h | .vStr _, .vList _, h
    | .vStr _, .vRecord _, h | .vStr _, .vAdt _ _, h | .vStr _, .vOk _, h | .vStr _, .vErr _, h | .vStr _, .vEffOk _, h | .vStr _, .vEffFail _, h | .vStr _, .vBrand _ _, h
    | .vBool _, .vInt _, h | .vBool _, .vStr _, h | .vBool _, .vUnit, h | .vBool _, .vList _, h
    | .vBool _, .vRecord _, h | .vBool _, .vAdt _ _, h | .vBool _, .vOk _, h | .vBool _, .vErr _, h | .vBool _, .vEffOk _, h | .vBool _, .vEffFail _, h | .vBool _, .vBrand _ _, h
    | .vUnit, .vInt _, h | .vUnit, .vStr _, h | .vUnit, .vBool _, h | .vUnit, .vList _, h
    | .vUnit, .vRecord _, h | .vUnit, .vAdt _ _, h | .vUnit, .vOk _, h | .vUnit, .vErr _, h | .vUnit, .vEffOk _, h | .vUnit, .vEffFail _, h | .vUnit, .vBrand _ _, h
    | .vList _, .vInt _, h | .vList _, .vStr _, h | .vList _, .vBool _, h | .vList _, .vUnit, h
    | .vList _, .vRecord _, h | .vList _, .vAdt _ _, h | .vList _, .vOk _, h | .vList _, .vErr _, h | .vList _, .vEffOk _, h | .vList _, .vEffFail _, h | .vList _, .vBrand _ _, h
    | .vRecord _, .vInt _, h | .vRecord _, .vStr _, h | .vRecord _, .vBool _, h | .vRecord _, .vUnit, h
    | .vRecord _, .vList _, h | .vRecord _, .vAdt _ _, h | .vRecord _, .vOk _, h | .vRecord _, .vErr _, h | .vRecord _, .vEffOk _, h | .vRecord _, .vEffFail _, h | .vRecord _, .vBrand _ _, h
    | .vAdt _ _, .vInt _, h | .vAdt _ _, .vStr _, h | .vAdt _ _, .vBool _, h | .vAdt _ _, .vUnit, h
    | .vAdt _ _, .vList _, h | .vAdt _ _, .vRecord _, h | .vAdt _ _, .vOk _, h | .vAdt _ _, .vErr _, h | .vAdt _ _, .vEffOk _, h | .vAdt _ _, .vEffFail _, h | .vAdt _ _, .vBrand _ _, h
    | .vOk _, .vInt _, h | .vOk _, .vStr _, h | .vOk _, .vBool _, h | .vOk _, .vUnit, h
    | .vOk _, .vList _, h | .vOk _, .vRecord _, h | .vOk _, .vAdt _ _, h | .vOk _, .vErr _, h | .vOk _, .vEffOk _, h | .vOk _, .vEffFail _, h | .vOk _, .vBrand _ _, h
    | .vErr _, .vInt _, h | .vErr _, .vStr _, h | .vErr _, .vBool _, h | .vErr _, .vUnit, h
    | .vErr _, .vList _, h | .vErr _, .vRecord _, h | .vErr _, .vAdt _ _, h | .vErr _, .vOk _, h | .vErr _, .vEffOk _, h | .vErr _, .vEffFail _, h | .vErr _, .vBrand _ _, h
    | .vEffOk _, .vInt _, h | .vEffOk _, .vStr _, h | .vEffOk _, .vBool _, h | .vEffOk _, .vUnit, h
    | .vEffOk _, .vList _, h | .vEffOk _, .vRecord _, h | .vEffOk _, .vAdt _ _, h | .vEffOk _, .vOk _, h | .vEffOk _, .vErr _, h | .vEffOk _, .vEffFail _, h | .vEffOk _, .vBrand _ _, h
    | .vEffFail _, .vInt _, h | .vEffFail _, .vStr _, h | .vEffFail _, .vBool _, h | .vEffFail _, .vUnit, h
    | .vEffFail _, .vList _, h | .vEffFail _, .vRecord _, h | .vEffFail _, .vAdt _ _, h | .vEffFail _, .vOk _, h | .vEffFail _, .vErr _, h | .vEffFail _, .vEffOk _, h | .vEffFail _, .vBrand _ _, h
    | .vBrand _ _, .vInt _, h | .vBrand _ _, .vStr _, h | .vBrand _ _, .vBool _, h | .vBrand _ _, .vUnit, h
    | .vBrand _ _, .vList _, h | .vBrand _ _, .vRecord _, h | .vBrand _ _, .vAdt _ _, h | .vBrand _ _, .vOk _, h | .vBrand _ _, .vErr _, h | .vBrand _ _, .vEffOk _, h | .vBrand _ _, .vEffFail _, h =>
        by simp [Val.beq] at h
  termination_by a _ => a.size
  decreasing_by
    all_goals (simp [Val.size] <;> omega)

  theorem Val.eq_of_beqList : ∀ (xs ys : List Val), Val.beqList xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
        simp [Val.beqList] at h
        have hx := Val.eq_of_beq x y h.1
        have hxs := Val.eq_of_beqList xs ys h.2
        subst hx hxs
        rfl
    | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqList] at h
  termination_by xs _ => Val.listSize xs
  decreasing_by
    all_goals (simp [Val.listSize] <;> omega)

  theorem Val.eq_of_beqFields :
      ∀ (xs ys : List (String × Val)), Val.beqFields xs ys = true → xs = ys
    | [], [], _ => rfl
    | (k1, v1) :: xs, (k2, v2) :: ys, h => by
        simp [Val.beqFields] at h
        rcases h with ⟨⟨hk, hv⟩, hxs⟩
        have hv' := Val.eq_of_beq v1 v2 hv
        have hxs' := Val.eq_of_beqFields xs ys hxs
        subst hk hv' hxs'
        rfl
    | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqFields] at h
  termination_by xs _ => Val.fieldsSize xs
  decreasing_by
    all_goals (simp [Val.fieldsSize] <;> omega)
end

instance : LawfulBEq Val where
  eq_of_beq h := Val.eq_of_beq _ _ h
  rfl := Val.beq_refl _

instance : DecidableEq Val := fun a b =>
  if h : Val.beq a b = true then
    isTrue (Val.eq_of_beq a b h)
  else
    isFalse (fun heq => h (heq ▸ Val.beq_refl a))

abbrev Env := List (String × Val)
abbrev Heap := List (String × Val)
abbrev ExtWorld := String → Val

inductive Outcome where
  | ok (v : Val) (h : Heap)
  | thrown (msg : String) (h : Heap)
  | stuck
  | outOfFuel
  deriving Repr, DecidableEq, BEq

/-- External FFI oracle/handler interface reachable only from `Layer.shell` via `.ffiCall`. -/
abbrev FfiImpl := String → ExtWorld → Heap → List Val → Outcome

def emptyFfi : FfiImpl := fun _ _ _ _ => .stuck

/-- Parameter binding helper matching `params` names with evaluated `vs`. -/
def bindParams : List (String × Ty) → List Val → Option Env
  | [], [] => some []
  | (x, _) :: ps, v :: vs =>
      match bindParams ps vs with
      | some env => some ((x, v) :: env)
      | none => none
  | _, _ => none

def evalUnOp (op : UnOp) (v : Val) : Option Val :=
  match op, v with
  | .negInt, .vInt n => some (.vInt (-n))
  | .notBool, .vBool b => some (.vBool (!b))
  | .strLen, .vStr s => some (.vInt (Int.ofNat s.length))
  | _, _ => none

def evalBinOp (op : BinOp) (v1 v2 : Val) : Option Val :=
  match op, v1, v2 with
  | .add, .vInt a, .vInt b => some (.vInt (a + b))
  | .sub, .vInt a, .vInt b => some (.vInt (a - b))
  | .mul, .vInt a, .vInt b => some (.vInt (a * b))
  | .strConcat, .vStr a, .vStr b => some (.vStr (a ++ b))
  | .eqInt, .vInt a, .vInt b => some (.vBool (a == b))
  | .eqStr, .vStr a, .vStr b => some (.vBool (a == b))
  | .eqBool, .vBool a, .vBool b => some (.vBool (a == b))
  | .ltInt, .vInt a, .vInt b => some (.vBool (decide (a < b)))
  | .andBool, .vBool a, .vBool b => some (.vBool (a && b))
  | .orBool, .vBool a, .vBool b => some (.vBool (a || b))
  | .safeDiv, .vInt a, .vInt b =>
      if b == 0 then some (.vErr (.vStr "division_by_zero"))
      else some (.vOk (.vInt (a / b)))
  | _, _, _ => none

/-- Step result for structural list evaluation helpers. -/
inductive EvalStep (α : Type) where
  | done (val : α) (h : Heap)
  | abort (out : Outcome)
  deriving Repr

def evalExprList (evalFn : Heap → Env → Expr → Outcome) (h : Heap) (env : Env) :
    List Expr → EvalStep (List Val)
  | [] => .done [] h
  | e :: es =>
      match evalFn h env e with
      | .ok v h1 =>
          match evalExprList evalFn h1 env es with
          | .done vs h2 => .done (v :: vs) h2
          | .abort out => .abort out
      | .thrown msg h1 => .abort (.thrown msg h1)
      | .stuck => .abort .stuck
      | .outOfFuel => .abort .outOfFuel

def evalRecordFields (evalFn : Heap → Env → Expr → Outcome) (h : Heap) (env : Env) :
    List (String × Expr) → EvalStep (List (String × Val))
  | [] => .done [] h
  | (k, e) :: rest =>
      match evalFn h env e with
      | .ok v h1 =>
          match evalRecordFields evalFn h1 env rest with
          | .done fs h2 => .done ((k, v) :: fs) h2
          | .abort out => .abort out
      | .thrown msg h1 => .abort (.thrown msg h1)
      | .stuck => .abort .stuck
      | .outOfFuel => .abort .outOfFuel

def evalMapList (evalFn : Heap → Env → Expr → Outcome)
    (elemVar : String) (body : Expr) (h : Heap) (env : Env) :
    List Val → EvalStep (List Val)
  | [] => .done [] h
  | x :: xs =>
      match evalFn h ((elemVar, x) :: env) body with
      | .ok y h1 =>
          match evalMapList evalFn elemVar body h1 env xs with
          | .done ys h2 => .done (y :: ys) h2
          | .abort out => .abort out
      | .thrown msg h1 => .abort (.thrown msg h1)
      | .stuck => .abort .stuck
      | .outOfFuel => .abort .outOfFuel

def evalFilterList (evalFn : Heap → Env → Expr → Outcome)
    (elemVar : String) (pred : Expr) (h : Heap) (env : Env) :
    List Val → EvalStep (List Val)
  | [] => .done [] h
  | x :: xs =>
      match evalFn h ((elemVar, x) :: env) pred with
      | .ok (.vBool keep) h1 =>
          match evalFilterList evalFn elemVar pred h1 env xs with
          | .done ys h2 => .done (if keep then x :: ys else ys) h2
          | .abort out => .abort out
      | .ok _ _ => .abort .stuck
      | .thrown msg h1 => .abort (.thrown msg h1)
      | .stuck => .abort .stuck
      | .outOfFuel => .abort .outOfFuel

def evalReduceList (evalFn : Heap → Env → Expr → Outcome)
    (accVar elemVar : String) (body : Expr) (h : Heap) (env : Env) (acc : Val) :
    List Val → EvalStep Val
  | [] => .done acc h
  | x :: xs =>
      match evalFn h ((elemVar, x) :: (accVar, acc) :: env) body with
      | .ok acc' h1 => evalReduceList evalFn accVar elemVar body h1 env acc' xs
      | .thrown msg h1 => .abort (.thrown msg h1)
      | .stuck => .abort .stuck
      | .outOfFuel => .abort .outOfFuel

/-- Fuel-bounded operational semantics for Safe Core, Effect/FFI Shell, and Dirty TS AST. -/
def evalFuel (fuel : Nat) (prog : Program) (ffi : FfiImpl) (w : ExtWorld) (h : Heap) (env : Env) (e : Expr) :
    Outcome :=
  match fuel with
  | 0 => .outOfFuel
  | fuel' + 1 =>
      let go := evalFuel fuel' prog ffi w
      match e with
      | .intLit n => .ok (.vInt n) h
      | .strLit s => .ok (.vStr s) h
      | .boolLit b => .ok (.vBool b) h
      | .unitLit => .ok .vUnit h
      | .var x =>
          match lookupAssoc env x with
          | some v => .ok v h
          | none => .stuck
      | .letConst x _ rhs body =>
          match go h env rhs with
          | .ok v h1 => go h1 ((x, v) :: env) body
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .unOp op arg =>
          match go h env arg with
          | .ok v h1 =>
              match evalUnOp op v with
              | some res => .ok res h1
              | none => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .binOp op lhs rhs =>
          match go h env lhs with
          | .ok v1 h1 =>
              match go h1 env rhs with
              | .ok v2 h2 =>
                  match evalBinOp op v1 v2 with
                  | some res => .ok res h2
                  | none => .stuck
              | .thrown msg h2 => .thrown msg h2
              | .stuck => .stuck
              | .outOfFuel => .outOfFuel
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .ifElse cond thenBr elseBr =>
          match go h env cond with
          | .ok (.vBool true) h1 => go h1 env thenBr
          | .ok (.vBool false) h1 => go h1 env elseBr
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .recordLit fields =>
          match evalRecordFields go h env fields with
          | .done vs h1 => .ok (.vRecord vs) h1
          | .abort out => out
      | .fieldGet target field =>
          match go h env target with
          | .ok (.vRecord vs) h1 =>
              match lookupAssoc vs field with
              | some v => .ok v h1
              | none => .stuck
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .adtCtor tag payload _ =>
          match go h env payload with
          | .ok v h1 => .ok (.vAdt tag v) h1
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .switch scrut cases =>
          match go h env scrut with
          | .ok (.vAdt tag payload) h1 =>
              match lookupAssoc cases tag with
              | some (binder, body) => go h1 ((binder, payload) :: env) body
              | none => .stuck
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .ok val _ =>
          match go h env val with
          | .ok v h1 => .ok (.vOk v) h1
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .err val _ =>
          match go h env val with
          | .ok v h1 => .ok (.vErr v) h1
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .matchResult scrut okVar okBr errVar errBr =>
          match go h env scrut with
          | .ok (.vOk v) h1 => go h1 ((okVar, v) :: env) okBr
          | .ok (.vErr eVal) h1 => go h1 ((errVar, eVal) :: env) errBr
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .schemaDecode schemaName raw =>
          match go h env raw with
          | .ok v h1 =>
              match lookupSchema prog.schemas schemaName with
              | some decl =>
                  match go h1 [(decl.param, v)] decl.pred with
                  | .ok (.vBool true) h2 => .ok (.vOk (.vBrand schemaName v)) h2
                  | .ok (.vBool false) h2 => .ok (.vErr (.vStr ("schema_failed:" ++ schemaName))) h2
                  | .ok _ _ => .stuck
                  | .thrown msg h2 => .thrown msg h2
                  | .stuck => .stuck
                  | .outOfFuel => .outOfFuel
              | none => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .brandUnwrap target =>
          match go h env target with
          | .ok (.vBrand _ raw) h1 => .ok raw h1
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .listLit _ elems =>
          match evalExprList go h env elems with
          | .done vs h1 => .ok (.vList vs) h1
          | .abort out => out
      | .listMap xs elemVar body =>
          match go h env xs with
          | .ok (.vList vs) h1 =>
              match evalMapList go elemVar body h1 env vs with
              | .done ys h2 => .ok (.vList ys) h2
              | .abort out => out
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .listFilter xs elemVar pred =>
          match go h env xs with
          | .ok (.vList vs) h1 =>
              match evalFilterList go elemVar pred h1 env vs with
              | .done ys h2 => .ok (.vList ys) h2
              | .abort out => out
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .listReduce xs init accVar elemVar body =>
          match go h env xs with
          | .ok (.vList vs) h1 =>
              match go h1 env init with
              | .ok acc0 h2 =>
                  match evalReduceList go accVar elemVar body h2 env acc0 vs with
                  | .done res h3 => .ok res h3
                  | .abort out => out
              | .thrown msg h2 => .thrown msg h2
              | .stuck => .stuck
              | .outOfFuel => .outOfFuel
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .callFunc fnName args =>
          match evalExprList go h env args with
          | .done vs h1 =>
              match lookupFunc prog.funcs fnName with
              | some f =>
                  match bindParams f.params vs with
                  | some fnEnv => go h1 fnEnv f.body
                  | none => .stuck
              | none => .stuck
          | .abort out => out
      -- Effect & FFI Shell constructs
      | .effectSucceed val _ =>
          match go h env val with
          | .ok v h1 => .ok (.vEffOk v) h1
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .effectFail errExpr _ =>
          match go h env errExpr with
          | .ok eVal h1 => .ok (.vEffFail eVal) h1
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .effectBind eff x cont =>
          match go h env eff with
          | .ok (.vEffOk v) h1 => go h1 ((x, v) :: env) cont
          | .ok (.vEffFail eVal) h1 => .ok (.vEffFail eVal) h1
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .effectCatch eff eVar handler =>
          match go h env eff with
          | .ok (.vEffOk v) h1 => .ok (.vEffOk v) h1
          | .ok (.vEffFail eVal) h1 => go h1 ((eVar, eVal) :: env) handler
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .ffiCall ffiName args =>
          match evalExprList go h env args with
          | .done vs h1 => ffi ffiName w h1 vs
          | .abort out => out
      -- Dirty TS constructs
      | .throwExpr msg => .thrown msg h
      | .whileLoop cond body =>
          match go h env cond with
          | .ok (.vBool true) h1 =>
              match go h1 env body with
              | .ok _ h2 => go h2 env (.whileLoop cond body)
              | .thrown msg h2 => .thrown msg h2
              | .stuck => .stuck
              | .outOfFuel => .outOfFuel
          | .ok (.vBool false) h1 => .ok .vUnit h1
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .mutateHeap key val =>
          match go h env val with
          | .ok v h1 => .ok .vUnit ((key, v) :: h1)
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .readHeap key =>
          match lookupAssoc h key with
          | some v => .ok v h
          | none => .ok .vUnit h
      | .impureGlobal key => .ok (w key) h
      | .unsafeCast target _ =>
          go h env target
      | .forgeBrand schemaName raw =>
          match go h env raw with
          | .ok v h1 => .ok (.vBrand schemaName v) h1
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .switchWithDefault scrut cases defaultBr =>
          match go h env scrut with
          | .ok (.vAdt tag payload) h1 =>
              match lookupAssoc cases tag with
              | some (binder, body) => go h1 ((binder, payload) :: env) body
              | none => go h1 env defaultBr
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel

/-! ## Fuel monotonicity lemmas -/

theorem evalExprList_mono
    {fn1 fn2 : Heap → Env → Expr → Outcome}
    (hmono : ∀ h env e, fn1 h env e ≠ .outOfFuel → fn2 h env e = fn1 h env e)
    (h : Heap) (env : Env) (es : List Expr)
    (hnot : evalExprList fn1 h env es ≠ .abort .outOfFuel) :
    evalExprList fn2 h env es = evalExprList fn1 h env es := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
      simp [evalExprList]
      cases h1 : fn1 h env e with
      | outOfFuel =>
          simp [evalExprList, h1] at hnot
      | thrown msg heap1 =>
          have := hmono h env e (by simp [h1])
          rw [this, h1]
      | stuck =>
          have := hmono h env e (by simp [h1])
          rw [this, h1]
      | ok v heap1 =>
          have := hmono h env e (by simp [h1])
          rw [this, h1]
          dsimp only
          have hnot_tl : evalExprList fn1 heap1 env es ≠ .abort .outOfFuel := by
            simp [evalExprList, h1] at hnot
            cases htl : evalExprList fn1 heap1 env es with
            | done => simp
            | abort out =>
                simp [htl] at hnot
                exact fun heq => hnot (by cases heq; rfl)
          rw [ih heap1 hnot_tl]

theorem evalRecordFields_mono
    {fn1 fn2 : Heap → Env → Expr → Outcome}
    (hmono : ∀ h env e, fn1 h env e ≠ .outOfFuel → fn2 h env e = fn1 h env e)
    (h : Heap) (env : Env) (fs : List (String × Expr))
    (hnot : evalRecordFields fn1 h env fs ≠ .abort .outOfFuel) :
    evalRecordFields fn2 h env fs = evalRecordFields fn1 h env fs := by
  induction fs generalizing h with
  | nil => rfl
  | cons hd fs ih =>
      rcases hd with ⟨k, e⟩
      simp [evalRecordFields]
      cases h1 : fn1 h env e with
      | outOfFuel =>
          simp [evalRecordFields, h1] at hnot
      | thrown msg heap1 =>
          have := hmono h env e (by simp [h1])
          rw [this, h1]
      | stuck =>
          have := hmono h env e (by simp [h1])
          rw [this, h1]
      | ok v heap1 =>
          have := hmono h env e (by simp [h1])
          rw [this, h1]
          dsimp only
          have hnot_tl : evalRecordFields fn1 heap1 env fs ≠ .abort .outOfFuel := by
            simp [evalRecordFields, h1] at hnot
            cases htl : evalRecordFields fn1 heap1 env fs with
            | done => simp
            | abort out =>
                simp [htl] at hnot
                exact fun heq => hnot (by cases heq; rfl)
          rw [ih heap1 hnot_tl]

theorem evalMapList_mono
    {fn1 fn2 : Heap → Env → Expr → Outcome}
    (hmono : ∀ h env e, fn1 h env e ≠ .outOfFuel → fn2 h env e = fn1 h env e)
    (elemVar : String) (body : Expr) (h : Heap) (env : Env) (xs : List Val)
    (hnot : evalMapList fn1 elemVar body h env xs ≠ .abort .outOfFuel) :
    evalMapList fn2 elemVar body h env xs = evalMapList fn1 elemVar body h env xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
      simp [evalMapList]
      cases h1 : fn1 h ((elemVar, x) :: env) body with
      | outOfFuel =>
          simp [evalMapList, h1] at hnot
      | thrown msg heap1 =>
          have := hmono h ((elemVar, x) :: env) body (by simp [h1])
          rw [this, h1]
      | stuck =>
          have := hmono h ((elemVar, x) :: env) body (by simp [h1])
          rw [this, h1]
      | ok y heap1 =>
          have := hmono h ((elemVar, x) :: env) body (by simp [h1])
          rw [this, h1]
          dsimp only
          have hnot_tl : evalMapList fn1 elemVar body heap1 env xs ≠ .abort .outOfFuel := by
            simp [evalMapList, h1] at hnot
            cases htl : evalMapList fn1 elemVar body heap1 env xs with
            | done => simp
            | abort out =>
                simp [htl] at hnot
                exact fun heq => hnot (by cases heq; rfl)
          rw [ih heap1 hnot_tl]

theorem evalFilterList_mono
    {fn1 fn2 : Heap → Env → Expr → Outcome}
    (hmono : ∀ h env e, fn1 h env e ≠ .outOfFuel → fn2 h env e = fn1 h env e)
    (elemVar : String) (pred : Expr) (h : Heap) (env : Env) (xs : List Val)
    (hnot : evalFilterList fn1 elemVar pred h env xs ≠ .abort .outOfFuel) :
    evalFilterList fn2 elemVar pred h env xs = evalFilterList fn1 elemVar pred h env xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
      simp [evalFilterList]
      cases h1 : fn1 h ((elemVar, x) :: env) pred with
      | outOfFuel =>
          simp [evalFilterList, h1] at hnot
      | thrown msg heap1 =>
          have := hmono h ((elemVar, x) :: env) pred (by simp [h1])
          rw [this, h1]
      | stuck =>
          have := hmono h ((elemVar, x) :: env) pred (by simp [h1])
          rw [this, h1]
      | ok v heap1 =>
          have := hmono h ((elemVar, x) :: env) pred (by simp [h1])
          rw [this, h1]
          cases v with
          | vBool keep =>
              dsimp only
              have hnot_tl : evalFilterList fn1 elemVar pred heap1 env xs ≠ .abort .outOfFuel := by
                simp [evalFilterList, h1] at hnot
                cases htl : evalFilterList fn1 elemVar pred heap1 env xs with
                | done => simp
                | abort out =>
                    simp [htl] at hnot
                    exact fun heq => hnot (by cases heq; rfl)
              rw [ih heap1 hnot_tl]
          | vInt _ | vStr _ | vUnit | vList _ | vRecord _ | vAdt _ _ | vOk _ | vErr _ | vEffOk _ | vEffFail _ | vBrand _ _ =>
              simp

theorem evalReduceList_mono
    {fn1 fn2 : Heap → Env → Expr → Outcome}
    (hmono : ∀ h env e, fn1 h env e ≠ .outOfFuel → fn2 h env e = fn1 h env e)
    (accVar elemVar : String) (body : Expr) (h : Heap) (env : Env) (acc : Val) (xs : List Val)
    (hnot : evalReduceList fn1 accVar elemVar body h env acc xs ≠ .abort .outOfFuel) :
    evalReduceList fn2 accVar elemVar body h env acc xs =
      evalReduceList fn1 accVar elemVar body h env acc xs := by
  induction xs generalizing h acc with
  | nil => rfl
  | cons x xs ih =>
      simp [evalReduceList]
      cases h1 : fn1 h ((elemVar, x) :: (accVar, acc) :: env) body with
      | outOfFuel =>
          simp [evalReduceList, h1] at hnot
      | thrown msg heap1 =>
          have := hmono h ((elemVar, x) :: (accVar, acc) :: env) body (by simp [h1])
          rw [this, h1]
      | stuck =>
          have := hmono h ((elemVar, x) :: (accVar, acc) :: env) body (by simp [h1])
          rw [this, h1]
      | ok acc' heap1 =>
          have := hmono h ((elemVar, x) :: (accVar, acc) :: env) body (by simp [h1])
          rw [this, h1]
          have hnot_tl : evalReduceList fn1 accVar elemVar body heap1 env acc' xs ≠ .abort .outOfFuel := by
            simp [evalReduceList, h1] at hnot
            exact hnot
          exact ih heap1 acc' hnot_tl

/-- Fuel monotonicity: once evaluation produces a non-`outOfFuel` result, adding fuel never changes it. -/
theorem evalFuel_mono {f f' : Nat} {prog : Program} {ffi : FfiImpl} {w : ExtWorld} {h : Heap} {env : Env} {e : Expr}
    (hle : f ≤ f') (hnot : evalFuel f prog ffi w h env e ≠ .outOfFuel) :
    evalFuel f' prog ffi w h env e = evalFuel f prog ffi w h env e := by
  induction f generalizing f' h env e with
  | zero =>
      simp [evalFuel] at hnot
  | succ k ih =>
      cases f' with
      | zero => omega
      | succ k' =>
          have hkk : k ≤ k' := Nat.le_of_succ_le_succ hle
          have ih_fn : ∀ h0 env0 e0,
              evalFuel k prog ffi w h0 env0 e0 ≠ .outOfFuel →
              evalFuel k' prog ffi w h0 env0 e0 = evalFuel k prog ffi w h0 env0 e0 :=
            fun h0 env0 e0 h0not => ih hkk h0not
          cases e with
          | intLit | strLit | boolLit | unitLit | throwExpr | readHeap | impureGlobal =>
              simp [evalFuel]
          | var x =>
              simp [evalFuel]
          | letConst x annTy rhs body =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env rhs with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env rhs (by simp [h1]), h1]
              | ok v heap1 =>
                  rw [ih_fn h env rhs (by simp [h1]), h1]
                  dsimp only
                  simp [h1] at hnot
                  exact ih_fn heap1 ((x, v) :: env) body hnot
          | unOp op arg =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env arg with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env arg (by simp [h1]), h1]
          | binOp op lhs rhs =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env lhs with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env lhs (by simp [h1]), h1]
              | ok v1 heap1 =>
                  rw [ih_fn h env lhs (by simp [h1]), h1]
                  dsimp only
                  simp [h1] at hnot
                  cases h2 : evalFuel k prog ffi w heap1 env rhs with
                  | outOfFuel => simp [h2] at hnot
                  | thrown | stuck | ok _ _ => rw [ih_fn heap1 env rhs (by simp [h2]), h2]
          | ifElse cond thenBr elseBr =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env cond with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env cond (by simp [h1]), h1]
              | ok vc heap1 =>
                  rw [ih_fn h env cond (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vc with
                  | vBool b =>
                      cases b <;> dsimp only <;> exact ih_fn heap1 env _ hnot
                  | vInt _ | vStr _ | vUnit | vList _ | vRecord _ | vAdt _ _ | vOk _ | vErr _ | vEffOk _ | vEffFail _ | vBrand _ _ =>
                      simp
          | recordLit fields =>
              simp only [evalFuel] at hnot ⊢
              have hnot_l : evalRecordFields (evalFuel k prog ffi w) h env fields ≠ .abort .outOfFuel := by
                intro heq
                simp [heq] at hnot
              rw [evalRecordFields_mono ih_fn h env fields hnot_l]
          | fieldGet target field =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env target with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env target (by simp [h1]), h1]
          | adtCtor tag payload adtTy =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env payload with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env payload (by simp [h1]), h1]
          | switch scrut cases =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env scrut with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env scrut (by simp [h1]), h1]
              | ok vs heap1 =>
                  rw [ih_fn h env scrut (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vs with
                  | vAdt tag payload =>
                      dsimp only
                      cases hlu : lookupAssoc cases tag with
                      | none => simp
                      | some p =>
                          simp [hlu] at hnot
                          dsimp only
                          exact ih_fn heap1 ((p.1, payload) :: env) p.2 hnot
                  | vInt _ | vStr _ | vBool _ | vUnit | vList _ | vRecord _ | vOk _ | vErr _ | vEffOk _ | vEffFail _ | vBrand _ _ =>
                      simp
          | ok val _ =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env val with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env val (by simp [h1]), h1]
          | err val _ =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env val with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env val (by simp [h1]), h1]
          | matchResult scrut okVar okBr errVar errBr =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env scrut with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env scrut (by simp [h1]), h1]
              | ok vs heap1 =>
                  rw [ih_fn h env scrut (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vs with
                  | vOk v => dsimp only; exact ih_fn heap1 ((okVar, v) :: env) okBr hnot
                  | vErr ev => dsimp only; exact ih_fn heap1 ((errVar, ev) :: env) errBr hnot
                  | vInt _ | vStr _ | vBool _ | vUnit | vList _ | vRecord _ | vAdt _ _ | vEffOk _ | vEffFail _ | vBrand _ _ => simp
          | schemaDecode schemaName raw =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env raw with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env raw (by simp [h1]), h1]
              | ok v heap1 =>
                  rw [ih_fn h env raw (by simp [h1]), h1]
                  dsimp only
                  simp [h1] at hnot
                  cases hs : lookupSchema prog.schemas schemaName with
                  | none => simp
                  | some decl =>
                      simp [hs] at hnot
                      dsimp only
                      cases hp : evalFuel k prog ffi w heap1 [(decl.param, v)] decl.pred with
                      | outOfFuel => simp [hp] at hnot
                      | thrown | stuck | ok _ _ =>
                          rw [ih_fn heap1 [(decl.param, v)] decl.pred (by simp [hp]), hp]
          | brandUnwrap target =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env target with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env target (by simp [h1]), h1]
          | listLit _ elems =>
              simp only [evalFuel] at hnot ⊢
              have hnot_l : evalExprList (evalFuel k prog ffi w) h env elems ≠ .abort .outOfFuel := by
                intro heq; simp [heq] at hnot
              rw [evalExprList_mono ih_fn h env elems hnot_l]
          | listMap xs elemVar body =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env xs with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env xs (by simp [h1]), h1]
              | ok vx heap1 =>
                  rw [ih_fn h env xs (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vx with
                  | vList vs =>
                      dsimp only
                      have hnot_m : evalMapList (evalFuel k prog ffi w) elemVar body heap1 env vs ≠ .abort .outOfFuel := by
                        intro heq; simp [heq] at hnot
                      rw [evalMapList_mono ih_fn elemVar body heap1 env vs hnot_m]
                  | _ => simp
          | listFilter xs elemVar pred =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env xs with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env xs (by simp [h1]), h1]
              | ok vx heap1 =>
                  rw [ih_fn h env xs (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vx with
                  | vList vs =>
                      dsimp only
                      have hnot_f : evalFilterList (evalFuel k prog ffi w) elemVar pred heap1 env vs ≠ .abort .outOfFuel := by
                        intro heq; simp [heq] at hnot
                      rw [evalFilterList_mono ih_fn elemVar pred heap1 env vs hnot_f]
                  | _ => simp
          | listReduce xs init accVar elemVar body =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env xs with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env xs (by simp [h1]), h1]
              | ok vx heap1 =>
                  rw [ih_fn h env xs (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vx with
                  | vList vs =>
                      dsimp only
                      cases h2 : evalFuel k prog ffi w heap1 env init with
                      | outOfFuel => simp [h2] at hnot
                      | thrown | stuck => rw [ih_fn heap1 env init (by simp [h2]), h2]
                      | ok acc0 heap2 =>
                          rw [ih_fn heap1 env init (by simp [h2]), h2]
                          dsimp only
                          simp [h2] at hnot
                          have hnot_r : evalReduceList (evalFuel k prog ffi w) accVar elemVar body heap2 env acc0 vs ≠ .abort .outOfFuel := by
                            intro heq; simp [heq] at hnot
                          rw [evalReduceList_mono ih_fn accVar elemVar body heap2 env acc0 vs hnot_r]
                  | _ => simp
          | callFunc fnName args =>
              simp only [evalFuel] at hnot ⊢
              have hnot_a : evalExprList (evalFuel k prog ffi w) h env args ≠ .abort .outOfFuel := by
                intro heq; simp [heq] at hnot
              rw [evalExprList_mono ih_fn h env args hnot_a]
              cases ha : evalExprList (evalFuel k prog ffi w) h env args with
              | abort _ => simp
              | done vs heap1 =>
                  simp [ha] at hnot
                  dsimp only
                  cases hf : lookupFunc prog.funcs fnName with
                  | none => simp
                  | some f =>
                      simp [hf] at hnot
                      dsimp only
                      cases hb : bindParams f.params vs with
                      | none => simp
                      | some fnEnv =>
                          simp [hb] at hnot
                          dsimp only
                          exact ih_fn heap1 fnEnv f.body hnot
          | effectSucceed val _ =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env val with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env val (by simp [h1]), h1]
          | effectFail errExpr _ =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env errExpr with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env errExpr (by simp [h1]), h1]
          | effectBind eff x cont =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env eff with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env eff (by simp [h1]), h1]
              | ok vs heap1 =>
                  rw [ih_fn h env eff (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vs with
                  | vEffOk v => dsimp only; exact ih_fn heap1 ((x, v) :: env) cont hnot
                  | vEffFail _ => rfl
                  | vInt _ | vStr _ | vBool _ | vUnit | vList _ | vRecord _ | vAdt _ _ | vOk _ | vErr _ | vBrand _ _ => simp
          | effectCatch eff eVar handler =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env eff with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env eff (by simp [h1]), h1]
              | ok vs heap1 =>
                  rw [ih_fn h env eff (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vs with
                  | vEffOk _ => rfl
                  | vEffFail ev => dsimp only; exact ih_fn heap1 ((eVar, ev) :: env) handler hnot
                  | vInt _ | vStr _ | vBool _ | vUnit | vList _ | vRecord _ | vAdt _ _ | vOk _ | vErr _ | vBrand _ _ => simp
          | ffiCall ffiName args =>
              simp only [evalFuel] at hnot ⊢
              have hnot_a : evalExprList (evalFuel k prog ffi w) h env args ≠ .abort .outOfFuel := by
                intro heq; simp [heq] at hnot
              rw [evalExprList_mono ih_fn h env args hnot_a]
          | whileLoop cond body =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env cond with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env cond (by simp [h1]), h1]
              | ok vc heap1 =>
                  rw [ih_fn h env cond (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vc with
                  | vBool b =>
                      cases b with
                      | false => rfl
                      | true =>
                          dsimp only
                          cases h2 : evalFuel k prog ffi w heap1 env body with
                          | outOfFuel => simp [h2] at hnot
                          | thrown | stuck => rw [ih_fn heap1 env body (by simp [h2]), h2]
                          | ok _ heap2 =>
                              rw [ih_fn heap1 env body (by simp [h2]), h2]
                              dsimp only
                              simp [h2] at hnot
                              exact ih_fn heap2 env (.whileLoop cond body) hnot
                  | _ => simp
          | mutateHeap key val =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env val with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env val (by simp [h1]), h1]
          | unsafeCast target _ =>
              simp only [evalFuel] at hnot ⊢
              exact ih_fn h env target hnot
          | forgeBrand schemaName raw =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env raw with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env raw (by simp [h1]), h1]
          | switchWithDefault scrut cases defaultBr =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env scrut with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env scrut (by simp [h1]), h1]
              | ok vs heap1 =>
                  rw [ih_fn h env scrut (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vs with
                  | vAdt tag payload =>
                      dsimp only
                      cases hlu : lookupAssoc cases tag with
                      | none =>
                          simp [hlu] at hnot
                          exact ih_fn heap1 env defaultBr hnot
                      | some p =>
                          simp [hlu] at hnot
                          exact ih_fn heap1 ((p.1, payload) :: env) p.2 hnot
                  | _ => simp

end SoundTs
