/-
  SoundTs.Semantics — Fuel-bounded Operational Semantics with Heap, ExtWorld, Exceptions, and Fuel Monotonicity
-/
import SoundTs.Syntax

namespace SoundTs

/-- Runtime values of `ts_mini` (including 53-bit `vSafeInt`, `bigint` `vInt`, `Option`, and closures). -/
inductive Val where
  | vInt (n : Int)
  | vSafeInt (n : Int)
  | vStr (s : String)
  | vBool (b : Bool)
  | vUnit
  | vNone
  | vSome (v : Val)
  | vList (elems : List Val)
  | vRecord (fields : List (String × Val))
  | vAdt (tag : String) (payload : Val)
  | vOk (v : Val)
  | vErr (v : Val)
  | vEffOk (v : Val)
  | vEffFail (e : Val)
  | vBrand (name : String) (raw : Val)
  | vClosure (capturedEnv : List (String × Val)) (params : List (String × Ty)) (body : Expr)
  deriving Repr

def Val.ctorTag : Val → Nat
  | .vInt _ => 0
  | .vSafeInt _ => 1
  | .vStr _ => 2
  | .vBool _ => 3
  | .vUnit => 4
  | .vNone => 5
  | .vSome _ => 6
  | .vList _ => 7
  | .vRecord _ => 8
  | .vAdt _ _ => 9
  | .vOk _ => 10
  | .vErr _ => 11
  | .vEffOk _ => 12
  | .vEffFail _ => 13
  | .vBrand _ _ => 14
  | .vClosure _ _ _ => 15

mutual
  def Val.size : Val → Nat
    | .vInt _ | .vSafeInt _ | .vStr _ | .vBool _ | .vUnit | .vNone => 1
    | .vSome v | .vOk v | .vErr v | .vEffOk v | .vEffFail v | .vBrand _ v | .vAdt _ v => 1 + v.size
    | .vList xs => 1 + Val.listSize xs
    | .vRecord fs => 1 + Val.fieldsSize fs
    | .vClosure cEnv _ _ => 1 + Val.fieldsSize cEnv

  def Val.listSize : List Val → Nat
    | [] => 0
    | x :: xs => 1 + x.size + Val.listSize xs

  def Val.fieldsSize : List (String × Val) → Nat
    | [] => 0
    | (_, v) :: rest => 1 + v.size + Val.fieldsSize rest
end

mutual
  /-- Sound first-order equality (`vClosure` is conservative `false`). -/
  def Val.beq : Val → Val → Bool
    | .vInt a, .vInt b => a == b
    | .vSafeInt a, .vSafeInt b => a == b
    | .vStr a, .vStr b => a == b
    | .vBool a, .vBool b => a == b
    | .vUnit, .vUnit => true
    | .vNone, .vNone => true
    | .vSome a, .vSome b => Val.beq a b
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

private theorem val_eq_of_beq_sz (sz : Nat) :
    ∀ (a b : Val), a.size ≤ sz → Val.beq a b = true → a = b := by
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
  have hlist : ∀ (xs ys : List Val), 1 + Val.listSize xs ≤ sz → Val.beqList xs ys = true → xs = ys := by
    intro xs
    induction xs with
    | nil =>
        intro ys _ hb
        cases ys with
        | nil => rfl
        | cons => simp [Val.beqList] at hb
    | cons x tl ih_l =>
        intro ys hle hb
        cases ys with
        | nil => simp [Val.beqList] at hb
        | cons y yr =>
            simp only [Val.beqList, Bool.and_eq_true] at hb
            have hx := ih x.size (by simp [Val.listSize] at hle; omega) x y (Nat.le_refl _) hb.1
            have htl := ih_l yr (by simp [Val.listSize] at hle ⊢; omega) hb.2
            subst hx htl; rfl
  have hfields : ∀ (xs ys : List (String × Val)), 1 + Val.fieldsSize xs ≤ sz → Val.beqFields xs ys = true → xs = ys := by
    intro xs
    induction xs with
    | nil =>
        intro ys _ hb
        cases ys with
        | nil => rfl
        | cons => simp [Val.beqFields] at hb
    | cons hd tl ih_f =>
        intro ys hle hb
        rcases hd with ⟨k1, v1⟩
        cases ys with
        | nil => simp [Val.beqFields] at hb
        | cons hd2 yr =>
            rcases hd2 with ⟨k2, v2⟩
            simp only [Val.beqFields, Bool.and_eq_true, beq_iff_eq] at hb
            have hv := ih v1.size (by simp [Val.fieldsSize] at hle; omega) v1 v2 (Nat.le_refl _) hb.1.2
            have htl := ih_f yr (by simp [Val.fieldsSize] at hle ⊢; omega) hb.2
            rcases hb with ⟨⟨hk, _⟩, _⟩
            subst hk hv htl; rfl
  intro a b hle h
  cases a <;> cases b <;> simp only [Val.beq, Bool.and_eq_true, beq_iff_eq] at h <;>
    first
    | exact absurd h Bool.false_ne_true
    | rfl
    | (subst h; rfl)
    | (have := hlist _ _ hle h; subst this; rfl)
    | (have := hfields _ _ hle h; subst this; rfl)
    | (have := ih _ (by simp [Val.size] at hle; omega) _ _ (Nat.le_refl _) h; subst this; rfl)
    | (rcases h with ⟨ht, hp⟩
       have := ih _ (by simp [Val.size] at hle; omega) _ _ (Nat.le_refl _) hp
       subst ht this; rfl)

theorem Val.eq_of_beq (a b : Val) (h : Val.beq a b = true) : a = b :=
  val_eq_of_beq_sz a.size a b (Nat.le_refl _) h

theorem Val.eq_of_beqList : ∀ (xs ys : List Val), Val.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [Val.beqList, Bool.and_eq_true] at h
      have hx := Val.eq_of_beq x y h.1
      have hxs := Val.eq_of_beqList xs ys h.2
      subst hx hxs; rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqList] at h

theorem Val.eq_of_beqFields :
    ∀ (xs ys : List (String × Val)), Val.beqFields xs ys = true → xs = ys
  | [], [], _ => rfl
  | (k1, v1) :: xs, (k2, v2) :: ys, h => by
      simp only [Val.beqFields, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hk, hv⟩, hxs⟩
      have hv' := Val.eq_of_beq v1 v2 hv
      have hxs' := Val.eq_of_beqFields xs ys hxs
      subst hk hv' hxs'; rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqFields] at h

mutual
  /-- Sound first-order disequality (`vClosure` conservatively returns `false`). -/
  def Val.definitelyNeq : Val → Val → Bool
    | .vInt a, .vInt b => a != b
    | .vSafeInt a, .vSafeInt b => a != b
    | .vStr a, .vStr b => a != b
    | .vBool a, .vBool b => a != b
    | .vSome a, .vSome b => Val.definitelyNeq a b
    | .vList xs, .vList ys => Val.definitelyNeqList xs ys
    | .vAdt t1 p1, .vAdt t2 p2 => t1 != t2 || Val.definitelyNeq p1 p2
    | .vOk a, .vOk b => Val.definitelyNeq a b
    | .vErr a, .vErr b => Val.definitelyNeq a b
    | .vEffOk a, .vEffOk b => Val.definitelyNeq a b
    | .vEffFail a, .vEffFail b => Val.definitelyNeq a b
    | .vBrand n1 r1, .vBrand n2 r2 => n1 != n2 || Val.definitelyNeq r1 r2
    | .vClosure _ _ _, .vClosure _ _ _ => false
    | a, b => a.ctorTag != b.ctorTag

  def Val.definitelyNeqList : List Val → List Val → Bool
    | [], [] => false
    | x :: xs, y :: ys => Val.definitelyNeq x y || Val.definitelyNeqList xs ys
    | _, _ => true
end

private theorem val_ne_of_definitelyNeq_sz (sz : Nat) :
    ∀ (a b : Val), a.size ≤ sz → Val.definitelyNeq a b = true → a ≠ b := by
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
  have hlist : ∀ (xs ys : List Val), 1 + Val.listSize xs ≤ sz → Val.definitelyNeqList xs ys = true → xs ≠ ys := by
    intro xs
    induction xs with
    | nil =>
        intro ys _ hb
        cases ys with
        | nil => simp [Val.definitelyNeqList] at hb
        | cons => intro heq; cases heq
    | cons x tl ih_l =>
        intro ys hle hb
        cases ys with
        | nil => intro heq; cases heq
        | cons y yr =>
            simp only [Val.definitelyNeqList, Bool.or_eq_true] at hb
            intro heq; injection heq with hx htl
            rcases hb with hne | hne
            · exact ih x.size (by simp [Val.listSize] at hle; omega) x y (Nat.le_refl _) hne hx
            · exact ih_l yr (by simp [Val.listSize] at hle ⊢; omega) hne htl
  intro a b hle h heq
  cases heq
  cases a <;> simp only [Val.definitelyNeq, Val.ctorTag, bne_self_eq_false, Bool.or_eq_true] at h <;>
    first
    | exact absurd h Bool.false_ne_true
    | exact hlist _ _ hle h rfl
    | exact ih _ (by simp [Val.size] at hle; omega) _ _ (Nat.le_refl _) h rfl
    | (rcases h with hne | hne
       · exact absurd hne Bool.false_ne_true
       · exact ih _ (by simp [Val.size] at hle; omega) _ _ (Nat.le_refl _) hne rfl)

theorem Val.ne_of_definitelyNeq (a b : Val) (h : Val.definitelyNeq a b = true) : a ≠ b :=
  val_ne_of_definitelyNeq_sz a.size a b (Nat.le_refl _) h

abbrev Env := List (String × Val)
abbrev Heap := List (String × Val)
abbrev ExtWorld := String → Val

def heapBeq : Heap → Heap → Bool := Val.beqFields

theorem heap_eq_of_beq {h1 h2 : Heap} (h : heapBeq h1 h2 = true) : h1 = h2 :=
  Val.eq_of_beqFields h1 h2 h

inductive Outcome where
  | ok (v : Val) (h : Heap)
  | thrown (msg : String) (h : Heap)
  | stuck
  | outOfFuel
  deriving Repr

def Outcome.beq : Outcome → Outcome → Bool
  | .ok v1 h1, .ok v2 h2 => Val.beq v1 v2 && heapBeq h1 h2
  | .thrown m1 h1, .thrown m2 h2 => m1 == m2 && heapBeq h1 h2
  | .stuck, .stuck => true
  | .outOfFuel, .outOfFuel => true
  | _, _ => false

instance : BEq Outcome where
  beq := Outcome.beq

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
  | .negSafeInt, .vSafeInt n => some (.vSafeInt (-n))
  | .safeIntToInt, .vSafeInt n => some (.vInt n)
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
  | .safeAdd, .vSafeInt a, .vSafeInt b =>
      let r := a + b
      if inSafeIntRange r then some (.vOk (.vSafeInt r)) else some (.vErr (.vStr "safe_int_overflow"))
  | .safeSub, .vSafeInt a, .vSafeInt b =>
      let r := a - b
      if inSafeIntRange r then some (.vOk (.vSafeInt r)) else some (.vErr (.vStr "safe_int_overflow"))
  | .safeMul, .vSafeInt a, .vSafeInt b =>
      let r := a * b
      if inSafeIntRange r then some (.vOk (.vSafeInt r)) else some (.vErr (.vStr "safe_int_overflow"))
  | .safeDiv53, .vSafeInt a, .vSafeInt b =>
      if b == 0 then some (.vErr (.vStr "division_by_zero"))
      else
        let r := a / b
        if inSafeIntRange r then some (.vOk (.vSafeInt r)) else some (.vErr (.vStr "safe_int_overflow"))
  | .eqSafeInt, .vSafeInt a, .vSafeInt b => some (.vBool (a == b))
  | .ltSafeInt, .vSafeInt a, .vSafeInt b => some (.vBool (decide (a < b)))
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
      | .safeIntLit n =>
          if inSafeIntRange n then .ok (.vSafeInt n) h else .stuck
      | .strLit s => .ok (.vStr s) h
      | .boolLit b => .ok (.vBool b) h
      | .unitLit => .ok .vUnit h
      | .optNone _ => .ok .vNone h
      | .optSome val =>
          match go h env val with
          | .ok v h1 => .ok (.vSome v) h1
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
      | .matchOpt scrut someVar someBr noneBr =>
          match go h env scrut with
          | .ok (.vSome v) h1 => go h1 ((someVar, v) :: env) someBr
          | .ok .vNone h1 => go h1 env noneBr
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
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
      | .intToSafeInt arg =>
          match go h env arg with
          | .ok (.vInt n) h1 =>
              if inSafeIntRange n then .ok (.vOk (.vSafeInt n)) h1
              else .ok (.vErr (.vStr "safe_int_overflow")) h1
          | .ok _ _ => .stuck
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
      | .lam _ params _ body =>
          .ok (.vClosure env params body) h
      | .callClosure callee args =>
          match go h env callee with
          | .ok (.vClosure cEnv params body) h1 =>
              match evalExprList go h1 env args with
              | .done vs h2 =>
                  match bindParams params vs with
                  | some callEnv => go h2 (callEnv ++ cEnv) body
                  | none => .stuck
              | .abort out => out
          | .ok _ _ => .stuck
          | .thrown msg h1 => .thrown msg h1
          | .stuck => .stuck
          | .outOfFuel => .outOfFuel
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
      | .uncheckedSafeIntArith _ _ _ => .stuck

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
          | _ => simp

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
          | intLit | safeIntLit _ | strLit | boolLit | unitLit | optNone _
          | lam _ _ _ _ | throwExpr | readHeap | impureGlobal | uncheckedSafeIntArith _ _ _ =>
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
          | intToSafeInt arg =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env arg with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env arg (by simp [h1]), h1]
          | optSome val =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env val with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck | ok _ _ => rw [ih_fn h env val (by simp [h1]), h1]
          | matchOpt scrut someVar someBr noneBr =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env scrut with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env scrut (by simp [h1]), h1]
              | ok vs heap1 =>
                  rw [ih_fn h env scrut (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vs with
                  | vSome v => dsimp only; exact ih_fn heap1 ((someVar, v) :: env) someBr hnot
                  | vNone => dsimp only; exact ih_fn heap1 env noneBr hnot
                  | _ => simp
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
                  | _ => simp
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
                  | _ => simp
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
                  | _ => simp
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
          | callClosure callee args =>
              simp only [evalFuel] at hnot ⊢
              cases h1 : evalFuel k prog ffi w h env callee with
              | outOfFuel => simp [h1] at hnot
              | thrown | stuck => rw [ih_fn h env callee (by simp [h1]), h1]
              | ok vc heap1 =>
                  rw [ih_fn h env callee (by simp [h1]), h1]
                  simp [h1] at hnot
                  cases vc with
                  | vClosure cEnv params body =>
                      dsimp only
                      have hnot_a : evalExprList (evalFuel k prog ffi w) heap1 env args ≠ .abort .outOfFuel := by
                        intro heq; simp [heq] at hnot
                      rw [evalExprList_mono ih_fn heap1 env args hnot_a]
                      cases ha : evalExprList (evalFuel k prog ffi w) heap1 env args with
                      | abort _ => simp
                      | done vs heap2 =>
                          simp [ha] at hnot
                          dsimp only
                          cases hb : bindParams params vs with
                          | none => simp
                          | some callEnv =>
                              simp [hb] at hnot
                              dsimp only
                              exact ih_fn heap2 (callEnv ++ cEnv) body hnot
                  | _ => simp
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
                  | _ => simp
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
                  | _ => simp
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
