import Residual.Kernel.Boundary
import Toolkit.Obligation

/-!
  Toolkit/SymExec.lean
  ====================
  Language-agnostic certified symbolic evaluator (`SymVal`, `symDenote`), Farkas & string-equality
  certificate checkers, unit-propagating guarded Boolean refuter (`symCheckGuardedBool`),
  `PathFrame` symbolic evaluator (`symEvalPath`/`symCheckPath`), and `SymDAGTable`.
-/

namespace Residual

/-! ## 1. Linear Integer Expressions (`LinExpr`), Symbolic Strings (`SymStr`), & Atoms (`SymAtom`) -/

/-- Canonical linear integer expression `const + Σ (id, coeff) * env id`,
    sorted strictly ascending by `Nat` variable ID with zero coefficients stripped. -/
structure LinExpr where
  const : Int
  terms : List (Nat × Int)
  deriving DecidableEq, Repr

def evalTerms (env : Nat → Int) : List (Nat × Int) → Int
  | []             => 0
  | (v, c) :: rest => c * env v + evalTerms env rest

def LinExpr.eval (env : Nat → Int) (e : LinExpr) : Int :=
  e.const + evalTerms env e.terms

def mergeTerms : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], ys => ys
  | xs, [] => xs
  | (v1, c1) :: xs, (v2, c2) :: ys =>
      if v1 < v2 then (v1, c1) :: mergeTerms xs ((v2, c2) :: ys)
      else if v2 < v1 then (v2, c2) :: mergeTerms ((v1, c1) :: xs) ys
      else if c1 + c2 == 0 then mergeTerms xs ys
      else (v1, c1 + c2) :: mergeTerms xs ys
termination_by xs ys => xs.length + ys.length

def scaleTermsAux (k : Int) : List (Nat × Int) → List (Nat × Int)
  | []             => []
  | (v, c) :: rest =>
      if k * c == 0 then scaleTermsAux k rest
      else (v, k * c) :: scaleTermsAux k rest

def scaleTerms (k : Int) (ts : List (Nat × Int)) : List (Nat × Int) :=
  if k == 0 then [] else scaleTermsAux k ts

def LinExpr.constOf (c : Int) : LinExpr := ⟨c, []⟩
def LinExpr.var (id : Nat) : LinExpr := ⟨0, [(id, 1)]⟩
def LinExpr.add (a b : LinExpr) : LinExpr := ⟨a.const + b.const, mergeTerms a.terms b.terms⟩
def LinExpr.scale (k : Int) (e : LinExpr) : LinExpr := ⟨k * e.const, scaleTerms k e.terms⟩
def LinExpr.neg (e : LinExpr) : LinExpr := e.scale (-1)
def LinExpr.sub (a b : LinExpr) : LinExpr := a.add b.neg
def LinExpr.addConst (e : LinExpr) (c : Int) : LinExpr := ⟨e.const + c, e.terms⟩

theorem evalTerms_mergeTerms (env : Nat → Int) :
    ∀ xs ys, evalTerms env (mergeTerms xs ys) = evalTerms env xs + evalTerms env ys
  | [], ys => by simp [mergeTerms, evalTerms]
  | _ :: _, [] => by simp [mergeTerms, evalTerms]
  | (v1, c1) :: xs, (v2, c2) :: ys => by
      rw [mergeTerms]
      split
      · simp only [evalTerms, evalTerms_mergeTerms env xs ((v2, c2) :: ys)]; omega
      · split
        · simp only [evalTerms, evalTerms_mergeTerms env ((v1, c1) :: xs) ys]; omega
        · have hv : v1 = v2 := by omega
          subst hv
          split
          · rename_i hz
            have hc : c1 + c2 = 0 := by simpa using hz
            have hmul : c1 * env v1 + c2 * env v1 = 0 := by rw [← Int.add_mul, hc, Int.zero_mul]
            simp only [evalTerms, evalTerms_mergeTerms env xs ys]; omega
          · simp only [evalTerms, evalTerms_mergeTerms env xs ys, Int.add_mul]; omega
termination_by xs ys => xs.length + ys.length

theorem evalTerms_scaleTermsAux (env : Nat → Int) (k : Int) :
    ∀ ts, evalTerms env (scaleTermsAux k ts) = k * evalTerms env ts
  | [] => by simp [scaleTermsAux, evalTerms]
  | (v, c) :: rest => by
      dsimp [scaleTermsAux]; split
      · rename_i hz
        have hkc : k * c = 0 := by simpa using hz
        rw [evalTerms_scaleTermsAux env k rest, evalTerms, Int.mul_add, ← Int.mul_assoc, hkc, Int.zero_mul]
        omega
      · rw [evalTerms, evalTerms_scaleTermsAux env k rest, evalTerms, Int.mul_add, Int.mul_assoc]

theorem evalTerms_scaleTerms (env : Nat → Int) (k : Int) (ts : List (Nat × Int)) :
    evalTerms env (scaleTerms k ts) = k * evalTerms env ts := by
  dsimp [scaleTerms]; split
  · rename_i hk; have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [evalTerms]
  · exact evalTerms_scaleTermsAux env k ts

theorem LinExpr.eval_constOf (env : Nat → Int) (c : Int) : (LinExpr.constOf c).eval env = c := by
  simp [LinExpr.eval, LinExpr.constOf, evalTerms]

theorem LinExpr.eval_var (env : Nat → Int) (id : Nat) : (LinExpr.var id).eval env = env id := by
  simp [LinExpr.eval, LinExpr.var, evalTerms]

theorem LinExpr.eval_add (env : Nat → Int) (a b : LinExpr) :
    (a.add b).eval env = a.eval env + b.eval env := by
  simp [LinExpr.eval, LinExpr.add, evalTerms_mergeTerms]; omega

theorem LinExpr.eval_scale (env : Nat → Int) (k : Int) (e : LinExpr) :
    (e.scale k).eval env = k * e.eval env := by
  simp [LinExpr.eval, LinExpr.scale, evalTerms_scaleTerms, Int.mul_add]

theorem LinExpr.eval_neg (env : Nat → Int) (e : LinExpr) : e.neg.eval env = -(e.eval env) := by
  simp [LinExpr.neg, LinExpr.eval_scale]

theorem LinExpr.eval_sub (env : Nat → Int) (a b : LinExpr) :
    (a.sub b).eval env = a.eval env - b.eval env := by
  simp [LinExpr.sub, LinExpr.eval_add, LinExpr.eval_neg]; omega

theorem LinExpr.eval_addConst (env : Nat → Int) (e : LinExpr) (c : Int) :
    (e.addConst c).eval env = e.eval env + c := by
  simp [LinExpr.eval, LinExpr.addConst]; omega

inductive SymStr where
  | lit (s : String)
  | var (id : Nat)
  deriving DecidableEq, Repr

def SymStr.eval (senv : Nat → String) : SymStr → String
  | .lit s  => s
  | .var id => senv id

structure SymValEnv where
  ints  : Nat → Int
  strs  : Nat → String
  bools : Nat → Bool

def SymValEnv.default : SymValEnv := ⟨fun _ => 0, fun _ => "", fun _ => false⟩

def AgreesBelow (n : Nat) (e1 e2 : SymValEnv) : Prop :=
  (∀ i, i < n → e1.ints i = e2.ints i) ∧
  (∀ i, i < n → e1.strs i = e2.strs i) ∧
  (∀ i, i < n → e1.bools i = e2.bools i)

theorem AgreesBelow.refl (n : Nat) (e : SymValEnv) : AgreesBelow n e e :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem AgreesBelow.trans {n : Nat} {e1 e2 e3 : SymValEnv}
    (h1 : AgreesBelow n e1 e2) (h2 : AgreesBelow n e2 e3) : AgreesBelow n e1 e3 :=
  ⟨fun i hi => (h1.1 i hi).trans (h2.1 i hi),
   fun i hi => (h1.2.1 i hi).trans (h2.2.1 i hi),
   fun i hi => (h1.2.2 i hi).trans (h2.2.2 i hi)⟩

theorem AgreesBelow.mono {m n : Nat} (hle : m ≤ n) {e1 e2 : SymValEnv}
    (h : AgreesBelow n e1 e2) : AgreesBelow m e1 e2 :=
  ⟨fun i hi => h.1 i (Nat.lt_of_lt_of_le hi hle),
   fun i hi => h.2.1 i (Nat.lt_of_lt_of_le hi hle),
   fun i hi => h.2.2 i (Nat.lt_of_lt_of_le hi hle)⟩

def SymValEnv.setInt (e : SymValEnv) (id : Nat) (v : Int) : SymValEnv :=
  { e with ints := fun i => if i = id then v else e.ints i }

def SymValEnv.setStr (e : SymValEnv) (id : Nat) (v : String) : SymValEnv :=
  { e with strs := fun i => if i = id then v else e.strs i }

def SymValEnv.setBool (e : SymValEnv) (id : Nat) (v : Bool) : SymValEnv :=
  { e with bools := fun i => if i = id then v else e.bools i }

theorem AgreesBelow_setInt (e : SymValEnv) (id : Nat) (v : Int) : AgreesBelow id e (e.setInt id v) :=
  ⟨fun i hi => by simp [SymValEnv.setInt, Nat.ne_of_lt hi], fun _ _ => rfl, fun _ _ => rfl⟩

theorem AgreesBelow_setStr (e : SymValEnv) (id : Nat) (v : String) : AgreesBelow id e (e.setStr id v) :=
  ⟨fun _ _ => rfl, fun i hi => by simp [SymValEnv.setStr, Nat.ne_of_lt hi], fun _ _ => rfl⟩

theorem AgreesBelow_setBool (e : SymValEnv) (id : Nat) (v : Bool) : AgreesBelow id e (e.setBool id v) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun i hi => by simp [SymValEnv.setBool, Nat.ne_of_lt hi]⟩

inductive SymAtom where
  | leZero  (e : LinExpr)
  | strEq   (x y : SymStr)
  | strNe   (x y : SymStr)
  | boolVar (id : Nat) (val : Bool)
  deriving DecidableEq, Repr

def SymAtom.holds (env : SymValEnv) : SymAtom → Prop
  | .leZero e     => e.eval env.ints ≤ 0
  | .strEq x y    => x.eval env.strs = y.eval env.strs
  | .strNe x y    => x.eval env.strs ≠ y.eval env.strs
  | .boolVar id b => env.bools id = b

def SymAtom.evalBool (env : SymValEnv) : SymAtom → Bool
  | .leZero e     => decide (e.eval env.ints ≤ 0)
  | .strEq x y    => decide (x.eval env.strs = y.eval env.strs)
  | .strNe x y    => decide (x.eval env.strs ≠ y.eval env.strs)
  | .boolVar id b => decide (env.bools id = b)

theorem SymAtom.evalBool_eq_true_iff (env : SymValEnv) (a : SymAtom) :
    a.evalBool env = true ↔ a.holds env := by
  cases a <;> simp [SymAtom.evalBool, SymAtom.holds]

def SymAtom.negate : SymAtom → SymAtom
  | .leZero e     => .leZero (e.neg.addConst 1)
  | .strEq x y    => .strNe x y
  | .strNe x y    => .strEq x y
  | .boolVar id b => .boolVar id (!b)

theorem SymAtom.evalBool_negate (env : SymValEnv) (a : SymAtom) :
    a.negate.evalBool env = !(a.evalBool env) := by
  cases a with
  | leZero e =>
    simp only [SymAtom.negate, SymAtom.evalBool, LinExpr.eval_addConst, LinExpr.eval_neg]
    by_cases h : e.eval env.ints ≤ 0 <;> simp [h] <;> omega
  | strEq x y | strNe x y =>
    simp only [SymAtom.negate, SymAtom.evalBool]
    by_cases h : x.eval env.strs = y.eval env.strs <;> simp [h]
  | boolVar id b =>
    cases hb : env.bools id <;> cases b <;> simp [SymAtom.negate, SymAtom.evalBool, hb]

/-! ## 2. Tiny Proved Farkas & Equality Certificate Checkers -/

/-- Non-negative integer linear combination certificate (`Nat` weights guarantee `w ≥ 0`). -/
structure FarkasCert where
  weights : List (Nat × Nat)
  deriving DecidableEq, Repr

def combineWeighted (hyps : List LinExpr) : List (Nat × Nat) → LinExpr
  | []               => LinExpr.constOf 0
  | (idx, w) :: rest =>
      match hyps[idx]? with
      | some e => (e.scale (w : Int)).add (combineWeighted hyps rest)
      | none   => combineWeighted hyps rest

def checkFarkas (hyps : List LinExpr) (cert : FarkasCert) : Bool :=
  let acc := combineWeighted hyps cert.weights
  acc.terms.isEmpty && decide (acc.const > 0)

private theorem combineWeighted_le_zero (hyps : List LinExpr) (ienv : Nat → Int)
    (hAll : ∀ e ∈ hyps, e.eval ienv ≤ 0) :
    ∀ ws, (combineWeighted hyps ws).eval ienv ≤ 0
  | [] => by simp [combineWeighted, LinExpr.eval_constOf]
  | (idx, w) :: rest => by
      dsimp [combineWeighted]
      cases hget : hyps[idx]? with
      | none => exact combineWeighted_le_zero hyps ienv hAll rest
      | some e =>
        have hmul : (w : Int) * e.eval ienv ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg w) (hAll e (List.mem_of_getElem? hget))
        have hrest := combineWeighted_le_zero hyps ienv hAll rest
        rw [LinExpr.eval_add, LinExpr.eval_scale]; omega

theorem checkFarkas_sound (hyps : List LinExpr) (cert : FarkasCert)
    (h : checkFarkas hyps cert = true) :
    ∀ ienv, (∀ e ∈ hyps, e.eval ienv ≤ 0) → False := by
  intro ienv hAll
  dsimp [checkFarkas] at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  have hle := combineWeighted_le_zero hyps ienv hAll cert.weights
  have heval : (combineWeighted hyps cert.weights).eval ienv = (combineWeighted hyps cert.weights).const := by
    simp [LinExpr.eval, h.1, evalTerms]
  omega

/-- Equality chain certificate: steps `(hypIdx, reversed?)` over `.strEq` hypotheses. -/
abbrev EqChain := List (Nat × Bool)

def checkEqChain (hyps : List SymAtom) : SymStr → EqChain → Option SymStr
  | cur, [] => some cur
  | cur, (idx, rev) :: rest =>
      match hyps[idx]? with
      | some (.strEq a b) =>
          if !rev then if a == cur then checkEqChain hyps b rest else none
          else if b == cur then checkEqChain hyps a rest else none
      | _ => none

theorem checkEqChain_sound (hyps : List SymAtom) (env : SymValEnv)
    (hAll : ∀ a ∈ hyps, a.holds env) :
    ∀ (start target : SymStr) (chain : EqChain),
      checkEqChain hyps start chain = some target →
      start.eval env.strs = target.eval env.strs
  | _, _, [], h => by cases h; rfl
  | cur, target, (idx, rev) :: rest, h => by
      dsimp [checkEqChain] at h
      cases hget : hyps[idx]? with
      | none => rw [hget] at h; cases h
      | some atom =>
        rw [hget] at h
        cases atom with
        | strEq a b =>
          have hab : a.eval env.strs = b.eval env.strs := hAll _ (List.mem_of_getElem? hget)
          cases rev <;> dsimp at h
          · split at h
            · rename_i heq; have hca := eq_of_beq heq; subst hca
              exact hab.trans (checkEqChain_sound hyps env hAll b target rest h)
            · cases h
          · split at h
            · rename_i heq; have hcb := eq_of_beq heq; subst hcb
              exact hab.symm.trans (checkEqChain_sound hyps env hAll a target rest h)
            · cases h
        | _ => cases h

inductive BranchCert where
  | farkas       (cert : FarkasCert)
  | strLitChain  (s1 s2 : String) (chain : EqChain)
  | strNeChain   (neIdx : Nat) (chain : EqChain)
  | boolConflict (trueIdx falseIdx : Nat)
  deriving DecidableEq, Repr

abbrev EqContradictionCert := BranchCert

def extractLeZero : List SymAtom → List LinExpr
  | []                => []
  | .leZero e :: rest => e :: extractLeZero rest
  | _ :: rest         => extractLeZero rest

private theorem mem_extractLeZero :
    ∀ {hyps : List SymAtom} {e : LinExpr}, e ∈ extractLeZero hyps → SymAtom.leZero e ∈ hyps
  | [], _, h => nomatch h
  | .leZero _ :: _, _, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_extractLeZero h')
  | .strEq _ _ :: _, _, h | .strNe _ _ :: _, _, h | .boolVar _ _ :: _, _, h =>
      List.mem_cons_of_mem _ (mem_extractLeZero h)

def checkAtomContradiction (hyps : List SymAtom) : BranchCert → Bool
  | .farkas cert            => checkFarkas (extractLeZero hyps) cert
  | .strLitChain s1 s2 ch   => decide (s1 ≠ s2) && (checkEqChain hyps (.lit s1) ch == some (.lit s2))
  | .strNeChain neIdx ch    =>
      match hyps[neIdx]? with
      | some (.strNe x y) => checkEqChain hyps x ch == some y
      | _                 => false
  | .boolConflict i j       =>
      match hyps[i]?, hyps[j]? with
      | some (.boolVar id1 true), some (.boolVar id2 false) => id1 == id2
      | _, _ => false

theorem checkAtomContradiction_sound (hyps : List SymAtom) (cert : BranchCert)
    (h : checkAtomContradiction hyps cert = true) :
    ∀ env, (∀ a ∈ hyps, a.holds env) → False := by
  intro env hAll
  cases cert with
  | farkas fc =>
    exact checkFarkas_sound (extractLeZero hyps) fc h env.ints
      (fun e he => hAll (.leZero e) (mem_extractLeZero he))
  | strLitChain s1 s2 ch =>
    simp only [checkAtomContradiction, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h.1 (checkEqChain_sound hyps env hAll (.lit s1) (.lit s2) ch h.2)
  | strNeChain neIdx ch =>
    dsimp [checkAtomContradiction] at h
    cases hget : hyps[neIdx]? with
    | none => rw [hget] at h; cases h
    | some atom =>
      rw [hget] at h; cases atom with
      | strNe x y =>
        exact hAll _ (List.mem_of_getElem? hget) (checkEqChain_sound hyps env hAll x y ch (eq_of_beq h))
      | _ => cases h
  | boolConflict i j =>
    dsimp [checkAtomContradiction] at h
    cases h1 : hyps[i]? with
    | none => rw [h1] at h; cases h
    | some a1 =>
      rw [h1] at h; cases a1 with
      | boolVar id1 b1 =>
        cases b1; · cases h
        cases h2 : hyps[j]? with
        | none => rw [h2] at h; cases h
        | some a2 =>
          rw [h2] at h; cases a2 with
          | boolVar id2 b2 =>
            cases b2
            · have hid := eq_of_beq h; subst hid
              have ht : env.bools id1 = true := hAll _ (List.mem_of_getElem? h1)
              have hf : env.bools id1 = false := hAll _ (List.mem_of_getElem? h2)
              rw [ht] at hf; cases hf
            · cases h
          | _ => cases h
      | _ => cases h

/-! ## 3. Untrusted Bounded Proposer (`findBranchCert`) & Certified Wrapper (`checkAtomsUnsat`) -/

private structure FMClause where
  expr    : LinExpr
  weights : List (Nat × Nat)

private def mergeWeights : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | xs, [] => xs
  | (i1, w1) :: xs, (i2, w2) :: ys =>
      if i1 < i2 then (i1, w1) :: mergeWeights xs ((i2, w2) :: ys)
      else if i2 < i1 then (i2, w2) :: mergeWeights ((i1, w1) :: xs) ys
      else (i1, w1 + w2) :: mergeWeights xs ys
termination_by xs ys => xs.length + ys.length

private def scaleWeights (k : Nat) (ws : List (Nat × Nat)) : List (Nat × Nat) :=
  if k == 0 then [] else ws.map fun (i, w) => (i, k * w)

private def weightsGcd : List (Nat × Nat) → Nat
  | []             => 0
  | (_, w) :: rest => Nat.gcd w (weightsGcd rest)

private def reduceFMClause (c : FMClause) : FMClause :=
  let g := weightsGcd c.weights
  if g > 1 then
    let gi : Int := g
    if c.expr.const % gi == 0 && c.expr.terms.all (fun p => p.2 % gi == 0) then
      { expr := ⟨c.expr.const / gi, c.expr.terms.map fun (v, a) => (v, a / gi)⟩
        weights := c.weights.map fun (i, w) => (i, w / g) }
    else c
  else c

private def combineFMClauses (c1 c2 : FMClause) (k1 k2 : Nat) : FMClause :=
  reduceFMClause {
    expr    := (c1.expr.scale (k1 : Int)).add (c2.expr.scale (k2 : Int))
    weights := mergeWeights (scaleWeights k1 c1.weights) (scaleWeights k2 c2.weights)
  }

private def coeffOf (e : LinExpr) (v : Nat) : Int :=
  match e.terms.find? (fun p => p.1 == v) with | some (_, c) => c | none => 0

private def dedupFMClauses (cs : List FMClause) (cap : Nat) : List FMClause :=
  let merged := cs.foldl (fun (acc : List FMClause) c =>
    if c.expr.terms.isEmpty && c.expr.const ≤ 0 then acc
    else match acc.findIdx? (fun x => x.expr.terms == c.expr.terms) with
      | none => c :: acc
      | some idx => match acc[idx]? with
        | some old => if c.expr.const > old.expr.const then acc.set idx c else acc
        | none     => c :: acc) []
  merged.reverse.take cap

private def findDirectContra (cs : List FMClause) : Option FarkasCert :=
  (cs.find? fun c => c.expr.terms.isEmpty && decide (c.expr.const > 0)).map (fun c => ⟨c.weights⟩)

private def findOppositePair : List FMClause → Option (FMClause × FMClause)
  | []        => none
  | c :: rest =>
      let nt := scaleTerms (-1) c.expr.terms
      match rest.find? (fun d => d.expr.terms == nt && decide (c.expr.const + d.expr.const ≥ 0)) with
      | some d => some (c, d)
      | none   => findOppositePair rest

private def pickEqVar (e : LinExpr) : Option (Nat × Int) :=
  e.terms.foldl (fun best (v, a) =>
    if a == 0 then best
    else match best with
      | none => some (v, a)
      | some (_, ba) => if a.natAbs < ba.natAbs then some (v, a) else best) none

private def elimEqStep (cs : List FMClause) (eqPos eqNeg : FMClause) (v aNat : Nat) : List FMClause :=
  cs.filterMap fun c =>
    if c.expr == eqPos.expr || c.expr == eqNeg.expr then none
    else
      let d := coeffOf c.expr v
      if d == 0 then some c
      else
        let dNat := d.natAbs; let g := Nat.gcd aNat dNat
        some (combineFMClauses c (if d > 0 then eqNeg else eqPos) (aNat / g) (dNat / g))

private def pickFMVar (cs : List FMClause) : Option Nat :=
  let vars := cs.foldl (fun acc c =>
    c.expr.terms.foldl (fun a (v, _) => if v ∈ a then a else v :: a) acc) []
  let score (v : Nat) : Nat :=
    (cs.foldl (fun n c => if coeffOf c.expr v > 0 then n + 1 else n) 0) *
    (cs.foldl (fun n c => if coeffOf c.expr v < 0 then n + 1 else n) 0)
  (vars.foldl (fun (best : Option (Nat × Nat)) v =>
    let s := score v
    match best with | none => some (v, s) | some (_, bs) => if s < bs then some (v, s) else best)
    none).map Prod.fst

private def combinePosNeg (pos neg : List FMClause) (v budget : Nat) :
    Sum FarkasCert (List FMClause) :=
  let rec goPos : List FMClause → List FMClause → Nat → Sum FarkasCert (List FMClause)
    | [], acc, _ | _, acc, 0 => .inr acc
    | cp :: ps, acc, rem =>
      let aNat := (coeffOf cp.expr v).natAbs
      let rec goNeg : List FMClause → List FMClause → Nat → Sum FarkasCert (List FMClause × Nat)
        | [], acc2, r => .inr (acc2, r)
        | _, acc2, 0  => .inr (acc2, 0)
        | cn :: ns, acc2, r =>
          let bNat := (coeffOf cn.expr v).natAbs; let g := Nat.gcd aNat bNat
          let comb := combineFMClauses cp cn (bNat / g) (aNat / g)
          if comb.expr.terms.isEmpty then
            if comb.expr.const > 0 then .inl ⟨comb.weights⟩ else goNeg ns acc2 r
          else goNeg ns (comb :: acc2) (r - 1)
      match goNeg neg acc rem with
      | .inl cert => .inl cert
      | .inr (acc', rem') => goPos ps acc' rem'
  goPos pos [] budget

private def fmLoop (maxClauses : Nat) : Nat → List FMClause → Option FarkasCert
  | 0, cs => findDirectContra cs
  | fuel + 1, cs =>
      match findDirectContra cs with
      | some cert => some cert
      | none =>
        match findOppositePair cs with
        | some (c1, c2) =>
          let sum := combineFMClauses c1 c2 1 1
          if sum.expr.terms.isEmpty && sum.expr.const > 0 then some ⟨sum.weights⟩
          else match pickEqVar c1.expr with
            | none => none
            | some (v, a) =>
              let (eqPos, eqNeg) := if a > 0 then (c1, c2) else (c2, c1)
              fmLoop maxClauses fuel (dedupFMClauses (elimEqStep cs eqPos eqNeg v a.natAbs) maxClauses)
        | none =>
          match pickFMVar cs with
          | none => none
          | some v =>
            let pos  := cs.filter fun c => decide (coeffOf c.expr v > 0)
            let neg  := cs.filter fun c => decide (coeffOf c.expr v < 0)
            let zero := cs.filter fun c => coeffOf c.expr v == 0
            match combinePosNeg pos neg v maxClauses with
            | .inl cert  => some cert
            | .inr newly => fmLoop maxClauses fuel (dedupFMClauses (zero ++ newly) maxClauses)

private def initFMClauses : List LinExpr → Nat → List FMClause
  | [], _        => []
  | e :: rest, i => { expr := e, weights := [(i, 1)] } :: initFMClauses rest (i + 1)

def findFarkasCert (leHyps : List LinExpr) (maxClauses : Nat := 96) (maxElimVars : Nat := 16) :
    Option FarkasCert :=
  let init := initFMClauses leHyps 0
  match findDirectContra init with
  | some cert => some cert
  | none      => fmLoop maxClauses maxElimVars (dedupFMClauses init maxClauses)

private def findBoolConflictCert (hyps : List SymAtom) : Option BranchCert :=
  let rec go : List SymAtom → Nat → List (Nat × Nat) → List (Nat × Nat) → Option BranchCert
    | [], _, _, _ => none
    | .boolVar id true :: rest, idx, ts, fs =>
      match fs.find? (fun p => p.1 == id) with
      | some (_, j) => some (.boolConflict idx j)
      | none        => go rest (idx + 1) ((id, idx) :: ts) fs
    | .boolVar id false :: rest, idx, ts, fs =>
      match ts.find? (fun p => p.1 == id) with
      | some (_, i) => some (.boolConflict i idx)
      | none        => go rest (idx + 1) ts ((id, idx) :: fs)
    | _ :: rest, idx, ts, fs => go rest (idx + 1) ts fs
  go hyps 0 [] []

private def strBfs (eqs : List (Nat × SymStr × SymStr)) (goal : SymStr → Bool) :
    Nat → List SymStr → List (SymStr × EqChain) → Option (SymStr × EqChain)
  | 0, _, _ | _, _, [] => none
  | fuel + 1, vis, front =>
      match front.find? (fun p => goal p.1) with
      | some (t, rch) => some (t, rch.reverse)
      | none =>
        let (vis', nf) := front.foldl (fun (vAcc, fAcc) (u, ch) =>
          eqs.foldl (fun (vA, fA) (idx, a, b) =>
            let (vA, fA) := if a == u && !(b ∈ vA) then (b :: vA, (b, (idx, false) :: ch) :: fA) else (vA, fA)
            if b == u && !(a ∈ vA) then (a :: vA, (a, (idx, true) :: ch) :: fA) else (vA, fA))
            (vAcc, fAcc)) (vis, [])
        strBfs eqs goal fuel vis' nf

private def findStrConflictCert (hyps : List SymAtom) : Option BranchCert :=
  let (eqs, nes) := (hyps.zipIdx).foldr (fun (a, idx) (es, ns) =>
    match a with
    | .strEq x y => ((idx, x, y) :: es, ns)
    | .strNe x y => (es, (idx, x, y) :: ns)
    | _          => (es, ns)) ([], [])
  let fuel := eqs.length + 2
  match nes.findSome? fun (neIdx, x, y) =>
    if x == y then some (.strNeChain neIdx [])
    else (strBfs eqs (· == y) fuel [x] [(x, [])]).map fun (_, ch) => .strNeChain neIdx ch with
  | some cert => some cert
  | none =>
    let lits := eqs.foldl (fun acc (_, a, b) =>
      let acc := match a with | .lit s => if s ∈ acc then acc else s :: acc | .var _ => acc
      match b with | .lit s => if s ∈ acc then acc else s :: acc | .var _ => acc) []
    lits.findSome? fun s1 =>
      match strBfs eqs (fun u => match u with | .lit s2 => s2 != s1 | .var _ => false)
          fuel [.lit s1] [(.lit s1, [])] with
      | some (.lit s2, ch) => some (.strLitChain s1 s2 ch)
      | _ => none

def findBranchCert (hyps : List SymAtom) : Option BranchCert :=
  match findBoolConflictCert hyps with
  | some c => some c
  | none   => match findStrConflictCert hyps with
    | some c => some c
    | none   => (findFarkasCert (extractLeZero hyps)).map BranchCert.farkas

def checkAtomsUnsat (hyps : List SymAtom) : Bool :=
  match findBranchCert hyps with
  | some cert => checkAtomContradiction hyps cert
  | none      => false

theorem checkAtomsUnsat_sound (hyps : List SymAtom) (h : checkAtomsUnsat hyps = true) :
    ∀ env, (∀ a ∈ hyps, a.holds env) → False := by
  dsimp [checkAtomsUnsat] at h
  cases hf : findBranchCert hyps with
  | none => rw [hf] at h; cases h
  | some cert => rw [hf] at h; exact checkAtomContradiction_sound hyps cert h

/-! ## 4. Symbolic Booleans (`SymBool`), Sums (`SymSum`), Trees (`SymTree`), & Stability -/

inductive SymBool where
  | const (b : Bool)
  | atom  (a : SymAtom)
  | not   (b : SymBool)
  | and   (a b : SymBool)
  | or    (a b : SymBool)
  | ite   (c t e : SymBool)
  deriving DecidableEq, Repr

def SymBool.eval (env : SymValEnv) : SymBool → Bool
  | .const b   => b
  | .atom a    => a.evalBool env
  | .not b     => !(b.eval env)
  | .and a b   => a.eval env && b.eval env
  | .or a b    => a.eval env || b.eval env
  | .ite c t e => if c.eval env then t.eval env else e.eval env

def SymBool.size : SymBool → Nat
  | .const _   => 1
  | .atom _    => 1
  | .not b     => b.size + 1
  | .and a b   => a.size + b.size + 1
  | .or a b    => a.size + b.size + 1
  | .ite c t e => c.size + t.size + e.size + 2

def SymBool.mkNot : SymBool → SymBool
  | .const b => .const (!b)
  | .not b   => b
  | .atom a  => .atom a.negate
  | b        => .not b

def SymBool.mkAnd (a b : SymBool) : SymBool :=
  match a, b with
  | .const true,  b            => b
  | a,            .const true  => a
  | .const false, _            => .const false
  | _,            .const false => .const false
  | a,            b            => if a == b then a else .and a b

def SymBool.mkOr (a b : SymBool) : SymBool :=
  match a, b with
  | .const false, b           => b
  | a,            .const false => a
  | .const true,  _           => .const true
  | _,            .const true => .const true
  | a,            b           => if a == b then a else .or a b

def SymBool.mkIte (c t e : SymBool) : SymBool :=
  match c with
  | .const true  => t
  | .const false => e
  | _ => match t, e with
    | .const true,  .const false => c
    | .const false, .const true  => SymBool.mkNot c
    | .const true,  e            => SymBool.mkOr c e
    | t,            .const false => SymBool.mkAnd c t
    | .const false, e            => SymBool.mkAnd (SymBool.mkNot c) e
    | t,            .const true  => SymBool.mkOr (SymBool.mkNot c) t
    | t,            e            => if t == e then t else .ite c t e

theorem SymBool.eval_mkNot (env : SymValEnv) (b : SymBool) :
    (SymBool.mkNot b).eval env = !(b.eval env) := by
  cases b <;> simp [SymBool.mkNot, SymBool.eval, SymAtom.evalBool_negate]

private theorem eval_mkAnd_fallback (env : SymValEnv) (a b : SymBool) :
    (if a == b then a else .and a b).eval env = (a.eval env && b.eval env) := by
  split
  · rename_i h; have := eq_of_beq h; subst this; simp
  · rfl

private theorem eval_mkOr_fallback (env : SymValEnv) (a b : SymBool) :
    (if a == b then a else .or a b).eval env = (a.eval env || b.eval env) := by
  split
  · rename_i h; have := eq_of_beq h; subst this; simp
  · rfl

theorem SymBool.eval_mkAnd (env : SymValEnv) (a b : SymBool) :
    (SymBool.mkAnd a b).eval env = (a.eval env && b.eval env) := by
  cases a with
  | const va => cases va <;> cases b <;> (try cases ‹Bool›) <;> simp [SymBool.mkAnd, SymBool.eval]
  | _ => cases b with
    | const vb => cases vb <;> simp [SymBool.mkAnd, SymBool.eval]
    | _ => exact eval_mkAnd_fallback env _ _

theorem SymBool.eval_mkOr (env : SymValEnv) (a b : SymBool) :
    (SymBool.mkOr a b).eval env = (a.eval env || b.eval env) := by
  cases a with
  | const va => cases va <;> cases b <;> (try cases ‹Bool›) <;> simp [SymBool.mkOr, SymBool.eval]
  | _ => cases b with
    | const vb => cases vb <;> simp [SymBool.mkOr, SymBool.eval]
    | _ => exact eval_mkOr_fallback env _ _

private theorem eval_mkIte_body (env : SymValEnv) (c t e : SymBool) :
    (match t, e with
      | .const true,  .const false => c
      | .const false, .const true  => SymBool.mkNot c
      | .const true,  e            => SymBool.mkOr c e
      | t,            .const false => SymBool.mkAnd c t
      | .const false, e            => SymBool.mkAnd (SymBool.mkNot c) e
      | t,            .const true  => SymBool.mkOr (SymBool.mkNot c) t
      | t,            e            => if t == e then t else .ite c t e).eval env =
    (if c.eval env then t.eval env else e.eval env) := by
  cases t with
  | const bt =>
    cases bt <;> cases e with
    | const be => cases be <;> cases h : c.eval env <;> simp [SymBool.eval_mkNot, SymBool.eval_mkAnd, SymBool.eval_mkOr, SymBool.eval, h]
    | _ => cases h : c.eval env <;> simp [SymBool.eval_mkNot, SymBool.eval_mkAnd, SymBool.eval_mkOr, SymBool.eval, h]
  | _ =>
    cases e with
    | const be => cases be <;> cases h : c.eval env <;> simp [SymBool.eval_mkNot, SymBool.eval_mkAnd, SymBool.eval_mkOr, SymBool.eval, h]
    | _ =>
      dsimp only; split
      · rename_i h; rw [eq_of_beq h]; cases c.eval env <;> rfl
      · rfl

theorem SymBool.eval_mkIte (env : SymValEnv) (c t e : SymBool) :
    (SymBool.mkIte c t e).eval env = (if c.eval env then t.eval env else e.eval env) := by
  cases c with
  | const bc => cases bc <;> simp [SymBool.mkIte, SymBool.eval]
  | _ => exact eval_mkIte_body env _ t e

def eqLin (a b : LinExpr) : SymBool :=
  let d := a.sub b
  if d.terms.isEmpty then .const (d.const == 0)
  else SymBool.mkAnd (.atom (.leZero d)) (.atom (.leZero (b.sub a)))

def ltLin (a b : LinExpr) : SymBool :=
  let d := (a.sub b).addConst 1
  if d.terms.isEmpty then .const (decide (d.const ≤ 0))
  else .atom (.leZero d)

theorem eval_eqLin (env : SymValEnv) (a b : LinExpr) :
    (eqLin a b).eval env = decide (a.eval env.ints = b.eval env.ints) := by
  dsimp [eqLin]; split
  · rename_i he
    have ht := List.isEmpty_iff.mp he
    have hd : (a.sub b).const = a.eval env.ints - b.eval env.ints := by
      have h1 := LinExpr.eval_sub env.ints a b; simp [LinExpr.eval, ht, evalTerms] at h1; exact h1
    simp only [SymBool.eval, hd]; by_cases h : a.eval env.ints = b.eval env.ints <;> simp [h] <;> omega
  · simp only [SymBool.eval_mkAnd, SymBool.eval, SymAtom.evalBool, LinExpr.eval_sub]
    by_cases h : a.eval env.ints = b.eval env.ints <;> simp [h] <;> omega

theorem eval_ltLin (env : SymValEnv) (a b : LinExpr) :
    (ltLin a b).eval env = decide (a.eval env.ints < b.eval env.ints) := by
  dsimp [ltLin]; split
  · rename_i he
    have ht := List.isEmpty_iff.mp he
    have hd : ((a.sub b).addConst 1).const = a.eval env.ints - b.eval env.ints + 1 := by
      have h1 := LinExpr.eval_addConst env.ints (a.sub b) 1
      rw [LinExpr.eval_sub] at h1; simp [LinExpr.eval, ht, evalTerms] at h1; exact h1
    simp only [SymBool.eval, hd]; by_cases h : a.eval env.ints < b.eval env.ints <;> simp [h] <;> omega
  · simp only [SymBool.eval, SymAtom.evalBool, LinExpr.eval_addConst, LinExpr.eval_sub]
    by_cases h : a.eval env.ints < b.eval env.ints <;> simp [h] <;> omega

/-- Kripke stability of a symbolic boolean guard: `g` holds under every extension agreeing below `n`. -/
def StableTrue (n : Nat) (env : SymValEnv) (g : SymBool) : Prop :=
  ∀ env', AgreesBelow n env env' → g.eval env' = true

theorem StableTrue.mono {n1 n2 : Nat} {e1 e2 : SymValEnv} {g : SymBool}
    (hle : n1 ≤ n2) (hAg : AgreesBelow n1 e1 e2) (h : StableTrue n1 e1 g) :
    StableTrue n2 e2 g :=
  fun e3 hAg2 => h e3 (hAg.trans (hAg2.mono hle))

theorem StableTrue.eval {n : Nat} {env : SymValEnv} {g : SymBool} (h : StableTrue n env g) :
    g.eval env = true :=
  h env (AgreesBelow.refl n env)

inductive SymSum (A B : Type) where
  | inl    (a : A)
  | inr    (b : B)
  | branch (c : SymBool) (t e : SymSum A B)

def SymSum.mkBranch {A B : Type} (c : SymBool) (t e : SymSum A B) : SymSum A B :=
  match c with | .const true => t | .const false => e | _ => .branch c t e

def SymSum.eval {A B α β : Type} (env : SymValEnv) (evA : A → α) (evB : B → β) :
    SymSum A B → Sum α β
  | .inl a        => .inl (evA a)
  | .inr b        => .inr (evB b)
  | .branch c t e => if c.eval env then t.eval env evA evB else e.eval env evA evB

inductive SymTree (A : Type) where
  | leaf   (a : A)
  | branch (c : SymBool) (t e : SymTree A)

def SymTree.map {A B : Type} (f : A → B) : SymTree A → SymTree B
  | .leaf a       => .leaf (f a)
  | .branch c t e => .branch c (t.map f) (e.map f)

/-! ## 5. Language-Agnostic `SymPrimSig` & Policy-Erased `SymVal` -/

/-- Symbolic interpretation of a language's `PrimSig`. Soundness laws are stated via Kripke
    `AgreesBelow` stability so fresh variable allocation never invalidates earlier values. -/
structure SymPrimSig (sig : PrimSig) where
  SymBase       : sig.Base → Type
  evalSymBase   : SymValEnv → ∀ {b : sig.Base}, SymBase b → sig.Sem b
  freshBase     : ∀ (b : sig.Base), Nat → Option (SymBase b × Nat)
  freshBase_spec : ∀ (b : sig.Base) (n : Nat) (sv : SymBase b) (n' : Nat),
    freshBase b n = some (sv, n') →
    n ≤ n' ∧ ∀ (v : sig.Sem b) (env : SymValEnv),
      ∃ env', AgreesBelow n env env' ∧
        ∀ env'', AgreesBelow n' env' env'' → evalSymBase env'' sv = v
  mergeBase     : ∀ {b : sig.Base}, SymBool → SymBase b → SymBase b → Nat →
    SymBase b × List SymBool × Nat
  mergeBase_spec : ∀ {b : sig.Base} (c : SymBool) (t e : SymBase b) (n : Nat)
    (env : SymValEnv) (v : sig.Sem b),
    let (res, cs, n') := mergeBase c t e n
    ((∀ env', AgreesBelow n env env' → c.eval env' = true ∧ evalSymBase env' t = v) →
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        ∀ env'', AgreesBelow n' env' env'' → evalSymBase env'' res = v) ∧
    ((∀ env', AgreesBelow n env env' → c.eval env' = false ∧ evalSymBase env' e = v) →
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        ∀ env'', AgreesBelow n' env' env'' → evalSymBase env'' res = v)
  symLit        : ∀ {b : sig.Base}, sig.Lit b → SymBase b
  symLit_spec   : ∀ {b : sig.Base} (c : sig.Lit b) (env : SymValEnv),
    evalSymBase env (symLit c) = sig.evalLit c
  symOp1        : ∀ {a b : sig.Base}, sig.Op1 a b → SymBase a → Nat →
    SymBase b × List SymBool × Nat
  symOp1_spec   : ∀ {a b : sig.Base} (op : sig.Op1 a b) (sa : SymBase a) (va : sig.Sem a)
    (n : Nat) (env : SymValEnv),
    (∀ env', AgreesBelow n env env' → evalSymBase env' sa = va) →
    let (sb, cs, n') := symOp1 op sa n
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
      ∀ env'', AgreesBelow n' env' env'' → evalSymBase env'' sb = sig.evalOp1 op va
  symOp2        : ∀ {a b c : sig.Base}, sig.Op2 a b c → SymBase a → SymBase b → Nat →
    SymBase c × List SymBool × Nat
  symOp2_spec   : ∀ {a b c : sig.Base} (op : sig.Op2 a b c) (sa : SymBase a) (sb : SymBase b)
    (va : sig.Sem a) (vb : sig.Sem b) (n : Nat) (env : SymValEnv),
    (∀ env', AgreesBelow n env env' → evalSymBase env' sa = va) →
    (∀ env', AgreesBelow n env env' → evalSymBase env' sb = vb) →
    let (sc, cs, n') := symOp2 op sa sb n
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
      ∀ env'', AgreesBelow n' env' env'' → evalSymBase env'' sc = sig.evalOp2 op va vb
  symPred1      : ∀ {a : sig.Base}, sig.Pred1 a → SymBase a → Nat →
    SymBool × List SymBool × Nat
  symPred1_spec : ∀ {a : sig.Base} (op : sig.Pred1 a) (sa : SymBase a) (va : sig.Sem a)
    (n : Nat) (env : SymValEnv),
    (∀ env', AgreesBelow n env env' → evalSymBase env' sa = va) →
    let (sb, cs, n') := symPred1 op sa n
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
      ∀ env'', AgreesBelow n' env' env'' → sb.eval env'' = sig.evalPred1 op va
  symPred2      : ∀ {a b : sig.Base}, sig.Pred2 a b → SymBase a → SymBase b → Nat →
    SymBool × List SymBool × Nat
  symPred2_spec : ∀ {a b : sig.Base} (op : sig.Pred2 a b) (sa : SymBase a) (sb : SymBase b)
    (va : sig.Sem a) (vb : sig.Sem b) (n : Nat) (env : SymValEnv),
    (∀ env', AgreesBelow n env env' → evalSymBase env' sa = va) →
    (∀ env', AgreesBelow n env env' → evalSymBase env' sb = vb) →
    let (sc, cs, n') := symPred2 op sa sb n
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
      ∀ env'', AgreesBelow n' env' env'' → sc.eval env'' = sig.evalPred2 op va vb

/-- Exact conditional merger for `LinExpr` (reusable in both `.int` and base types). -/
def mergeLinExpr (c : SymBool) (t e : LinExpr) (n : Nat) : LinExpr × List SymBool × Nat :=
  if t == e then (t, [], n)
  else
    let res := LinExpr.var n
    (res, [SymBool.mkIte c (eqLin res t) (eqLin res e)], n + 1)

theorem mergeLinExpr_spec (c : SymBool) (t e : LinExpr) (n : Nat) (env : SymValEnv) (v : Int) :
    let (res, cs, n') := mergeLinExpr c t e n
    ((∀ env', AgreesBelow n env env' → c.eval env' = true ∧ t.eval env'.ints = v) →
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        ∀ env'', AgreesBelow n' env' env'' → res.eval env''.ints = v) ∧
    ((∀ env', AgreesBelow n env env' → c.eval env' = false ∧ e.eval env'.ints = v) →
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        ∀ env'', AgreesBelow n' env' env'' → res.eval env''.ints = v) := by
  dsimp [mergeLinExpr]; split
  · rename_i hte; have := eq_of_beq hte; subst this; dsimp only
    exact ⟨fun ht => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e' hA => (ht e' hA).2⟩,
           fun he => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e' hA => (he e' hA).2⟩⟩
  · dsimp only; constructor
    · intro ht
      refine ⟨Nat.le_succ n, env.setInt n v, AgreesBelow_setInt env n v, ?_, fun env'' hA => ?_⟩
      · intro g hg; have := List.mem_singleton.mp hg; subst this
        intro env'' hA
        have hAg := (AgreesBelow_setInt env n v).trans (hA.mono (Nat.le_succ n))
        have hn : env''.ints n = v := (hA.1 n (Nat.lt_succ_self n)).symm.trans (by simp [SymValEnv.setInt])
        simp [SymBool.eval_mkIte, (ht env'' hAg).1, eval_eqLin, LinExpr.eval_var, hn, (ht env'' hAg).2]
      · rw [LinExpr.eval_var, ← hA.1 n (Nat.lt_succ_self n)]; simp [SymValEnv.setInt]
    · intro he
      refine ⟨Nat.le_succ n, env.setInt n v, AgreesBelow_setInt env n v, ?_, fun env'' hA => ?_⟩
      · intro g hg; have := List.mem_singleton.mp hg; subst this
        intro env'' hA
        have hAg := (AgreesBelow_setInt env n v).trans (hA.mono (Nat.le_succ n))
        have hn : env''.ints n = v := (hA.1 n (Nat.lt_succ_self n)).symm.trans (by simp [SymValEnv.setInt])
        simp [SymBool.eval_mkIte, (he env'' hAg).1, eval_eqLin, LinExpr.eval_var, hn, (he env'' hAg).2]
      · rw [LinExpr.eval_var, ← hA.1 n (Nat.lt_succ_self n)]; simp [SymValEnv.setInt]

/-- Exact conditional merger for `SymStr` (reusable in downstream `SymPrimSig` instances). -/
def mergeSymStr (c : SymBool) (t e : SymStr) (n : Nat) : SymStr × List SymBool × Nat :=
  if t == e then (t, [], n)
  else
    let res := SymStr.var n
    (res, [SymBool.mkIte c (.atom (.strEq res t)) (.atom (.strEq res e))], n + 1)

theorem mergeSymStr_spec (c : SymBool) (t e : SymStr) (n : Nat) (env : SymValEnv) (v : String) :
    let (res, cs, n') := mergeSymStr c t e n
    ((∀ env', AgreesBelow n env env' → c.eval env' = true ∧ t.eval env'.strs = v) →
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        ∀ env'', AgreesBelow n' env' env'' → res.eval env''.strs = v) ∧
    ((∀ env', AgreesBelow n env env' → c.eval env' = false ∧ e.eval env'.strs = v) →
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        ∀ env'', AgreesBelow n' env' env'' → res.eval env''.strs = v) := by
  dsimp [mergeSymStr]; split
  · rename_i hte; have := eq_of_beq hte; subst this; dsimp only
    exact ⟨fun ht => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e' hA => (ht e' hA).2⟩,
           fun he => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e' hA => (he e' hA).2⟩⟩
  · dsimp only; constructor
    · intro ht
      refine ⟨Nat.le_succ n, env.setStr n v, AgreesBelow_setStr env n v, ?_, fun env'' hA => ?_⟩
      · intro g hg; have := List.mem_singleton.mp hg; subst this
        intro env'' hA
        have hAg := (AgreesBelow_setStr env n v).trans (hA.mono (Nat.le_succ n))
        have hn : (SymStr.var n).eval env''.strs = v :=
          (hA.2.1 n (Nat.lt_succ_self n)).symm.trans (by simp [SymValEnv.setStr])
        simp only [SymBool.eval_mkIte, (ht env'' hAg).1, ↓reduceIte, SymBool.eval, SymAtom.evalBool,
          hn, (ht env'' hAg).2, decide_true]
      · rw [SymStr.eval, ← hA.2.1 n (Nat.lt_succ_self n)]; simp [SymValEnv.setStr]
    · intro he
      refine ⟨Nat.le_succ n, env.setStr n v, AgreesBelow_setStr env n v, ?_, fun env'' hA => ?_⟩
      · intro g hg; have := List.mem_singleton.mp hg; subst this
        intro env'' hA
        have hAg := (AgreesBelow_setStr env n v).trans (hA.mono (Nat.le_succ n))
        have hn : (SymStr.var n).eval env''.strs = v :=
          (hA.2.1 n (Nat.lt_succ_self n)).symm.trans (by simp [SymValEnv.setStr])
        simp only [SymBool.eval_mkIte, (he env'' hAg).1, Bool.false_eq_true, ↓reduceIte, SymBool.eval,
          SymAtom.evalBool, hn, (he env'' hAg).2, decide_true]
      · rw [SymStr.eval, ← hA.2.1 n (Nat.lt_succ_self n)]; simp [SymValEnv.setStr]

def SymPrimSig.empty : SymPrimSig PrimSig.empty where
  SymBase := fun b => Empty.elim b
  evalSymBase := fun _ {b} => Empty.elim b
  freshBase := fun b _ => Empty.elim b
  freshBase_spec := fun b => Empty.elim b
  mergeBase := fun {b} => Empty.elim b
  mergeBase_spec := fun {b} => Empty.elim b
  symLit := fun {b} => Empty.elim b
  symLit_spec := fun {b} => Empty.elim b
  symOp1 := fun {a} => Empty.elim a
  symOp1_spec := fun {a} => Empty.elim a
  symOp2 := fun {a} => Empty.elim a
  symOp2_spec := fun {a} => Empty.elim a
  symPred1 := fun {a} => Empty.elim a
  symPred1_spec := fun {a} => Empty.elim a
  symPred2 := fun {a} => Empty.elim a
  symPred2_spec := fun {a} => Empty.elim a

/-- Policy-erased symbolic value domain (`.box _ a` erases to `SymVal a`; `.arr` uses O(1) closures). -/
@[reducible] def SymVal {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type) : RTy sig → Type
  | .int      => LinExpr
  | .bool     => SymBool
  | .base b   => sps.SymBase b
  | .tvar x   => SymTree (ρ x)
  | .pair a b => SymVal sps ρ a × SymVal sps ρ b
  | .sum a b  => SymSum (SymVal sps ρ a) (SymVal sps ρ b)
  | .list a   => SymTree (List (SymVal sps ρ a))
  | .arr a b  => SymVal sps ρ a → Nat → SymVal sps ρ b × List SymBool × Nat
  | .box _ a  => SymVal sps ρ a

@[reducible] def SymEnv {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type) :
    List (RTy sig) → Type
  | []     => Unit
  | τ :: Γ => SymVal sps ρ τ × SymEnv sps ρ Γ

def symLookup {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type} :
    ∀ {τ Γ}, Mem (sig := sig) τ Γ → SymEnv sps ρ Γ → SymVal sps ρ τ
  | _, _, .here,    (v, _) => v
  | _, _, .there x, (_, γ) => symLookup x γ

def appendSymEnv {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)}, SymEnv sps ρ Γ₁ → SymEnv sps ρ Γ₂ → SymEnv sps ρ (Γ₁ ++ Γ₂)
  | [],     _, (),       sγ₂ => sγ₂
  | _ :: _, _, (sv, sγ₁), sγ₂ => (sv, appendSymEnv sγ₁ sγ₂)

def SymSum.Rel {A B α β : Type} (n : Nat) (env : SymValEnv)
    (RA : A → α → Prop) (RB : B → β → Prop) : SymSum A B → Sum α β → Prop
  | .inl a,        .inl x => RA a x
  | .inr b,        .inr y => RB b y
  | .branch c t e, v      =>
      (∀ env', AgreesBelow n env env' → c.eval env' = c.eval env) ∧
      if c.eval env then SymSum.Rel n env RA RB t v else SymSum.Rel n env RA RB e v
  | _,             _      => False

def SymTree.Rel {A α : Type} (n : Nat) (env : SymValEnv)
    (RA : A → α → Prop) : SymTree A → α → Prop
  | .leaf a,       x => RA a x
  | .branch c t e, x =>
      (∀ env', AgreesBelow n env env' → c.eval env' = c.eval env) ∧
      if c.eval env then SymTree.Rel n env RA t x else SymTree.Rel n env RA e x

/-- Kripke logical relation between symbolic values (at counter `n`, valuation `env`)
    and concrete `Boundary.SemTy` values. Monotone in `(n, AgreesBelow)` by construction. -/
@[reducible] def SymVal.Rel {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type} :
    ∀ {τ : RTy sig}, Nat → SymValEnv → SymVal sps ρ τ → SemTy ρ τ → Prop
  | .int,      n, env, e,      v      => ∀ env', AgreesBelow n env env' → e.eval env'.ints = v
  | .bool,     n, env, b,      v      => ∀ env', AgreesBelow n env env' → b.eval env' = v
  | .base _,   n, env, sv,     v      => ∀ env', AgreesBelow n env env' → sps.evalSymBase env' sv = v
  | .tvar _,   n, env, t,      v      => SymTree.Rel n env (fun a x => a = x) t v
  | .pair a b, n, env, (sa, sb), (x, y) => SymVal.Rel (τ := a) n env sa x ∧ SymVal.Rel (τ := b) n env sb y
  | .sum a b,  n, env, s,      v      =>
      SymSum.Rel n env (SymVal.Rel (τ := a) n env) (SymVal.Rel (τ := b) n env) s v
  | .list a,   n, env, t,      xs     => SymTree.Rel n env (ListRel (SymVal.Rel (τ := a) n env)) t xs
  | .arr a b,  n, env, sf,     f      =>
      ∀ (m : Nat), n ≤ m →
      ∀ (env' : SymValEnv), AgreesBelow n env env' →
      ∀ (sx : SymVal sps ρ a) (x : SemTy ρ a),
        SymVal.Rel (τ := a) m env' sx x →
        let (sr, cs, m') := sf sx m
        m ≤ m' ∧ ∃ env'', AgreesBelow m env' env'' ∧
          (∀ g ∈ cs, StableTrue m' env'' g) ∧
          SymVal.Rel (τ := b) m' env'' sr (f x)
  | .box _ a,  n, env, sv,     v      => SymVal.Rel (τ := a) n env sv v
termination_by structural τ => τ

@[reducible] def SymEnv.Rel {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type} :
    ∀ {Γ : List (RTy sig)}, Nat → SymValEnv → SymEnv sps ρ Γ → SemEnv ρ Γ → Prop
  | [],     _, _,   (),       ()     => True
  | _ :: _, n, env, (sv, sγ), (v, γ) => SymVal.Rel n env sv v ∧ SymEnv.Rel n env sγ γ

private theorem symSum_rel_mono {A B α β : Type} {n1 n2 : Nat} {e1 e2 : SymValEnv}
    {RA1 RA2 : A → α → Prop} {RB1 RB2 : B → β → Prop}
    (hle : n1 ≤ n2) (hAg : AgreesBelow n1 e1 e2)
    (hA : ∀ {a x}, RA1 a x → RA2 a x) (hB : ∀ {b y}, RB1 b y → RB2 b y) :
    ∀ {s : SymSum A B} {v : Sum α β},
      SymSum.Rel n1 e1 RA1 RB1 s v → SymSum.Rel n2 e2 RA2 RB2 s v
  | .inl _, .inl _, h => hA h
  | .inr _, .inr _, h => hB h
  | .inl _, .inr _, h | .inr _, .inl _, h => False.elim h
  | .branch c _ _, _, ⟨hc, hr⟩ => by
      have hce : c.eval e2 = c.eval e1 := hc e2 hAg
      refine ⟨fun e3 hA2 => (hc e3 (hAg.trans (hA2.mono hle))).trans hce.symm, ?_⟩
      rw [hce]; cases hcv : c.eval e1
      · simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hr ⊢; exact symSum_rel_mono hle hAg hA hB hr
      · simp only [hcv, ↓reduceIte] at hr ⊢; exact symSum_rel_mono hle hAg hA hB hr

private theorem symTree_rel_mono {A α : Type} {n1 n2 : Nat} {e1 e2 : SymValEnv}
    {RA1 RA2 : A → α → Prop} (hle : n1 ≤ n2) (hAg : AgreesBelow n1 e1 e2)
    (hA : ∀ {a x}, RA1 a x → RA2 a x) :
    ∀ {t : SymTree A} {v : α}, SymTree.Rel n1 e1 RA1 t v → SymTree.Rel n2 e2 RA2 t v
  | .leaf _, _, h => hA h
  | .branch c _ _, _, ⟨hc, hr⟩ => by
      have hce : c.eval e2 = c.eval e1 := hc e2 hAg
      refine ⟨fun e3 hA2 => (hc e3 (hAg.trans (hA2.mono hle))).trans hce.symm, ?_⟩
      rw [hce]; cases hcv : c.eval e1
      · simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hr ⊢; exact symTree_rel_mono hle hAg hA hr
      · simp only [hcv, ↓reduceIte] at hr ⊢; exact symTree_rel_mono hle hAg hA hr

private theorem listRel_mono {A α : Type} {R1 R2 : A → α → Prop}
    (hStep : ∀ {a x}, R1 a x → R2 a x) :
    ∀ {xs : List A} {ys : List α}, ListRel R1 xs ys → ListRel R2 xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h1 h2 => .cons (hStep h1) (listRel_mono hStep h2)

theorem SymVal.Rel.mono {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type} :
    ∀ {τ : RTy sig} {n1 n2 : Nat} {env1 env2 : SymValEnv}
      {sv : SymVal sps ρ τ} {v : SemTy ρ τ},
      n1 ≤ n2 → AgreesBelow n1 env1 env2 →
      SymVal.Rel n1 env1 sv v → SymVal.Rel n2 env2 sv v
  | .int, _, _, _, _, _, _, hle, hAg, hr => fun e3 hA2 => hr e3 (hAg.trans (hA2.mono hle))
  | .bool, _, _, _, _, _, _, hle, hAg, hr => fun e3 hA2 => hr e3 (hAg.trans (hA2.mono hle))
  | .base _, _, _, _, _, _, _, hle, hAg, hr => fun e3 hA2 => hr e3 (hAg.trans (hA2.mono hle))
  | .tvar _, _, _, _, _, _, _, hle, hAg, hr => symTree_rel_mono hle hAg id hr
  | .pair a b, _, _, _, _, (_, _), (_, _), hle, hAg, hr =>
      ⟨SymVal.Rel.mono (τ := a) hle hAg hr.1, SymVal.Rel.mono (τ := b) hle hAg hr.2⟩
  | .sum a b, _, _, _, _, _, _, hle, hAg, hr =>
      symSum_rel_mono hle hAg (SymVal.Rel.mono (τ := a) hle hAg) (SymVal.Rel.mono (τ := b) hle hAg) hr
  | .list a, _, _, _, _, _, _, hle, hAg, hr =>
      symTree_rel_mono hle hAg (listRel_mono (SymVal.Rel.mono (τ := a) hle hAg)) hr
  | .arr _ _, _, _, _, _, _, _, hle, hAg, hr =>
      fun m hm env' hAg' sx x hrx => hr m (Nat.le_trans hle hm) env' (hAg.trans (hAg'.mono hle)) sx x hrx
  | .box _ a, _, _, _, _, _, _, hle, hAg, hr => SymVal.Rel.mono (τ := a) hle hAg hr
termination_by τ => sizeOf τ

theorem SymEnv.Rel.mono {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type} :
    ∀ {Γ : List (RTy sig)} {n1 n2 : Nat} {env1 env2 : SymValEnv}
      {sγ : SymEnv sps ρ Γ} {γ : SemEnv ρ Γ},
      n1 ≤ n2 → AgreesBelow n1 env1 env2 → SymEnv.Rel n1 env1 sγ γ → SymEnv.Rel n2 env2 sγ γ
  | [], _, _, _, _, (), (), _, _, _ => trivial
  | _ :: _, _, _, _, _, (_, _), (_, _), hle, hAg, hr =>
      ⟨SymVal.Rel.mono hle hAg hr.1, SymEnv.Rel.mono hle hAg hr.2⟩

private theorem symLookup_rel {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type} :
    ∀ {τ Γ} (x : Mem (sig := sig) τ Γ) {n : Nat} {env : SymValEnv}
      {sγ : SymEnv sps ρ Γ} {γ : SemEnv ρ Γ},
      SymEnv.Rel n env sγ γ → SymVal.Rel n env (symLookup x sγ) (lookup x γ)
  | _, _, .here, _, _, _, _, h => h.1
  | _, _, .there x, _, _, _, _, h => symLookup_rel x h.2

theorem appendSymEnv_rel {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)} {n : Nat} {env : SymValEnv}
      {sγ₁ : SymEnv sps ρ Γ₁} {sγ₂ : SymEnv sps ρ Γ₂} {γ₁ : SemEnv ρ Γ₁} {γ₂ : SemEnv ρ Γ₂},
      SymEnv.Rel n env sγ₁ γ₁ → SymEnv.Rel n env sγ₂ γ₂ →
      SymEnv.Rel n env (appendSymEnv sγ₁ sγ₂) (appendEnv γ₁ γ₂)
  | [], _, _, _, (), _, (), _, _, h2 => h2
  | _ :: _, _, _, _, (_, _), _, (_, _), _, h1, h2 => ⟨h1.1, appendSymEnv_rel h1.2 h2⟩

/-! ## 6. Conditional Merging (`mergeSymVal`) & Certified Symbolic Evaluator (`symDenote`) -/

def guardConstraints (p : SymBool) (cs : List SymBool) : List SymBool :=
  match p with | .const true => [] | _ => cs.map (SymBool.mkOr p)

private theorem guardConstraints_of_guard {n : Nat} {env : SymValEnv} {p : SymBool} {cs : List SymBool}
    (hp : StableTrue n env p) : ∀ g ∈ guardConstraints p cs, StableTrue n env g := by
  dsimp [guardConstraints]; split
  · intro _ h; cases h
  · intro g hg env' hAg
    rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
    simp [SymBool.eval_mkOr, hp env' hAg]

private theorem guardConstraints_of_all {n : Nat} {env : SymValEnv} {p : SymBool} {cs : List SymBool}
    (hcs : ∀ g ∈ cs, StableTrue n env g) : ∀ g ∈ guardConstraints p cs, StableTrue n env g := by
  dsimp [guardConstraints]; split
  · intro _ h; cases h
  · intro g hg env' hAg
    rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
    simp [SymBool.eval_mkOr, hcs x hx env' hAg]

/-- Exact conditional merge over all `RTy` constructors. -/
def mergeSymVal {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type} :
    ∀ {τ : RTy sig}, SymBool → SymVal sps ρ τ → SymVal sps ρ τ → Nat →
      SymVal sps ρ τ × List SymBool × Nat
  | .int,      c, t,        e,        n => mergeLinExpr c t e n
  | .bool,     c, t,        e,        n => (SymBool.mkIte c t e, [], n)
  | .base _,   c, t,        e,        n => sps.mergeBase c t e n
  | .tvar _,   c, t,        e,        n => (.branch c t e, [], n)
  | .pair a b, c, (t1, t2), (e1, e2), n =>
      let (r1, cs1, n1) := mergeSymVal sps (τ := a) c t1 e1 n
      let (r2, cs2, n2) := mergeSymVal sps (τ := b) c t2 e2 (max n n1)
      ((r1, r2), cs1 ++ cs2, max (max n n1) n2)
  | .sum _ _,  c, t,        e,        n => (SymSum.mkBranch c t e, [], n)
  | .list _,   c, t,        e,        n => (.branch c t e, [], n)
  | .arr _ b,  c, f1,       f2,       n =>
      let merged := fun arg m =>
        let (r1, cs1, m1r) := f1 arg m; let m1 := max m m1r
        let (r2, cs2, m2r) := f2 arg m1; let m2 := max m1 m2r
        let (r, csM, m3r) := mergeSymVal sps (τ := b) c r1 r2 m2
        (r, guardConstraints (SymBool.mkNot c) cs1 ++ guardConstraints c cs2 ++ csM, max m2 m3r)
      (merged, [], n)
  | .box _ a,  c, t,        e,        n => mergeSymVal sps (τ := a) c t e n
termination_by τ => sizeOf τ

private theorem mergeSymVal_sound {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type} :
    ∀ {τ : RTy sig} (c : SymBool) (t e : SymVal sps ρ τ) (n : Nat)
      (env : SymValEnv) (v : SemTy ρ τ),
      let (r, cs, n') := mergeSymVal sps c t e n
      (StableTrue n env c → SymVal.Rel n env t v →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧ SymVal.Rel n' env' r v) ∧
      (StableTrue n env (SymBool.mkNot c) → SymVal.Rel n env e v →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧ SymVal.Rel n' env' r v)
  | .int, c, t, e, n, env, v => by
      rw [mergeSymVal]; dsimp only
      have hm := mergeLinExpr_spec c t e n env v
      exact ⟨fun hc hr => hm.1 fun e' hA => ⟨hc e' hA, hr e' hA⟩,
             fun hc hr => hm.2 fun e' hA => ⟨by have := hc e' hA; simpa [SymBool.eval_mkNot] using this, hr e' hA⟩⟩
  | .bool, c, t, e, n, env, v => by
      rw [mergeSymVal]; dsimp only
      exact ⟨fun hc hr => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e' hA => by
         simp [SymBool.eval_mkIte, hc e' hA, hr e' hA]⟩,
       fun hc hr => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e' hA => by
         have hcf : c.eval e' = false := by have := hc e' hA; simpa [SymBool.eval_mkNot] using this
         simp [SymBool.eval_mkIte, hcf, hr e' hA]⟩⟩
  | .base _, c, t, e, n, env, v => by
      rw [mergeSymVal]; dsimp only
      have hm := sps.mergeBase_spec c t e n env v
      exact ⟨fun hc hr => hm.1 fun e' hA => ⟨hc e' hA, hr e' hA⟩,
             fun hc hr => hm.2 fun e' hA => ⟨by have := hc e' hA; simpa [SymBool.eval_mkNot] using this, hr e' hA⟩⟩
  | .tvar _, c, t, e, n, env, v => by
      rw [mergeSymVal]; dsimp only
      exact ⟨fun hc hr => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h),
         ⟨fun e' hA => (hc e' hA).trans hc.eval.symm, by simp [hc.eval, hr]⟩⟩,
       fun hc hr => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h),
         ⟨fun e' hA => by
            have h1 : c.eval e' = false := by simpa [SymBool.eval_mkNot] using hc e' hA
            have h0 : c.eval env = false := by simpa [SymBool.eval_mkNot] using hc.eval
            exact h1.trans h0.symm,
          by
            have h0 : c.eval env = false := by simpa [SymBool.eval_mkNot] using hc.eval
            simp [h0, hr]⟩⟩⟩
  | .pair a b, c, (t1, t2), (e1, e2), n, env, (v1, v2) => by
      rw [mergeSymVal]; dsimp only
      have hle1 : n ≤ max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2 := Nat.le_max_left ..
      have hle2 : max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2 ≤
                  max (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)
                      (mergeSymVal sps (τ := b) c t2 e2 (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)).2.2 :=
        Nat.le_max_left ..
      constructor
      · intro hc hr
        rcases (mergeSymVal_sound sps (τ := a) c t1 e1 n env v1).1 hc hr.1 with ⟨_, env1, hAg1, hcs1, hr1⟩
        have hc1 := hc.mono hle1 hAg1
        have hr2_0 := SymVal.Rel.mono (τ := b) hle1 hAg1 hr.2
        rcases (mergeSymVal_sound sps (τ := b) c t2 e2 _ env1 v2).1 hc1 hr2_0 with ⟨hn2, env2, hAg2, hcs2, hr2⟩
        have hmax2 : max (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)
                         (mergeSymVal sps (τ := b) c t2 e2 (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)).2.2 =
                     (mergeSymVal sps (τ := b) c t2 e2 (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)).2.2 :=
          Nat.max_eq_right hn2
        have hle12 : (mergeSymVal sps (τ := a) c t1 e1 n).2.2 ≤
            max (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)
                (mergeSymVal sps (τ := b) c t2 e2 (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)).2.2 :=
          Nat.le_trans (Nat.le_max_right n _) hle2
        have hAg2' : AgreesBelow (mergeSymVal sps (τ := a) c t1 e1 n).2.2 env1 env2 :=
          hAg2.mono (Nat.le_max_right n _)
        refine ⟨Nat.le_trans hle1 hle2, env2, hAg1.trans (hAg2.mono hle1), ?_,
          ⟨SymVal.Rel.mono (τ := a) hle12 hAg2' hr1, by rw [hmax2]; exact hr2⟩⟩
        intro g hg; rcases List.mem_append.mp hg with h1 | h2
        · exact (hcs1 g h1).mono hle12 hAg2'
        · rw [hmax2]; exact hcs2 g h2
      · intro hc hr
        rcases (mergeSymVal_sound sps (τ := a) c t1 e1 n env v1).2 hc hr.1 with ⟨_, env1, hAg1, hcs1, hr1⟩
        have hc1 := hc.mono hle1 hAg1
        have hr2_0 := SymVal.Rel.mono (τ := b) hle1 hAg1 hr.2
        rcases (mergeSymVal_sound sps (τ := b) c t2 e2 _ env1 v2).2 hc1 hr2_0 with ⟨hn2, env2, hAg2, hcs2, hr2⟩
        have hmax2 : max (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)
                         (mergeSymVal sps (τ := b) c t2 e2 (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)).2.2 =
                     (mergeSymVal sps (τ := b) c t2 e2 (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)).2.2 :=
          Nat.max_eq_right hn2
        have hle12 : (mergeSymVal sps (τ := a) c t1 e1 n).2.2 ≤
            max (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)
                (mergeSymVal sps (τ := b) c t2 e2 (max n (mergeSymVal sps (τ := a) c t1 e1 n).2.2)).2.2 :=
          Nat.le_trans (Nat.le_max_right n _) hle2
        have hAg2' : AgreesBelow (mergeSymVal sps (τ := a) c t1 e1 n).2.2 env1 env2 :=
          hAg2.mono (Nat.le_max_right n _)
        refine ⟨Nat.le_trans hle1 hle2, env2, hAg1.trans (hAg2.mono hle1), ?_,
          ⟨SymVal.Rel.mono (τ := a) hle12 hAg2' hr1, by rw [hmax2]; exact hr2⟩⟩
        intro g hg; rcases List.mem_append.mp hg with h1 | h2
        · exact (hcs1 g h1).mono hle12 hAg2'
        · rw [hmax2]; exact hcs2 g h2
  | .sum _ _, c, t, e, n, env, v => by
      rw [mergeSymVal]; dsimp only
      refine ⟨fun hc hr => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), ?_⟩,
              fun hc hr => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), ?_⟩⟩
      · cases c with
        | const b =>
          cases b
          · have := hc.eval; cases this
          · exact hr
        | _ => exact ⟨fun e' hA => (hc e' hA).trans hc.eval.symm, by simp [hc.eval, hr]⟩
      · have h0 : c.eval env = false := by simpa [SymBool.eval_mkNot] using hc.eval
        have hStab : ∀ e', AgreesBelow n env e' → c.eval e' = false := fun e' hA => by
          simpa [SymBool.eval_mkNot] using hc e' hA
        cases c with
        | const b =>
          cases b
          · exact hr
          · cases h0
        | _ => exact ⟨fun e' hA => (hStab e' hA).trans h0.symm, by simp [h0, hr]⟩
  | .list _, c, t, e, n, env, v => by
      rw [mergeSymVal]; dsimp only
      exact ⟨fun hc hr => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h),
         ⟨fun e' hA => (hc e' hA).trans hc.eval.symm, by simp [hc.eval, hr]⟩⟩,
       fun hc hr => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h),
         ⟨fun e' hA => by
            have h1 : c.eval e' = false := by simpa [SymBool.eval_mkNot] using hc e' hA
            have h0 : c.eval env = false := by simpa [SymBool.eval_mkNot] using hc.eval
            exact h1.trans h0.symm,
          by
            have h0 : c.eval env = false := by simpa [SymBool.eval_mkNot] using hc.eval
            simp [h0, hr]⟩⟩⟩
  | .arr _ b, c, f1, f2, n, env, f => by
      rw [mergeSymVal]; dsimp only
      constructor
      · intro hc hrel1
        refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), ?_⟩
        intro m hm env' hAg sx x hrx
        rcases hrel1 m hm env' hAg sx x hrx with ⟨hm1, env1, hAg1, hcs1, hr1⟩
        let m1 := max m (f1 sx m).2.2
        have hmax1 : m1 = (f1 sx m).2.2 := Nat.max_eq_right hm1
        let m2 := max m1 (f2 sx m1).2.2
        have hm12 : m1 ≤ m2 := Nat.le_max_left ..
        have hc2 : StableTrue m2 env1 c := hc.mono (Nat.le_trans hm (Nat.le_trans (Nat.le_max_left ..) hm12)) (hAg.trans (hAg1.mono hm))
        have hr1_2 := SymVal.Rel.mono (τ := b) (hmax1 ▸ hm12) (AgreesBelow.refl _ env1) hr1
        rcases (mergeSymVal_sound sps (τ := b) c (f1 sx m).1 (f2 sx m1).1 m2 env1 (f x)).1 hc2 hr1_2 with
          ⟨hm3, env2, hAg2, hcsM, hrM⟩
        have hmax3 : max m2 (mergeSymVal sps (τ := b) c (f1 sx m).1 (f2 sx m1).1 m2).2.2 =
                     (mergeSymVal sps (τ := b) c (f1 sx m).1 (f2 sx m1).1 m2).2.2 := Nat.max_eq_right hm3
        refine ⟨Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans hm12 (Nat.le_max_left ..)),
                env2, hAg1.trans (hAg2.mono (Nat.le_trans (Nat.le_max_left ..) hm12)), ?_, by rw [hmax3]; exact hrM⟩
        intro g hg; rcases List.mem_append.mp hg with hg12 | hg3
        · rcases List.mem_append.mp hg12 with hg1 | hg2
          · exact guardConstraints_of_all
              (fun u hu => (hcs1 u hu).mono (Nat.le_trans (hmax1 ▸ hm12) (by rw [hmax3]; exact hm3))
                (hAg2.mono (hmax1 ▸ hm12))) g hg1
          · exact guardConstraints_of_guard (hc2.mono (by rw [hmax3]; exact hm3) hAg2) g hg2
        · rw [hmax3]; exact hcsM g hg3
      · intro hc hrel2
        refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), ?_⟩
        intro m hm env' hAg sx x hrx
        let m1 := max m (f1 sx m).2.2
        have hmm1 : m ≤ m1 := Nat.le_max_left ..
        rcases hrel2 m1 (Nat.le_trans hm hmm1) env' hAg sx x (SymVal.Rel.mono hmm1 (AgreesBelow.refl m env') hrx) with
          ⟨hm2, env1, hAg1, hcs2, hr2⟩
        let m2 := max m1 (f2 sx m1).2.2
        have hmax2 : m2 = (f2 sx m1).2.2 := Nat.max_eq_right hm2
        have hc2 : StableTrue m2 env1 (SymBool.mkNot c) :=
          hc.mono (Nat.le_trans hm (Nat.le_trans hmm1 (Nat.le_max_left ..))) (hAg.trans (hAg1.mono (Nat.le_trans hm hmm1)))
        rcases (mergeSymVal_sound sps (τ := b) c (f1 sx m).1 (f2 sx m1).1 m2 env1 (f x)).2 hc2 (by rw [hmax2]; exact hr2) with
          ⟨hm3, env2, hAg2, hcsM, hrM⟩
        have hmax3 : max m2 (mergeSymVal sps (τ := b) c (f1 sx m).1 (f2 sx m1).1 m2).2.2 =
                     (mergeSymVal sps (τ := b) c (f1 sx m).1 (f2 sx m1).1 m2).2.2 := Nat.max_eq_right hm3
        refine ⟨Nat.le_trans hmm1 (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)),
                env2, (hAg1.mono hmm1).trans (hAg2.mono (Nat.le_trans hmm1 (Nat.le_max_left ..))), ?_, by rw [hmax3]; exact hrM⟩
        intro g hg; rcases List.mem_append.mp hg with hg12 | hg3
        · rcases List.mem_append.mp hg12 with hg1 | hg2
          · exact guardConstraints_of_guard (hc2.mono (by rw [hmax3]; exact hm3) hAg2) g hg1
          · exact guardConstraints_of_all
              (fun u hu => (hmax2.symm ▸ hcs2 u hu).mono (by rw [hmax3]; exact hm3) hAg2) g hg2
        · rw [hmax3]; exact hcsM g hg3
  | .box _ a, c, t, e, n, env, v => by rw [mergeSymVal]; exact mergeSymVal_sound sps (τ := a) c t e n env v
termination_by τ => sizeOf τ

private def symBranchMerge {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type} {τ : RTy sig}
    (c : SymBool) (ft fe : Nat → SymVal sps ρ τ × List SymBool × Nat) (n : Nat) :
    SymVal sps ρ τ × List SymBool × Nat :=
  let (r1, cs1, n1r) := ft n; let n1 := max n n1r
  let (r2, cs2, n2r) := fe n1; let n2 := max n1 n2r
  let (r, csM, n3r) := mergeSymVal sps c r1 r2 n2
  (r, guardConstraints (SymBool.mkNot c) cs1 ++ guardConstraints c cs2 ++ csM, max n2 n3r)

private def symBranch {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type} {τ : RTy sig}
    (c : SymBool) (ft fe : Nat → SymVal sps ρ τ × List SymBool × Nat) (n : Nat) :
    SymVal sps ρ τ × List SymBool × Nat :=
  match c with
  | .const true  => ft n
  | .const false => fe n
  | _            => symBranchMerge sps c ft fe n

private theorem symBranchMerge_sound {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type}
    {τ : RTy sig} (c : SymBool) (ft fe : Nat → SymVal sps ρ τ × List SymBool × Nat)
    (n : Nat) (env : SymValEnv) (v : SemTy ρ τ) (cb : Bool)
    (hc : ∀ env', AgreesBelow n env env' → c.eval env' = cb)
    (hft : cb = true → let (r, cs, n') := ft n; n ≤ n' ∧
      ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧ SymVal.Rel n' env' r v)
    (hfe : ∀ m, n ≤ m → cb = false → let (r, cs, m') := fe m; m ≤ m' ∧
      ∃ env', AgreesBelow m env env' ∧ (∀ g ∈ cs, StableTrue m' env' g) ∧ SymVal.Rel m' env' r v) :
    let (r, cs, n') := symBranchMerge sps c ft fe n
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧ SymVal.Rel n' env' r v := by
  dsimp [symBranchMerge]
  let n1 := max n (ft n).2.2
  let n2 := max n1 (fe n1).2.2
  have hn1 : n ≤ n1 := Nat.le_max_left ..
  have hn12 : n1 ≤ n2 := Nat.le_max_left ..
  have hn23 : n2 ≤ max n2 (mergeSymVal sps c (ft n).1 (fe n1).1 n2).2.2 := Nat.le_max_left ..
  cases cb with
  | true =>
    rcases hft rfl with ⟨h1le, env1, hAg1, hcs1, hr1⟩
    have hmax1 : n1 = (ft n).2.2 := Nat.max_eq_right h1le
    have hc2 : StableTrue n2 env1 c := fun e' hA => hc e' (hAg1.trans (hA.mono (Nat.le_trans hn1 hn12)))
    have hr1_2 := SymVal.Rel.mono (hmax1 ▸ hn12) (AgreesBelow.refl _ env1) hr1
    rcases (mergeSymVal_sound sps c (ft n).1 (fe n1).1 n2 env1 v).1 hc2 hr1_2 with
      ⟨h3le, env2, hAg2, hcsM, hrM⟩
    have hmax3 : max n2 (mergeSymVal sps c (ft n).1 (fe n1).1 n2).2.2 =
                 (mergeSymVal sps c (ft n).1 (fe n1).1 n2).2.2 := Nat.max_eq_right h3le
    refine ⟨Nat.le_trans hn1 (Nat.le_trans hn12 hn23),
            env2, hAg1.trans (hAg2.mono (Nat.le_trans hn1 hn12)), ?_, by rw [hmax3]; exact hrM⟩
    intro g hg; rcases List.mem_append.mp hg with hg12 | hg3
    · rcases List.mem_append.mp hg12 with hg1 | hg2
      · exact guardConstraints_of_all
          (fun u hu => (hcs1 u hu).mono (Nat.le_trans (hmax1 ▸ hn12) (by rw [hmax3]; exact h3le))
            (hAg2.mono (hmax1 ▸ hn12))) g hg1
      · exact guardConstraints_of_guard (hc2.mono (by rw [hmax3]; exact h3le) hAg2) g hg2
    · rw [hmax3]; exact hcsM g hg3
  | false =>
    rcases hfe n1 hn1 rfl with ⟨h2le, env1, hAg1, hcs2, hr2⟩
    have hmax2 : n2 = (fe n1).2.2 := Nat.max_eq_right h2le
    have hnc2 : StableTrue n2 env1 (SymBool.mkNot c) := fun e' hA => by
      rw [SymBool.eval_mkNot, hc e' ((hAg1.mono hn1).trans (hA.mono (Nat.le_trans hn1 hn12)))]; rfl
    rcases (mergeSymVal_sound sps c (ft n).1 (fe n1).1 n2 env1 v).2 hnc2 (by rw [hmax2]; exact hr2) with
      ⟨h3le, env2, hAg2, hcsM, hrM⟩
    have hmax3 : max n2 (mergeSymVal sps c (ft n).1 (fe n1).1 n2).2.2 =
                 (mergeSymVal sps c (ft n).1 (fe n1).1 n2).2.2 := Nat.max_eq_right h3le
    refine ⟨Nat.le_trans hn1 (Nat.le_trans hn12 hn23),
            env2, (hAg1.mono hn1).trans (hAg2.mono (Nat.le_trans hn1 hn12)), ?_, by rw [hmax3]; exact hrM⟩
    intro g hg; rcases List.mem_append.mp hg with hg12 | hg3
    · rcases List.mem_append.mp hg12 with hg1 | hg2
      · exact guardConstraints_of_guard (hnc2.mono (by rw [hmax3]; exact h3le) hAg2) g hg1
      · exact guardConstraints_of_all
          (fun u hu => (hmax2.symm ▸ hcs2 u hu).mono (by rw [hmax3]; exact h3le) hAg2) g hg2
    · rw [hmax3]; exact hcsM g hg3

private theorem symBranch_sound {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type}
    {τ : RTy sig} (c : SymBool) (ft fe : Nat → SymVal sps ρ τ × List SymBool × Nat)
    (n : Nat) (env : SymValEnv) (v : SemTy ρ τ) (cb : Bool)
    (hc : ∀ env', AgreesBelow n env env' → c.eval env' = cb)
    (hft : cb = true → let (r, cs, n') := ft n; n ≤ n' ∧
      ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧ SymVal.Rel n' env' r v)
    (hfe : ∀ m, n ≤ m → cb = false → let (r, cs, m') := fe m; m ≤ m' ∧
      ∃ env', AgreesBelow m env env' ∧ (∀ g ∈ cs, StableTrue m' env' g) ∧ SymVal.Rel m' env' r v) :
    let (r, cs, n') := symBranch sps c ft fe n
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧ SymVal.Rel n' env' r v := by
  cases c with
  | const b =>
    have hcb : b = cb := hc env (AgreesBelow.refl n env)
    cases b <;> subst hcb
    · exact hfe n (Nat.le_refl n) rfl
    · exact hft rfl
  | _ => exact symBranchMerge_sound sps _ ft fe n env v cb hc hft hfe

private def symCaseSum {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type} {τ₁ τ₂ σ : RTy sig}
    (fl : SymVal sps ρ τ₁ → Nat → SymVal sps ρ σ × List SymBool × Nat)
    (fr : SymVal sps ρ τ₂ → Nat → SymVal sps ρ σ × List SymBool × Nat) :
    SymSum (SymVal sps ρ τ₁) (SymVal sps ρ τ₂) → Nat → SymVal sps ρ σ × List SymBool × Nat
  | .inl sa, n       => fl sa n
  | .inr sb, n       => fr sb n
  | .branch c t e, n => symBranch sps c (symCaseSum sps fl fr t) (symCaseSum sps fl fr e) n

private def symFoldrList {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type} {τ σ : RTy sig}
    (sf : SymVal sps ρ (.arr τ (.arr σ σ))) (sz : SymVal sps ρ σ) :
    List (SymVal sps ρ τ) → Nat → SymVal sps ρ σ × List SymBool × Nat
  | [], n        => (sz, [], n)
  | sh :: rest, n =>
      let (acc, cs1, n1) := symFoldrList sf sz rest n
      let (step1, cs2, n2) := sf sh n1
      let (res, cs3, n3) := step1 acc n2
      (res, cs1 ++ cs2 ++ cs3, n3)

private def symFoldrTree {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type} {τ σ : RTy sig}
    (sf : SymVal sps ρ (.arr τ (.arr σ σ))) (sz : SymVal sps ρ σ) :
    SymTree (List (SymVal sps ρ τ)) → Nat → SymVal sps ρ σ × List SymBool × Nat
  | .leaf xs, n      => symFoldrList sf sz xs n
  | .branch c t e, n => symBranch sps c (symFoldrTree sps sf sz t) (symFoldrTree sps sf sz e) n

/-- Certified policy-erased symbolic evaluator for `Boundary.Term`. -/
def symDenote {sig : PrimSig} (sps : SymPrimSig sig) {pol : BoundaryPolicy}
    {m : Mod} {ρ : String → Type} :
    ∀ {Γ τ}, Term sig pol m Γ τ → SymEnv sps ρ Γ → Nat →
      SymVal sps ρ τ × List SymBool × Nat
  | _, _, .litInt k,        _,  n => (LinExpr.constOf k, [], n)
  | _, _, .litBool b,       _,  n => (.const b, [], n)
  | _, _, .lit c,           _,  n => (sps.symLit c, [], n)
  | _, _, .prim1 op e,      sγ, n =>
      let (sv, cs1, n1) := symDenote sps e sγ n
      let (sr, cs2, n2) := sps.symOp1 op sv n1
      (sr, cs1 ++ cs2, n2)
  | _, _, .prim2 op e1 e2,  sγ, n =>
      let (sv1, cs1, n1) := symDenote sps e1 sγ n
      let (sv2, cs2, n2) := symDenote sps e2 sγ n1
      let (sr, cs3, n3) := sps.symOp2 op sv1 sv2 n2
      (sr, cs1 ++ cs2 ++ cs3, n3)
  | _, _, .pred1 op e,      sγ, n =>
      let (sv, cs1, n1) := symDenote sps e sγ n
      let (sr, cs2, n2) := sps.symPred1 op sv n1
      (sr, cs1 ++ cs2, n2)
  | _, _, .pred2 op e1 e2,  sγ, n =>
      let (sv1, cs1, n1) := symDenote sps e1 sγ n
      let (sv2, cs2, n2) := symDenote sps e2 sγ n1
      let (sr, cs3, n3) := sps.symPred2 op sv1 sv2 n2
      (sr, cs1 ++ cs2 ++ cs3, n3)
  | _, _, .addInt e1 e2,    sγ, n =>
      let (sv1, cs1, n1) := symDenote sps e1 sγ n
      let (sv2, cs2, n2) := symDenote sps e2 sγ n1
      (sv1.add sv2, cs1 ++ cs2, n2)
  | _, _, .eqInt e1 e2,     sγ, n =>
      let (sv1, cs1, n1) := symDenote sps e1 sγ n
      let (sv2, cs2, n2) := symDenote sps e2 sγ n1
      (eqLin sv1 sv2, cs1 ++ cs2, n2)
  | _, _, .ltInt e1 e2,     sγ, n =>
      let (sv1, cs1, n1) := symDenote sps e1 sγ n
      let (sv2, cs2, n2) := symDenote sps e2 sγ n1
      (ltLin sv1 sv2, cs1 ++ cs2, n2)
  | _, _, .var x,           sγ, n => (symLookup x sγ, [], n)
  | _, _, .pair e1 e2,      sγ, n =>
      let (sv1, cs1, n1) := symDenote sps e1 sγ n
      let (sv2, cs2, n2) := symDenote sps e2 sγ n1
      ((sv1, sv2), cs1 ++ cs2, n2)
  | _, _, .fst e,           sγ, n => let (sv, cs, n1) := symDenote sps e sγ n; (sv.1, cs, n1)
  | _, _, .snd e,           sγ, n => let (sv, cs, n1) := symDenote sps e sγ n; (sv.2, cs, n1)
  | _, _, .inl e,           sγ, n => let (sv, cs, n1) := symDenote sps e sγ n; (.inl sv, cs, n1)
  | _, _, .inr e,           sγ, n => let (sv, cs, n1) := symDenote sps e sγ n; (.inr sv, cs, n1)
  | _, _, .caseSum e l r,   sγ, n =>
      let (ss, cs0, n1) := symDenote sps e sγ n
      let (sr, csR, n2) := symCaseSum sps
        (fun sa k => symDenote sps l (sa, sγ) k) (fun sb k => symDenote sps r (sb, sγ) k) ss n1
      (sr, cs0 ++ csR, n2)
  | _, _, .nil,             _,  n => (.leaf [], [], n)
  | _, _, .cons hd tl,      sγ, n =>
      let (sh, cs1, n1) := symDenote sps hd sγ n
      let (st, cs2, n2) := symDenote sps tl sγ n1
      (st.map (sh :: ·), cs1 ++ cs2, n2)
  | _, _, .foldr f z xs,    sγ, n =>
      let (sf, cs1, n1) := symDenote sps f sγ n
      let (sz, cs2, n2) := symDenote sps z sγ n1
      let (sxs, cs3, n3) := symDenote sps xs sγ n2
      let (sr, cs4, n4) := symFoldrTree sps sf sz sxs n3
      (sr, cs1 ++ cs2 ++ cs3 ++ cs4, n4)
  | _, _, .lam body,        sγ, n => (fun sx k => symDenote sps body (sx, sγ) k, [], n)
  | _, _, .app f a,         sγ, n =>
      let (sf, cs1, n1) := symDenote sps f sγ n
      let (sa, cs2, n2) := symDenote sps a sγ n1
      let (sr, cs3, n3) := sf sa n2
      (sr, cs1 ++ cs2 ++ cs3, n3)
  | _, _, .ite c t f,       sγ, n =>
      let (sc, cs0, n1) := symDenote sps c sγ n
      let (sr, csB, n2) := symBranch sps sc
        (fun k => symDenote sps t sγ k) (fun k => symDenote sps f sγ k) n1
      (sr, cs0 ++ csB, n2)
  | _, .box _ τ, .wrap _ _ e, sγ, n => symDenote sps (τ := τ) e sγ n
  | _, .sum (.box _ τ) .bool, .trySeal _ _ p e, sγ, n =>
      let (sv, cs1, n1) := symDenote sps (τ := τ) e sγ n
      let (sp, cs2, n2) := symDenote sps p (sv, ()) n1
      (SymSum.mkBranch sp (.inl sv) (.inr (.const false)), cs1 ++ cs2, n2)
  | _, τ, .unwrap tag _ e, sγ, n => symDenote sps (τ := .box tag τ) e sγ n

private theorem symCaseSum_sound {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type}
    {τ₁ τ₂ σ : RTy sig} (n0 : Nat) (env : SymValEnv)
    (fl : SymVal sps ρ τ₁ → Nat → SymVal sps ρ σ × List SymBool × Nat)
    (fr : SymVal sps ρ τ₂ → Nat → SymVal sps ρ σ × List SymBool × Nat)
    (gl : SemTy ρ τ₁ → SemTy ρ σ) (gr : SemTy ρ τ₂ → SemTy ρ σ)
    (hfl : ∀ sa a m, n0 ≤ m → SymVal.Rel m env sa a →
      let (r, cs, m') := fl sa m; m ≤ m' ∧ ∃ env', AgreesBelow m env env' ∧ (∀ g ∈ cs, StableTrue m' env' g) ∧ SymVal.Rel m' env' r (gl a))
    (hfr : ∀ sb b m, n0 ≤ m → SymVal.Rel m env sb b →
      let (r, cs, m') := fr sb m; m ≤ m' ∧ ∃ env', AgreesBelow m env env' ∧ (∀ g ∈ cs, StableTrue m' env' g) ∧ SymVal.Rel m' env' r (gr b)) :
    ∀ (ss : SymSum (SymVal sps ρ τ₁) (SymVal sps ρ τ₂)) (v : Sum (SemTy ρ τ₁) (SemTy ρ τ₂)) (n : Nat),
      n0 ≤ n → SymSum.Rel n env (SymVal.Rel n env) (SymVal.Rel n env) ss v →
      let (r, cs, n') := symCaseSum sps fl fr ss n
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        SymVal.Rel n' env' r (match v with | .inl a => gl a | .inr b => gr b)
  | .inl sa, .inl a, n, hle, hr => hfl sa a n hle hr
  | .inr sb, .inr b, n, hle, hr => hfr sb b n hle hr
  | .inl _, .inr _, _, _, hr | .inr _, .inl _, _, _, hr => False.elim hr
  | .branch c t e, v, n, hle, ⟨hc, hr⟩ =>
      symBranch_sound sps c _ _ n env _ (c.eval env) hc
        (fun hct => symCaseSum_sound sps n0 env fl fr gl gr hfl hfr t v n hle (by simpa [hct] using hr))
        (fun m hm hcf =>
          have hre : SymSum.Rel n env (SymVal.Rel n env) (SymVal.Rel n env) e v := by simpa [hcf] using hr
          symCaseSum_sound sps n0 env fl fr gl gr hfl hfr e v m (Nat.le_trans hle hm)
            (symSum_rel_mono hm (AgreesBelow.refl n env)
              (SymVal.Rel.mono hm (AgreesBelow.refl n env))
              (SymVal.Rel.mono hm (AgreesBelow.refl n env)) hre))

private theorem symFoldrList_sound {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type}
    {τ σ : RTy sig} {sf : SymVal sps ρ (.arr τ (.arr σ σ))} {f : SemTy ρ τ → SemTy ρ σ → SemTy ρ σ}
    {sz : SymVal sps ρ σ} {z : SemTy ρ σ} :
    ∀ (sxs : List (SymVal sps ρ τ)) (xs : List (SemTy ρ τ)) (n : Nat) (env : SymValEnv),
      SymVal.Rel n env sf f → SymVal.Rel n env sz z → ListRel (SymVal.Rel n env) sxs xs →
      let (r, cs, n') := symFoldrList sf sz sxs n
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        SymVal.Rel n' env' r (xs.foldr f z)
  | [], [], n, env, _, hz, .nil => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), hz⟩
  | sh :: srest, x :: rest, n, env, hfR, hzR, .cons hshR hrestR => by
      dsimp [symFoldrList, List.foldr]
      rcases symFoldrList_sound srest rest n env hfR hzR hrestR with ⟨hn1, env1, hAg1, hcs1, haccR⟩
      rcases hfR _ hn1 env1 hAg1 sh x (SymVal.Rel.mono hn1 hAg1 hshR) with ⟨hn2, env2, hAg2, hcs2, hstepR⟩
      rcases hstepR _ (Nat.le_refl _) env2 (AgreesBelow.refl _ env2) _ _ (SymVal.Rel.mono hn2 hAg2 haccR) with
        ⟨hn3, env3, hAg3, hcs3, hresR⟩
      refine ⟨Nat.le_trans hn1 (Nat.le_trans hn2 hn3),
              env3, hAg1.trans ((hAg2.trans (hAg3.mono hn2)).mono hn1), ?_, hresR⟩
      intro g hg; rcases List.mem_append.mp hg with hg12 | hg3
      · rcases List.mem_append.mp hg12 with hg1 | hg2
        · exact (hcs1 g hg1).mono (Nat.le_trans hn2 hn3) (hAg2.trans (hAg3.mono hn2))
        · exact (hcs2 g hg2).mono hn3 hAg3
      · exact hcs3 g hg3

private theorem symFoldrTree_sound {sig : PrimSig} (sps : SymPrimSig sig) {ρ : String → Type}
    {τ σ : RTy sig} {sf : SymVal sps ρ (.arr τ (.arr σ σ))} {f : SemTy ρ τ → SemTy ρ σ → SemTy ρ σ}
    {sz : SymVal sps ρ σ} {z : SemTy ρ σ} :
    ∀ (t : SymTree (List (SymVal sps ρ τ))) (xs : List (SemTy ρ τ)) (n : Nat) (env : SymValEnv),
      SymVal.Rel n env sf f → SymVal.Rel n env sz z →
      SymTree.Rel n env (ListRel (SymVal.Rel n env)) t xs →
      let (r, cs, n') := symFoldrTree sps sf sz t n
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        SymVal.Rel n' env' r (xs.foldr f z)
  | .leaf sxs, xs, n, env, hfR, hzR, hxsR => symFoldrList_sound sxs xs n env hfR hzR hxsR
  | .branch c l r, xs, n, env, hfR, hzR, ⟨hc, hr⟩ =>
      symBranch_sound sps c _ _ n env _ (c.eval env) hc
        (fun hct => symFoldrTree_sound sps l xs n env hfR hzR (by simpa [hct] using hr))
        (fun m hm hcf =>
          have hrr : SymTree.Rel n env (ListRel (SymVal.Rel n env)) r xs := by simpa [hcf] using hr
          symFoldrTree_sound sps r xs m env
            (SymVal.Rel.mono hm (AgreesBelow.refl n env) hfR)
            (SymVal.Rel.mono hm (AgreesBelow.refl n env) hzR)
            (symTree_rel_mono hm (AgreesBelow.refl n env)
              (listRel_mono (SymVal.Rel.mono hm (AgreesBelow.refl n env))) hrr))

private theorem symTree_map_cons_rel {sig : PrimSig} {sps : SymPrimSig sig} {ρ : String → Type}
    {τ : RTy sig} {n : Nat} {env : SymValEnv} {sh : SymVal sps ρ τ} {v : SemTy ρ τ}
    (hh : SymVal.Rel n env sh v) :
    ∀ {st : SymTree (List (SymVal sps ρ τ))} {vs : List (SemTy ρ τ)},
      SymTree.Rel n env (ListRel (SymVal.Rel n env)) st vs →
      SymTree.Rel n env (ListRel (SymVal.Rel n env)) (st.map (sh :: ·)) (v :: vs)
  | .leaf _, _, hr => .cons hh hr
  | .branch c _ _, _, ⟨hc, hr⟩ =>
      ⟨hc, by cases hcv : c.eval env <;> simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;>
              exact symTree_map_cons_rel hh hr⟩

private theorem liftGuards {n1 n2 : Nat} {e1 e2 : SymValEnv} {cs1 cs2 : List SymBool}
    (hle : n1 ≤ n2) (hAg : AgreesBelow n1 e1 e2)
    (h1 : ∀ g ∈ cs1, StableTrue n1 e1 g) (h2 : ∀ g ∈ cs2, StableTrue n2 e2 g) :
    ∀ g ∈ cs1 ++ cs2, StableTrue n2 e2 g := fun g hg =>
  (List.mem_append.mp hg).elim (fun hx => (h1 g hx).mono hle hAg) (h2 g)

/-- Fundamental Lemma of Certified Symbolic Evaluation (`symDenote_sound`). -/
theorem symDenote_sound {sig : PrimSig} (sps : SymPrimSig sig) {pol : BoundaryPolicy}
    {m : Mod} {ρ : String → Type} :
    ∀ {Γ τ} (t : Term sig pol m Γ τ) (sγ : SymEnv sps ρ Γ) (γ : SemEnv ρ Γ)
      (n : Nat) (env : SymValEnv),
      SymEnv.Rel n env sγ γ →
      let (sv, cs, n') := symDenote sps t sγ n
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
        (∀ g ∈ cs, StableTrue n' env' g) ∧
        SymVal.Rel n' env' sv (denote (ρ := ρ) t γ)
  | _, _, .litInt k, _, _, n, env, _ =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e' _ => LinExpr.eval_constOf e'.ints k⟩
  | _, _, .litBool _, _, _, n, env, _ =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | _, _, .lit c, _, _, n, env, _ =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e' _ => sps.symLit_spec c e'⟩
  | _, _, .prim1 op e, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps e sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases sps.symOp1_spec op _ _ _ env1 hr1 with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      exact ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs1 hcs2, hr2⟩
  | _, _, .prim2 op e1 e2, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps e1 sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps e2 sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR) with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      rcases sps.symOp2_spec op _ _ _ _ _ env2 (SymVal.Rel.mono hn2 hAg2 hr1) hr2 with ⟨hn3, env3, hAg3, hcs3, hr3⟩
      exact ⟨Nat.le_trans hn1 (Nat.le_trans hn2 hn3), env3,
        hAg1.trans ((hAg2.trans (hAg3.mono hn2)).mono hn1),
        liftGuards hn3 hAg3 (liftGuards hn2 hAg2 hcs1 hcs2) hcs3, hr3⟩
  | _, _, .pred1 op e, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps e sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases sps.symPred1_spec op _ _ _ env1 hr1 with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      exact ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs1 hcs2, hr2⟩
  | _, _, .pred2 op e1 e2, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps e1 sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps e2 sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR) with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      rcases sps.symPred2_spec op _ _ _ _ _ env2 (SymVal.Rel.mono hn2 hAg2 hr1) hr2 with ⟨hn3, env3, hAg3, hcs3, hr3⟩
      exact ⟨Nat.le_trans hn1 (Nat.le_trans hn2 hn3), env3,
        hAg1.trans ((hAg2.trans (hAg3.mono hn2)).mono hn1),
        liftGuards hn3 hAg3 (liftGuards hn2 hAg2 hcs1 hcs2) hcs3, hr3⟩
  | _, _, .addInt e1 e2, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps e1 sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps e2 sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR) with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      exact ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs1 hcs2,
        fun e' hA => by rw [LinExpr.eval_add, hr1 e' (hAg2.trans (hA.mono hn2)), hr2 e' hA]⟩
  | _, _, .eqInt e1 e2, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps e1 sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps e2 sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR) with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      exact ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs1 hcs2,
        fun e' hA => by rw [eval_eqLin, hr1 e' (hAg2.trans (hA.mono hn2)), hr2 e' hA]⟩
  | _, _, .ltInt e1 e2, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps e1 sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps e2 sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR) with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      exact ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs1 hcs2,
        fun e' hA => by rw [eval_ltLin, hr1 e' (hAg2.trans (hA.mono hn2)), hr2 e' hA]⟩
  | _, _, .var x, _, _, n, env, hR =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), symLookup_rel x hR⟩
  | _, _, .pair e1 e2, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps e1 sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps e2 sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR) with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      exact ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs1 hcs2,
        ⟨SymVal.Rel.mono hn2 hAg2 hr1, hr2⟩⟩
  | _, _, .fst e, sγ, γ, n, env, hR => by
      rcases symDenote_sound sps e sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      exact ⟨hn1, env1, hAg1, hcs1, hr1.1⟩
  | _, _, .snd e, sγ, γ, n, env, hR => by
      rcases symDenote_sound sps e sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      exact ⟨hn1, env1, hAg1, hcs1, hr1.2⟩
  | _, _, .inl e, sγ, γ, n, env, hR => by dsimp [symDenote, denote]; exact symDenote_sound sps e sγ γ n env hR
  | _, _, .inr e, sγ, γ, n, env, hR => by dsimp [symDenote, denote]; exact symDenote_sound sps e sγ γ n env hR
  | _, _, .caseSum e l r, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps e sγ γ n env hR with ⟨hn1, env1, hAg1, hcs0, hr0⟩
      rcases symCaseSum_sound sps _ env1
        (fun sa k => symDenote sps l (sa, sγ) k) (fun sb k => symDenote sps r (sb, sγ) k)
        (fun a => denote (ρ := ρ) l (a, γ)) (fun b => denote (ρ := ρ) r (b, γ))
        (fun sa a k hk hra => symDenote_sound sps l (sa, sγ) (a, γ) k env1 ⟨hra, SymEnv.Rel.mono (Nat.le_trans hn1 hk) hAg1 hR⟩)
        (fun sb b k hk hrb => symDenote_sound sps r (sb, sγ) (b, γ) k env1 ⟨hrb, SymEnv.Rel.mono (Nat.le_trans hn1 hk) hAg1 hR⟩)
        _ (denote (ρ := ρ) e γ) _ (Nat.le_refl _) hr0 with ⟨hn2, env2, hAg2, hcsR, hrR⟩
      exact ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs0 hcsR, hrR⟩
  | _, _, .nil, _, _, n, env, _ => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), ListRel.nil⟩
  | _, _, .cons hd tl, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps hd sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps tl sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR) with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      exact ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs1 hcs2,
        symTree_map_cons_rel (SymVal.Rel.mono hn2 hAg2 hr1) hr2⟩
  | _, _, .foldr f z xs, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps f sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps z sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR) with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      rcases symDenote_sound sps xs sγ γ _ env2 (SymEnv.Rel.mono (Nat.le_trans hn1 hn2) (hAg1.trans (hAg2.mono hn1)) hR) with
        ⟨hn3, env3, hAg3, hcs3, hr3⟩
      rcases symFoldrTree_sound sps _ _ _ env3
        (SymVal.Rel.mono (Nat.le_trans hn2 hn3) (hAg2.trans (hAg3.mono hn2)) hr1)
        (SymVal.Rel.mono hn3 hAg3 hr2) hr3 with ⟨hn4, env4, hAg4, hcs4, hr4⟩
      exact ⟨Nat.le_trans hn1 (Nat.le_trans hn2 (Nat.le_trans hn3 hn4)),
        env4, hAg1.trans ((hAg2.trans ((hAg3.trans (hAg4.mono hn3)).mono hn2)).mono hn1),
        liftGuards hn4 hAg4 (liftGuards hn3 hAg3 (liftGuards hn2 hAg2 hcs1 hcs2) hcs3) hcs4, hr4⟩
  | _, _, .lam body, sγ, γ, n, env, hR =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h),
       fun k hk env' hAg sx x hrx => symDenote_sound sps body (sx, sγ) (x, γ) k env' ⟨hrx, SymEnv.Rel.mono hk hAg hR⟩⟩
  | _, _, .app f a, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps f sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps a sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR) with ⟨hn2, env2, hAg2, hcs2, hr2⟩
      rcases hr1 _ hn2 env2 hAg2 _ _ hr2 with ⟨hn3, env3, hAg3, hcs3, hr3⟩
      exact ⟨Nat.le_trans hn1 (Nat.le_trans hn2 hn3), env3,
        hAg1.trans ((hAg2.trans (hAg3.mono hn2)).mono hn1),
        liftGuards hn3 hAg3 (liftGuards hn2 hAg2 hcs1 hcs2) hcs3, hr3⟩
  | _, _, .ite c t f, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps c sγ γ n env hR with ⟨hn1, env1, hAg1, hcs0, hr0⟩
      rcases symBranch_sound sps _ (fun k => symDenote sps t sγ k) (fun k => symDenote sps f sγ k)
        _ env1 (if denote (ρ := ρ) c γ then denote (ρ := ρ) t γ else denote (ρ := ρ) f γ)
        (denote (ρ := ρ) c γ) hr0
        (fun hct => by rw [hct]; simp only [↓reduceIte]; exact symDenote_sound sps t sγ γ _ env1 (SymEnv.Rel.mono hn1 hAg1 hR))
        (fun k hk hcf => by rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact symDenote_sound sps f sγ γ k env1 (SymEnv.Rel.mono (Nat.le_trans hn1 hk) hAg1 hR)) with
        ⟨hn2, env2, hAg2, hcsB, hrB⟩
      exact ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs0 hcsB, hrB⟩
  | _, .box _ τ, .wrap _ _ e, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]; exact symDenote_sound sps (τ := τ) e sγ γ n env hR
  | _, .sum (.box tag τ) .bool, .trySeal _ _ p e, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]
      rcases symDenote_sound sps (τ := τ) e sγ γ n env hR with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      rcases symDenote_sound sps p ((symDenote sps (τ := τ) e sγ n).1, ()) (denote (ρ := ρ) (τ := τ) e γ, ()) _ env1 ⟨hr1, trivial⟩ with
        ⟨hn2, env2, hAg2, hcs2, hr2⟩
      have hr1' := SymVal.Rel.mono hn2 hAg2 hr1
      refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), liftGuards hn2 hAg2 hcs1 hcs2, ?_⟩
      let n2 := (symDenote sps p ((symDenote sps (τ := τ) e sγ n).1, ()) (symDenote sps (τ := τ) e sγ n).2.2).2.2
      have hMk : ∀ (sp : SymBool) (b : Bool),
          (∀ e', AgreesBelow n2 env2 e' → sp.eval e' = b) →
          SymVal.Rel (τ := .sum (.box tag τ) .bool) n2 env2
            (SymSum.mkBranch sp (.inl (symDenote sps (τ := τ) e sγ n).1) (.inr (.const false)))
            (if b then Sum.inl (denote (ρ := ρ) (τ := τ) e γ) else Sum.inr false) := by
        intro sp b hsp
        have hb0 : sp.eval env2 = b := hsp env2 (AgreesBelow.refl n2 env2)
        cases sp with
        | const bc =>
          cases bc
          · rw [← hb0]; exact fun _ _ => rfl
          · rw [← hb0]; exact hr1'
        | _ =>
          refine ⟨fun e' hA => (hsp e' hA).trans hb0.symm, ?_⟩
          rw [hb0]; cases b
          · exact fun _ _ => rfl
          · exact hr1'
      exact hMk _ _ hr2
  | _, τ, .unwrap tag _ e, sγ, γ, n, env, hR => by
      dsimp [symDenote, denote]; exact symDenote_sound sps (τ := .box tag τ) e sγ γ n env hR

/-! ## 7. Unit-Propagating Guarded Boolean Refutation (`symCheckGuardedBool`) -/

private def evalKnown (atoms : List SymAtom) : SymBool → Option Bool
  | .const b   => some b
  | .atom a    =>
      if a ∈ atoms then some true
      else if a.negate ∈ atoms then some false
      else none
  | .not x     => (evalKnown atoms x).map (!·)
  | .and x y   =>
      match evalKnown atoms x with
      | some false => some false
      | some true  => evalKnown atoms y
      | none =>
          match evalKnown atoms y with
          | some false => some false
          | _          => none
  | .or x y    =>
      match evalKnown atoms x with
      | some true  => some true
      | some false => evalKnown atoms y
      | none =>
          match evalKnown atoms y with
          | some true => some true
          | _         => none
  | .ite c t e =>
      match evalKnown atoms c with
      | some true  => evalKnown atoms t
      | some false => evalKnown atoms e
      | none       => none

private theorem evalKnown_sound (atoms : List SymAtom) (env : SymValEnv)
    (hA : ∀ a ∈ atoms, a.holds env) :
    ∀ (b : SymBool) (v : Bool), evalKnown atoms b = some v → b.eval env = v
  | .const _, _, h => by cases h; rfl
  | .atom a, v, h => by
      dsimp [evalKnown] at h
      split at h
      · rename_i hm
        cases h
        exact (SymAtom.evalBool_eq_true_iff env a).mpr (hA a hm)
      · split at h
        · rename_i hnm
          cases h
          have hNeg : a.negate.evalBool env = true :=
            (SymAtom.evalBool_eq_true_iff env a.negate).mpr (hA a.negate hnm)
          rw [SymAtom.evalBool_negate] at hNeg
          cases hv : a.evalBool env <;> simp [SymBool.eval, hv] at hNeg ⊢
        · cases h
  | .not x, v, h => by
      dsimp [evalKnown] at h
      cases hx : evalKnown atoms x with
      | none => simp [hx] at h
      | some vx =>
        simp only [hx, Option.map_some, Option.some.injEq] at h
        subst h
        simp [SymBool.eval, evalKnown_sound atoms env hA x vx hx]
  | .and x y, v, h => by
      dsimp [evalKnown] at h
      cases hx : evalKnown atoms x with
      | some vx =>
        cases vx with
        | false =>
          simp only [hx, Option.some.injEq] at h
          subst h
          simp [SymBool.eval, evalKnown_sound atoms env hA x false hx]
        | true =>
          simp only [hx] at h
          simp [SymBool.eval, evalKnown_sound atoms env hA x true hx,
            evalKnown_sound atoms env hA y v h]
      | none =>
        simp only [hx] at h
        cases hy : evalKnown atoms y with
        | some vy =>
          cases vy with
          | false =>
            simp only [hy, Option.some.injEq] at h
            subst h
            simp [SymBool.eval, evalKnown_sound atoms env hA y false hy]
          | true => simp [hy] at h
        | none => simp [hy] at h
  | .or x y, v, h => by
      dsimp [evalKnown] at h
      cases hx : evalKnown atoms x with
      | some vx =>
        cases vx with
        | true =>
          simp only [hx, Option.some.injEq] at h
          subst h
          simp [SymBool.eval, evalKnown_sound atoms env hA x true hx]
        | false =>
          simp only [hx] at h
          simp [SymBool.eval, evalKnown_sound atoms env hA x false hx,
            evalKnown_sound atoms env hA y v h]
      | none =>
        simp only [hx] at h
        cases hy : evalKnown atoms y with
        | some vy =>
          cases vy with
          | true =>
            simp only [hy, Option.some.injEq] at h
            subst h
            simp [SymBool.eval, evalKnown_sound atoms env hA y true hy]
          | false => simp [hy] at h
        | none => simp [hy] at h
  | .ite c t e, v, h => by
      dsimp [evalKnown] at h
      cases hc : evalKnown atoms c with
      | none => simp [hc] at h
      | some vc =>
        cases vc with
        | true =>
          simp only [hc] at h
          simp [SymBool.eval, evalKnown_sound atoms env hA c true hc,
            evalKnown_sound atoms env hA t v h]
        | false =>
          simp only [hc] at h
          simp [SymBool.eval, evalKnown_sound atoms env hA c false hc,
            evalKnown_sound atoms env hA e v h]

private def extractFirst {α : Type} (pred : α → Bool) : List α → Option (α × List α)
  | []      => none
  | x :: xs =>
      if pred x then some (x, xs)
      else (extractFirst pred xs).map fun (y, rest) => (y, x :: rest)

private theorem extractFirst_sound {α : Type} {pred : α → Bool} :
    ∀ {xs : List α} {y : α} {rest : List α},
      extractFirst pred xs = some (y, rest) →
      y ∈ xs ∧ ∀ z ∈ rest, z ∈ xs
  | [], _, _, h => by cases h
  | x :: xs, y, rest, h => by
      dsimp [extractFirst] at h
      split at h
      · cases h
        exact ⟨List.mem_cons_self .., fun z hz => List.mem_cons_of_mem _ hz⟩
      · cases hRec : extractFirst pred xs with
        | none => simp [hRec] at h
        | some pr =>
          rcases pr with ⟨y0, rest0⟩
          simp only [hRec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases extractFirst_sound hRec with ⟨hy, hrest⟩
          refine ⟨List.mem_cons_of_mem _ hy, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hrest z hz')

private def isReadySplit (atoms : List SymAtom) : Bool × SymBool → Bool
  | (pos, b) =>
      if (evalKnown atoms b).isSome then true
      else match pos, b with
      | true,  .or x y  => (evalKnown atoms x).isSome || (evalKnown atoms y).isSome
      | false, .and x y => (evalKnown atoms x).isSome || (evalKnown atoms y).isSome
      | _,     .ite c _ _ => (evalKnown atoms c).isSome
      | _,     _        => false

private def pickReadySplit (atoms : List SymAtom) (splits : List (Bool × SymBool)) :
    Option ((Bool × SymBool) × List (Bool × SymBool)) :=
  extractFirst (isReadySplit atoms) splits

private theorem pickReadySplit_sound {atoms : List SymAtom} {splits : List (Bool × SymBool)}
    {sp : Bool × SymBool} {rest : List (Bool × SymBool)}
    (h : pickReadySplit atoms splits = some (sp, rest)) :
    sp ∈ splits ∧ ∀ z ∈ rest, z ∈ splits :=
  extractFirst_sound h

private def isBoolVarIteSplit : Bool × SymBool → Bool
  | (_, .ite (.atom (.boolVar _ _)) _ _) => true
  | (_, .ite (.not (.atom (.boolVar _ _))) _ _) => true
  | _ => false

private def isIteSplit : Bool × SymBool → Bool
  | (_, .ite _ _ _) => true
  | _ => false

private def pickBranchSplit (splits : List (Bool × SymBool)) :
    Option ((Bool × SymBool) × List (Bool × SymBool)) :=
  match extractFirst isBoolVarIteSplit splits with
  | some p => some p
  | none =>
      match extractFirst isIteSplit splits with
      | some p => some p
      | none =>
          match splits with
          | []      => none
          | x :: xs => some (x, xs)

private theorem pickBranchSplit_sound {splits : List (Bool × SymBool)}
    {sp : Bool × SymBool} {rest : List (Bool × SymBool)}
    (h : pickBranchSplit splits = some (sp, rest)) :
    sp ∈ splits ∧ ∀ z ∈ rest, z ∈ splits := by
  dsimp [pickBranchSplit] at h
  cases h1 : extractFirst isBoolVarIteSplit splits with
  | some p1 =>
    simp only [h1, Option.some.injEq] at h
    subst h
    exact extractFirst_sound h1
  | none =>
    simp only [h1] at h
    cases h2 : extractFirst isIteSplit splits with
    | some p2 =>
      simp only [h2, Option.some.injEq] at h
      subst h
      exact extractFirst_sound h2
    | none =>
      simp only [h2] at h
      cases splits with
      | nil => cases h
      | cons x xs =>
        cases h
        exact ⟨List.mem_cons_self .., fun z hz => List.mem_cons_of_mem _ hz⟩

private def refuteDFS :
    Nat → Nat → List SymAtom → List (Bool × SymBool) → List (Bool × SymBool) → Option Nat
  | 0, _, _, _, _ => none
  | fuel + 1, budget, atoms, [], splits =>
      match pickReadySplit atoms splits with
      | some ((pos, b), restSplits) =>
          match evalKnown atoms b with
          | some v =>
              if v != pos then some budget
              else refuteDFS fuel budget atoms [] restSplits
          | none =>
            match pos, b with
            | true, .or x y =>
                match evalKnown atoms x, evalKnown atoms y with
                | some true, _ | _, some true => refuteDFS fuel budget atoms [] restSplits
                | some false, _ => refuteDFS fuel budget atoms [(true, y)] restSplits
                | _, some false => refuteDFS fuel budget atoms [(true, x)] restSplits
                | none, none => none
            | false, .and x y =>
                match evalKnown atoms x, evalKnown atoms y with
                | some false, _ | _, some false => refuteDFS fuel budget atoms [] restSplits
                | some true, _ => refuteDFS fuel budget atoms [(false, y)] restSplits
                | _, some true => refuteDFS fuel budget atoms [(false, x)] restSplits
                | none, none => none
            | p, .ite c t e =>
                match evalKnown atoms c with
                | some true  => refuteDFS fuel budget atoms [(p, t)] restSplits
                | some false => refuteDFS fuel budget atoms [(p, e)] restSplits
                | none       => none
            | _, _ => none
      | none =>
          if checkAtomsUnsat atoms then some budget
          else match pickBranchSplit splits with
          | none => none
          | some ((pos, b), restSplits) =>
            if budget == 0 then none
            else match pos, b with
            | true, .or x y =>
                (refuteDFS fuel (budget - 1) atoms [(true, x)] restSplits).bind fun rem =>
                  refuteDFS fuel rem atoms [(false, x), (true, y)] restSplits
            | false, .and x y =>
                (refuteDFS fuel (budget - 1) atoms [(false, x)] restSplits).bind fun rem =>
                  refuteDFS fuel rem atoms [(true, x), (false, y)] restSplits
            | p, .ite c t e =>
                (refuteDFS fuel (budget - 1) atoms [(true, c), (p, t)] restSplits).bind fun rem =>
                  refuteDFS fuel rem atoms [(false, c), (p, e)] restSplits
            | _, _ => none
  | fuel + 1, budget, atoms, (pos, b) :: restWork, splits =>
      match pos, b with
      | true,  .const false => some budget
      | false, .const true  => some budget
      | true,  .const true  => refuteDFS fuel budget atoms restWork splits
      | false, .const false => refuteDFS fuel budget atoms restWork splits
      | p,     .not x       => refuteDFS fuel budget atoms ((!p, x) :: restWork) splits
      | true,  .atom a      =>
          if a.negate ∈ atoms then some budget
          else refuteDFS fuel budget (if a ∈ atoms then atoms else a :: atoms) restWork splits
      | false, .atom a      =>
          let na := a.negate
          if a ∈ atoms then some budget
          else refuteDFS fuel budget (if na ∈ atoms then atoms else na :: atoms) restWork splits
      | true,  .and x y     => refuteDFS fuel budget atoms ((true, x) :: (true, y) :: restWork) splits
      | false, .or x y      => refuteDFS fuel budget atoms ((false, x) :: (false, y) :: restWork) splits
      | p,     other        => refuteDFS fuel budget atoms restWork ((p, other) :: splits)

private theorem refuteDFS_sound :
    ∀ (fuel budget : Nat) (atoms : List SymAtom) (work splits : List (Bool × SymBool)) (rem : Nat),
      refuteDFS fuel budget atoms work splits = some rem →
      ∀ env, (∀ a ∈ atoms, a.holds env) →
             (∀ p ∈ work, p.2.eval env = p.1) →
             (∀ p ∈ splits, p.2.eval env = p.1) → False
  | 0, _, _, _, _, _, h, _, _, _, _ => by cases h
  | fuel + 1, budget, atoms, [], splits, rem, h, env, hA, _, hS => by
      dsimp [refuteDFS] at h
      cases hReady : pickReadySplit atoms splits with
      | some pr =>
        rcases pr with ⟨⟨pos, b⟩, restS⟩
        simp only [hReady] at h
        rcases pickReadySplit_sound hReady with ⟨hMem, hSub⟩
        have hsp : b.eval env = pos := hS (pos, b) hMem
        have hR : ∀ p ∈ restS, p.2.eval env = p.1 := fun p hp => hS p (hSub p hp)
        cases hEvB : evalKnown atoms b with
        | some v =>
          simp only [hEvB] at h
          have hv : b.eval env = v := evalKnown_sound atoms env hA b v hEvB
          split at h
          · rename_i hne
            rw [hv] at hsp
            cases v <;> cases pos <;> simp at hsp hne
          · exact refuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
        | none =>
          simp only [hEvB] at h
          cases pos <;> cases b <;> try cases h
          · rename_i x y
            cases hx : evalKnown atoms x with
            | some vx =>
              cases vx with
              | false =>
                simp only [hx] at h
                exact refuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
              | true =>
                have hxt : x.eval env = true := evalKnown_sound atoms env hA x true hx
                have hyf : y.eval env = false := by simp [SymBool.eval, hxt] at hsp; exact hsp
                cases hy : evalKnown atoms y with
                | some vy =>
                  cases vy with
                  | false =>
                    simp only [hx, hy] at h
                    exact refuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
                  | true =>
                    simp only [hx, hy] at h
                    exact refuteDFS_sound fuel budget atoms [(false, y)] restS rem h env hA (by simp [hyf]) hR
                | none =>
                  simp only [hx, hy] at h
                  exact refuteDFS_sound fuel budget atoms [(false, y)] restS rem h env hA (by simp [hyf]) hR
            | none =>
              cases hy : evalKnown atoms y with
              | some vy =>
                cases vy with
                | false =>
                  simp only [hx, hy] at h
                  exact refuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
                | true =>
                  have hyt : y.eval env = true := evalKnown_sound atoms env hA y true hy
                  have hxf : x.eval env = false := by simp [SymBool.eval, hyt] at hsp; exact hsp
                  simp only [hx, hy] at h
                  exact refuteDFS_sound fuel budget atoms [(false, x)] restS rem h env hA (by simp [hxf]) hR
              | none => simp [hx, hy] at h
          · rename_i c t e
            cases hc : evalKnown atoms c with
            | none => simp [hc] at h
            | some vc =>
              have hcv : c.eval env = vc := evalKnown_sound atoms env hA c vc hc
              cases vc with
              | true =>
                simp only [hc] at h
                have htf : t.eval env = false := by simp [SymBool.eval, hcv] at hsp; exact hsp
                exact refuteDFS_sound fuel budget atoms [(false, t)] restS rem h env hA (by simp [htf]) hR
              | false =>
                simp only [hc] at h
                have hef : e.eval env = false := by simp [SymBool.eval, hcv] at hsp; exact hsp
                exact refuteDFS_sound fuel budget atoms [(false, e)] restS rem h env hA (by simp [hef]) hR
          · rename_i x y
            cases hx : evalKnown atoms x with
            | some vx =>
              cases vx with
              | true =>
                simp only [hx] at h
                exact refuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
              | false =>
                have hxf : x.eval env = false := evalKnown_sound atoms env hA x false hx
                have hyt : y.eval env = true := by simp [SymBool.eval, hxf] at hsp; exact hsp
                cases hy : evalKnown atoms y with
                | some vy =>
                  cases vy with
                  | true =>
                    simp only [hx, hy] at h
                    exact refuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
                  | false =>
                    simp only [hx, hy] at h
                    exact refuteDFS_sound fuel budget atoms [(true, y)] restS rem h env hA (by simp [hyt]) hR
                | none =>
                  simp only [hx, hy] at h
                  exact refuteDFS_sound fuel budget atoms [(true, y)] restS rem h env hA (by simp [hyt]) hR
            | none =>
              cases hy : evalKnown atoms y with
              | some vy =>
                cases vy with
                | true =>
                  simp only [hx, hy] at h
                  exact refuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
                | false =>
                  have hyf : y.eval env = false := evalKnown_sound atoms env hA y false hy
                  have hxt : x.eval env = true := by simp [SymBool.eval, hyf] at hsp; exact hsp
                  simp only [hx, hy] at h
                  exact refuteDFS_sound fuel budget atoms [(true, x)] restS rem h env hA (by simp [hxt]) hR
              | none => simp [hx, hy] at h
          · rename_i c t e
            cases hc : evalKnown atoms c with
            | none => simp [hc] at h
            | some vc =>
              have hcv : c.eval env = vc := evalKnown_sound atoms env hA c vc hc
              cases vc with
              | true =>
                simp only [hc] at h
                have htt : t.eval env = true := by simp [SymBool.eval, hcv] at hsp; exact hsp
                exact refuteDFS_sound fuel budget atoms [(true, t)] restS rem h env hA (by simp [htt]) hR
              | false =>
                simp only [hc] at h
                have het : e.eval env = true := by simp [SymBool.eval, hcv] at hsp; exact hsp
                exact refuteDFS_sound fuel budget atoms [(true, e)] restS rem h env hA (by simp [het]) hR
      | none =>
        simp only [hReady] at h
        cases hu : checkAtomsUnsat atoms with
        | true => exact checkAtomsUnsat_sound atoms hu env hA
        | false =>
          simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
          cases hPick : pickBranchSplit splits with
          | none => simp [hPick] at h
          | some pr =>
            rcases pr with ⟨⟨pos, b⟩, restS⟩
            simp only [hPick] at h
            cases hb0 : (budget == 0) with
            | true => simp [hb0] at h
            | false =>
              simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
              rcases pickBranchSplit_sound hPick with ⟨hMem, hSub⟩
              have hsp : b.eval env = pos := hS (pos, b) hMem
              have hR : ∀ p ∈ restS, p.2.eval env = p.1 := fun p hp => hS p (hSub p hp)
              cases pos <;> cases b <;> try cases h
              · rename_i x y
                cases h1 : refuteDFS fuel (budget - 1) atoms [(false, x)] restS with
                | none => simp [h1] at h
                | some r1 =>
                  simp only [h1, Option.bind_some] at h
                  cases hx : x.eval env
                  · exact refuteDFS_sound fuel (budget - 1) atoms [(false, x)] restS r1 h1 env hA (by simp [hx]) hR
                  · have hy : y.eval env = false := by simp [SymBool.eval, hx] at hsp; exact hsp
                    exact refuteDFS_sound fuel r1 atoms [(true, x), (false, y)] restS rem h env hA (by simp [hx, hy]) hR
              · rename_i c t e
                cases h1 : refuteDFS fuel (budget - 1) atoms [(true, c), (false, t)] restS with
                | none => simp [h1] at h
                | some r1 =>
                  simp only [h1, Option.bind_some] at h
                  cases hc : c.eval env
                  · have he : e.eval env = false := by simp [SymBool.eval, hc] at hsp; exact hsp
                    exact refuteDFS_sound fuel r1 atoms [(false, c), (false, e)] restS rem h env hA (by simp [hc, he]) hR
                  · have ht : t.eval env = false := by simp [SymBool.eval, hc] at hsp; exact hsp
                    exact refuteDFS_sound fuel (budget - 1) atoms [(true, c), (false, t)] restS r1 h1 env hA (by simp [hc, ht]) hR
              · rename_i x y
                cases h1 : refuteDFS fuel (budget - 1) atoms [(true, x)] restS with
                | none => simp [h1] at h
                | some r1 =>
                  simp only [h1, Option.bind_some] at h
                  cases hx : x.eval env
                  · have hy : y.eval env = true := by simp [SymBool.eval, hx] at hsp; exact hsp
                    exact refuteDFS_sound fuel r1 atoms [(false, x), (true, y)] restS rem h env hA (by simp [hx, hy]) hR
                  · exact refuteDFS_sound fuel (budget - 1) atoms [(true, x)] restS r1 h1 env hA (by simp [hx]) hR
              · rename_i c t e
                cases h1 : refuteDFS fuel (budget - 1) atoms [(true, c), (true, t)] restS with
                | none => simp [h1] at h
                | some r1 =>
                  simp only [h1, Option.bind_some] at h
                  cases hc : c.eval env
                  · have he : e.eval env = true := by simp [SymBool.eval, hc] at hsp; exact hsp
                    exact refuteDFS_sound fuel r1 atoms [(false, c), (true, e)] restS rem h env hA (by simp [hc, he]) hR
                  · have ht : t.eval env = true := by simp [SymBool.eval, hc] at hsp; exact hsp
                    exact refuteDFS_sound fuel (budget - 1) atoms [(true, c), (true, t)] restS r1 h1 env hA (by simp [hc, ht]) hR
  | fuel + 1, budget, atoms, (pos, b) :: restW, splits, rem, h, env, hA, hW, hS => by
      have hH := hW (pos, b) (List.mem_cons_self ..)
      have hT : ∀ p ∈ restW, p.2.eval env = p.1 := fun p hp => hW p (List.mem_cons_of_mem _ hp)
      dsimp [refuteDFS] at h
      cases pos <;> cases b
      · rename_i v; cases v
        · exact refuteDFS_sound fuel budget atoms restW splits rem h env hA hT hS
        · simp [SymBool.eval] at hH
      · rename_i a
        dsimp only at h
        split at h
        · rename_i haIn
          have hat : a.evalBool env = true := (SymAtom.evalBool_eq_true_iff env a).mpr (hA a haIn)
          simp [SymBool.eval, hat] at hH
        · have hna : a.negate.holds env := by
            rw [← SymAtom.evalBool_eq_true_iff, SymAtom.evalBool_negate]
            simp [SymBool.eval] at hH
            simp [hH]
          exact refuteDFS_sound fuel budget _ restW splits rem h env
            (by split; exact hA; intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hna; exact hA x hx') hT hS
      · rename_i x
        have hx : x.eval env = true := by simp [SymBool.eval] at hH; exact hH
        exact refuteDFS_sound fuel budget atoms ((true, x) :: restW) splits rem h env hA
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact hT p hp') hS
      · exact refuteDFS_sound fuel budget atoms restW ((false, _) :: splits) rem h env hA hT
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hH; exact hS p hp')
      · rename_i x y
        simp only [SymBool.eval, Bool.or_eq_false_iff] at hH
        exact refuteDFS_sound fuel budget atoms ((false, x) :: (false, y) :: restW) splits rem h env hA
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp1
            · exact hH.1
            · rcases List.mem_cons.mp hp1 with rfl | hp2
              · exact hH.2
              · exact hT p hp2) hS
      · exact refuteDFS_sound fuel budget atoms restW ((false, _) :: splits) rem h env hA hT
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hH; exact hS p hp')
      · rename_i v; cases v
        · simp [SymBool.eval] at hH
        · exact refuteDFS_sound fuel budget atoms restW splits rem h env hA hT hS
      · rename_i a
        dsimp only at h
        split at h
        · rename_i hnaIn
          have hna : a.negate.evalBool env = true :=
            (SymAtom.evalBool_eq_true_iff env a.negate).mpr (hA a.negate hnaIn)
          rw [SymAtom.evalBool_negate] at hna
          simp [SymBool.eval] at hH
          rw [hH] at hna
          cases hna
        · have ha : a.holds env := (SymAtom.evalBool_eq_true_iff env a).mp hH
          exact refuteDFS_sound fuel budget _ restW splits rem h env
            (by split; exact hA; intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hA x hx') hT hS
      · rename_i x
        have hx : x.eval env = false := by simp [SymBool.eval] at hH; exact hH
        exact refuteDFS_sound fuel budget atoms ((false, x) :: restW) splits rem h env hA
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact hT p hp') hS
      · rename_i x y
        simp only [SymBool.eval, Bool.and_eq_true] at hH
        exact refuteDFS_sound fuel budget atoms ((true, x) :: (true, y) :: restW) splits rem h env hA
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp1
            · exact hH.1
            · rcases List.mem_cons.mp hp1 with rfl | hp2
              · exact hH.2
              · exact hT p hp2) hS
      · exact refuteDFS_sound fuel budget atoms restW ((true, _) :: splits) rem h env hA hT
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hH; exact hS p hp')
      · exact refuteDFS_sound fuel budget atoms restW ((true, _) :: splits) rem h env hA hT
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hH; exact hS p hp')

private def symCheckFuel (guards : List SymBool) (goal : SymBool) (maxBranches : Nat) : Nat :=
  let sz := goal.size + guards.foldl (fun acc g => acc + g.size) 0
  (maxBranches * 2 + 2) * (sz * 4 + 16) + 256

/-- Certified unit-propagating guarded boolean validity checker backed by `checkAtomsUnsat_sound`. -/
def symCheckGuardedBool (guards : List SymBool) (goal : SymBool) (maxBranches : Nat := 128) : Bool :=
  (refuteDFS (symCheckFuel guards goal maxBranches) maxBranches []
    ((false, goal) :: guards.map (true, ·)) []).isSome

theorem symCheckGuardedBool_sound (guards : List SymBool) (goal : SymBool) (maxBranches : Nat)
    (h : symCheckGuardedBool guards goal maxBranches = true) :
    ∀ env, (∀ g ∈ guards, g.eval env = true) → goal.eval env = true := by
  intro env hGs; dsimp [symCheckGuardedBool] at h
  cases hg : goal.eval env with
  | true => rfl
  | false =>
    exfalso
    cases hr : refuteDFS (symCheckFuel guards goal maxBranches) maxBranches []
        ((false, goal) :: guards.map (true, ·)) [] with
    | none => simp [hr] at h
    | some rem =>
      exact refuteDFS_sound (symCheckFuel guards goal maxBranches) maxBranches [] _ [] rem hr env
        (fun _ hm => nomatch hm)
        (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hg
          · rcases List.mem_map.mp hp' with ⟨g, hgm, rfl⟩; exact hGs g hgm)
        (fun _ hm => nomatch hm)

/-! ## 8. Fresh Symbolic Environments, `PathFrame` Evaluator, & O(n) DAG Evaluator -/

def symFreshVal {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type) :
    (τ : RTy sig) → Nat → Option (SymVal sps ρ τ × Nat)
  | .int,      n => some (LinExpr.var n, n + 1)
  | .bool,     n => some (.atom (.boolVar n true), n + 1)
  | .base b,   n => sps.freshBase b n
  | .pair a b, n =>
      (symFreshVal sps ρ a n).bind fun (sa, n1) =>
        (symFreshVal sps ρ b n1).map fun (sb, n2) => ((sa, sb), n2)
  | .sum a b,  n =>
      let tag := SymBool.atom (.boolVar n true)
      (symFreshVal sps ρ a (n + 1)).bind fun (sa, n1) =>
        (symFreshVal sps ρ b n1).map fun (sb, n2) => (.branch tag (.inl sa) (.inr sb), n2)
  | .box _ a,  n => symFreshVal sps ρ a n
  | .tvar _, _ | .list _, _ | .arr _ _, _ => none

theorem symFreshVal_sound {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type) :
    ∀ (τ : RTy sig) (n : Nat) (sv : SymVal sps ρ τ) (n' : Nat),
      symFreshVal sps ρ τ n = some (sv, n') →
      n ≤ n' ∧ ∀ (v : SemTy ρ τ) (env : SymValEnv),
        ∃ env', AgreesBelow n env env' ∧ SymVal.Rel n' env' sv v
  | .int, n, _, _, h => by
      cases h
      exact ⟨Nat.le_succ n, fun v env => ⟨env.setInt n v, AgreesBelow_setInt env n v, fun e' hA => by
        rw [LinExpr.eval_var, ← hA.1 n (Nat.lt_succ_self n)]; simp [SymValEnv.setInt]⟩⟩
  | .bool, n, _, _, h => by
      cases h
      exact ⟨Nat.le_succ n, fun v env => ⟨env.setBool n v, AgreesBelow_setBool env n v, fun e' hA => by
        have hb := (hA.2.2 n (Nat.lt_succ_self n)).symm
        cases v <;> simp [SymBool.eval, SymAtom.evalBool, hb, SymValEnv.setBool]⟩⟩
  | .base b, n, sv, n', h => sps.freshBase_spec b n sv n' h
  | .pair a b, n, sv, n', h => by
      dsimp [symFreshVal] at h
      cases ha : symFreshVal sps ρ a n with
      | none => simp [ha] at h
      | some pa =>
        rcases pa with ⟨sa, n1⟩; simp only [ha, Option.bind_some] at h
        cases hb : symFreshVal sps ρ b n1 with
        | none => simp [hb] at h
        | some pb =>
          rcases pb with ⟨sb, n2⟩; simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hA := symFreshVal_sound sps ρ a n sa n1 ha
          have hB := symFreshVal_sound sps ρ b n1 sb n2 hb
          refine ⟨Nat.le_trans hA.1 hB.1, fun (va, vb) env => ?_⟩
          rcases hA.2 va env with ⟨env1, hAg1, hrA⟩
          rcases hB.2 vb env1 with ⟨env2, hAg2, hrB⟩
          exact ⟨env2, hAg1.trans (hAg2.mono hA.1), ⟨SymVal.Rel.mono hB.1 hAg2 hrA, hrB⟩⟩
  | .sum a b, n, sv, n', h => by
      dsimp [symFreshVal] at h
      cases ha : symFreshVal sps ρ a (n + 1) with
      | none => simp [ha] at h
      | some pa =>
        rcases pa with ⟨sa, n1⟩; simp only [ha, Option.bind_some] at h
        cases hb : symFreshVal sps ρ b n1 with
        | none => simp [hb] at h
        | some pb =>
          rcases pb with ⟨sb, n2⟩; simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hA := symFreshVal_sound sps ρ a (n + 1) sa n1 ha
          have hB := symFreshVal_sound sps ρ b n1 sb n2 hb
          have hlt2 : n < n2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans hA.1 hB.1)
          refine ⟨Nat.le_of_lt hlt2, fun v env => ?_⟩
          cases v with
          | inl va =>
            rcases hA.2 va (env.setBool n true) with ⟨env1, hAg1, hrA⟩
            have ht1 : env1.bools n = true := (hAg1.2.2 n (Nat.lt_succ_self n)).symm.trans (by simp [SymValEnv.setBool])
            refine ⟨env1, (AgreesBelow_setBool env n true).trans (hAg1.mono (Nat.le_succ n)), ?_⟩
            refine ⟨fun e' hA2 => by simp [SymBool.eval, SymAtom.evalBool, ← hA2.2.2 n hlt2, ht1], ?_⟩
            simp [SymBool.eval, SymAtom.evalBool, ht1, SymSum.Rel, SymVal.Rel.mono hB.1 (AgreesBelow.refl n1 env1) hrA]
          | inr vb =>
            rcases hB.2 vb (env.setBool n false) with ⟨env1, hAg1, hrB⟩
            have hlt1 : n < n1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hA.1
            have hf1 : env1.bools n = false := (hAg1.2.2 n hlt1).symm.trans (by simp [SymValEnv.setBool])
            refine ⟨env1, (AgreesBelow_setBool env n false).trans (hAg1.mono (Nat.le_of_lt hlt1)), ?_⟩
            refine ⟨fun e' hA2 => by simp [SymBool.eval, SymAtom.evalBool, ← hA2.2.2 n hlt2, hf1], ?_⟩
            simp [SymBool.eval, SymAtom.evalBool, hf1, SymSum.Rel, hrB]
  | .box _ a, n, sv, n', h => symFreshVal_sound sps ρ a n sv n' h
  | .tvar _, _, _, _, h | .list _, _, _, _, h | .arr _ _, _, _, _, h => by cases h

def symFreshEnv {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type) :
    (Γ : List (RTy sig)) → Nat → Option (SymEnv sps ρ Γ × Nat)
  | [],     n => some ((), n)
  | τ :: Γ, n =>
      (symFreshVal sps ρ τ n).bind fun (sv, n1) =>
        (symFreshEnv sps ρ Γ n1).map fun (sγ, n2) => ((sv, sγ), n2)

theorem symFreshEnv_sound {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type) :
    ∀ (Γ : List (RTy sig)) (n : Nat) (sγ : SymEnv sps ρ Γ) (n' : Nat),
      symFreshEnv sps ρ Γ n = some (sγ, n') →
      n ≤ n' ∧ ∀ (γ : SemEnv ρ Γ) (env : SymValEnv),
        ∃ env', AgreesBelow n env env' ∧ SymEnv.Rel n' env' sγ γ
  | [], n, (), _, h => by cases h; exact ⟨Nat.le_refl n, fun () env => ⟨env, AgreesBelow.refl n env, trivial⟩⟩
  | τ :: Γ, n, _, _, h => by
      dsimp [symFreshEnv] at h
      cases hv : symFreshVal sps ρ τ n with
      | none => simp [hv] at h
      | some pv =>
        rcases pv with ⟨sv, n1⟩; simp only [hv, Option.bind_some] at h
        cases hΓ : symFreshEnv sps ρ Γ n1 with
        | none => simp [hΓ] at h
        | some pΓ =>
          rcases pΓ with ⟨sR, n2⟩; simp only [hΓ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have h1 := symFreshVal_sound sps ρ τ n sv n1 hv
          have h2 := symFreshEnv_sound sps ρ Γ n1 sR n2 hΓ
          refine ⟨Nat.le_trans h1.1 h2.1, fun (v, γ) env => ?_⟩
          rcases h1.2 v env with ⟨env1, hAg1, hr1⟩
          rcases h2.2 γ env1 with ⟨env2, hAg2, hr2⟩
          exact ⟨env2, hAg1.trans (hAg2.mono h1.1), ⟨SymVal.Rel.mono h2.1 hAg2 hr1, hr2⟩⟩

def SymSum.extractInl {A B : Type} : SymSum A B → List (List SymBool × A)
  | .inl a        => [([], a)]
  | .inr _        => []
  | .branch c t e =>
      (t.extractInl.map fun (gs, a) => (c :: gs, a)) ++
      (e.extractInl.map fun (gs, a) => (SymBool.mkNot c :: gs, a))

def SymSum.extractInr {A B : Type} : SymSum A B → List (List SymBool × B)
  | .inl _        => []
  | .inr b        => [([], b)]
  | .branch c t e =>
      (t.extractInr.map fun (gs, b) => (c :: gs, b)) ++
      (e.extractInr.map fun (gs, b) => (SymBool.mkNot c :: gs, b))

private theorem symSum_extractInl_sound {A B α β : Type} {n : Nat} {env : SymValEnv}
    {RA : A → α → Prop} {RB : B → β → Prop} :
    ∀ (s : SymSum A B) (x : α), SymSum.Rel n env RA RB s (.inl x) →
      ∃ p ∈ s.extractInl, (∀ g ∈ p.1, StableTrue n env g) ∧ RA p.2 x
  | .inl a, _, hr => ⟨([], a), List.mem_cons_self .., (fun _ h => nomatch h), hr⟩
  | .inr _, _, hr => False.elim hr
  | .branch c t e, x, ⟨hc, hr⟩ => by
      cases hcv : c.eval env with
      | true =>
        simp only [hcv, ↓reduceIte] at hr
        rcases symSum_extractInl_sound t x hr with ⟨⟨gs, a⟩, hm, hgs, hra⟩
        exact ⟨(c :: gs, a), List.mem_append_left _ (List.mem_map.mpr ⟨(gs, a), hm, rfl⟩),
          fun g hg => by rcases List.mem_cons.mp hg with rfl | hg'; exact fun e' hA => (hc e' hA).trans hcv; exact hgs g hg', hra⟩
      | false =>
        simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hr
        rcases symSum_extractInl_sound e x hr with ⟨⟨gs, a⟩, hm, hgs, hra⟩
        exact ⟨(SymBool.mkNot c :: gs, a), List.mem_append_right _ (List.mem_map.mpr ⟨(gs, a), hm, rfl⟩),
          fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact fun e' hA => by rw [SymBool.eval_mkNot, hc e' hA, hcv]; rfl
            · exact hgs g hg', hra⟩

private theorem symSum_extractInr_sound {A B α β : Type} {n : Nat} {env : SymValEnv}
    {RA : A → α → Prop} {RB : B → β → Prop} :
    ∀ (s : SymSum A B) (y : β), SymSum.Rel n env RA RB s (.inr y) →
      ∃ p ∈ s.extractInr, (∀ g ∈ p.1, StableTrue n env g) ∧ RB p.2 y
  | .inl _, _, hr => False.elim hr
  | .inr b, _, hr => ⟨([], b), List.mem_cons_self .., (fun _ h => nomatch h), hr⟩
  | .branch c t e, y, ⟨hc, hr⟩ => by
      cases hcv : c.eval env with
      | true =>
        simp only [hcv, ↓reduceIte] at hr
        rcases symSum_extractInr_sound t y hr with ⟨⟨gs, b⟩, hm, hgs, hrb⟩
        exact ⟨(c :: gs, b), List.mem_append_left _ (List.mem_map.mpr ⟨(gs, b), hm, rfl⟩),
          fun g hg => by rcases List.mem_cons.mp hg with rfl | hg'; exact fun e' hA => (hc e' hA).trans hcv; exact hgs g hg', hrb⟩
      | false =>
        simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hr
        rcases symSum_extractInr_sound e y hr with ⟨⟨gs, b⟩, hm, hgs, hrb⟩
        exact ⟨(SymBool.mkNot c :: gs, b), List.mem_append_right _ (List.mem_map.mpr ⟨(gs, b), hm, rfl⟩),
          fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact fun e' hA => by rw [SymBool.eval_mkNot, hc e' hA, hcv]; rfl
            · exact hgs g hg', hrb⟩

structure SymPathBranch {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type)
    (Γ : List (RTy sig)) where
  guards : List SymBool
  senv   : SymEnv sps ρ Γ
  nextId : Nat

private def isTriviallyDead (gs : List SymBool) : Bool := gs.any (· == .const false)

private theorem not_isTriviallyDead_of_stable {n : Nat} {gs : List SymBool} {env : SymValEnv}
    (h : ∀ g ∈ gs, StableTrue n env g) : isTriviallyDead gs = false := by
  cases hd : isTriviallyDead gs with
  | false => rfl
  | true =>
    rcases List.any_eq_true.mp hd with ⟨g, hg, hf⟩
    have hv := (h g hg).eval; rw [eq_of_beq hf] at hv; cases hv

/-- Symbolic `PathFrame` evaluator bounded by `maxBranches` (returns `none` on overflow). -/
def symEvalPath {sig : PrimSig} (sps : SymPrimSig sig) {pol : BoundaryPolicy}
    {m : Mod} {ρ : String → Type} (maxBranches : Nat := 128) :
    ∀ {Γ Δ : List (RTy sig)},
      PathFrame sig pol m Γ Δ → List (SymPathBranch sps ρ Γ) →
      Option (List (SymPathBranch sps ρ Δ))
  | _, _, .nil, bs => if bs.length ≤ maxBranches then some bs else none
  | _, _, .assumeTrue cond rest, bs =>
      let next := (bs.map fun br =>
        let (sc, cs, n1) := symDenote sps cond br.senv br.nextId
        { guards := sc :: cs ++ br.guards, senv := br.senv, nextId := n1 : SymPathBranch sps ρ _ })
        |>.filter fun br => !isTriviallyDead br.guards
      symEvalPath sps maxBranches rest next
  | _, _, .assumeFalse cond rest, bs =>
      let next := (bs.map fun br =>
        let (sc, cs, n1) := symDenote sps cond br.senv br.nextId
        { guards := SymBool.mkNot sc :: cs ++ br.guards, senv := br.senv, nextId := n1 : SymPathBranch sps ρ _ })
        |>.filter fun br => !isTriviallyDead br.guards
      symEvalPath sps maxBranches rest next
  | _, _, .bindLet rhs rest, bs =>
      symEvalPath sps maxBranches rest (bs.map fun br =>
        let (sv, cs, n1) := symDenote sps rhs br.senv br.nextId
        { guards := cs ++ br.guards, senv := (sv, br.senv), nextId := n1 : SymPathBranch sps ρ _ })
  | _, _, .assumeInl scrut rest, bs =>
      let next := (bs.flatMap fun br =>
        let (ss, cs, n1) := symDenote sps scrut br.senv br.nextId
        ss.extractInl.map fun (gs, sa) =>
          { guards := gs ++ cs ++ br.guards, senv := (sa, br.senv), nextId := n1 : SymPathBranch sps ρ _ })
        |>.filter fun br => !isTriviallyDead br.guards
      if next.length ≤ maxBranches then symEvalPath sps maxBranches rest next else none
  | _, _, .assumeInr scrut rest, bs =>
      let next := (bs.flatMap fun br =>
        let (ss, cs, n1) := symDenote sps scrut br.senv br.nextId
        ss.extractInr.map fun (gs, sb) =>
          { guards := gs ++ cs ++ br.guards, senv := (sb, br.senv), nextId := n1 : SymPathBranch sps ρ _ })
        |>.filter fun br => !isTriviallyDead br.guards
      if next.length ≤ maxBranches then symEvalPath sps maxBranches rest next else none

theorem symEvalPath_sound {sig : PrimSig} (sps : SymPrimSig sig) {pol : BoundaryPolicy}
    {m : Mod} {ρ : String → Type} {maxBranches : Nat} :
    ∀ {Γ Δ : List (RTy sig)} (p : PathFrame sig pol m Γ Δ)
      (inB : List (SymPathBranch sps ρ Γ)) (outB : List (SymPathBranch sps ρ Δ)),
      symEvalPath sps maxBranches p inB = some outB →
      ∀ (γ : SemEnv ρ Γ) (δ : SemEnv ρ Δ) (env : SymValEnv),
        evalPath (ρ := ρ) p γ = some δ →
        (∃ br ∈ inB, (∀ g ∈ br.guards, StableTrue br.nextId env g) ∧ SymEnv.Rel br.nextId env br.senv γ) →
        ∃ br' ∈ outB, ∃ env', (∀ g ∈ br'.guards, StableTrue br'.nextId env' g) ∧ SymEnv.Rel br'.nextId env' br'.senv δ
  | _, _, .nil, _, _, hEv, _, _, env, hp, ⟨br, hm, hgs, hrel⟩ => by
      dsimp [symEvalPath] at hEv; split at hEv
      · cases hEv; cases hp; exact ⟨br, hm, env, hgs, hrel⟩
      · cases hEv
  | Γ, _, .assumeTrue cond rest, inB, outB, hEv, γ, δ, env, hp, ⟨br, hbr, hgs, hrel⟩ => by
      dsimp [symEvalPath] at hEv; dsimp [evalPath] at hp
      cases hc : denote (ρ := ρ) cond γ with
      | false => simp [hc] at hp
      | true =>
        simp only [hc, ↓reduceIte] at hp
        rcases symDenote_sound sps cond br.senv γ br.nextId env hrel with ⟨hn1, env1, hAg1, hcs1, hr1⟩
        let br1 : SymPathBranch sps ρ Γ :=
          ⟨(symDenote sps cond br.senv br.nextId).1 :: (symDenote sps cond br.senv br.nextId).2.1 ++ br.guards,
           br.senv, (symDenote sps cond br.senv br.nextId).2.2⟩
        have hgs1 : ∀ g ∈ br1.guards, StableTrue br1.nextId env1 g := fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact fun e' hA => (hr1 e' hA).trans hc
          · exact (List.mem_append.mp hg').elim (hcs1 g) (fun h2 => (hgs g h2).mono hn1 hAg1)
        have hmem1 : br1 ∈ (inB.map (fun b =>
            let (sc, cs, n1) := symDenote sps cond b.senv b.nextId
            { guards := sc :: cs ++ b.guards, senv := b.senv, nextId := n1 : SymPathBranch sps ρ Γ })).filter
            (fun b => !isTriviallyDead b.guards) :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨br, hbr, rfl⟩, by simp [not_isTriviallyDead_of_stable hgs1]⟩
        exact symEvalPath_sound sps rest _ outB hEv γ δ env1 hp ⟨br1, hmem1, hgs1, SymEnv.Rel.mono hn1 hAg1 hrel⟩
  | Γ, _, .assumeFalse cond rest, inB, outB, hEv, γ, δ, env, hp, ⟨br, hbr, hgs, hrel⟩ => by
      dsimp [symEvalPath] at hEv; dsimp [evalPath] at hp
      cases hc : denote (ρ := ρ) cond γ with
      | true => simp [hc] at hp
      | false =>
        simp only [hc, ↓reduceIte] at hp
        rcases symDenote_sound sps cond br.senv γ br.nextId env hrel with ⟨hn1, env1, hAg1, hcs1, hr1⟩
        let br1 : SymPathBranch sps ρ Γ :=
          ⟨SymBool.mkNot (symDenote sps cond br.senv br.nextId).1 :: (symDenote sps cond br.senv br.nextId).2.1 ++ br.guards,
           br.senv, (symDenote sps cond br.senv br.nextId).2.2⟩
        have hgs1 : ∀ g ∈ br1.guards, StableTrue br1.nextId env1 g := fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact fun e' hA => by rw [SymBool.eval_mkNot, hr1 e' hA, hc]; rfl
          · exact (List.mem_append.mp hg').elim (hcs1 g) (fun h2 => (hgs g h2).mono hn1 hAg1)
        have hmem1 : br1 ∈ (inB.map (fun b =>
            let (sc, cs, n1) := symDenote sps cond b.senv b.nextId
            { guards := SymBool.mkNot sc :: cs ++ b.guards, senv := b.senv, nextId := n1 : SymPathBranch sps ρ Γ })).filter
            (fun b => !isTriviallyDead b.guards) :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨br, hbr, rfl⟩, by simp [not_isTriviallyDead_of_stable hgs1]⟩
        exact symEvalPath_sound sps rest _ outB hEv γ δ env1 hp ⟨br1, hmem1, hgs1, SymEnv.Rel.mono hn1 hAg1 hrel⟩
  | Γ, _, .bindLet (a := a) rhs rest, inB, outB, hEv, γ, δ, env, hp, ⟨br, hbr, hgs, hrel⟩ => by
      dsimp [symEvalPath] at hEv; dsimp [evalPath] at hp
      rcases symDenote_sound sps rhs br.senv γ br.nextId env hrel with ⟨hn1, env1, hAg1, hcs1, hr1⟩
      let br1 : SymPathBranch sps ρ (a :: Γ) :=
        ⟨(symDenote sps rhs br.senv br.nextId).2.1 ++ br.guards,
         ((symDenote sps rhs br.senv br.nextId).1, br.senv), (symDenote sps rhs br.senv br.nextId).2.2⟩
      have hgs1 : ∀ g ∈ br1.guards, StableTrue br1.nextId env1 g := fun g hg =>
        (List.mem_append.mp hg).elim (hcs1 g) (fun h2 => (hgs g h2).mono hn1 hAg1)
      exact symEvalPath_sound sps rest _ outB hEv (denote (ρ := ρ) rhs γ, γ) δ env1 hp
        ⟨br1, List.mem_map.mpr ⟨br, hbr, rfl⟩, hgs1, ⟨hr1, SymEnv.Rel.mono hn1 hAg1 hrel⟩⟩
  | Γ, _, .assumeInl (τ₁ := τ₁) scrut rest, inB, outB, hEv, γ, δ, env, hp, ⟨br, hbr, hgs, hrel⟩ => by
      dsimp [symEvalPath] at hEv; split at hEv
      · dsimp [evalPath] at hp
        cases hs : denote (ρ := ρ) scrut γ with
        | inr _ => rw [hs] at hp; cases hp
        | inl va =>
          rw [hs] at hp
          rcases symDenote_sound sps scrut br.senv γ br.nextId env hrel with ⟨hn1, env1, hAg1, hcs1, hr1⟩
          rw [hs] at hr1
          rcases symSum_extractInl_sound _ va hr1 with ⟨⟨gs, sa⟩, hgsM, hgsS, hsaR⟩
          let br1 : SymPathBranch sps ρ (τ₁ :: Γ) :=
            ⟨gs ++ (symDenote sps scrut br.senv br.nextId).2.1 ++ br.guards,
             (sa, br.senv), (symDenote sps scrut br.senv br.nextId).2.2⟩
          have hgs1 : ∀ g ∈ br1.guards, StableTrue br1.nextId env1 g := fun g hg => by
            rcases List.mem_append.mp hg with h12 | h3
            · exact (List.mem_append.mp h12).elim (hgsS g) (hcs1 g)
            · exact (hgs g h3).mono hn1 hAg1
          have hmem1 : br1 ∈ (inB.flatMap (fun b =>
              let (ss, cs, n1) := symDenote sps scrut b.senv b.nextId
              ss.extractInl.map fun (gs', sa') =>
                { guards := gs' ++ cs ++ b.guards, senv := (sa', b.senv), nextId := n1 : SymPathBranch sps ρ (τ₁ :: Γ) })).filter
              (fun b => !isTriviallyDead b.guards) :=
            List.mem_filter.mpr
              ⟨List.mem_flatMap.mpr ⟨br, hbr, List.mem_map.mpr ⟨(gs, sa), hgsM, rfl⟩⟩,
               by simp [not_isTriviallyDead_of_stable hgs1]⟩
          exact symEvalPath_sound sps rest _ outB hEv (va, γ) δ env1 hp ⟨br1, hmem1, hgs1, ⟨hsaR, SymEnv.Rel.mono hn1 hAg1 hrel⟩⟩
      · cases hEv
  | Γ, _, .assumeInr (τ₂ := τ₂) scrut rest, inB, outB, hEv, γ, δ, env, hp, ⟨br, hbr, hgs, hrel⟩ => by
      dsimp [symEvalPath] at hEv; split at hEv
      · dsimp [evalPath] at hp
        cases hs : denote (ρ := ρ) scrut γ with
        | inl _ => rw [hs] at hp; cases hp
        | inr vb =>
          rw [hs] at hp
          rcases symDenote_sound sps scrut br.senv γ br.nextId env hrel with ⟨hn1, env1, hAg1, hcs1, hr1⟩
          rw [hs] at hr1
          rcases symSum_extractInr_sound _ vb hr1 with ⟨⟨gs, sb⟩, hgsM, hgsS, hsbR⟩
          let br1 : SymPathBranch sps ρ (τ₂ :: Γ) :=
            ⟨gs ++ (symDenote sps scrut br.senv br.nextId).2.1 ++ br.guards,
             (sb, br.senv), (symDenote sps scrut br.senv br.nextId).2.2⟩
          have hgs1 : ∀ g ∈ br1.guards, StableTrue br1.nextId env1 g := fun g hg => by
            rcases List.mem_append.mp hg with h12 | h3
            · exact (List.mem_append.mp h12).elim (hgsS g) (hcs1 g)
            · exact (hgs g h3).mono hn1 hAg1
          have hmem1 : br1 ∈ (inB.flatMap (fun b =>
              let (ss, cs, n1) := symDenote sps scrut b.senv b.nextId
              ss.extractInr.map fun (gs', sb') =>
                { guards := gs' ++ cs ++ b.guards, senv := (sb', b.senv), nextId := n1 : SymPathBranch sps ρ (τ₂ :: Γ) })).filter
              (fun b => !isTriviallyDead b.guards) :=
            List.mem_filter.mpr
              ⟨List.mem_flatMap.mpr ⟨br, hbr, List.mem_map.mpr ⟨(gs, sb), hgsM, rfl⟩⟩,
               by simp [not_isTriviallyDead_of_stable hgs1]⟩
          exact symEvalPath_sound sps rest _ outB hEv (vb, γ) δ env1 hp ⟨br1, hmem1, hgs1, ⟨hsbR, SymEnv.Rel.mono hn1 hAg1 hrel⟩⟩
      · cases hEv

def symCheckPath {sig : PrimSig} (sps : SymPrimSig sig) {pol : BoundaryPolicy}
    {m : Mod} {ρ : String → Type} (maxBranches : Nat := 128) {Γ Δ : List (RTy sig)}
    (p : PathFrame sig pol m Γ Δ) (check : Term sig pol m Δ .bool)
    (init : List (SymPathBranch sps ρ Γ)) : Bool :=
  match symEvalPath sps maxBranches p init with
  | none => false
  | some bs => bs.all fun br =>
      let (sCheck, cs, _) := symDenote sps check br.senv br.nextId
      symCheckGuardedBool (cs ++ br.guards) sCheck maxBranches

theorem symCheckPath_sound {sig : PrimSig} (sps : SymPrimSig sig) {pol : BoundaryPolicy}
    {m : Mod} {ρ : String → Type} {maxBranches : Nat} {Γ Δ : List (RTy sig)}
    (p : PathFrame sig pol m Γ Δ) (check : Term sig pol m Δ .bool)
    (init : List (SymPathBranch sps ρ Γ))
    (hCheck : symCheckPath sps maxBranches p check init = true) :
    ∀ (γ : SemEnv ρ Γ) (δ : SemEnv ρ Δ) (env : SymValEnv),
      evalPath (ρ := ρ) p γ = some δ →
      (∃ br ∈ init, (∀ g ∈ br.guards, StableTrue br.nextId env g) ∧ SymEnv.Rel br.nextId env br.senv γ) →
      denote (ρ := ρ) check δ = true := by
  dsimp [symCheckPath] at hCheck
  cases hev : symEvalPath sps maxBranches p init with
  | none => simp [hev] at hCheck
  | some bs =>
    simp only [hev] at hCheck
    intro γ δ env hp hCov
    rcases symEvalPath_sound sps p init bs hev γ δ env hp hCov with ⟨br', hm', env1, hgs1, hr1⟩
    rcases symDenote_sound sps check br'.senv δ br'.nextId env1 hr1 with ⟨hn2, env2, hAg2, hcs2, hr2⟩
    have hGs2 : ∀ g ∈ (symDenote sps check br'.senv br'.nextId).2.1 ++ br'.guards, g.eval env2 = true :=
      fun g hg => (List.mem_append.mp hg).elim (fun h1 => (hcs2 g h1).eval) (fun h2 => hgs1 g h2 env2 hAg2)
    have hEv := symCheckGuardedBool_sound _ _ maxBranches (List.all_eq_true.mp hCheck br' hm') env2 hGs2
    exact (hr2 env2 (AgreesBelow.refl _ env2)).symm.trans hEv

/-! ### Memoized O(n) Symbolic `ModuleDAG` Evaluator (`evalSymDAGTable` & `evalSymDAG`) -/

abbrev SymExport {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type) :=
  Σ (τ : RTy sig), SymVal sps ρ τ

structure SymEnvResult {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type)
    (Γ : List (RTy sig)) where
  senv   : SymEnv sps ρ Γ
  guards : List SymBool
  nextId : Nat

structure SymDAGResult {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type) where
  exportVal : SymExport sps ρ
  guards    : List SymBool
  nextId    : Nat

structure SymDAGTable {sig : PrimSig} (sps : SymPrimSig sig) (ρ : String → Type) (n : Nat) where
  exports : Array (Option (SymExport sps ρ))
  guards  : List SymBool
  nextId  : Nat

end Residual
