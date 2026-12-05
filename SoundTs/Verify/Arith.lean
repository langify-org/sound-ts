import Residual.Bridge.SymArith
import SoundTs.Model.Cert
import SoundTs.Verify.Discharge

/-!
  SoundTs/Verify/Arith.lean
  ==========================
  Layer 2 trusted certified linear-arithmetic & string-equality prover adapter over
  `Residual.Bridge.SymArith`, `SoundTs.Model.Cert`, and `SoundTs.Verify.Discharge`
  (imports ONLY those three modules — ZERO `Frontend`, `Ts`, `Cli`, `Lean`, or `Std`):

  1. `tsSymPrimSig : SymPrimSig tsPrimSig` with Kripke `AgreesBelow` soundness laws:
     - exact `LinExpr` linear arithmetic (`+`, `-`, unary `-`, constant-scaled `*`, `=`, `<`, `<=`)
       with sound uninterpreted fresh variables for nonlinear `x * y`;
     - exact `SymStr` string equality (`===`) with constant-folding and empty-string identity
       for string concatenation (`++`), and sound uninterpreted fresh variables otherwise;
     - singleton `Unit` base domain.
  2. `ProjectSymTable` & `buildProjectSymTable` + `buildProjectSymTable_sound`:
     evaluates the entire `ModuleDAG` symbolically ONCE under a single shared Kripke world
     `(tbl.nextId, env)` linking caller deps, callee deps, and cross-module `PredRef` owner envs.
  3. Structural `RefParams` / `RefOf` / `RefBaseTy` / `RefFields` / `RefVariants` symbolic
     assumption encoder (`symValidPredRefs`, `symValidBase`, `symValidFields`, `symValidVariants`,
     `symValidOf`, `symValidParams`) with exact Kripke soundness proofs.
  4. Top-level computable dischargers & soundness theorems:
     - `arithDischargeEnsuresWithTable` / `arithDischargeEnsures` (`arithDischargeEnsures_sound`),
     - Vacuity-guarded `arithCertifyEnsuresWithTable` / `arithCertifyEnsures`
       (`arithCertifyEnsures_proved` certifying BOTH universal validity AND a concrete witness),
     - `arithDischargeCallWithTable` / `arithDischargeCall` (`arithDischargeCall_sound`),
     - End-to-end `arithAllEnsuresDischarged_contracts_hold` via `verifiedProject_contracts_cert`.

  Strictly total, computable, machine-checked, and standard-kernel-only.
-/

namespace SoundTs

open Residual

/-! ## 1. `tsSymPrimSig : SymPrimSig tsPrimSig` & Kripke Soundness Laws -/

/-- Direct symbolic `<=` comparison over `LinExpr`. -/
def leLin (a b : LinExpr) : SymBool :=
  let d := a.sub b
  if d.terms.isEmpty then .const (decide (d.const ≤ 0))
  else .atom (.leZero d)

theorem eval_leLin (env : SymValEnv) (a b : LinExpr) :
    (leLin a b).eval env = decide (a.eval env.ints ≤ b.eval env.ints) := by
  dsimp [leLin]
  split
  · rename_i he
    have ht := List.isEmpty_iff.mp he
    have hd : (a.sub b).const = a.eval env.ints - b.eval env.ints := by
      have h1 := LinExpr.eval_sub env.ints a b
      simp [LinExpr.eval, ht, evalTerms] at h1
      exact h1
    simp only [SymBool.eval, hd]
    by_cases h : a.eval env.ints ≤ b.eval env.ints <;> simp [h] <;> omega
  · simp only [SymBool.eval, SymAtom.evalBool, LinExpr.eval_sub]
    by_cases h : a.eval env.ints ≤ b.eval env.ints <;> simp [h] <;> omega

/-- Exact symbolic string equality with syntactic reflexivity and literal folding. -/
def eqSymStr (a b : SymStr) : SymBool :=
  if a == b then .const true
  else
    match a, b with
    | .lit s1, .lit s2 => .const (s1 == s2)
    | _, _             => .atom (.strEq a b)

theorem eval_eqSymStr (env : SymValEnv) (a b : SymStr) :
    (eqSymStr a b).eval env = decide (a.eval env.strs = b.eval env.strs) := by
  dsimp [eqSymStr]
  split
  · rename_i heq
    have hEq := eq_of_beq heq
    subst hEq
    simp [SymBool.eval]
  · cases a with
    | lit s1 =>
      cases b with
      | lit s2 =>
        simp only [SymBool.eval, SymStr.eval]
        by_cases h : s1 = s2 <;> simp [h]
      | var _ =>
        simp [SymBool.eval, SymAtom.evalBool]
    | var _ =>
      cases b <;> simp [SymBool.eval, SymAtom.evalBool]

@[reducible] def TsSymBase : TsBase → Type
  | .str  => SymStr
  | .big  => LinExpr
  | .unit => Unit

def evalTsSymBase (env : SymValEnv) : ∀ {b : TsBase}, TsSymBase b → tsPrimSig.Sem b
  | .str,  s  => s.eval env.strs
  | .big,  e  => e.eval env.ints
  | .unit, () => ()

def freshTsBase : (b : TsBase) → Nat → Option (TsSymBase b × Nat)
  | .str,  n => some (.var n, n + 1)
  | .big,  n => some (.var n, n + 1)
  | .unit, n => some ((), n)

private theorem freshTsBase_spec :
    ∀ (b : TsBase) (n : Nat) (sv : TsSymBase b) (n' : Nat),
      freshTsBase b n = some (sv, n') →
      n ≤ n' ∧ ∀ (v : tsPrimSig.Sem b) (env : SymValEnv),
        ∃ env', AgreesBelow n env env' ∧
          ∀ env'', AgreesBelow n' env' env'' → evalTsSymBase env'' sv = v
  | .str, n, _, _, h => by
      cases h
      refine ⟨Nat.le_succ n, fun v env => ⟨env.setStr n v, AgreesBelow_setStr env n v, fun e'' hA => ?_⟩⟩
      dsimp [evalTsSymBase, SymStr.eval]
      rw [← hA.2.1 n (Nat.lt_succ_self n)]
      simp [SymValEnv.setStr]
  | .big, n, _, _, h => by
      cases h
      refine ⟨Nat.le_succ n, fun v env => ⟨env.setInt n v, AgreesBelow_setInt env n v, fun e'' hA => ?_⟩⟩
      dsimp [evalTsSymBase]
      rw [LinExpr.eval_var, ← hA.1 n (Nat.lt_succ_self n)]
      simp [SymValEnv.setInt]
  | .unit, n, (), _, h => by
      cases h
      exact ⟨Nat.le_refl n, fun () env => ⟨env, AgreesBelow.refl n env, fun _ _ => rfl⟩⟩

def mergeTsBase : ∀ {b : TsBase}, SymBool → TsSymBase b → TsSymBase b → Nat →
    TsSymBase b × List SymBool × Nat
  | .str,  c, t, e, n => mergeSymStr c t e n
  | .big,  c, t, e, n => mergeLinExpr c t e n
  | .unit, _, _, _, n => ((), [], n)

private theorem mergeTsBase_spec :
    ∀ {b : TsBase} (c : SymBool) (t e : TsSymBase b) (n : Nat)
      (env : SymValEnv) (v : tsPrimSig.Sem b),
      let (res, cs, n') := mergeTsBase c t e n
      ((∀ env', AgreesBelow n env env' → c.eval env' = true ∧ evalTsSymBase env' t = v) →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
          ∀ env'', AgreesBelow n' env' env'' → evalTsSymBase env'' res = v) ∧
      ((∀ env', AgreesBelow n env env' → c.eval env' = false ∧ evalTsSymBase env' e = v) →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
          ∀ env'', AgreesBelow n' env' env'' → evalTsSymBase env'' res = v)
  | .str,  c, t, e, n, env, v  => mergeSymStr_spec c t e n env v
  | .big,  c, t, e, n, env, v  => mergeLinExpr_spec c t e n env v
  | .unit, _, _, _, n, env, () =>
      ⟨fun _ => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun _ _ => rfl⟩,
       fun _ => ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun _ _ => rfl⟩⟩

def symTsLit : ∀ {b : TsBase}, TsLit b → TsSymBase b
  | .str,  .str s => .lit s
  | .big,  .big k => LinExpr.constOf k
  | .unit, .unit  => ()

private theorem symTsLit_spec :
    ∀ {b : TsBase} (c : TsLit b) (env : SymValEnv),
      evalTsSymBase env (symTsLit c) = tsPrimSig.evalLit c
  | .str,  .str _, _ => rfl
  | .big,  .big k, env => LinExpr.eval_constOf env.ints k
  | .unit, .unit,  _ => rfl

def symTsOp1 : ∀ {a b : TsBase}, TsOp1 a b → TsSymBase a → Nat →
    TsSymBase b × List SymBool × Nat
  | _, _, .bigNeg, e, n => (e.neg, [], n)

private theorem symTsOp1_spec :
    ∀ {a b : TsBase} (op : TsOp1 a b) (sa : TsSymBase a) (va : tsPrimSig.Sem a)
      (n : Nat) (env : SymValEnv),
      (∀ env', AgreesBelow n env env' → evalTsSymBase env' sa = va) →
      let (sb, cs, n') := symTsOp1 op sa n
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        ∀ env'', AgreesBelow n' env' env'' → evalTsSymBase env'' sb = tsPrimSig.evalOp1 op va
  | _, _, .bigNeg, sa, (va : Int), n, env, hSa =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => by
        have ha : sa.eval e''.ints = va := hSa e'' hA
        change sa.neg.eval e''.ints = -va
        rw [LinExpr.eval_neg, ha]⟩

def symTsOp2 : ∀ {a b c : TsBase}, TsOp2 a b c → TsSymBase a → TsSymBase b → Nat →
    TsSymBase c × List SymBool × Nat
  | _, _, _, .bigAdd, a, b, n => (a.add b, [], n)
  | _, _, _, .bigSub, a, b, n => (a.sub b, [], n)
  | _, _, _, .bigMul, a, b, n =>
      if a.terms.isEmpty then (b.scale a.const, [], n)
      else if b.terms.isEmpty then (a.scale b.const, [], n)
      else (LinExpr.var n, [], n + 1)
  | _, _, _, .strConcat, a, b, n =>
      match a, b with
      | .lit s1,  .lit s2  => (.lit (s1 ++ s2), [], n)
      | .lit s1,  .var id2 => if s1 == "" then (.var id2, [], n) else (.var n, [], n + 1)
      | .var id1, .lit s2  => if s2 == "" then (.var id1, [], n) else (.var n, [], n + 1)
      | .var _,   .var _   => (.var n, [], n + 1)

private theorem symTsOp2_spec :
    ∀ {a b c : TsBase} (op : TsOp2 a b c) (sa : TsSymBase a) (sb : TsSymBase b)
      (va : tsPrimSig.Sem a) (vb : tsPrimSig.Sem b) (n : Nat) (env : SymValEnv),
      (∀ env', AgreesBelow n env env' → evalTsSymBase env' sa = va) →
      (∀ env', AgreesBelow n env env' → evalTsSymBase env' sb = vb) →
      let (sc, cs, n') := symTsOp2 op sa sb n
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        ∀ env'', AgreesBelow n' env' env'' → evalTsSymBase env'' sc = tsPrimSig.evalOp2 op va vb
  | _, _, _, .bigAdd, sa, sb, (va : Int), (vb : Int), n, env, hSa, hSb =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => by
        have ha : sa.eval e''.ints = va := hSa e'' hA
        have hb : sb.eval e''.ints = vb := hSb e'' hA
        change (sa.add sb).eval e''.ints = va + vb
        rw [LinExpr.eval_add, ha, hb]⟩
  | _, _, _, .bigSub, sa, sb, (va : Int), (vb : Int), n, env, hSa, hSb =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => by
        have ha : sa.eval e''.ints = va := hSa e'' hA
        have hb : sb.eval e''.ints = vb := hSb e'' hA
        change (sa.sub sb).eval e''.ints = va - vb
        rw [LinExpr.eval_sub, ha, hb]⟩
  | _, _, _, .bigMul, sa, sb, (va : Int), (vb : Int), n, env, hSa, hSb => by
      dsimp [symTsOp2]
      split
      · rename_i haEmpty
        have haT := List.isEmpty_iff.mp haEmpty
        refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => ?_⟩
        have hConst : sa.const = va := by
          have h1 : sa.eval e''.ints = va := hSa e'' hA
          simp [LinExpr.eval, haT, evalTerms] at h1
          exact h1
        have hb : sb.eval e''.ints = vb := hSb e'' hA
        change (sb.scale sa.const).eval e''.ints = va * vb
        rw [LinExpr.eval_scale, hConst, hb]
      · split
        · rename_i hbEmpty
          have hbT := List.isEmpty_iff.mp hbEmpty
          refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => ?_⟩
          have hConst : sb.const = vb := by
            have h1 : sb.eval e''.ints = vb := hSb e'' hA
            simp [LinExpr.eval, hbT, evalTerms] at h1
            exact h1
          have ha : sa.eval e''.ints = va := hSa e'' hA
          change (sa.scale sb.const).eval e''.ints = va * vb
          rw [LinExpr.eval_scale, hConst, ha, Int.mul_comm]
        · refine ⟨Nat.le_succ n, env.setInt n (va * vb), AgreesBelow_setInt env n (va * vb),
            (fun _ h => nomatch h), fun e'' hA => ?_⟩
          change (LinExpr.var n).eval e''.ints = va * vb
          rw [LinExpr.eval_var, ← hA.1 n (Nat.lt_succ_self n)]
          simp [SymValEnv.setInt]
  | _, _, _, .strConcat, sa, sb, (va : String), (vb : String), n, env, hSa, hSb => by
      cases sa with
      | lit s1 =>
        cases sb with
        | lit s2 =>
          refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => ?_⟩
          have h1 : s1 = va := hSa e'' hA
          have h2 : s2 = vb := hSb e'' hA
          change s1 ++ s2 = va ++ vb
          rw [h1, h2]
        | var id2 =>
          dsimp [symTsOp2]
          split
          · rename_i hEmpty
            have hs1 : s1 = "" := eq_of_beq hEmpty
            refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => ?_⟩
            have h1 : va = "" := (hSa e'' hA).symm.trans hs1
            have h2 : (SymStr.var id2).eval e''.strs = vb := hSb e'' hA
            change (SymStr.var id2).eval e''.strs = va ++ vb
            rw [h1, h2, String.empty_append]
          · refine ⟨Nat.le_succ n, env.setStr n (va ++ vb), AgreesBelow_setStr env n (va ++ vb),
              (fun _ h => nomatch h), fun e'' hA => ?_⟩
            change e''.strs n = va ++ vb
            rw [← hA.2.1 n (Nat.lt_succ_self n)]
            simp [SymValEnv.setStr]
      | var id1 =>
        cases sb with
        | lit s2 =>
          dsimp [symTsOp2]
          split
          · rename_i hEmpty
            have hs2 : s2 = "" := eq_of_beq hEmpty
            refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => ?_⟩
            have h1 : (SymStr.var id1).eval e''.strs = va := hSa e'' hA
            have h2 : vb = "" := (hSb e'' hA).symm.trans hs2
            change (SymStr.var id1).eval e''.strs = va ++ vb
            rw [h1, h2, String.append_empty]
          · refine ⟨Nat.le_succ n, env.setStr n (va ++ vb), AgreesBelow_setStr env n (va ++ vb),
              (fun _ h => nomatch h), fun e'' hA => ?_⟩
            change e''.strs n = va ++ vb
            rw [← hA.2.1 n (Nat.lt_succ_self n)]
            simp [SymValEnv.setStr]
        | var _ =>
          refine ⟨Nat.le_succ n, env.setStr n (va ++ vb), AgreesBelow_setStr env n (va ++ vb),
            (fun _ h => nomatch h), fun e'' hA => ?_⟩
          change e''.strs n = va ++ vb
          rw [← hA.2.1 n (Nat.lt_succ_self n)]
          simp [SymValEnv.setStr]

def symTsPred2 : ∀ {a b : TsBase}, TsPred2 a b → TsSymBase a → TsSymBase b → Nat →
    SymBool × List SymBool × Nat
  | _, _, .strEq, a, b, n => (eqSymStr a b, [], n)
  | _, _, .bigEq, a, b, n => (eqLin a b, [], n)
  | _, _, .bigLt, a, b, n => (ltLin a b, [], n)
  | _, _, .bigLe, a, b, n => (leLin a b, [], n)

private theorem symTsPred2_spec :
    ∀ {a b : TsBase} (op : TsPred2 a b) (sa : TsSymBase a) (sb : TsSymBase b)
      (va : tsPrimSig.Sem a) (vb : tsPrimSig.Sem b) (n : Nat) (env : SymValEnv),
      (∀ env', AgreesBelow n env env' → evalTsSymBase env' sa = va) →
      (∀ env', AgreesBelow n env env' → evalTsSymBase env' sb = vb) →
      let (sc, cs, n') := symTsPred2 op sa sb n
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧ (∀ g ∈ cs, StableTrue n' env' g) ∧
        ∀ env'', AgreesBelow n' env' env'' → sc.eval env'' = tsPrimSig.evalPred2 op va vb
  | _, _, .strEq, sa, sb, (va : String), (vb : String), n, env, hSa, hSb =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => by
        have ha : sa.eval e''.strs = va := hSa e'' hA
        have hb : sb.eval e''.strs = vb := hSb e'' hA
        change (eqSymStr sa sb).eval e'' = decide (va = vb)
        rw [eval_eqSymStr, ha, hb]⟩
  | _, _, .bigEq, sa, sb, (va : Int), (vb : Int), n, env, hSa, hSb =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => by
        have ha : sa.eval e''.ints = va := hSa e'' hA
        have hb : sb.eval e''.ints = vb := hSb e'' hA
        change (eqLin sa sb).eval e'' = decide (va = vb)
        rw [eval_eqLin, ha, hb]⟩
  | _, _, .bigLt, sa, sb, (va : Int), (vb : Int), n, env, hSa, hSb =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => by
        have ha : sa.eval e''.ints = va := hSa e'' hA
        have hb : sb.eval e''.ints = vb := hSb e'' hA
        change (ltLin sa sb).eval e'' = decide (va < vb)
        rw [eval_ltLin, ha, hb]⟩
  | _, _, .bigLe, sa, sb, (va : Int), (vb : Int), n, env, hSa, hSb =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => by
        have ha : sa.eval e''.ints = va := hSa e'' hA
        have hb : sb.eval e''.ints = vb := hSb e'' hA
        change (leLin sa sb).eval e'' = decide (va ≤ vb)
        rw [eval_leLin, ha, hb]⟩

/-- Certified symbolic primitive signature for `tsPrimSig`. -/
def tsSymPrimSig : SymPrimSig tsPrimSig where
  SymBase        := TsSymBase
  evalSymBase    := evalTsSymBase
  freshBase      := freshTsBase
  freshBase_spec := freshTsBase_spec
  mergeBase      := mergeTsBase
  mergeBase_spec := mergeTsBase_spec
  symLit         := symTsLit
  symLit_spec    := symTsLit_spec
  symOp1         := symTsOp1
  symOp1_spec    := symTsOp1_spec
  symOp2         := symTsOp2
  symOp2_spec    := symTsOp2_spec
  symPred1       := fun op => Empty.elim op
  symPred1_spec  := fun op => Empty.elim op
  symPred2       := symTsPred2
  symPred2_spec  := symTsPred2_spec

/-! ## 2. Precomputed Project Symbolic Table (`ProjectSymTable`) & Shared-World Soundness -/

/-- Memoized symbolic evaluation table across all modules in a `VerifiedProject`. -/
abbrev ProjectSymTable (p : VerifiedProject) :=
  SymDAGTable tsSymPrimSig (fun _ => Unit) p.numMods

/-- Build the project-wide symbolic module table ONCE per `VerifiedProject`. -/
def buildProjectSymTable (p : VerifiedProject) : ProjectSymTable p :=
  evalSymDAGTable tsSymPrimSig (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) 0

private def buildDepSymEnvFromExports {n : Nat}
    (exports : Array (Option (SymExport tsSymPrimSig (fun _ => Unit)))) :
    List (Fin n) → (impTys : List (RTy tsPrimSig)) →
    Option (SymEnv tsSymPrimSig (fun _ => Unit) impTys)
  | [], [] => some ()
  | j :: js, τ :: tys =>
      match exports[j.val]? with
      | some (some ⟨τ', sv⟩) =>
          if h : τ' = τ then
            (buildDepSymEnvFromExports exports js tys).map fun rest => (h ▸ sv, rest)
          else none
      | _ => none
  | _, _ => none

/-- Extract module `k`'s symbolic dependency environment directly from a `ProjectSymTable`. -/
def ProjectSymTable.depSymEnv {p : VerifiedProject} (tbl : ProjectSymTable p) (k : Fin p.numMods) :
    Option (SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl k).impTys) :=
  buildDepSymEnvFromExports tbl.exports (p.dag.deps k) (p.dag.impl k).impTys

/-- Symbolic analogue of `VerifiedProject.resolvePredEnv`: resolves either self (`none`) or
    cross-module (`some k`) predicate dependency environments in the SAME `ProjectSymTable`. -/
def resolveSymPredEnv {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods)
    (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig)) :
    Option (SymEnv tsSymPrimSig (fun _ => Unit) impTys) :=
  match modIdx? with
  | none =>
      if hImp : (p.dag.impl selfIdx).impTys = impTys then
        (tbl.depSymEnv selfIdx).map fun senv => hImp ▸ senv
      else none
  | some k =>
      if hLt : k < p.numMods then
        let predIdx : Fin p.numMods := ⟨k, hLt⟩
        if hImp : (p.dag.impl predIdx).impTys = impTys then
          (tbl.depSymEnv predIdx).map fun senv => hImp ▸ senv
        else none
      else none

/-- Symbolic analogue of `VerifiedProject.resolveCalleeDepEnv?` inside the SAME `ProjectSymTable`. -/
def resolveSymCalleeDepEnv {p : VerifiedProject} (tbl : ProjectSymTable p) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SymEnv tsSymPrimSig (fun _ => Unit) cobl.calleeImpTys) :=
  let targetIdx? : Option (Fin p.numMods) :=
    match cobl.calleeDepIdx? with
    | none   => some i
    | some k => if hLt : k < p.numMods then some ⟨k, hLt⟩ else none
  match targetIdx? with
  | none => none
  | some calleeIdx =>
      if hImp : (p.dag.impl calleeIdx).impTys = cobl.calleeImpTys then
        (tbl.depSymEnv calleeIdx).map fun senv => hImp ▸ senv
      else none

private theorem buildDepSymEnvFromExports_sound (p : VerifiedProject)
    (arr : Array (Option (SymExport tsSymPrimSig (fun _ => Unit))))
    (nid : Nat) (env : SymValEnv)
    (hExp : ∀ (j : Fin p.numMods) (exp : SymExport tsSymPrimSig (fun _ => Unit)),
      arr[j.val]? = some (some exp) →
      ∃ v : SemTy (fun _ => Unit) exp.1,
        evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) j = some ⟨exp.1, v⟩ ∧
        SymVal.Rel nid env exp.2 v) :
    ∀ (deps : List (Fin p.numMods)) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      buildDepSymEnvFromExports arr deps impTys = some senv →
      ∃ depEnv : SemEnv (fun _ => Unit) impTys,
        buildSemEnv (ρ := fun _ => Unit) impTys
          (deps.map (evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)))) = some depEnv ∧
        SymEnv.Rel nid env senv depEnv
  | [], [], (), _ => ⟨(), rfl, trivial⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h
  | j :: js, τ :: tys, _, h => by
      dsimp [buildDepSymEnvFromExports] at h
      cases hget : arr[j.val]? with
      | none => simp [hget] at h
      | some oexp =>
        cases oexp with
        | none => simp [hget] at h
        | some exp =>
          rcases exp with ⟨τ', sv⟩
          simp only [hget] at h
          by_cases hty : τ' = τ
          · subst hty
            simp only [↓reduceDIte] at h
            cases hrest : buildDepSymEnvFromExports arr js tys with
            | none => simp [hrest] at h
            | some sRest =>
              simp only [hrest, Option.map_some, Option.some.injEq] at h
              subst h
              rcases hExp j ⟨τ', sv⟩ hget with ⟨vJ, hevJ, hrJ⟩
              rcases buildDepSymEnvFromExports_sound p arr nid env hExp js tys sRest hrest with
                ⟨depRest, hBR, hrRest⟩
              exact ⟨(vJ, depRest), by simp [buildSemEnv, hevJ, hBR], ⟨hrJ, hrRest⟩⟩
          · simp [hty] at h

/-- Shared-world Kripke invariant for a `ProjectSymTable`: ALL module dependency environments,
    cross-module `PredRef` owner environments, and callee dependency environments live in ONE
    shared `(tbl.nextId, env)` world. -/
def ProjectSymTableSound (p : VerifiedProject) (tbl : ProjectSymTable p) (env : SymValEnv) : Prop :=
  (∀ grd ∈ tbl.guards, StableTrue tbl.nextId env grd) ∧
  (∀ (k : Fin p.numMods) (senv : SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl k).impTys),
    tbl.depSymEnv k = some senv →
    SymEnv.Rel tbl.nextId env senv (p.evalDepEnv k)) ∧
  (∀ (selfIdx : Fin p.numMods) (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
    (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
    resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
    ∃ depEnv, p.resolvePredEnv selfIdx modIdx? impTys = some depEnv ∧
      SymEnv.Rel tbl.nextId env senv depEnv) ∧
  (∀ (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (calleeSym : SymEnv tsSymPrimSig (fun _ => Unit) cobl.calleeImpTys),
    resolveSymCalleeDepEnv tbl i cobl = some calleeSym →
    ∃ calleeDepEnv, p.resolveCalleeDepEnv? i cobl = some calleeDepEnv ∧
      SymEnv.Rel tbl.nextId env calleeSym calleeDepEnv)

private theorem castSymEnv_rel_eq {Γ₁ Γ₂ : List (RTy tsPrimSig)} (hEq : Γ₁ = Γ₂)
    {n : Nat} {env : SymValEnv}
    {sγ : SymEnv tsSymPrimSig (fun _ => Unit) Γ₁}
    {γ : SemEnv (fun _ => Unit) Γ₁}
    (hR : SymEnv.Rel n env sγ γ) :
    SymEnv.Rel n env (hEq ▸ sγ) (hEq ▸ γ) := by
  cases hEq
  exact hR

/-- Soundness of `buildProjectSymTable`: there exists ONE valuation `env` validating all
    table guards, every module's `p.evalDepEnv k`, every `p.resolvePredEnv`, and every
    `p.resolveCalleeDepEnv?` simultaneously. -/
theorem buildProjectSymTable_sound (p : VerifiedProject) :
    ∃ env : SymValEnv, ProjectSymTableSound p (buildProjectSymTable p) env := by
  let tbl := buildProjectSymTable p
  rcases (evalSymDAGTable_sound tsSymPrimSig (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) 0).2
    SymValEnv.default with ⟨env, _, hGs, hExps⟩
  have hDeps : ∀ (k : Fin p.numMods) (senv : SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl k).impTys),
      tbl.depSymEnv k = some senv → SymEnv.Rel tbl.nextId env senv (p.evalDepEnv k) := by
    intro k senv hDep
    rcases buildDepSymEnvFromExports_sound p tbl.exports tbl.nextId env hExps
      (p.dag.deps k) (p.dag.impl k).impTys senv hDep with ⟨depEnv, hBuild, hRel⟩
    have hEq := Option.some.inj (hBuild.symm.trans (p.buildSemEnv_eq_evalDepEnv k))
    subst hEq
    exact hRel
  have hPred : ∀ (selfIdx : Fin p.numMods) (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
      ∃ depEnv, p.resolvePredEnv selfIdx modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl.nextId env senv depEnv := by
    intro selfIdx modIdx? impTys senv hRes
    dsimp [resolveSymPredEnv] at hRes
    cases modIdx? with
    | none =>
      by_cases hImp : (p.dag.impl selfIdx).impTys = impTys
      · subst hImp
        simp only [↓reduceDIte] at hRes
        cases hd : tbl.depSymEnv selfIdx with
        | none => simp [hd] at hRes
        | some s0 =>
          simp only [hd, Option.map_some, Option.some.injEq] at hRes
          subst hRes
          exact ⟨p.evalDepEnv selfIdx, by simp [VerifiedProject.resolvePredEnv, VerifiedProject.resolvePredEnvWithSelf],
            hDeps selfIdx s0 hd⟩
      · simp [hImp] at hRes
    | some k =>
      by_cases hLt : k < p.numMods
      · simp only [hLt, ↓reduceDIte] at hRes
        by_cases hImp : (p.dag.impl ⟨k, hLt⟩).impTys = impTys
        · subst hImp
          simp only [↓reduceDIte] at hRes
          cases hd : tbl.depSymEnv ⟨k, hLt⟩ with
          | none => simp [hd] at hRes
          | some s0 =>
            simp only [hd, Option.map_some, Option.some.injEq] at hRes
            subst hRes
            exact ⟨p.evalDepEnv ⟨k, hLt⟩,
              by simp [VerifiedProject.resolvePredEnv, VerifiedProject.resolvePredEnvWithSelf, hLt],
              hDeps ⟨k, hLt⟩ s0 hd⟩
        · simp [hImp] at hRes
      · simp [hLt] at hRes
  have hCallee : ∀ (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys)
      (calleeSym : SymEnv tsSymPrimSig (fun _ => Unit) cobl.calleeImpTys),
      resolveSymCalleeDepEnv tbl i cobl = some calleeSym →
      ∃ calleeDepEnv, p.resolveCalleeDepEnv? i cobl = some calleeDepEnv ∧
        SymEnv.Rel tbl.nextId env calleeSym calleeDepEnv := by
    intro i cobl calleeSym hRes
    dsimp [resolveSymCalleeDepEnv] at hRes
    cases hIdx : cobl.calleeDepIdx? with
    | none =>
      simp only [hIdx] at hRes
      by_cases hImp : (p.dag.impl i).impTys = cobl.calleeImpTys
      · simp only [hImp, ↓reduceDIte] at hRes
        cases hd : tbl.depSymEnv i with
        | none => simp [hd] at hRes
        | some s0 =>
          simp only [hd, Option.map_some, Option.some.injEq] at hRes
          subst hRes
          exact ⟨hImp ▸ p.evalDepEnv i,
            by simp [VerifiedProject.resolveCalleeDepEnv?, hIdx, hImp],
            castSymEnv_rel_eq hImp (hDeps i s0 hd)⟩
      · simp [hImp] at hRes
    | some k =>
      simp only [hIdx] at hRes
      by_cases hLt : k < p.numMods
      · simp only [hLt, ↓reduceDIte] at hRes
        by_cases hImp : (p.dag.impl ⟨k, hLt⟩).impTys = cobl.calleeImpTys
        · simp only [hImp, ↓reduceDIte] at hRes
          cases hd : tbl.depSymEnv ⟨k, hLt⟩ with
          | none => simp [hd] at hRes
          | some s0 =>
            simp only [hd, Option.map_some, Option.some.injEq] at hRes
            subst hRes
            exact ⟨hImp ▸ p.evalDepEnv ⟨k, hLt⟩,
              by simp [VerifiedProject.resolveCalleeDepEnv?, hIdx, hLt, hImp],
              castSymEnv_rel_eq hImp (hDeps ⟨k, hLt⟩ s0 hd)⟩
        · simp [hImp] at hRes
      · simp [hLt] at hRes
  exact ⟨env, hGs, hDeps, hPred, hCallee⟩

/-! ## 3. Full Structural `RefParams` / `RefOf` / `RefBaseTy` Symbolic Assumption Encoder -/

private theorem guardConstraints_of_guard_stable {n : Nat} {env : SymValEnv} {p : SymBool}
    {cs : List SymBool} (hp : StableTrue n env p) :
    ∀ g ∈ guardConstraints p cs, StableTrue n env g := by
  dsimp [guardConstraints]
  split
  · intro _ h; cases h
  · intro g hg env' hAg
    rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
    simp [SymBool.eval_mkOr, hp env' hAg]

private theorem guardConstraints_of_all_stable {n : Nat} {env : SymValEnv} {p : SymBool}
    {cs : List SymBool} (hcs : ∀ g ∈ cs, StableTrue n env g) :
    ∀ g ∈ guardConstraints p cs, StableTrue n env g := by
  dsimp [guardConstraints]
  split
  · intro _ h; cases h
  · intro g hg env' hAg
    rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
    simp [SymBool.eval_mkOr, hcs x hx env' hAg]

/-- Symbolic evaluation of a single owner-pinned `PredRef`. -/
def symValidPredRef {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods)
    {carrier : RTy tsPrimSig} (pr : PredRef p.pol carrier)
    (sv : SymVal tsSymPrimSig (fun _ => Unit) carrier) (n : Nat) :
    Option (SymBool × List SymBool × Nat) :=
  (resolveSymPredEnv tbl selfIdx pr.predModIdx? pr.predImpTys).map fun depSymEnv =>
    symDenote tsSymPrimSig pr.predTerm (sv, depSymEnv) n

private theorem symValidPredRef_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
    {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0) (selfIdx : Fin p.numMods)
    {carrier : RTy tsPrimSig} (pr : PredRef p.pol carrier)
    (sv : SymVal tsSymPrimSig (fun _ => Unit) carrier) (v : SemTy (fun _ => Unit) carrier)
    (n : Nat) (env : SymValEnv) (hle : tbl.nextId ≤ n) (hAg0 : AgreesBelow tbl.nextId env0 env)
    (hsv : SymVal.Rel n env sv v)
    {g : SymBool} {cs : List SymBool} {n' : Nat}
    (hEnc : symValidPredRef tbl selfIdx pr sv n = some (g, cs, n')) :
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
      (∀ c ∈ cs, StableTrue n' env' c) ∧
      (∀ env'', AgreesBelow n' env' env'' → g.eval env'' = pr.evalAt (p.resolvePredEnv selfIdx) v) := by
  dsimp [symValidPredRef] at hEnc
  cases hRes : resolveSymPredEnv tbl selfIdx pr.predModIdx? pr.predImpTys with
  | none => simp [hRes] at hEnc
  | some depSymEnv =>
    simp only [hRes, Option.map_some, Option.some.injEq] at hEnc
    rcases hTbl.2.2.1 selfIdx pr.predModIdx? pr.predImpTys depSymEnv hRes with
      ⟨depEnv, hPredRes, hDepRel⟩
    have hDepRelN : SymEnv.Rel n env depSymEnv depEnv := SymEnv.Rel.mono hle hAg0 hDepRel
    have hDen := symDenote_sound tsSymPrimSig pr.predTerm (sv, depSymEnv) (v, depEnv) n env ⟨hsv, hDepRelN⟩
    rw [hEnc] at hDen
    rcases hDen with ⟨hn', env', hAg', hcs', hr'⟩
    refine ⟨hn', env', hAg', hcs', fun e'' hA => ?_⟩
    dsimp [PredRef.evalAt]
    rw [hPredRes]
    exact hr' e'' hA

/-- Symbolic conjunction of a list of owner-pinned `PredRef`s. -/
def symValidPredRefs {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods)
    {carrier : RTy tsPrimSig} :
    List (PredRef p.pol carrier) → SymVal tsSymPrimSig (fun _ => Unit) carrier → Nat →
    Option (SymBool × List SymBool × Nat)
  | [], _, n => some (.const true, [], n)
  | pr :: rest, sv, n =>
      (symValidPredRef tbl selfIdx pr sv n).bind fun (g1, cs1, n1) =>
        (symValidPredRefs tbl selfIdx rest sv n1).map fun (g2, cs2, n2) =>
          (SymBool.mkAnd g1 g2, cs1 ++ cs2, n2)

private theorem symValidPredRefs_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
    {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0) (selfIdx : Fin p.numMods)
    {carrier : RTy tsPrimSig} :
    ∀ (refs : List (PredRef p.pol carrier))
      (sv : SymVal tsSymPrimSig (fun _ => Unit) carrier) (v : SemTy (fun _ => Unit) carrier)
      (n : Nat) (env : SymValEnv),
      tbl.nextId ≤ n → AgreesBelow tbl.nextId env0 env → SymVal.Rel n env sv v →
      ∀ {g : SymBool} {cs : List SymBool} {n' : Nat},
        symValidPredRefs tbl selfIdx refs sv n = some (g, cs, n') →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
          (∀ c ∈ cs, StableTrue n' env' c) ∧
          (∀ env'', AgreesBelow n' env' env'' →
            g.eval env'' = PredRef.allValidAt (p.resolvePredEnv selfIdx) refs v)
  | [], _, _, n, env, _, _, _, _, _, _, hEnc => by
      cases hEnc
      exact ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | pr :: rest, sv, v, n, env, hle, hAg0, hsv, g, cs, n', hEnc => by
      dsimp [symValidPredRefs] at hEnc
      cases h1 : symValidPredRef tbl selfIdx pr sv n with
      | none => simp [h1] at hEnc
      | some r1 =>
        rcases r1 with ⟨g1, cs1, n1⟩
        simp only [h1, Option.bind_some] at hEnc
        cases h2 : symValidPredRefs tbl selfIdx rest sv n1 with
        | none => simp [h2] at hEnc
        | some r2 =>
          rcases r2 with ⟨g2, cs2, n2⟩
          simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnc
          rcases hEnc with ⟨rfl, rfl, rfl⟩
          rcases symValidPredRef_sound hTbl selfIdx pr sv v n env hle hAg0 hsv h1 with
            ⟨hn1, env1, hAg1, hcs1, hg1⟩
          rcases symValidPredRefs_sound hTbl selfIdx rest sv v n1 env1
            (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle))
            (SymVal.Rel.mono hn1 hAg1 hsv) h2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
          refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
          · intro c hc
            rcases List.mem_append.mp hc with hc1 | hc2
            · exact (hcs1 c hc1).mono hn2 hAg2
            · exact hcs2 c hc2
          · simp only [SymBool.eval_mkAnd, PredRef.allValidAt, List.all_cons]
            rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]
            rfl

/-- Branch-aware symbolic validator over `SymSum`, guarding each branch's auxiliary constraints
    with `guardConstraints` so untaken branches remain Kripke-sound. -/
def symValidSum {a b : RTy tsPrimSig}
    (fl : SymVal tsSymPrimSig (fun _ => Unit) a → Nat → Option (SymBool × List SymBool × Nat))
    (fr : SymVal tsSymPrimSig (fun _ => Unit) b → Nat → Option (SymBool × List SymBool × Nat)) :
    SymSum (SymVal tsSymPrimSig (fun _ => Unit) a) (SymVal tsSymPrimSig (fun _ => Unit) b) →
    Nat → Option (SymBool × List SymBool × Nat)
  | .inl sa, n => fl sa n
  | .inr sb, n => fr sb n
  | .branch c t e, n =>
      match c with
      | .const true  => symValidSum fl fr t n
      | .const false => symValidSum fl fr e n
      | _ =>
          (symValidSum fl fr t n).bind fun (gt, cs1, n1r) =>
            let n1 := max n n1r
            (symValidSum fl fr e n1).map fun (ge, cs2, n2r) =>
              (SymBool.mkIte c gt ge,
               guardConstraints (SymBool.mkNot c) cs1 ++ guardConstraints c cs2,
               max n1 n2r)

private theorem symValidSum_sound {tblN : Nat} {env0 : SymValEnv} {a b : RTy tsPrimSig}
    {fl : SymVal tsSymPrimSig (fun _ => Unit) a → Nat → Option (SymBool × List SymBool × Nat)}
    {fr : SymVal tsSymPrimSig (fun _ => Unit) b → Nat → Option (SymBool × List SymBool × Nat)}
    {gl : SemTy (fun _ => Unit) a → Bool} {gr : SemTy (fun _ => Unit) b → Bool}
    (hfl : ∀ (sa : SymVal tsSymPrimSig (fun _ => Unit) a) (x : SemTy (fun _ => Unit) a)
      (n : Nat) (env : SymValEnv),
      tblN ≤ n → AgreesBelow tblN env0 env → SymVal.Rel n env sa x →
      ∀ {g : SymBool} {cs : List SymBool} {n' : Nat},
        fl sa n = some (g, cs, n') →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
          (∀ c ∈ cs, StableTrue n' env' c) ∧
          (∀ env'', AgreesBelow n' env' env'' → g.eval env'' = gl x))
    (hfr : ∀ (sb : SymVal tsSymPrimSig (fun _ => Unit) b) (y : SemTy (fun _ => Unit) b)
      (n : Nat) (env : SymValEnv),
      tblN ≤ n → AgreesBelow tblN env0 env → SymVal.Rel n env sb y →
      ∀ {g : SymBool} {cs : List SymBool} {n' : Nat},
        fr sb n = some (g, cs, n') →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
          (∀ c ∈ cs, StableTrue n' env' c) ∧
          (∀ env'', AgreesBelow n' env' env'' → g.eval env'' = gr y)) :
    ∀ (s : SymSum (SymVal tsSymPrimSig (fun _ => Unit) a) (SymVal tsSymPrimSig (fun _ => Unit) b))
      (v : Sum (SemTy (fun _ => Unit) a) (SemTy (fun _ => Unit) b))
      (n : Nat) (env : SymValEnv),
      tblN ≤ n → AgreesBelow tblN env0 env → SymVal.Rel (τ := .sum a b) n env s v →
      ∀ {g : SymBool} {cs : List SymBool} {n' : Nat},
        symValidSum fl fr s n = some (g, cs, n') →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
          (∀ c ∈ cs, StableTrue n' env' c) ∧
          (∀ env'', AgreesBelow n' env' env'' → g.eval env'' = Sum.elim gl gr v)
  | .inl sa, .inl x, n, env, hle, hAg0, hR, _, _, _, hEnc =>
      hfl sa x n env hle hAg0 hR hEnc
  | .inr sb, .inr y, n, env, hle, hAg0, hR, _, _, _, hEnc =>
      hfr sb y n env hle hAg0 hR hEnc
  | .inl _, .inr _, _, _, _, _, hR, _, _, _, _ | .inr _, .inl _, _, _, _, _, hR, _, _, _, _ =>
      False.elim hR
  | .branch c t e, v, n, env, hle, hAg0, hRel, g, cs, n', hEnc => by
      rcases hRel with ⟨hc, hr⟩
      have hBranchGen :
          ((symValidSum fl fr t n).bind fun (gt, cs1, n1r) =>
            (symValidSum fl fr e (max n n1r)).map fun (ge, cs2, n2r) =>
              (SymBool.mkIte c gt ge,
               guardConstraints (SymBool.mkNot c) cs1 ++ guardConstraints c cs2,
               max (max n n1r) n2r)) = some (g, cs, n') →
          n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
            (∀ u ∈ cs, StableTrue n' env' u) ∧
            (∀ env'', AgreesBelow n' env' env'' → g.eval env'' = Sum.elim gl gr v) := by
        intro hB
        cases h1 : symValidSum fl fr t n with
        | none => simp [h1] at hB
        | some r1 =>
          rcases r1 with ⟨gt, cs1, n1r⟩
          simp only [h1, Option.bind_some] at hB
          cases h2 : symValidSum fl fr e (max n n1r) with
          | none => simp [h2] at hB
          | some r2 =>
            rcases r2 with ⟨ge, cs2, n2r⟩
            simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hB
            rcases hB with ⟨rfl, rfl, rfl⟩
            have hn1 : n ≤ max n n1r := Nat.le_max_left n n1r
            have hn12 : max n n1r ≤ max (max n n1r) n2r := Nat.le_max_left (max n n1r) n2r
            cases hcv : c.eval env with
            | true =>
              simp only [hcv, ↓reduceIte] at hr
              rcases symValidSum_sound hfl hfr t v n env hle hAg0 hr h1 with
                ⟨hn1r, env1, hAg1, hcs1, hgt⟩
              have hn1r_le : n1r ≤ max (max n n1r) n2r := Nat.le_trans (Nat.le_max_right n n1r) hn12
              have hcStab : StableTrue (max (max n n1r) n2r) env1 c := fun e' hA =>
                (hc e' (hAg1.trans (hA.mono (Nat.le_trans hn1 hn12)))).trans hcv
              refine ⟨Nat.le_trans hn1 hn12, env1, hAg1, ?_, fun e'' hA => ?_⟩
              · intro u hu
                rcases List.mem_append.mp hu with hu1 | hu2
                · exact guardConstraints_of_all_stable
                    (fun w hw => (hcs1 w hw).mono hn1r_le (AgreesBelow.refl n1r env1)) u hu1
                · exact guardConstraints_of_guard_stable hcStab u hu2
              · rw [SymBool.eval_mkIte, hcStab e'' hA]
                simp only [↓reduceIte]
                exact hgt e'' (hA.mono hn1r_le)
            | false =>
              simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hr
              have hr1 : SymVal.Rel (τ := .sum a b) (max n n1r) env e v :=
                SymVal.Rel.mono (τ := .sum a b) hn1 (AgreesBelow.refl n env) hr
              rcases symValidSum_sound hfl hfr e v (max n n1r) env (Nat.le_trans hle hn1) hAg0 hr1 h2 with
                ⟨hn2r, env1, hAg1, hcs2, hge⟩
              have hmax2 : max (max n n1r) n2r = n2r := Nat.max_eq_right hn2r
              have hncStab : StableTrue (max (max n n1r) n2r) env1 (SymBool.mkNot c) := fun e' hA => by
                rw [SymBool.eval_mkNot, hc e' ((hAg1.mono hn1).trans (hA.mono (Nat.le_trans hn1 hn12))), hcv]
                rfl
              refine ⟨Nat.le_trans hn1 hn12, env1, hAg1.mono hn1, ?_, fun e'' hA => ?_⟩
              · intro u hu
                rcases List.mem_append.mp hu with hu1 | hu2
                · exact guardConstraints_of_guard_stable hncStab u hu1
                · exact guardConstraints_of_all_stable (fun w hw => hmax2.symm ▸ hcs2 w hw) u hu2
              · have hcFalse : c.eval e'' = false :=
                  (hc e'' ((hAg1.mono hn1).trans (hA.mono (Nat.le_trans hn1 hn12)))).trans hcv
                rw [SymBool.eval_mkIte, hcFalse]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact hge e'' (hmax2 ▸ hA)
      dsimp [symValidSum] at hEnc
      cases c with
      | const bval =>
        cases bval with
        | true =>
          simp only [SymBool.eval, ↓reduceIte] at hr
          exact symValidSum_sound hfl hfr t v n env hle hAg0 hr hEnc
        | false =>
          simp only [SymBool.eval, Bool.false_eq_true, ↓reduceIte] at hr
          exact symValidSum_sound hfl hfr e v n env hle hAg0 hr hEnc
      | atom _ | not _ | and _ | or _ | ite _ _ _ =>
        exact hBranchGen hEnc

/-- Non-recursive optional wrapper matching `validOptWith` symbolically. -/
def symValidOptWith {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
    ∀ (opt : Bool) {b : BaseTy},
      (SymVal tsSymPrimSig (fun _ => Unit) b.toRTy → Nat → Option (SymBool × List SymBool × Nat)) →
      List (PredRef p.pol (optRTy opt b.toRTy)) →
      SymVal tsSymPrimSig (fun _ => Unit) (optRTy opt b.toRTy) → Nat →
      Option (SymBool × List SymBool × Nat)
  | false, _, checkBase, optRefs, sv, n =>
      (checkBase sv n).bind fun (g1, cs1, n1) =>
        (symValidPredRefs tbl selfIdx optRefs sv n1).map fun (g2, cs2, n2) =>
          (SymBool.mkAnd g1 g2, cs1 ++ cs2, n2)
  | true, b, checkBase, optRefs, sv, n =>
      (symValidSum (a := b.toRTy) (b := .bool)
        checkBase (fun _ k => some (.const true, [], k)) sv n).bind fun (g1, cs1, n1) =>
        (symValidPredRefs tbl selfIdx optRefs sv n1).map fun (g2, cs2, n2) =>
          (SymBool.mkAnd g1 g2, cs1 ++ cs2, n2)

private theorem symValidOptWith_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
    {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0) (selfIdx : Fin p.numMods)
    (opt : Bool) {b : BaseTy}
    {symCheck : SymVal tsSymPrimSig (fun _ => Unit) b.toRTy → Nat → Option (SymBool × List SymBool × Nat)}
    {semCheck : SemTy (fun _ => Unit) b.toRTy → Bool}
    (hBase : ∀ (sa : SymVal tsSymPrimSig (fun _ => Unit) b.toRTy) (x : SemTy (fun _ => Unit) b.toRTy)
      (n : Nat) (env : SymValEnv),
      tbl.nextId ≤ n → AgreesBelow tbl.nextId env0 env → SymVal.Rel n env sa x →
      ∀ {g : SymBool} {cs : List SymBool} {n' : Nat},
        symCheck sa n = some (g, cs, n') →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
          (∀ c ∈ cs, StableTrue n' env' c) ∧
          (∀ env'', AgreesBelow n' env' env'' → g.eval env'' = semCheck x))
    (optRefs : List (PredRef p.pol (optRTy opt b.toRTy)))
    (sv : SymVal tsSymPrimSig (fun _ => Unit) (optRTy opt b.toRTy))
    (v : SemTy (fun _ => Unit) (optRTy opt b.toRTy))
    (n : Nat) (env : SymValEnv) (hle : tbl.nextId ≤ n) (hAg0 : AgreesBelow tbl.nextId env0 env)
    (hsv : SymVal.Rel n env sv v)
    {g : SymBool} {cs : List SymBool} {n' : Nat}
    (hEnc : symValidOptWith tbl selfIdx opt symCheck optRefs sv n = some (g, cs, n')) :
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
      (∀ c ∈ cs, StableTrue n' env' c) ∧
      (∀ env'', AgreesBelow n' env' env'' →
        g.eval env'' = validOptWith (p.resolvePredEnv selfIdx) opt semCheck optRefs v) := by
  cases opt with
  | false =>
    dsimp [symValidOptWith] at hEnc
    cases h1 : symCheck sv n with
    | none => simp [h1] at hEnc
    | some r1 =>
      rcases r1 with ⟨g1, cs1, n1⟩
      simp only [h1, Option.bind_some] at hEnc
      cases h2 : symValidPredRefs tbl selfIdx optRefs sv n1 with
      | none => simp [h2] at hEnc
      | some r2 =>
        rcases r2 with ⟨g2, cs2, n2⟩
        simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnc
        rcases hEnc with ⟨rfl, rfl, rfl⟩
        rcases hBase sv v n env hle hAg0 hsv h1 with ⟨hn1, env1, hAg1, hcs1, hg1⟩
        rcases symValidPredRefs_sound hTbl selfIdx optRefs sv v n1 env1
          (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle))
          (SymVal.Rel.mono hn1 hAg1 hsv) h2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
        refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
        · intro c hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact (hcs1 c hc1).mono hn2 hAg2
          · exact hcs2 c hc2
        · simp only [SymBool.eval_mkAnd, validOptWith]
          rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]
  | true =>
    dsimp [symValidOptWith] at hEnc
    cases h1 : symValidSum (a := b.toRTy) (b := .bool)
        symCheck (fun _ k => some (.const true, [], k)) sv n with
    | none => simp [h1] at hEnc
    | some r1 =>
      rcases r1 with ⟨g1, cs1, n1⟩
      simp only [h1, Option.bind_some] at hEnc
      cases h2 : symValidPredRefs tbl selfIdx optRefs sv n1 with
      | none => simp [h2] at hEnc
      | some r2 =>
        rcases r2 with ⟨g2, cs2, n2⟩
        simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnc
        rcases hEnc with ⟨rfl, rfl, rfl⟩
        have hSum := symValidSum_sound (tblN := tbl.nextId) (env0 := env0)
          (gl := semCheck) (gr := fun _ => true)
          hBase
          (fun _ _ k envK _ _ _ _ _ _ hK => by
            cases hK
            exact ⟨Nat.le_refl k, envK, AgreesBelow.refl k envK, (fun _ h => nomatch h), fun _ _ => rfl⟩)
          sv v n env hle hAg0 hsv h1
        rcases hSum with ⟨hn1, env1, hAg1, hcs1, hg1⟩
        rcases symValidPredRefs_sound hTbl selfIdx optRefs sv v n1 env1
          (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle))
          (SymVal.Rel.mono hn1 hAg1 hsv) h2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
        refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
        · intro c hc
          rcases List.mem_append.mp hc with hc1 | hc2
          · exact (hcs1 c hc1).mono hn2 hAg2
          · exact hcs2 c hc2
        · simp only [SymBool.eval_mkAnd]
          rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]
          cases v with
          | inl x => rfl
          | inr y => simp [validOptWith]

mutual
  /-- Full structural symbolic assumption encoder for `RefBaseTy` (`.str`, `.big`, `.bool`,
      `.strEnum`, `.record`, `.union`, and policy-erased `.brand`). -/
  def symValidBase {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
      ∀ {b : BaseTy}, RefBaseTy p.pol b →
        SymVal tsSymPrimSig (fun _ => Unit) b.toRTy → Nat →
        Option (SymBool × List SymBool × Nat)
    | .str, .str refs, sv, n => symValidPredRefs tbl selfIdx refs sv n
    | .big, .big refs, sv, n => symValidPredRefs tbl selfIdx refs sv n
    | .bool, .bool refs, sv, n => symValidPredRefs tbl selfIdx refs sv n
    | .strEnum _, .strEnum _ refs, sv, n => symValidPredRefs tbl selfIdx refs sv n
    | .record _, .record fs refs, sv, n =>
        (symValidFields tbl selfIdx fs sv n).bind fun (g1, cs1, n1) =>
          (symValidPredRefs tbl selfIdx refs sv n1).map fun (g2, cs2, n2) =>
            (SymBool.mkAnd g1 g2, cs1 ++ cs2, n2)
    | .union _ _, .union _ vs refs, sv, n =>
        (symValidVariants tbl selfIdx vs sv n).bind fun (g1, cs1, n1) =>
          (symValidPredRefs tbl selfIdx refs sv n1).map fun (g2, cs2, n2) =>
            (SymBool.mkAnd g1 g2, cs1 ++ cs2, n2)
    | .brand _ _, .brand _ inner refs, sv, n =>
        (symValidBase tbl selfIdx inner sv n).bind fun (g1, cs1, n1) =>
          (symValidPredRefs tbl selfIdx refs sv n1).map fun (g2, cs2, n2) =>
            (SymBool.mkAnd g1 g2, cs1 ++ cs2, n2)
  termination_by _ rb _ _ => sizeOf rb

  /-- Full structural symbolic assumption encoder for record `RefFields`. -/
  def symValidFields {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields p.pol fs →
        SymVal tsSymPrimSig (fun _ => Unit) (fieldsToRTy fs) → Nat →
        Option (SymBool × List SymBool × Nat)
    | [], .nil, (), n => some (.const true, [], n)
    | (_, opt, _) :: _, .cons _ _ hb hOpt tl, (sv, sr), n =>
        (symValidOptWith tbl selfIdx opt (symValidBase tbl selfIdx hb) hOpt sv n).bind fun (g1, cs1, n1) =>
          (symValidFields tbl selfIdx tl sr n1).map fun (g2, cs2, n2) =>
            (SymBool.mkAnd g1 g2, cs1 ++ cs2, n2)
  termination_by _ rfs _ _ => sizeOf rfs

  /-- Full structural symbolic assumption encoder for discriminated-union `RefVariants`. -/
  def symValidVariants {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants p.pol vs →
        SymVal tsSymPrimSig (fun _ => Unit) (variantsToRTy vs) → Nat →
        Option (SymBool × List SymBool × Nat)
    | [], .nil, (), n => some (.const true, [], n)
    | [(_, _)], .cons _ fs .nil, sv, n => symValidFields tbl selfIdx fs sv n
    | (_, _) :: _ :: _, .cons _ fs (.cons t₂ fs₂ rest), sv, n =>
        symValidSum
          (symValidFields tbl selfIdx fs)
          (symValidVariants tbl selfIdx (.cons t₂ fs₂ rest))
          sv n
  termination_by _ rvs _ _ => sizeOf rvs
end

mutual
  private theorem symValidBase_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
      {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0) (selfIdx : Fin p.numMods) :
      ∀ {b : BaseTy} (rb : RefBaseTy p.pol b)
        (sv : SymVal tsSymPrimSig (fun _ => Unit) b.toRTy)
        (v : SemTy (fun _ => Unit) b.toRTy)
        (n : Nat) (env : SymValEnv),
        tbl.nextId ≤ n → AgreesBelow tbl.nextId env0 env → SymVal.Rel n env sv v →
        ∀ {g : SymBool} {cs : List SymBool} {n' : Nat},
          symValidBase tbl selfIdx rb sv n = some (g, cs, n') →
          n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
            (∀ c ∈ cs, StableTrue n' env' c) ∧
            (∀ env'', AgreesBelow n' env' env'' →
              g.eval env'' = rb.validAt (p.resolvePredEnv selfIdx) v)
    | .str, .str refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symValidPredRefs_sound hTbl selfIdx refs sv v n env hle hAg0 hsv hEnc
    | .big, .big refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symValidPredRefs_sound hTbl selfIdx refs sv v n env hle hAg0 hsv hEnc
    | .bool, .bool refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symValidPredRefs_sound hTbl selfIdx refs sv v n env hle hAg0 hsv hEnc
    | .strEnum _, .strEnum _ refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symValidPredRefs_sound hTbl selfIdx refs sv v n env hle hAg0 hsv hEnc
    | .record _, .record fs refs, sv, v, n, env, hle, hAg0, hsv, g, cs, n', hEnc => by
        rw [symValidBase] at hEnc
        cases h1 : symValidFields tbl selfIdx fs sv n with
        | none => simp [h1] at hEnc
        | some r1 =>
          rcases r1 with ⟨g1, cs1, n1⟩
          simp only [h1, Option.bind_some] at hEnc
          cases h2 : symValidPredRefs tbl selfIdx refs sv n1 with
          | none => simp [h2] at hEnc
          | some r2 =>
            rcases r2 with ⟨g2, cs2, n2⟩
            simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnc
            rcases hEnc with ⟨rfl, rfl, rfl⟩
            rcases symValidFields_sound hTbl selfIdx fs sv v n env hle hAg0 hsv h1 with
              ⟨hn1, env1, hAg1, hcs1, hg1⟩
            rcases symValidPredRefs_sound hTbl selfIdx refs sv v n1 env1
              (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle))
              (SymVal.Rel.mono hn1 hAg1 hsv) h2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
            refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
            · intro c hc
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact (hcs1 c hc1).mono hn2 hAg2
              · exact hcs2 c hc2
            · simp only [SymBool.eval_mkAnd, RefBaseTy.validAt]
              rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]
    | .union _ _, .union _ vs refs, sv, v, n, env, hle, hAg0, hsv, g, cs, n', hEnc => by
        rw [symValidBase] at hEnc
        cases h1 : symValidVariants tbl selfIdx vs sv n with
        | none => simp [h1] at hEnc
        | some r1 =>
          rcases r1 with ⟨g1, cs1, n1⟩
          simp only [h1, Option.bind_some] at hEnc
          cases h2 : symValidPredRefs tbl selfIdx refs sv n1 with
          | none => simp [h2] at hEnc
          | some r2 =>
            rcases r2 with ⟨g2, cs2, n2⟩
            simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnc
            rcases hEnc with ⟨rfl, rfl, rfl⟩
            rcases symValidVariants_sound hTbl selfIdx vs sv v n env hle hAg0 hsv h1 with
              ⟨hn1, env1, hAg1, hcs1, hg1⟩
            rcases symValidPredRefs_sound hTbl selfIdx refs sv v n1 env1
              (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle))
              (SymVal.Rel.mono hn1 hAg1 hsv) h2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
            refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
            · intro c hc
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact (hcs1 c hc1).mono hn2 hAg2
              · exact hcs2 c hc2
            · simp only [SymBool.eval_mkAnd, RefBaseTy.validAt]
              rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]
    | .brand _ _, .brand _ inner refs, sv, v, n, env, hle, hAg0, hsv, g, cs, n', hEnc => by
        rw [symValidBase] at hEnc
        cases h1 : symValidBase tbl selfIdx inner sv n with
        | none => simp [h1] at hEnc
        | some r1 =>
          rcases r1 with ⟨g1, cs1, n1⟩
          simp only [h1, Option.bind_some] at hEnc
          cases h2 : symValidPredRefs tbl selfIdx refs sv n1 with
          | none => simp [h2] at hEnc
          | some r2 =>
            rcases r2 with ⟨g2, cs2, n2⟩
            simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnc
            rcases hEnc with ⟨rfl, rfl, rfl⟩
            rcases symValidBase_sound hTbl selfIdx inner sv v n env hle hAg0 hsv h1 with
              ⟨hn1, env1, hAg1, hcs1, hg1⟩
            rcases symValidPredRefs_sound hTbl selfIdx refs sv v n1 env1
              (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle))
              (SymVal.Rel.mono hn1 hAg1 hsv) h2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
            refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
            · intro c hc
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact (hcs1 c hc1).mono hn2 hAg2
              · exact hcs2 c hc2
            · simp only [SymBool.eval_mkAnd, RefBaseTy.validAt]
              rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]
  termination_by _ rb _ _ _ _ _ _ _ _ _ _ _ => sizeOf rb

  private theorem symValidFields_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
      {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0) (selfIdx : Fin p.numMods) :
      ∀ {fs : List (String × Bool × BaseTy)} (rfs : RefFields p.pol fs)
        (sv : SymVal tsSymPrimSig (fun _ => Unit) (fieldsToRTy fs))
        (v : SemTy (fun _ => Unit) (fieldsToRTy fs))
        (n : Nat) (env : SymValEnv),
        tbl.nextId ≤ n → AgreesBelow tbl.nextId env0 env → SymVal.Rel n env sv v →
        ∀ {g : SymBool} {cs : List SymBool} {n' : Nat},
          symValidFields tbl selfIdx rfs sv n = some (g, cs, n') →
          n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
            (∀ c ∈ cs, StableTrue n' env' c) ∧
            (∀ env'', AgreesBelow n' env' env'' →
              g.eval env'' = RefFields.validAt (p.resolvePredEnv selfIdx) rfs v)
    | [], .nil, (), (), n, env, _, _, _, _, _, _, hEnc => by
        rw [symValidFields] at hEnc
        cases hEnc
        exact ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun _ _ => rfl⟩
    | (_, opt, _) :: _, .cons _ _ hb hOpt tl, (sv, sr), (v, r), n, env, hle, hAg0, hsv, g, cs, n', hEnc => by
        rw [symValidFields] at hEnc
        cases h1 : symValidOptWith tbl selfIdx opt (symValidBase tbl selfIdx hb) hOpt sv n with
        | none => simp [h1] at hEnc
        | some r1 =>
          rcases r1 with ⟨g1, cs1, n1⟩
          simp only [h1, Option.bind_some] at hEnc
          cases h2 : symValidFields tbl selfIdx tl sr n1 with
          | none => simp [h2] at hEnc
          | some r2 =>
            rcases r2 with ⟨g2, cs2, n2⟩
            simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnc
            rcases hEnc with ⟨rfl, rfl, rfl⟩
            rcases symValidOptWith_sound hTbl selfIdx opt
              (fun sa x k envK hk hAgK hR => symValidBase_sound hTbl selfIdx hb sa x k envK hk hAgK hR)
              hOpt sv v n env hle hAg0 hsv.1 h1 with ⟨hn1, env1, hAg1, hcs1, hg1⟩
            rcases symValidFields_sound hTbl selfIdx tl sr r n1 env1
              (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle))
              (SymVal.Rel.mono hn1 hAg1 hsv.2) h2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
            refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
            · intro c hc
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact (hcs1 c hc1).mono hn2 hAg2
              · exact hcs2 c hc2
            · simp only [SymBool.eval_mkAnd, RefFields.validAt]
              rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]
  termination_by _ rfs _ _ _ _ _ _ _ _ _ _ _ => sizeOf rfs

  private theorem symValidVariants_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
      {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0) (selfIdx : Fin p.numMods) :
      ∀ {vs : List (String × List (String × Bool × BaseTy))} (rvs : RefVariants p.pol vs)
        (sv : SymVal tsSymPrimSig (fun _ => Unit) (variantsToRTy vs))
        (v : SemTy (fun _ => Unit) (variantsToRTy vs))
        (n : Nat) (env : SymValEnv),
        tbl.nextId ≤ n → AgreesBelow tbl.nextId env0 env → SymVal.Rel n env sv v →
        ∀ {g : SymBool} {cs : List SymBool} {n' : Nat},
          symValidVariants tbl selfIdx rvs sv n = some (g, cs, n') →
          n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
            (∀ c ∈ cs, StableTrue n' env' c) ∧
            (∀ env'', AgreesBelow n' env' env'' →
              g.eval env'' = RefVariants.validAt (p.resolvePredEnv selfIdx) rvs v)
    | [], .nil, (), (), n, env, _, _, _, _, _, _, hEnc => by
        rw [symValidVariants] at hEnc
        cases hEnc
        exact ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun _ _ => rfl⟩
    | [(_, _)], .cons _ fs .nil, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidVariants] at hEnc
        exact symValidFields_sound hTbl selfIdx fs sv v n env hle hAg0 hsv hEnc
    | (_, _) :: _ :: _, .cons _ fs (.cons t₂ fs₂ rest), sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidVariants] at hEnc
        rcases symValidSum_sound (tblN := tbl.nextId) (env0 := env0)
          (gl := RefFields.validAt (p.resolvePredEnv selfIdx) fs)
          (gr := RefVariants.validAt (p.resolvePredEnv selfIdx) (.cons t₂ fs₂ rest))
          (fun sa x k envK hk hAgK hR => symValidFields_sound hTbl selfIdx fs sa x k envK hk hAgK hR)
          (fun sb y k envK hk hAgK hR =>
            symValidVariants_sound hTbl selfIdx (.cons t₂ fs₂ rest) sb y k envK hk hAgK hR)
          sv v n env hle hAg0 hsv hEnc with ⟨hn', env', hAg', hcs', hg'⟩
        refine ⟨hn', env', hAg', hcs', fun e'' hA => ?_⟩
        rw [hg' e'' hA]
        cases v <;> rfl
  termination_by _ rvs _ _ _ _ _ _ _ _ _ _ _ => sizeOf rvs
end

/-- Full structural symbolic assumption encoder for `RefOf`. -/
def symValidOf {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods)
    {d : DataTy} (r : RefOf p.pol d)
    (sv : SymVal tsSymPrimSig (fun _ => Unit) d.toRTy) (n : Nat) :
    Option (SymBool × List SymBool × Nat) :=
  symValidOptWith tbl selfIdx d.opt (symValidBase tbl selfIdx r.base) r.optRefs sv n

private theorem symValidOf_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
    {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0) (selfIdx : Fin p.numMods)
    {d : DataTy} (r : RefOf p.pol d)
    (sv : SymVal tsSymPrimSig (fun _ => Unit) d.toRTy) (v : SemTy (fun _ => Unit) d.toRTy)
    (n : Nat) (env : SymValEnv) (hle : tbl.nextId ≤ n) (hAg0 : AgreesBelow tbl.nextId env0 env)
    (hsv : SymVal.Rel n env sv v)
    {g : SymBool} {cs : List SymBool} {n' : Nat}
    (hEnc : symValidOf tbl selfIdx r sv n = some (g, cs, n')) :
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
      (∀ c ∈ cs, StableTrue n' env' c) ∧
      (∀ env'', AgreesBelow n' env' env'' →
        g.eval env'' = r.validAt (p.resolvePredEnv selfIdx) v) :=
  symValidOptWith_sound hTbl selfIdx d.opt
    (fun sa x k envK hk hAgK hR => symValidBase_sound hTbl selfIdx r.base sa x k envK hk hAgK hR)
    r.optRefs sv v n env hle hAg0 hsv hEnc

/-- Full structural symbolic assumption encoder for parameter telescopes `RefParams`. -/
def symValidParams {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
    ∀ {ds : List DataTy}, RefParams p.pol ds →
      SymEnv tsSymPrimSig (fun _ => Unit) (ds.map DataTy.toRTy) → Nat →
      Option (SymBool × List SymBool × Nat)
  | [], .nil, (), n => some (.const true, [], n)
  | _ :: _, .cons h tl, (sv, sγ), n =>
      (symValidOf tbl selfIdx h sv n).bind fun (g1, cs1, n1) =>
        (symValidParams tbl selfIdx tl sγ n1).map fun (g2, cs2, n2) =>
          (SymBool.mkAnd g1 g2, cs1 ++ cs2, n2)

private theorem symValidParams_eval_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
    {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0) (selfIdx : Fin p.numMods) :
    ∀ {ds : List DataTy} (rps : RefParams p.pol ds)
      (sγ : SymEnv tsSymPrimSig (fun _ => Unit) (ds.map DataTy.toRTy))
      (γ : SemEnv (fun _ => Unit) (ds.map DataTy.toRTy))
      (n : Nat) (env : SymValEnv),
      tbl.nextId ≤ n → AgreesBelow tbl.nextId env0 env → SymEnv.Rel n env sγ γ →
      ∀ {g : SymBool} {cs : List SymBool} {n' : Nat},
        symValidParams tbl selfIdx rps sγ n = some (g, cs, n') →
        n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
          (∀ c ∈ cs, StableTrue n' env' c) ∧
          (∀ env'', AgreesBelow n' env' env'' →
            g.eval env'' = rps.allValidAt (p.resolvePredEnv selfIdx) γ)
  | [], .nil, (), (), n, env, _, _, _, _, _, _, hEnc => by
      cases hEnc
      exact ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | _ :: _, .cons h tl, (sv, sγ), (v, γ), n, env, hle, hAg0, hR, g, cs, n', hEnc => by
      rw [symValidParams] at hEnc
      cases h1 : symValidOf tbl selfIdx h sv n with
      | none => simp [h1] at hEnc
      | some r1 =>
        rcases r1 with ⟨g1, cs1, n1⟩
        simp only [h1, Option.bind_some] at hEnc
        cases h2 : symValidParams tbl selfIdx tl sγ n1 with
        | none => simp [h2] at hEnc
        | some r2 =>
          rcases r2 with ⟨g2, cs2, n2⟩
          simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnc
          rcases hEnc with ⟨rfl, rfl, rfl⟩
          rcases symValidOf_sound hTbl selfIdx h sv v n env hle hAg0 hR.1 h1 with
            ⟨hn1, env1, hAg1, hcs1, hg1⟩
          rcases symValidParams_eval_sound hTbl selfIdx tl sγ γ n1 env1
            (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle))
            (SymEnv.Rel.mono hn1 hAg1 hR.2) h2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
          refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
          · intro c hc
            rcases List.mem_append.mp hc with hc1 | hc2
            · exact (hcs1 c hc1).mono hn2 hAg2
            · exact hcs2 c hc2
          · simp only [SymBool.eval_mkAnd, RefParams.allValidAt]
            rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]

/-- Soundness of `symValidParams`: whenever `paramRefs.allValidAt (p.resolvePredEnv selfIdx) paramEnv = true`
    and `SymEnv.Rel n env paramSymEnv paramEnv`, the returned `(refGuard, refCs, n')` yields an
    extension `env'` agreeing below `n` where `refGuard` and all `g ∈ refCs` are `StableTrue n' env'`. -/
theorem symValidParams_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
    {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0) (selfIdx : Fin p.numMods)
    {ds : List DataTy} (paramRefs : RefParams p.pol ds)
    (paramSymEnv : SymEnv tsSymPrimSig (fun _ => Unit) (ds.map DataTy.toRTy))
    (paramEnv : SemEnv (fun _ => Unit) (ds.map DataTy.toRTy))
    (n : Nat) (env : SymValEnv) (hle : tbl.nextId ≤ n) (hAg0 : AgreesBelow tbl.nextId env0 env)
    (hRel : SymEnv.Rel n env paramSymEnv paramEnv)
    (hValid : paramRefs.allValidAt (p.resolvePredEnv selfIdx) paramEnv = true)
    {refGuard : SymBool} {refCs : List SymBool} {n' : Nat}
    (hEnc : symValidParams tbl selfIdx paramRefs paramSymEnv n = some (refGuard, refCs, n')) :
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
      StableTrue n' env' refGuard ∧ (∀ g ∈ refCs, StableTrue n' env' g) := by
  rcases symValidParams_eval_sound hTbl selfIdx paramRefs paramSymEnv paramEnv n env hle hAg0 hRel hEnc with
    ⟨hn', env', hAg', hcs', hg'⟩
  exact ⟨hn', env', hAg', fun e'' hA => (hg' e'' hA).trans hValid, hcs'⟩

/-! ## 4. Unit-Propagating Guarded Refuter (`arithCheckGuardedBool`) & Top-Level Dischargers -/

/-- Default symbolic branch split cap for Layer 2 arithmetic & string-equality discharge. -/
def arithMaxBranches : Nat := 128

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

private def arithRefuteDFS :
    Nat → Nat → List SymAtom → List (Bool × SymBool) → List (Bool × SymBool) → Option Nat
  | 0, _, _, _, _ => none
  | fuel + 1, budget, atoms, [], splits =>
      match extractFirst (isReadySplit atoms) splits with
      | some ((pos, b), restSplits) =>
          match evalKnown atoms b with
          | some v =>
              if v != pos then some budget
              else arithRefuteDFS fuel budget atoms [] restSplits
          | none =>
            match pos, b with
            | true, .or x y =>
                match evalKnown atoms x, evalKnown atoms y with
                | some true, _ | _, some true => arithRefuteDFS fuel budget atoms [] restSplits
                | some false, _ => arithRefuteDFS fuel budget atoms [(true, y)] restSplits
                | _, some false => arithRefuteDFS fuel budget atoms [(true, x)] restSplits
                | none, none => none
            | false, .and x y =>
                match evalKnown atoms x, evalKnown atoms y with
                | some false, _ | _, some false => arithRefuteDFS fuel budget atoms [] restSplits
                | some true, _ => arithRefuteDFS fuel budget atoms [(false, y)] restSplits
                | _, some true => arithRefuteDFS fuel budget atoms [(false, x)] restSplits
                | none, none => none
            | p, .ite c t e =>
                match evalKnown atoms c with
                | some true  => arithRefuteDFS fuel budget atoms [(p, t)] restSplits
                | some false => arithRefuteDFS fuel budget atoms [(p, e)] restSplits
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
                (arithRefuteDFS fuel (budget - 1) atoms [(true, x)] restSplits).bind fun rem =>
                  arithRefuteDFS fuel rem atoms [(false, x), (true, y)] restSplits
            | false, .and x y =>
                (arithRefuteDFS fuel (budget - 1) atoms [(false, x)] restSplits).bind fun rem =>
                  arithRefuteDFS fuel rem atoms [(true, x), (false, y)] restSplits
            | p, .ite c t e =>
                (arithRefuteDFS fuel (budget - 1) atoms [(true, c), (p, t)] restSplits).bind fun rem =>
                  arithRefuteDFS fuel rem atoms [(false, c), (p, e)] restSplits
            | _, _ => none
  | fuel + 1, budget, atoms, (pos, b) :: restWork, splits =>
      match pos, b with
      | true,  .const false => some budget
      | false, .const true  => some budget
      | true,  .const true  => arithRefuteDFS fuel budget atoms restWork splits
      | false, .const false => arithRefuteDFS fuel budget atoms restWork splits
      | p,     .not x       => arithRefuteDFS fuel budget atoms ((!p, x) :: restWork) splits
      | true,  .atom a      =>
          if a.negate ∈ atoms then some budget
          else arithRefuteDFS fuel budget (if a ∈ atoms then atoms else a :: atoms) restWork splits
      | false, .atom a      =>
          let na := a.negate
          if a ∈ atoms then some budget
          else arithRefuteDFS fuel budget (if na ∈ atoms then atoms else na :: atoms) restWork splits
      | true,  .and x y     => arithRefuteDFS fuel budget atoms ((true, x) :: (true, y) :: restWork) splits
      | false, .or x y      => arithRefuteDFS fuel budget atoms ((false, x) :: (false, y) :: restWork) splits
      | p,     other        => arithRefuteDFS fuel budget atoms restWork ((p, other) :: splits)

private theorem arithRefuteDFS_sound :
    ∀ (fuel budget : Nat) (atoms : List SymAtom) (work splits : List (Bool × SymBool)) (rem : Nat),
      arithRefuteDFS fuel budget atoms work splits = some rem →
      ∀ env, (∀ a ∈ atoms, a.holds env) →
             (∀ p ∈ work, p.2.eval env = p.1) →
             (∀ p ∈ splits, p.2.eval env = p.1) → False
  | 0, _, _, _, _, _, h, _, _, _, _ => by cases h
  | fuel + 1, budget, atoms, [], splits, rem, h, env, hA, _, hS => by
      dsimp [arithRefuteDFS] at h
      cases hReady : extractFirst (isReadySplit atoms) splits with
      | some pr =>
        rcases pr with ⟨⟨pos, b⟩, restS⟩
        simp only [hReady] at h
        rcases extractFirst_sound hReady with ⟨hMem, hSub⟩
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
          · exact arithRefuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
        | none =>
          simp only [hEvB] at h
          cases pos <;> cases b <;> try cases h
          · rename_i x y
            cases hx : evalKnown atoms x with
            | some vx =>
              cases vx with
              | false =>
                simp only [hx] at h
                exact arithRefuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
              | true =>
                have hxt : x.eval env = true := evalKnown_sound atoms env hA x true hx
                have hyf : y.eval env = false := by simp [SymBool.eval, hxt] at hsp; exact hsp
                cases hy : evalKnown atoms y with
                | some vy =>
                  cases vy with
                  | false =>
                    simp only [hx, hy] at h
                    exact arithRefuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
                  | true =>
                    simp only [hx, hy] at h
                    exact arithRefuteDFS_sound fuel budget atoms [(false, y)] restS rem h env hA (by simp [hyf]) hR
                | none =>
                  simp only [hx, hy] at h
                  exact arithRefuteDFS_sound fuel budget atoms [(false, y)] restS rem h env hA (by simp [hyf]) hR
            | none =>
              cases hy : evalKnown atoms y with
              | some vy =>
                cases vy with
                | false =>
                  simp only [hx, hy] at h
                  exact arithRefuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
                | true =>
                  have hyt : y.eval env = true := evalKnown_sound atoms env hA y true hy
                  have hxf : x.eval env = false := by simp [SymBool.eval, hyt] at hsp; exact hsp
                  simp only [hx, hy] at h
                  exact arithRefuteDFS_sound fuel budget atoms [(false, x)] restS rem h env hA (by simp [hxf]) hR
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
                exact arithRefuteDFS_sound fuel budget atoms [(false, t)] restS rem h env hA (by simp [htf]) hR
              | false =>
                simp only [hc] at h
                have hef : e.eval env = false := by simp [SymBool.eval, hcv] at hsp; exact hsp
                exact arithRefuteDFS_sound fuel budget atoms [(false, e)] restS rem h env hA (by simp [hef]) hR
          · rename_i x y
            cases hx : evalKnown atoms x with
            | some vx =>
              cases vx with
              | true =>
                simp only [hx] at h
                exact arithRefuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
              | false =>
                have hxf : x.eval env = false := evalKnown_sound atoms env hA x false hx
                have hyt : y.eval env = true := by simp [SymBool.eval, hxf] at hsp; exact hsp
                cases hy : evalKnown atoms y with
                | some vy =>
                  cases vy with
                  | true =>
                    simp only [hx, hy] at h
                    exact arithRefuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
                  | false =>
                    simp only [hx, hy] at h
                    exact arithRefuteDFS_sound fuel budget atoms [(true, y)] restS rem h env hA (by simp [hyt]) hR
                | none =>
                  simp only [hx, hy] at h
                  exact arithRefuteDFS_sound fuel budget atoms [(true, y)] restS rem h env hA (by simp [hyt]) hR
            | none =>
              cases hy : evalKnown atoms y with
              | some vy =>
                cases vy with
                | true =>
                  simp only [hx, hy] at h
                  exact arithRefuteDFS_sound fuel budget atoms [] restS rem h env hA (fun _ hm => nomatch hm) hR
                | false =>
                  have hyf : y.eval env = false := evalKnown_sound atoms env hA y false hy
                  have hxt : x.eval env = true := by simp [SymBool.eval, hyf] at hsp; exact hsp
                  simp only [hx, hy] at h
                  exact arithRefuteDFS_sound fuel budget atoms [(true, x)] restS rem h env hA (by simp [hxt]) hR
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
                exact arithRefuteDFS_sound fuel budget atoms [(true, t)] restS rem h env hA (by simp [htt]) hR
              | false =>
                simp only [hc] at h
                have het : e.eval env = true := by simp [SymBool.eval, hcv] at hsp; exact hsp
                exact arithRefuteDFS_sound fuel budget atoms [(true, e)] restS rem h env hA (by simp [het]) hR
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
                cases h1 : arithRefuteDFS fuel (budget - 1) atoms [(false, x)] restS with
                | none => simp [h1] at h
                | some r1 =>
                  simp only [h1, Option.bind_some] at h
                  cases hx : x.eval env
                  · exact arithRefuteDFS_sound fuel (budget - 1) atoms [(false, x)] restS r1 h1 env hA (by simp [hx]) hR
                  · have hy : y.eval env = false := by simp [SymBool.eval, hx] at hsp; exact hsp
                    exact arithRefuteDFS_sound fuel r1 atoms [(true, x), (false, y)] restS rem h env hA (by simp [hx, hy]) hR
              · rename_i c t e
                cases h1 : arithRefuteDFS fuel (budget - 1) atoms [(true, c), (false, t)] restS with
                | none => simp [h1] at h
                | some r1 =>
                  simp only [h1, Option.bind_some] at h
                  cases hc : c.eval env
                  · have he : e.eval env = false := by simp [SymBool.eval, hc] at hsp; exact hsp
                    exact arithRefuteDFS_sound fuel r1 atoms [(false, c), (false, e)] restS rem h env hA (by simp [hc, he]) hR
                  · have ht : t.eval env = false := by simp [SymBool.eval, hc] at hsp; exact hsp
                    exact arithRefuteDFS_sound fuel (budget - 1) atoms [(true, c), (false, t)] restS r1 h1 env hA (by simp [hc, ht]) hR
              · rename_i x y
                cases h1 : arithRefuteDFS fuel (budget - 1) atoms [(true, x)] restS with
                | none => simp [h1] at h
                | some r1 =>
                  simp only [h1, Option.bind_some] at h
                  cases hx : x.eval env
                  · have hy : y.eval env = true := by simp [SymBool.eval, hx] at hsp; exact hsp
                    exact arithRefuteDFS_sound fuel r1 atoms [(false, x), (true, y)] restS rem h env hA (by simp [hx, hy]) hR
                  · exact arithRefuteDFS_sound fuel (budget - 1) atoms [(true, x)] restS r1 h1 env hA (by simp [hx]) hR
              · rename_i c t e
                cases h1 : arithRefuteDFS fuel (budget - 1) atoms [(true, c), (true, t)] restS with
                | none => simp [h1] at h
                | some r1 =>
                  simp only [h1, Option.bind_some] at h
                  cases hc : c.eval env
                  · have he : e.eval env = true := by simp [SymBool.eval, hc] at hsp; exact hsp
                    exact arithRefuteDFS_sound fuel r1 atoms [(false, c), (true, e)] restS rem h env hA (by simp [hc, he]) hR
                  · have ht : t.eval env = true := by simp [SymBool.eval, hc] at hsp; exact hsp
                    exact arithRefuteDFS_sound fuel (budget - 1) atoms [(true, c), (true, t)] restS r1 h1 env hA (by simp [hc, ht]) hR
  | fuel + 1, budget, atoms, (pos, b) :: restW, splits, rem, h, env, hA, hW, hS => by
      have hH := hW (pos, b) (List.mem_cons_self ..)
      have hT : ∀ p ∈ restW, p.2.eval env = p.1 := fun p hp => hW p (List.mem_cons_of_mem _ hp)
      dsimp [arithRefuteDFS] at h
      cases pos <;> cases b
      · rename_i v; cases v
        · exact arithRefuteDFS_sound fuel budget atoms restW splits rem h env hA hT hS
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
          exact arithRefuteDFS_sound fuel budget _ restW splits rem h env
            (by split; exact hA; intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hna; exact hA x hx') hT hS
      · rename_i x
        have hx : x.eval env = true := by simp [SymBool.eval] at hH; exact hH
        exact arithRefuteDFS_sound fuel budget atoms ((true, x) :: restW) splits rem h env hA
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact hT p hp') hS
      · exact arithRefuteDFS_sound fuel budget atoms restW ((false, _) :: splits) rem h env hA hT
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hH; exact hS p hp')
      · rename_i x y
        simp only [SymBool.eval, Bool.or_eq_false_iff] at hH
        exact arithRefuteDFS_sound fuel budget atoms ((false, x) :: (false, y) :: restW) splits rem h env hA
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp1
            · exact hH.1
            · rcases List.mem_cons.mp hp1 with rfl | hp2
              · exact hH.2
              · exact hT p hp2) hS
      · exact arithRefuteDFS_sound fuel budget atoms restW ((false, _) :: splits) rem h env hA hT
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hH; exact hS p hp')
      · rename_i v; cases v
        · simp [SymBool.eval] at hH
        · exact arithRefuteDFS_sound fuel budget atoms restW splits rem h env hA hT hS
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
          exact arithRefuteDFS_sound fuel budget _ restW splits rem h env
            (by split; exact hA; intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hA x hx') hT hS
      · rename_i x
        have hx : x.eval env = false := by simp [SymBool.eval] at hH; exact hH
        exact arithRefuteDFS_sound fuel budget atoms ((false, x) :: restW) splits rem h env hA
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact hT p hp') hS
      · rename_i x y
        simp only [SymBool.eval, Bool.and_eq_true] at hH
        exact arithRefuteDFS_sound fuel budget atoms ((true, x) :: (true, y) :: restW) splits rem h env hA
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp1
            · exact hH.1
            · rcases List.mem_cons.mp hp1 with rfl | hp2
              · exact hH.2
              · exact hT p hp2) hS
      · exact arithRefuteDFS_sound fuel budget atoms restW ((true, _) :: splits) rem h env hA hT
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hH; exact hS p hp')
      · exact arithRefuteDFS_sound fuel budget atoms restW ((true, _) :: splits) rem h env hA hT
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hH; exact hS p hp')

private def arithCheckFuel (guards : List SymBool) (goal : SymBool) (maxBranches : Nat) : Nat :=
  let sz := goal.size + guards.foldl (fun acc g => acc + g.size) 0
  (maxBranches * 2 + 2) * (sz * 4 + 16) + 256

/-- Certified unit-propagating guarded boolean validity checker backed by `checkAtomsUnsat_sound`. -/
def arithCheckGuardedBool (guards : List SymBool) (goal : SymBool)
    (maxBranches : Nat := arithMaxBranches) : Bool :=
  (arithRefuteDFS (arithCheckFuel guards goal maxBranches) maxBranches []
    ((false, goal) :: guards.map (true, ·)) []).isSome

theorem arithCheckGuardedBool_sound (guards : List SymBool) (goal : SymBool) (maxBranches : Nat)
    (h : arithCheckGuardedBool guards goal maxBranches = true) :
    ∀ env, (∀ g ∈ guards, g.eval env = true) → goal.eval env = true := by
  intro env hGs
  dsimp [arithCheckGuardedBool] at h
  cases hg : goal.eval env with
  | true => rfl
  | false =>
    exfalso
    cases hr : arithRefuteDFS (arithCheckFuel guards goal maxBranches) maxBranches []
        ((false, goal) :: guards.map (true, ·)) [] with
    | none => simp [hr] at h
    | some rem =>
      exact arithRefuteDFS_sound (arithCheckFuel guards goal maxBranches) maxBranches [] _ [] rem hr env
        (fun _ hm => nomatch hm)
        (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hg
          · rcases List.mem_map.mp hp' with ⟨g, hgm, rfl⟩
            exact hGs g hgm)
        (fun _ hm => nomatch hm)

private def arithCheckPath {pol : BoundaryPolicy} {m : Mod}
    (maxBranches : Nat := arithMaxBranches) {Γ Δ : List (RTy tsPrimSig)}
    (path : PathFrame tsPrimSig pol m Γ Δ) (check : Term tsPrimSig pol m Δ .bool)
    (init : List (SymPathBranch tsSymPrimSig (fun _ => Unit) Γ)) : Bool :=
  match symEvalPath tsSymPrimSig maxBranches path init with
  | none => false
  | some bs => bs.all fun br =>
      let (sCheck, cs, _) := symDenote tsSymPrimSig check br.senv br.nextId
      arithCheckGuardedBool (cs ++ br.guards) sCheck maxBranches

private theorem arithCheckPath_sound {pol : BoundaryPolicy} {m : Mod} {maxBranches : Nat}
    {Γ Δ : List (RTy tsPrimSig)}
    (path : PathFrame tsPrimSig pol m Γ Δ) (check : Term tsPrimSig pol m Δ .bool)
    (init : List (SymPathBranch tsSymPrimSig (fun _ => Unit) Γ))
    (hCheck : arithCheckPath maxBranches path check init = true) :
    ∀ (γ : SemEnv (fun _ => Unit) Γ) (δ : SemEnv (fun _ => Unit) Δ) (env : SymValEnv),
      evalPath (ρ := fun _ => Unit) path γ = some δ →
      (∃ br ∈ init, (∀ g ∈ br.guards, StableTrue br.nextId env g) ∧ SymEnv.Rel br.nextId env br.senv γ) →
      denote (ρ := fun _ => Unit) check δ = true := by
  dsimp [arithCheckPath] at hCheck
  cases hev : symEvalPath tsSymPrimSig maxBranches path init with
  | none => simp [hev] at hCheck
  | some bs =>
    simp only [hev] at hCheck
    intro γ δ env hp hCov
    rcases symEvalPath_sound tsSymPrimSig path init bs hev γ δ env hp hCov with
      ⟨br', hm', env1, hgs1, hr1⟩
    rcases symDenote_sound tsSymPrimSig check br'.senv δ br'.nextId env1 hr1 with
      ⟨_, env2, hAg2, hcs2, hr2⟩
    have hGs2 : ∀ g ∈ (symDenote tsSymPrimSig check br'.senv br'.nextId).2.1 ++ br'.guards,
        g.eval env2 = true :=
      fun g hg => (List.mem_append.mp hg).elim (fun h1 => (hcs2 g h1).eval) (fun h2 => hgs1 g h2 env2 hAg2)
    have hEv := arithCheckGuardedBool_sound _ _ maxBranches (List.all_eq_true.mp hCheck br' hm') env2 hGs2
    exact (hr2 env2 (AgreesBelow.refl _ env2)).symm.trans hEv

private theorem castSymEnv_rel {Γ₁ Γ₂ : List (RTy tsPrimSig)} (hEq : Γ₁ = Γ₂)
    {n : Nat} {env : SymValEnv}
    {sγ : SymEnv tsSymPrimSig (fun _ => Unit) Γ₂}
    {γ : SemEnv (fun _ => Unit) Γ₂}
    (hR : SymEnv.Rel n env sγ γ) :
    SymEnv.Rel n env (hEq.symm ▸ sγ) (hEq.symm ▸ γ) := by
  cases hEq
  exact hR

/-- Computable symbolic linear-arithmetic & string-equality discharger for an `ensures` `ModObl`
    using a precomputed `ProjectSymTable`. -/
def arithDischargeEnsuresWithTable (p : VerifiedProject) (tbl : ProjectSymTable p)
    (i : Fin p.numMods) (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches) : Bool :=
  match tbl.depSymEnv i with
  | none => false
  | some depSymEnv =>
      match symFreshEnv tsSymPrimSig (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy) tbl.nextId with
      | none => false
      | some (paramSymEnv, nParam) =>
          match symValidParams tbl i mobl.paramRefs paramSymEnv nParam with
          | none => false
          | some (refGuard, refCs, nRef) =>
              let initBranch : SymPathBranch tsSymPrimSig (fun _ => Unit)
                  (mobl.obl.paramΓ ++ (p.dag.impl i).impTys) :=
                { guards := refGuard :: refCs ++ tbl.guards
                  senv   := appendSymEnv (mobl.hParamΓ.symm ▸ paramSymEnv) depSymEnv
                  nextId := nRef }
              arithCheckPath maxBranches mobl.obl.path mobl.obl.check [initBranch]

/-- Standalone computable `ensures` discharger (builds `buildProjectSymTable p` on demand). -/
def arithDischargeEnsures (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches) : Bool :=
  arithDischargeEnsuresWithTable p (buildProjectSymTable p) i mobl maxBranches

private theorem arithDischargeEnsuresWithTable_sound_aux (p : VerifiedProject)
    (tbl : ProjectSymTable p) {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0)
    (i : Fin p.numMods) (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeEnsuresWithTable p tbl i mobl maxBranches = true) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) := by
  dsimp [arithDischargeEnsuresWithTable] at h
  cases hDep : tbl.depSymEnv i with
  | none => simp [hDep] at h
  | some depSymEnv =>
    simp only [hDep] at h
    cases hFresh : symFreshEnv tsSymPrimSig (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy) tbl.nextId with
    | none => simp [hFresh] at h
    | some pFresh =>
      rcases pFresh with ⟨paramSymEnv, nParam⟩
      simp only [hFresh] at h
      cases hRef : symValidParams tbl i mobl.paramRefs paramSymEnv nParam with
      | none => simp [hRef] at h
      | some pRef =>
        rcases pRef with ⟨refGuard, refCs, nRef⟩
        simp only [hRef] at h
        have hF := symFreshEnv_sound tsSymPrimSig (fun _ => Unit)
          (mobl.paramTys.map DataTy.toRTy) tbl.nextId paramSymEnv nParam hFresh
        intro γ
        dsimp [ModObl.evalAt]
        cases hVal : mobl.paramRefs.allValidAt (p.resolvePredEnv i) γ with
        | false => trivial
        | true =>
          simp only [↓reduceIte]
          cases hp : evalPath (ρ := fun _ => Unit) mobl.obl.path
              (appendEnv (mobl.hParamΓ.symm ▸ γ) (p.evalDepEnv i)) with
          | none => trivial
          | some δ =>
            rcases hF.2 γ env0 with ⟨env1, hAg1, hParamRel⟩
            rcases symValidParams_sound hTbl i mobl.paramRefs paramSymEnv γ nParam env1
              hF.1 hAg1 hParamRel hVal hRef with ⟨hnRef, env2, hAg2, hGuardStab, hRefCsStab⟩
            have hTblLe : tbl.nextId ≤ nRef := Nat.le_trans hF.1 hnRef
            have hTblAg : AgreesBelow tbl.nextId env0 env2 := hAg1.trans (hAg2.mono hF.1)
            have hGs : ∀ g ∈ refGuard :: refCs ++ tbl.guards, StableTrue nRef env2 g := fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact hGuardStab
              · rcases List.mem_append.mp hg' with h1 | h2
                · exact hRefCsStab g h1
                · exact (hTbl.1 g h2).mono hTblLe hTblAg
            have hParamRel2 : SymEnv.Rel nRef env2 paramSymEnv γ :=
              SymEnv.Rel.mono hnRef hAg2 hParamRel
            have hDepRel2 : SymEnv.Rel nRef env2 depSymEnv (p.evalDepEnv i) :=
              SymEnv.Rel.mono hTblLe hTblAg (hTbl.2.1 i depSymEnv hDep)
            exact arithCheckPath_sound mobl.obl.path mobl.obl.check _ h
              (appendEnv (mobl.hParamΓ.symm ▸ γ) (p.evalDepEnv i)) δ env2 hp
              ⟨_, List.mem_cons_self .., hGs,
                appendSymEnv_rel (castSymEnv_rel mobl.hParamΓ hParamRel2) hDepRel2⟩

theorem arithDischargeEnsuresWithTable_sound (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeEnsuresWithTable p (buildProjectSymTable p) i mobl maxBranches = true) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) :=
  let ⟨_, hTbl⟩ := buildProjectSymTable_sound p
  arithDischargeEnsuresWithTable_sound_aux p (buildProjectSymTable p) hTbl i mobl maxBranches h

theorem arithDischargeEnsures_sound (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeEnsures p i mobl maxBranches = true) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) :=
  arithDischargeEnsuresWithTable_sound p i mobl maxBranches h

/-- Vacuity-guarded certified `ensures` discharger: returns `.proved` ONLY when BOTH
    universal symbolic discharge succeeds AND `reachWitness? = some γ₀` evaluates to `some true`
    (guaranteeing contradictory preconditions like `x > 10 && x < 5` can NEVER launder to `[P]`). -/
def arithCertifyEnsuresWithTable (p : VerifiedProject) (tbl : ProjectSymTable p)
    (i : Fin p.numMods) (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (reachWitness? : Option (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)))
    (maxBranches : Nat := arithMaxBranches) :
    DischargeOutcome (mobl.paramTys.map DataTy.toRTy) :=
  if arithDischargeEnsuresWithTable p tbl i mobl maxBranches then
    match reachWitness? with
    | some γ₀ =>
        if mobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) γ₀ == some true then
          .proved
        else
          .unknown
    | none => .unknown
  else
    .unknown

def arithCertifyEnsures (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (reachWitness? : Option (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)))
    (maxBranches : Nat := arithMaxBranches) :
    DischargeOutcome (mobl.paramTys.map DataTy.toRTy) :=
  arithCertifyEnsuresWithTable p (buildProjectSymTable p) i mobl reachWitness? maxBranches

theorem arithCertifyEnsuresWithTable_proved (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (reachWitness? : Option (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)))
    (maxBranches : Nat := arithMaxBranches)
    (h : arithCertifyEnsuresWithTable p (buildProjectSymTable p) i mobl reachWitness? maxBranches = .proved) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) ∧
    ∃ γ₀, mobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) γ₀ = some true := by
  dsimp [arithCertifyEnsuresWithTable] at h
  cases hd : arithDischargeEnsuresWithTable p (buildProjectSymTable p) i mobl maxBranches with
  | false => simp [hd] at h
  | true =>
    simp only [hd, ↓reduceIte] at h
    cases reachWitness? with
    | none => cases h
    | some γ₀ =>
      dsimp only at h
      split at h
      · rename_i hw
        exact ⟨arithDischargeEnsuresWithTable_sound p i mobl maxBranches hd, γ₀, eq_of_beq hw⟩
      · cases h

/-- Machine-checked non-vacuous certification theorem for `arithCertifyEnsures`. -/
theorem arithCertifyEnsures_proved (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (reachWitness? : Option (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)))
    (maxBranches : Nat := arithMaxBranches)
    (h : arithCertifyEnsures p i mobl reachWitness? maxBranches = .proved) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) ∧
    ∃ γ₀, mobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) γ₀ = some true :=
  arithCertifyEnsuresWithTable_proved p i mobl reachWitness? maxBranches h

/-- Convert a symbolic argument tuple `SymVal _ (paramsTupleRTy ps)` into a symbolic environment
    `SymEnv _ (ps.map DataTy.toRTy)`, mirroring `tupleToEnv`. -/
def symTupleToEnv :
    (ps : List DataTy) →
    SymVal tsSymPrimSig (fun _ => Unit) (paramsTupleRTy ps) →
    SymEnv tsSymPrimSig (fun _ => Unit) (ps.map DataTy.toRTy)
  | [],      ()       => ()
  | _ :: ps, (sa, sr) => (sa, symTupleToEnv ps sr)

theorem symTupleToEnv_rel :
    ∀ (ps : List DataTy) {n : Nat} {env : SymValEnv}
      {st : SymVal tsSymPrimSig (fun _ => Unit) (paramsTupleRTy ps)}
      {t : SemTy (fun _ => Unit) (paramsTupleRTy ps)},
      SymVal.Rel n env st t →
      SymEnv.Rel n env (symTupleToEnv ps st) (tupleToEnv ps t)
  | [],      _, _, (), (), _ => trivial
  | _ :: ps, _, _, (_, _), (_, _), h => ⟨h.1, symTupleToEnv_rel ps h.2⟩

private def weakenPathRight {pol : BoundaryPolicy} {m : Mod} (Δ' : List (RTy tsPrimSig)) :
    ∀ {Γ Δ : List (RTy tsPrimSig)},
      PathFrame tsPrimSig pol m Γ Δ → PathFrame tsPrimSig pol m (Γ ++ Δ') (Δ ++ Δ')
  | _, _, .nil                  => .nil
  | _, _, .assumeTrue c rest    => .assumeTrue (c.weakenRight Δ') (weakenPathRight Δ' rest)
  | _, _, .assumeFalse c rest   => .assumeFalse (c.weakenRight Δ') (weakenPathRight Δ' rest)
  | _, _, .bindLet rhs rest     => .bindLet (rhs.weakenRight Δ') (weakenPathRight Δ' rest)
  | _, _, .assumeInl scrut rest => .assumeInl (scrut.weakenRight Δ') (weakenPathRight Δ' rest)
  | _, _, .assumeInr scrut rest => .assumeInr (scrut.weakenRight Δ') (weakenPathRight Δ' rest)

private theorem evalPath_weakenPathRight {pol : BoundaryPolicy} {m : Mod} (Δ' : List (RTy tsPrimSig)) :
    ∀ {Γ Δ : List (RTy tsPrimSig)} (path : PathFrame tsPrimSig pol m Γ Δ)
      (γ : SemEnv (fun _ => Unit) Γ) (γ' : SemEnv (fun _ => Unit) Δ'),
      evalPath (ρ := fun _ => Unit) (weakenPathRight Δ' path) (appendEnv γ γ') =
        (evalPath (ρ := fun _ => Unit) path γ).map (fun δ => appendEnv δ γ')
  | _, _, .nil, _, _ => rfl
  | _, _, .assumeTrue c rest, γ, γ' => by
      dsimp [weakenPathRight, evalPath]
      rw [denote_weakenRight]
      cases denote (ρ := fun _ => Unit) c γ <;> simp [evalPath_weakenPathRight Δ' rest γ γ']
  | _, _, .assumeFalse c rest, γ, γ' => by
      dsimp [weakenPathRight, evalPath]
      rw [denote_weakenRight]
      cases denote (ρ := fun _ => Unit) c γ <;> simp [evalPath_weakenPathRight Δ' rest γ γ']
  | _, _, .bindLet rhs rest, γ, γ' => by
      dsimp [weakenPathRight, evalPath]
      rw [denote_weakenRight]
      exact evalPath_weakenPathRight Δ' rest (denote (ρ := fun _ => Unit) rhs γ, γ) γ'
  | _, _, .assumeInl scrut rest, γ, γ' => by
      dsimp [weakenPathRight, evalPath]
      rw [denote_weakenRight]
      cases denote (ρ := fun _ => Unit) scrut γ with
      | inl v => exact evalPath_weakenPathRight Δ' rest (v, γ) γ'
      | inr _ => rfl
  | _, _, .assumeInr scrut rest, γ, γ' => by
      dsimp [weakenPathRight, evalPath]
      rw [denote_weakenRight]
      cases denote (ρ := fun _ => Unit) scrut γ with
      | inl _ => rfl
      | inr v => exact evalPath_weakenPathRight Δ' rest (v, γ) γ'

private def splitSymEnv :
    ∀ {Γ₁ Γ₂ : List (RTy tsPrimSig)},
      SymEnv tsSymPrimSig (fun _ => Unit) (Γ₁ ++ Γ₂) →
      SymEnv tsSymPrimSig (fun _ => Unit) Γ₁ × SymEnv tsSymPrimSig (fun _ => Unit) Γ₂
  | [],     _, sγ       => ((), sγ)
  | _ :: _, _, (sv, sγ) => let p := splitSymEnv sγ; ((sv, p.1), p.2)

private theorem splitSymEnv_rel :
    ∀ {Γ₁ Γ₂ : List (RTy tsPrimSig)} {n : Nat} {env : SymValEnv}
      {sγ : SymEnv tsSymPrimSig (fun _ => Unit) (Γ₁ ++ Γ₂)}
      {γ₁ : SemEnv (fun _ => Unit) Γ₁} {γ₂ : SemEnv (fun _ => Unit) Γ₂},
      SymEnv.Rel n env sγ (appendEnv γ₁ γ₂) →
      SymEnv.Rel n env (splitSymEnv sγ).1 γ₁ ∧ SymEnv.Rel n env (splitSymEnv sγ).2 γ₂
  | [],     _, _, _, _,      (),     _, h => ⟨trivial, h⟩
  | _ :: _, _, _, _, (_, _), (_, _), _, h =>
      let ih := splitSymEnv_rel h.2
      ⟨⟨h.1, ih.1⟩, ih.2⟩

/-- Computable symbolic linear-arithmetic & string-equality discharger for unified `CallObl`
    (`callRequires` and `refinement`, both same-module and cross-module), using a precomputed
    `ProjectSymTable`. Unreachable call sites genuinely discharge to `true` (`[P]`). -/
def arithDischargeCallWithTable (p : VerifiedProject) (tbl : ProjectSymTable p)
    (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches) : Bool :=
  match tbl.depSymEnv i, resolveSymCalleeDepEnv tbl i cobl with
  | some callerDepSym, some calleeDepSym =>
      match symFreshEnv tsSymPrimSig (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy) tbl.nextId with
      | none => false
      | some (paramSymEnv, nParam) =>
          match symValidParams tbl i cobl.paramRefs paramSymEnv nParam with
          | none => false
          | some (refGuard, refCs, nRef) =>
              let initBranch : SymPathBranch tsSymPrimSig (fun _ => Unit)
                  ((cobl.paramTys.map DataTy.toRTy ++ (p.dag.impl i).impTys) ++ cobl.calleeImpTys) :=
                { guards := refGuard :: refCs ++ tbl.guards
                  senv   := appendSymEnv (appendSymEnv paramSymEnv callerDepSym) calleeDepSym
                  nextId := nRef }
              match symEvalPath tsSymPrimSig maxBranches
                  (weakenPathRight cobl.calleeImpTys cobl.path) [initBranch] with
              | none => false
              | some bs =>
                  bs.all fun br =>
                    let (sδ, sCalleeDep) := splitSymEnv br.senv
                    let (sArgs, csArgs, n1) := symDenote tsSymPrimSig cobl.argsTerm sδ br.nextId
                    let calleeArgSymEnv := symTupleToEnv cobl.calleeParams sArgs
                    let (sReq, csReq, _) :=
                      symDenote tsSymPrimSig cobl.calleeReq (appendSymEnv calleeArgSymEnv sCalleeDep) n1
                    arithCheckGuardedBool (csReq ++ csArgs ++ br.guards) sReq maxBranches
  | _, _ => false

/-- Standalone computable `CallObl` discharger (builds `buildProjectSymTable p` on demand). -/
def arithDischargeCall (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches) : Bool :=
  arithDischargeCallWithTable p (buildProjectSymTable p) i cobl maxBranches

private theorem arithDischargeCallWithTable_sound_aux (p : VerifiedProject)
    (tbl : ProjectSymTable p) {env0 : SymValEnv} (hTbl : ProjectSymTableSound p tbl env0)
    (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeCallWithTable p tbl i cobl maxBranches = true) :
    p.callOblHolds i cobl := by
  dsimp [arithDischargeCallWithTable] at h
  cases hCaller : tbl.depSymEnv i with
  | none => simp [hCaller] at h
  | some callerDepSym =>
    cases hCallee : resolveSymCalleeDepEnv tbl i cobl with
    | none => simp [hCaller, hCallee] at h
    | some calleeDepSym =>
      simp only [hCaller, hCallee] at h
      cases hFresh : symFreshEnv tsSymPrimSig (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy) tbl.nextId with
      | none => simp [hFresh] at h
      | some pFresh =>
        rcases pFresh with ⟨paramSymEnv, nParam⟩
        simp only [hFresh] at h
        cases hRef : symValidParams tbl i cobl.paramRefs paramSymEnv nParam with
        | none => simp [hRef] at h
        | some pRef =>
          rcases pRef with ⟨refGuard, refCs, nRef⟩
          simp only [hRef] at h
          cases hEv : symEvalPath tsSymPrimSig maxBranches
              (weakenPathRight cobl.calleeImpTys cobl.path)
              [{ guards := refGuard :: (refCs ++ tbl.guards)
                 senv   := appendSymEnv (appendSymEnv paramSymEnv callerDepSym) calleeDepSym
                 nextId := nRef }] with
          | none => simp [hEv] at h
          | some bs =>
            simp only [hEv] at h
            rcases hTbl.2.2.2 i cobl calleeDepSym hCallee with ⟨calleeDepEnv, hResCallee, hCalleeRel⟩
            refine ⟨calleeDepEnv, hResCallee, fun paramEnv δ hValid hp => ?_⟩
            have hF := symFreshEnv_sound tsSymPrimSig (fun _ => Unit)
              (cobl.paramTys.map DataTy.toRTy) tbl.nextId paramSymEnv nParam hFresh
            rcases hF.2 paramEnv env0 with ⟨env1, hAg1, hParamRel⟩
            rcases symValidParams_sound hTbl i cobl.paramRefs paramSymEnv paramEnv nParam env1
              hF.1 hAg1 hParamRel hValid hRef with ⟨hnRef, env2, hAg2, hGuardStab, hRefCsStab⟩
            have hTblLe : tbl.nextId ≤ nRef := Nat.le_trans hF.1 hnRef
            have hTblAg : AgreesBelow tbl.nextId env0 env2 := hAg1.trans (hAg2.mono hF.1)
            have hGs : ∀ g ∈ refGuard :: refCs ++ tbl.guards, StableTrue nRef env2 g := fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact hGuardStab
              · rcases List.mem_append.mp hg' with h1 | h2
                · exact hRefCsStab g h1
                · exact (hTbl.1 g h2).mono hTblLe hTblAg
            have hInitRel :
                SymEnv.Rel nRef env2
                  (appendSymEnv (appendSymEnv paramSymEnv callerDepSym) calleeDepSym)
                  (appendEnv (appendEnv paramEnv (p.evalDepEnv i)) calleeDepEnv) :=
              appendSymEnv_rel
                (appendSymEnv_rel
                  (SymEnv.Rel.mono hnRef hAg2 hParamRel)
                  (SymEnv.Rel.mono hTblLe hTblAg (hTbl.2.1 i callerDepSym hCaller)))
                (SymEnv.Rel.mono hTblLe hTblAg hCalleeRel)
            have hpW : evalPath (ρ := fun _ => Unit) (weakenPathRight cobl.calleeImpTys cobl.path)
                (appendEnv (appendEnv paramEnv (p.evalDepEnv i)) calleeDepEnv) =
                some (appendEnv δ calleeDepEnv) := by
              rw [evalPath_weakenPathRight, hp]
              rfl
            rcases symEvalPath_sound tsSymPrimSig (weakenPathRight cobl.calleeImpTys cobl.path)
                _ bs hEv _ _ env2 hpW ⟨_, List.mem_cons_self .., hGs, hInitRel⟩ with
              ⟨br, hbrMem, env3, hbrGs, hbrRel⟩
            have hSplit := splitSymEnv_rel hbrRel
            rcases symDenote_sound tsSymPrimSig cobl.argsTerm (splitSymEnv br.senv).1 δ
                br.nextId env3 hSplit.1 with ⟨hn1, env4, hAg4, hcsArgs, hArgsRel⟩
            have hCalleeArgRel := symTupleToEnv_rel cobl.calleeParams hArgsRel
            have hCalleeDepRel4 := SymEnv.Rel.mono hn1 hAg4 hSplit.2
            rcases symDenote_sound tsSymPrimSig cobl.calleeReq
                (appendSymEnv (symTupleToEnv cobl.calleeParams
                  (symDenote tsSymPrimSig cobl.argsTerm (splitSymEnv br.senv).1 br.nextId).1)
                  (splitSymEnv br.senv).2)
                (appendEnv (tupleToEnv cobl.calleeParams (denote (ρ := fun _ => Unit) cobl.argsTerm δ))
                  calleeDepEnv)
                _ env4 (appendSymEnv_rel hCalleeArgRel hCalleeDepRel4) with
              ⟨hn2, env5, hAg5, hcsReq, hReqRel⟩
            have hAllGs :
                ∀ g ∈ (symDenote tsSymPrimSig cobl.calleeReq
                    (appendSymEnv (symTupleToEnv cobl.calleeParams
                      (symDenote tsSymPrimSig cobl.argsTerm (splitSymEnv br.senv).1 br.nextId).1)
                      (splitSymEnv br.senv).2)
                    (symDenote tsSymPrimSig cobl.argsTerm (splitSymEnv br.senv).1 br.nextId).2.2).2.1 ++
                  (symDenote tsSymPrimSig cobl.argsTerm (splitSymEnv br.senv).1 br.nextId).2.1 ++
                  br.guards,
                g.eval env5 = true := by
              intro g hg
              rcases List.mem_append.mp hg with hg12 | hg3
              · rcases List.mem_append.mp hg12 with hg1 | hg2
                · exact (hcsReq g hg1).eval
                · exact hcsArgs g hg2 env5 hAg5
              · exact hbrGs g hg3 env5 (hAg4.trans (hAg5.mono hn1))
            have hCheck := List.all_eq_true.mp h br hbrMem
            have hEvReq := arithCheckGuardedBool_sound _ _ maxBranches hCheck env5 hAllGs
            exact (hReqRel env5 (AgreesBelow.refl _ env5)).symm.trans hEvReq

theorem arithDischargeCallWithTable_sound (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeCallWithTable p (buildProjectSymTable p) i cobl maxBranches = true) :
    p.callOblHolds i cobl :=
  let ⟨_, hTbl⟩ := buildProjectSymTable_sound p
  arithDischargeCallWithTable_sound_aux p (buildProjectSymTable p) hTbl i cobl maxBranches h

theorem arithDischargeCall_sound (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeCall p i cobl maxBranches = true) :
    p.callOblHolds i cobl :=
  arithDischargeCallWithTable_sound p i cobl maxBranches h

/-- End-to-end contract certificate bridge: when `arithDischargeEnsures` discharges every local
    obligation of `root`, all export contracts of `root` hold unconditionally at `[P]`. -/
theorem arithAllEnsuresDischarged_contracts_hold (p : VerifiedProject) (root : Fin p.numMods)
    (maxBranches : Nat := arithMaxBranches)
    (hAll : ∀ mobl ∈ (p.dag.impl root).contracts.localObls,
      arithDischargeEnsures p root mobl maxBranches = true) :
    (p.dag.impl root).contracts.allExportContractsHold
      (p.resolvePredEnv root) (p.evalDepEnv root) (p.eval root) := by
  apply (verifiedProject_contracts_cert p root).sound
  intro f hf
  dsimp [VerifiedProject.localFixedObls] at hf
  rcases List.mem_map.mp hf with ⟨mobl, hm, rfl⟩
  exact arithDischargeEnsures_sound p root mobl maxBranches (hAll mobl hm)

end SoundTs
