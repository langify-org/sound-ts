import Residual.Bridge.SymArith
import SoundTs.Model.Cert
import SoundTs.Verify.Discharge

/-!
  SoundTs/Verify/Arith.lean
  ==========================
  Layer 2 trusted certified modular Assume–Guarantee linear-arithmetic & string-equality prover
  adapter over `Residual.Bridge.SymArith`, `SoundTs.Model.Cert`, and `SoundTs.Verify.Discharge`
  (imports ONLY those three modules — ZERO `Frontend`, `Ts`, `Cli`, `Lean`, or `Std`):

  1. `tsSymPrimSig : SymPrimSig tsPrimSig` with Kripke `AgreesBelow` soundness laws:
     - exact `LinExpr` linear arithmetic (`+`, `-`, unary `-`, constant-scaled `*`, `=`, `<`, `<=`)
       with sound uninterpreted fresh variables for nonlinear `x * y`;
     - exact `SymStr` string equality (`===`) with constant-folding and empty-string identity
       for string concatenation (`++`), and sound uninterpreted fresh variables otherwise;
     - singleton `Unit` base domain and total `symFreshVal_dataTy_isSome` / `symFreshDataVal`.
  2. `ProjectSymTable` with per-prefix guards (`guardsBefore`) and topologically-guarded
     `resolveSymPredEnv` / `resolveSymCalleeDepEnv` (module `i` strictly reads ONLY entries `< i`).
  3. Structural `RefParams` / `RefOf` / `RefBaseTy` / `RefFields` / `RefVariants` symbolic
     assumption encoder (`symValidPredRefs`, `symValidBase`, `symValidFields`, `symValidVariants`,
     `symValidOf`, `symValidParams`) with general Kripke soundness proofs.
  4. **Selective Symbolic Contract Cut** (`cutSymFn`, `abstractExports`, `buildSelectiveSymTable`,
     `buildModularSymTable`):
     parameterizes export abstraction by `allowCut : String → Bool`, replacing ONLY trusted
     upstream exported functions (`trusted j name = true`, `!ec.ens.isLitTrue`, `!sig.ret.hasList`)
     with an uninterpreted fresh symbolic return constrained solely by `(paramRefs ∧ req) → ens`,
     while leaving untrusted (`[T]` / `[E]` / refuted) exports uncut (zero contract assumption!).
     Proves `buildSelectiveSymTable_sound_general` & `buildModularSymTable_sound_general` for ANY
     contract-conforming `SelectiveModularProjectEnv` / `ModularProjectEnv`.
  5. Top-level computable modular dischargers & Assume–Guarantee / Per-Claim Frame theorems backed
     directly by upstream `Residual.symCheckGuardedBool` and `Residual.symCheckPath`:
     - `arithDischargeEnsuresWithTable` / `arithDischargeEnsures`
       (`arithDischargeEnsures_selective_general`, `arithDischargeEnsures_selective_sound`,
        `arithDischargeEnsures_modular_general`, `arithDischargeEnsures_modular_sound`),
     - Vacuity-guarded `arithCertifyEnsuresWithTable` / `arithCertifyEnsures`
       (`arithCertifyEnsuresWithTable_selective_proved`, `arithCertifyEnsures_modular_proved`),
     - `arithDischargeCallWithTable` / `arithDischargeCall`
       (`arithDischargeCall_selective_general`, `arithDischargeCall_selective_sound`,
        `arithDischargeCall_modular_general`, `arithDischargeCall_modular_sound`),
     - Machine-checked per-claim selective frame DAG composition (`arithSelective_contracts_hold`,
       `arithSelective_call_sound`, `arithSelectivePrefix_contracts_hold`,
       `arithSelectivePrefix_call_sound`) and whole-project `arithAllTransitive_contracts_hold`.

  Strictly total, computable, machine-checked, and standard-kernel-only.
-/

namespace SoundTs

open Residual

/-! ## 1. `tsSymPrimSig : SymPrimSig tsPrimSig` & Total First-Order Fresh Values -/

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
  | _, _, .strStartsWith, a, b, n =>
      match a, b with
      | .lit s1, .lit s2 => (.const (s1.startsWith s2), [], n)
      | _, _             => (.atom (.boolVar n true), [], n + 1)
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
  | _, _, .strStartsWith, sa, sb, (va : String), (vb : String), n, env, hSa, hSb => by
      cases sa with
      | lit s1 =>
        cases sb with
        | lit s2 =>
          refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun e'' hA => ?_⟩
          have h1 : s1 = va := hSa e'' hA
          have h2 : s2 = vb := hSb e'' hA
          change s1.startsWith s2 = va.startsWith vb
          rw [h1, h2]
        | var _ =>
          refine ⟨Nat.le_succ n, env.setBool n (va.startsWith vb), AgreesBelow_setBool env n (va.startsWith vb),
            (fun _ h => nomatch h), fun e'' hA => ?_⟩
          simp only [SymBool.eval, SymAtom.evalBool]
          rw [← hA.2.2 n (Nat.lt_succ_self n)]
          simp only [SymValEnv.setBool, ↓reduceIte, tsPrimSig, Bool.decide_eq_true]
      | var _ =>
        refine ⟨Nat.le_succ n, env.setBool n (va.startsWith vb), AgreesBelow_setBool env n (va.startsWith vb),
          (fun _ h => nomatch h), fun e'' hA => ?_⟩
        simp only [SymBool.eval, SymAtom.evalBool]
        rw [← hA.2.2 n (Nat.lt_succ_self n)]
        simp only [SymValEnv.setBool, ↓reduceIte, tsPrimSig, Bool.decide_eq_true]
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

private theorem symFreshVal_strEnum_isSome :
    ∀ (ls : List String) (n : Nat),
      ∃ sv n', symFreshVal tsSymPrimSig (fun _ => Unit) (strEnumToRTy ls) n = some (sv, n')
  | [], n => ⟨(), n, rfl⟩
  | [_], n => ⟨(), n, rfl⟩
  | _ :: s :: rest, n => by
      rcases symFreshVal_strEnum_isSome (s :: rest) (n + 1) with ⟨sr, n2, hr⟩
      refine ⟨.branch (.atom (.boolVar n true)) (.inl ()) (.inr sr), n2, ?_⟩
      change (symFreshVal tsSymPrimSig (fun _ => Unit) (.base .unit) (n + 1)).bind
        (fun x => (symFreshVal tsSymPrimSig (fun _ => Unit) (strEnumToRTy (s :: rest)) x.2).map
          (fun y => (SymSum.branch (.atom (.boolVar n true)) (.inl x.1) (.inr y.1), y.2))) = _
      have hUnit : symFreshVal tsSymPrimSig (fun _ => Unit) (.base .unit) (n + 1) = some ((), n + 1) := rfl
      rw [hUnit]
      dsimp only [Option.bind]
      rw [hr]
      rfl

private theorem symFreshVal_optRTy_isSome {τ : RTy tsPrimSig}
    (hτ : ∀ n, ∃ sv n', symFreshVal tsSymPrimSig (fun _ => Unit) τ n = some (sv, n')) :
    ∀ (opt : Bool) (n : Nat),
      ∃ sv n', symFreshVal tsSymPrimSig (fun _ => Unit) (optRTy opt τ) n = some (sv, n')
  | false, n => hτ n
  | true, n => by
      rcases hτ (n + 1) with ⟨sa, n1, ha⟩
      exact ⟨.branch (.atom (.boolVar n true)) (.inl sa) (.inr (.atom (.boolVar n1 true))), n1 + 1, by
        simp [optRTy, symFreshVal, ha]⟩

mutual
  private theorem symFreshVal_baseTy_isSome :
      ∀ (b : BaseTy) (_hNoList : b.hasList = false) (n : Nat),
        ∃ sv n', symFreshVal tsSymPrimSig (fun _ => Unit) b.toRTy n = some (sv, n')
    | .str, _, n => ⟨.var n, n + 1, rfl⟩
    | .big, _, n => ⟨.var n, n + 1, rfl⟩
    | .bool, _, n => ⟨.atom (.boolVar n true), n + 1, rfl⟩
    | .strEnum ls, _, n => symFreshVal_strEnum_isSome ls n
    | .list _ _, hNoList, _ => by cases hNoList
    | .record fs, hNoList, n => symFreshVal_fields_isSome fs hNoList n
    | .union _ vs, hNoList, n => symFreshVal_variants_isSome vs hNoList n
    | .brand _ c, hNoList, n => symFreshVal_baseTy_isSome c hNoList n

  private theorem symFreshVal_fields_isSome :
      ∀ (fs : List (String × Bool × BaseTy)) (_hNoList : fieldsHaveList fs = false) (n : Nat),
        ∃ sv n', symFreshVal tsSymPrimSig (fun _ => Unit) (fieldsToRTy fs) n = some (sv, n')
    | [], _, n => ⟨(), n, rfl⟩
    | (_, opt, b) :: rest, hNoList, n => by
        simp only [fieldsHaveList, Bool.or_eq_false_iff] at hNoList
        rcases symFreshVal_optRTy_isSome (symFreshVal_baseTy_isSome b hNoList.1) opt n with ⟨sa, n1, ha⟩
        rcases symFreshVal_fields_isSome rest hNoList.2 n1 with ⟨sr, n2, hr⟩
        exact ⟨(sa, sr), n2, by simp [fieldsToRTy, symFreshVal, ha, hr]⟩

  private theorem symFreshVal_variants_isSome :
      ∀ (vs : List (String × List (String × Bool × BaseTy))) (_hNoList : variantsHaveList vs = false) (n : Nat),
        ∃ sv n', symFreshVal tsSymPrimSig (fun _ => Unit) (variantsToRTy vs) n = some (sv, n')
    | [], _, n => ⟨(), n, rfl⟩
    | [(_, fs)], hNoList, n => by
        simp only [variantsHaveList, Bool.or_false] at hNoList
        exact symFreshVal_fields_isSome fs hNoList n
    | (_, fs) :: v :: rest, hNoList, n => by
        have hSplit : fieldsHaveList fs = false ∧ variantsHaveList (v :: rest) = false :=
          Bool.or_eq_false_iff.mp hNoList
        rcases symFreshVal_fields_isSome fs hSplit.1 (n + 1) with ⟨sa, n1, ha⟩
        rcases symFreshVal_variants_isSome (v :: rest) hSplit.2 n1 with ⟨sr, n2, hr⟩
        exact ⟨.branch (.atom (.boolVar n true)) (.inl sa) (.inr sr), n2, by
          simp [variantsToRTy, symFreshVal, ha, hr]⟩
end

/-- `symFreshVal` always succeeds on every list-free erased first-order `DataTy.toRTy`. -/
theorem symFreshVal_dataTy_isSome (d : DataTy) (hNoList : d.hasList = false) (n : Nat) :
    ∃ sv n', symFreshVal tsSymPrimSig (fun _ => Unit) d.toRTy n = some (sv, n') :=
  symFreshVal_optRTy_isSome (symFreshVal_baseTy_isSome d.base hNoList) d.opt n

/-- Optional fresh symbolic value allocator for any `DataTy` (returns `none` on list types). -/
def symFreshDataVal? (d : DataTy) (n : Nat) :
    Option (SymVal tsSymPrimSig (fun _ => Unit) d.toRTy × Nat) :=
  symFreshVal tsSymPrimSig (fun _ => Unit) d.toRTy n

/-- Total computable fresh symbolic value allocator for any list-free `DataTy`. -/
def symFreshDataVal (d : DataTy) (hNoList : d.hasList = false) (n : Nat) :
    SymVal tsSymPrimSig (fun _ => Unit) d.toRTy × Nat :=
  match h : symFreshVal tsSymPrimSig (fun _ => Unit) d.toRTy n with
  | some pr => pr
  | none =>
      False.elim (by
        rcases symFreshVal_dataTy_isSome d hNoList n with ⟨_, _, hs⟩
        rw [hs] at h; cases h)

theorem symFreshDataVal_eq (d : DataTy) (hNoList : d.hasList = false) (n : Nat) :
    symFreshVal tsSymPrimSig (fun _ => Unit) d.toRTy n = some (symFreshDataVal d hNoList n) := by
  dsimp only [symFreshDataVal]
  split
  · rename_i pr h; exact h
  · rename_i h
    rcases symFreshVal_dataTy_isSome d hNoList n with ⟨_, _, hs⟩
    rw [hs] at h; cases h

/-! ## 2. Project Symbolic Table (`ProjectSymTable`) & Topologically-Guarded Resolvers -/

/-- Memoized modular symbolic evaluation table across all modules in a `VerifiedProject`.
    - `exports[j]` holds module `j`'s symbolic export record (with contracted functions cut).
    - `guardsBefore[i]` records ONLY the table guards accumulated strictly BEFORE module `i`
      (modules `0 .. i - 1`), ensuring verifying module `i` never depends on modules `≥ i`. -/
structure ProjectSymTable (p : VerifiedProject) where
  exports      : Array (Option (SymExport tsSymPrimSig (fun _ => Unit)))
  guards       : List SymBool
  nextId       : Nat
  guardsBefore : Array (List SymBool)

/-- Table guards accumulated strictly before module `i` (modules `0 .. i - 1`). -/
def ProjectSymTable.guardsFor {p : VerifiedProject} (tbl : ProjectSymTable p) (i : Fin p.numMods) :
    List SymBool :=
  tbl.guardsBefore.getD i.val tbl.guards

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

/-- Topologically-guarded symbolic analogue of `VerifiedProject.resolvePredEnv`:
    for `some k`, requires `k < selfIdx.val` so module `selfIdx` strictly reads ONLY strictly
    earlier entries `j.val < selfIdx.val` of `tbl.exports`. -/
def resolveSymPredEnv {p : VerifiedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods)
    (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig)) :
    Option (SymEnv tsSymPrimSig (fun _ => Unit) impTys) :=
  match modIdx? with
  | none =>
      if hImp : (p.dag.impl selfIdx).impTys = impTys then
        (tbl.depSymEnv selfIdx).map fun senv => hImp ▸ senv
      else none
  | some k =>
      if hLt : k < selfIdx.val then
        let predIdx : Fin p.numMods := ⟨k, Nat.lt_trans hLt selfIdx.isLt⟩
        if hImp : (p.dag.impl predIdx).impTys = impTys then
          (tbl.depSymEnv predIdx).map fun senv => hImp ▸ senv
        else none
      else none

/-- Topologically-guarded symbolic analogue of `VerifiedProject.resolveCalleeDepEnv?`:
    for `some k`, requires `k < i.val` so module `i` strictly reads ONLY strictly earlier
    entries `j.val < i.val` of `tbl.exports`. -/
def resolveSymCalleeDepEnv {p : VerifiedProject} (tbl : ProjectSymTable p) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SymEnv tsSymPrimSig (fun _ => Unit) cobl.calleeImpTys) :=
  let targetIdx? : Option (Fin p.numMods) :=
    match cobl.calleeDepIdx? with
    | none   => some i
    | some k => if hLt : k < i.val then some ⟨k, Nat.lt_trans hLt i.isLt⟩ else none
  match targetIdx? with
  | none => none
  | some calleeIdx =>
      if hImp : (p.dag.impl calleeIdx).impTys = cobl.calleeImpTys then
        (tbl.depSymEnv calleeIdx).map fun senv => hImp ▸ senv
      else none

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
    {resolveEnv : PredEnvResolver} {env0 : SymValEnv} {selfIdx : Fin p.numMods}
    (hPred : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
      ∃ depEnv, resolveEnv modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl.nextId env0 senv depEnv)
    {carrier : RTy tsPrimSig} (pr : PredRef p.pol carrier)
    (sv : SymVal tsSymPrimSig (fun _ => Unit) carrier) (v : SemTy (fun _ => Unit) carrier)
    (n : Nat) (env : SymValEnv) (hle : tbl.nextId ≤ n) (hAg0 : AgreesBelow tbl.nextId env0 env)
    (hsv : SymVal.Rel n env sv v)
    {g : SymBool} {cs : List SymBool} {n' : Nat}
    (hEnc : symValidPredRef tbl selfIdx pr sv n = some (g, cs, n')) :
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
      (∀ c ∈ cs, StableTrue n' env' c) ∧
      (∀ env'', AgreesBelow n' env' env'' → g.eval env'' = pr.evalAt resolveEnv v) := by
  dsimp [symValidPredRef] at hEnc
  cases hRes : resolveSymPredEnv tbl selfIdx pr.predModIdx? pr.predImpTys with
  | none => simp [hRes] at hEnc
  | some depSymEnv =>
    simp only [hRes, Option.map_some, Option.some.injEq] at hEnc
    rcases hPred pr.predModIdx? pr.predImpTys depSymEnv hRes with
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
    {resolveEnv : PredEnvResolver} {env0 : SymValEnv} {selfIdx : Fin p.numMods}
    (hPred : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
      ∃ depEnv, resolveEnv modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl.nextId env0 senv depEnv)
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
            g.eval env'' = PredRef.allValidAt resolveEnv refs v)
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
          rcases symValidPredRef_sound hPred pr sv v n env hle hAg0 hsv h1 with
            ⟨hn1, env1, hAg1, hcs1, hg1⟩
          rcases symValidPredRefs_sound hPred rest sv v n1 env1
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
    {resolveEnv : PredEnvResolver} {env0 : SymValEnv} {selfIdx : Fin p.numMods}
    (hPred : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
      ∃ depEnv, resolveEnv modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl.nextId env0 senv depEnv)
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
        g.eval env'' = validOptWith resolveEnv opt semCheck optRefs v) := by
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
        rcases symValidPredRefs_sound hPred optRefs sv v n1 env1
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
        rcases symValidPredRefs_sound hPred optRefs sv v n1 env1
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
    | .list _ _, .list _ _ _ _, _, _ => none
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
      {resolveEnv : PredEnvResolver} {env0 : SymValEnv} {selfIdx : Fin p.numMods}
      (hPred : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
        (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
        resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
        ∃ depEnv, resolveEnv modIdx? impTys = some depEnv ∧
          SymEnv.Rel tbl.nextId env0 senv depEnv) :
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
              g.eval env'' = rb.validAt resolveEnv v)
    | .str, .str refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symValidPredRefs_sound hPred refs sv v n env hle hAg0 hsv hEnc
    | .big, .big refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symValidPredRefs_sound hPred refs sv v n env hle hAg0 hsv hEnc
    | .bool, .bool refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symValidPredRefs_sound hPred refs sv v n env hle hAg0 hsv hEnc
    | .strEnum _, .strEnum _ refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symValidPredRefs_sound hPred refs sv v n env hle hAg0 hsv hEnc
    | .list _ _, .list _ _ _ _, _, _, _, _, _, _, _, _, _, _, hEnc => by
        rw [symValidBase] at hEnc; cases hEnc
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
            rcases symValidFields_sound hPred fs sv v n env hle hAg0 hsv h1 with
              ⟨hn1, env1, hAg1, hcs1, hg1⟩
            rcases symValidPredRefs_sound hPred refs sv v n1 env1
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
            rcases symValidVariants_sound hPred vs sv v n env hle hAg0 hsv h1 with
              ⟨hn1, env1, hAg1, hcs1, hg1⟩
            rcases symValidPredRefs_sound hPred refs sv v n1 env1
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
            rcases symValidBase_sound hPred inner sv v n env hle hAg0 hsv h1 with
              ⟨hn1, env1, hAg1, hcs1, hg1⟩
            rcases symValidPredRefs_sound hPred refs sv v n1 env1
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
      {resolveEnv : PredEnvResolver} {env0 : SymValEnv} {selfIdx : Fin p.numMods}
      (hPred : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
        (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
        resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
        ∃ depEnv, resolveEnv modIdx? impTys = some depEnv ∧
          SymEnv.Rel tbl.nextId env0 senv depEnv) :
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
              g.eval env'' = RefFields.validAt resolveEnv rfs v)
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
            rcases symValidOptWith_sound hPred opt
              (fun sa x k envK hk hAgK hR => symValidBase_sound hPred hb sa x k envK hk hAgK hR)
              hOpt sv v n env hle hAg0 hsv.1 h1 with ⟨hn1, env1, hAg1, hcs1, hg1⟩
            rcases symValidFields_sound hPred tl sr r n1 env1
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
      {resolveEnv : PredEnvResolver} {env0 : SymValEnv} {selfIdx : Fin p.numMods}
      (hPred : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
        (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
        resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
        ∃ depEnv, resolveEnv modIdx? impTys = some depEnv ∧
          SymEnv.Rel tbl.nextId env0 senv depEnv) :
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
              g.eval env'' = RefVariants.validAt resolveEnv rvs v)
    | [], .nil, (), (), n, env, _, _, _, _, _, _, hEnc => by
        rw [symValidVariants] at hEnc
        cases hEnc
        exact ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun _ _ => rfl⟩
    | [(_, _)], .cons _ fs .nil, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidVariants] at hEnc
        exact symValidFields_sound hPred fs sv v n env hle hAg0 hsv hEnc
    | (_, _) :: _ :: _, .cons _ fs (.cons t₂ fs₂ rest), sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidVariants] at hEnc
        rcases symValidSum_sound (tblN := tbl.nextId) (env0 := env0)
          (gl := RefFields.validAt resolveEnv fs)
          (gr := RefVariants.validAt resolveEnv (.cons t₂ fs₂ rest))
          (fun sa x k envK hk hAgK hR => symValidFields_sound hPred fs sa x k envK hk hAgK hR)
          (fun sb y k envK hk hAgK hR =>
            symValidVariants_sound hPred (.cons t₂ fs₂ rest) sb y k envK hk hAgK hR)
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
    {resolveEnv : PredEnvResolver} {env0 : SymValEnv} {selfIdx : Fin p.numMods}
    (hPred : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
      ∃ depEnv, resolveEnv modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl.nextId env0 senv depEnv)
    {d : DataTy} (r : RefOf p.pol d)
    (sv : SymVal tsSymPrimSig (fun _ => Unit) d.toRTy) (v : SemTy (fun _ => Unit) d.toRTy)
    (n : Nat) (env : SymValEnv) (hle : tbl.nextId ≤ n) (hAg0 : AgreesBelow tbl.nextId env0 env)
    (hsv : SymVal.Rel n env sv v)
    {g : SymBool} {cs : List SymBool} {n' : Nat}
    (hEnc : symValidOf tbl selfIdx r sv n = some (g, cs, n')) :
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
      (∀ c ∈ cs, StableTrue n' env' c) ∧
      (∀ env'', AgreesBelow n' env' env'' →
        g.eval env'' = r.validAt resolveEnv v) :=
  symValidOptWith_sound hPred d.opt
    (fun sa x k envK hk hAgK hR => symValidBase_sound hPred r.base sa x k envK hk hAgK hR)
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
    {resolveEnv : PredEnvResolver} {env0 : SymValEnv} {selfIdx : Fin p.numMods}
    (hPred : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
      ∃ depEnv, resolveEnv modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl.nextId env0 senv depEnv) :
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
            g.eval env'' = rps.allValidAt resolveEnv γ)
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
          rcases symValidOf_sound hPred h sv v n env hle hAg0 hR.1 h1 with
            ⟨hn1, env1, hAg1, hcs1, hg1⟩
          rcases symValidParams_eval_sound hPred tl sγ γ n1 env1
            (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle))
            (SymEnv.Rel.mono hn1 hAg1 hR.2) h2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
          refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
          · intro c hc
            rcases List.mem_append.mp hc with hc1 | hc2
            · exact (hcs1 c hc1).mono hn2 hAg2
            · exact hcs2 c hc2
          · simp only [SymBool.eval_mkAnd, RefParams.allValidAt]
            rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]

/-- Soundness of `symValidParams`: whenever `paramRefs.allValidAt resolveEnv paramEnv = true`
    and `SymEnv.Rel n env paramSymEnv paramEnv`, the returned `(refGuard, refCs, n')` yields an
    extension `env'` agreeing below `n` where `refGuard` and all `g ∈ refCs` are `StableTrue n' env'`. -/
theorem symValidParams_sound {p : VerifiedProject} {tbl : ProjectSymTable p}
    {resolveEnv : PredEnvResolver} {env0 : SymValEnv} {selfIdx : Fin p.numMods}
    (hPred : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
      ∃ depEnv, resolveEnv modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl.nextId env0 senv depEnv)
    {ds : List DataTy} (paramRefs : RefParams p.pol ds)
    (paramSymEnv : SymEnv tsSymPrimSig (fun _ => Unit) (ds.map DataTy.toRTy))
    (paramEnv : SemEnv (fun _ => Unit) (ds.map DataTy.toRTy))
    (n : Nat) (env : SymValEnv) (hle : tbl.nextId ≤ n) (hAg0 : AgreesBelow tbl.nextId env0 env)
    (hRel : SymEnv.Rel n env paramSymEnv paramEnv)
    (hValid : paramRefs.allValidAt resolveEnv paramEnv = true)
    {refGuard : SymBool} {refCs : List SymBool} {n' : Nat}
    (hEnc : symValidParams tbl selfIdx paramRefs paramSymEnv n = some (refGuard, refCs, n')) :
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
      StableTrue n' env' refGuard ∧ (∀ g ∈ refCs, StableTrue n' env' g) := by
  rcases symValidParams_eval_sound hPred paramRefs paramSymEnv paramEnv n env hle hAg0 hRel hEnc with
    ⟨hn', env', hAg', hcs', hg'⟩
  exact ⟨hn', env', hAg', fun e'' hA => (hg' e'' hA).trans hValid, hcs'⟩

/-! ## 4. Symbolic Contract Cut (`cutSymFn`, `abstractExports`, `buildModularSymTable`) -/

/-- Look up a non-trivial (`!ec.ens.isLitTrue`) list-free-return export contract matching `(name, sig)`. -/
def findCutContract {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (contracts : List (String × Σ sig : FnSig, ExportContract pol m impTys sig))
    (name : String) (sig : FnSig) : Option (ExportContract pol m impTys sig) :=
  match contracts.find? (fun entry => entry.1 == name) with
  | some (_, ⟨sig', ec⟩) =>
      if hSig : sig' = sig then
        if !ec.ens.isLitTrue && !sig.ret.hasList then some (hSig ▸ ec) else none
      else none
  | none => none

private theorem findCutContract_mem {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    {contracts : List (String × Σ sig : FnSig, ExportContract pol m impTys sig)}
    {name : String} {sig : FnSig} {ec : ExportContract pol m impTys sig}
    (hFind : findCutContract contracts name sig = some ec) :
    (name, ⟨sig, ec⟩) ∈ contracts ∧ ec.ens.isLitTrue = false ∧ sig.ret.hasList = false := by
  dsimp [findCutContract] at hFind
  cases hf : contracts.find? (fun entry => entry.1 == name) with
  | none => simp [hf] at hFind
  | some entry =>
    rcases entry with ⟨k, ⟨sig', ec'⟩⟩
    simp only [hf] at hFind
    have hkEq : k = name := eq_of_beq (by simpa using List.find?_some hf)
    have hMem := List.mem_of_find?_eq_some hf
    subst hkEq
    by_cases hSig : sig' = sig
    · subst hSig
      simp only [↓reduceDIte] at hFind
      cases hTriv : ec'.ens.isLitTrue with
      | true => simp [hTriv] at hFind
      | false =>
        cases hList : sig'.ret.hasList with
        | true => simp [hTriv, hList] at hFind
        | false =>
          simp only [hTriv, hList, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq] at hFind
          subst hFind
          exact ⟨hMem, hTriv, rfl⟩
    · simp [hSig] at hFind

/-- Curried symbolic contract-cut constructor handling all arities `0..N`:
    - 0-arg (`ps = []`) allocates immediately at counter `n` (table-build time);
    - ≥ 1-arg delays allocation until all symbolic arguments are supplied at call time. -/
private def currySymCut {ret : RTy tsPrimSig} :
    (ps : List DataTy) →
    (SymEnv tsSymPrimSig (fun _ => Unit) (ps.map DataTy.toRTy) → Nat →
      SymVal tsSymPrimSig (fun _ => Unit) ret × List SymBool × Nat) →
    Nat →
    SymVal tsSymPrimSig (fun _ => Unit) (paramsToRTy ps ret) × List SymBool × Nat
  | [], body, n => body () n
  | _ :: [], body, n =>
      (fun sx m => body (sx, ()) m, [], n)
  | _ :: p1 :: ps, body, n =>
      (fun sx m =>
        currySymCut (p1 :: ps) (fun rest m' => body (sx, rest) m') m,
       [], n)

private theorem evalAppEnv_paramsToRTy_cons {ret : RTy tsPrimSig}
    (p0 : DataTy) (ps : List DataTy)
    (f : SemTy (fun _ => Unit) (paramsToRTy (p0 :: ps) ret))
    (a : SemTy (fun _ => Unit) p0.toRTy)
    (rest : SemEnv (fun _ => Unit) (ps.map DataTy.toRTy)) :
    evalAppEnv (paramsToRTy_eq_arrs (p0 :: ps) ret ▸ f) (a, rest) =
      evalAppEnv (paramsToRTy_eq_arrs ps ret ▸ f a) rest := by
  have hAux : ∀ {τ₁ τ₂ : RTy tsPrimSig} (h : τ₁ = τ₂)
      (g : SemTy (fun _ => Unit) (.arr p0.toRTy τ₁)),
      ((congrArg (RTy.arr p0.toRTy) h ▸ g) : SemTy (fun _ => Unit) (.arr p0.toRTy τ₂)) a =
        h ▸ g a := by
    intro τ₁ τ₂ h g
    cases h
    rfl
  exact congrArg (fun fn => evalAppEnv fn rest) (hAux (paramsToRTy_eq_arrs ps ret) f)

private theorem currySymCut_sound {ret : RTy tsPrimSig} :
    ∀ (ps : List DataTy)
      (body : SymEnv tsSymPrimSig (fun _ => Unit) (ps.map DataTy.toRTy) → Nat →
        SymVal tsSymPrimSig (fun _ => Unit) ret × List SymBool × Nat)
      (f : SemTy (fun _ => Unit) (paramsToRTy ps ret))
      (n : Nat) (env : SymValEnv),
      (∀ (m : Nat) (env' : SymValEnv), n ≤ m → AgreesBelow n env env' →
        ∀ (sargs : SymEnv tsSymPrimSig (fun _ => Unit) (ps.map DataTy.toRTy))
          (args : SemEnv (fun _ => Unit) (ps.map DataTy.toRTy)),
          SymEnv.Rel m env' sargs args →
          let (sr, cs, m') := body sargs m
          m ≤ m' ∧ ∃ env'', AgreesBelow m env' env'' ∧
            (∀ g ∈ cs, StableTrue m' env'' g) ∧
            SymVal.Rel m' env'' sr (evalAppEnv (paramsToRTy_eq_arrs ps ret ▸ f) args)) →
      let (sv, cs, n') := currySymCut ps body n
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
        (∀ g ∈ cs, StableTrue n' env' g) ∧
        SymVal.Rel n' env' sv f
  | [], body, f, n, env, hBody =>
      hBody n env (Nat.le_refl n) (AgreesBelow.refl n env) () () trivial
  | p0 :: [], body, f, n, env, hBody => by
      dsimp [currySymCut]
      refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), ?_⟩
      intro m hm env' hAg sx x hrx
      exact hBody m env' hm hAg (sx, ()) (x, ()) ⟨hrx, trivial⟩
  | p0 :: p1 :: ps, body, f, n, env, hBody => by
      dsimp [currySymCut]
      refine ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), ?_⟩
      intro m hm env' hAg sx x hrx
      exact currySymCut_sound (p1 :: ps) (fun rest m' => body (sx, rest) m') (f x) m env'
        (fun m2 env2 hm2 hAg2 srest rest hRest => by
          have hStep := hBody m2 env2 (Nat.le_trans hm hm2) (hAg.trans (hAg2.mono hm))
            (sx, srest) (x, rest) ⟨SymVal.Rel.mono hm2 hAg2 hrx, hRest⟩
          rwa [evalAppEnv_paramsToRTy_cons p0 (p1 :: ps) f x rest] at hStep)

/-- **Symbolic Contract Cut (`cutSymFn`)**: replaces a contracted exported function (with
    list-free return type) with a fresh symbolic return value constrained solely by
    `(paramRefs ∧ req) → ens` (ZERO reference to the function's implementation body!). -/
def cutSymFn {p : VerifiedProject} (tbl_j : ProjectSymTable p) (j : Fin p.numMods)
    (depSymEnv_j : SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl j).impTys)
    (sig : FnSig) (hRetNoList : sig.ret.hasList = false)
    (ec : ExportContract p.pol (p.dag.impl j).surface.modName (p.dag.impl j).impTys sig)
    (n : Nat) :
    SymVal tsSymPrimSig (fun _ => Unit) sig.toRTy × List SymBool × Nat :=
  currySymCut sig.params (fun sargs m =>
    let (sr, m1) := symFreshDataVal sig.ret hRetNoList m
    match symValidParams tbl_j j ec.paramRefs sargs m1 with
    | none => (sr, [], m1)
    | some (sParamValid, csParam, m2) =>
        let fullArgs := appendSymEnv sargs depSymEnv_j
        let (sReq, csReq, m3) := symDenote tsSymPrimSig ec.req fullArgs m2
        let (sEns, csEns, m4) := symDenote tsSymPrimSig ec.ens (sr, fullArgs) m3
        let implGuard := SymBool.mkOr (SymBool.mkNot (SymBool.mkAnd sParamValid sReq)) sEns
        (sr, implGuard :: csEns ++ csReq ++ csParam, m4)) n

private theorem cutSymFn_sound {p : VerifiedProject} {tbl_j : ProjectSymTable p} {j : Fin p.numMods}
    {resolveEnv_j : PredEnvResolver} {depEnv_j : SemEnv (fun _ => Unit) (p.dag.impl j).impTys}
    {env_j : SymValEnv}
    (hPred_j : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl_j j modIdx? impTys = some senv →
      ∃ depEnv, resolveEnv_j modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl_j.nextId env_j senv depEnv)
    {depSymEnv_j : SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl j).impTys}
    (hDep_j : SymEnv.Rel tbl_j.nextId env_j depSymEnv_j depEnv_j)
    {sig : FnSig} (hRetNoList : sig.ret.hasList = false)
    (ec : ExportContract p.pol (p.dag.impl j).surface.modName (p.dag.impl j).impTys sig)
    (f : SemTy (fun _ => Unit) sig.toRTy)
    (hSat : ec.satisfiedAt resolveEnv_j depEnv_j f)
    (n : Nat) (env : SymValEnv)
    (hle_j : tbl_j.nextId ≤ n) (hAg_j : AgreesBelow tbl_j.nextId env_j env) :
    let (sv, cs, n') := cutSymFn tbl_j j depSymEnv_j sig hRetNoList ec n
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
      (∀ g ∈ cs, StableTrue n' env' g) ∧
      SymVal.Rel n' env' sv f := by
  dsimp [cutSymFn]
  apply currySymCut_sound sig.params _ f n env
  intro m env' hm hAg' sargs args hArgs
  have hFreshEq := symFreshDataVal_eq sig.ret hRetNoList m
  have hFresh := symFreshVal_sound tsSymPrimSig (fun _ => Unit) sig.ret.toRTy m
    (symFreshDataVal sig.ret hRetNoList m).1 (symFreshDataVal sig.ret hRetNoList m).2 hFreshEq
  let sr := (symFreshDataVal sig.ret hRetNoList m).1
  let m1 := (symFreshDataVal sig.ret hRetNoList m).2
  let v : SemTy (fun _ => Unit) sig.ret.toRTy := evalAppEnv (sig.toRTy_eq_arrs ▸ f) args
  rcases hFresh.2 v env' with ⟨env1, hAg1, hrSr⟩
  have hm1 : m ≤ m1 := hFresh.1
  have hle_j1 : tbl_j.nextId ≤ m1 := Nat.le_trans hle_j (Nat.le_trans hm hm1)
  have hAg_j1 : AgreesBelow tbl_j.nextId env_j env1 :=
    hAg_j.trans ((hAg'.trans (hAg1.mono hm)).mono hle_j)
  have hArgs1 : SymEnv.Rel m1 env1 sargs args := SymEnv.Rel.mono hm1 hAg1 hArgs
  dsimp only
  cases hVP : symValidParams tbl_j j ec.paramRefs sargs m1 with
  | none =>
    exact ⟨hm1, env1, hAg1, (fun _ h => nomatch h), hrSr⟩
  | some pVP =>
    rcases pVP with ⟨sParamValid, csParam, m2⟩
    dsimp only
    rcases symValidParams_eval_sound hPred_j ec.paramRefs sargs args m1 env1 hle_j1 hAg_j1 hArgs1 hVP with
      ⟨hm2, env2, hAg2, hcsParam, hParamEval⟩
    have hle_j2 : tbl_j.nextId ≤ m2 := Nat.le_trans hle_j1 hm2
    have hAg_j2 : AgreesBelow tbl_j.nextId env_j env2 := hAg_j1.trans (hAg2.mono hle_j1)
    have hFull2 : SymEnv.Rel m2 env2 (appendSymEnv sargs depSymEnv_j) (appendEnv args depEnv_j) :=
      appendSymEnv_rel (SymEnv.Rel.mono hm2 hAg2 hArgs1) (SymEnv.Rel.mono hle_j2 hAg_j2 hDep_j)
    rcases symDenote_sound tsSymPrimSig ec.req (appendSymEnv sargs depSymEnv_j)
        (appendEnv args depEnv_j) m2 env2 hFull2 with
      ⟨hm3, env3, hAg3, hcsReq, hReqEval⟩
    let fullArgs := appendSymEnv sargs depSymEnv_j
    let rReq := symDenote tsSymPrimSig ec.req fullArgs m2
    have hFull3 : SymEnv.Rel rReq.2.2 env3 fullArgs (appendEnv args depEnv_j) :=
      SymEnv.Rel.mono hm3 hAg3 hFull2
    have hSr3 : SymVal.Rel rReq.2.2 env3 sr v :=
      SymVal.Rel.mono (Nat.le_trans hm2 hm3) (hAg2.trans (hAg3.mono hm2)) hrSr
    rcases symDenote_sound tsSymPrimSig ec.ens (sr, fullArgs) (v, appendEnv args depEnv_j)
        rReq.2.2 env3 ⟨hSr3, hFull3⟩ with
      ⟨hm4, env4, hAg4, hcsEns, hEnsEval⟩
    let rEns := symDenote tsSymPrimSig ec.ens (sr, fullArgs) rReq.2.2
    have hm14 : m1 ≤ rEns.2.2 := Nat.le_trans hm2 (Nat.le_trans hm3 hm4)
    have hm24 : m2 ≤ rEns.2.2 := Nat.le_trans hm3 hm4
    have hAg24 : AgreesBelow m2 env2 env4 := hAg3.trans (hAg4.mono hm3)
    have hAg14 : AgreesBelow m1 env1 env4 := hAg2.trans (hAg24.mono hm2)
    refine ⟨Nat.le_trans hm1 hm14, env4, hAg1.trans (hAg14.mono hm1), ?_,
      SymVal.Rel.mono hm14 hAg14 hrSr⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hgRest
    · intro e'' hAe''
      have hP : sParamValid.eval e'' = ec.paramRefs.allValidAt resolveEnv_j args :=
        hParamEval e'' (hAg24.trans (hAe''.mono hm24))
      have hR : rReq.1.eval e'' = denote (ρ := fun _ => Unit) ec.req (appendEnv args depEnv_j) :=
        hReqEval e'' (hAg4.trans (hAe''.mono hm4))
      have hE : rEns.1.eval e'' = denote (ρ := fun _ => Unit) ec.ens (v, appendEnv args depEnv_j) :=
        hEnsEval e'' hAe''
      rw [SymBool.eval_mkOr, SymBool.eval_mkNot, SymBool.eval_mkAnd, hP, hR, hE]
      cases hPv : ec.paramRefs.allValidAt resolveEnv_j args with
      | false => rfl
      | true =>
        cases hRv : denote (ρ := fun _ => Unit) ec.req (appendEnv args depEnv_j) with
        | false => rfl
        | true =>
          have hEv := hSat args hPv hRv
          simp [v, hEv]
    · rcases List.mem_append.mp hgRest with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hcsEns g h1
        · exact (hcsReq g h2).mono hm4 hAg4
      · exact (hcsParam g h3).mono hm24 hAg24

/-- Walk a module's export record, replacing ONLY trusted (`allowCut name = true`) contracted
    (`!ec.ens.isLitTrue`, list-free return) exported functions with their contract-cut `cutSymFn`,
    while leaving untrusted (`allowCut name = false`), uncontracted, and value exports uncut
    (requiring ZERO contract assumption for untrusted exports!). -/
def abstractExports {p : VerifiedProject} (tbl_j : ProjectSymTable p) (j : Fin p.numMods)
    (depSymEnv_j : SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl j).impTys)
    (contracts : List (String × Σ sig : FnSig,
      ExportContract p.pol (p.dag.impl j).surface.modName (p.dag.impl j).impTys sig))
    (allowCut : String → Bool)
    (seen : List String) :
    (es : List (String × ExportSig)) →
    SymVal tsSymPrimSig (fun _ => Unit) (exportsToRTy es) → Nat →
    SymVal tsSymPrimSig (fun _ => Unit) (exportsToRTy es) × List SymBool × Nat
  | [], (), n => ((), [], n)
  | (name, .val _) :: rest, (sv, sRest), n =>
      let (sRest', csRest, n') := abstractExports tbl_j j depSymEnv_j contracts allowCut (name :: seen) rest sRest n
      ((sv, sRest'), csRest, n')
  | (name, .fn sig) :: rest, (sv, sRest), n =>
      let (sv', cs1, n1) :=
        if seen.contains name || !allowCut name then (sv, [], n)
        else if hRet : sig.ret.hasList = false then
          match findCutContract contracts name sig with
          | some ec => cutSymFn tbl_j j depSymEnv_j sig hRet ec n
          | none    => (sv, [], n)
        else (sv, [], n)
      let (sRest', csRest, n2) := abstractExports tbl_j j depSymEnv_j contracts allowCut (name :: seen) rest sRest n1
      ((sv', sRest'), csRest ++ cs1, n2)

/-- Single-module step extending a `ProjectSymTable` with selective Symbolic Contract Cut:
    ONLY exports `(j, name)` with `allowCut name = true` are cut via `cutSymFn`; all untrusted
    exports stay concrete/uncut and add zero contract guards. -/
def buildSelectiveSymTableStep (p : VerifiedProject) (allowCut : String → Bool) (j : Fin p.numMods)
    (tbl : ProjectSymTable p) : ProjectSymTable p :=
  let guardsBefore' := tbl.guardsBefore.push tbl.guards
  match tbl.depSymEnv j with
  | none =>
      { exports      := tbl.exports.push none
        guards       := tbl.guards
        nextId       := tbl.nextId
        guardsBefore := guardsBefore' }
  | some depSymEnv =>
      let (svBody, csBody, nBodyRaw) := symDenote tsSymPrimSig (p.dag.impl j).base.body depSymEnv tbl.nextId
      let nBody := max tbl.nextId nBodyRaw
      let (svAbs, csCut, nAbsRaw) := abstractExports tbl j depSymEnv
        (p.dag.impl j).contracts.exportContracts allowCut [] (p.dag.impl j).surface.exports svBody nBody
      let nAbs := max nBody nAbsRaw
      { exports      := tbl.exports.push (some ⟨exportsToRTy (p.dag.impl j).surface.exports, svAbs⟩)
        guards       := csCut ++ csBody ++ tbl.guards
        nextId       := nAbs
        guardsBefore := guardsBefore' }

/-- Build the selective prefix symbolic table covering strictly modules `0 .. k - 1`. -/
def buildSelectiveSymTablePrefix (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) :
    (k : Nat) → k ≤ p.numMods → ProjectSymTable p
  | 0, _      => ⟨#[], [], 0, #[]⟩
  | k + 1, hk => buildSelectiveSymTableStep p (trusted ⟨k, hk⟩) ⟨k, hk⟩
      (buildSelectiveSymTablePrefix p trusted k (Nat.le_of_succ_le hk))

/-- Build the selective modular Assume–Guarantee project symbolic table ONCE in O(n) over `p.dag`,
    cutting ONLY upstream exported functions `(j, name)` with `trusted j name = true` (and a
    non-trivial list-free `!ec.ens.isLitTrue` contract). All untrusted exports remain uncut! -/
def buildSelectiveSymTable (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) : ProjectSymTable p :=
  buildSelectiveSymTablePrefix p trusted p.numMods (Nat.le_refl p.numMods)

/-- Build the modular Assume–Guarantee project symbolic table ONCE in O(n) over `p.dag`,
    cutting every upstream exported function with a non-trivial `!ec.ens.isLitTrue` contract. -/
def buildModularSymTable (p : VerifiedProject) : ProjectSymTable p :=
  buildSelectiveSymTable p (fun _ _ => true)

/-! ### Selective & Modular Assume–Guarantee Semantics & Soundness -/

/-- Trusted upstream exports strictly before `k` satisfy their contracts on `p.eval`:
    ONLY exports `(j, name)` with `j.val < k` AND `trusted j name = true` are assumed to satisfy
    `ec.satisfiedAt`; untrusted exports need ZERO contract assumptions! -/
def SelectiveUpstreamContractsHold (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (k : Nat) : Prop :=
  ∀ (j : Fin p.numMods), j.val < k →
    (p.dag.impl j).contracts.selectiveExportContractsHold (trusted j)
      (p.resolvePredEnv j) (p.evalDepEnv j) (p.eval j)

/-- All upstream modules strictly before `k` satisfy their export contracts on `p.eval`. -/
def UpstreamContractsHold (p : VerifiedProject) (k : Nat) : Prop :=
  ∀ (j : Fin p.numMods), j.val < k →
    (p.dag.impl j).contracts.allExportContractsHold
      (p.resolvePredEnv j) (p.evalDepEnv j) (p.eval j)

private theorem selectiveUpstreamContractsHold_of_all {p : VerifiedProject} {k : Nat}
    (hUp : UpstreamContractsHold p k) :
    SelectiveUpstreamContractsHold p (fun _ _ => true) k :=
  fun j hj name sig ec _ hMem f hProj => hUp j hj name sig ec hMem f hProj

private theorem buildSemEnv_isSome_of_same_types :
    ∀ (impTys : List (RTy tsPrimSig))
      (xs ys : List (Option (EvalExport (sig := tsPrimSig) (fun _ => Unit)))),
      xs.map (Option.map Sigma.fst) = ys.map (Option.map Sigma.fst) →
      (∃ env, buildSemEnv (ρ := fun _ => Unit) impTys xs = some env) →
      ∃ env, buildSemEnv (ρ := fun _ => Unit) impTys ys = some env
  | [], [], [], _, _ => ⟨(), rfl⟩
  | [], [], _ :: _, hEq, _ | [], _ :: _, [], hEq, _ => by cases hEq
  | [], _ :: _, _ :: _, _, ⟨_, h⟩ => by cases h
  | _ :: _, [], _, _, ⟨_, h⟩ => by cases h
  | _ :: _, _ :: _, [], hEq, _ => by cases hEq
  | τ :: tys, ox :: xs, oy :: ys, hEq, ⟨env, hX⟩ => by
      simp only [List.map_cons, List.cons.injEq] at hEq
      rcases hEq with ⟨hHead, hTail⟩
      cases ox with
      | none => cases hX
      | some ex =>
        cases oy with
        | none => simp at hHead
        | some ey =>
          rcases ex with ⟨τx, vx⟩
          rcases ey with ⟨τy, vy⟩
          simp only [Option.map_some, Option.some.injEq] at hHead
          subst hHead
          dsimp [buildSemEnv] at hX ⊢
          by_cases hty : τx = τ
          · subst hty
            simp only [↓reduceDIte] at hX ⊢
            cases hRestX : buildSemEnv (ρ := fun _ => Unit) tys xs with
            | none => simp [hRestX] at hX
            | some envRest =>
              rcases buildSemEnv_isSome_of_same_types tys xs ys hTail ⟨envRest, hRestX⟩ with ⟨envY, hRestY⟩
              exact ⟨(vy, envY), by simp [hRestY]⟩
          · simp [hty] at hX

private theorem buildSemEnv_isSome_any (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) :
    ∃ env : SemEnv (fun _ => Unit) (p.dag.impl i).impTys,
      buildSemEnv (ρ := fun _ => Unit) (p.dag.impl i).impTys
        ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, modVal j⟩)) =
      some env := by
  have hReal : buildSemEnv (ρ := fun _ => Unit) (p.dag.impl i).impTys
      ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.eval j⟩)) =
      some (p.evalDepEnv i) := by
    have hMap : (p.dag.deps i).map (evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base))) =
        (p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.eval j⟩) := by
      apply List.map_congr_left
      intro j _
      exact p.evalDAG_eq_eval j
    rw [← hMap]
    exact p.buildSemEnv_eq_evalDepEnv i
  apply buildSemEnv_isSome_of_same_types (p.dag.impl i).impTys _ _ _ ⟨p.evalDepEnv i, hReal⟩
  simp [List.map_map]

/-- Computable dependency environment of module `i` under an arbitrary family of module export values. -/
def depEnvOf (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) : SemEnv (fun _ => Unit) (p.dag.impl i).impTys :=
  match h : buildSemEnv (ρ := fun _ => Unit) (p.dag.impl i).impTys
      ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, modVal j⟩)) with
  | some env => env
  | none =>
      False.elim (by
        rcases buildSemEnv_isSome_any p modVal i with ⟨_, hs⟩
        rw [hs] at h; cases h)

private theorem buildSemEnv_eq_depEnvOf (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) :
    buildSemEnv (ρ := fun _ => Unit) (p.dag.impl i).impTys
      ((p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, modVal j⟩)) =
    some (depEnvOf p modVal i) := by
  dsimp only [depEnvOf]
  split
  · rename_i env h; exact h
  · rename_i h
    rcases buildSemEnv_isSome_any p modVal i with ⟨_, hs⟩
    rw [hs] at h; cases h

theorem depEnvOf_eval (p : VerifiedProject) (i : Fin p.numMods) :
    depEnvOf p p.eval i = p.evalDepEnv i := by
  have h1 := buildSemEnv_eq_depEnvOf p p.eval i
  have h2 := p.buildSemEnv_eq_evalDepEnv i
  have hMap : (p.dag.deps i).map (evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base))) =
      (p.dag.deps i).map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.eval j⟩) := by
    apply List.map_congr_left
    intro j _
    exact p.evalDAG_eq_eval j
  rw [hMap] at h2
  exact Option.some.inj (h1.symm.trans h2)

/-- Predicate environment resolver under an arbitrary family of module export values. -/
def resolvePredEnvOf (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (selfIdx : Fin p.numMods) : PredEnvResolver :=
  fun modIdx? impTys =>
    match modIdx? with
    | none =>
        if hImp : (p.dag.impl selfIdx).impTys = impTys then
          some (hImp ▸ depEnvOf p modVal selfIdx)
        else none
    | some k =>
        if hLt : k < p.numMods then
          let predIdx : Fin p.numMods := ⟨k, hLt⟩
          if hImp : (p.dag.impl predIdx).impTys = impTys then
            some (hImp ▸ depEnvOf p modVal predIdx)
          else none
        else none

theorem resolvePredEnvOf_eval (p : VerifiedProject) (selfIdx : Fin p.numMods) :
    resolvePredEnvOf p p.eval selfIdx = p.resolvePredEnv selfIdx := by
  funext modIdx? impTys
  cases modIdx? with
  | none =>
    simp [resolvePredEnvOf, VerifiedProject.resolvePredEnv, VerifiedProject.resolvePredEnvWithSelf,
      depEnvOf_eval]
  | some k =>
    by_cases hLt : k < p.numMods
    · simp [resolvePredEnvOf, VerifiedProject.resolvePredEnv, VerifiedProject.resolvePredEnvWithSelf,
        hLt, depEnvOf_eval]
    · simp [resolvePredEnvOf, VerifiedProject.resolvePredEnv, VerifiedProject.resolvePredEnvWithSelf, hLt]

/-- Callee dependency environment resolver under an arbitrary family of module export values. -/
def resolveCalleeDepEnvOf (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SemEnv (fun _ => Unit) cobl.calleeImpTys) :=
  let targetIdx? : Option (Fin p.numMods) :=
    match cobl.calleeDepIdx? with
    | none   => some i
    | some k => if hLt : k < p.numMods then some ⟨k, hLt⟩ else none
  match targetIdx? with
  | none => none
  | some calleeIdx =>
      if hImp : (p.dag.impl calleeIdx).impTys = cobl.calleeImpTys then
        some (hImp ▸ depEnvOf p modVal calleeIdx)
      else none

theorem resolveCalleeDepEnvOf_eval (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    resolveCalleeDepEnvOf p p.eval i cobl = p.resolveCalleeDepEnv? i cobl := by
  dsimp [resolveCalleeDepEnvOf, VerifiedProject.resolveCalleeDepEnv?]
  cases cobl.calleeDepIdx? with
  | none => simp [depEnvOf_eval]
  | some k =>
    by_cases hLt : k < p.numMods <;> simp [hLt, depEnvOf_eval]

/-- Selective component-wise conformance of a module's export record `val` against `realVal`
    (from its implementation body) and `contracts`:
    - exports with `allowCut name = true` and a cuttable (`!ec.ens.isLitTrue`, list-free) contract
      must satisfy `ec.satisfiedAt`;
    - ALL other exports — including untrusted (`allowCut name = false`) `[T]` / `[E]` / refuted
      exports, uncontracted exports, and value exports — are constrained solely by equality
      `v = rv` with `realVal` (ZERO contract assumption required!). -/
def SelectiveExportsConform {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (contracts : List (String × Σ sig : FnSig, ExportContract pol m impTys sig))
    (allowCut : String → Bool)
    (resolveEnv : PredEnvResolver) (depEnv : SemEnv (fun _ => Unit) impTys)
    (seen : List String) :
    (es : List (String × ExportSig)) →
    SemTy (fun _ => Unit) (exportsToRTy es) →
    SemTy (fun _ => Unit) (exportsToRTy es) → Prop
  | [], (), () => True
  | (name, .val _) :: rest, (v, vr), (rv, rvr) =>
      v = rv ∧ SelectiveExportsConform contracts allowCut resolveEnv depEnv (name :: seen) rest vr rvr
  | (name, .fn sig) :: rest, (v, vr), (rv, rvr) =>
      (if seen.contains name || !allowCut name then v = rv
       else match findCutContract contracts name sig with
       | some ec => ec.satisfiedAt resolveEnv depEnv v
       | none    => v = rv) ∧
      SelectiveExportsConform contracts allowCut resolveEnv depEnv (name :: seen) rest vr rvr

/-- Whole-module component-wise conformance (`allowCut := fun _ => true`). -/
abbrev ExportsConformAt {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (contracts : List (String × Σ sig : FnSig, ExportContract pol m impTys sig))
    (resolveEnv : PredEnvResolver) (depEnv : SemEnv (fun _ => Unit) impTys)
    (seen : List String) :=
  SelectiveExportsConform contracts (fun _ => true) resolveEnv depEnv seen

/-- General selective Assume–Guarantee project environment up to index `k`: an arbitrary family of
    module export values agreeing with each module body on ALL untrusted (`trusted j name = false`)
    and uncontracted exports, and satisfying `ExportContract.satisfiedAt` ONLY for trusted
    (`trusted j name = true`) cuttable exports at `j.val < k`. -/
structure SelectiveModularProjectEnv (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (k : Nat) where
  modVal   : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports)
  hConform : ∀ (j : Fin p.numMods), j.val < k →
    SelectiveExportsConform (p.dag.impl j).contracts.exportContracts (trusted j)
      (resolvePredEnvOf p modVal j) (depEnvOf p modVal j) []
      (p.dag.impl j).surface.exports
      (modVal j)
      (denote (ρ := fun _ => Unit) (p.dag.impl j).base.body (depEnvOf p modVal j))

/-- Whole-module Assume–Guarantee project environment (`trusted := fun _ _ => true`). -/
abbrev ModularProjectEnv (p : VerifiedProject) (k : Nat) :=
  SelectiveModularProjectEnv p (fun _ _ => true) k

def SelectiveModularProjectEnv.depEnv {p : VerifiedProject}
    {trusted : (j : Fin p.numMods) → String → Bool} {k : Nat}
    (M : SelectiveModularProjectEnv p trusted k) (i : Fin p.numMods) :
    SemEnv (fun _ => Unit) (p.dag.impl i).impTys :=
  depEnvOf p M.modVal i

def SelectiveModularProjectEnv.resolvePredEnv {p : VerifiedProject}
    {trusted : (j : Fin p.numMods) → String → Bool} {k : Nat}
    (M : SelectiveModularProjectEnv p trusted k) (selfIdx : Fin p.numMods) : PredEnvResolver :=
  resolvePredEnvOf p M.modVal selfIdx

def SelectiveModularProjectEnv.resolveCalleeDepEnv? {p : VerifiedProject}
    {trusted : (j : Fin p.numMods) → String → Bool} {k : Nat}
    (M : SelectiveModularProjectEnv p trusted k)
    (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SemEnv (fun _ => Unit) cobl.calleeImpTys) :=
  resolveCalleeDepEnvOf p M.modVal i cobl

def SelectiveModularProjectEnv.callOblHolds {p : VerifiedProject}
    {trusted : (j : Fin p.numMods) → String → Bool} {k : Nat}
    (M : SelectiveModularProjectEnv p trusted k)
    (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys) : Prop :=
  ∃ calleeDepEnv,
    M.resolveCalleeDepEnv? i cobl = some calleeDepEnv ∧
    cobl.holdsAt (M.resolvePredEnv i) (M.depEnv i) calleeDepEnv

abbrev ModularProjectEnv.depEnv {p : VerifiedProject} {k : Nat} (M : ModularProjectEnv p k)
    (i : Fin p.numMods) : SemEnv (fun _ => Unit) (p.dag.impl i).impTys :=
  SelectiveModularProjectEnv.depEnv M i

abbrev ModularProjectEnv.resolvePredEnv {p : VerifiedProject} {k : Nat} (M : ModularProjectEnv p k)
    (selfIdx : Fin p.numMods) : PredEnvResolver :=
  SelectiveModularProjectEnv.resolvePredEnv M selfIdx

abbrev ModularProjectEnv.resolveCalleeDepEnv? {p : VerifiedProject} {k : Nat} (M : ModularProjectEnv p k)
    (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys) :
    Option (SemEnv (fun _ => Unit) cobl.calleeImpTys) :=
  SelectiveModularProjectEnv.resolveCalleeDepEnv? M i cobl

abbrev ModularProjectEnv.callOblHolds {p : VerifiedProject} {k : Nat} (M : ModularProjectEnv p k)
    (i : Fin p.numMods) (cobl : CallObl p.pol (p.dag.impl i).impTys) : Prop :=
  SelectiveModularProjectEnv.callOblHolds M i cobl

private theorem selectiveExportsConform_of_selectiveContracts {pol : BoundaryPolicy} {m : Mod}
    {impTys : List (RTy tsPrimSig)}
    (contracts : List (String × Σ sig : FnSig, ExportContract pol m impTys sig))
    (allowCut : String → Bool)
    (resolveEnv : PredEnvResolver) (depEnv : SemEnv (fun _ => Unit) impTys) :
    ∀ (seen : List String) (es : List (String × ExportSig))
      (v : SemTy (fun _ => Unit) (exportsToRTy es)),
      (∀ (name : String) (sig : FnSig) (ec : ExportContract pol m impTys sig),
        allowCut name = true →
        seen.contains name = false →
        (name, ⟨sig, ec⟩) ∈ contracts →
        ∀ (f : SemTy (fun _ => Unit) sig.toRTy),
          projectExportSem name es v = some ⟨.fn sig, f⟩ →
          ec.satisfiedAt resolveEnv depEnv f) →
      SelectiveExportsConform contracts allowCut resolveEnv depEnv seen es v v
  | _, [], (), _ => trivial
  | seen, (name, .val _) :: rest, (v, vr), hAll => by
      refine ⟨rfl, selectiveExportsConform_of_selectiveContracts contracts allowCut resolveEnv depEnv (name :: seen) rest vr ?_⟩
      intro target sig ec hAllow hNotSeen hMem f hProj
      have hNe : (name == target) = false := by
        cases heq : (name == target)
        · rfl
        · have : name = target := eq_of_beq heq
          subst this
          simp at hNotSeen
      have hNotOld : seen.contains target = false := by
        cases hc : seen.contains target
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) (by simp at hNotSeen; exact hNotSeen.2)
      exact hAll target sig ec hAllow hNotOld hMem f (by simp [projectExportSem, hNe, hProj])
  | seen, (name, .fn sig) :: rest, (v, vr), hAll => by
      refine ⟨?_, selectiveExportsConform_of_selectiveContracts contracts allowCut resolveEnv depEnv (name :: seen) rest vr ?_⟩
      · cases hSkip : (seen.contains name || !allowCut name) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hParts := Bool.or_eq_false_iff.mp hSkip
          have hSeen : seen.contains name = false := hParts.1
          have hAllow : allowCut name = true := by simpa using hParts.2
          cases hCut : findCutContract contracts name sig with
          | none => trivial
          | some ec =>
            have hMem := (findCutContract_mem hCut).1
            exact hAll name sig ec hAllow hSeen hMem v (by simp [projectExportSem])
      · intro target sig' ec hAllow hNotSeen hMem f hProj
        have hNe : (name == target) = false := by
          cases heq : (name == target)
          · rfl
          · have : name = target := eq_of_beq heq
            subst this
            simp at hNotSeen
        have hNotOld : seen.contains target = false := by
          cases hc : seen.contains target
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) (by simp at hNotSeen; exact hNotSeen.2)
        exact hAll target sig' ec hAllow hNotOld hMem f (by simp [projectExportSem, hNe, hProj])

/-- Concrete `p.eval` forms a valid `SelectiveModularProjectEnv p trusted k` whenever
    `SelectiveUpstreamContractsHold p trusted k` (needing ZERO assumption on untrusted exports!). -/
def SelectiveModularProjectEnv.ofReal (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (k : Nat)
    (hUp : SelectiveUpstreamContractsHold p trusted k) :
    SelectiveModularProjectEnv p trusted k where
  modVal := p.eval
  hConform := fun j hj => by
    rw [depEnvOf_eval, resolvePredEnvOf_eval, ← p.eval_eq_denote_evalDepEnv j]
    exact selectiveExportsConform_of_selectiveContracts
      (p.dag.impl j).contracts.exportContracts (trusted j) (p.resolvePredEnv j) (p.evalDepEnv j)
      [] (p.dag.impl j).surface.exports (p.eval j)
      (fun name sig ec hAllow _ hMem f hProj => hUp j hj name sig ec hAllow hMem f hProj)

/-- Concrete `p.eval` forms a valid `ModularProjectEnv p k` whenever `UpstreamContractsHold p k`. -/
def ModularProjectEnv.ofReal (p : VerifiedProject) (k : Nat) (hUp : UpstreamContractsHold p k) :
    ModularProjectEnv p k :=
  SelectiveModularProjectEnv.ofReal p (fun _ _ => true) k (selectiveUpstreamContractsHold_of_all hUp)

private theorem abstractExports_sound {p : VerifiedProject} {tbl_j : ProjectSymTable p} {j : Fin p.numMods}
    {resolveEnv_j : PredEnvResolver} {depEnv_j : SemEnv (fun _ => Unit) (p.dag.impl j).impTys}
    {env_j : SymValEnv}
    (hPred_j : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl_j j modIdx? impTys = some senv →
      ∃ depEnv, resolveEnv_j modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl_j.nextId env_j senv depEnv)
    {depSymEnv_j : SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl j).impTys}
    (hDep_j : SymEnv.Rel tbl_j.nextId env_j depSymEnv_j depEnv_j)
    (contracts : List (String × Σ sig : FnSig,
      ExportContract p.pol (p.dag.impl j).surface.modName (p.dag.impl j).impTys sig))
    (allowCut : String → Bool) :
    ∀ (seen : List String) (es : List (String × ExportSig))
      (svBody : SymVal tsSymPrimSig (fun _ => Unit) (exportsToRTy es))
      (val realVal : SemTy (fun _ => Unit) (exportsToRTy es))
      (n : Nat) (env : SymValEnv),
      tbl_j.nextId ≤ n → AgreesBelow tbl_j.nextId env_j env →
      SymVal.Rel n env svBody realVal →
      SelectiveExportsConform contracts allowCut resolveEnv_j depEnv_j seen es val realVal →
      let (svAbs, cs, n') := abstractExports tbl_j j depSymEnv_j contracts allowCut seen es svBody n
      n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
        (∀ g ∈ cs, StableTrue n' env' g) ∧
        SymVal.Rel n' env' svAbs val
  | _, [], (), (), (), n, env, _, _, _, _ =>
      ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | seen, (name, .val _) :: rest, (sv, sRest), (v, vr), (rv, rvr), n, env, hle, hAg, hRel, hConf => by
      dsimp [abstractExports]
      rcases hConf with ⟨rfl, hConfRest⟩
      rcases abstractExports_sound hPred_j hDep_j contracts allowCut (name :: seen) rest sRest vr rvr n env
          hle hAg hRel.2 hConfRest with ⟨hn', env', hAg', hcs', hRestR⟩
      exact ⟨hn', env', hAg', hcs', ⟨SymVal.Rel.mono hn' hAg' hRel.1, hRestR⟩⟩
  | seen, (name, .fn sig) :: rest, (sv, sRest), (v, vr), (rv, rvr), n, env, hle, hAg, hRel, hConf => by
      dsimp [abstractExports]
      rcases hConf with ⟨hHeadConf, hConfRest⟩
      have hHeadStep :
          let r1 :=
            if seen.contains name || !allowCut name then (sv, [], n)
            else if hRet : sig.ret.hasList = false then
              match findCutContract contracts name sig with
              | some ec => cutSymFn tbl_j j depSymEnv_j sig hRet ec n
              | none    => (sv, [], n)
            else (sv, [], n)
          n ≤ r1.2.2 ∧ ∃ env1, AgreesBelow n env env1 ∧
            (∀ g ∈ r1.2.1, StableTrue r1.2.2 env1 g) ∧
            SymVal.Rel r1.2.2 env1 r1.1 v := by
        cases hSkip : (seen.contains name || !allowCut name) with
        | true =>
          simp only [hSkip, ↓reduceIte] at hHeadConf ⊢
          subst hHeadConf
          exact ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), hRel.1⟩
        | false =>
          simp only [hSkip, Bool.false_eq_true, ↓reduceIte] at hHeadConf ⊢
          cases hCut : findCutContract contracts name sig with
          | none =>
            simp only [hCut] at hHeadConf ⊢
            subst hHeadConf
            by_cases hRet : sig.ret.hasList = false
            · simp only [hRet, ↓reduceDIte]
              exact ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), hRel.1⟩
            · simp only [hRet]
              exact ⟨Nat.le_refl n, env, AgreesBelow.refl n env, (fun _ h => nomatch h), hRel.1⟩
          | some ec =>
            have hRet : sig.ret.hasList = false := (findCutContract_mem hCut).2.2
            simp only [hCut, hRet, ↓reduceDIte] at hHeadConf ⊢
            exact cutSymFn_sound hPred_j hDep_j hRet ec v hHeadConf n env hle hAg
      rcases hHeadStep with ⟨hn1, env1, hAg1, hcs1, hHeadR⟩
      let r1 :=
        if seen.contains name || !allowCut name then (sv, [], n)
        else if hRet : sig.ret.hasList = false then
          match findCutContract contracts name sig with
          | some ec => cutSymFn tbl_j j depSymEnv_j sig hRet ec n
          | none    => (sv, [], n)
        else (sv, [], n)
      rcases abstractExports_sound hPred_j hDep_j contracts allowCut (name :: seen) rest sRest vr rvr
          r1.2.2 env1 (Nat.le_trans hle hn1) (hAg.trans (hAg1.mono hle))
          (SymVal.Rel.mono hn1 hAg1 hRel.2) hConfRest with ⟨hn2, env2, hAg2, hcs2, hRestR⟩
      refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_,
        ⟨SymVal.Rel.mono hn2 hAg2 hHeadR, hRestR⟩⟩
      intro g hg
      rcases List.mem_append.mp hg with h2 | h1
      · exact hcs2 g h2
      · exact (hcs1 g h1).mono hn2 hAg2

private theorem castSymEnv_rel_eq {Γ₁ Γ₂ : List (RTy tsPrimSig)} (hEq : Γ₁ = Γ₂)
    {n : Nat} {env : SymValEnv}
    {sγ : SymEnv tsSymPrimSig (fun _ => Unit) Γ₁}
    {γ : SemEnv (fun _ => Unit) Γ₁}
    (hR : SymEnv.Rel n env sγ γ) :
    SymEnv.Rel n env (hEq ▸ sγ) (hEq ▸ γ) := by
  cases hEq
  exact hR

private theorem buildDepSymEnvFromExports_sound_mod (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (arr : Array (Option (SymExport tsSymPrimSig (fun _ => Unit))))
    (nid : Nat) (env : SymValEnv) (bound : Nat)
    (hExp : ∀ (j : Fin p.numMods) (exp : SymExport tsSymPrimSig (fun _ => Unit)),
      j.val < bound →
      arr[j.val]? = some (some exp) →
      ∃ hEq : exp.1 = exportsToRTy (p.dag.impl j).surface.exports,
        SymVal.Rel nid env (hEq ▸ exp.2) (modVal j)) :
    ∀ (deps : List (Fin p.numMods)) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      (∀ d ∈ deps, d.val < bound) →
      buildDepSymEnvFromExports arr deps impTys = some senv →
      ∃ depEnv : SemEnv (fun _ => Unit) impTys,
        buildSemEnv (ρ := fun _ => Unit) impTys
          (deps.map (fun j => some ⟨exportsToRTy (p.dag.impl j).surface.exports, modVal j⟩)) = some depEnv ∧
        SymEnv.Rel nid env senv depEnv
  | [], [], (), _, _ => ⟨(), rfl, trivial⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | j :: js, τ :: tys, _, hDepsLt, h => by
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
              rcases hExp j ⟨τ', sv⟩ (hDepsLt j (List.mem_cons_self ..)) hget with ⟨hEqJ, hrJ⟩
              rcases buildDepSymEnvFromExports_sound_mod p modVal arr nid env bound hExp js tys sRest
                (fun d hd => hDepsLt d (List.mem_cons_of_mem _ hd)) hrest with ⟨depRest, hBR, hrRest⟩
              cases hEqJ
              exact ⟨(modVal j, depRest), by simp [buildSemEnv, hBR], ⟨hrJ, hrRest⟩⟩
          · simp [hty] at h

private theorem depSymEnv_sound_of_bound (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (tbl : ProjectSymTable p) (env : SymValEnv) (bound : Nat)
    (hExp : ∀ (j : Fin p.numMods) (exp : SymExport tsSymPrimSig (fun _ => Unit)),
      j.val < bound →
      tbl.exports[j.val]? = some (some exp) →
      ∃ hEq : exp.1 = exportsToRTy (p.dag.impl j).surface.exports,
        SymVal.Rel tbl.nextId env (hEq ▸ exp.2) (modVal j))
    (i : Fin p.numMods) (hi : i.val ≤ bound)
    (senv : SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl i).impTys)
    (hDep : tbl.depSymEnv i = some senv) :
    SymEnv.Rel tbl.nextId env senv (depEnvOf p modVal i) := by
  have hDepsLt : ∀ d ∈ p.dag.deps i, d.val < bound := fun d hd =>
    Nat.lt_of_lt_of_le (p.dag.acyclic i d hd) hi
  rcases buildDepSymEnvFromExports_sound_mod p modVal tbl.exports tbl.nextId env bound hExp
    (p.dag.deps i) (p.dag.impl i).impTys senv hDepsLt hDep with ⟨depEnv, hBuild, hRel⟩
  have hEq := Option.some.inj (hBuild.symm.trans (buildSemEnv_eq_depEnvOf p modVal i))
  subst hEq
  exact hRel

private theorem resolveSymPredEnv_sound_of_bound (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (tbl : ProjectSymTable p) (env : SymValEnv) (bound : Nat)
    (hExp : ∀ (j : Fin p.numMods) (exp : SymExport tsSymPrimSig (fun _ => Unit)),
      j.val < bound →
      tbl.exports[j.val]? = some (some exp) →
      ∃ hEq : exp.1 = exportsToRTy (p.dag.impl j).surface.exports,
        SymVal.Rel tbl.nextId env (hEq ▸ exp.2) (modVal j))
    (selfIdx : Fin p.numMods) (hSelf : selfIdx.val ≤ bound)
    (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
    (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys)
    (hRes : resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv) :
    ∃ depEnv, resolvePredEnvOf p modVal selfIdx modIdx? impTys = some depEnv ∧
      SymEnv.Rel tbl.nextId env senv depEnv := by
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
        exact ⟨depEnvOf p modVal selfIdx, by simp [resolvePredEnvOf],
          depSymEnv_sound_of_bound p modVal tbl env bound hExp selfIdx hSelf s0 hd⟩
    · simp [hImp] at hRes
  | some k =>
    by_cases hLt : k < selfIdx.val
    · simp only [hLt, ↓reduceDIte] at hRes
      have hLtMod : k < p.numMods := Nat.lt_trans hLt selfIdx.isLt
      have hkLe : k ≤ bound := Nat.le_trans (Nat.le_of_lt hLt) hSelf
      by_cases hImp : (p.dag.impl ⟨k, hLtMod⟩).impTys = impTys
      · subst hImp
        simp only [↓reduceDIte] at hRes
        cases hd : tbl.depSymEnv ⟨k, hLtMod⟩ with
        | none => simp [hd] at hRes
        | some s0 =>
          simp only [hd, Option.map_some, Option.some.injEq] at hRes
          subst hRes
          exact ⟨depEnvOf p modVal ⟨k, hLtMod⟩, by simp [resolvePredEnvOf, hLtMod],
            depSymEnv_sound_of_bound p modVal tbl env bound hExp ⟨k, hLtMod⟩ hkLe s0 hd⟩
      · simp [hImp] at hRes
    · simp [hLt] at hRes

private theorem resolveSymCalleeDepEnv_sound_of_bound (p : VerifiedProject)
    (modVal : ∀ j : Fin p.numMods, SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl j).surface.exports))
    (tbl : ProjectSymTable p) (env : SymValEnv) (bound : Nat)
    (hExp : ∀ (j : Fin p.numMods) (exp : SymExport tsSymPrimSig (fun _ => Unit)),
      j.val < bound →
      tbl.exports[j.val]? = some (some exp) →
      ∃ hEq : exp.1 = exportsToRTy (p.dag.impl j).surface.exports,
        SymVal.Rel tbl.nextId env (hEq ▸ exp.2) (modVal j))
    (i : Fin p.numMods) (hi : i.val ≤ bound)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (calleeSym : SymEnv tsSymPrimSig (fun _ => Unit) cobl.calleeImpTys)
    (hRes : resolveSymCalleeDepEnv tbl i cobl = some calleeSym) :
    ∃ calleeDepEnv, resolveCalleeDepEnvOf p modVal i cobl = some calleeDepEnv ∧
      SymEnv.Rel tbl.nextId env calleeSym calleeDepEnv := by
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
        exact ⟨hImp ▸ depEnvOf p modVal i,
          by simp [resolveCalleeDepEnvOf, hIdx, hImp],
          castSymEnv_rel_eq hImp (depSymEnv_sound_of_bound p modVal tbl env bound hExp i hi s0 hd)⟩
    · simp [hImp] at hRes
  | some k =>
    simp only [hIdx] at hRes
    by_cases hLt : k < i.val
    · simp only [hLt, ↓reduceDIte] at hRes
      have hLtMod : k < p.numMods := Nat.lt_trans hLt i.isLt
      have hkLe : k ≤ bound := Nat.le_trans (Nat.le_of_lt hLt) hi
      by_cases hImp : (p.dag.impl ⟨k, hLtMod⟩).impTys = cobl.calleeImpTys
      · simp only [hImp, ↓reduceDIte] at hRes
        cases hd : tbl.depSymEnv ⟨k, hLtMod⟩ with
        | none => simp [hd] at hRes
        | some s0 =>
          simp only [hd, Option.map_some, Option.some.injEq] at hRes
          subst hRes
          exact ⟨hImp ▸ depEnvOf p modVal ⟨k, hLtMod⟩,
            by simp [resolveCalleeDepEnvOf, hIdx, hLtMod, hImp],
            castSymEnv_rel_eq hImp (depSymEnv_sound_of_bound p modVal tbl env bound hExp ⟨k, hLtMod⟩ hkLe s0 hd)⟩
      · simp [hImp] at hRes
    · simp [hLt] at hRes

private theorem buildSelectiveSymTableStep_sizes (p : VerifiedProject) (allowCut : String → Bool)
    (j : Fin p.numMods) (tbl : ProjectSymTable p) :
    (buildSelectiveSymTableStep p allowCut j tbl).exports.size = tbl.exports.size + 1 ∧
    (buildSelectiveSymTableStep p allowCut j tbl).guardsBefore.size = tbl.guardsBefore.size + 1 ∧
    tbl.nextId ≤ (buildSelectiveSymTableStep p allowCut j tbl).nextId ∧
    (∀ idx < tbl.exports.size, (buildSelectiveSymTableStep p allowCut j tbl).exports[idx]? = tbl.exports[idx]?) ∧
    (∀ idx < tbl.guardsBefore.size, (buildSelectiveSymTableStep p allowCut j tbl).guardsBefore[idx]? = tbl.guardsBefore[idx]?) ∧
    (buildSelectiveSymTableStep p allowCut j tbl).guardsBefore[tbl.guardsBefore.size]? = some tbl.guards := by
  dsimp [buildSelectiveSymTableStep]
  cases tbl.depSymEnv j with
  | none =>
    refine ⟨by simp, by simp, Nat.le_refl _,
      fun idx hidx => by simp [Array.getElem?_push, Nat.ne_of_lt hidx],
      fun idx hidx => by simp [Array.getElem?_push, Nat.ne_of_lt hidx],
      by simp⟩
  | some depSymEnv =>
    refine ⟨by simp, by simp, Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..),
      fun idx hidx => by simp [Array.getElem?_push, Nat.ne_of_lt hidx],
      fun idx hidx => by simp [Array.getElem?_push, Nat.ne_of_lt hidx],
      by simp⟩

private theorem buildSelectiveSymTablePrefix_sizes (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) :
    ∀ (k : Nat) (hk : k ≤ p.numMods),
      (buildSelectiveSymTablePrefix p trusted k hk).exports.size = k ∧
      (buildSelectiveSymTablePrefix p trusted k hk).guardsBefore.size = k
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
      have ih := buildSelectiveSymTablePrefix_sizes p trusted k (Nat.le_of_succ_le hk)
      have hOne := buildSelectiveSymTableStep_sizes p (trusted ⟨k, hk⟩) ⟨k, hk⟩
        (buildSelectiveSymTablePrefix p trusted k (Nat.le_of_succ_le hk))
      exact ⟨by simpa [buildSelectiveSymTablePrefix, ih.1] using hOne.1,
             by simpa [buildSelectiveSymTablePrefix, ih.2] using hOne.2.1⟩

private theorem buildSelectiveSymTablePrefix_mono (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool)
    (k₁ : Nat) (hk₁ : k₁ ≤ p.numMods) :
    ∀ (k₂ : Nat) (hk₂ : k₂ ≤ p.numMods), k₁ ≤ k₂ →
      let t₁ := buildSelectiveSymTablePrefix p trusted k₁ hk₁
      let t₂ := buildSelectiveSymTablePrefix p trusted k₂ hk₂
      t₁.nextId ≤ t₂.nextId ∧
      (∀ idx < k₁, t₂.exports[idx]? = t₁.exports[idx]?) ∧
      (∀ idx < k₁, t₂.guardsBefore[idx]? = t₁.guardsBefore[idx]?) ∧
      (k₁ < k₂ → t₂.guardsBefore[k₁]? = some t₁.guards)
  | 0, hk₂, hle => by
      have hk10 : k₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst hk10
      exact ⟨Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
  | k₂ + 1, hk₂, hle => by
      by_cases hEq : k₁ = k₂ + 1
      · subst hEq
        exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
      · have hlePrev : k₁ ≤ k₂ := by omega
        have ih := buildSelectiveSymTablePrefix_mono p trusted k₁ hk₁ k₂ (Nat.le_of_succ_le hk₂) hlePrev
        let tPrev := buildSelectiveSymTablePrefix p trusted k₂ (Nat.le_of_succ_le hk₂)
        have hSz := buildSelectiveSymTablePrefix_sizes p trusted k₂ (Nat.le_of_succ_le hk₂)
        have hOne := buildSelectiveSymTableStep_sizes p (trusted ⟨k₂, hk₂⟩) ⟨k₂, hk₂⟩ tPrev
        refine ⟨Nat.le_trans ih.1 hOne.2.2.1, ?_, ?_, ?_⟩
        · intro idx hidx
          have hlt2 : idx < tPrev.exports.size := by rw [hSz.1]; exact Nat.lt_of_lt_of_le hidx hlePrev
          exact (hOne.2.2.2.1 idx hlt2).trans (ih.2.1 idx hidx)
        · intro idx hidx
          have hlt2 : idx < tPrev.guardsBefore.size := by rw [hSz.2]; exact Nat.lt_of_lt_of_le hidx hlePrev
          exact (hOne.2.2.2.2.1 idx hlt2).trans (ih.2.2.1 idx hidx)
        · intro _
          by_cases hlt : k₁ < k₂
          · have hlt2 : k₁ < tPrev.guardsBefore.size := by rw [hSz.2]; exact hlt
            exact (hOne.2.2.2.2.1 k₁ hlt2).trans (ih.2.2.2 hlt)
          · have hEq2 : k₁ = k₂ := by omega
            subst hEq2
            have hAt := hOne.2.2.2.2.2
            rw [hSz.2] at hAt
            exact hAt

private theorem buildSelectiveSymTablePrefix_guardsBefore_sub (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) :
    ∀ (k : Nat) (hk : k ≤ p.numMods) (idx : Nat) (gs : List SymBool),
      (buildSelectiveSymTablePrefix p trusted k hk).guardsBefore[idx]? = some gs →
      ∀ g ∈ gs, g ∈ (buildSelectiveSymTablePrefix p trusted k hk).guards
  | 0, _, _, _, h => by simp [buildSelectiveSymTablePrefix] at h
  | k + 1, hk, idx, gs, h => by
      let tPrev := buildSelectiveSymTablePrefix p trusted k (Nat.le_of_succ_le hk)
      have hMemSub : ∀ g ∈ tPrev.guards, g ∈ (buildSelectiveSymTableStep p (trusted ⟨k, hk⟩) ⟨k, hk⟩ tPrev).guards := by
        intro g hg
        dsimp [buildSelectiveSymTableStep]
        cases tPrev.depSymEnv ⟨k, hk⟩ with
        | none => exact hg
        | some _ => exact List.mem_append_right _ hg
      have hOne := buildSelectiveSymTableStep_sizes p (trusted ⟨k, hk⟩) ⟨k, hk⟩ tPrev
      have hSz := buildSelectiveSymTablePrefix_sizes p trusted k (Nat.le_of_succ_le hk)
      by_cases hlt : idx < k
      · have hlt' : idx < tPrev.guardsBefore.size := by rw [hSz.2]; exact hlt
        rw [buildSelectiveSymTablePrefix, hOne.2.2.2.2.1 idx hlt'] at h
        intro g hg
        exact hMemSub g (buildSelectiveSymTablePrefix_guardsBefore_sub p trusted k (Nat.le_of_succ_le hk) idx gs h g hg)
      · by_cases heq : idx = k
        · subst heq
          have hAt := hOne.2.2.2.2.2
          rw [hSz.2] at hAt
          rw [buildSelectiveSymTablePrefix, hAt] at h
          cases Option.some.inj h
          exact hMemSub
        · have hgt : (buildSelectiveSymTableStep p (trusted ⟨k, hk⟩) ⟨k, hk⟩ tPrev).guardsBefore.size ≤ idx := by
            rw [hOne.2.1, hSz.2]; omega
          rw [buildSelectiveSymTablePrefix, Array.getElem?_eq_none hgt] at h
          cases h

private theorem buildSelectiveSymTablePrefix_sound (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (bound : Nat)
    (M : SelectiveModularProjectEnv p trusted bound) :
    ∀ (k : Nat) (hk : k ≤ p.numMods), k ≤ bound →
      let tbl := buildSelectiveSymTablePrefix p trusted k hk
      ∃ env : SymValEnv,
        (∀ grd ∈ tbl.guards, StableTrue tbl.nextId env grd) ∧
        (∀ (j : Fin p.numMods) (exp : SymExport tsSymPrimSig (fun _ => Unit)),
          j.val < k →
          tbl.exports[j.val]? = some (some exp) →
          ∃ hEq : exp.1 = exportsToRTy (p.dag.impl j).surface.exports,
            SymVal.Rel tbl.nextId env (hEq ▸ exp.2) (M.modVal j))
  | 0, _, _ =>
      ⟨SymValEnv.default, (fun _ h => nomatch h), fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | k + 1, hk, hle => by
      have ih := buildSelectiveSymTablePrefix_sound p trusted bound M k (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hle)
      rcases ih with ⟨env, hGs, hExps⟩
      let tPrev := buildSelectiveSymTablePrefix p trusted k (Nat.le_of_succ_le hk)
      let cur : Fin p.numMods := ⟨k, hk⟩
      have hSz := buildSelectiveSymTablePrefix_sizes p trusted k (Nat.le_of_succ_le hk)
      dsimp [buildSelectiveSymTablePrefix, buildSelectiveSymTableStep]
      cases hDep : tPrev.depSymEnv cur with
      | none =>
        refine ⟨env, hGs, fun j exp hj hget => ?_⟩
        rw [Array.getElem?_push] at hget
        split at hget
        · cases hget
        · rename_i hNeSz
          have hjLt : j.val < k := by rw [hSz.1] at hNeSz; omega
          exact hExps j exp hjLt hget
      | some depSymEnv =>
        have hDepRel : SymEnv.Rel tPrev.nextId env depSymEnv (M.depEnv cur) :=
          depSymEnv_sound_of_bound p M.modVal tPrev env k hExps cur (Nat.le_refl k) depSymEnv hDep
        have hPredCur : ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
            (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
            resolveSymPredEnv tPrev cur modIdx? impTys = some senv →
            ∃ depEnv, M.resolvePredEnv cur modIdx? impTys = some depEnv ∧
              SymEnv.Rel tPrev.nextId env senv depEnv :=
          resolveSymPredEnv_sound_of_bound p M.modVal tPrev env k hExps cur (Nat.le_refl k)
        rcases symDenote_sound tsSymPrimSig (p.dag.impl cur).base.body depSymEnv (M.depEnv cur)
            tPrev.nextId env hDepRel with ⟨hnBody, envBody, hAgBody, hcsBody, hBodyRel⟩
        let rBody := symDenote tsSymPrimSig (p.dag.impl cur).base.body depSymEnv tPrev.nextId
        have hMaxBody : max tPrev.nextId rBody.2.2 = rBody.2.2 := Nat.max_eq_right hnBody
        have hConfCur := M.hConform cur (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle)
        rcases abstractExports_sound hPredCur hDepRel (p.dag.impl cur).contracts.exportContracts (trusted cur)
            [] (p.dag.impl cur).surface.exports rBody.1 (M.modVal cur)
            (denote (ρ := fun _ => Unit) (p.dag.impl cur).base.body (M.depEnv cur))
            rBody.2.2 envBody hnBody hAgBody hBodyRel hConfCur with
          ⟨hnAbs, envAbs, hAgAbs, hcsCut, hAbsRel⟩
        let rAbs := abstractExports tPrev cur depSymEnv
          (p.dag.impl cur).contracts.exportContracts (trusted cur) [] (p.dag.impl cur).surface.exports rBody.1 rBody.2.2
        have hMaxAbs : max rBody.2.2 rAbs.2.2 = rAbs.2.2 := Nat.max_eq_right hnAbs
        have hnFull : tPrev.nextId ≤ rAbs.2.2 := Nat.le_trans hnBody hnAbs
        have hAgFull : AgreesBelow tPrev.nextId env envAbs := hAgBody.trans (hAgAbs.mono hnBody)
        have hNextEq :
            max (max tPrev.nextId rBody.2.2)
              (abstractExports tPrev cur depSymEnv (p.dag.impl cur).contracts.exportContracts (trusted cur) []
                (p.dag.impl cur).surface.exports rBody.1 (max tPrev.nextId rBody.2.2)).2.2 =
            rAbs.2.2 := by
          rw [hMaxBody]
          exact hMaxAbs
        have hCutEq :
            abstractExports tPrev cur depSymEnv (p.dag.impl cur).contracts.exportContracts (trusted cur) []
              (p.dag.impl cur).surface.exports rBody.1 (max tPrev.nextId rBody.2.2) = rAbs := by
          rw [hMaxBody]
        refine ⟨envAbs, ?_, ?_⟩
        · intro grd hgrd
          change grd ∈ (abstractExports tPrev cur depSymEnv (p.dag.impl cur).contracts.exportContracts (trusted cur) []
            (p.dag.impl cur).surface.exports rBody.1 (max tPrev.nextId rBody.2.2)).2.1 ++
            rBody.2.1 ++ tPrev.guards at hgrd
          rw [hCutEq] at hgrd
          change StableTrue (max (max tPrev.nextId rBody.2.2)
            (abstractExports tPrev cur depSymEnv (p.dag.impl cur).contracts.exportContracts (trusted cur) []
              (p.dag.impl cur).surface.exports rBody.1 (max tPrev.nextId rBody.2.2)).2.2) envAbs grd
          rw [hNextEq]
          rcases List.mem_append.mp hgrd with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hcsCut grd h1
            · exact (hcsBody grd h2).mono hnAbs hAgAbs
          · exact (hGs grd h3).mono hnFull hAgFull
        · intro j exp hj hget
          dsimp only at hget ⊢
          change (tPrev.exports.push (some ⟨exportsToRTy (p.dag.impl cur).surface.exports,
            (abstractExports tPrev cur depSymEnv (p.dag.impl cur).contracts.exportContracts (trusted cur) []
              (p.dag.impl cur).surface.exports rBody.1 (max tPrev.nextId rBody.2.2)).1⟩))[j.val]? =
            some (some exp) at hget
          rw [hCutEq, Array.getElem?_push] at hget
          change ∃ (hEq : exp.1 = exportsToRTy (p.dag.impl j).surface.exports),
            SymVal.Rel (max (max tPrev.nextId rBody.2.2)
              (abstractExports tPrev cur depSymEnv (p.dag.impl cur).contracts.exportContracts (trusted cur) []
                (p.dag.impl cur).surface.exports rBody.1 (max tPrev.nextId rBody.2.2)).2.2)
            envAbs (hEq ▸ exp.2) (M.modVal j)
          rw [hNextEq]
          split at hget
          · rename_i hEqSz
            cases Option.some.inj hget
            have hjEq : j = cur := Fin.ext (hEqSz.trans hSz.1)
            subst hjEq
            exact ⟨rfl, hAbsRel⟩
          · rename_i hNeSz
            have hjLt : j.val < k := by rw [hSz.1] at hNeSz; omega
            rcases hExps j exp hjLt hget with ⟨hEqJ, hrJ⟩
            exact ⟨hEqJ, SymVal.Rel.mono hnFull hAgFull hrJ⟩

/-- Shared-world selective Kripke soundness invariant of `tbl` for ANY
    `SelectiveModularProjectEnv p trusted k` at the single shared world `(tbl.nextId, env)`.
    Covers EVERY module `i` with `i.val ≤ k`. -/
def SelectiveTableSoundUpTo (p : VerifiedProject)
    {trusted : (j : Fin p.numMods) → String → Bool} {k : Nat}
    (M : SelectiveModularProjectEnv p trusted k)
    (tbl : ProjectSymTable p) (env : SymValEnv) : Prop :=
  (∀ (i : Fin p.numMods), i.val ≤ k →
    ∀ grd ∈ tbl.guardsFor i, StableTrue tbl.nextId env grd) ∧
  (∀ (i : Fin p.numMods), i.val ≤ k →
    ∀ (senv : SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl i).impTys),
      tbl.depSymEnv i = some senv →
      SymEnv.Rel tbl.nextId env senv (M.depEnv i)) ∧
  (∀ (selfIdx : Fin p.numMods), selfIdx.val ≤ k →
    ∀ (modIdx? : Option Nat) (impTys : List (RTy tsPrimSig))
      (senv : SymEnv tsSymPrimSig (fun _ => Unit) impTys),
      resolveSymPredEnv tbl selfIdx modIdx? impTys = some senv →
      ∃ depEnv, M.resolvePredEnv selfIdx modIdx? impTys = some depEnv ∧
        SymEnv.Rel tbl.nextId env senv depEnv) ∧
  (∀ (i : Fin p.numMods), i.val ≤ k →
    ∀ (cobl : CallObl p.pol (p.dag.impl i).impTys)
      (calleeSym : SymEnv tsSymPrimSig (fun _ => Unit) cobl.calleeImpTys),
      resolveSymCalleeDepEnv tbl i cobl = some calleeSym →
      ∃ calleeDepEnv, M.resolveCalleeDepEnv? i cobl = some calleeDepEnv ∧
        SymEnv.Rel tbl.nextId env calleeSym calleeDepEnv)

/-- Whole-module Kripke soundness invariant (`trusted := fun _ _ => true`). -/
abbrev ModularTableSoundUpTo (p : VerifiedProject) {k : Nat} (M : ModularProjectEnv p k)
    (tbl : ProjectSymTable p) (env : SymValEnv) : Prop :=
  SelectiveTableSoundUpTo p M tbl env

/-- **Prefix Selective Symbolic-Table Soundness (`buildSelectiveSymTablePrefix_sound_general`)**:
    for ANY `trusted`, ANY `k ≤ p.numMods`, and ANY `SelectiveModularProjectEnv p trusted k`,
    there exists ONE shared valuation `env` validating the incremental prefix table
    `buildSelectiveSymTablePrefix p trusted k hk` up to `k`! -/
theorem buildSelectiveSymTablePrefix_sound_general (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (k : Nat) (hk : k ≤ p.numMods)
    (M : SelectiveModularProjectEnv p trusted k) :
    ∃ env : SymValEnv,
      SelectiveTableSoundUpTo p M (buildSelectiveSymTablePrefix p trusted k hk) env := by
  let tK := buildSelectiveSymTablePrefix p trusted k hk
  rcases buildSelectiveSymTablePrefix_sound p trusted k M k hk (Nat.le_refl k) with ⟨env, hGsK, hExpsK⟩
  have hSzK : tK.guardsBefore.size = k := (buildSelectiveSymTablePrefix_sizes p trusted k hk).2
  have hGuards : ∀ (i : Fin p.numMods), i.val ≤ k →
      ∀ grd ∈ tK.guardsFor i, StableTrue tK.nextId env grd := by
    intro i hi grd hgrd
    dsimp [ProjectSymTable.guardsFor, Array.getD] at hgrd
    by_cases hlt : i.val < k
    · have hLtSz : i.val < tK.guardsBefore.size := hSzK.symm ▸ hlt
      have hGetSome : tK.guardsBefore[i.val]? = some (tK.guardsBefore[i.val]'hLtSz) :=
        Array.getElem?_eq_getElem hLtSz
      have hgrdAt : grd ∈ tK.guardsBefore[i.val]'hLtSz := by
        simpa [hLtSz] using hgrd
      exact hGsK grd (buildSelectiveSymTablePrefix_guardsBefore_sub p trusted k hk i.val _ hGetSome grd hgrdAt)
    · have hNotLtSz : ¬ i.val < tK.guardsBefore.size := by rw [hSzK]; exact hlt
      have hgrdK : grd ∈ tK.guards := by simpa [hNotLtSz] using hgrd
      exact hGsK grd hgrdK
  exact ⟨env, hGuards,
    fun i hi => depSymEnv_sound_of_bound p M.modVal tK env k hExpsK i hi,
    fun selfIdx hSelf => resolveSymPredEnv_sound_of_bound p M.modVal tK env k hExpsK selfIdx hSelf,
    fun i hi => resolveSymCalleeDepEnv_sound_of_bound p M.modVal tK env k hExpsK i hi⟩

/-- **General Selective Symbolic-Table Soundness (`buildSelectiveSymTable_sound_general`)**:
    for ANY `trusted`, ANY `k ≤ p.numMods`, and ANY `SelectiveModularProjectEnv p trusted k`,
    there exists ONE shared valuation `env` validating `buildSelectiveSymTable p trusted` up to `k`
    at `(tbl.nextId, env)` — needing ZERO contract assumptions on untrusted exports! -/
theorem buildSelectiveSymTable_sound_general (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (k : Nat) (hk : k ≤ p.numMods)
    (M : SelectiveModularProjectEnv p trusted k) :
    ∃ env : SymValEnv, SelectiveTableSoundUpTo p M (buildSelectiveSymTable p trusted) env := by
  let tbl := buildSelectiveSymTable p trusted
  let tK := buildSelectiveSymTablePrefix p trusted k hk
  rcases buildSelectiveSymTablePrefix_sound p trusted k M k hk (Nat.le_refl k) with ⟨env, hGsK, hExpsK⟩
  have hMono := buildSelectiveSymTablePrefix_mono p trusted k hk p.numMods (Nat.le_refl p.numMods) hk
  have hIdLe : tK.nextId ≤ tbl.nextId := hMono.1
  have hExpTbl : ∀ (j : Fin p.numMods) (exp : SymExport tsSymPrimSig (fun _ => Unit)),
      j.val < k →
      tbl.exports[j.val]? = some (some exp) →
      ∃ hEq : exp.1 = exportsToRTy (p.dag.impl j).surface.exports,
        SymVal.Rel tbl.nextId env (hEq ▸ exp.2) (M.modVal j) := by
    intro j exp hj hget
    change (buildSelectiveSymTablePrefix p trusted p.numMods (Nat.le_refl p.numMods)).exports[j.val]? = some (some exp) at hget
    rw [hMono.2.1 j.val hj] at hget
    rcases hExpsK j exp hj hget with ⟨hEq, hr⟩
    exact ⟨hEq, SymVal.Rel.mono hIdLe (AgreesBelow.refl tK.nextId env) hr⟩
  have hGuards : ∀ (i : Fin p.numMods), i.val ≤ k →
      ∀ grd ∈ tbl.guardsFor i, StableTrue tbl.nextId env grd := by
    intro i hi grd hgrd
    dsimp [ProjectSymTable.guardsFor, Array.getD] at hgrd
    have hSzFull : tbl.guardsBefore.size = p.numMods :=
      (buildSelectiveSymTablePrefix_sizes p trusted p.numMods (Nat.le_refl p.numMods)).2
    have hLtSz : i.val < tbl.guardsBefore.size := hSzFull.symm ▸ i.isLt
    have hGetSome : tbl.guardsBefore[i.val]? = some (tbl.guardsBefore[i.val]'hLtSz) :=
      Array.getElem?_eq_getElem hLtSz
    have hgrdAt : grd ∈ tbl.guardsBefore[i.val]'hLtSz := by
      simpa [hLtSz] using hgrd
    by_cases hlt : i.val < k
    · have hEqBefore : tbl.guardsBefore[i.val]? = tK.guardsBefore[i.val]? := hMono.2.2.1 i.val hlt
      rw [hGetSome] at hEqBefore
      have hMemK := buildSelectiveSymTablePrefix_guardsBefore_sub p trusted k hk i.val _ hEqBefore.symm grd hgrdAt
      exact (hGsK grd hMemK).mono hIdLe (AgreesBelow.refl tK.nextId env)
    · have hEqK : i.val = k := Nat.le_antisymm hi (Nat.not_lt.mp hlt)
      have hkLt : k < p.numMods := hEqK ▸ i.isLt
      have hAtK : tbl.guardsBefore[i.val]? = some tK.guards := hEqK.symm ▸ hMono.2.2.2 hkLt
      rw [hGetSome] at hAtK
      have hListEq := Option.some.inj hAtK
      rw [hListEq] at hgrdAt
      exact (hGsK grd hgrdAt).mono hIdLe (AgreesBelow.refl tK.nextId env)
  exact ⟨env, hGuards,
    fun i hi => depSymEnv_sound_of_bound p M.modVal tbl env k hExpTbl i hi,
    fun selfIdx hSelf => resolveSymPredEnv_sound_of_bound p M.modVal tbl env k hExpTbl selfIdx hSelf,
    fun i hi => resolveSymCalleeDepEnv_sound_of_bound p M.modVal tbl env k hExpTbl i hi⟩

/-- **General Modular Symbolic-Table Soundness (`buildModularSymTable_sound_general`)**:
    for ANY `k ≤ p.numMods` and ANY contract-conforming `ModularProjectEnv p k`, there exists
    ONE shared valuation `env` validating `buildModularSymTable p` up to `k` at `(tbl.nextId, env)`. -/
theorem buildModularSymTable_sound_general (p : VerifiedProject) (k : Nat) (hk : k ≤ p.numMods)
    (M : ModularProjectEnv p k) :
    ∃ env : SymValEnv, ModularTableSoundUpTo p M (buildModularSymTable p) env :=
  buildSelectiveSymTable_sound_general p (fun _ _ => true) k hk M

/-! ## 5. Top-Level Modular Dischargers & Assume–Guarantee Soundness Theorems -/

/-- Default symbolic branch split cap for Layer 2 arithmetic & string-equality discharge. -/
def arithMaxBranches : Nat := 128

private theorem castSymEnv_rel {Γ₁ Γ₂ : List (RTy tsPrimSig)} (hEq : Γ₁ = Γ₂)
    {n : Nat} {env : SymValEnv}
    {sγ : SymEnv tsSymPrimSig (fun _ => Unit) Γ₂}
    {γ : SemEnv (fun _ => Unit) Γ₂}
    (hR : SymEnv.Rel n env sγ γ) :
    SymEnv.Rel n env (hEq.symm ▸ sγ) (hEq.symm ▸ γ) := by
  cases hEq
  exact hR

/-- Computable modular symbolic linear-arithmetic & string-equality discharger for an `ensures`
    `ModObl`, backed directly by upstream `Residual.symCheckPath` / `Residual.symCheckGuardedBool`. -/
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
                { guards := refGuard :: refCs ++ tbl.guardsFor i
                  senv   := appendSymEnv (mobl.hParamΓ.symm ▸ paramSymEnv) depSymEnv
                  nextId := nRef }
              symCheckPath tsSymPrimSig maxBranches mobl.obl.path mobl.obl.check [initBranch]

/-- Standalone computable modular `ensures` discharger (builds `buildModularSymTable p`). -/
def arithDischargeEnsures (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches) : Bool :=
  arithDischargeEnsuresWithTable p (buildModularSymTable p) i mobl maxBranches

private theorem arithDischargeEnsuresWithTable_sound_aux (p : VerifiedProject)
    {trusted : (j : Fin p.numMods) → String → Bool} {k : Nat}
    (M : SelectiveModularProjectEnv p trusted k)
    (tbl : ProjectSymTable p) {env0 : SymValEnv} (hTbl : SelectiveTableSoundUpTo p M tbl env0)
    (i : Fin p.numMods) (hi : i.val ≤ k)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeEnsuresWithTable p tbl i mobl maxBranches = true) :
    mobl.holdsAt (M.resolvePredEnv i) (M.depEnv i) := by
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
        cases hVal : mobl.paramRefs.allValidAt (M.resolvePredEnv i) γ with
        | false => trivial
        | true =>
          simp only [↓reduceIte]
          cases hp : evalPath (ρ := fun _ => Unit) mobl.obl.path
              (appendEnv (mobl.hParamΓ.symm ▸ γ) (M.depEnv i)) with
          | none => trivial
          | some δ =>
            rcases hF.2 γ env0 with ⟨env1, hAg1, hParamRel⟩
            rcases symValidParams_sound (hTbl.2.2.1 i hi) mobl.paramRefs paramSymEnv γ nParam env1
              hF.1 hAg1 hParamRel hVal hRef with ⟨hnRef, env2, hAg2, hGuardStab, hRefCsStab⟩
            have hTblLe : tbl.nextId ≤ nRef := Nat.le_trans hF.1 hnRef
            have hTblAg : AgreesBelow tbl.nextId env0 env2 := hAg1.trans (hAg2.mono hF.1)
            have hGs : ∀ g ∈ refGuard :: refCs ++ tbl.guardsFor i, StableTrue nRef env2 g := fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact hGuardStab
              · rcases List.mem_append.mp hg' with h1 | h2
                · exact hRefCsStab g h1
                · exact (hTbl.1 i hi g h2).mono hTblLe hTblAg
            have hParamRel2 : SymEnv.Rel nRef env2 paramSymEnv γ :=
              SymEnv.Rel.mono hnRef hAg2 hParamRel
            have hDepRel2 : SymEnv.Rel nRef env2 depSymEnv (M.depEnv i) :=
              SymEnv.Rel.mono hTblLe hTblAg (hTbl.2.1 i hi depSymEnv hDep)
            exact symCheckPath_sound tsSymPrimSig mobl.obl.path mobl.obl.check _ h
              (appendEnv (mobl.hParamΓ.symm ▸ γ) (M.depEnv i)) δ env2 hp
              ⟨_, List.mem_cons_self .., hGs,
                appendSymEnv_rel (castSymEnv_rel mobl.hParamΓ hParamRel2) hDepRel2⟩

/-- **General Selective Assume–Guarantee Soundness (`arithDischargeEnsures_selective_general`)**:
    when `arithDischargeEnsuresWithTable p (buildSelectiveSymTable p trusted) i mobl = true`,
    `mobl` holds under **ANY** `SelectiveModularProjectEnv p trusted i.val` — needing ZERO contract
    assumption on any untrusted (`trusted j name = false`) export! -/
theorem arithDischargeEnsures_selective_general (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (i : Fin p.numMods)
    (M : SelectiveModularProjectEnv p trusted i.val)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeEnsuresWithTable p (buildSelectiveSymTable p trusted) i mobl maxBranches = true) :
    mobl.holdsAt (M.resolvePredEnv i) (M.depEnv i) :=
  let ⟨_, hTbl⟩ := buildSelectiveSymTable_sound_general p trusted i.val (Nat.le_of_lt i.isLt) M
  arithDischargeEnsuresWithTable_sound_aux p M (buildSelectiveSymTable p trusted) hTbl i (Nat.le_refl i.val) mobl maxBranches h

/-- Selective Assume–Guarantee soundness specialized to concrete `p.eval` under
    `SelectiveUpstreamContractsHold p trusted i.val`. -/
theorem arithDischargeEnsures_selective_sound (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hUp : SelectiveUpstreamContractsHold p trusted i.val)
    (h : arithDischargeEnsuresWithTable p (buildSelectiveSymTable p trusted) i mobl maxBranches = true) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) := by
  have hGen := arithDischargeEnsures_selective_general p trusted i
    (SelectiveModularProjectEnv.ofReal p trusted i.val hUp) mobl maxBranches h
  simpa [SelectiveModularProjectEnv.ofReal, SelectiveModularProjectEnv.depEnv,
    SelectiveModularProjectEnv.resolvePredEnv, depEnvOf_eval, resolvePredEnvOf_eval] using hGen

/-- Prefix selective Assume–Guarantee soundness specialized to concrete `p.eval` under
    `SelectiveUpstreamContractsHold p trusted i.val` using the incremental prefix table
    `buildSelectiveSymTablePrefix p trusted i.val (Nat.le_of_lt i.isLt)`. -/
theorem arithDischargeEnsuresPrefix_selective_sound (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hUp : SelectiveUpstreamContractsHold p trusted i.val)
    (h : arithDischargeEnsuresWithTable p
      (buildSelectiveSymTablePrefix p trusted i.val (Nat.le_of_lt i.isLt)) i mobl maxBranches = true) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) := by
  let M := SelectiveModularProjectEnv.ofReal p trusted i.val hUp
  let ⟨_, hTbl⟩ := buildSelectiveSymTablePrefix_sound_general p trusted i.val (Nat.le_of_lt i.isLt) M
  have hGen := arithDischargeEnsuresWithTable_sound_aux p M
    (buildSelectiveSymTablePrefix p trusted i.val (Nat.le_of_lt i.isLt)) hTbl i (Nat.le_refl i.val) mobl maxBranches h
  simpa [M, SelectiveModularProjectEnv.ofReal, SelectiveModularProjectEnv.depEnv,
    SelectiveModularProjectEnv.resolvePredEnv, depEnvOf_eval, resolvePredEnvOf_eval] using hGen

/-- **General Modular Assume–Guarantee Soundness (`arithDischargeEnsures_modular_general`)**:
    when `arithDischargeEnsuresWithTable p (buildModularSymTable p) i mobl = true`, `mobl` holds
    under **ANY** contract-conforming `ModularProjectEnv p i.val` — proving mathematically at `[P]`
    that NO contract-respecting upstream callee mutation can ever falsify `mobl`! -/
theorem arithDischargeEnsures_modular_general (p : VerifiedProject) (i : Fin p.numMods)
    (M : ModularProjectEnv p i.val)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeEnsuresWithTable p (buildModularSymTable p) i mobl maxBranches = true) :
    mobl.holdsAt (M.resolvePredEnv i) (M.depEnv i) :=
  arithDischargeEnsures_selective_general p (fun _ _ => true) i M mobl maxBranches h

/-- Modular Assume–Guarantee soundness specialized to concrete `p.eval` under `UpstreamContractsHold p i.val`. -/
theorem arithDischargeEnsuresWithTable_modular_sound (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hUp : UpstreamContractsHold p i.val)
    (h : arithDischargeEnsuresWithTable p (buildModularSymTable p) i mobl maxBranches = true) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) :=
  arithDischargeEnsures_selective_sound p (fun _ _ => true) i mobl maxBranches
    (selectiveUpstreamContractsHold_of_all hUp) h

/-- Standalone modular Assume–Guarantee soundness theorem for `arithDischargeEnsures`. -/
theorem arithDischargeEnsures_modular_sound (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hUp : UpstreamContractsHold p i.val)
    (h : arithDischargeEnsures p i mobl maxBranches = true) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) :=
  arithDischargeEnsuresWithTable_modular_sound p i mobl maxBranches hUp h

/-- Vacuity-guarded certified modular `ensures` discharger: returns `.proved` ONLY when BOTH
    modular symbolic discharge succeeds AND `reachWitness? = some γ₀` evaluates to `some true`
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
  arithCertifyEnsuresWithTable p (buildModularSymTable p) i mobl reachWitness? maxBranches

theorem arithCertifyEnsuresWithTable_selective_proved (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (reachWitness? : Option (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)))
    (maxBranches : Nat := arithMaxBranches)
    (hUp : SelectiveUpstreamContractsHold p trusted i.val)
    (h : arithCertifyEnsuresWithTable p (buildSelectiveSymTable p trusted) i mobl reachWitness? maxBranches = .proved) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) ∧
    ∃ γ₀, mobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) γ₀ = some true := by
  dsimp [arithCertifyEnsuresWithTable] at h
  cases hd : arithDischargeEnsuresWithTable p (buildSelectiveSymTable p trusted) i mobl maxBranches with
  | false => simp [hd] at h
  | true =>
    simp only [hd, ↓reduceIte] at h
    cases reachWitness? with
    | none => cases h
    | some γ₀ =>
      dsimp only at h
      split at h
      · rename_i hw
        exact ⟨arithDischargeEnsures_selective_sound p trusted i mobl maxBranches hUp hd, γ₀, eq_of_beq hw⟩
      · cases h

theorem arithCertifyEnsuresWithTable_modular_proved (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (reachWitness? : Option (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)))
    (maxBranches : Nat := arithMaxBranches)
    (hUp : UpstreamContractsHold p i.val)
    (h : arithCertifyEnsuresWithTable p (buildModularSymTable p) i mobl reachWitness? maxBranches = .proved) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) ∧
    ∃ γ₀, mobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) γ₀ = some true :=
  arithCertifyEnsuresWithTable_selective_proved p (fun _ _ => true) i mobl reachWitness? maxBranches
    (selectiveUpstreamContractsHold_of_all hUp) h

/-- Machine-checked modular non-vacuous certification theorem for `arithCertifyEnsures`. -/
theorem arithCertifyEnsures_modular_proved (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (reachWitness? : Option (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)))
    (maxBranches : Nat := arithMaxBranches)
    (hUp : UpstreamContractsHold p i.val)
    (h : arithCertifyEnsures p i mobl reachWitness? maxBranches = .proved) :
    mobl.holdsAt (p.resolvePredEnv i) (p.evalDepEnv i) ∧
    ∃ γ₀, mobl.evalAt (p.resolvePredEnv i) (p.evalDepEnv i) γ₀ = some true :=
  arithCertifyEnsuresWithTable_modular_proved p i mobl reachWitness? maxBranches hUp h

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

/-- Computable modular symbolic linear-arithmetic & string-equality discharger for unified `CallObl`
    (`callRequires` and `refinement`, both same-module and cross-module), backed directly by
    upstream `Residual.symCheckGuardedBool`. Unreachable call sites discharge to `true` (`[P]`). -/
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
                { guards := refGuard :: refCs ++ tbl.guardsFor i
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
                    symCheckGuardedBool (csReq ++ csArgs ++ br.guards) sReq maxBranches
  | _, _ => false

/-- Standalone computable modular `CallObl` discharger (builds `buildModularSymTable p`). -/
def arithDischargeCall (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches) : Bool :=
  arithDischargeCallWithTable p (buildModularSymTable p) i cobl maxBranches

private theorem arithDischargeCallWithTable_sound_aux (p : VerifiedProject)
    {trusted : (j : Fin p.numMods) → String → Bool} {k : Nat}
    (M : SelectiveModularProjectEnv p trusted k)
    (tbl : ProjectSymTable p) {env0 : SymValEnv} (hTbl : SelectiveTableSoundUpTo p M tbl env0)
    (i : Fin p.numMods) (hi : i.val ≤ k)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeCallWithTable p tbl i cobl maxBranches = true) :
    M.callOblHolds i cobl := by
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
              [{ guards := refGuard :: (refCs ++ tbl.guardsFor i)
                 senv   := appendSymEnv (appendSymEnv paramSymEnv callerDepSym) calleeDepSym
                 nextId := nRef }] with
          | none => simp [hEv] at h
          | some bs =>
            simp only [hEv] at h
            rcases hTbl.2.2.2 i hi cobl calleeDepSym hCallee with ⟨calleeDepEnv, hResCallee, hCalleeRel⟩
            refine ⟨calleeDepEnv, hResCallee, fun paramEnv δ hValid hp => ?_⟩
            have hF := symFreshEnv_sound tsSymPrimSig (fun _ => Unit)
              (cobl.paramTys.map DataTy.toRTy) tbl.nextId paramSymEnv nParam hFresh
            rcases hF.2 paramEnv env0 with ⟨env1, hAg1, hParamRel⟩
            rcases symValidParams_sound (hTbl.2.2.1 i hi) cobl.paramRefs paramSymEnv paramEnv nParam env1
              hF.1 hAg1 hParamRel hValid hRef with ⟨hnRef, env2, hAg2, hGuardStab, hRefCsStab⟩
            have hTblLe : tbl.nextId ≤ nRef := Nat.le_trans hF.1 hnRef
            have hTblAg : AgreesBelow tbl.nextId env0 env2 := hAg1.trans (hAg2.mono hF.1)
            have hGs : ∀ g ∈ refGuard :: refCs ++ tbl.guardsFor i, StableTrue nRef env2 g := fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hg'
              · exact hGuardStab
              · rcases List.mem_append.mp hg' with h1 | h2
                · exact hRefCsStab g h1
                · exact (hTbl.1 i hi g h2).mono hTblLe hTblAg
            have hInitRel :
                SymEnv.Rel nRef env2
                  (appendSymEnv (appendSymEnv paramSymEnv callerDepSym) calleeDepSym)
                  (appendEnv (appendEnv paramEnv (M.depEnv i)) calleeDepEnv) :=
              appendSymEnv_rel
                (appendSymEnv_rel
                  (SymEnv.Rel.mono hnRef hAg2 hParamRel)
                  (SymEnv.Rel.mono hTblLe hTblAg (hTbl.2.1 i hi callerDepSym hCaller)))
                (SymEnv.Rel.mono hTblLe hTblAg hCalleeRel)
            have hpW : evalPath (ρ := fun _ => Unit) (weakenPathRight cobl.calleeImpTys cobl.path)
                (appendEnv (appendEnv paramEnv (M.depEnv i)) calleeDepEnv) =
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
            have hEvReq := symCheckGuardedBool_sound _ _ maxBranches hCheck env5 hAllGs
            exact (hReqRel env5 (AgreesBelow.refl _ env5)).symm.trans hEvReq

/-- **General Selective Assume–Guarantee `CallObl` Soundness (`arithDischargeCall_selective_general`)**:
    when `arithDischargeCallWithTable p (buildSelectiveSymTable p trusted) i cobl = true`, `cobl`
    holds under **ANY** `SelectiveModularProjectEnv p trusted i.val` — needing ZERO contract
    assumption on any untrusted export! -/
theorem arithDischargeCall_selective_general (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (i : Fin p.numMods)
    (M : SelectiveModularProjectEnv p trusted i.val)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeCallWithTable p (buildSelectiveSymTable p trusted) i cobl maxBranches = true) :
    M.callOblHolds i cobl :=
  let ⟨_, hTbl⟩ := buildSelectiveSymTable_sound_general p trusted i.val (Nat.le_of_lt i.isLt) M
  arithDischargeCallWithTable_sound_aux p M (buildSelectiveSymTable p trusted) hTbl i (Nat.le_refl i.val) cobl maxBranches h

/-- Selective Assume–Guarantee `CallObl` soundness specialized to concrete `p.eval` under
    `SelectiveUpstreamContractsHold p trusted i.val`. -/
theorem arithDischargeCall_selective_sound (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hUp : SelectiveUpstreamContractsHold p trusted i.val)
    (h : arithDischargeCallWithTable p (buildSelectiveSymTable p trusted) i cobl maxBranches = true) :
    p.callOblHolds i cobl := by
  have hGen := arithDischargeCall_selective_general p trusted i
    (SelectiveModularProjectEnv.ofReal p trusted i.val hUp) cobl maxBranches h
  simpa [SelectiveModularProjectEnv.callOblHolds, SelectiveModularProjectEnv.ofReal,
    SelectiveModularProjectEnv.depEnv, SelectiveModularProjectEnv.resolvePredEnv,
    SelectiveModularProjectEnv.resolveCalleeDepEnv?, VerifiedProject.callOblHolds,
    depEnvOf_eval, resolvePredEnvOf_eval, resolveCalleeDepEnvOf_eval] using hGen

/-- Prefix selective Assume–Guarantee `CallObl` soundness specialized to concrete `p.eval` under
    `SelectiveUpstreamContractsHold p trusted i.val` using the incremental prefix table
    `buildSelectiveSymTablePrefix p trusted i.val (Nat.le_of_lt i.isLt)`. -/
theorem arithDischargeCallPrefix_selective_sound (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hUp : SelectiveUpstreamContractsHold p trusted i.val)
    (h : arithDischargeCallWithTable p
      (buildSelectiveSymTablePrefix p trusted i.val (Nat.le_of_lt i.isLt)) i cobl maxBranches = true) :
    p.callOblHolds i cobl := by
  let M := SelectiveModularProjectEnv.ofReal p trusted i.val hUp
  let ⟨_, hTbl⟩ := buildSelectiveSymTablePrefix_sound_general p trusted i.val (Nat.le_of_lt i.isLt) M
  have hGen := arithDischargeCallWithTable_sound_aux p M
    (buildSelectiveSymTablePrefix p trusted i.val (Nat.le_of_lt i.isLt)) hTbl i (Nat.le_refl i.val) cobl maxBranches h
  simpa [M, SelectiveModularProjectEnv.callOblHolds, SelectiveModularProjectEnv.ofReal,
    SelectiveModularProjectEnv.depEnv, SelectiveModularProjectEnv.resolvePredEnv,
    SelectiveModularProjectEnv.resolveCalleeDepEnv?, VerifiedProject.callOblHolds,
    depEnvOf_eval, resolvePredEnvOf_eval, resolveCalleeDepEnvOf_eval] using hGen

/-- **General Modular Assume–Guarantee `CallObl` Soundness (`arithDischargeCall_modular_general`)**:
    when `arithDischargeCallWithTable p (buildModularSymTable p) i cobl = true`, `cobl` holds
    under **ANY** contract-conforming `ModularProjectEnv p i.val`! -/
theorem arithDischargeCall_modular_general (p : VerifiedProject) (i : Fin p.numMods)
    (M : ModularProjectEnv p i.val)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (h : arithDischargeCallWithTable p (buildModularSymTable p) i cobl maxBranches = true) :
    M.callOblHolds i cobl :=
  arithDischargeCall_selective_general p (fun _ _ => true) i M cobl maxBranches h

theorem arithDischargeCallWithTable_modular_sound (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hUp : UpstreamContractsHold p i.val)
    (h : arithDischargeCallWithTable p (buildModularSymTable p) i cobl maxBranches = true) :
    p.callOblHolds i cobl :=
  arithDischargeCall_selective_sound p (fun _ _ => true) i cobl maxBranches
    (selectiveUpstreamContractsHold_of_all hUp) h

/-- Standalone modular Assume–Guarantee soundness theorem for `arithDischargeCall`. -/
theorem arithDischargeCall_modular_sound (p : VerifiedProject) (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hUp : UpstreamContractsHold p i.val)
    (h : arithDischargeCall p i cobl maxBranches = true) :
    p.callOblHolds i cobl :=
  arithDischargeCallWithTable_modular_sound p i cobl maxBranches hUp h

private theorem arithSelective_aux (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool)
    (maxBranches : Nat) :
    ∀ (n : Nat), n ≤ p.numMods →
      (∀ (k : Fin p.numMods), k.val < n →
        ∀ mobl ∈ (p.dag.impl k).contracts.localObls,
          trusted k mobl.fnName = true →
          dischargeEnsures p k mobl = .proved ∨
          arithDischargeEnsuresWithTable p (buildSelectiveSymTable p trusted) k mobl maxBranches = true) →
      SelectiveUpstreamContractsHold p trusted n
  | 0, _, _ => fun _ hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, hn, hAll => by
      have hPrev : SelectiveUpstreamContractsHold p trusted n :=
        arithSelective_aux p trusted maxBranches n (Nat.le_of_succ_le hn)
          (fun k hk => hAll k (Nat.lt_succ_of_lt hk))
      intro j hj
      by_cases hlt : j.val < n
      · exact hPrev j hlt
      · have hjEq : j.val = n := by omega
        have hUpJ : SelectiveUpstreamContractsHold p trusted j.val := hjEq ▸ hPrev
        apply verifiedProject_selective_contracts_of_localObls p j (trusted j)
        intro mobl hm hTrust
        rcases hAll j hj mobl hm hTrust with hDis | hArith
        · exact dischargeEnsures_proved p j mobl hDis
        · exact arithDischargeEnsures_selective_sound p trusted j mobl maxBranches hUpJ hArith

/-- **Machine-Checked Per-Claim Selective Frame Theorem (`arithSelective_contracts_hold`)**:
    for ANY export selector `trusted : (j : Fin p.numMods) → String → Bool`, whenever every local
    `ensures` obligation belonging to a trusted export (`trusted k mobl.fnName = true`) is
    discharged by either `dischargeEnsures` OR `arithDischargeEnsuresWithTable p (buildSelectiveSymTable p trusted)`,
    EVERY trusted export contract `(name, ec)` with `trusted k name = true` holds **UNCONDITIONALLY**
    on the real `p.eval` — completely independent of any untrusted (`[T]`, `[E]`, or even refuted)
    sibling or upstream contracts, with ZERO trust in the Frontend's `fnDeps`! -/
theorem arithSelective_contracts_hold (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool)
    (maxBranches : Nat := arithMaxBranches)
    (hAll : ∀ (k : Fin p.numMods), ∀ mobl ∈ (p.dag.impl k).contracts.localObls,
      trusted k mobl.fnName = true →
      dischargeEnsures p k mobl = .proved ∨
      arithDischargeEnsuresWithTable p (buildSelectiveSymTable p trusted) k mobl maxBranches = true) :
    ∀ (k : Fin p.numMods),
      (p.dag.impl k).contracts.selectiveExportContractsHold (trusted k)
        (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k) :=
  fun k => arithSelective_aux p trusted maxBranches p.numMods (Nat.le_refl p.numMods)
    (fun m _ => hAll m) k k.isLt

/-- **Machine-Checked Per-Claim Selective Call-Site Frame Theorem (`arithSelective_call_sound`)**:
    whenever all strictly upstream trusted `ensures` obligations (`k.val < i.val`, `trusted k mobl.fnName = true`)
    are discharged under `buildSelectiveSymTable p trusted`, and a `CallObl` in module `i` is discharged
    by either `dischargeCall` OR `arithDischargeCallWithTable p (buildSelectiveSymTable p trusted)`,
    `p.callOblHolds i cobl` holds **UNCONDITIONALLY** on the real `p.eval`! -/
theorem arithSelective_call_sound (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool)
    (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hTrusted : ∀ (k : Fin p.numMods), k.val < i.val →
      ∀ mobl ∈ (p.dag.impl k).contracts.localObls,
        trusted k mobl.fnName = true →
        dischargeEnsures p k mobl = .proved ∨
        arithDischargeEnsuresWithTable p (buildSelectiveSymTable p trusted) k mobl maxBranches = true)
    (hCall : dischargeCall p i cobl = .proved ∨
      arithDischargeCallWithTable p (buildSelectiveSymTable p trusted) i cobl maxBranches = true) :
    p.callOblHolds i cobl := by
  rcases hCall with hDis | hArith
  · exact dischargeCall_proved p i cobl hDis
  · have hUp : SelectiveUpstreamContractsHold p trusted i.val :=
      arithSelective_aux p trusted maxBranches i.val (Nat.le_of_lt i.isLt) hTrusted
    exact arithDischargeCall_selective_sound p trusted i cobl maxBranches hUp hArith

private theorem arithSelectivePrefix_aux (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool)
    (maxBranches : Nat) :
    ∀ (n : Nat), n ≤ p.numMods →
      (∀ (k : Fin p.numMods), k.val < n →
        ∀ mobl ∈ (p.dag.impl k).contracts.localObls,
          trusted k mobl.fnName = true →
          dischargeEnsures p k mobl = .proved ∨
          arithDischargeEnsuresWithTable p
            (buildSelectiveSymTablePrefix p trusted k.val (Nat.le_of_lt k.isLt)) k mobl maxBranches = true) →
      SelectiveUpstreamContractsHold p trusted n
  | 0, _, _ => fun _ hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, hn, hAll => by
      have hPrev : SelectiveUpstreamContractsHold p trusted n :=
        arithSelectivePrefix_aux p trusted maxBranches n (Nat.le_of_succ_le hn)
          (fun k hk => hAll k (Nat.lt_succ_of_lt hk))
      intro j hj
      by_cases hlt : j.val < n
      · exact hPrev j hlt
      · have hjEq : j.val = n := by omega
        have hUpJ : SelectiveUpstreamContractsHold p trusted j.val := hjEq ▸ hPrev
        apply verifiedProject_selective_contracts_of_localObls p j (trusted j)
        intro mobl hm hTrust
        rcases hAll j hj mobl hm hTrust with hDis | hArith
        · exact dischargeEnsures_proved p j mobl hDis
        · exact arithDischargeEnsuresPrefix_selective_sound p trusted j mobl maxBranches hUpJ hArith

/-- Incremental-prefix per-claim selective frame theorem directly matching the O(n) single-pass
    topological loop executed by `Cli.Pbt.verifyProjectContracts`. -/
theorem arithSelectivePrefix_contracts_hold (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool)
    (maxBranches : Nat := arithMaxBranches)
    (hAll : ∀ (k : Fin p.numMods), ∀ mobl ∈ (p.dag.impl k).contracts.localObls,
      trusted k mobl.fnName = true →
      dischargeEnsures p k mobl = .proved ∨
      arithDischargeEnsuresWithTable p
        (buildSelectiveSymTablePrefix p trusted k.val (Nat.le_of_lt k.isLt)) k mobl maxBranches = true) :
    ∀ (k : Fin p.numMods),
      (p.dag.impl k).contracts.selectiveExportContractsHold (trusted k)
        (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k) :=
  fun k => arithSelectivePrefix_aux p trusted maxBranches p.numMods (Nat.le_refl p.numMods)
    (fun m _ => hAll m) k k.isLt

/-- Incremental-prefix selective call-site frame theorem directly matching `Cli.Pbt.verifyProjectContracts`. -/
theorem arithSelectivePrefix_call_sound (p : VerifiedProject)
    (trusted : (j : Fin p.numMods) → String → Bool)
    (i : Fin p.numMods)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (maxBranches : Nat := arithMaxBranches)
    (hTrusted : ∀ (k : Fin p.numMods), k.val < i.val →
      ∀ mobl ∈ (p.dag.impl k).contracts.localObls,
        trusted k mobl.fnName = true →
        dischargeEnsures p k mobl = .proved ∨
        arithDischargeEnsuresWithTable p
          (buildSelectiveSymTablePrefix p trusted k.val (Nat.le_of_lt k.isLt)) k mobl maxBranches = true)
    (hCall : dischargeCall p i cobl = .proved ∨
      arithDischargeCallWithTable p
        (buildSelectiveSymTablePrefix p trusted i.val (Nat.le_of_lt i.isLt)) i cobl maxBranches = true) :
    p.callOblHolds i cobl := by
  rcases hCall with hDis | hArith
  · exact dischargeCall_proved p i cobl hDis
  · have hUp : SelectiveUpstreamContractsHold p trusted i.val :=
      arithSelectivePrefix_aux p trusted maxBranches i.val (Nat.le_of_lt i.isLt) hTrusted
    exact arithDischargeCallPrefix_selective_sound p trusted i cobl maxBranches hUp hArith

/-- **Unconditional Whole-Project Modular DAG Composition (`arithAllTransitive_contracts_hold`)**:
    by strong induction across topological order `0 .. p.numMods - 1`, whenever every local
    `ensures` obligation across the project is discharged by either `dischargeEnsures` (exact
    finite-domain / syntactic) OR `arithDischargeEnsuresWithTable p (buildModularSymTable p)`
    (Symbolic Contract Cut), EVERY module's export contracts hold **unconditionally** at `[P]`! -/
theorem arithAllTransitive_contracts_hold (p : VerifiedProject)
    (maxBranches : Nat := arithMaxBranches)
    (hAll : ∀ (k : Fin p.numMods), ∀ mobl ∈ (p.dag.impl k).contracts.localObls,
      dischargeEnsures p k mobl = .proved ∨
      arithDischargeEnsuresWithTable p (buildModularSymTable p) k mobl maxBranches = true) :
    ∀ (k : Fin p.numMods),
      (p.dag.impl k).contracts.allExportContractsHold
        (p.resolvePredEnv k) (p.evalDepEnv k) (p.eval k) :=
  fun k name sig ec hMem f hProj =>
    arithSelective_contracts_hold p (fun _ _ => true) maxBranches
      (fun m mobl hm _ => hAll m mobl hm) k name sig ec rfl hMem f hProj

end SoundTs
