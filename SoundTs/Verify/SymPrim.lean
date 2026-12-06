import Toolkit.SymExec
import SoundTs.Model.Cert

/-!
  SoundTs/Verify/SymPrim.lean
  ============================
  Layer 2 symbolic primitive signature & structural refinement symbolic encoder over `LinkedProject`
  (imports ONLY `Toolkit.SymExec` and `SoundTs.Model.Cert` — ZERO `Frontend`, `Ts`, `Cli`,
  `Lean`, or `Std`):

  1. `tsSymPrimSig : SymPrimSig tsPrimSig` with Kripke `AgreesBelow` soundness laws.
  2. Canonical prefix `ProjectSymTable p := SymDAGTable tsSymPrimSig (fun _ => Unit) p.numMods`
     and topologically-guarded `resolveSymPredEnv` / `resolveSymCalleeDepEnv`.
  3. Structural `RefParams` / `RefOf` / `RefBaseTy` / `RefFields` / `RefVariants` symbolic
     assumption encoder factored via Kripke conjunction `symAndThen`.
  4. **Selective Symbolic Contract Cut** (`cutSymFn`, `abstractExports`, `buildSelectiveSymTableStep`,
     `buildSelectiveSymTablePrefix`) cutting ONLY certified `[P]` upstream exports.
  (Composed into `Verify/Frame.lean`'s `runFrameProject`, `frameTool`, and `verifiedPipelineTool`.)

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

/-- Prefix modular symbolic evaluation table for `p`, reusing upstream `Residual.SymDAGTable`
    directly: when verifying module `i`, the prefix table built from modules `0 .. i - 1` holds
    strictly upstream exports and guards (`tbl.guards`). -/
abbrev ProjectSymTable (p : LinkedProject) :=
  SymDAGTable tsSymPrimSig (fun _ => Unit) p.numMods

def buildDepSymEnvFromExports {n : Nat}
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
def ProjectSymTable.depSymEnv {p : LinkedProject} (tbl : ProjectSymTable p) (k : Fin p.numMods) :
    Option (SymEnv tsSymPrimSig (fun _ => Unit) (p.dag.impl k).impTys) :=
  buildDepSymEnvFromExports tbl.exports (p.dag.deps k) (p.dag.impl k).impTys

/-- Topologically-guarded symbolic analogue of `LinkedProject.resolvePredEnv`:
    for `some k`, requires `k < selfIdx.val` so module `selfIdx` strictly reads ONLY strictly
    earlier entries `j.val < selfIdx.val` of `tbl.exports`. -/
def resolveSymPredEnv {p : LinkedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods)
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

/-- Topologically-guarded symbolic analogue of `LinkedProject.resolveCalleeDepEnv?`:
    for `some k`, requires `k < i.val` so module `i` strictly reads ONLY strictly earlier
    entries `j.val < i.val` of `tbl.exports`. -/
def resolveSymCalleeDepEnv {p : LinkedProject} (tbl : ProjectSymTable p) (i : Fin p.numMods)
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
def symValidPredRef {p : LinkedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods)
    {carrier : RTy tsPrimSig} (pr : PredRef p.pol carrier)
    (sv : SymVal tsSymPrimSig (fun _ => Unit) carrier) (n : Nat) :
    Option (SymBool × List SymBool × Nat) :=
  (resolveSymPredEnv tbl selfIdx pr.predModIdx? pr.predImpTys).map fun depSymEnv =>
    symDenote tsSymPrimSig pr.predTerm (sv, depSymEnv) n

private theorem symValidPredRef_sound {p : LinkedProject} {tbl : ProjectSymTable p}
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

/-- Kripke-sound monadic conjunction of two symbolic Boolean constraint builders. -/
private def symAndThen
    (m1 : Option (SymBool × List SymBool × Nat))
    (m2 : Nat → Option (SymBool × List SymBool × Nat)) :
    Option (SymBool × List SymBool × Nat) :=
  m1.bind fun (g1, cs1, n1) =>
    (m2 n1).map fun (g2, cs2, n2) =>
      (SymBool.mkAnd g1 g2, cs1 ++ cs2, n2)

private theorem symAndThen_sound
    {n : Nat} {env : SymValEnv} {b1 b2 : Bool}
    {m1 : Option (SymBool × List SymBool × Nat)}
    {m2 : Nat → Option (SymBool × List SymBool × Nat)}
    {g : SymBool} {cs : List SymBool} {n' : Nat}
    (h1 : ∀ g1 cs1 n1, m1 = some (g1, cs1, n1) →
      n ≤ n1 ∧ ∃ env1, AgreesBelow n env env1 ∧
        (∀ c ∈ cs1, StableTrue n1 env1 c) ∧
        (∀ e'', AgreesBelow n1 env1 e'' → g1.eval e'' = b1))
    (h2 : ∀ n1 env1, n ≤ n1 → AgreesBelow n env env1 →
      ∀ g2 cs2 n2, m2 n1 = some (g2, cs2, n2) →
        n1 ≤ n2 ∧ ∃ env2, AgreesBelow n1 env1 env2 ∧
          (∀ c ∈ cs2, StableTrue n2 env2 c) ∧
          (∀ e'', AgreesBelow n2 env2 e'' → g2.eval e'' = b2))
    (hEnc : symAndThen m1 m2 = some (g, cs, n')) :
    n ≤ n' ∧ ∃ env', AgreesBelow n env env' ∧
      (∀ c ∈ cs, StableTrue n' env' c) ∧
      (∀ e'', AgreesBelow n' env' e'' → g.eval e'' = (b1 && b2)) := by
  dsimp [symAndThen] at hEnc
  cases hm1 : m1 with
  | none => simp [hm1] at hEnc
  | some r1 =>
    rcases r1 with ⟨g1, cs1, n1⟩
    simp only [hm1, Option.bind_some] at hEnc
    cases hm2 : m2 n1 with
    | none => simp [hm2] at hEnc
    | some r2 =>
      rcases r2 with ⟨g2, cs2, n2⟩
      simp only [hm2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnc
      rcases hEnc with ⟨rfl, rfl, rfl⟩
      rcases h1 g1 cs1 n1 hm1 with ⟨hn1, env1, hAg1, hcs1, hg1⟩
      rcases h2 n1 env1 hn1 hAg1 g2 cs2 n2 hm2 with ⟨hn2, env2, hAg2, hcs2, hg2⟩
      refine ⟨Nat.le_trans hn1 hn2, env2, hAg1.trans (hAg2.mono hn1), ?_, fun e'' hA => ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc1 | hc2
        · exact (hcs1 c hc1).mono hn2 hAg2
        · exact hcs2 c hc2
      · simp only [SymBool.eval_mkAnd]
        rw [hg1 e'' (hAg2.trans (hA.mono hn2)), hg2 e'' hA]

/-- Symbolic conjunction of a list of owner-pinned `PredRef`s. -/
def symValidPredRefs {p : LinkedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods)
    {carrier : RTy tsPrimSig} :
    List (PredRef p.pol carrier) → SymVal tsSymPrimSig (fun _ => Unit) carrier → Nat →
    Option (SymBool × List SymBool × Nat)
  | [], _, n => some (.const true, [], n)
  | pr :: rest, sv, n =>
      symAndThen (symValidPredRef tbl selfIdx pr sv n) (symValidPredRefs tbl selfIdx rest sv)

private theorem symValidPredRefs_sound {p : LinkedProject} {tbl : ProjectSymTable p}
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
  | pr :: rest, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc =>
      symAndThen_sound
        (fun _ _ _ h1 => symValidPredRef_sound hPred pr sv v n env hle hAg0 hsv h1)
        (fun n1 env1 hn1 hAg1 _ _ _ h2 => symValidPredRefs_sound hPred rest sv v n1 env1
          (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle)) (SymVal.Rel.mono hn1 hAg1 hsv) h2)
        hEnc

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
def symValidOptWith {p : LinkedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
    ∀ (opt : Bool) {b : BaseTy},
      (SymVal tsSymPrimSig (fun _ => Unit) b.toRTy → Nat → Option (SymBool × List SymBool × Nat)) →
      List (PredRef p.pol (optRTy opt b.toRTy)) →
      SymVal tsSymPrimSig (fun _ => Unit) (optRTy opt b.toRTy) → Nat →
      Option (SymBool × List SymBool × Nat)
  | false, _, checkBase, optRefs, sv, n =>
      symAndThen (checkBase sv n) (symValidPredRefs tbl selfIdx optRefs sv)
  | true, b, checkBase, optRefs, sv, n =>
      symAndThen
        (symValidSum (a := b.toRTy) (b := .bool) checkBase (fun _ k => some (.const true, [], k)) sv n)
        (symValidPredRefs tbl selfIdx optRefs sv)

private theorem symValidOptWith_sound {p : LinkedProject} {tbl : ProjectSymTable p}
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
      exact symAndThen_sound
        (fun _ _ _ h1 => hBase sv v n env hle hAg0 hsv h1)
        (fun n1 env1 hn1 hAg1 _ _ _ h2 => symValidPredRefs_sound hPred optRefs sv v n1 env1
          (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle)) (SymVal.Rel.mono hn1 hAg1 hsv) h2)
        hEnc
  | true =>
      rcases symAndThen_sound
        (b1 := Sum.elim semCheck (fun _ => true) v)
        (b2 := PredRef.allValidAt resolveEnv optRefs v)
        (fun _ _ _ h1 => symValidSum_sound (tblN := tbl.nextId) (env0 := env0)
          (gl := semCheck) (gr := fun _ => true) hBase
          (fun _ _ k envK _ _ _ _ _ _ hK => by
            cases hK
            exact ⟨Nat.le_refl k, envK, AgreesBelow.refl k envK, (fun _ h => nomatch h), fun _ _ => rfl⟩)
          sv v n env hle hAg0 hsv h1)
        (fun n1 env1 hn1 hAg1 _ _ _ h2 => symValidPredRefs_sound hPred optRefs sv v n1 env1
          (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle)) (SymVal.Rel.mono hn1 hAg1 hsv) h2)
        hEnc with ⟨hn', env', hAg', hcs', hg'⟩
      refine ⟨hn', env', hAg', hcs', fun e'' hA => ?_⟩
      rw [hg' e'' hA]
      cases v <;> simp [validOptWith]

mutual
  /-- Full structural symbolic assumption encoder for `RefBaseTy` (`.str`, `.big`, `.bool`,
      `.strEnum`, `.record`, `.union`, and policy-erased `.brand`). -/
  def symValidBase {p : LinkedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
      ∀ {b : BaseTy}, RefBaseTy p.pol b →
        SymVal tsSymPrimSig (fun _ => Unit) b.toRTy → Nat →
        Option (SymBool × List SymBool × Nat)
    | .str, .str refs, sv, n => symValidPredRefs tbl selfIdx refs sv n
    | .big, .big refs, sv, n => symValidPredRefs tbl selfIdx refs sv n
    | .bool, .bool refs, sv, n => symValidPredRefs tbl selfIdx refs sv n
    | .strEnum _, .strEnum _ refs, sv, n => symValidPredRefs tbl selfIdx refs sv n
    | .list _ _, .list _ _ _ _, _, _ => none
    | .record _, .record fs refs, sv, n =>
        symAndThen (symValidFields tbl selfIdx fs sv n) (symValidPredRefs tbl selfIdx refs sv)
    | .union _ _, .union _ vs refs, sv, n =>
        symAndThen (symValidVariants tbl selfIdx vs sv n) (symValidPredRefs tbl selfIdx refs sv)
    | .brand _ _, .brand _ inner refs, sv, n =>
        symAndThen (symValidBase tbl selfIdx inner sv n) (symValidPredRefs tbl selfIdx refs sv)
  termination_by _ rb _ _ => sizeOf rb

  /-- Full structural symbolic assumption encoder for record `RefFields`. -/
  def symValidFields {p : LinkedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields p.pol fs →
        SymVal tsSymPrimSig (fun _ => Unit) (fieldsToRTy fs) → Nat →
        Option (SymBool × List SymBool × Nat)
    | [], .nil, (), n => some (.const true, [], n)
    | (_, opt, _) :: _, .cons _ _ hb hOpt tl, (sv, sr), n =>
        symAndThen
          (symValidOptWith tbl selfIdx opt (symValidBase tbl selfIdx hb) hOpt sv n)
          (symValidFields tbl selfIdx tl sr)
  termination_by _ rfs _ _ => sizeOf rfs

  /-- Full structural symbolic assumption encoder for discriminated-union `RefVariants`. -/
  def symValidVariants {p : LinkedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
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
  private theorem symValidBase_sound {p : LinkedProject} {tbl : ProjectSymTable p}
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
    | .record _, .record fs refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symAndThen_sound
          (fun _ _ _ h1 => symValidFields_sound hPred fs sv v n env hle hAg0 hsv h1)
          (fun n1 env1 hn1 hAg1 _ _ _ h2 => symValidPredRefs_sound hPred refs sv v n1 env1
            (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle)) (SymVal.Rel.mono hn1 hAg1 hsv) h2)
          hEnc
    | .union _ _, .union _ vs refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symAndThen_sound
          (fun _ _ _ h1 => symValidVariants_sound hPred vs sv v n env hle hAg0 hsv h1)
          (fun n1 env1 hn1 hAg1 _ _ _ h2 => symValidPredRefs_sound hPred refs sv v n1 env1
            (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle)) (SymVal.Rel.mono hn1 hAg1 hsv) h2)
          hEnc
    | .brand _ _, .brand _ inner refs, sv, v, n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidBase] at hEnc
        exact symAndThen_sound
          (fun _ _ _ h1 => symValidBase_sound hPred inner sv v n env hle hAg0 hsv h1)
          (fun n1 env1 hn1 hAg1 _ _ _ h2 => symValidPredRefs_sound hPred refs sv v n1 env1
            (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle)) (SymVal.Rel.mono hn1 hAg1 hsv) h2)
          hEnc
  termination_by _ rb _ _ _ _ _ _ _ _ _ _ _ => sizeOf rb

  private theorem symValidFields_sound {p : LinkedProject} {tbl : ProjectSymTable p}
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
    | (_, opt, _) :: _, .cons _ _ hb hOpt tl, (sv, sr), (v, r), n, env, hle, hAg0, hsv, _, _, _, hEnc => by
        rw [symValidFields] at hEnc
        exact symAndThen_sound
          (fun _ _ _ h1 => symValidOptWith_sound hPred opt
            (fun sa x k envK hk hAgK hR => symValidBase_sound hPred hb sa x k envK hk hAgK hR)
            hOpt sv v n env hle hAg0 hsv.1 h1)
          (fun n1 env1 hn1 hAg1 _ _ _ h2 => symValidFields_sound hPred tl sr r n1 env1
            (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle)) (SymVal.Rel.mono hn1 hAg1 hsv.2) h2)
          hEnc
  termination_by _ rfs _ _ _ _ _ _ _ _ _ _ _ => sizeOf rfs

  private theorem symValidVariants_sound {p : LinkedProject} {tbl : ProjectSymTable p}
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
def symValidOf {p : LinkedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods)
    {d : DataTy} (r : RefOf p.pol d)
    (sv : SymVal tsSymPrimSig (fun _ => Unit) d.toRTy) (n : Nat) :
    Option (SymBool × List SymBool × Nat) :=
  symValidOptWith tbl selfIdx d.opt (symValidBase tbl selfIdx r.base) r.optRefs sv n

private theorem symValidOf_sound {p : LinkedProject} {tbl : ProjectSymTable p}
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
def symValidParams {p : LinkedProject} (tbl : ProjectSymTable p) (selfIdx : Fin p.numMods) :
    ∀ {ds : List DataTy}, RefParams p.pol ds →
      SymEnv tsSymPrimSig (fun _ => Unit) (ds.map DataTy.toRTy) → Nat →
      Option (SymBool × List SymBool × Nat)
  | [], .nil, (), n => some (.const true, [], n)
  | _ :: _, .cons h tl, (sv, sγ), n =>
      symAndThen (symValidOf tbl selfIdx h sv n) (symValidParams tbl selfIdx tl sγ)

theorem symValidParams_eval_sound {p : LinkedProject} {tbl : ProjectSymTable p}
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
  | _ :: _, .cons h tl, (sv, sγ), (v, γ), n, env, hle, hAg0, hR, _, _, _, hEnc => by
      rw [symValidParams] at hEnc
      exact symAndThen_sound
        (fun _ _ _ h1 => symValidOf_sound hPred h sv v n env hle hAg0 hR.1 h1)
        (fun n1 env1 hn1 hAg1 _ _ _ h2 => symValidParams_eval_sound hPred tl sγ γ n1 env1
          (Nat.le_trans hle hn1) (hAg0.trans (hAg1.mono hle)) (SymEnv.Rel.mono hn1 hAg1 hR.2) h2)
        hEnc

/-- Soundness of `symValidParams`: whenever `paramRefs.allValidAt resolveEnv paramEnv = true`
    and `SymEnv.Rel n env paramSymEnv paramEnv`, the returned `(refGuard, refCs, n')` yields an
    extension `env'` agreeing below `n` where `refGuard` and all `g ∈ refCs` are `StableTrue n' env'`. -/
theorem symValidParams_sound {p : LinkedProject} {tbl : ProjectSymTable p}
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


end SoundTs
