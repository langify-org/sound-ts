import Residual.Algebra.Cert
import Residual.Kernel.Boundary
import Residual.Kernel.Effect
import Toolkit.Transport

/-!
  Residual/Bridge/ValueEffect.lean
  ===================================
  Universe-0 value-carrying structured algebraic effects (`ValEff : Type`) with:
    1. Strictly-positive `Type 0` effect trees (`pure`, `fail`, `ext`, `bind`, `bracket`, `par`)
       and `ValEff.perform`.
    2. Big-step nondeterministic operational semantics (`ValExec`) with exact `(r, h)` resource
       conservation (`valEff_resource_conservation` : `ValBalanced ∧ ValPrefixSafe`).
    3. Inductive capability containment (`UsesOnly`, `valEff_usesOnly_exec`) and parametric
       capability preservation / certificate bridge (`valEff_parametric_capability_preservation`,
       `valEff_parametric_capability_cert`, `valEff_parametric_external_cert`), plus one-line
       combinator preservation lemmas for `SemEnv`.
    4. Relational trace non-interference (`ValEffRel`), `respectsRel_neg_box_set`, and the
       `Secret` parametric bridge (`valEff_parametric_secret_noninterference`), plus one-line
       combinator preservation lemmas (including secret-accepting `perform` and `bracket`).
    5. Total computable scripted runner (`runScriptedValEff`), proved sound against `ValExec`
       (`runScriptedValEff_exec`, `runScriptedValEff_balanced`) with proved observable trace
       and outcome agreement (`runScriptedValEff_obs_eq`, `runScriptedValEff_obs_eq_id`,
       `valEff_parametric_secret_run_obs_eq`).
    6. Language-agnostic polymorphic sequential fail-fast list traversal (`valEffForEach`) with
       capability containment (`valEffForEach_usesOnly`), congruence (`valEffForEach_congr`),
       and relational non-interference (`valEffForEach_valEffRel`).

  Layer: `Bridge` (connects `Kernel.{Boundary, Effect}` to `Algebra.Cert`).
-/

namespace Residual

/-! ## 1. Universe-0 Value-Carrying Effect Tree (`ValEff : Type`) -/

/-- Runtime events emitted by value-carrying structured effects, tracking exact `(r, handle)`
    resource lifetimes and external call arguments/responses. -/
inductive ValEvent (Ext Res Val : Type) where
  | ext     (name : Ext) (arg : Val) (resp : Val)
  | acquire (r : Res) (handle : Val)
  | release (r : Res) (handle : Val)
  deriving DecidableEq, Repr

/-- Execution outcomes of a value-carrying effect tree. -/
inductive ValOutcome (Val : Type) where
  | ok        (val : Val)
  | err       (reason : Val)
  | cancelled
  deriving DecidableEq, Repr

/-- Universe-0 strictly-positive value-carrying structured algebraic effect tree. -/
inductive ValEff (Ext Res Val : Type) : Type where
  | pure    (val : Val)
  | fail    (reason : Val)
  | ext     (name : Ext) (arg : Val) (k : Val → ValEff Ext Res Val)
  | bind    (m : ValEff Ext Res Val) (k : Val → ValEff Ext Res Val)
  | bracket (r : Res) (acqArg : Val) (use : Val → ValEff Ext Res Val)
  | par     (e₁ e₂ : ValEff Ext Res Val) (combine : Val → Val → Val)

/-- Convenience single external capability invocation returning its response. -/
def ValEff.perform {Ext Res Val : Type} (name : Ext) (arg : Val) : ValEff Ext Res Val :=
  .ext name arg .pure

/-! ## 2. Big-Step Operational Semantics (`ValExec`) & Exact `(r, h)` Resource Conservation -/

/-- Big-step nondeterministic operational semantics for `ValEff`. -/
inductive ValExec {Ext Res Val : Type} :
    ValEff Ext Res Val → ValOutcome Val → List (ValEvent Ext Res Val) → Prop where
  | pure_ok {v} :
      ValExec (.pure v) (.ok v) []
  | fail_err {r} :
      ValExec (.fail r) (.err r) []
  | cancelled {e} :
      ValExec e .cancelled []
  | ext_run {name arg k resp out tr} :
      ValExec (k resp) out tr →
      ValExec (.ext name arg k) out (.ext name arg resp :: tr)
  | ext_err {name arg k reason} :
      ValExec (.ext name arg k) (.err reason) []
  | bind_stop {m k out tr} :
      (∀ v, out ≠ .ok v) →
      ValExec m out tr →
      ValExec (.bind m k) out tr
  | bind_ok {m k v out₂ tr₁ tr₂} :
      ValExec m (.ok v) tr₁ →
      ValExec (k v) out₂ tr₂ →
      ValExec (.bind m k) out₂ (tr₁ ++ tr₂)
  | bracket_acq_fail {r acqArg use reason} :
      ValExec (.bracket r acqArg use) (.err reason) []
  | bracket_run {r acqArg use h out tr_u} :
      ValExec (use h) out tr_u →
      ValExec (.bracket r acqArg use) out ([.acquire r h] ++ tr_u ++ [.release r h])
  | par_join_ok {e₁ e₂ combine v₁ v₂ tr₁ tr₂ tr} :
      ValExec e₁ (.ok v₁) tr₁ →
      ValExec e₂ (.ok v₂) tr₂ →
      Effect.Interleave tr₁ tr₂ tr →
      ValExec (.par e₁ e₂ combine) (.ok (combine v₁ v₂)) tr
  | par_join_nonok {e₁ e₂ combine out₁ out₂ out tr₁ tr₂ tr} :
      ValExec e₁ out₁ tr₁ →
      ValExec e₂ out₂ tr₂ →
      Effect.Interleave tr₁ tr₂ tr →
      ((∀ v₁, out₁ ≠ .ok v₁) ∨ (∀ v₂, out₂ ≠ .ok v₂)) →
      (∀ v, out ≠ .ok v) →
      ValExec (.par e₁ e₂ combine) out tr

/-- Sequential concatenation is a valid concurrent interleaving. -/
theorem interleave_append {α : Type} :
    ∀ (t₁ t₂ : List α), Effect.Interleave t₁ t₂ (t₁ ++ t₂)
  | [], [] => .nil
  | [], y :: t₂ => .right (interleave_append [] t₂)
  | x :: t₁, t₂ => .left (interleave_append t₁ t₂)

/-- Every `(r, handle)` acquired in `tr` is released the exact same number of times. -/
def ValBalanced {Ext Res Val : Type} [DecidableEq Ext] [DecidableEq Res] [DecidableEq Val]
    (tr : List (ValEvent Ext Res Val)) : Prop :=
  ∀ r h, tr.count (.acquire r h) = tr.count (.release r h)

/-- No prefix of `tr` ever releases `(r, handle)` more times than it was acquired. -/
def ValPrefixSafe {Ext Res Val : Type} [DecidableEq Ext] [DecidableEq Res] [DecidableEq Val]
    (tr : List (ValEvent Ext Res Val)) : Prop :=
  ∀ p, p <+: tr → ∀ r h, p.count (.release r h) ≤ p.count (.acquire r h)

private theorem append_valBalanced_valPrefixSafe {Ext Res Val : Type}
    [DecidableEq Ext] [DecidableEq Res] [DecidableEq Val]
    {t₁ t₂ : List (ValEvent Ext Res Val)}
    (hb₁ : ValBalanced t₁) (hp₁ : ValPrefixSafe t₁)
    (hb₂ : ValBalanced t₂) (hp₂ : ValPrefixSafe t₂) :
    ValBalanced (t₁ ++ t₂) ∧ ValPrefixSafe (t₁ ++ t₂) := by
  refine ⟨fun r h => by simp only [List.count_append, hb₁ r h, hb₂ r h], fun p ⟨s, hs⟩ r h => ?_⟩
  by_cases hlen : p.length ≤ t₁.length
  · have hp1 : p <+: t₁ := by
      have htake := congrArg (List.take t₁.length) hs
      rw [List.take_append, List.take_left, List.take_of_length_le hlen] at htake
      exact ⟨s.take (t₁.length - p.length), htake⟩
    exact hp₁ p hp1 r h
  · have hgt : t₁.length ≤ p.length := by omega
    have htake : p.take t₁.length = t₁ := by
      have h' := congrArg (List.take t₁.length) hs
      rwa [List.take_append_of_le_length hgt, List.take_left] at h'
    have hp_eq : p = t₁ ++ p.drop t₁.length := by
      have h' := (List.take_append_drop t₁.length p).symm; rwa [htake] at h'
    have hdrop : p.drop t₁.length <+: t₂ := ⟨s, by
      have h' := congrArg (List.drop t₁.length) hs
      rwa [List.drop_append_of_le_length hgt, List.drop_left] at h'⟩
    rw [hp_eq, List.count_append, List.count_append]
    have h1 := hb₁ r h; have h2 := hp₂ (p.drop t₁.length) hdrop r h; omega

private theorem bracket_valBalanced_valPrefixSafe {Ext Res Val : Type}
    [DecidableEq Ext] [DecidableEq Res] [DecidableEq Val]
    (r : Res) (h : Val) {t : List (ValEvent Ext Res Val)}
    (hb : ValBalanced t) (hp : ValPrefixSafe t) :
    ValBalanced ([.acquire r h] ++ t ++ [.release r h]) ∧
    ValPrefixSafe ([.acquire r h] ++ t ++ [.release r h]) := by
  constructor
  · intro r' h'
    simp only [List.count_append, List.count_singleton]
    have hbal := hb r' h'
    by_cases heq : r = r' ∧ h = h'
    · rcases heq with ⟨rfl, rfl⟩; simp; omega
    · have hneA : (ValEvent.acquire (Ext := Ext) r h == ValEvent.acquire r' h') = false := by
        simp [beq_eq_false_iff_ne]; intro hr hh; exact heq ⟨hr, hh⟩
      have hneR : (ValEvent.release (Ext := Ext) r h == ValEvent.release r' h') = false := by
        simp [beq_eq_false_iff_ne]; intro hr hh; exact heq ⟨hr, hh⟩
      simp [hneA, hneR, hbal]
  · intro p hpref r' h'
    cases p with
    | nil => simp
    | cons a p' =>
      rcases hpref with ⟨s, hs⟩
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, hs'⟩
      by_cases hlen : p'.length ≤ t.length
      · have hp' : p' <+: t := by
          have := congrArg (List.take t.length) hs'
          rw [List.take_append, List.take_left, List.take_of_length_le hlen] at this
          exact ⟨s.take (t.length - p'.length), this⟩
        have h1 := hp p' hp' r' h'
        have hneAR : (ValEvent.acquire (Ext := Ext) r h == ValEvent.release r' h') = false := by
          simp
        simp only [List.count_cons, hneAR]
        simp; omega
      · have hfull : p' = t ++ [.release r h] := by
          have hlen_eq : p'.length + s.length = t.length + 1 := by
            have := congrArg List.length hs'; simp at this; omega
          have hs_nil : s = [] := by
            cases s with | nil => rfl | cons _ _ => simp at hlen_eq; omega
          subst hs_nil; simpa using hs'
        rw [hfull]; have hbal := hb r' h'
        simp only [List.count_cons, List.count_append]
        by_cases heq : r = r' ∧ h = h'
        · rcases heq with ⟨rfl, rfl⟩; simp; omega
        · have hneA : (ValEvent.acquire (Ext := Ext) r h == ValEvent.acquire r' h') = false := by
            simp [beq_eq_false_iff_ne]; intro hr hh; exact heq ⟨hr, hh⟩
          have hneR : (ValEvent.release (Ext := Ext) r h == ValEvent.release r' h') = false := by
            simp [beq_eq_false_iff_ne]; intro hr hh; exact heq ⟨hr, hh⟩
          simp [hneA, hneR, hbal]

/-- Exact `(r, handle)` resource conservation for every `ValExec` derivation:
    every execution trace is both balanced and prefix-safe. -/
theorem valEff_resource_conservation {Ext Res Val : Type}
    [DecidableEq Ext] [DecidableEq Res] [DecidableEq Val]
    {prog : ValEff Ext Res Val} {out : ValOutcome Val} {tr : List (ValEvent Ext Res Val)}
    (hExec : ValExec prog out tr) :
    ValBalanced tr ∧ ValPrefixSafe tr := by
  induction hExec with
  | pure_ok | fail_err | cancelled | ext_err | bracket_acq_fail =>
    exact ⟨fun _ _ => rfl,
           fun p ⟨_, hs⟩ _ _ => by cases p with | nil => simp | cons _ _ => cases hs⟩
  | @ext_run name arg _ resp _ tr _ ih =>
    refine ⟨fun r h => ?_, fun p hp r h => ?_⟩
    · simp only [List.count_cons,
                 show (ValEvent.ext name arg resp == ValEvent.acquire r h) = false by simp,
                 show (ValEvent.ext name arg resp == ValEvent.release r h) = false by simp,
                 ih.1 r h]
    · cases p with
      | nil => simp
      | cons a p' =>
        rcases hp with ⟨s, hs⟩
        simp only [List.cons_append, List.cons.injEq] at hs
        rcases hs with ⟨rfl, hs'⟩
        have h1 := ih.2 p' ⟨s, hs'⟩ r h
        simp only [List.count_cons,
                   show (ValEvent.ext name arg resp == ValEvent.acquire r h) = false by simp,
                   show (ValEvent.ext name arg resp == ValEvent.release r h) = false by simp]
        exact h1
  | bind_stop _ _ ih => exact ih
  | bind_ok _ _ ih₁ ih₂ => exact append_valBalanced_valPrefixSafe ih₁.1 ih₁.2 ih₂.1 ih₂.2
  | @bracket_run r _ _ h _ _ _ ih => exact bracket_valBalanced_valPrefixSafe r h ih.1 ih.2
  | @par_join_ok _ _ _ _ _ _ _ _ _ _ hint ih₁ ih₂ =>
    refine ⟨fun r h => by
              rw [Effect.interleave_count hint, Effect.interleave_count hint, ih₁.1 r h, ih₂.1 r h],
            fun p hp r h => ?_⟩
    rcases Effect.interleave_prefix hint hp with ⟨p₁, p₂, hp₁, hp₂, hpint⟩
    rw [Effect.interleave_count hpint, Effect.interleave_count hpint]
    have h1 := ih₁.2 p₁ hp₁ r h; have h2 := ih₂.2 p₂ hp₂ r h; omega
  | @par_join_nonok _ _ _ _ _ _ _ _ _ _ _ hint _ _ ih₁ ih₂ =>
    refine ⟨fun r h => by
              rw [Effect.interleave_count hint, Effect.interleave_count hint, ih₁.1 r h, ih₂.1 r h],
            fun p hp r h => ?_⟩
    rcases Effect.interleave_prefix hint hp with ⟨p₁, p₂, hp₁, hp₂, hpint⟩
    rw [Effect.interleave_count hpint, Effect.interleave_count hpint]
    have h1 := ih₁.2 p₁ hp₁ r h; have h2 := ih₂.2 p₂ hp₂ r h; omega

/-! ## 3. Inductive Capability Containment (`UsesOnly`) & Parametric Bridge -/

/-- Inductive static capability containment predicate on `ValEff` trees: every reachable
    `.ext` call satisfies `allowedExt` and every reachable `.bracket` resource satisfies `allowedRes`. -/
inductive UsesOnly {Ext Res Val : Type}
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop) :
    ValEff Ext Res Val → Prop where
  | pure {v} :
      UsesOnly allowedExt allowedRes (.pure v)
  | fail {r} :
      UsesOnly allowedExt allowedRes (.fail r)
  | ext {name arg k} :
      allowedExt name →
      (∀ resp, UsesOnly allowedExt allowedRes (k resp)) →
      UsesOnly allowedExt allowedRes (.ext name arg k)
  | bind {m k} :
      UsesOnly allowedExt allowedRes m →
      (∀ v, UsesOnly allowedExt allowedRes (k v)) →
      UsesOnly allowedExt allowedRes (.bind m k)
  | bracket {r acqArg use} :
      allowedRes r →
      (∀ h, UsesOnly allowedExt allowedRes (use h)) →
      UsesOnly allowedExt allowedRes (.bracket r acqArg use)
  | par {e₁ e₂ combine} :
      UsesOnly allowedExt allowedRes e₁ →
      UsesOnly allowedExt allowedRes e₂ →
      UsesOnly allowedExt allowedRes (.par e₁ e₂ combine)

theorem UsesOnly.perform {Ext Res Val : Type}
    {allowedExt : Ext → Prop} {allowedRes : Res → Prop}
    {name : Ext} {arg : Val} (h : allowedExt name) :
    UsesOnly (Val := Val) allowedExt allowedRes (.perform name arg) :=
  .ext h (fun _ => .pure)

theorem UsesOnly.mono {Ext Res Val : Type}
    {ext₁ ext₂ : Ext → Prop} {res₁ res₂ : Res → Prop}
    (hExt : ∀ e, ext₁ e → ext₂ e) (hRes : ∀ r, res₁ r → res₂ r)
    {prog : ValEff Ext Res Val} (h : UsesOnly ext₁ res₁ prog) :
    UsesOnly ext₂ res₂ prog := by
  induction h with
  | pure => exact .pure
  | fail => exact .fail
  | ext he _ ih => exact .ext (hExt _ he) ih
  | bind _ _ ihm ihk => exact .bind ihm ihk
  | bracket hr _ ih => exact .bracket (hRes _ hr) ih
  | par _ _ ih₁ ih₂ => exact .par ih₁ ih₂

/-- Soundness of `UsesOnly` against `ValExec`: every runtime external call, resource acquire,
    and resource release event stays within `(allowedExt, allowedRes)`. -/
theorem valEff_usesOnly_exec {Ext Res Val : Type}
    {allowedExt : Ext → Prop} {allowedRes : Res → Prop}
    {prog : ValEff Ext Res Val} {out : ValOutcome Val} {tr : List (ValEvent Ext Res Val)}
    (hUses : UsesOnly allowedExt allowedRes prog)
    (hExec : ValExec prog out tr) :
    (∀ name arg resp, ValEvent.ext name arg resp ∈ tr → allowedExt name) ∧
    (∀ r h, ValEvent.acquire r h ∈ tr → allowedRes r) ∧
    (∀ r h, ValEvent.release r h ∈ tr → allowedRes r) := by
  revert hUses
  induction hExec with
  | pure_ok | fail_err | cancelled | ext_err | bracket_acq_fail =>
    intro _
    exact ⟨fun _ _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | @ext_run name arg k resp _ _ _ ih =>
    intro hUses
    cases hUses with
    | ext hExt hk =>
      rcases ih (hk resp) with ⟨ihE, ihA, ihR⟩
      refine ⟨fun n a r hmem => ?_, fun r h hmem => ?_, fun r h hmem => ?_⟩
      · rcases List.mem_cons.mp hmem with heq | htl
        · cases heq; exact hExt
        · exact ihE n a r htl
      · rcases List.mem_cons.mp hmem with heq | htl
        · cases heq
        · exact ihA r h htl
      · rcases List.mem_cons.mp hmem with heq | htl
        · cases heq
        · exact ihR r h htl
  | bind_stop _ _ ih =>
    intro hUses
    cases hUses with
    | bind hm _ => exact ih hm
  | @bind_ok m k v _ _ _ _ _ ih₁ ih₂ =>
    intro hUses
    cases hUses with
    | bind hm hk =>
      rcases ih₁ hm with ⟨e1, a1, r1⟩
      rcases ih₂ (hk v) with ⟨e2, a2, r2⟩
      exact ⟨fun n a r hmem => (List.mem_append.mp hmem).elim (e1 n a r) (e2 n a r),
             fun r h hmem => (List.mem_append.mp hmem).elim (a1 r h) (a2 r h),
             fun r h hmem => (List.mem_append.mp hmem).elim (r1 r h) (r2 r h)⟩
  | @bracket_run r acqArg use h _ _ _ ih =>
    intro hUses
    cases hUses with
    | bracket hRes hUse =>
      rcases ih (hUse h) with ⟨ihE, ihA, ihR⟩
      refine ⟨fun n a resp hmem => ?_, fun r' h' hmem => ?_, fun r' h' hmem => ?_⟩
      · rcases List.mem_append.mp hmem with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · cases List.mem_singleton.mp h1
          · exact ihE n a resp h2
        · cases List.mem_singleton.mp h3
      · rcases List.mem_append.mp hmem with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · cases List.mem_singleton.mp h1; exact hRes
          · exact ihA r' h' h2
        · cases List.mem_singleton.mp h3
      · rcases List.mem_append.mp hmem with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · cases List.mem_singleton.mp h1
          · exact ihR r' h' h2
        · cases List.mem_singleton.mp h3; exact hRes
  | @par_join_ok _ _ _ _ _ _ _ _ _ _ hint ih₁ ih₂ =>
    intro hUses
    cases hUses with
    | par h1 h2 =>
      rcases ih₁ h1 with ⟨e1, a1, r1⟩
      rcases ih₂ h2 with ⟨e2, a2, r2⟩
      exact ⟨fun n a r hmem => (Effect.interleave_mem hint hmem).elim (e1 n a r) (e2 n a r),
             fun r h hmem => (Effect.interleave_mem hint hmem).elim (a1 r h) (a2 r h),
             fun r h hmem => (Effect.interleave_mem hint hmem).elim (r1 r h) (r2 r h)⟩
  | @par_join_nonok _ _ _ _ _ _ _ _ _ _ _ hint _ _ ih₁ ih₂ =>
    intro hUses
    cases hUses with
    | par h1 h2 =>
      rcases ih₁ h1 with ⟨e1, a1, r1⟩
      rcases ih₂ h2 with ⟨e2, a2, r2⟩
      exact ⟨fun n a r hmem => (Effect.interleave_mem hint hmem).elim (e1 n a r) (e2 n a r),
             fun r h hmem => (Effect.interleave_mem hint hmem).elim (a1 r h) (a2 r h),
             fun r h hmem => (Effect.interleave_mem hint hmem).elim (r1 r h) (r2 r h)⟩

/-- Type-variable environment binding `"Eff"` to `ValEff Ext Res Val` and delegating all
    other type variables to `fallback`. -/
@[reducible] def valEffTypeEnv (Ext Res Val : Type) (fallback : String → Type) : String → Type
  | "Eff" => ValEff Ext Res Val
  | x     => fallback x

/-- Type-variable relation interpreting `"Eff"` by `R` and all other type variables by equality. -/
def valEffVarRel {Ext Res Val : Type} (fallback : String → Type)
    (R : ValEff Ext Res Val → ValEff Ext Res Val → Prop) :
    ∀ x, valEffTypeEnv Ext Res Val fallback x → valEffTypeEnv Ext Res Val fallback x → Prop :=
  fun x => if hx : x = "Eff" then hx ▸ R else fun a b => a = b

theorem valEffVarRel_eff {Ext Res Val : Type} (fallback : String → Type)
    (R : ValEff Ext Res Val → ValEff Ext Res Val → Prop)
    (a b : ValEff Ext Res Val) :
    valEffVarRel fallback R "Eff" a b ↔ R a b := by
  simp [valEffVarRel]

theorem valEffVarRel_other {Ext Res Val : Type} (fallback : String → Type)
    (R : ValEff Ext Res Val → ValEff Ext Res Val → Prop)
    {x : String} (hx : x ≠ "Eff")
    (a b : valEffTypeEnv Ext Res Val fallback x) :
    valEffVarRel fallback R x a b ↔ a = b := by
  simp [valEffVarRel, hx]

/-- Diagonal capability-environment invariant: `"Eff"` capabilities and combinators in `γ`
    preserve `P`, while concrete first-order `"Eff"` observers are accepted via `a = b`. -/
abbrev ValCapEnvPreserves {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (P : ValEff Ext Res Val → Prop) {Γ : List (RTy sig)}
    (γ : SemEnv (valEffTypeEnv Ext Res Val fallback) Γ) : Prop :=
  RelEnv (valEffVarRel fallback (fun a b => a = b ∧ P a)) (fun _ _ inner => inner) γ γ

/-- Parametric capability preservation for `ValEff`: any pure `Boundary.Term` assembling
    `.tvar "Eff"` in an environment satisfying `ValCapEnvPreserves fallback P γ` produces
    a `ValEff` tree satisfying `P`. -/
theorem valEff_parametric_capability_preservation
    {sig : PrimSig} {Ext Res Val : Type} {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy sig)}
    (fallback : String → Type)
    (P : ValEff Ext Res Val → Prop)
    (build : Term sig pol m Γ (.tvar "Eff"))
    (γ : SemEnv (valEffTypeEnv Ext Res Val fallback) Γ)
    (hCap : ValCapEnvPreserves fallback P γ) :
    P (denote (ρ := valEffTypeEnv Ext Res Val fallback) build γ) := by
  have hOut := fundamental_theorem (valEffVarRel fallback (fun a b => a = b ∧ P a))
    (fun _ _ inner => inner) build (respectsRel_id _ build) γ γ hCap
  exact ((valEffVarRel_eff fallback (fun a b => a = b ∧ P a) _ _).mp hOut).2

/-- Full parametric capability and resource conservation certificate:
    specializing to `UsesOnly allowedExt allowedRes` yields BOTH static `UsesOnly` AND full
    runtime `ValExec` guarantees (`ValBalanced`, `ValPrefixSafe`, external containment, and
    resource containment). -/
theorem valEff_parametric_capability_cert
    {sig : PrimSig} {Ext Res Val : Type}
    [DecidableEq Ext] [DecidableEq Res] [DecidableEq Val]
    {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy sig)}
    (fallback : String → Type)
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (build : Term sig pol m Γ (.tvar "Eff"))
    (γ : SemEnv (valEffTypeEnv Ext Res Val fallback) Γ)
    (hCap : ValCapEnvPreserves fallback (UsesOnly allowedExt allowedRes) γ) :
    let prog := denote (ρ := valEffTypeEnv Ext Res Val fallback) build γ
    UsesOnly allowedExt allowedRes prog ∧
    (∀ out tr, ValExec prog out tr →
      ValBalanced tr ∧ ValPrefixSafe tr ∧
      (∀ name arg resp, ValEvent.ext name arg resp ∈ tr → allowedExt name) ∧
      (∀ r h, ValEvent.acquire r h ∈ tr → allowedRes r) ∧
      (∀ r h, ValEvent.release r h ∈ tr → allowedRes r)) := by
  intro prog
  have hUses : UsesOnly allowedExt allowedRes prog :=
    valEff_parametric_capability_preservation fallback (UsesOnly allowedExt allowedRes) build γ hCap
  refine ⟨hUses, fun out tr hExec => ?_⟩
  have hCons := valEff_resource_conservation hExec
  have hCont := valEff_usesOnly_exec hUses hExec
  exact ⟨hCons.1, hCons.2, hCont.1, hCont.2.1, hCont.2.2⟩

/-- `Algebra.Cert` bridge from capability-bounded `ValEff` assembly to runtime external checks. -/
theorem valEff_parametric_external_cert
    {sig : PrimSig} {Ext Res Val : Type}
    {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy sig)}
    (fallback : String → Type)
    (allowedExtPool : List Ext) (allowedRes : Res → Prop)
    (extValid : Ext → Prop)
    (build : Term sig pol m Γ (.tvar "Eff"))
    (γ : SemEnv (valEffTypeEnv Ext Res Val fallback) Γ)
    (hCap : ValCapEnvPreserves fallback
      (UsesOnly (fun name => name ∈ allowedExtPool) allowedRes) γ) :
    Cert extValid allowedExtPool
      (∀ out tr,
        ValExec (denote (ρ := valEffTypeEnv Ext Res Val fallback) build γ) out tr →
        ∀ name arg resp, ValEvent.ext name arg resp ∈ tr → extValid name) := by
  refine ⟨fun hPool out tr hExec name arg resp hMem => ?_⟩
  have hUses : UsesOnly (fun e => e ∈ allowedExtPool) allowedRes
      (denote (ρ := valEffTypeEnv Ext Res Val fallback) build γ) :=
    valEff_parametric_capability_preservation fallback _ build γ hCap
  exact hPool name ((valEff_usesOnly_exec hUses hExec).1 name arg resp hMem)

/-! ### First-Order Equality/Reflexivity Helpers & `ValCapEnvPreserves` Combinator Lemmas -/

/-- First-order types containing neither `.tvar "Eff"` nor `.arr`, accepting `.box tag` iff
    `pubTag tag = true`. -/
def RTy.noEffFirstOrder {sig : PrimSig} (pubTag : Tag → Bool) : RTy sig → Bool
  | .int | .bool | .base _ => true
  | .tvar x                => x != "Eff"
  | .pair a b | .sum a b   => a.noEffFirstOrder pubTag && b.noEffFirstOrder pubTag
  | .list a                => a.noEffFirstOrder pubTag
  | .arr _ _               => false
  | .box tag a             => pubTag tag && a.noEffFirstOrder pubTag

/-- Any `noEffFirstOrder (fun _ => true)` type is reflexive under `valEffVarRel` whenever `Rbox`
    preserves reflexivity. -/
theorem valEff_rel_refl_of_noEff {sig : PrimSig} {Ext Res Val : Type}
    (fallback : String → Type)
    (R : ValEff Ext Res Val → ValEff Ext Res Val → Prop)
    (Rbox : BoxRel (sig := sig) (valEffTypeEnv Ext Res Val fallback)
              (valEffTypeEnv Ext Res Val fallback))
    (hBoxRefl : ∀ tag a inner v, inner v v → Rbox tag a inner v v) :
    ∀ {τ : RTy sig}, τ.noEffFirstOrder (fun _ => true) = true →
      ∀ (v : SemTy (valEffTypeEnv Ext Res Val fallback) τ),
        Rel (valEffVarRel fallback R) Rbox τ v v
  | .int,      _,   _  => rfl
  | .bool,     _,   _  => rfl
  | .base _,   _,   _  => rfl
  | .tvar x,   hno, v  => by
      have hx : x ≠ "Eff" := by simpa [RTy.noEffFirstOrder] using hno
      exact (valEffVarRel_other fallback R hx v v).mpr rfl
  | .pair _ _, hno, v  => by
      simp only [RTy.noEffFirstOrder, Bool.and_eq_true] at hno
      exact ⟨valEff_rel_refl_of_noEff fallback R Rbox hBoxRefl hno.1 v.1,
             valEff_rel_refl_of_noEff fallback R Rbox hBoxRefl hno.2 v.2⟩
  | .sum _ _,  hno, s  => by
      simp only [RTy.noEffFirstOrder, Bool.and_eq_true] at hno
      cases s
      · exact valEff_rel_refl_of_noEff fallback R Rbox hBoxRefl hno.1 _
      · exact valEff_rel_refl_of_noEff fallback R Rbox hBoxRefl hno.2 _
  | .list a,   hno, xs => by
      have hsub : ∀ (l : List (SemTy (valEffTypeEnv Ext Res Val fallback) a)),
          ListRel (Rel (valEffVarRel fallback R) Rbox a) l l := by
        intro l
        induction l with
        | nil => exact .nil
        | cons x _ ih =>
          exact .cons (valEff_rel_refl_of_noEff fallback R Rbox hBoxRefl (τ := a) hno x) ih
      exact hsub xs
  | .arr _ _,  hno, _  => by cases hno
  | .box tag a, hno, v => by
      simp only [RTy.noEffFirstOrder, Bool.true_and] at hno
      exact hBoxRefl tag a _ v (valEff_rel_refl_of_noEff fallback R Rbox hBoxRefl hno v)

/-- Any `noEffFirstOrder pubTag` type collapses `Rel (valEffVarRel fallback R) Rbox` to strict
    equality whenever accepted box tags collapse to their inner relation. -/
theorem valEff_rel_eq_of_noEff {sig : PrimSig} {Ext Res Val : Type}
    (fallback : String → Type)
    (R : ValEff Ext Res Val → ValEff Ext Res Val → Prop)
    (Rbox : BoxRel (sig := sig) (valEffTypeEnv Ext Res Val fallback)
              (valEffTypeEnv Ext Res Val fallback))
    (pubTag : Tag → Bool)
    (hBoxEq : ∀ tag a inner v₁ v₂, pubTag tag = true → Rbox tag a inner v₁ v₂ → inner v₁ v₂) :
    ∀ {τ : RTy sig}, τ.noEffFirstOrder pubTag = true →
      ∀ {v₁ v₂ : SemTy (valEffTypeEnv Ext Res Val fallback) τ},
        Rel (valEffVarRel fallback R) Rbox τ v₁ v₂ → v₁ = v₂
  | .int,       _,   _,  _,  h => h
  | .bool,      _,   _,  _,  h => h
  | .base _,    _,   _,  _,  h => h
  | .tvar x,    hno, v₁, v₂, h => by
      have hx : x ≠ "Eff" := by simpa [RTy.noEffFirstOrder] using hno
      exact (valEffVarRel_other fallback R hx v₁ v₂).mp h
  | .pair _ _,  hno, _,  _,  h => by
      simp only [RTy.noEffFirstOrder, Bool.and_eq_true] at hno
      exact Prod.ext
        (valEff_rel_eq_of_noEff fallback R Rbox pubTag hBoxEq hno.1 h.1)
        (valEff_rel_eq_of_noEff fallback R Rbox pubTag hBoxEq hno.2 h.2)
  | .sum _ _,   hno, s₁, s₂, h => by
      simp only [RTy.noEffFirstOrder, Bool.and_eq_true] at hno
      cases s₁ <;> cases s₂ <;> simp [Rel] at h
      · exact congrArg Sum.inl (valEff_rel_eq_of_noEff fallback R Rbox pubTag hBoxEq hno.1 h)
      · exact congrArg Sum.inr (valEff_rel_eq_of_noEff fallback R Rbox pubTag hBoxEq hno.2 h)
  | .list a,    hno, xs, ys, h => by
      have hsub : ∀ {l₁ l₂}, ListRel (Rel (valEffVarRel fallback R) Rbox a) l₁ l₂ → l₁ = l₂ := by
        intro l₁ l₂ hl
        induction hl with
        | nil => rfl
        | cons ha _ ih =>
          rw [valEff_rel_eq_of_noEff fallback R Rbox pubTag hBoxEq (τ := a) hno ha, ih]
      exact hsub h
  | .arr _ _,   hno, _,  _,  _ => by cases hno
  | .box tag a, hno, v₁, v₂, h => by
      simp only [RTy.noEffFirstOrder, Bool.and_eq_true] at hno
      exact valEff_rel_eq_of_noEff fallback R Rbox pubTag hBoxEq hno.2
        (hBoxEq tag a _ v₁ v₂ hno.1 h)

/-- Diagonal `ValCapEnvPreserves` accepts any first-order `"Eff"` observer `Eff → σ`. -/
theorem valCap_accepts_first_order_observer
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (P : ValEff Ext Res Val → Prop)
    {σ : RTy sig} (hσ : σ.noEffFirstOrder (fun _ => true) = true)
    (obs : ValEff Ext Res Val → SemTy (valEffTypeEnv Ext Res Val fallback) σ) :
    Rel (valEffVarRel fallback (fun a b => a = b ∧ P a)) (fun _ _ inner => inner)
      (.arr (.tvar "Eff") σ) obs obs := by
  intro a b hab
  have h := (valEffVarRel_eff fallback (fun a b => a = b ∧ P a) a b).mp hab
  rw [h.1]
  exact valEff_rel_refl_of_noEff fallback _ (fun _ _ inner => inner) (fun _ _ _ _ hv => hv) hσ (obs b)

/-! #### Generic `ValCapEnvPreserves` Combinator Preservation Lemmas -/

theorem valCap_pure
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    {τArg : RTy sig} (hArg : τArg.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val) :
    Rel (valEffVarRel fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr τArg (.tvar "Eff"))
      (fun x => ValEff.pure (toVal x))
      (fun x => ValEff.pure (toVal x)) := by
  intro x₁ x₂ hx
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (fun _ _ inner => inner) (fun _ => true)
      (fun _ _ _ _ _ _ hi => hi) hArg hx
  subst hEq
  exact (valEffVarRel_eff fallback _ _ _).mpr ⟨rfl, .pure⟩

theorem valCap_fail
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    {τArg : RTy sig} (hArg : τArg.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val) :
    Rel (valEffVarRel fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr τArg (.tvar "Eff"))
      (fun x => ValEff.fail (toVal x))
      (fun x => ValEff.fail (toVal x)) := by
  intro x₁ x₂ hx
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (fun _ _ inner => inner) (fun _ => true)
      (fun _ _ _ _ _ _ hi => hi) hArg hx
  subst hEq
  exact (valEffVarRel_eff fallback _ _ _).mpr ⟨rfl, .fail⟩

theorem valCap_perform
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (name : Ext) (hAllowed : allowedExt name)
    {τArg : RTy sig} (hArg : τArg.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val) :
    Rel (valEffVarRel fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr τArg (.tvar "Eff"))
      (fun x => ValEff.perform name (toVal x))
      (fun x => ValEff.perform name (toVal x)) := by
  intro x₁ x₂ hx
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (fun _ _ inner => inner) (fun _ => true)
      (fun _ _ _ _ _ _ hi => hi) hArg hx
  subst hEq
  exact (valEffVarRel_eff fallback _ _ _).mpr ⟨rfl, .perform hAllowed⟩

theorem valCap_ext
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (name : Ext) (hAllowed : allowedExt name)
    {τArg τResp : RTy sig}
    (hArg : τArg.noEffFirstOrder (fun _ => true) = true)
    (hResp : τResp.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τResp) :
    Rel (valEffVarRel fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr τArg (.arr (.arr τResp (.tvar "Eff")) (.tvar "Eff")))
      (fun x k => ValEff.ext name (toVal x) (fun r => k (fromVal r)))
      (fun x k => ValEff.ext name (toVal x) (fun r => k (fromVal r))) := by
  intro x₁ x₂ hx k₁ k₂ hk
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (fun _ _ inner => inner) (fun _ => true)
      (fun _ _ _ _ _ _ hi => hi) hArg hx
  subst hEq
  have hkPoint : ∀ r : Val, k₁ (fromVal r) = k₂ (fromVal r) ∧
      UsesOnly allowedExt allowedRes (k₁ (fromVal r)) := by
    intro r
    have hRefl := valEff_rel_refl_of_noEff fallback
      (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a)
      (fun _ _ inner => inner) (fun _ _ _ _ hv => hv) hResp (fromVal r)
    exact (valEffVarRel_eff fallback _ _ _).mp (hk (fromVal r) (fromVal r) hRefl)
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine ⟨?_, .ext hAllowed (fun r => (hkPoint r).2)⟩
  exact congrArg (ValEff.ext name (toVal x₁)) (funext fun r => (hkPoint r).1)

theorem valCap_bind
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    {τVal : RTy sig} (hVal : τVal.noEffFirstOrder (fun _ => true) = true)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τVal) :
    Rel (valEffVarRel fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.tvar "Eff") (.arr (.arr τVal (.tvar "Eff")) (.tvar "Eff")))
      (fun m k => ValEff.bind m (fun v => k (fromVal v)))
      (fun m k => ValEff.bind m (fun v => k (fromVal v))) := by
  intro m₁ m₂ hm k₁ k₂ hk
  have hm' := (valEffVarRel_eff fallback _ _ _).mp hm
  have hkPoint : ∀ v : Val, k₁ (fromVal v) = k₂ (fromVal v) ∧
      UsesOnly allowedExt allowedRes (k₁ (fromVal v)) := by
    intro v
    have hRefl := valEff_rel_refl_of_noEff fallback
      (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a)
      (fun _ _ inner => inner) (fun _ _ _ _ hv => hv) hVal (fromVal v)
    exact (valEffVarRel_eff fallback _ _ _).mp (hk (fromVal v) (fromVal v) hRefl)
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine ⟨?_, .bind hm'.2 (fun v => (hkPoint v).2)⟩
  rw [hm'.1]
  exact congrArg (ValEff.bind m₂) (funext fun v => (hkPoint v).1)

theorem valCap_bracket
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (r : Res) (hAllowed : allowedRes r)
    {τArg τHandle : RTy sig}
    (hArg : τArg.noEffFirstOrder (fun _ => true) = true)
    (hHandle : τHandle.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τHandle) :
    Rel (valEffVarRel fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr τArg (.arr (.arr τHandle (.tvar "Eff")) (.tvar "Eff")))
      (fun x u => ValEff.bracket r (toVal x) (fun h => u (fromVal h)))
      (fun x u => ValEff.bracket r (toVal x) (fun h => u (fromVal h))) := by
  intro x₁ x₂ hx u₁ u₂ hu
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (fun _ _ inner => inner) (fun _ => true)
      (fun _ _ _ _ _ _ hi => hi) hArg hx
  subst hEq
  have huPoint : ∀ h : Val, u₁ (fromVal h) = u₂ (fromVal h) ∧
      UsesOnly allowedExt allowedRes (u₁ (fromVal h)) := by
    intro h
    have hRefl := valEff_rel_refl_of_noEff fallback
      (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a)
      (fun _ _ inner => inner) (fun _ _ _ _ hv => hv) hHandle (fromVal h)
    exact (valEffVarRel_eff fallback _ _ _).mp (hu (fromVal h) (fromVal h) hRefl)
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine ⟨?_, .bracket hAllowed (fun h => (huPoint h).2)⟩
  exact congrArg (ValEff.bracket r (toVal x₁)) (funext fun h => (huPoint h).1)

theorem valCap_parWith
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (combine : Val → Val → Val) :
    Rel (sig := sig) (valEffVarRel fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.tvar "Eff")))
      (fun e₁ e₂ => ValEff.par e₁ e₂ combine)
      (fun e₁ e₂ => ValEff.par e₁ e₂ combine) := by
  intro e₁ e₁' h1 e₂ e₂' h2
  have h1' := (valEffVarRel_eff fallback _ _ _).mp h1
  have h2' := (valEffVarRel_eff fallback _ _ _).mp h2
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine ⟨?_, .par h1'.2 h2'.2⟩
  rw [h1'.1, h2'.1]

theorem valCap_par
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    {τVal : RTy sig} (hVal : τVal.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τVal → Val)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τVal) :
    Rel (valEffVarRel fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.arr (.arr τVal (.arr τVal τVal)) (.tvar "Eff"))))
      (fun e₁ e₂ c => ValEff.par e₁ e₂ (fun a b => toVal (c (fromVal a) (fromVal b))))
      (fun e₁ e₂ c => ValEff.par e₁ e₂ (fun a b => toVal (c (fromVal a) (fromVal b)))) := by
  intro e₁ e₁' h1 e₂ e₂' h2 c₁ c₂ hc
  have h1' := (valEffVarRel_eff fallback _ _ _).mp h1
  have h2' := (valEffVarRel_eff fallback _ _ _).mp h2
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine ⟨?_, .par h1'.2 h2'.2⟩
  rw [h1'.1, h2'.1]
  apply congrArg (ValEff.par e₁' e₂')
  funext a b
  have hReflA := valEff_rel_refl_of_noEff fallback
    (fun x y => x = y ∧ UsesOnly allowedExt allowedRes x)
    (fun _ _ inner => inner) (fun _ _ _ _ hv => hv) hVal (fromVal a)
  have hReflB := valEff_rel_refl_of_noEff fallback
    (fun x y => x = y ∧ UsesOnly allowedExt allowedRes x)
    (fun _ _ inner => inner) (fun _ _ _ _ hv => hv) hVal (fromVal b)
  have hcEq : c₁ (fromVal a) (fromVal b) = c₂ (fromVal a) (fromVal b) :=
    valEff_rel_eq_of_noEff fallback _ (fun _ _ inner => inner) (fun _ => true)
      (fun _ _ _ _ _ _ hi => hi) hVal (hc (fromVal a) (fromVal a) hReflA (fromVal b) (fromVal b) hReflB)
  rw [hcEq]

/-! #### Zero-Boilerplate `ValCapEnvPreserves` Specializations for `.base b` and `.int` -/

theorem valCap_pure_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.base b) (.tvar "Eff")) ValEff.pure ValEff.pure :=
  valCap_pure fallback allowedExt allowedRes (τArg := .base b) rfl id

theorem valCap_fail_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.base b) (.tvar "Eff")) ValEff.fail ValEff.fail :=
  valCap_fail fallback allowedExt allowedRes (τArg := .base b) rfl id

theorem valCap_perform_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (name : Ext) (hAllowed : allowedExt name) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.base b) (.tvar "Eff")) (ValEff.perform name) (ValEff.perform name) :=
  valCap_perform fallback allowedExt allowedRes name hAllowed (τArg := .base b) rfl id

theorem valCap_perform_box_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (tag : Tag) (name : Ext) (hAllowed : allowedExt name) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.box tag (.base b)) (.tvar "Eff")) (ValEff.perform name) (ValEff.perform name) :=
  valCap_perform fallback allowedExt allowedRes name hAllowed (τArg := .box tag (.base b)) rfl id

theorem valCap_ext_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (name : Ext) (hAllowed : allowedExt name) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.base b) (.arr (.arr (.base b) (.tvar "Eff")) (.tvar "Eff")))
      (ValEff.ext name) (ValEff.ext name) :=
  valCap_ext fallback allowedExt allowedRes name hAllowed (τArg := .base b) (τResp := .base b) rfl rfl id id

theorem valCap_bind_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.tvar "Eff") (.arr (.arr (.base b) (.tvar "Eff")) (.tvar "Eff")))
      ValEff.bind ValEff.bind :=
  valCap_bind fallback allowedExt allowedRes (τVal := .base b) rfl id

theorem valCap_bracket_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (r : Res) (hAllowed : allowedRes r) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.base b) (.arr (.arr (.base b) (.tvar "Eff")) (.tvar "Eff")))
      (ValEff.bracket r) (ValEff.bracket r) :=
  valCap_bracket fallback allowedExt allowedRes r hAllowed (τArg := .base b) (τHandle := .base b) rfl rfl id id

theorem valCap_bracket_box_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (tag : Tag) (r : Res) (hAllowed : allowedRes r) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.box tag (.base b)) (.arr (.arr (.base b) (.tvar "Eff")) (.tvar "Eff")))
      (ValEff.bracket r) (ValEff.bracket r) :=
  valCap_bracket fallback allowedExt allowedRes r hAllowed
    (τArg := .box tag (.base b)) (τHandle := .base b) rfl rfl id id

theorem valCap_par_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.arr (.arr (.base b) (.arr (.base b) (.base b))) (.tvar "Eff"))))
      ValEff.par ValEff.par :=
  valCap_par fallback allowedExt allowedRes (τVal := .base b) rfl id id

theorem valCap_pure_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr .int (.tvar "Eff")) ValEff.pure ValEff.pure :=
  valCap_pure fallback allowedExt allowedRes (τArg := .int) rfl id

theorem valCap_fail_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr .int (.tvar "Eff")) ValEff.fail ValEff.fail :=
  valCap_fail fallback allowedExt allowedRes (τArg := .int) rfl id

theorem valCap_perform_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (name : Ext) (hAllowed : allowedExt name) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr .int (.tvar "Eff")) (ValEff.perform name) (ValEff.perform name) :=
  valCap_perform fallback allowedExt allowedRes name hAllowed (τArg := .int) rfl id

theorem valCap_perform_box_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (tag : Tag) (name : Ext) (hAllowed : allowedExt name) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.box tag .int) (.tvar "Eff")) (ValEff.perform name) (ValEff.perform name) :=
  valCap_perform fallback allowedExt allowedRes name hAllowed (τArg := .box tag .int) rfl id

theorem valCap_bind_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.tvar "Eff") (.arr (.arr .int (.tvar "Eff")) (.tvar "Eff")))
      ValEff.bind ValEff.bind :=
  valCap_bind fallback allowedExt allowedRes (τVal := .int) rfl id

theorem valCap_bracket_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (r : Res) (hAllowed : allowedRes r) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr .int (.arr (.arr .int (.tvar "Eff")) (.tvar "Eff")))
      (ValEff.bracket r) (ValEff.bracket r) :=
  valCap_bracket fallback allowedExt allowedRes r hAllowed (τArg := .int) (τHandle := .int) rfl rfl id id

theorem valCap_bracket_box_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop)
    (tag : Tag) (r : Res) (hAllowed : allowedRes r) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.box tag .int) (.arr (.arr .int (.tvar "Eff")) (.tvar "Eff")))
      (ValEff.bracket r) (ValEff.bracket r) :=
  valCap_bracket fallback allowedExt allowedRes r hAllowed
    (τArg := .box tag .int) (τHandle := .int) rfl rfl id id

theorem valCap_par_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (allowedExt : Ext → Prop) (allowedRes : Res → Prop) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (fun a b => a = b ∧ UsesOnly allowedExt allowedRes a))
      (fun _ _ inner => inner)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.arr (.arr .int (.arr .int .int)) (.tvar "Eff"))))
      ValEff.par ValEff.par :=
  valCap_par fallback allowedExt allowedRes (τVal := .int) rfl id id

/-! ## 4. Relational Trace Non-Interference (`ValEffRel`) & `Secret` Bridge -/

/-- Structural relational equivalence on `ValEff` trees: observable external calls (`extObs`)
    and observable resource acquisitions (`resObs`) receive equal arguments, while non-observable
    calls/acquisitions may receive arbitrary (e.g. secret-dependent) arguments. -/
inductive ValEffRel {Ext Res Val : Type}
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop) :
    ValEff Ext Res Val → ValEff Ext Res Val → Prop where
  | pure {v₁ v₂} :
      valRel v₁ v₂ →
      ValEffRel extObs resObs valRel (.pure v₁) (.pure v₂)
  | fail {r₁ r₂} :
      valRel r₁ r₂ →
      ValEffRel extObs resObs valRel (.fail r₁) (.fail r₂)
  | ext {name arg₁ arg₂ k₁ k₂} :
      (extObs name → arg₁ = arg₂) →
      (∀ resp, ValEffRel extObs resObs valRel (k₁ resp) (k₂ resp)) →
      ValEffRel extObs resObs valRel (.ext name arg₁ k₁) (.ext name arg₂ k₂)
  | bind {m₁ m₂ k₁ k₂} :
      ValEffRel extObs resObs valRel m₁ m₂ →
      (∀ v₁ v₂, valRel v₁ v₂ → ValEffRel extObs resObs valRel (k₁ v₁) (k₂ v₂)) →
      ValEffRel extObs resObs valRel (.bind m₁ k₁) (.bind m₂ k₂)
  | bracket {r acqArg₁ acqArg₂ use₁ use₂} :
      (resObs r → acqArg₁ = acqArg₂) →
      (∀ h, ValEffRel extObs resObs valRel (use₁ h) (use₂ h)) →
      ValEffRel extObs resObs valRel (.bracket r acqArg₁ use₁) (.bracket r acqArg₂ use₂)
  | par {e₁ e₁' e₂ e₂' combine₁ combine₂} :
      ValEffRel extObs resObs valRel e₁ e₁' →
      ValEffRel extObs resObs valRel e₂ e₂' →
      (∀ a₁ a₂ b₁ b₂, valRel a₁ a₂ → valRel b₁ b₂ →
        valRel (combine₁ a₁ b₁) (combine₂ a₂ b₂)) →
      ValEffRel extObs resObs valRel (.par e₁ e₂ combine₁) (.par e₁' e₂' combine₂)

theorem ValEffRel.perform_obs {Ext Res Val : Type}
    {extObs : Ext → Prop} {resObs : Res → Prop} {valRel : Val → Val → Prop}
    (hRefl : ∀ v, valRel v v) {name : Ext} {arg : Val} :
    ValEffRel extObs resObs valRel (.perform name arg) (.perform name arg) :=
  .ext (fun _ => rfl) (fun resp => .pure (hRefl resp))

theorem ValEffRel.perform_secret {Ext Res Val : Type}
    {extObs : Ext → Prop} {resObs : Res → Prop} {valRel : Val → Val → Prop}
    (hRefl : ∀ v, valRel v v) {name : Ext} (hSecret : ¬ extObs name) (arg₁ arg₂ : Val) :
    ValEffRel extObs resObs valRel (.perform name arg₁) (.perform name arg₂) :=
  .ext (fun hObs => absurd hObs hSecret) (fun resp => .pure (hRefl resp))

/-- Generalization of `respectsRel_negSet` to an arbitrary type-variable relation `Rvar`:
    any term in module `m` that cannot eliminate any tag in `isSecretTag` respects
    `NegBoxRelSet isSecretTag`. -/
theorem respectsRel_neg_box_set {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type}
    (Rvar : ∀ x, ρ x → ρ x → Prop)
    (isSecretTag : Tag → Prop)
    (hNoElim : ∀ tag, isSecretTag tag → pol.canElim tag m = false)
    {Γ τ} (e : Term sig pol m Γ τ) :
    RespectsRel Rvar (NegBoxRelSet (ρ := ρ) isSecretTag) e :=
  AllGates.intro
    (fun _ _ _ _ _ _ hrel => Or.inr hrel)
    (fun _ _ _ _ _ hrel _ _ => Or.inr hrel)
    (fun tag hA _ _ _ _ hrel =>
      match hrel with
      | Or.inl hS => by rw [hNoElim tag hS] at hA; cases hA
      | Or.inr hinner => hinner)
    e

/-- Parametric `Secret` non-interference for `ValEff`:
    any `Boundary.Term` in module `m` unable to eliminate `isSecretTag` maps `NegBoxRelSet`-related
    environments to `ValEffRel`-related effect trees without AST inspection. -/
theorem valEff_parametric_secret_noninterference
    {sig : PrimSig} {Ext Res Val : Type} {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy sig)}
    (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (hNoElim : ∀ tag, isSecretTag tag → pol.canElim tag m = false)
    (build : Term sig pol m Γ (.tvar "Eff"))
    (γ₁ γ₂ : SemEnv (valEffTypeEnv Ext Res Val fallback) Γ)
    (hEnv : RelEnv (valEffVarRel fallback (ValEffRel extObs resObs valRel))
              (NegBoxRelSet isSecretTag) γ₁ γ₂) :
    ValEffRel extObs resObs valRel
      (denote (ρ := valEffTypeEnv Ext Res Val fallback) build γ₁)
      (denote (ρ := valEffTypeEnv Ext Res Val fallback) build γ₂) := by
  have hResp := respectsRel_neg_box_set
    (valEffVarRel fallback (ValEffRel extObs resObs valRel)) isSecretTag hNoElim build
  have hOut := fundamental_theorem
    (valEffVarRel fallback (ValEffRel extObs resObs valRel))
    (NegBoxRelSet isSecretTag) build hResp γ₁ γ₂ hEnv
  exact (valEffVarRel_eff fallback (ValEffRel extObs resObs valRel) _ _).mp hOut

/-! #### Generic `ValEffRel` Combinator Preservation Lemmas -/

private theorem negBoxRelSet_eq_of_noSecret {sig : PrimSig} {ρ : String → Type}
    (isSecretTag : Tag → Prop) (pubTag : Tag → Bool)
    (hPub : ∀ tag, pubTag tag = true → ¬ isSecretTag tag) :
    ∀ tag (a : RTy sig) inner (v₁ v₂ : SemTy ρ a),
      pubTag tag = true → NegBoxRelSet isSecretTag tag a inner v₁ v₂ → inner v₁ v₂ := by
  intro tag _ _ _ _ hp hbox
  rcases hbox with hS | hinner
  · exact absurd hS (hPub tag hp)
  · exact hinner

theorem valEffRel_pure
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (hRefl : ∀ v, valRel v v)
    (pubTag : Tag → Bool) (hPub : ∀ tag, pubTag tag = true → ¬ isSecretTag tag)
    {τArg : RTy sig} (hArg : τArg.noEffFirstOrder pubTag = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr τArg (.tvar "Eff"))
      (fun x => ValEff.pure (toVal x))
      (fun x => ValEff.pure (toVal x)) := by
  intro x₁ x₂ hx
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (NegBoxRelSet isSecretTag) pubTag
      (negBoxRelSet_eq_of_noSecret isSecretTag pubTag hPub) hArg hx
  subst hEq
  exact (valEffVarRel_eff fallback _ _ _).mpr (.pure (hRefl (toVal x₁)))

theorem valEffRel_fail
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (hRefl : ∀ v, valRel v v)
    (pubTag : Tag → Bool) (hPub : ∀ tag, pubTag tag = true → ¬ isSecretTag tag)
    {τArg : RTy sig} (hArg : τArg.noEffFirstOrder pubTag = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr τArg (.tvar "Eff"))
      (fun x => ValEff.fail (toVal x))
      (fun x => ValEff.fail (toVal x)) := by
  intro x₁ x₂ hx
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (NegBoxRelSet isSecretTag) pubTag
      (negBoxRelSet_eq_of_noSecret isSecretTag pubTag hPub) hArg hx
  subst hEq
  exact (valEffVarRel_eff fallback _ _ _).mpr (.fail (hRefl (toVal x₁)))

/-- Observable (or general) `perform` combinator preservation: arguments from a non-secret
    first-order type `τArg` are equal, satisfying `ValEffRel.ext`. -/
theorem valEffRel_perform_obs
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (hRefl : ∀ v, valRel v v)
    (name : Ext)
    (pubTag : Tag → Bool) (hPub : ∀ tag, pubTag tag = true → ¬ isSecretTag tag)
    {τArg : RTy sig} (hArg : τArg.noEffFirstOrder pubTag = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr τArg (.tvar "Eff"))
      (fun x => ValEff.perform name (toVal x))
      (fun x => ValEff.perform name (toVal x)) := by
  intro x₁ x₂ hx
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (NegBoxRelSet isSecretTag) pubTag
      (negBoxRelSet_eq_of_noSecret isSecretTag pubTag hPub) hArg hx
  subst hEq
  exact (valEffVarRel_eff fallback _ _ _).mpr (.perform_obs hRefl)

/-- Secret-accepting `perform` combinator preservation (`¬ extObs name`): accepts arbitrary
    arguments of ANY `τArg` (including `.box secretTag _` or pairs containing secrets). -/
theorem valEffRel_perform_secret
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (hRefl : ∀ v, valRel v v)
    (name : Ext) (hSecret : ¬ extObs name)
    (τArg : RTy sig)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr τArg (.tvar "Eff"))
      (fun x => ValEff.perform name (toVal x))
      (fun x => ValEff.perform name (toVal x)) := by
  intro x₁ x₂ _
  exact (valEffVarRel_eff fallback _ _ _).mpr (.perform_secret hRefl hSecret (toVal x₁) (toVal x₂))

theorem valEffRel_ext_obs
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (name : Ext)
    (pubTag : Tag → Bool) (hPub : ∀ tag, pubTag tag = true → ¬ isSecretTag tag)
    {τArg τResp : RTy sig}
    (hArg : τArg.noEffFirstOrder pubTag = true)
    (hResp : τResp.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τResp) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr τArg (.arr (.arr τResp (.tvar "Eff")) (.tvar "Eff")))
      (fun x k => ValEff.ext name (toVal x) (fun r => k (fromVal r)))
      (fun x k => ValEff.ext name (toVal x) (fun r => k (fromVal r))) := by
  intro x₁ x₂ hx k₁ k₂ hk
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (NegBoxRelSet isSecretTag) pubTag
      (negBoxRelSet_eq_of_noSecret isSecretTag pubTag hPub) hArg hx
  subst hEq
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine .ext (fun _ => rfl) (fun resp => ?_)
  have hRefl := valEff_rel_refl_of_noEff fallback (ValEffRel extObs resObs valRel)
    (NegBoxRelSet isSecretTag) (fun _ _ _ _ hv => Or.inr hv) hResp (fromVal resp)
  exact (valEffVarRel_eff fallback _ _ _).mp (hk (fromVal resp) (fromVal resp) hRefl)

theorem valEffRel_ext_secret
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (name : Ext) (hSecret : ¬ extObs name)
    (τArg : RTy sig) {τResp : RTy sig}
    (hResp : τResp.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τResp) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr τArg (.arr (.arr τResp (.tvar "Eff")) (.tvar "Eff")))
      (fun x k => ValEff.ext name (toVal x) (fun r => k (fromVal r)))
      (fun x k => ValEff.ext name (toVal x) (fun r => k (fromVal r))) := by
  intro _ _ _ k₁ k₂ hk
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine .ext (fun hObs => absurd hObs hSecret) (fun resp => ?_)
  have hRefl := valEff_rel_refl_of_noEff fallback (ValEffRel extObs resObs valRel)
    (NegBoxRelSet isSecretTag) (fun _ _ _ _ hv => Or.inr hv) hResp (fromVal resp)
  exact (valEffVarRel_eff fallback _ _ _).mp (hk (fromVal resp) (fromVal resp) hRefl)

theorem valEffRel_bind
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    {τVal : RTy sig}
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τVal)
    (hValToRel : ∀ v₁ v₂, valRel v₁ v₂ →
      Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
        (NegBoxRelSet isSecretTag) τVal (fromVal v₁) (fromVal v₂)) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.arr τVal (.tvar "Eff")) (.tvar "Eff")))
      (fun m k => ValEff.bind m (fun v => k (fromVal v)))
      (fun m k => ValEff.bind m (fun v => k (fromVal v))) := by
  intro m₁ m₂ hm k₁ k₂ hk
  have hm' := (valEffVarRel_eff fallback _ _ _).mp hm
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine .bind hm' (fun v₁ v₂ hv => ?_)
  exact (valEffVarRel_eff fallback _ _ _).mp (hk (fromVal v₁) (fromVal v₂) (hValToRel v₁ v₂ hv))

theorem valEffRel_bind_eq
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop)
    {τVal : RTy sig} (hVal : τVal.noEffFirstOrder (fun _ => true) = true)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τVal) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs Eq))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.arr τVal (.tvar "Eff")) (.tvar "Eff")))
      (fun m k => ValEff.bind m (fun v => k (fromVal v)))
      (fun m k => ValEff.bind m (fun v => k (fromVal v))) :=
  valEffRel_bind fallback isSecretTag extObs resObs Eq fromVal (fun v₁ v₂ hv => by
    subst hv
    exact valEff_rel_refl_of_noEff fallback (ValEffRel extObs resObs Eq)
      (NegBoxRelSet isSecretTag) (fun _ _ _ _ h => Or.inr h) hVal (fromVal v₁))

theorem valEffRel_bracket_obs
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (r : Res)
    (pubTag : Tag → Bool) (hPub : ∀ tag, pubTag tag = true → ¬ isSecretTag tag)
    {τArg τHandle : RTy sig}
    (hArg : τArg.noEffFirstOrder pubTag = true)
    (hHandle : τHandle.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τHandle) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr τArg (.arr (.arr τHandle (.tvar "Eff")) (.tvar "Eff")))
      (fun x u => ValEff.bracket r (toVal x) (fun h => u (fromVal h)))
      (fun x u => ValEff.bracket r (toVal x) (fun h => u (fromVal h))) := by
  intro x₁ x₂ hx u₁ u₂ hu
  have hEq : x₁ = x₂ :=
    valEff_rel_eq_of_noEff fallback _ (NegBoxRelSet isSecretTag) pubTag
      (negBoxRelSet_eq_of_noSecret isSecretTag pubTag hPub) hArg hx
  subst hEq
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine .bracket (fun _ => rfl) (fun h => ?_)
  have hRefl := valEff_rel_refl_of_noEff fallback (ValEffRel extObs resObs valRel)
    (NegBoxRelSet isSecretTag) (fun _ _ _ _ hv => Or.inr hv) hHandle (fromVal h)
  exact (valEffVarRel_eff fallback _ _ _).mp (hu (fromVal h) (fromVal h) hRefl)

/-- Secret-accepting `bracket` combinator preservation (`¬ resObs r`): accepts arbitrary
    acquisition arguments of ANY `τArg` (including `.box secretTag _`). -/
theorem valEffRel_bracket_secret
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (r : Res) (hSecret : ¬ resObs r)
    (τArg : RTy sig) {τHandle : RTy sig}
    (hHandle : τHandle.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τArg → Val)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τHandle) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr τArg (.arr (.arr τHandle (.tvar "Eff")) (.tvar "Eff")))
      (fun x u => ValEff.bracket r (toVal x) (fun h => u (fromVal h)))
      (fun x u => ValEff.bracket r (toVal x) (fun h => u (fromVal h))) := by
  intro _ _ _ u₁ u₂ hu
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine .bracket (fun hObs => absurd hObs hSecret) (fun h => ?_)
  have hRefl := valEff_rel_refl_of_noEff fallback (ValEffRel extObs resObs valRel)
    (NegBoxRelSet isSecretTag) (fun _ _ _ _ hv => Or.inr hv) hHandle (fromVal h)
  exact (valEffVarRel_eff fallback _ _ _).mp (hu (fromVal h) (fromVal h) hRefl)

theorem valEffRel_parWith
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    (combine : Val → Val → Val)
    (hComb : ∀ a₁ a₂ b₁ b₂, valRel a₁ a₂ → valRel b₁ b₂ → valRel (combine a₁ b₁) (combine a₂ b₂)) :
    Rel (sig := sig) (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.tvar "Eff")))
      (fun e₁ e₂ => ValEff.par e₁ e₂ combine)
      (fun e₁ e₂ => ValEff.par e₁ e₂ combine) := by
  intro e₁ e₁' h1 e₂ e₂' h2
  have h1' := (valEffVarRel_eff fallback _ _ _).mp h1
  have h2' := (valEffVarRel_eff fallback _ _ _).mp h2
  exact (valEffVarRel_eff fallback _ _ _).mpr (.par h1' h2' hComb)

theorem valEffRel_parWith_eq
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop)
    (combine : Val → Val → Val) :
    Rel (sig := sig) (valEffVarRel fallback (ValEffRel extObs resObs Eq))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.tvar "Eff")))
      (fun e₁ e₂ => ValEff.par e₁ e₂ combine)
      (fun e₁ e₂ => ValEff.par e₁ e₂ combine) :=
  valEffRel_parWith fallback isSecretTag extObs resObs Eq combine (fun _ _ _ _ ha hb => by
    rw [ha, hb])

theorem valEffRel_par
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Val → Val → Prop)
    {τVal : RTy sig}
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τVal → Val)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τVal)
    (hValToRel : ∀ v₁ v₂, valRel v₁ v₂ →
      Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
        (NegBoxRelSet isSecretTag) τVal (fromVal v₁) (fromVal v₂))
    (hRelToVal : ∀ x₁ x₂,
      Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
        (NegBoxRelSet isSecretTag) τVal x₁ x₂ → valRel (toVal x₁) (toVal x₂)) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.arr (.arr τVal (.arr τVal τVal)) (.tvar "Eff"))))
      (fun e₁ e₂ c => ValEff.par e₁ e₂ (fun a b => toVal (c (fromVal a) (fromVal b))))
      (fun e₁ e₂ c => ValEff.par e₁ e₂ (fun a b => toVal (c (fromVal a) (fromVal b)))) := by
  intro e₁ e₁' h1 e₂ e₂' h2 c₁ c₂ hc
  have h1' := (valEffVarRel_eff fallback _ _ _).mp h1
  have h2' := (valEffVarRel_eff fallback _ _ _).mp h2
  apply (valEffVarRel_eff fallback _ _ _).mpr
  refine .par h1' h2' (fun a₁ a₂ b₁ b₂ ha hb => ?_)
  exact hRelToVal _ _ (hc (fromVal a₁) (fromVal a₂) (hValToRel a₁ a₂ ha)
                          (fromVal b₁) (fromVal b₂) (hValToRel b₁ b₂ hb))

theorem valEffRel_par_eq
    {sig : PrimSig} {Ext Res Val : Type} (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop)
    (pubTag : Tag → Bool) (hPub : ∀ tag, pubTag tag = true → ¬ isSecretTag tag)
    {τVal : RTy sig}
    (hValPub : τVal.noEffFirstOrder pubTag = true)
    (hValRefl : τVal.noEffFirstOrder (fun _ => true) = true)
    (toVal : SemTy (valEffTypeEnv Ext Res Val fallback) τVal → Val)
    (fromVal : Val → SemTy (valEffTypeEnv Ext Res Val fallback) τVal) :
    Rel (valEffVarRel fallback (ValEffRel extObs resObs Eq))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.arr (.arr τVal (.arr τVal τVal)) (.tvar "Eff"))))
      (fun e₁ e₂ c => ValEff.par e₁ e₂ (fun a b => toVal (c (fromVal a) (fromVal b))))
      (fun e₁ e₂ c => ValEff.par e₁ e₂ (fun a b => toVal (c (fromVal a) (fromVal b)))) :=
  valEffRel_par fallback isSecretTag extObs resObs Eq toVal fromVal
    (fun v₁ v₂ hv => by
      subst hv
      exact valEff_rel_refl_of_noEff fallback (ValEffRel extObs resObs Eq)
        (NegBoxRelSet isSecretTag) (fun _ _ _ _ h => Or.inr h) hValRefl (fromVal v₁))
    (fun x₁ x₂ hx => congrArg toVal
      (valEff_rel_eq_of_noEff fallback _ (NegBoxRelSet isSecretTag) pubTag
        (negBoxRelSet_eq_of_noSecret isSecretTag pubTag hPub) hValPub hx))

/-! #### Zero-Boilerplate `ValEffRel` Specializations for `.base b` and `.int` -/

theorem valEffRel_pure_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : sig.Sem b → sig.Sem b → Prop)
    (hRefl : ∀ v, valRel v v) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.base b) (.tvar "Eff")) ValEff.pure ValEff.pure :=
  valEffRel_pure fallback isSecretTag extObs resObs valRel hRefl
    (fun _ => false) (fun _ h => by cases h) (τArg := .base b) rfl id

theorem valEffRel_fail_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : sig.Sem b → sig.Sem b → Prop)
    (hRefl : ∀ v, valRel v v) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.base b) (.tvar "Eff")) ValEff.fail ValEff.fail :=
  valEffRel_fail fallback isSecretTag extObs resObs valRel hRefl
    (fun _ => false) (fun _ h => by cases h) (τArg := .base b) rfl id

theorem valEffRel_perform_obs_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : sig.Sem b → sig.Sem b → Prop)
    (hRefl : ∀ v, valRel v v) (name : Ext) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.base b) (.tvar "Eff")) (ValEff.perform name) (ValEff.perform name) :=
  valEffRel_perform_obs fallback isSecretTag extObs resObs valRel hRefl name
    (fun _ => false) (fun _ h => by cases h) (τArg := .base b) rfl id

theorem valEffRel_perform_secret_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : sig.Sem b → sig.Sem b → Prop)
    (hRefl : ∀ v, valRel v v) (tag : Tag) (name : Ext) (hSecret : ¬ extObs name) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.box tag (.base b)) (.tvar "Eff")) (ValEff.perform name) (ValEff.perform name) :=
  valEffRel_perform_secret fallback isSecretTag extObs resObs valRel hRefl name hSecret
    (.box tag (.base b)) id

theorem valEffRel_bind_eq_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (ValEffRel extObs resObs Eq))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.arr (.base b) (.tvar "Eff")) (.tvar "Eff")))
      ValEff.bind ValEff.bind :=
  valEffRel_bind_eq fallback isSecretTag extObs resObs (τVal := .base b) rfl id

theorem valEffRel_bracket_obs_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : sig.Sem b → sig.Sem b → Prop)
    (r : Res) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.base b) (.arr (.arr (.base b) (.tvar "Eff")) (.tvar "Eff")))
      (ValEff.bracket r) (ValEff.bracket r) :=
  valEffRel_bracket_obs fallback isSecretTag extObs resObs valRel r
    (fun _ => false) (fun _ h => by cases h) (τArg := .base b) (τHandle := .base b) rfl rfl id id

theorem valEffRel_bracket_secret_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : sig.Sem b → sig.Sem b → Prop)
    (tag : Tag) (r : Res) (hSecret : ¬ resObs r) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.box tag (.base b)) (.arr (.arr (.base b) (.tvar "Eff")) (.tvar "Eff")))
      (ValEff.bracket r) (ValEff.bracket r) :=
  valEffRel_bracket_secret fallback isSecretTag extObs resObs valRel r hSecret
    (.box tag (.base b)) (τHandle := .base b) rfl id id

theorem valEffRel_par_eq_base {sig : PrimSig} {Ext Res : Type} {b : sig.Base}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) :
    Rel (valEffVarRel (Val := sig.Sem b) fallback (ValEffRel extObs resObs Eq))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.arr (.arr (.base b) (.arr (.base b) (.base b))) (.tvar "Eff"))))
      ValEff.par ValEff.par :=
  valEffRel_par_eq fallback isSecretTag extObs resObs
    (fun _ => false) (fun _ h => by cases h) (τVal := .base b) rfl rfl id id

theorem valEffRel_pure_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Int → Int → Prop)
    (hRefl : ∀ v, valRel v v) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr .int (.tvar "Eff")) ValEff.pure ValEff.pure :=
  valEffRel_pure fallback isSecretTag extObs resObs valRel hRefl
    (fun _ => false) (fun _ h => by cases h) (τArg := .int) rfl id

theorem valEffRel_fail_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Int → Int → Prop)
    (hRefl : ∀ v, valRel v v) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr .int (.tvar "Eff")) ValEff.fail ValEff.fail :=
  valEffRel_fail fallback isSecretTag extObs resObs valRel hRefl
    (fun _ => false) (fun _ h => by cases h) (τArg := .int) rfl id

theorem valEffRel_perform_obs_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Int → Int → Prop)
    (hRefl : ∀ v, valRel v v) (name : Ext) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr .int (.tvar "Eff")) (ValEff.perform name) (ValEff.perform name) :=
  valEffRel_perform_obs fallback isSecretTag extObs resObs valRel hRefl name
    (fun _ => false) (fun _ h => by cases h) (τArg := .int) rfl id

theorem valEffRel_perform_secret_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Int → Int → Prop)
    (hRefl : ∀ v, valRel v v) (tag : Tag) (name : Ext) (hSecret : ¬ extObs name) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.box tag .int) (.tvar "Eff")) (ValEff.perform name) (ValEff.perform name) :=
  valEffRel_perform_secret fallback isSecretTag extObs resObs valRel hRefl name hSecret
    (.box tag .int) id

theorem valEffRel_bind_eq_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (ValEffRel extObs resObs Eq))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.arr .int (.tvar "Eff")) (.tvar "Eff")))
      ValEff.bind ValEff.bind :=
  valEffRel_bind_eq fallback isSecretTag extObs resObs (τVal := .int) rfl id

theorem valEffRel_bracket_obs_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Int → Int → Prop)
    (r : Res) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr .int (.arr (.arr .int (.tvar "Eff")) (.tvar "Eff")))
      (ValEff.bracket r) (ValEff.bracket r) :=
  valEffRel_bracket_obs fallback isSecretTag extObs resObs valRel r
    (fun _ => false) (fun _ h => by cases h) (τArg := .int) (τHandle := .int) rfl rfl id id

theorem valEffRel_bracket_secret_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) (valRel : Int → Int → Prop)
    (tag : Tag) (r : Res) (hSecret : ¬ resObs r) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (ValEffRel extObs resObs valRel))
      (NegBoxRelSet isSecretTag)
      (.arr (.box tag .int) (.arr (.arr .int (.tvar "Eff")) (.tvar "Eff")))
      (ValEff.bracket r) (ValEff.bracket r) :=
  valEffRel_bracket_secret fallback isSecretTag extObs resObs valRel r hSecret
    (.box tag .int) (τHandle := .int) rfl id id

theorem valEffRel_par_eq_int {sig : PrimSig} {Ext Res : Type}
    (fallback : String → Type) (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop) :
    Rel (sig := sig) (valEffVarRel (Val := Int) fallback (ValEffRel extObs resObs Eq))
      (NegBoxRelSet isSecretTag)
      (.arr (.tvar "Eff") (.arr (.tvar "Eff") (.arr (.arr .int (.arr .int .int)) (.tvar "Eff"))))
      ValEff.par ValEff.par :=
  valEffRel_par_eq fallback isSecretTag extObs resObs
    (fun _ => false) (fun _ h => by cases h) (τVal := .int) rfl rfl id id

/-! ## 5. Computable Scripted Runner (`runScriptedValEff`) + Soundness & Observable Agreement -/

/-- Total, structurally-recursive deterministic scripted runner for `ValEff`.
    Evaluates `par` sequentially (left then right), returning `.ok (combine v₁ v₂)` when both
    branches succeed and the first error/cancellation otherwise. -/
def runScriptedValEff {Ext Res Val : Type}
    (extH : Ext → Val → Except Val Val)
    (resH : Res → Val → Except Val Val) :
    ValEff Ext Res Val → ValOutcome Val × List (ValEvent Ext Res Val)
  | .pure v => (.ok v, [])
  | .fail r => (.err r, [])
  | .ext name arg k =>
      match extH name arg with
      | .error reason => (.err reason, [])
      | .ok resp =>
          let res := runScriptedValEff extH resH (k resp)
          (res.1, .ext name arg resp :: res.2)
  | .bind m k =>
      let res₁ := runScriptedValEff extH resH m
      match res₁.1 with
      | .ok v =>
          let res₂ := runScriptedValEff extH resH (k v)
          (res₂.1, res₁.2 ++ res₂.2)
      | .err r => (.err r, res₁.2)
      | .cancelled => (.cancelled, res₁.2)
  | .bracket r acqArg use =>
      match resH r acqArg with
      | .error reason => (.err reason, [])
      | .ok h =>
          let res := runScriptedValEff extH resH (use h)
          (res.1, [.acquire r h] ++ res.2 ++ [.release r h])
  | .par e₁ e₂ combine =>
      let res₁ := runScriptedValEff extH resH e₁
      let res₂ := runScriptedValEff extH resH e₂
      let out := match res₁.1, res₂.1 with
        | .ok v₁, .ok v₂ => .ok (combine v₁ v₂)
        | .err r, _      => .err r
        | _, .err r      => .err r
        | .cancelled, _  => .cancelled
        | _, .cancelled  => .cancelled
      (out, res₁.2 ++ res₂.2)

/-- Soundness of `runScriptedValEff` against the big-step semantics `ValExec`. -/
theorem runScriptedValEff_exec {Ext Res Val : Type}
    (extH : Ext → Val → Except Val Val)
    (resH : Res → Val → Except Val Val) :
    ∀ (prog : ValEff Ext Res Val),
      ValExec prog (runScriptedValEff extH resH prog).1 (runScriptedValEff extH resH prog).2
  | .pure _ => .pure_ok
  | .fail _ => .fail_err
  | .ext name arg k => by
      rw [runScriptedValEff]
      cases h : extH name arg with
      | error reason => exact .ext_err
      | ok resp => exact .ext_run (runScriptedValEff_exec extH resH (k resp))
  | .bind m k => by
      rw [runScriptedValEff]
      have hm := runScriptedValEff_exec extH resH m
      cases h1 : (runScriptedValEff extH resH m).1 with
      | ok v =>
        rw [h1] at hm
        exact .bind_ok hm (runScriptedValEff_exec extH resH (k v))
      | err r =>
        rw [h1] at hm
        exact .bind_stop (fun _ h => by cases h) hm
      | cancelled =>
        rw [h1] at hm
        exact .bind_stop (fun _ h => by cases h) hm
  | .bracket r acqArg use => by
      rw [runScriptedValEff]
      cases h : resH r acqArg with
      | error reason => exact .bracket_acq_fail
      | ok handle => exact .bracket_run (runScriptedValEff_exec extH resH (use handle))
  | .par e₁ e₂ combine => by
      rw [runScriptedValEff]
      have h1 := runScriptedValEff_exec extH resH e₁
      have h2 := runScriptedValEff_exec extH resH e₂
      have hint := interleave_append
        (runScriptedValEff extH resH e₁).2 (runScriptedValEff extH resH e₂).2
      cases ho1 : (runScriptedValEff extH resH e₁).1 <;>
        cases ho2 : (runScriptedValEff extH resH e₂).1 <;>
        rw [ho1] at h1 <;> rw [ho2] at h2
      · exact .par_join_ok h1 h2 hint
      · exact .par_join_nonok h1 h2 hint (Or.inr (fun _ h => by cases h)) (fun _ h => by cases h)
      · exact .par_join_nonok h1 h2 hint (Or.inr (fun _ h => by cases h)) (fun _ h => by cases h)
      · exact .par_join_nonok h1 h2 hint (Or.inl (fun _ h => by cases h)) (fun _ h => by cases h)
      · exact .par_join_nonok h1 h2 hint (Or.inl (fun _ h => by cases h)) (fun _ h => by cases h)
      · exact .par_join_nonok h1 h2 hint (Or.inl (fun _ h => by cases h)) (fun _ h => by cases h)
      · exact .par_join_nonok h1 h2 hint (Or.inl (fun _ h => by cases h)) (fun _ h => by cases h)
      · exact .par_join_nonok h1 h2 hint (Or.inl (fun _ h => by cases h)) (fun _ h => by cases h)
      · exact .par_join_nonok h1 h2 hint (Or.inl (fun _ h => by cases h)) (fun _ h => by cases h)

/-- Every scripted run produces a balanced, prefix-safe trace. -/
theorem runScriptedValEff_balanced {Ext Res Val : Type}
    [DecidableEq Ext] [DecidableEq Res] [DecidableEq Val]
    (extH : Ext → Val → Except Val Val)
    (resH : Res → Val → Except Val Val)
    (prog : ValEff Ext Res Val) :
    ValBalanced (runScriptedValEff extH resH prog).2 ∧
    ValPrefixSafe (runScriptedValEff extH resH prog).2 :=
  valEff_resource_conservation (runScriptedValEff_exec extH resH prog)

/-- Every scripted run of a `UsesOnly` effect emits only allowed external calls and resources. -/
theorem runScriptedValEff_usesOnly {Ext Res Val : Type}
    {allowedExt : Ext → Prop} {allowedRes : Res → Prop}
    (extH : Ext → Val → Except Val Val)
    (resH : Res → Val → Except Val Val)
    {prog : ValEff Ext Res Val}
    (hUses : UsesOnly allowedExt allowedRes prog) :
    let tr := (runScriptedValEff extH resH prog).2
    (∀ name arg resp, ValEvent.ext name arg resp ∈ tr → allowedExt name) ∧
    (∀ r h, ValEvent.acquire r h ∈ tr → allowedRes r) ∧
    (∀ r h, ValEvent.release r h ∈ tr → allowedRes r) :=
  valEff_usesOnly_exec hUses (runScriptedValEff_exec extH resH prog)

/-- Relational lifting of `valRel` to `ValOutcome`. -/
inductive ValOutcomeRel {Val : Type} (valRel : Val → Val → Prop) :
    ValOutcome Val → ValOutcome Val → Prop where
  | ok        {v₁ v₂} : valRel v₁ v₂ → ValOutcomeRel valRel (.ok v₁) (.ok v₂)
  | err       {r₁ r₂} : valRel r₁ r₂ → ValOutcomeRel valRel (.err r₁) (.err r₂)
  | cancelled         : ValOutcomeRel valRel .cancelled .cancelled

theorem valOutcomeRel_eq_iff {Val : Type} {o₁ o₂ : ValOutcome Val} :
    ValOutcomeRel Eq o₁ o₂ ↔ o₁ = o₂ := by
  constructor
  · intro h; cases h with
    | ok hv => rw [hv]
    | err hr => rw [hr]
    | cancelled => rfl
  · intro h; subst h; cases o₁ with
    | ok _ => exact .ok rfl
    | err _ => exact .err rfl
    | cancelled => exact .cancelled

/-- Observability predicate on runtime events. -/
def valEventIsObs {Ext Res Val : Type}
    (extObs : Ext → Prop) (resObs : Res → Prop) : ValEvent Ext Res Val → Prop
  | .ext name _ _  => extObs name
  | .acquire r _   => resObs r
  | .release r _   => resObs r

instance {Ext Res Val : Type}
    (extObs : Ext → Prop) (resObs : Res → Prop)
    [DecidablePred extObs] [DecidablePred resObs] :
    DecidablePred (valEventIsObs (Val := Val) extObs resObs) := fun ev =>
  match ev with
  | .ext name _ _ => inferInstanceAs (Decidable (extObs name))
  | .acquire r _  => inferInstanceAs (Decidable (resObs r))
  | .release r _  => inferInstanceAs (Decidable (resObs r))

/-- Computable observable projection filtering a trace to `extObs` / `resObs` events. -/
def projectObsTrace {Ext Res Val : Type}
    (extObs : Ext → Prop) (resObs : Res → Prop)
    [DecidablePred extObs] [DecidablePred resObs]
    (tr : List (ValEvent Ext Res Val)) : List (ValEvent Ext Res Val) :=
  tr.filter (fun ev => decide (valEventIsObs extObs resObs ev))

/-- Event view with non-observable `.ext` arguments erased to `none` while retaining full
    control-flow, call names, responses, and resource acquire/release structure. -/
inductive ObsValEvent (Ext Res Val : Type) where
  | ext     (name : Ext) (arg : Option Val) (resp : Val)
  | acquire (r : Res) (handle : Val)
  | release (r : Res) (handle : Val)
  deriving DecidableEq, Repr

/-- Erase the argument of a non-observable `.ext` event while leaving observable events intact. -/
def eraseSecretEvent {Ext Res Val : Type}
    (extObs : Ext → Prop) [DecidablePred extObs] :
    ValEvent Ext Res Val → ObsValEvent Ext Res Val
  | .ext name arg resp =>
      if extObs name then .ext name (some arg) resp else .ext name none resp
  | .acquire r h => .acquire r h
  | .release r h => .release r h

/-- Computable secret-argument erasure over a full runtime trace. -/
def eraseSecretTrace {Ext Res Val : Type}
    (extObs : Ext → Prop) [DecidablePred extObs]
    (tr : List (ValEvent Ext Res Val)) : List (ObsValEvent Ext Res Val) :=
  tr.map (eraseSecretEvent extObs)

/-- Observable trace and outcome agreement for `runScriptedValEff`:
    under `ValEffRel extObs resObs valRel` and secret-insensitive handlers `extH`, `resH`,
    both runs produce `valRel`-related outcomes, 100% equal filtered observable traces
    (`projectObsTrace`), and 100% equal secret-arg-erased full traces (`eraseSecretTrace`). -/
theorem runScriptedValEff_obs_eq {Ext Res Val : Type}
    (extObs : Ext → Prop) (resObs : Res → Prop)
    [DecidablePred extObs] [DecidablePred resObs]
    (valRel : Val → Val → Prop) (hValRefl : ∀ v, valRel v v)
    (extH : Ext → Val → Except Val Val)
    (resH : Res → Val → Except Val Val)
    (hExtSecret : ∀ name a₁ a₂, ¬ extObs name → extH name a₁ = extH name a₂)
    (hResSecret : ∀ r a₁ a₂, ¬ resObs r → resH r a₁ = resH r a₂)
    {p₁ p₂ : ValEff Ext Res Val}
    (hRel : ValEffRel extObs resObs valRel p₁ p₂) :
    let r₁ := runScriptedValEff extH resH p₁
    let r₂ := runScriptedValEff extH resH p₂
    ValOutcomeRel valRel r₁.1 r₂.1 ∧
    projectObsTrace extObs resObs r₁.2 = projectObsTrace extObs resObs r₂.2 ∧
    eraseSecretTrace extObs r₁.2 = eraseSecretTrace extObs r₂.2 := by
  induction hRel with
  | pure hv => exact ⟨.ok hv, rfl, rfl⟩
  | fail hr => exact ⟨.err hr, rfl, rfl⟩
  | @ext name arg₁ arg₂ k₁ k₂ hArg _ ih =>
    dsimp only
    rw [runScriptedValEff, runScriptedValEff]
    have hRespEq : extH name arg₁ = extH name arg₂ := by
      by_cases hObs : extObs name
      · rw [hArg hObs]
      · exact hExtSecret name arg₁ arg₂ hObs
    rw [hRespEq]
    cases h : extH name arg₂ with
    | error reason => exact ⟨.err (hValRefl reason), rfl, rfl⟩
    | ok resp =>
      rcases ih resp with ⟨ihOut, ihProj, ihErase⟩
      refine ⟨ihOut, ?_, ?_⟩
      · by_cases hObs : extObs name
        · have ha : arg₁ = arg₂ := hArg hObs
          subst ha
          simp only [projectObsTrace, List.filter_cons, valEventIsObs, hObs, decide_true]
          exact congrArg (List.cons _) ihProj
        · simp only [projectObsTrace, List.filter_cons, valEventIsObs, hObs, decide_false]
          exact ihProj
      · by_cases hObs : extObs name
        · have ha : arg₁ = arg₂ := hArg hObs
          subst ha
          simp only [eraseSecretTrace, List.map_cons, eraseSecretEvent, hObs, ↓reduceIte]
          exact congrArg (List.cons _) ihErase
        · simp only [eraseSecretTrace, List.map_cons, eraseSecretEvent, hObs, ↓reduceIte]
          exact congrArg (List.cons _) ihErase
  | @bind m₁ m₂ k₁ k₂ _ _ ihm ihk =>
    dsimp only
    rw [runScriptedValEff, runScriptedValEff]
    rcases ihm with ⟨ihmOut, ihmProj, ihmErase⟩
    cases hm1 : (runScriptedValEff extH resH m₁).1 <;>
      cases hm2 : (runScriptedValEff extH resH m₂).1 <;>
      rw [hm1, hm2] at ihmOut
    · cases ihmOut with
      | ok hv =>
        rcases ihk _ _ hv with ⟨ihkOut, ihkProj, ihkErase⟩
        refine ⟨ihkOut, ?_, ?_⟩
        · simp only [projectObsTrace, List.filter_append] at ihmProj ihkProj ⊢
          rw [ihmProj, ihkProj]
        · simp only [eraseSecretTrace, List.map_append] at ihmErase ihkErase ⊢
          rw [ihmErase, ihkErase]
    · cases ihmOut
    · cases ihmOut
    · cases ihmOut
    · cases ihmOut with
      | err hr => exact ⟨.err hr, ihmProj, ihmErase⟩
    · cases ihmOut
    · cases ihmOut
    · cases ihmOut
    · exact ⟨.cancelled, ihmProj, ihmErase⟩
  | @bracket r acqArg₁ acqArg₂ use₁ use₂ hArg _ ih =>
    dsimp only
    rw [runScriptedValEff, runScriptedValEff]
    have hAcqEq : resH r acqArg₁ = resH r acqArg₂ := by
      by_cases hObs : resObs r
      · rw [hArg hObs]
      · exact hResSecret r acqArg₁ acqArg₂ hObs
    rw [hAcqEq]
    cases h : resH r acqArg₂ with
    | error reason => exact ⟨.err (hValRefl reason), rfl, rfl⟩
    | ok handle =>
      rcases ih handle with ⟨ihOut, ihProj, ihErase⟩
      refine ⟨ihOut, ?_, ?_⟩
      · simp only [projectObsTrace, List.filter_append] at ihProj ⊢
        rw [ihProj]
      · simp only [eraseSecretTrace, List.map_append] at ihErase ⊢
        rw [ihErase]
  | @par e₁ e₁' e₂ e₂' combine₁ combine₂ _ _ hComb ih₁ ih₂ =>
    dsimp only
    rw [runScriptedValEff, runScriptedValEff]
    rcases ih₁ with ⟨ih1Out, ih1Proj, ih1Erase⟩
    rcases ih₂ with ⟨ih2Out, ih2Proj, ih2Erase⟩
    have hProj :
        projectObsTrace extObs resObs
          ((runScriptedValEff extH resH e₁).2 ++ (runScriptedValEff extH resH e₂).2) =
        projectObsTrace extObs resObs
          ((runScriptedValEff extH resH e₁').2 ++ (runScriptedValEff extH resH e₂').2) := by
      simp only [projectObsTrace, List.filter_append] at ih1Proj ih2Proj ⊢
      rw [ih1Proj, ih2Proj]
    have hErase :
        eraseSecretTrace extObs
          ((runScriptedValEff extH resH e₁).2 ++ (runScriptedValEff extH resH e₂).2) =
        eraseSecretTrace extObs
          ((runScriptedValEff extH resH e₁').2 ++ (runScriptedValEff extH resH e₂').2) := by
      simp only [eraseSecretTrace, List.map_append] at ih1Erase ih2Erase ⊢
      rw [ih1Erase, ih2Erase]
    refine ⟨?_, hProj, hErase⟩
    cases ho1 : (runScriptedValEff extH resH e₁).1 <;>
      cases ho1' : (runScriptedValEff extH resH e₁').1 <;>
      rw [ho1, ho1'] at ih1Out <;>
      cases ho2 : (runScriptedValEff extH resH e₂).1 <;>
      cases ho2' : (runScriptedValEff extH resH e₂').1 <;>
      rw [ho2, ho2'] at ih2Out
    all_goals first
      | (cases ih1Out; done)
      | (cases ih2Out; done)
      | (cases ih1Out with | ok ha => cases ih2Out with | ok hb => exact .ok (hComb _ _ _ _ ha hb))
      | (cases ih1Out with | err hr => exact .err hr)
      | (cases ih2Out with | err hr => exact .err hr)
      | exact .cancelled

/-- Specialization of `runScriptedValEff_obs_eq` for `valRel := Eq`, giving strict outcome
    equality alongside observable trace agreement. -/
theorem runScriptedValEff_obs_eq_id {Ext Res Val : Type}
    (extObs : Ext → Prop) (resObs : Res → Prop)
    [DecidablePred extObs] [DecidablePred resObs]
    (extH : Ext → Val → Except Val Val)
    (resH : Res → Val → Except Val Val)
    (hExtSecret : ∀ name a₁ a₂, ¬ extObs name → extH name a₁ = extH name a₂)
    (hResSecret : ∀ r a₁ a₂, ¬ resObs r → resH r a₁ = resH r a₂)
    {p₁ p₂ : ValEff Ext Res Val}
    (hRel : ValEffRel extObs resObs Eq p₁ p₂) :
    let r₁ := runScriptedValEff extH resH p₁
    let r₂ := runScriptedValEff extH resH p₂
    r₁.1 = r₂.1 ∧
    projectObsTrace extObs resObs r₁.2 = projectObsTrace extObs resObs r₂.2 ∧
    eraseSecretTrace extObs r₁.2 = eraseSecretTrace extObs r₂.2 := by
  have h := runScriptedValEff_obs_eq extObs resObs Eq (fun _ => rfl)
    extH resH hExtSecret hResSecret hRel
  exact ⟨valOutcomeRel_eq_iff.mp h.1, h.2.1, h.2.2⟩

/-- End-to-end parametric `Secret` non-interference for scripted execution:
    any `Boundary.Term` assembling an effect in module `m` unable to eliminate `isSecretTag`
    yields identical outcomes and observable traces under `runScriptedValEff`. -/
theorem valEff_parametric_secret_run_obs_eq
    {sig : PrimSig} {Ext Res Val : Type} {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy sig)}
    (fallback : String → Type)
    (isSecretTag : Tag → Prop)
    (extObs : Ext → Prop) (resObs : Res → Prop)
    [DecidablePred extObs] [DecidablePred resObs]
    (hNoElim : ∀ tag, isSecretTag tag → pol.canElim tag m = false)
    (extH : Ext → Val → Except Val Val)
    (resH : Res → Val → Except Val Val)
    (hExtSecret : ∀ name a₁ a₂, ¬ extObs name → extH name a₁ = extH name a₂)
    (hResSecret : ∀ r a₁ a₂, ¬ resObs r → resH r a₁ = resH r a₂)
    (build : Term sig pol m Γ (.tvar "Eff"))
    (γ₁ γ₂ : SemEnv (valEffTypeEnv Ext Res Val fallback) Γ)
    (hEnv : RelEnv (valEffVarRel fallback (ValEffRel extObs resObs Eq))
              (NegBoxRelSet isSecretTag) γ₁ γ₂) :
    let r₁ := runScriptedValEff extH resH (denote (ρ := valEffTypeEnv Ext Res Val fallback) build γ₁)
    let r₂ := runScriptedValEff extH resH (denote (ρ := valEffTypeEnv Ext Res Val fallback) build γ₂)
    r₁.1 = r₂.1 ∧
    projectObsTrace extObs resObs r₁.2 = projectObsTrace extObs resObs r₂.2 ∧
    eraseSecretTrace extObs r₁.2 = eraseSecretTrace extObs r₂.2 :=
  runScriptedValEff_obs_eq_id extObs resObs extH resH hExtSecret hResSecret
    (valEff_parametric_secret_noninterference fallback isSecretTag extObs resObs Eq
      hNoElim build γ₁ γ₂ hEnv)

/-! ## 6. Polymorphic Sequential List Traversal (`valEffForEach`) -/

/-- Language-agnostic polymorphic sequential fail-fast list traversal built purely from
    `ValEff.pure` and `ValEff.bind`. -/
def valEffForEach {Ext Res Val α : Type}
    (nilVal : Val) (consVal : Val → Val → Val)
    (f : α → ValEff Ext Res Val) : List α → ValEff Ext Res Val
  | [] => .pure nilVal
  | a :: rest =>
      .bind (f a) fun vb =>
        .bind (valEffForEach nilVal consVal f rest) fun vr =>
          .pure (consVal vb vr)

/-- Static capability containment for `valEffForEach`: if every element effect stays within
    `(extAllowed, resAllowed)`, the whole list traversal stays within `(extAllowed, resAllowed)`. -/
theorem valEffForEach_usesOnly {Ext Res Val α : Type}
    (extAllowed : Ext → Prop) (resAllowed : Res → Prop)
    (nilVal : Val) (consVal : Val → Val → Val)
    (f : α → ValEff Ext Res Val)
    (hf : ∀ a, UsesOnly extAllowed resAllowed (f a)) :
    ∀ xs : List α, UsesOnly extAllowed resAllowed (valEffForEach nilVal consVal f xs)
  | [] => .pure
  | a :: rest =>
      .bind (hf a) fun _ =>
        .bind (valEffForEach_usesOnly extAllowed resAllowed nilVal consVal f hf rest) fun _ =>
          .pure

/-- Pointwise congruence for `valEffForEach`. -/
theorem valEffForEach_congr {Ext Res Val α : Type}
    (nilVal : Val) (consVal : Val → Val → Val)
    {f₁ f₂ : α → ValEff Ext Res Val}
    (hf : ∀ a, f₁ a = f₂ a) :
    ∀ xs : List α,
      valEffForEach nilVal consVal f₁ xs = valEffForEach nilVal consVal f₂ xs
  | [] => rfl
  | a :: rest => by
      simp only [valEffForEach, hf a, valEffForEach_congr nilVal consVal hf rest]

/-- Relational trace non-interference for `valEffForEach`: `ListRel itemRel`-related inputs and
    `ValEffRel`-preserving element callbacks yield `ValEffRel`-related traversal trees. -/
theorem valEffForEach_valEffRel {Ext Res Val α : Type}
    (extObs : Ext → Prop) (resObs : Res → Prop)
    (itemRel : α → α → Prop) (valRel : Val → Val → Prop)
    (nilVal : Val) (consVal : Val → Val → Val)
    (hNil : valRel nilVal nilVal)
    (hCons : ∀ v₁ v₂ r₁ r₂, valRel v₁ v₂ → valRel r₁ r₂ →
      valRel (consVal v₁ r₁) (consVal v₂ r₂))
    {f₁ f₂ : α → ValEff Ext Res Val}
    (hf : ∀ a₁ a₂, itemRel a₁ a₂ → ValEffRel extObs resObs valRel (f₁ a₁) (f₂ a₂)) :
    ∀ {xs₁ xs₂ : List α}, ListRel itemRel xs₁ xs₂ →
      ValEffRel extObs resObs valRel
        (valEffForEach nilVal consVal f₁ xs₁)
        (valEffForEach nilVal consVal f₂ xs₂)
  | [], [], .nil => .pure hNil
  | _ :: _, _ :: _, .cons ha hrest =>
      .bind (hf _ _ ha) fun _ _ hv =>
        .bind (valEffForEach_valEffRel extObs resObs itemRel valRel nilVal consVal hNil hCons hf hrest)
          fun _ _ hvr =>
            .pure (hCons _ _ _ _ hv hvr)


theorem RTy.noEffFirstOrder_all_of_firstOrderNoVar {sig : PrimSig} :
    ∀ (τ : RTy sig), τ.firstOrderPred false (fun _ => true) = true →
      τ.noEffFirstOrder (fun _ => true) = true
  | .int, _ | .bool, _ | .base _, _ => rfl
  | .tvar _, h => by cases h
  | .pair a b, h | .sum a b, h => by
      simp only [RTy.firstOrderPred, Bool.and_eq_true] at h
      simp [RTy.noEffFirstOrder,
        RTy.noEffFirstOrder_all_of_firstOrderNoVar a h.1,
        RTy.noEffFirstOrder_all_of_firstOrderNoVar b h.2]
  | .list a, h => RTy.noEffFirstOrder_all_of_firstOrderNoVar a h
  | .arr _ _, h => by cases h
  | .box _ a, h => by
      simp only [RTy.firstOrderPred, Bool.true_and] at h
      simpa [RTy.noEffFirstOrder] using RTy.noEffFirstOrder_all_of_firstOrderNoVar a h

theorem RTy.noEffFirstOrder_eq_firstOrderBoxPred_of_noVar {sig : PrimSig} (pubTag : Tag → Bool) :
    ∀ (τ : RTy sig), τ.noVar = true → τ.noEffFirstOrder pubTag = τ.firstOrderBoxPred pubTag
  | .int, _ | .bool, _ | .base _, _ => rfl
  | .tvar _, h => by cases h
  | .pair a b, h | .sum a b, h => by
      simp only [RTy.noVar, Bool.and_eq_true] at h
      simp [RTy.noEffFirstOrder, RTy.firstOrderBoxPred, RTy.firstOrderPred,
        RTy.noEffFirstOrder_eq_firstOrderBoxPred_of_noVar pubTag a h.1,
        RTy.noEffFirstOrder_eq_firstOrderBoxPred_of_noVar pubTag b h.2]
  | .list a, h => by
      simpa [RTy.noEffFirstOrder, RTy.firstOrderBoxPred, RTy.firstOrderPred] using
        RTy.noEffFirstOrder_eq_firstOrderBoxPred_of_noVar pubTag a h
  | .arr _ _, _ => rfl
  | .box tag a, h => by
      simp [RTy.noEffFirstOrder, RTy.firstOrderBoxPred, RTy.firstOrderPred,
        RTy.noEffFirstOrder_eq_firstOrderBoxPred_of_noVar pubTag a h]

end Residual
