/-
  SoundTs.MetaTheory — PBT & Mutation Testing Meta-Theorems (Theorems 6–8) with Zero `sorry`

  Theorem 6a (`pbt_witness_reproducible`): Passed PBT witnesses are world- and heap-invariant
  Theorem 6b (`pbt_finite_domain_complete`): Exhaustive finite-domain PBT yields universal validity
  Theorem 7 (`pbt_coverage_checker_sound`): Every exported function has a mock-free positive PBT
  Theorem 8 (`mutation_kill_sound` / `killsMutantFuel_sound`): Killing a mutant proves semantic non-equivalence
-/
import SoundTs.Soundness

namespace SoundTs

/-- Big-step pure Core function evaluation judgment (independent of `ffi`, `w`, and `h`). -/
def EvalFuncTo (prog : Program) (f : FuncDecl) (vs : List Val) (v : Val) : Prop :=
  ∃ fnEnv f0,
    bindParams f.params vs = some fnEnv ∧
    ∀ fuel ≥ f0, ∀ ffi w h, evalFuel fuel prog ffi w h fnEnv f.body = .ok v h

/-- Determinism of `EvalFuncTo`. -/
theorem evalFuncTo_det {prog : Program} {f : FuncDecl} {vs : List Val} {v1 v2 : Val}
    (h1 : EvalFuncTo prog f vs v1) (h2 : EvalFuncTo prog f vs v2) : v1 = v2 := by
  rcases h1 with ⟨env1, f1, hb1, he1⟩
  rcases h2 with ⟨env2, f2, hb2, he2⟩
  rw [hb1] at hb2
  cases hb2
  have hk1 := he1 (max f1 f2) (Nat.le_max_left f1 f2) emptyFfi (fun _ => .vUnit) []
  have hk2 := he2 (max f1 f2) (Nat.le_max_right f1 f2) emptyFfi (fun _ => .vUnit) []
  rw [hk1] at hk2
  cases hk2
  rfl

/-- Any concrete successful run of a checked Core function lifts to universal `EvalFuncTo`. -/
theorem evalFuncTo_of_checked_run {prog : Program} (hchk : checkProgram prog = true)
    {f : FuncDecl} (hlu : lookupFunc prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    {vs : List Val} (hargs : ArgsHaveType prog prog.schemas vs f.params)
    {fnEnv : Env} {fuel : Nat} {ffi1 : FfiImpl} {w1 : ExtWorld} {h1 : Heap} {v : Val}
    (hb : bindParams f.params vs = some fnEnv)
    (heval : evalFuel fuel prog ffi1 w1 h1 fnEnv f.body = .ok v h1) :
    EvalFuncTo prog f vs v := by
  rcases checked_func_sound hchk hlu hcore hargs with ⟨fnEnv', v', f0, hb', _, hev'⟩
  rw [hb] at hb'
  cases hb'
  have hnot : evalFuel fuel prog ffi1 w1 h1 fnEnv f.body ≠ .outOfFuel := by
    rw [heval]; intro hcon; cases hcon
  have hm := evalFuel_mono (Nat.le_max_left fuel f0) hnot
  rw [heval] at hm
  have hm' := hev' (max fuel f0) (Nat.le_max_right fuel f0) ffi1 w1 h1
  rw [hm'] at hm
  cases hm
  exact ⟨fnEnv, f0, hb, hev'⟩

/--
  Theorem 6a (PBT Witness Reproducibility):
  For any checked Core function, a property witness observed under one concrete `ffi₁`, world `w₁`,
  and heap `h₁` is unconditionally reproducible across ALL `ffi₂`, external worlds `w₂`, and heaps `h₂`
  without heap mutation.
-/
theorem pbt_witness_reproducible {prog : Program} (hchk : checkProgram prog = true)
    {f : FuncDecl} (hlu : lookupFunc prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    {vs : List Val} (hargs : ArgsHaveType prog prog.schemas vs f.params)
    (φ : List Val → Val → Prop)
    (hwit : ∃ fnEnv fuel v ffi1 w1 h1,
      bindParams f.params vs = some fnEnv ∧
      evalFuel fuel prog ffi1 w1 h1 fnEnv f.body = .ok v h1 ∧
      φ vs v) :
    ∃ v, EvalFuncTo prog f vs v ∧ φ vs v := by
  rcases hwit with ⟨fnEnv, fuel, v, ffi1, w1, h1, hb, heval, hphi⟩
  exact ⟨v, evalFuncTo_of_checked_run hchk hlu hcore hargs hb heval, hphi⟩

/--
  Theorem 6b (Finite-Domain Completeness):
  Because pure evaluation is deterministic and referentially transparent, passing all points
  covering a finite input domain `D` yields a universal deductive proof (`∀ vs, D vs → ...`).
-/
theorem pbt_finite_domain_complete {prog : Program} {f : FuncDecl}
    (D : List Val → Prop) (inputs : List (List Val)) (φ : List Val → Val → Prop)
    (hcover : ∀ vs, D vs → vs ∈ inputs)
    (hall : ∀ vs ∈ inputs, ∃ v, EvalFuncTo prog f vs v ∧ φ vs v) :
    ∀ vs, D vs → ∃ v, EvalFuncTo prog f vs v ∧ φ vs v :=
  fun vs hD => hall vs (hcover vs hD)

/--
  Theorem 7 (Export ↔ PBT Coverage Checker Soundness):
  If `checkPbtCoverage prog suite = true`, then every exported function in `prog`
  has a mock-free, positive-run deterministic-seed PBT entry in `suite`.
-/
theorem pbt_coverage_checker_sound {prog : Program} {suite : PbtSuite}
    (hcov : checkPbtCoverage prog suite = true) :
    ∀ f ∈ prog.funcs, f.exported = true →
      ∃ entry ∈ suite,
        entry.targetFunc = f.name ∧ entry.usesMock = false ∧ 0 < entry.numRuns := by
  intro f hf hexp
  simp only [checkPbtCoverage, List.all_eq_true] at hcov
  have hentry := hcov f hf
  simp only [hexp, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hentry
  rcases hentry with ⟨entry, hentryMem, ⟨⟨htarg, hnomock⟩, hruns⟩⟩
  exact ⟨entry, hentryMem, htarg, hnomock, hruns⟩

/-! ## Mutation Testing Meta-Theory (Theorem 8) -/

def SemEquivFunc (prog mutProg : Program) (f fm : FuncDecl) : Prop :=
  ∀ vs v, EvalFuncTo prog f vs v ↔ EvalFuncTo mutProg fm vs v

def KillsMutant (prog mutProg : Program) (f fm : FuncDecl) (inputs : List (List Val)) : Prop :=
  ∃ vs ∈ inputs, ∃ v1 v2,
    EvalFuncTo prog f vs v1 ∧ EvalFuncTo mutProg fm vs v2 ∧ v1 ≠ v2

/-- Executable helper evaluating a named function call cleanly on concrete inputs. -/
def evalFuncCall (fuel : Nat) (prog : Program) (ffi : FfiImpl) (w : ExtWorld) (h : Heap)
    (fnName : String) (args : List Val) : Outcome :=
  match lookupFunc prog.funcs fnName with
  | none => .stuck
  | some f =>
      match bindParams f.params args with
      | none => .stuck
      | some fnEnv => evalFuel fuel prog ffi w h fnEnv f.body

/-- Executable bounded mutation killer over a concrete test input list. -/
def killsMutantFuel (fuel : Nat) (prog mutProg : Program) (fnName : String)
    (ffi : FfiImpl) (w : ExtWorld) (h : Heap) (inputs : List (List Val)) : Bool :=
  inputs.any fun args =>
    match evalFuncCall fuel prog ffi w h fnName args, evalFuncCall fuel mutProg ffi w h fnName args with
    | .ok v1 h1, .ok v2 h2 => heapBeq h1 h && heapBeq h2 h && Val.definitelyNeq v1 v2
    | _, _ => false

/--
  Theorem 8a (Mutation Kill Soundness):
  If a test input set `inputs` kills mutant `fm`, then `f` and `fm` are genuinely
  semantically non-equivalent (`¬ SemEquivFunc prog mutProg f fm`).
-/
theorem mutation_kill_sound {prog mutProg : Program} {f fm : FuncDecl}
    {inputs : List (List Val)}
    (hkills : KillsMutant prog mutProg f fm inputs) :
    ¬ SemEquivFunc prog mutProg f fm := by
  intro hequiv
  rcases hkills with ⟨vs, _, v1, v2, hv1, hv2, hne⟩
  have hv1' : EvalFuncTo mutProg fm vs v1 := (hequiv vs v1).mp hv1
  exact hne (evalFuncTo_det hv1' hv2)

/--
  Theorem 8b (Executable Mutation Killer Soundness):
  If checked Core functions `f` in `prog` and `fm` in `mutProg` pass `killsMutantFuel` on
  well-typed `inputs`, then `KillsMutant` holds universally (independent of `ffi`/world/heap)
  and `¬ SemEquivFunc` follows.
-/
theorem killsMutantFuel_sound {fuel : Nat} {prog mutProg : Program} {fnName : String}
    {f fm : FuncDecl} {ffi : FfiImpl} {w : ExtWorld} {h : Heap} {inputs : List (List Val)}
    (hchkP : checkProgram prog = true) (hchkM : checkProgram mutProg = true)
    (hlP : lookupFunc prog.funcs fnName = some f)
    (hlM : lookupFunc mutProg.funcs fnName = some fm)
    (hcP : f.layer = .core) (hcM : fm.layer = .core)
    (hargs : ∀ vs ∈ inputs, ArgsHaveType prog prog.schemas vs f.params ∧
                            ArgsHaveType mutProg mutProg.schemas vs fm.params)
    (hrun : killsMutantFuel fuel prog mutProg fnName ffi w h inputs = true) :
    KillsMutant prog mutProg f fm inputs ∧ ¬ SemEquivFunc prog mutProg f fm := by
  have hfName : f.name = fnName := by
    rcases lookupFuncWithRest_some_of_lookupFunc hlP with ⟨_, hwr⟩
    exact lookupFuncWithRest_name hwr
  have hfmName : fm.name = fnName := by
    rcases lookupFuncWithRest_some_of_lookupFunc hlM with ⟨_, hwr⟩
    exact lookupFuncWithRest_name hwr
  have hlP' : lookupFunc prog.funcs f.name = some f := hfName ▸ hlP
  have hlM' : lookupFunc mutProg.funcs fm.name = some fm := hfmName ▸ hlM
  simp only [killsMutantFuel, List.any_eq_true] at hrun
  rcases hrun with ⟨vs, hmem, hstep⟩
  rcases hargs vs hmem with ⟨haP, haM⟩
  rcases bindParams_some_of_valListHasTypes ((argsHaveType_iff_valListHasTypes _ _ _ _).mp haP) with ⟨envP, hbP⟩
  rcases bindParams_some_of_valListHasTypes ((argsHaveType_iff_valListHasTypes _ _ _ _).mp haM) with ⟨envM, hbM⟩
  have hcallP : evalFuncCall fuel prog ffi w h fnName vs = evalFuel fuel prog ffi w h envP f.body := by
    simp [evalFuncCall, hlP, hbP]
  have hcallM : evalFuncCall fuel mutProg ffi w h fnName vs = evalFuel fuel mutProg ffi w h envM fm.body := by
    simp [evalFuncCall, hlM, hbM]
  rw [hcallP, hcallM] at hstep
  cases ho1 : evalFuel fuel prog ffi w h envP f.body <;> simp [ho1] at hstep
  rename_i v1 h1
  cases ho2 : evalFuel fuel mutProg ffi w h envM fm.body <;> simp [ho2] at hstep
  rename_i v2 h2
  have h1_eq : h1 = h := heap_eq_of_beq hstep.1.1
  have h2_eq : h2 = h := heap_eq_of_beq hstep.1.2
  rw [h1_eq] at ho1
  rw [h2_eq] at ho2
  have hvne : v1 ≠ v2 := Val.ne_of_definitelyNeq _ _ hstep.2
  have hkill : KillsMutant prog mutProg f fm inputs :=
    ⟨vs, hmem, v1, v2,
      evalFuncTo_of_checked_run hchkP hlP' hcP haP hbP ho1,
      evalFuncTo_of_checked_run hchkM hlM' hcM haM hbM ho2,
      hvne⟩
  exact ⟨hkill, mutation_kill_sound hkill⟩

end SoundTs
