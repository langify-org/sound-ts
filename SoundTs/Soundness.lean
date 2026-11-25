/-
  SoundTs.Soundness — Core, Subtyping, Closure Logical Relations, 53-bit SafeInt & Layered Effect/FFI Proofs
  Zero `sorry` / Zero Custom Axioms

  Theorems 1–5: Pure Core Safety, Total Termination, Referential Transparency, Brand Refinement, Exhaustive Switch
  Theorem 9  (`soundness_core_ffi_noninterference`): Arbitrary FFI / World / Heap cannot influence Pure Core
  Theorem 10 (`soundness_shell_effect_safety`): Well-typed FFI preserves Shell safety, termination & Brand predicates
  Theorem 11 (`soundness_effect_monad_left_id`, `soundness_effect_monad_right_id`): Effect monad left/right identity laws
  Theorem 13 (`soundness_structural_subtyping`): Structural width/depth/contravariant subtyping subsumption
  Theorem 14 (`soundness_higher_order_termination`): First-class Core closures terminate cleanly on all inputs
  Theorem 15 (`soundness_safe_int_53_bounds`): SafeInt expressions always evaluate within ±(2^53 - 1)
-/
import SoundTs.Types
import SoundTs.Syntax
import SoundTs.Semantics
import SoundTs.Checker

namespace SoundTs

/-! ## Prefix / Suffix invariants on DAG declarations -/

def noDupSchemas : List SchemaDecl → Bool
  | [] => true
  | s :: rest => !hasSchemaName rest s.name && noDupSchemas rest

def noDupFuncs : List FuncDecl → Bool
  | [] => true
  | f :: rest => !hasFuncName rest f.name && noDupFuncs rest

def SchemaSuffix (ss full : List SchemaDecl) : Prop :=
  ∃ pref, full = pref ++ ss

def FuncSuffix (fs full : List FuncDecl) : Prop :=
  ∃ pref, full = pref ++ fs

def SchemasBaseWellTyped : List SchemaDecl → Prop
  | [] => True
  | s :: rest => checkDataTy rest s.baseTy = true ∧ SchemasBaseWellTyped rest

theorem checkSchemas_noDup {ss : List SchemaDecl} (h : checkSchemas ss = true) :
    noDupSchemas ss = true := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
      simp only [checkSchemas, Bool.and_eq_true] at h
      simp only [noDupSchemas, Bool.and_eq_true]
      exact ⟨h.1.1.1, ih h.2⟩

theorem checkSchemas_baseWellTyped {ss : List SchemaDecl} (h : checkSchemas ss = true) :
    SchemasBaseWellTyped ss := by
  induction ss with
  | nil => trivial
  | cons s rest ih =>
      simp only [checkSchemas, Bool.and_eq_true] at h
      exact ⟨h.1.1.2, ih h.2⟩

theorem checkFuncs_noDup {ss : List SchemaDecl} {ffis : List FfiDecl} {fs : List FuncDecl}
    (h : checkFuncs ss ffis fs = true) : noDupFuncs fs = true := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
      simp only [checkFuncs, Bool.and_eq_true] at h
      simp only [noDupFuncs, Bool.and_eq_true]
      exact ⟨h.1.1.1.1.1, ih h.2⟩

theorem checkFfis_lookup {ss : List SchemaDecl} {ds : List FfiDecl}
    (h : checkFfis ss ds = true) {name : String} {d : FfiDecl}
    (hlu : lookupFfi ds name = some d) :
    (∀ p ∈ d.params, checkDataTy ss p.2 = true) ∧
    checkDataTy ss d.okTy = true ∧
    checkDataTy ss d.errTy = true := by
  induction ds with
  | nil => simp [lookupFfi] at hlu
  | cons hd tl ih =>
      simp only [checkFfis, Bool.and_eq_true] at h
      simp only [lookupFfi] at hlu
      split at hlu
      · cases hlu
        have hp : ∀ p ∈ d.params, checkDataTy ss p.2 = true := by
          have := h.1.1.1.2
          rw [List.all_eq_true] at this
          exact this
        exact ⟨hp, h.1.1.2, h.1.2⟩
      · exact ih h.2 hlu

theorem checkDataTyFields_mem {ss : List SchemaDecl} {fs : List (String × Ty)}
    (h : checkDataTyFields ss fs = true) {k : String} {t : Ty} (hm : (k, t) ∈ fs) :
    checkDataTy ss t = true := by
  induction fs with
  | nil => simp at hm
  | cons hd tl ih =>
      rcases hd with ⟨k', t'⟩
      simp only [checkDataTyFields, Bool.and_eq_true] at h
      rw [List.mem_cons] at hm
      rcases hm with heq | htl
      · cases heq; exact h.1
      · exact ih h.2 htl

theorem schemaSuffix_refl (ss : List SchemaDecl) : SchemaSuffix ss ss :=
  ⟨[], rfl⟩

theorem schemaSuffix_tail {s : SchemaDecl} {ss full : List SchemaDecl}
    (h : SchemaSuffix (s :: ss) full) : SchemaSuffix ss full := by
  rcases h with ⟨pref, rfl⟩
  exact ⟨pref ++ [s], by simp⟩

theorem funcSuffix_refl (fs : List FuncDecl) : FuncSuffix fs fs :=
  ⟨[], rfl⟩

theorem funcSuffix_tail {f : FuncDecl} {fs full : List FuncDecl}
    (h : FuncSuffix (f :: fs) full) : FuncSuffix fs full := by
  rcases h with ⟨pref, rfl⟩
  exact ⟨pref ++ [f], by simp⟩

theorem checkTy_of_schemaSuffix {allowEffect : Bool} {ss full : List SchemaDecl}
    (hsuf : SchemaSuffix ss full) {τ : Ty} (h : checkTy allowEffect ss τ = true) :
    checkTy allowEffect full τ = true := by
  rcases hsuf with ⟨pref, rfl⟩
  induction pref with
  | nil => exact h
  | cons s tl ih => exact checkTy_cons allowEffect s (tl ++ ss) τ ih

theorem checkTyList_core_to_shell (ss : List SchemaDecl) :
    ∀ (ts : List Ty), checkTyList false ss ts = true → checkTyList true ss ts = true
  | [], _ => rfl
  | t :: rest, h => by
      simp only [checkTyList, Bool.and_eq_true] at h ⊢
      exact ⟨checkTy_core_to_shell ss t h.1, checkTyList_core_to_shell ss rest h.2⟩

theorem schemasBaseWellTyped_of_suffix {ss full : List SchemaDecl}
    (hsuf : SchemaSuffix ss full) (hbt : SchemasBaseWellTyped full) :
    SchemasBaseWellTyped ss := by
  rcases hsuf with ⟨pref, rfl⟩
  induction pref with
  | nil => exact hbt
  | cons _ tl ih => exact ih hbt.2

theorem lookupSchemaWithRest_baseWellTyped {ss : List SchemaDecl}
    (hbt : SchemasBaseWellTyped ss) {name : String} {decl : SchemaDecl} {rest : List SchemaDecl}
    (hlu : lookupSchemaWithRest ss name = some (decl, rest)) :
    checkDataTy rest decl.baseTy = true ∧ SchemasBaseWellTyped rest := by
  induction ss with
  | nil => simp [lookupSchemaWithRest] at hlu
  | cons s tl ih =>
      simp [lookupSchemaWithRest] at hlu
      split at hlu
      · cases hlu; exact hbt
      · exact ih hbt.2 hlu

theorem lookupSchemaWithRest_of_suffix {ss full : List SchemaDecl}
    (hnd : noDupSchemas full = true) (hsuf : SchemaSuffix ss full)
    {name : String} {decl : SchemaDecl} {rest : List SchemaDecl}
    (hlu : lookupSchemaWithRest ss name = some (decl, rest)) :
    lookupSchemaWithRest full name = some (decl, rest) ∧ SchemaSuffix (decl :: rest) full := by
  have hsub : ∀ {pref : List SchemaDecl},
      noDupSchemas (pref ++ ss) = true →
      lookupSchemaWithRest (pref ++ ss) name = some (decl, rest) ∧ SchemaSuffix (decl :: rest) (pref ++ ss) := by
    intro pref hndp
    induction pref with
    | nil =>
        refine ⟨hlu, ?_⟩
        clear hnd hndp hsuf
        induction ss with
        | nil => simp [lookupSchemaWithRest] at hlu
        | cons s tl ih =>
            simp [lookupSchemaWithRest] at hlu
            split at hlu
            · cases hlu; exact ⟨[], rfl⟩
            · rcases ih hlu with ⟨p, hp⟩
              exact ⟨s :: p, by simp at hp; simp [hp]⟩
    | cons s tl ih =>
        simp only [List.cons_append, noDupSchemas, Bool.and_eq_true] at hndp
        rcases ih hndp.2 with ⟨hlu_tl, p, hp⟩
        have hne : s.name ≠ name := by
          intro heq
          subst heq
          have hfalse : hasSchemaName (tl ++ ss) s.name = false := by
            simpa using hndp.1
          simp [hasSchemaName, lookupSchema, hlu_tl] at hfalse
        refine ⟨?_, s :: p, by simp [hp]⟩
        simp [lookupSchemaWithRest, hne]
        exact hlu_tl
  rcases hsuf with ⟨pref, rfl⟩
  exact hsub hnd

theorem lookupSchemaWithRest_suffix_rest {ss : List SchemaDecl} {name : String}
    {decl : SchemaDecl} {rest : List SchemaDecl}
    (h : lookupSchemaWithRest ss name = some (decl, rest)) :
    SchemaSuffix rest ss := by
  induction ss with
  | nil => simp [lookupSchemaWithRest] at h
  | cons hd tl ih =>
      by_cases heq : hd.name = name
      · simp only [lookupSchemaWithRest, heq, beq_self_eq_true, ↓reduceIte] at h
        cases h; exact ⟨[decl], rfl⟩
      · rw [lookupSchemaWithRest_cons_ne heq] at h
        rcases ih h with ⟨p, hp⟩
        exact ⟨hd :: p, by simp [hp]⟩

theorem lookupFunc_of_suffix {fs full : List FuncDecl}
    (hnd : noDupFuncs full = true) (hsuf : FuncSuffix fs full)
    {name : String} {f : FuncDecl}
    (hlu : lookupFunc fs name = some f) :
    lookupFunc full name = some f := by
  have hsub : ∀ {pref : List FuncDecl},
      noDupFuncs (pref ++ fs) = true → lookupFunc (pref ++ fs) name = some f := by
    intro pref hndp
    induction pref with
    | nil => exact hlu
    | cons hd tl ih =>
        simp only [List.cons_append, noDupFuncs, Bool.and_eq_true] at hndp
        have htl := ih hndp.2
        have hne : hd.name ≠ name := by
          intro heq
          subst heq
          have hfalse : hasFuncName (tl ++ fs) hd.name = false := by
            simpa using hndp.1
          simp [hasFuncName, htl] at hfalse
        simp [lookupFunc, lookupFuncWithRest, hne]
        simpa [lookupFunc] using htl
  rcases hsuf with ⟨pref, rfl⟩
  exact hsub hnd

/-! ## Stratified FFI Data Typing (defined prior to closures) -/

mutual
  /-- Semantic typing for serializable data exchanged across FFI boundaries (no `.effect` or `.fn`). -/
  def FfiDataHasType (pFull : Program) (ss : List SchemaDecl) (v : Val) (τ : Ty) : Prop :=
    match τ with
    | .int => ∃ n, v = .vInt n
    | .safeInt => ∃ n, v = .vSafeInt n ∧ inSafeIntRange n = true
    | .str => ∃ s, v = .vStr s
    | .bool => ∃ b, v = .vBool b
    | .unit => v = .vUnit
    | .list elemTy => ∃ xs, v = .vList xs ∧ ∀ x ∈ xs, FfiDataHasType pFull ss x elemTy
    | .option elemTy => v = .vNone ∨ ∃ x, v = .vSome x ∧ FfiDataHasType pFull ss x elemTy
    | .record fields =>
        match v with
        | .vRecord vfs => FfiRecordHasFields pFull ss vfs fields
        | _ => False
    | .adt variants =>
        match v with
        | .vAdt tag payload =>
            match _hlu : lookupAssoc variants tag with
            | some payloadTy => FfiDataHasType pFull ss payload payloadTy
            | none => False
        | _ => False
    | .result okTy errTy =>
        (∃ x, v = .vOk x ∧ FfiDataHasType pFull ss x okTy) ∨
        (∃ e, v = .vErr e ∧ FfiDataHasType pFull ss e errTy)
    | .effect _ _ | .fn _ _ _ => False
    | .brand name =>
        match _hwr : lookupSchemaWithRest ss name with
        | some (decl, rest) =>
            match v with
            | .vBrand bn raw =>
                bn = name ∧
                FfiDataHasType pFull rest raw decl.baseTy ∧
                ∃ f0, ∀ f ≥ f0, ∀ ffi w h,
                  evalFuel f pFull ffi w h [(decl.param, raw)] decl.pred = .ok (.vBool true) h
            | _ => False
        | none => False
  termination_by (ss.length, 1 + τ.size)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.right; simp [Ty.size] <;> omega)
      | (apply Prod.Lex.right; have hmem := Ty.size_mem_adt (lookupAssoc_some_mem _hlu); simp [Ty.size] at hmem ⊢; exact hmem)
      | (apply Prod.Lex.left; exact lookupSchemaWithRest_length_lt _hwr)

  def FfiRecordHasFields (pFull : Program) (ss : List SchemaDecl) (vfs : List (String × Val)) :
      List (String × Ty) → Prop
    | [] => True
    | (k, t) :: rest =>
        (∃ vf, lookupAssoc vfs k = some vf ∧ FfiDataHasType pFull ss vf t) ∧
        FfiRecordHasFields pFull ss vfs rest
  termination_by fs => (ss.length, 1 + Ty.fieldsSize fs)
  decreasing_by
    all_goals (apply Prod.Lex.right; simp [Ty.fieldsSize]; omega)
end

def FfiArgsDataHaveType (pFull : Program) (ss : List SchemaDecl) :
    List Val → List (String × Ty) → Prop
  | [], [] => True
  | v :: vs, (_, τ) :: ps => FfiDataHasType pFull ss v τ ∧ FfiArgsDataHaveType pFull ss vs ps
  | _, _ => False

/-- Well-typed external FFI boundary assumption (serializable input/output `Effect` values). -/
def FfiWellTyped (pFull : Program) (ffi : FfiImpl) : Prop :=
  ∀ name decl vs w h,
    lookupFfi pFull.ffis name = some decl →
    FfiArgsDataHaveType pFull pFull.schemas vs decl.params →
    ∃ v h',
      ((∃ x, v = .vEffOk x ∧ FfiDataHasType pFull pFull.schemas x decl.okTy) ∨
       (∃ e, v = .vEffFail e ∧ FfiDataHasType pFull pFull.schemas e decl.errTy)) ∧
      ffi name w h vs = .ok v h'

/-! ## Full Semantic Value Typing (`ValHasType`) with Structural Subtyping & Closures -/

mutual
  /--
    Semantic type judgment for runtime values (structural records, SafeInt, Option, Closures, and Brand).
    Pure closures (`isShell = false`) are invariant across `ffi`, `w`, `h`.
  -/
  def ValHasType (pFull : Program) (ss : List SchemaDecl) (v : Val) (τ : Ty) : Prop :=
    match τ with
    | .int => ∃ n, v = .vInt n
    | .safeInt => ∃ n, v = .vSafeInt n ∧ inSafeIntRange n = true
    | .str => ∃ s, v = .vStr s
    | .bool => ∃ b, v = .vBool b
    | .unit => v = .vUnit
    | .list elemTy =>
        ∃ xs, v = .vList xs ∧ ∀ x ∈ xs, ValHasType pFull ss x elemTy
    | .option elemTy =>
        v = .vNone ∨ ∃ x, v = .vSome x ∧ ValHasType pFull ss x elemTy
    | .record fields =>
        match v with
        | .vRecord vfs => ValRecordHasFields pFull ss vfs fields
        | _ => False
    | .adt variants =>
        match v with
        | .vAdt tag payload =>
            match _hlu : lookupAssoc variants tag with
            | some payloadTy => ValHasType pFull ss payload payloadTy
            | none => False
        | _ => False
    | .result okTy errTy =>
        (∃ x, v = .vOk x ∧ ValHasType pFull ss x okTy) ∨
        (∃ e, v = .vErr e ∧ ValHasType pFull ss e errTy)
    | .effect okTy errTy =>
        (∃ x, v = .vEffOk x ∧ ValHasType pFull ss x okTy) ∨
        (∃ e, v = .vEffFail e ∧ ValHasType pFull ss e errTy)
    | .fn isShell paramTys retTy =>
        match v with
        | .vClosure cEnv params body =>
            match isShell with
            | false =>
                ∀ vs, ValListHasTypes pFull ss vs paramTys →
                  ∃ callEnv vret f0,
                    bindParams params vs = some callEnv ∧
                    ValHasType pFull ss vret retTy ∧
                    ∀ f ≥ f0, ∀ ffi w h, evalFuel f pFull ffi w h (callEnv ++ cEnv) body = .ok vret h
            | true =>
                ∀ ffi, FfiWellTyped pFull ffi →
                ∀ vs, ValListHasTypes pFull ss vs paramTys →
                ∀ w h,
                  ∃ callEnv vret h' f0,
                    bindParams params vs = some callEnv ∧
                    ValHasType pFull ss vret retTy ∧
                    ∀ f ≥ f0, evalFuel f pFull ffi w h (callEnv ++ cEnv) body = .ok vret h'
        | _ => False
    | .brand name =>
        match _hwr : lookupSchemaWithRest ss name with
        | some (decl, rest) =>
            match v with
            | .vBrand bn raw =>
                bn = name ∧
                ValHasType pFull rest raw decl.baseTy ∧
                ∃ f0, ∀ f ≥ f0, ∀ ffi w h,
                  evalFuel f pFull ffi w h [(decl.param, raw)] decl.pred = .ok (.vBool true) h
            | _ => False
        | none => False
  termination_by (ss.length, 1 + τ.size)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.right; simp [Ty.size] <;> omega)
      | (apply Prod.Lex.right; have hmem := Ty.size_mem_adt (lookupAssoc_some_mem _hlu); simp [Ty.size] at hmem ⊢; exact hmem)
      | (apply Prod.Lex.left; exact lookupSchemaWithRest_length_lt _hwr)

  def ValRecordHasFields (pFull : Program) (ss : List SchemaDecl) (vfs : List (String × Val)) :
      List (String × Ty) → Prop
    | [] => True
    | (k, t) :: rest =>
        (∃ vf, lookupAssoc vfs k = some vf ∧ ValHasType pFull ss vf t) ∧
        ValRecordHasFields pFull ss vfs rest
  termination_by fs => (ss.length, 1 + Ty.fieldsSize fs)
  decreasing_by
    all_goals (apply Prod.Lex.right; simp [Ty.fieldsSize]; omega)

  def ValListHasTypes (pFull : Program) (ss : List SchemaDecl) :
      List Val → List Ty → Prop
    | [], [] => True
    | v :: vs, t :: ts => ValHasType pFull ss v t ∧ ValListHasTypes pFull ss vs ts
    | _, _ => False
  termination_by _ ts => (ss.length, 1 + Ty.listSize ts)
  decreasing_by
    all_goals (apply Prod.Lex.right; simp [Ty.listSize]; omega)
end

/-! ## Unfolding Lemmas for `ValHasType` -/

theorem valHasType_int_iff {pFull ss v} :
    ValHasType pFull ss v .int ↔ ∃ n, v = .vInt n := by
  simp [ValHasType]

theorem valHasType_safeInt_iff {pFull ss v} :
    ValHasType pFull ss v .safeInt ↔ ∃ n, v = .vSafeInt n ∧ inSafeIntRange n = true := by
  simp [ValHasType]

theorem valHasType_str_iff {pFull ss v} :
    ValHasType pFull ss v .str ↔ ∃ s, v = .vStr s := by
  simp [ValHasType]

theorem valHasType_bool_iff {pFull ss v} :
    ValHasType pFull ss v .bool ↔ ∃ b, v = .vBool b := by
  simp [ValHasType]

theorem valHasType_unit_iff {pFull ss v} :
    ValHasType pFull ss v .unit ↔ v = .vUnit := by
  simp [ValHasType]

theorem valHasType_list_iff {pFull ss v elemTy} :
    ValHasType pFull ss v (.list elemTy) ↔
      ∃ xs, v = .vList xs ∧ ∀ x ∈ xs, ValHasType pFull ss x elemTy := by
  simp [ValHasType]

theorem valHasType_option_iff {pFull ss v elemTy} :
    ValHasType pFull ss v (.option elemTy) ↔
      v = .vNone ∨ ∃ x, v = .vSome x ∧ ValHasType pFull ss x elemTy := by
  simp [ValHasType]

theorem valHasType_record_iff {pFull ss v fields} :
    ValHasType pFull ss v (.record fields) ↔
      ∃ vfs, v = .vRecord vfs ∧ ValRecordHasFields pFull ss vfs fields := by
  cases v <;> simp [ValHasType]

theorem valHasType_adt_iff {pFull ss v variants} :
    ValHasType pFull ss v (.adt variants) ↔
      ∃ tag payload payloadTy,
        v = .vAdt tag payload ∧ lookupAssoc variants tag = some payloadTy ∧ ValHasType pFull ss payload payloadTy := by
  cases v with
  | vAdt tag payload =>
      simp only [ValHasType]
      cases hlu : lookupAssoc variants tag with
      | none =>
          constructor
          · intro h; contradiction
          · rintro ⟨t, p, pty, heq, hlu', _⟩; cases heq; simp [hlu] at hlu'
      | some payloadTy =>
          constructor
          · intro h; exact ⟨tag, payload, payloadTy, rfl, hlu, h⟩
          · rintro ⟨t, p, pty, heq, hlu', hv⟩; cases heq; simp [hlu] at hlu'; subst hlu'; exact hv
  | _ => simp [ValHasType]

theorem valHasType_result_iff {pFull ss v okTy errTy} :
    ValHasType pFull ss v (.result okTy errTy) ↔
      (∃ x, v = .vOk x ∧ ValHasType pFull ss x okTy) ∨
      (∃ e, v = .vErr e ∧ ValHasType pFull ss e errTy) := by
  simp [ValHasType]

theorem valHasType_effect_iff {pFull ss v okTy errTy} :
    ValHasType pFull ss v (.effect okTy errTy) ↔
      (∃ x, v = .vEffOk x ∧ ValHasType pFull ss x okTy) ∨
      (∃ e, v = .vEffFail e ∧ ValHasType pFull ss e errTy) := by
  simp [ValHasType]

theorem valHasType_fn_core_iff {pFull ss v paramTys retTy} :
    ValHasType pFull ss v (.fn false paramTys retTy) ↔
      ∃ cEnv params body,
        v = .vClosure cEnv params body ∧
        ∀ vs, ValListHasTypes pFull ss vs paramTys →
          ∃ callEnv vret f0,
            bindParams params vs = some callEnv ∧
            ValHasType pFull ss vret retTy ∧
            ∀ f ≥ f0, ∀ ffi w h, evalFuel f pFull ffi w h (callEnv ++ cEnv) body = .ok vret h := by
  cases v with
  | vClosure cEnv params body =>
      simp only [ValHasType]
      constructor
      · intro h; exact ⟨cEnv, params, body, rfl, h⟩
      · rintro ⟨_, _, _, heq, h⟩; cases heq; exact h
  | _ => simp [ValHasType]

theorem valHasType_fn_shell_iff {pFull ss v paramTys retTy} :
    ValHasType pFull ss v (.fn true paramTys retTy) ↔
      ∃ cEnv params body,
        v = .vClosure cEnv params body ∧
        ∀ ffi, FfiWellTyped pFull ffi →
        ∀ vs, ValListHasTypes pFull ss vs paramTys →
        ∀ w h,
          ∃ callEnv vret h' f0,
            bindParams params vs = some callEnv ∧
            ValHasType pFull ss vret retTy ∧
            ∀ f ≥ f0, evalFuel f pFull ffi w h (callEnv ++ cEnv) body = .ok vret h' := by
  cases v with
  | vClosure cEnv params body =>
      simp only [ValHasType]
      constructor
      · intro h; exact ⟨cEnv, params, body, rfl, h⟩
      · rintro ⟨_, _, _, heq, h⟩; cases heq; exact h
  | _ => simp [ValHasType]

theorem valHasType_brand_iff {pFull ss v name} :
    ValHasType pFull ss v (.brand name) ↔
      ∃ decl rest raw,
        lookupSchemaWithRest ss name = some (decl, rest) ∧
        v = .vBrand name raw ∧
        ValHasType pFull rest raw decl.baseTy ∧
        ∃ f0, ∀ f ≥ f0, ∀ ffi w h,
          evalFuel f pFull ffi w h [(decl.param, raw)] decl.pred = .ok (.vBool true) h := by
  simp only [ValHasType]
  cases hlu : lookupSchemaWithRest ss name with
  | none =>
      constructor
      · intro h; contradiction
      · rintro ⟨d, r, raw, h', _⟩; cases h'
  | some p =>
      rcases p with ⟨decl, rest⟩
      cases v with
      | vBrand bn raw =>
          simp only []
          constructor
          · rintro ⟨rfl, hraw, hpred⟩; exact ⟨decl, rest, raw, rfl, rfl, hraw, hpred⟩
          · rintro ⟨d, r, raw', hlu', heq, hraw, hpred⟩; cases hlu'; cases heq; exact ⟨rfl, hraw, hpred⟩
      | _ =>
          constructor
          · intro h; contradiction
          · rintro ⟨d, r, raw, hlu', heq, _⟩; cases heq

/-! ## Bridging `FfiDataHasType` and `ValHasType` -/

mutual
  theorem ffiDataHasType_iff_valHasType (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
      (hbtS : SchemasBaseWellTyped pFull.schemas) :
      ∀ (ss : List SchemaDecl) (τ : Ty) (v : Val),
        SchemaSuffix ss pFull.schemas →
        checkDataTy ss τ = true →
        (FfiDataHasType pFull ss v τ ↔ ValHasType pFull ss v τ)
    | ss, .int, v, _, _ => by simp [FfiDataHasType, ValHasType]
    | ss, .safeInt, v, _, _ => by simp [FfiDataHasType, ValHasType]
    | ss, .str, v, _, _ => by simp [FfiDataHasType, ValHasType]
    | ss, .bool, v, _, _ => by simp [FfiDataHasType, ValHasType]
    | ss, .unit, v, _, _ => by simp [FfiDataHasType, ValHasType]
    | _, .effect _ _, _, _, hd | _, .fn _ _ _, _, _, hd => by simp [checkDataTy] at hd
    | ss, .list elemTy, v, hsuf, hd => by
        simp only [checkDataTy] at hd
        simp only [FfiDataHasType, valHasType_list_iff]
        constructor
        · rintro ⟨xs, rfl, hxs⟩
          exact ⟨xs, rfl, fun x hx => (ffiDataHasType_iff_valHasType pFull hndS hbtS ss elemTy x hsuf hd).mp (hxs x hx)⟩
        · rintro ⟨xs, rfl, hxs⟩
          exact ⟨xs, rfl, fun x hx => (ffiDataHasType_iff_valHasType pFull hndS hbtS ss elemTy x hsuf hd).mpr (hxs x hx)⟩
    | ss, .option elemTy, v, hsuf, hd => by
        simp only [checkDataTy] at hd
        simp only [FfiDataHasType, valHasType_option_iff]
        constructor
        · rintro (rfl | ⟨x, rfl, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨x, rfl, (ffiDataHasType_iff_valHasType pFull hndS hbtS ss elemTy x hsuf hd).mp hx⟩
        · rintro (rfl | ⟨x, rfl, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨x, rfl, (ffiDataHasType_iff_valHasType pFull hndS hbtS ss elemTy x hsuf hd).mpr hx⟩
    | ss, .record fields, v, hsuf, hd => by
        simp only [checkDataTy, Bool.and_eq_true] at hd
        cases v with
        | vRecord vfs =>
            simp only [FfiDataHasType, valHasType_record_iff]
            have hrec := ffiRecordHasFields_iff_valRecordHasFields pFull hndS hbtS ss fields vfs hsuf hd.2
            constructor
            · intro h; exact ⟨vfs, rfl, hrec.mp h⟩
            · rintro ⟨vfs', heq, h⟩; cases heq; exact hrec.mpr h
        | _ => simp [FfiDataHasType, valHasType_record_iff]
    | ss, .adt variants, v, hsuf, hd => by
        simp only [checkDataTy, Bool.and_eq_true] at hd
        cases v with
        | vAdt tag payload =>
            simp only [FfiDataHasType, valHasType_adt_iff]
            cases hlu : lookupAssoc variants tag with
            | none =>
                constructor
                · intro h; contradiction
                · rintro ⟨_, _, _, heq, hlu', _⟩; cases heq; simp [hlu] at hlu'
            | some payloadTy =>
                have hdt := checkDataTyFields_mem hd.2 (lookupAssoc_some_mem hlu)
                have heq := ffiDataHasType_iff_valHasType pFull hndS hbtS ss payloadTy payload hsuf hdt
                constructor
                · intro h; exact ⟨tag, payload, payloadTy, rfl, hlu, heq.mp h⟩
                · rintro ⟨_, _, _, heqv, hlu', hp⟩; cases heqv; simp [hlu] at hlu'; subst hlu'; exact heq.mpr hp
        | _ =>
            simp only [FfiDataHasType, valHasType_adt_iff]
            constructor
            · intro h; contradiction
            · rintro ⟨_, _, _, heq, _⟩; cases heq
    | ss, .result okTy errTy, v, hsuf, hd => by
        simp only [checkDataTy, Bool.and_eq_true] at hd
        simp only [FfiDataHasType, valHasType_result_iff]
        constructor
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (ffiDataHasType_iff_valHasType pFull hndS hbtS ss okTy x hsuf hd.1).mp hx⟩
          · exact Or.inr ⟨e, rfl, (ffiDataHasType_iff_valHasType pFull hndS hbtS ss errTy e hsuf hd.2).mp he⟩
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (ffiDataHasType_iff_valHasType pFull hndS hbtS ss okTy x hsuf hd.1).mpr hx⟩
          · exact Or.inr ⟨e, rfl, (ffiDataHasType_iff_valHasType pFull hndS hbtS ss errTy e hsuf hd.2).mpr he⟩
    | ss, .brand name, v, hsuf, hd => by
        simp only [checkDataTy, hasSchemaName] at hd
        cases hlu : lookupSchema ss name with
        | none => simp [hlu] at hd
        | some d =>
            rcases lookupSchemaWithRest_some_of_lookupSchema hlu with ⟨rest, _hwr⟩
            have ⟨hfullWR, hsufDecl⟩ := lookupSchemaWithRest_of_suffix hndS hsuf _hwr
            have hsufRest := schemaSuffix_tail hsufDecl
            have ⟨hbtDecl, _⟩ := lookupSchemaWithRest_baseWellTyped hbtS hfullWR
            simp only [valHasType_brand_iff]
            cases v with
            | vBrand bn raw =>
                have heq := ffiDataHasType_iff_valHasType pFull hndS hbtS rest d.baseTy raw hsufRest hbtDecl
                constructor
                · intro hf
                  simp only [FfiDataHasType] at hf
                  rw [_hwr] at hf
                  simp only at hf
                  rcases hf with ⟨rfl, hraw, hpred⟩
                  exact ⟨d, rest, raw, _hwr, rfl, heq.mp hraw, hpred⟩
                · rintro ⟨d', r', raw', hwr', heqv, hraw, hpred⟩
                  rw [_hwr] at hwr'; cases hwr'; cases heqv
                  simp only [FfiDataHasType]; rw [_hwr]
                  exact ⟨trivial, heq.mpr hraw, hpred⟩
            | _ =>
                constructor
                · intro hf
                  simp only [FfiDataHasType] at hf
                  rw [_hwr] at hf
                  simp at hf
                · rintro ⟨_, _, _, _, heq, _⟩; cases heq
  termination_by ss τ _ => (ss.length, 1 + τ.size)
  decreasing_by
    all_goals
      first
      | (apply Prod.Lex.right; simp [Ty.size] <;> omega)
      | (apply Prod.Lex.right; have hmem := Ty.size_mem_adt (lookupAssoc_some_mem hlu); simp [Ty.size] at hmem ⊢; exact hmem)
      | (apply Prod.Lex.left; exact lookupSchemaWithRest_length_lt _hwr)

  theorem ffiRecordHasFields_iff_valRecordHasFields (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
      (hbtS : SchemasBaseWellTyped pFull.schemas) :
      ∀ (ss : List SchemaDecl) (fs : List (String × Ty)) (vfs : List (String × Val)),
        SchemaSuffix ss pFull.schemas →
        checkDataTyFields ss fs = true →
        (FfiRecordHasFields pFull ss vfs fs ↔ ValRecordHasFields pFull ss vfs fs)
    | _, [], _, _, _ => by simp [FfiRecordHasFields, ValRecordHasFields]
    | ss, (k, t) :: rest, vfs, hsuf, hd => by
        simp only [checkDataTyFields, Bool.and_eq_true] at hd
        simp only [FfiRecordHasFields, ValRecordHasFields]
        have ih_t := fun vf => ffiDataHasType_iff_valHasType pFull hndS hbtS ss t vf hsuf hd.1
        have ih_r := ffiRecordHasFields_iff_valRecordHasFields pFull hndS hbtS ss rest vfs hsuf hd.2
        constructor
        · rintro ⟨⟨vf, hlu, hvf⟩, hrest⟩
          exact ⟨⟨vf, hlu, (ih_t vf).mp hvf⟩, ih_r.mp hrest⟩
        · rintro ⟨⟨vf, hlu, hvf⟩, hrest⟩
          exact ⟨⟨vf, hlu, (ih_t vf).mpr hvf⟩, ih_r.mpr hrest⟩
  termination_by ss fs _ => (ss.length, 1 + Ty.fieldsSize fs)
  decreasing_by
    all_goals (apply Prod.Lex.right; simp [Ty.fieldsSize]; omega)
end


/-! ## Argument, Record Field, and Environment Typing Helpers -/

def ArgsHaveType (pFull : Program) (ss : List SchemaDecl) :
    List Val → List (String × Ty) → Prop
  | [], [] => True
  | v :: vs, (_, τ) :: ps => ValHasType pFull ss v τ ∧ ArgsHaveType pFull ss vs ps
  | _, _ => False

theorem argsHaveType_iff_valListHasTypes (pFull : Program) (ss : List SchemaDecl) :
    ∀ (vs : List Val) (ps : List (String × Ty)),
      ArgsHaveType pFull ss vs ps ↔ ValListHasTypes pFull ss vs (ps.map Prod.snd)
  | [], [] => by simp [ArgsHaveType, ValListHasTypes]
  | v :: vs, (_, τ) :: ps => by
      simp only [ArgsHaveType, List.map_cons, ValListHasTypes]
      exact and_congr_right (fun _ => argsHaveType_iff_valListHasTypes pFull ss vs ps)
  | [], _ :: _ | _ :: _, [] => by simp [ArgsHaveType, ValListHasTypes]

theorem valRecordHasFields_lookup {pFull : Program} {ss : List SchemaDecl}
    {vfs : List (String × Val)} {fs : List (String × Ty)}
    (hr : ValRecordHasFields pFull ss vfs fs) {k : String} {t : Ty}
    (hlu : lookupAssoc fs k = some t) :
    ∃ v, lookupAssoc vfs k = some v ∧ ValHasType pFull ss v t := by
  induction fs with
  | nil => simp [lookupAssoc] at hlu
  | cons hd tl ih =>
      rcases hd with ⟨k', t'⟩
      simp only [ValRecordHasFields] at hr
      by_cases heq : k' = k
      · subst heq
        simp only [lookupAssoc_cons_eq] at hlu
        cases hlu
        exact hr.1
      · rw [lookupAssoc_cons_ne t' tl heq] at hlu
        exact ih hr.2 hlu

theorem valRecordHasFields_prepend_fresh {pFull : Program} {ss : List SchemaDecl}
    {vfs : List (String × Val)} {fs : List (String × Ty)} {k : String} {v : Val}
    (hf : hasKey vfs k = false) (hr : ValRecordHasFields pFull ss vfs fs) :
    ValRecordHasFields pFull ss ((k, v) :: vfs) fs := by
  induction fs with
  | nil => simp [ValRecordHasFields]
  | cons hd tl ih =>
      rcases hd with ⟨k', t'⟩
      simp only [ValRecordHasFields] at hr ⊢
      rcases hr with ⟨⟨vf, hlu, hvt⟩, hrest⟩
      refine ⟨⟨vf, ?_, hvt⟩, ih hrest⟩
      by_cases heq : k = k'
      · subst heq
        rw [hasKey_eq_false_iff] at hf
        rw [hf] at hlu
        cases hlu
      · rw [lookupAssoc_cons_ne v vfs heq]
        exact hlu

theorem valRecordHasFields_cons_fresh {pFull : Program} {ss : List SchemaDecl}
    {vfs : List (String × Val)} {fs : List (String × Ty)} {k : String} {v : Val} {t : Ty}
    (hf : hasKey vfs k = false) (hvt : ValHasType pFull ss v t)
    (hr : ValRecordHasFields pFull ss vfs fs) :
    ValRecordHasFields pFull ss ((k, v) :: vfs) ((k, t) :: fs) := by
  simp only [ValRecordHasFields]
  exact ⟨⟨v, lookupAssoc_cons_eq k v vfs, hvt⟩, valRecordHasFields_prepend_fresh hf hr⟩

theorem evalRecordFields_hasKey (fn : Heap → Env → Expr → Outcome) :
    ∀ (h : Heap) (env : Env) (fs : List (String × Expr)) (vfs : List (String × Val)) (h' : Heap),
      evalRecordFields fn h env fs = .done vfs h' →
      ∀ x, hasKey vfs x = hasKey fs x
  | h, env, [], vfs, h', heq, x => by
      simp only [evalRecordFields] at heq
      cases heq
      rfl
  | h, env, (k, e) :: rest, vfs, h', heq, x => by
      simp only [evalRecordFields] at heq
      cases hf : fn h env e with
      | thrown _ _ | stuck | outOfFuel => simp [hf] at heq
      | ok v h1 =>
          simp only [hf] at heq
          cases hr : evalRecordFields fn h1 env rest with
          | abort _ => simp [hr] at heq
          | done vfs' h2 =>
              simp only [hr] at heq
              cases heq
              by_cases hkx : k = x
              · subst hkx; simp [hasKey]
              · simp only [hasKey, lookupAssoc_cons_ne _ _ hkx]
                exact evalRecordFields_hasKey fn h1 env rest vfs' h' hr x

def EnvHasType (pFull : Program) (ss : List SchemaDecl) (env : Env) (Γ : TyEnv) : Prop :=
  ∀ x τ, lookupAssoc Γ x = some τ → ∃ v, lookupAssoc env x = some v ∧ ValHasType pFull ss v τ

theorem envHasType_nil (pFull : Program) (ss : List SchemaDecl) :
    EnvHasType pFull ss [] [] := by
  intro x τ h; simp [lookupAssoc] at h

theorem envHasType_cons {pFull : Program} {ss : List SchemaDecl} {env : Env} {Γ : TyEnv}
    {x : String} {v : Val} {τ : Ty}
    (henv : EnvHasType pFull ss env Γ) (hv : ValHasType pFull ss v τ) :
    EnvHasType pFull ss ((x, v) :: env) ((x, τ) :: Γ) := by
  intro y ty hlu
  by_cases hxy : x = y
  · subst hxy; simp only [lookupAssoc_cons_eq] at hlu ⊢; cases hlu; exact ⟨v, rfl, hv⟩
  · rw [lookupAssoc_cons_ne τ Γ hxy] at hlu
    rw [lookupAssoc_cons_ne v env hxy]
    exact henv y ty hlu

theorem bindParams_some_of_valListHasTypes {pFull : Program} {ss : List SchemaDecl} :
    ∀ {ps : List (String × Ty)} {vs : List Val},
      ValListHasTypes pFull ss vs (ps.map Prod.snd) →
      ∃ env, bindParams ps vs = some env
  | [], [], _ => ⟨[], rfl⟩
  | (k, _) :: ps, v :: vs, h => by
      simp only [List.map_cons, ValListHasTypes] at h
      rcases bindParams_some_of_valListHasTypes h.2 with ⟨env', hb⟩
      exact ⟨(k, v) :: env', by simp [bindParams, hb]⟩
  | [], _ :: _, h | _ :: _, [], h => by
      simp [ValListHasTypes] at h

theorem envHasType_bindParams_append {pFull : Program} {ss : List SchemaDecl}
    {env : Env} {Γ : TyEnv} (henv : EnvHasType pFull ss env Γ) :
    ∀ {ps : List (String × Ty)} {vs : List Val} {callEnv : Env},
      bindParams ps vs = some callEnv →
      ValListHasTypes pFull ss vs (ps.map Prod.snd) →
      EnvHasType pFull ss (callEnv ++ env) (ps ++ Γ)
  | [], [], callEnv, hb, _ => by
      simp [bindParams] at hb; cases hb; exact henv
  | (k, t) :: ps, v :: vs, callEnv, hb, hvs => by
      simp only [List.map_cons, ValListHasTypes] at hvs
      simp only [bindParams] at hb
      cases hbr : bindParams ps vs with
      | none => simp [hbr] at hb
      | some restEnv =>
          rw [hbr] at hb
          cases hb
          exact envHasType_cons (envHasType_bindParams_append henv hbr hvs.2) hvs.1
  | [], _ :: _, _, hb, _ | _ :: _, [], _, hb, _ => by
      simp [bindParams] at hb

theorem envHasType_bindParams_of_valList {pFull : Program} {ss : List SchemaDecl}
    {ps : List (String × Ty)} {vs : List Val} {callEnv : Env}
    (hb : bindParams ps vs = some callEnv)
    (hvs : ValListHasTypes pFull ss vs (ps.map Prod.snd)) :
    EnvHasType pFull ss callEnv ps := by
  have := envHasType_bindParams_append (envHasType_nil pFull ss) hb hvs
  simpa using this

theorem ffiArgs_of_valListHasTypes (pFull : Program)
    (hndS : noDupSchemas pFull.schemas = true) (hbtS : SchemasBaseWellTyped pFull.schemas) :
    ∀ (ps : List (String × Ty)) (vs : List Val),
      (∀ p ∈ ps, checkDataTy pFull.schemas p.2 = true) →
      ValListHasTypes pFull pFull.schemas vs (ps.map Prod.snd) →
      FfiArgsDataHaveType pFull pFull.schemas vs ps
  | [], [], _, _ => trivial
  | (k, t) :: ps, v :: vs, hp, hvs => by
      simp only [List.map_cons, ValListHasTypes] at hvs
      simp only [FfiArgsDataHaveType]
      have hdt : checkDataTy pFull.schemas t = true := hp (k, t) (List.Mem.head _)
      refine ⟨(ffiDataHasType_iff_valHasType pFull hndS hbtS pFull.schemas t v
        (schemaSuffix_refl _) hdt).mpr hvs.1, ?_⟩
      exact ffiArgs_of_valListHasTypes pFull hndS hbtS ps vs (fun p h => hp p (List.Mem.tail _ h)) hvs.2
  | [], _ :: _, _, hvs | _ :: _, [], _, hvs => by
      simp [ValListHasTypes] at hvs

/-! ## Schema Suffix Invariance for `ValHasType` -/

mutual
  theorem valHasType_iff_of_schemaSuffix (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
      (hbtS : SchemasBaseWellTyped pFull.schemas) :
      ∀ (ss : List SchemaDecl) (τ : Ty) (v : Val),
        SchemaSuffix ss pFull.schemas →
        checkTy true ss τ = true →
        (ValHasType pFull ss v τ ↔ ValHasType pFull pFull.schemas v τ)
    | ss, .int, v, _, _ => by simp [valHasType_int_iff]
    | ss, .safeInt, v, _, _ => by simp [valHasType_safeInt_iff]
    | ss, .str, v, _, _ => by simp [valHasType_str_iff]
    | ss, .bool, v, _, _ => by simp [valHasType_bool_iff]
    | ss, .unit, v, _, _ => by simp [valHasType_unit_iff]
    | ss, .list elemTy, v, hsuf, hc => by
        simp only [checkTy] at hc
        simp only [valHasType_list_iff]
        have ih := fun x => valHasType_iff_of_schemaSuffix pFull hndS hbtS ss elemTy x hsuf hc
        constructor
        · rintro ⟨xs, rfl, hxs⟩; exact ⟨xs, rfl, fun x hx => (ih x).mp (hxs x hx)⟩
        · rintro ⟨xs, rfl, hxs⟩; exact ⟨xs, rfl, fun x hx => (ih x).mpr (hxs x hx)⟩
    | ss, .option elemTy, v, hsuf, hc => by
        simp only [checkTy] at hc
        simp only [valHasType_option_iff]
        have ih := fun x => valHasType_iff_of_schemaSuffix pFull hndS hbtS ss elemTy x hsuf hc
        constructor
        · rintro (rfl | ⟨x, rfl, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨x, rfl, (ih x).mp hx⟩
        · rintro (rfl | ⟨x, rfl, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨x, rfl, (ih x).mpr hx⟩
    | ss, .record fields, v, hsuf, hc => by
        simp only [checkTy, Bool.and_eq_true] at hc
        cases v with
        | vRecord vfs =>
            simp only [valHasType_record_iff, Val.vRecord.injEq, exists_eq_left']
            exact valRecordHasFields_iff_of_schemaSuffix pFull hndS hbtS ss fields vfs hsuf hc.2
        | _ => simp [valHasType_record_iff]
    | ss, .adt variants, v, hsuf, hc => by
        simp only [checkTy, Bool.and_eq_true] at hc
        cases v with
        | vAdt tag payload =>
            simp only [valHasType_adt_iff]
            cases hlu : lookupAssoc variants tag with
            | none =>
                constructor
                · rintro ⟨_, _, _, heq, hlu', _⟩; cases heq; simp [hlu] at hlu'
                · rintro ⟨_, _, _, heq, hlu', _⟩; cases heq; simp [hlu] at hlu'
            | some payloadTy =>
                have hct := checkTyFields_mem hc.2 (lookupAssoc_some_mem hlu)
                have ih := valHasType_iff_of_schemaSuffix pFull hndS hbtS ss payloadTy payload hsuf hct
                constructor
                · rintro ⟨_, _, _, heq, hlu', hp⟩; cases heq; simp [hlu] at hlu'; subst hlu'
                  exact ⟨tag, payload, payloadTy, rfl, hlu, ih.mp hp⟩
                · rintro ⟨_, _, _, heq, hlu', hp⟩; cases heq; simp [hlu] at hlu'; subst hlu'
                  exact ⟨tag, payload, payloadTy, rfl, hlu, ih.mpr hp⟩
        | _ =>
            simp only [valHasType_adt_iff]
            constructor <;> (rintro ⟨_, _, _, heq, _⟩; cases heq)
    | ss, .result okTy errTy, v, hsuf, hc => by
        simp only [checkTy, Bool.and_eq_true] at hc
        simp only [valHasType_result_iff]
        have iho := fun x => valHasType_iff_of_schemaSuffix pFull hndS hbtS ss okTy x hsuf hc.1
        have ihe := fun e => valHasType_iff_of_schemaSuffix pFull hndS hbtS ss errTy e hsuf hc.2
        constructor
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (iho x).mp hx⟩
          · exact Or.inr ⟨e, rfl, (ihe e).mp he⟩
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (iho x).mpr hx⟩
          · exact Or.inr ⟨e, rfl, (ihe e).mpr he⟩
    | ss, .effect okTy errTy, v, hsuf, hc => by
        simp only [checkTy, Bool.true_and, Bool.and_eq_true] at hc
        simp only [valHasType_effect_iff]
        have iho := fun x => valHasType_iff_of_schemaSuffix pFull hndS hbtS ss okTy x hsuf hc.1
        have ihe := fun e => valHasType_iff_of_schemaSuffix pFull hndS hbtS ss errTy e hsuf hc.2
        constructor
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (iho x).mp hx⟩
          · exact Or.inr ⟨e, rfl, (ihe e).mp he⟩
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (iho x).mpr hx⟩
          · exact Or.inr ⟨e, rfl, (ihe e).mpr he⟩
    | ss, .fn isShell paramTys retTy, v, hsuf, hc => by
        simp only [checkTy, Bool.true_and, Bool.or_true, Bool.and_eq_true] at hc
        have hps : checkTyList true ss paramTys = true := by
          cases isShell
          · exact checkTyList_core_to_shell ss paramTys hc.1
          · exact hc.1
        have hrt : checkTy true ss retTy = true := by
          cases isShell
          · exact checkTy_core_to_shell ss retTy hc.2
          · exact hc.2
        have ih_ps := fun vs => valListHasTypes_iff_of_schemaSuffix pFull hndS hbtS ss paramTys vs hsuf hps
        have ih_rt := fun vr => valHasType_iff_of_schemaSuffix pFull hndS hbtS ss retTy vr hsuf hrt
        cases isShell
        · simp only [valHasType_fn_core_iff]
          constructor
          · rintro ⟨cEnv, ps, body, rfl, hfn⟩
            refine ⟨cEnv, ps, body, rfl, fun vs hvs => ?_⟩
            rcases hfn vs ((ih_ps vs).mpr hvs) with ⟨ce, vr, f0, hb, hvr, hev⟩
            exact ⟨ce, vr, f0, hb, (ih_rt vr).mp hvr, hev⟩
          · rintro ⟨cEnv, ps, body, rfl, hfn⟩
            refine ⟨cEnv, ps, body, rfl, fun vs hvs => ?_⟩
            rcases hfn vs ((ih_ps vs).mp hvs) with ⟨ce, vr, f0, hb, hvr, hev⟩
            exact ⟨ce, vr, f0, hb, (ih_rt vr).mpr hvr, hev⟩
        · simp only [valHasType_fn_shell_iff]
          constructor
          · rintro ⟨cEnv, ps, body, rfl, hfn⟩
            refine ⟨cEnv, ps, body, rfl, fun ffi hffi vs hvs w h => ?_⟩
            rcases hfn ffi hffi vs ((ih_ps vs).mpr hvs) w h with ⟨ce, vr, h', f0, hb, hvr, hev⟩
            exact ⟨ce, vr, h', f0, hb, (ih_rt vr).mp hvr, hev⟩
          · rintro ⟨cEnv, ps, body, rfl, hfn⟩
            refine ⟨cEnv, ps, body, rfl, fun ffi hffi vs hvs w h => ?_⟩
            rcases hfn ffi hffi vs ((ih_ps vs).mp hvs) w h with ⟨ce, vr, h', f0, hb, hvr, hev⟩
            exact ⟨ce, vr, h', f0, hb, (ih_rt vr).mpr hvr, hev⟩
    | ss, .brand name, v, hsuf, hc => by
        simp only [checkTy, hasSchemaName] at hc
        cases hlu : lookupSchema ss name with
        | none => simp [hlu] at hc
        | some decl =>
            rcases lookupSchemaWithRest_some_of_lookupSchema hlu with ⟨rest, hwr⟩
            have ⟨hfullWR, _⟩ := lookupSchemaWithRest_of_suffix hndS hsuf hwr
            simp only [valHasType_brand_iff]
            constructor
            · rintro ⟨d', r', raw, hwr', rfl, hraw, hpred⟩
              rw [hwr] at hwr'; cases hwr'
              exact ⟨decl, rest, raw, hfullWR, rfl, hraw, hpred⟩
            · rintro ⟨d', r', raw, hwr', rfl, hraw, hpred⟩
              rw [hfullWR] at hwr'; cases hwr'
              exact ⟨decl, rest, raw, hwr, rfl, hraw, hpred⟩
  termination_by _ τ _ => τ.size
  decreasing_by
    all_goals
      first
      | (simp [Ty.size] <;> omega)
      | (have hmem := Ty.size_mem_adt (lookupAssoc_some_mem hlu); simp [Ty.size] at hmem ⊢; exact hmem)

  theorem valRecordHasFields_iff_of_schemaSuffix (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
      (hbtS : SchemasBaseWellTyped pFull.schemas) :
      ∀ (ss : List SchemaDecl) (fs : List (String × Ty)) (vfs : List (String × Val)),
        SchemaSuffix ss pFull.schemas →
        checkTyFields true ss fs = true →
        (ValRecordHasFields pFull ss vfs fs ↔ ValRecordHasFields pFull pFull.schemas vfs fs)
    | _, [], _, _, _ => by simp [ValRecordHasFields]
    | ss, (k, t) :: rest, vfs, hsuf, hc => by
        simp only [checkTyFields, Bool.and_eq_true] at hc
        simp only [ValRecordHasFields]
        have iht := fun vf => valHasType_iff_of_schemaSuffix pFull hndS hbtS ss t vf hsuf hc.1
        have ihr := valRecordHasFields_iff_of_schemaSuffix pFull hndS hbtS ss rest vfs hsuf hc.2
        constructor
        · rintro ⟨⟨vf, hlu, hvf⟩, hr⟩; exact ⟨⟨vf, hlu, (iht vf).mp hvf⟩, ihr.mp hr⟩
        · rintro ⟨⟨vf, hlu, hvf⟩, hr⟩; exact ⟨⟨vf, hlu, (iht vf).mpr hvf⟩, ihr.mpr hr⟩
  termination_by _ fs _ => Ty.fieldsSize fs
  decreasing_by
    all_goals (simp [Ty.fieldsSize]; omega)

  theorem valListHasTypes_iff_of_schemaSuffix (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
      (hbtS : SchemasBaseWellTyped pFull.schemas) :
      ∀ (ss : List SchemaDecl) (ts : List Ty) (vs : List Val),
        SchemaSuffix ss pFull.schemas →
        checkTyList true ss ts = true →
        (ValListHasTypes pFull ss vs ts ↔ ValListHasTypes pFull pFull.schemas vs ts)
    | _, [], [], _, _ => by simp [ValListHasTypes]
    | ss, t :: ts, v :: vs, hsuf, hc => by
        simp only [checkTyList, Bool.and_eq_true] at hc
        simp only [ValListHasTypes]
        have iht := valHasType_iff_of_schemaSuffix pFull hndS hbtS ss t v hsuf hc.1
        have ihts := valListHasTypes_iff_of_schemaSuffix pFull hndS hbtS ss ts vs hsuf hc.2
        exact and_congr iht ihts
    | _, [], _ :: _, _, _ | _, _ :: _, [], _, _ => by simp [ValListHasTypes]
  termination_by _ ts _ => Ty.listSize ts
  decreasing_by
    all_goals (simp [Ty.listSize]; omega)
end

/-! ## Theorem 13: Structural Subtyping Subsumption -/

private theorem valRecordHasFields_of_sub {pFull : Program} {ss : List SchemaDecl}
    {vfs : List (String × Val)} {fs1 fs2 : List (String × Ty)}
    (hr1 : ValRecordHasFields pFull ss vfs fs1)
    (hall : ∀ p ∈ fs2, match lookupAssoc fs1 p.1 with
      | some t1 => ∀ v, ValHasType pFull ss v t1 → ValHasType pFull ss v p.2
      | none => False) :
    ValRecordHasFields pFull ss vfs fs2 := by
  induction fs2 with
  | nil => simp [ValRecordHasFields]
  | cons hd tl ih =>
      rcases hd with ⟨k2, t2⟩
      simp only [ValRecordHasFields]
      refine ⟨?_, ih (fun p hp => hall p (List.Mem.tail _ hp))⟩
      have hhead := hall (k2, t2) (List.Mem.head _)
      cases hlu : lookupAssoc fs1 k2 with
      | none => simp [hlu] at hhead
      | some t1 =>
          simp only [hlu] at hhead
          rcases valRecordHasFields_lookup hr1 hlu with ⟨vf, hvlu, hvf⟩
          exact ⟨vf, hvlu, hhead vf hvf⟩

private theorem valListHasTypes_contravariant {pFull : Program} {ss : List SchemaDecl} :
    ∀ (ps1 ps2 : List Ty) (vs : List Val),
      ps1.length = ps2.length →
      (∀ pq ∈ ps1.zip ps2, ∀ v, ValHasType pFull ss v pq.2 → ValHasType pFull ss v pq.1) →
      ValListHasTypes pFull ss vs ps2 →
      ValListHasTypes pFull ss vs ps1
  | [], [], [], _, _, _ => by simp [ValListHasTypes]
  | p1 :: r1, p2 :: r2, v :: vs, hlen, hzip, hvs => by
      simp only [ValListHasTypes] at hvs ⊢
      have hhd := hzip (p1, p2) (by simp)
      refine ⟨hhd v hvs.1, valListHasTypes_contravariant r1 r2 vs (by simpa using hlen) ?_ hvs.2⟩
      intro pq hpq
      exact hzip pq (by simp [hpq])
  | [], _ :: _, _, hlen, _, _ | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, hvs => by simp [ValListHasTypes] at hvs
  | [], [], _ :: _, _, _, hvs => by simp [ValListHasTypes] at hvs

theorem subTyFuel_sound (pFull : Program) (ss : List SchemaDecl) :
    ∀ (k : Nat) (a b : Ty) (v : Val),
      subTyFuel k a b = true →
      ValHasType pFull ss v a →
      ValHasType pFull ss v b
  | 0, _, _, _, h, _ => by simp [subTyFuel] at h
  | k + 1, a, b, v, h, hv => by
      cases a <;> cases b <;>
        try (simp only [subTyFuel] at h; contradiction)
      · exact hv
      · exact hv
      · exact hv
      · exact hv
      · exact hv
      · simp only [subTyFuel] at h
        rw [valHasType_list_iff] at hv ⊢
        rcases hv with ⟨xs, rfl, hxs⟩
        exact ⟨xs, rfl, fun x hx => subTyFuel_sound pFull ss k _ _ x h (hxs x hx)⟩
      · simp only [subTyFuel] at h
        rw [valHasType_option_iff] at hv ⊢
        rcases hv with rfl | ⟨x, rfl, hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, rfl, subTyFuel_sound pFull ss k _ _ x h hx⟩
      · rename_i fs1 fs2
        simp only [subTyFuel, List.all_eq_true] at h
        cases v with
        | vRecord vfs =>
            rw [valHasType_record_iff] at hv ⊢
            rcases hv with ⟨vfs', heq, hr1⟩; cases heq
            refine ⟨vfs, rfl, valRecordHasFields_of_sub hr1 ?_⟩
            intro p hp
            have hkp := h p hp
            cases hlu : lookupAssoc fs1 p.1 with
            | none => simp [hlu] at hkp
            | some t1 =>
                simp only [hlu] at hkp ⊢
                exact fun x hx => subTyFuel_sound pFull ss k t1 p.2 x hkp hx
        | _ => rw [valHasType_record_iff] at hv; rcases hv with ⟨_, heq, _⟩; cases heq
      · rename_i vs1 vs2
        simp only [subTyFuel, List.all_eq_true] at h
        cases v with
        | vAdt tag payload =>
            rw [valHasType_adt_iff] at hv ⊢
            rcases hv with ⟨t, p, pty1, heq, hlu1, hp⟩
            cases heq
            have hmem := lookupAssoc_some_mem hlu1
            have hkp := h (tag, pty1) hmem
            cases hlu2 : lookupAssoc vs2 tag with
            | none => simp [hlu2] at hkp
            | some pty2 =>
                simp only [hlu2] at hkp
                exact ⟨tag, payload, pty2, rfl, hlu2, subTyFuel_sound pFull ss k pty1 pty2 payload hkp hp⟩
        | _ => rw [valHasType_adt_iff] at hv; rcases hv with ⟨_, _, _, heq, _⟩; cases heq
      · rename_i o1 e1 o2 e2
        simp only [subTyFuel, Bool.and_eq_true] at h
        rw [valHasType_result_iff] at hv ⊢
        rcases hv with ⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩
        · exact Or.inl ⟨x, rfl, subTyFuel_sound pFull ss k o1 o2 x h.1 hx⟩
        · exact Or.inr ⟨e, rfl, subTyFuel_sound pFull ss k e1 e2 e h.2 he⟩
      · rename_i o1 e1 o2 e2
        simp only [subTyFuel, Bool.and_eq_true] at h
        rw [valHasType_effect_iff] at hv ⊢
        rcases hv with ⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩
        · exact Or.inl ⟨x, rfl, subTyFuel_sound pFull ss k o1 o2 x h.1 hx⟩
        · exact Or.inr ⟨e, rfl, subTyFuel_sound pFull ss k e1 e2 e h.2 he⟩
      · rename_i s1 ps1 r1 s2 ps2 r2
        simp only [subTyFuel, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        rcases h with ⟨⟨⟨hs, hlen⟩, hzip⟩, hr⟩
        have hcont := fun vs => valListHasTypes_contravariant (pFull := pFull) (ss := ss) ps1 ps2 vs
          hlen (fun pq hpq x hx => subTyFuel_sound pFull ss k pq.2 pq.1 x (hzip pq hpq) hx)
        cases s1 <;> cases s2
        · rw [valHasType_fn_core_iff] at hv ⊢
          rcases hv with ⟨cEnv, params, body, rfl, hfn⟩
          refine ⟨cEnv, params, body, rfl, fun vs hvs => ?_⟩
          rcases hfn vs (hcont vs hvs) with ⟨ce, vr, f0, hb, hvr, hev⟩
          exact ⟨ce, vr, f0, hb, subTyFuel_sound pFull ss k r1 r2 vr hr hvr, hev⟩
        · rw [valHasType_fn_core_iff] at hv
          rw [valHasType_fn_shell_iff]
          rcases hv with ⟨cEnv, params, body, rfl, hfn⟩
          refine ⟨cEnv, params, body, rfl, fun ffi _ vs hvs w hh => ?_⟩
          rcases hfn vs (hcont vs hvs) with ⟨ce, vr, f0, hb, hvr, hev⟩
          exact ⟨ce, vr, hh, f0, hb, subTyFuel_sound pFull ss k r1 r2 vr hr hvr, fun f hf => hev f hf ffi w hh⟩
        · simp at hs
        · rw [valHasType_fn_shell_iff] at hv ⊢
          rcases hv with ⟨cEnv, params, body, rfl, hfn⟩
          refine ⟨cEnv, params, body, rfl, fun ffi hffi vs hvs w hh => ?_⟩
          rcases hfn ffi hffi vs (hcont vs hvs) w hh with ⟨ce, vr, h', f0, hb, hvr, hev⟩
          exact ⟨ce, vr, h', f0, hb, subTyFuel_sound pFull ss k r1 r2 vr hr hvr, hev⟩
      · rename_i n1 n2
        simp only [subTyFuel, beq_iff_eq] at h
        rw [h] at hv
        exact hv

theorem valHasType_subsumption {pFull : Program} {ss : List SchemaDecl} {v : Val} {a b : Ty}
    (hsub : subTy a b = true) (hv : ValHasType pFull ss v a) :
    ValHasType pFull ss v b := by
  simp only [subTy, Bool.or_eq_true] at hsub
  rcases hsub with hbeq | hfuel
  · have heq := (Ty.beq_eq_true_iff a b).mp hbeq
    subst heq; exact hv
  · exact subTyFuel_sound pFull ss (a.size + b.size) a b v hfuel hv

/-- Theorem 13: Structural Subtyping Subsumption Soundness (`subTy` preserves semantic typing). -/
theorem soundness_structural_subtyping {prog : Program} {ss : List SchemaDecl} {v : Val} {sub sup : Ty}
    (hsub : subTy sub sup = true) (hv : ValHasType prog ss v sub) :
    ValHasType prog ss v sup :=
  valHasType_subsumption hsub hv

/-! ## Soundness State Invariants & Switch Case Spec -/

def SchemasPredSound (ss : List SchemaDecl) (pFull : Program) : Prop :=
  ∀ name decl rest,
    lookupSchemaWithRest ss name = some (decl, rest) →
    ∀ v, ValHasType pFull pFull.schemas v decl.baseTy →
      ∃ b f0, ∀ f ≥ f0, ∀ ffi w h,
        evalFuel f pFull ffi w h [(decl.param, v)] decl.pred = .ok (.vBool b) h

def FuncsCoreSound (fs : List FuncDecl) (pFull : Program) : Prop :=
  ∀ name f,
    lookupFunc fs name = some f →
    f.layer = .core →
    ∀ vs, ValListHasTypes pFull pFull.schemas vs (f.params.map Prod.snd) →
      ∃ fnEnv vret f0,
        bindParams f.params vs = some fnEnv ∧
        ValHasType pFull pFull.schemas vret f.retTy ∧
        ∀ fuel ≥ f0, ∀ ffi w h,
          evalFuel fuel pFull ffi w h fnEnv f.body = .ok vret h

def FuncsShellSound (fs : List FuncDecl) (pFull : Program) : Prop :=
  ∀ name f,
    lookupFunc fs name = some f →
    f.layer = .shell →
    ∀ ffi, FfiWellTyped pFull ffi →
    ∀ vs, ValListHasTypes pFull pFull.schemas vs (f.params.map Prod.snd) →
    ∀ w h,
      ∃ fnEnv vret h' f0,
        bindParams f.params vs = some fnEnv ∧
        ValHasType pFull pFull.schemas vret f.retTy ∧
        ∀ fuel ≥ f0,
          evalFuel fuel pFull ffi w h fnEnv f.body = .ok vret h'

theorem funcSuffix_nil (full : List FuncDecl) : FuncSuffix [] full :=
  ⟨full, by simp⟩

theorem funcsCoreSound_of_suffix {fs full : List FuncDecl} {pFull : Program}
    (hnd : noDupFuncs full = true) (hsuf : FuncSuffix fs full)
    (hcore : FuncsCoreSound full pFull) : FuncsCoreSound fs pFull := by
  intro name f hlu hl vs hvs
  exact hcore name f (lookupFunc_of_suffix hnd hsuf hlu) hl vs hvs

theorem funcsShellSound_of_suffix {fs full : List FuncDecl} {pFull : Program}
    (hnd : noDupFuncs full = true) (hsuf : FuncSuffix fs full)
    (hshell : FuncsShellSound full pFull) : FuncsShellSound fs pFull := by
  intro name f hlu hl ffi hffi vs hvs w h
  exact hshell name f (lookupFunc_of_suffix hnd hsuf hlu) hl ffi hffi vs hvs w h

theorem checkSwitchCases_spec (pFull : Program) (layer : Layer) (prog : Program) (Γ : TyEnv)
    (variants : List (String × Ty)) :
    ∀ (cs : List (String × String × Expr)) (accTy outTy : Ty),
      checkSwitchCases layer prog Γ variants accTy cs = some outTy →
      (∀ v, ValHasType pFull pFull.schemas v accTy → ValHasType pFull pFull.schemas v outTy) ∧
      (∀ t b ex, (t, b, ex) ∈ cs →
        ∃ pty bTy,
          lookupAssoc variants t = some pty ∧
          checkExpr layer prog ((b, pty) :: Γ) ex = some bTy ∧
          (∀ v, ValHasType pFull pFull.schemas v bTy → ValHasType pFull pFull.schemas v outTy))
  | [], accTy, outTy, hc => by
      simp only [checkSwitchCases] at hc
      cases hc
      exact ⟨fun _ hv => hv, fun _ _ _ hm => by simp at hm⟩
  | (tag, binder, body) :: rest, accTy, outTy, hc => by
      simp only [checkSwitchCases] at hc
      cases hlu : lookupAssoc variants tag with
      | none => simp [hlu] at hc
      | some payloadTy =>
          simp only [hlu] at hc
          cases hbody : checkExpr layer prog ((binder, payloadTy) :: Γ) body with
          | none => simp [hbody] at hc
          | some bTy =>
              simp only [hbody] at hc
              cases hj : joinSubTy accTy bTy with
              | none => simp [hj] at hc
              | some merged =>
                  simp only [hj] at hc
                  have ⟨hmono, hrest⟩ := checkSwitchCases_spec pFull layer prog Γ variants rest merged outTy hc
                  have ⟨hsubAcc, hsubB⟩ := joinSubTy_sub hj
                  constructor
                  · intro v hv
                    exact hmono v (valHasType_subsumption hsubAcc hv)
                  · intro t b ex hm
                    rw [List.mem_cons] at hm
                    rcases hm with heq | htl
                    · cases heq
                      exact ⟨payloadTy, bTy, hlu, hbody, fun v hv => hmono v (valHasType_subsumption hsubB hv)⟩
                    · exact hrest t b ex htl

/-! ## Pure Core Expression Soundness (`checkExpr_core_sound`) -/

def CoreExprSound (pFull : Program) (Γ : TyEnv) (e : Expr) (τ : Ty) : Prop :=
  ∀ env, EnvHasType pFull pFull.schemas env Γ →
    ∃ v f0,
      ValHasType pFull pFull.schemas v τ ∧
      ∀ f ≥ f0, ∀ ffi w h, evalFuel f pFull ffi w h env e = .ok v h

private theorem evalExprList_core_sound_elems (pFull : Program) (prog : Program) (Γ : TyEnv)
    (env : Env) (elemTy : Ty) :
    ∀ (es : List Expr),
      checkListElems .core prog Γ elemTy es = true →
      (∀ e ∈ es, ∀ ty, checkExpr .core prog Γ e = some ty → CoreExprSound pFull Γ e ty) →
      EnvHasType pFull pFull.schemas env Γ →
      ∃ vs f0,
        (∀ v ∈ vs, ValHasType pFull pFull.schemas v elemTy) ∧
        ∀ f ≥ f0, ∀ ffi w h, evalExprList (evalFuel f pFull ffi w) h env es = .done vs h
  | [], _, _, _ => ⟨[], 0, fun _ hm => by simp at hm, fun _ _ _ _ _ => rfl⟩
  | e :: es, hc, hs, henv => by
      simp only [checkListElems] at hc
      cases he : checkExpr .core prog Γ e with
      | none => simp [he] at hc
      | some ty =>
          simp only [he, Bool.and_eq_true] at hc
          rcases hs e (List.Mem.head _) ty he env henv with ⟨v, f1, hv, hev1⟩
          rcases evalExprList_core_sound_elems pFull prog Γ env elemTy es hc.2
            (fun x hx => hs x (List.Mem.tail _ hx)) henv with ⟨vs, f2, hvs, hev2⟩
          refine ⟨v :: vs, max f1 f2, ?_, ?_⟩
          · intro u hu
            rw [List.mem_cons] at hu
            rcases hu with rfl | hutl
            · exact valHasType_subsumption hc.1 hv
            · exact hvs u hutl
          · intro f hf ffi w h
            have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf) ffi w h
            have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf) ffi w h
            simp only [evalExprList, hf1, hf2]

private theorem evalExprList_core_sound_argList (pFull : Program) (prog : Program) (Γ : TyEnv)
    (env : Env) :
    ∀ (es : List Expr) (ps : List (String × Ty)),
      checkArgList .core prog Γ es ps = true →
      (∀ e ∈ es, ∀ ty, checkExpr .core prog Γ e = some ty → CoreExprSound pFull Γ e ty) →
      EnvHasType pFull pFull.schemas env Γ →
      ∃ vs f0,
        ValListHasTypes pFull pFull.schemas vs (ps.map Prod.snd) ∧
        ∀ f ≥ f0, ∀ ffi w h, evalExprList (evalFuel f pFull ffi w) h env es = .done vs h
  | [], [], _, _, _ => ⟨[], 0, by simp [ValListHasTypes], fun _ _ _ _ _ => rfl⟩
  | e :: es, (_, pTy) :: ps, hc, hs, henv => by
      simp only [checkArgList] at hc
      cases he : checkExpr .core prog Γ e with
      | none => simp [he] at hc
      | some ty =>
          simp only [he, Bool.and_eq_true] at hc
          rcases hs e (List.Mem.head _) ty he env henv with ⟨v, f1, hv, hev1⟩
          rcases evalExprList_core_sound_argList pFull prog Γ env es ps hc.2
            (fun x hx => hs x (List.Mem.tail _ hx)) henv with ⟨vs, f2, hvs, hev2⟩
          refine ⟨v :: vs, max f1 f2, by simp [ValListHasTypes]; exact ⟨valHasType_subsumption hc.1 hv, hvs⟩, ?_⟩
          intro f hf ffi w h
          have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf) ffi w h
          have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf) ffi w h
          simp only [evalExprList, hf1, hf2]
  | [], _ :: _, hc, _, _ | _ :: _, [], hc, _, _ => by simp [checkArgList] at hc

private theorem evalExprList_core_sound_argTypes (pFull : Program) (prog : Program) (Γ : TyEnv)
    (env : Env) :
    ∀ (es : List Expr) (ps : List Ty),
      checkArgTypes .core prog Γ es ps = true →
      (∀ e ∈ es, ∀ ty, checkExpr .core prog Γ e = some ty → CoreExprSound pFull Γ e ty) →
      EnvHasType pFull pFull.schemas env Γ →
      ∃ vs f0,
        ValListHasTypes pFull pFull.schemas vs ps ∧
        ∀ f ≥ f0, ∀ ffi w h, evalExprList (evalFuel f pFull ffi w) h env es = .done vs h
  | [], [], _, _, _ => ⟨[], 0, by simp [ValListHasTypes], fun _ _ _ _ _ => rfl⟩
  | e :: es, pTy :: ps, hc, hs, henv => by
      simp only [checkArgTypes] at hc
      cases he : checkExpr .core prog Γ e with
      | none => simp [he] at hc
      | some ty =>
          simp only [he, Bool.and_eq_true] at hc
          rcases hs e (List.Mem.head _) ty he env henv with ⟨v, f1, hv, hev1⟩
          rcases evalExprList_core_sound_argTypes pFull prog Γ env es ps hc.2
            (fun x hx => hs x (List.Mem.tail _ hx)) henv with ⟨vs, f2, hvs, hev2⟩
          refine ⟨v :: vs, max f1 f2, by simp [ValListHasTypes]; exact ⟨valHasType_subsumption hc.1 hv, hvs⟩, ?_⟩
          intro f hf ffi w h
          have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf) ffi w h
          have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf) ffi w h
          simp only [evalExprList, hf1, hf2]
  | [], _ :: _, hc, _, _ | _ :: _, [], hc, _, _ => by simp [checkArgTypes] at hc

private theorem evalRecordFields_core_sound (pFull : Program) (prog : Program) (Γ : TyEnv)
    (env : Env) :
    ∀ (fields : List (String × Expr)) (ftys : List (String × Ty)),
      noDupKeys fields = true →
      checkRecordFields .core prog Γ fields = some ftys →
      (∀ k e, (k, e) ∈ fields → ∀ ty, checkExpr .core prog Γ e = some ty → CoreExprSound pFull Γ e ty) →
      EnvHasType pFull pFull.schemas env Γ →
      ∃ vfs f0,
        ValRecordHasFields pFull pFull.schemas vfs ftys ∧
        ∀ f ≥ f0, ∀ ffi w h, evalRecordFields (evalFuel f pFull ffi w) h env fields = .done vfs h
  | [], ftys, _, hc, _, _ => by
      simp only [checkRecordFields] at hc; cases hc
      exact ⟨[], 0, by simp [ValRecordHasFields], fun _ _ _ _ _ => rfl⟩
  | (k, e) :: rest, ftys, hnd, hc, hs, henv => by
      simp only [noDupKeys, Bool.and_eq_true] at hnd
      simp only [checkRecordFields] at hc
      cases he : checkExpr .core prog Γ e with
      | none => simp [he] at hc
      | some t =>
          simp only [he] at hc
          cases hrest : checkRecordFields .core prog Γ rest with
          | none => simp [hrest] at hc
          | some ts =>
              simp only [hrest] at hc
              cases hc
              rcases hs k e (List.Mem.head _) t he env henv with ⟨v, f1, hv, hev1⟩
              rcases evalRecordFields_core_sound pFull prog Γ env rest ts hnd.2 hrest
                (fun k' e' hm => hs k' e' (List.Mem.tail _ hm)) henv with ⟨vfs, f2, hvfs, hev2⟩
              have hhk : hasKey vfs k = false := by
                have hk := evalRecordFields_hasKey (evalFuel f2 pFull emptyFfi (fun _ => .vUnit))
                  [] env rest vfs [] (hev2 f2 (Nat.le_refl f2) emptyFfi (fun _ => .vUnit) []) k
                rw [hk]
                simpa using hnd.1
              refine ⟨(k, v) :: vfs, max f1 f2,
                valRecordHasFields_cons_fresh hhk hv hvfs, ?_⟩
              intro f hf ffi w h
              have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf) ffi w h
              have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf) ffi w h
              simp only [evalRecordFields, hf1, hf2]

private theorem evalMapList_core_sound (pFull : Program) (Γ : TyEnv) (env : Env)
    (elemVar : String) (body : Expr) (elemTy outTy : Ty)
    (hbody : CoreExprSound pFull ((elemVar, elemTy) :: Γ) body outTy)
    (henv : EnvHasType pFull pFull.schemas env Γ) :
    ∀ (vs : List Val),
      (∀ v ∈ vs, ValHasType pFull pFull.schemas v elemTy) →
      ∃ ys f0,
        (∀ y ∈ ys, ValHasType pFull pFull.schemas y outTy) ∧
        ∀ f ≥ f0, ∀ ffi w h, evalMapList (evalFuel f pFull ffi w) elemVar body h env vs = .done ys h
  | [], _ => ⟨[], 0, fun _ hm => by simp at hm, fun _ _ _ _ _ => rfl⟩
  | x :: xs, hvs => by
      have hx : ValHasType pFull pFull.schemas x elemTy := hvs x (List.Mem.head _)
      rcases hbody ((elemVar, x) :: env) (envHasType_cons henv hx) with ⟨y, f1, hy, hev1⟩
      rcases evalMapList_core_sound pFull Γ env elemVar body elemTy outTy hbody henv xs
        (fun u hu => hvs u (List.Mem.tail _ hu)) with ⟨ys, f2, hys, hev2⟩
      refine ⟨y :: ys, max f1 f2, ?_, ?_⟩
      · intro u hu
        rw [List.mem_cons] at hu
        rcases hu with rfl | hutl
        · exact hy
        · exact hys u hutl
      · intro f hf ffi w h
        have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf) ffi w h
        have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf) ffi w h
        simp only [evalMapList, hf1, hf2]

private theorem evalFilterList_core_sound (pFull : Program) (Γ : TyEnv) (env : Env)
    (elemVar : String) (pred : Expr) (elemTy : Ty)
    (hpred : CoreExprSound pFull ((elemVar, elemTy) :: Γ) pred .bool)
    (henv : EnvHasType pFull pFull.schemas env Γ) :
    ∀ (vs : List Val),
      (∀ v ∈ vs, ValHasType pFull pFull.schemas v elemTy) →
      ∃ ys f0,
        (∀ y ∈ ys, ValHasType pFull pFull.schemas y elemTy) ∧
        ∀ f ≥ f0, ∀ ffi w h, evalFilterList (evalFuel f pFull ffi w) elemVar pred h env vs = .done ys h
  | [], _ => ⟨[], 0, fun _ hm => by simp at hm, fun _ _ _ _ _ => rfl⟩
  | x :: xs, hvs => by
      have hx : ValHasType pFull pFull.schemas x elemTy := hvs x (List.Mem.head _)
      rcases hpred ((elemVar, x) :: env) (envHasType_cons henv hx) with ⟨vb, f1, hvb, hev1⟩
      rw [valHasType_bool_iff] at hvb
      rcases hvb with ⟨keep, rfl⟩
      rcases evalFilterList_core_sound pFull Γ env elemVar pred elemTy hpred henv xs
        (fun u hu => hvs u (List.Mem.tail _ hu)) with ⟨ys, f2, hys, hev2⟩
      refine ⟨if keep then x :: ys else ys, max f1 f2, ?_, ?_⟩
      · intro u hu
        cases keep
        · simp at hu; exact hys u hu
        · simp at hu; rcases hu with rfl | hutl
          · exact hx
          · exact hys u hutl
      · intro f hf ffi w h
        have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf) ffi w h
        have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf) ffi w h
        simp only [evalFilterList, hf1, hf2]

private theorem evalReduceList_core_sound (pFull : Program) (Γ : TyEnv) (env : Env)
    (accVar elemVar : String) (body : Expr) (elemTy accTy nextTy : Ty)
    (hsub : subTy nextTy accTy = true)
    (hbody : CoreExprSound pFull ((elemVar, elemTy) :: (accVar, accTy) :: Γ) body nextTy)
    (henv : EnvHasType pFull pFull.schemas env Γ) :
    ∀ (vs : List Val) (acc : Val),
      (∀ v ∈ vs, ValHasType pFull pFull.schemas v elemTy) →
      ValHasType pFull pFull.schemas acc accTy →
      ∃ res f0,
        ValHasType pFull pFull.schemas res accTy ∧
        ∀ f ≥ f0, ∀ ffi w h,
          evalReduceList (evalFuel f pFull ffi w) accVar elemVar body h env acc vs = .done res h
  | [], acc, _, hacc => ⟨acc, 0, hacc, fun _ _ _ _ _ => rfl⟩
  | x :: xs, acc, hvs, hacc => by
      have hx : ValHasType pFull pFull.schemas x elemTy := hvs x (List.Mem.head _)
      rcases hbody ((elemVar, x) :: (accVar, acc) :: env)
        (envHasType_cons (envHasType_cons henv hacc) hx) with ⟨acc', f1, hacc', hev1⟩
      have haccSub := valHasType_subsumption hsub hacc'
      rcases evalReduceList_core_sound pFull Γ env accVar elemVar body elemTy accTy nextTy hsub hbody henv
        xs acc' (fun u hu => hvs u (List.Mem.tail _ hu)) haccSub with ⟨res, f2, hres, hev2⟩
      refine ⟨res, max f1 f2, hres, ?_⟩
      intro f hf ffi w h
      have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf) ffi w h
      have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf) ffi w h
      simp only [evalReduceList, hf1, hf2]


private theorem checkUnOp_sound {pFull : Program} {ss : List SchemaDecl}
    {op : UnOp} {argTy resTy : Ty} {v : Val}
    (hc : checkUnOp op argTy = some resTy) (hv : ValHasType pFull ss v argTy) :
    ∃ rv, evalUnOp op v = some rv ∧ ValHasType pFull ss rv resTy := by
  cases op <;> cases argTy <;> simp only [checkUnOp] at hc <;> try cases hc
  · rw [valHasType_int_iff] at hv; rcases hv with ⟨n, rfl⟩
    exact ⟨.vInt (-n), rfl, by rw [valHasType_int_iff]; exact ⟨-n, rfl⟩⟩
  · rw [valHasType_safeInt_iff] at hv; rcases hv with ⟨n, rfl, hn⟩
    exact ⟨.vSafeInt (-n), rfl, by rw [valHasType_safeInt_iff]; exact ⟨-n, rfl, inSafeIntRange_neg hn⟩⟩
  · rw [valHasType_safeInt_iff] at hv; rcases hv with ⟨n, rfl, _⟩
    exact ⟨.vInt n, rfl, by rw [valHasType_int_iff]; exact ⟨n, rfl⟩⟩
  · rw [valHasType_bool_iff] at hv; rcases hv with ⟨b, rfl⟩
    exact ⟨.vBool (!b), rfl, by rw [valHasType_bool_iff]; exact ⟨!b, rfl⟩⟩
  · rw [valHasType_str_iff] at hv; rcases hv with ⟨s, rfl⟩
    exact ⟨.vInt (Int.ofNat s.length), rfl, by rw [valHasType_int_iff]; exact ⟨Int.ofNat s.length, rfl⟩⟩

private theorem checkBinOp_sound {pFull : Program} {ss : List SchemaDecl}
    {op : BinOp} {lTy rTy resTy : Ty} {vl vr : Val}
    (hc : checkBinOp op lTy rTy = some resTy)
    (hvl : ValHasType pFull ss vl lTy) (hvr : ValHasType pFull ss vr rTy) :
    ∃ rv, evalBinOp op vl vr = some rv ∧ ValHasType pFull ss rv resTy := by
  cases op
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_int_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vInt (a + b), rfl, by rw [valHasType_int_iff]; exact ⟨a + b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_int_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vInt (a - b), rfl, by rw [valHasType_int_iff]; exact ⟨a - b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_int_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vInt (a * b), rfl, by rw [valHasType_int_iff]; exact ⟨a * b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_str_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vStr (a ++ b), rfl, by rw [valHasType_str_iff]; exact ⟨a ++ b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_int_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vBool (a == b), rfl, by rw [valHasType_bool_iff]; exact ⟨a == b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_str_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vBool (a == b), rfl, by rw [valHasType_bool_iff]; exact ⟨a == b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_bool_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vBool (a == b), rfl, by rw [valHasType_bool_iff]; exact ⟨a == b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_int_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vBool (decide (a < b)), rfl, by rw [valHasType_bool_iff]; exact ⟨decide (a < b), rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_bool_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vBool (a && b), rfl, by rw [valHasType_bool_iff]; exact ⟨a && b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_bool_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    exact ⟨.vBool (a || b), rfl, by rw [valHasType_bool_iff]; exact ⟨a || b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_int_iff] at hvl hvr; rcases hvl with ⟨a, rfl⟩; rcases hvr with ⟨b, rfl⟩
    refine ⟨if b == 0 then .vErr (.vStr "division_by_zero") else .vOk (.vInt (a / b)),
      by simp [evalBinOp]; split <;> rfl, ?_⟩
    rw [valHasType_result_iff]; split
    · exact Or.inr ⟨.vStr "division_by_zero", rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
    · exact Or.inl ⟨.vInt (a / b), rfl, by rw [valHasType_int_iff]; exact ⟨_, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_safeInt_iff] at hvl hvr; rcases hvl with ⟨a, rfl, _⟩; rcases hvr with ⟨b, rfl, _⟩
    refine ⟨if inSafeIntRange (a + b) then .vOk (.vSafeInt (a + b)) else .vErr (.vStr "safe_int_overflow"),
      by simp [evalBinOp]; split <;> rfl, ?_⟩
    rw [valHasType_result_iff]; split
    · rename_i hr; exact Or.inl ⟨.vSafeInt (a + b), rfl, by rw [valHasType_safeInt_iff]; exact ⟨_, rfl, hr⟩⟩
    · exact Or.inr ⟨.vStr "safe_int_overflow", rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_safeInt_iff] at hvl hvr; rcases hvl with ⟨a, rfl, _⟩; rcases hvr with ⟨b, rfl, _⟩
    refine ⟨if inSafeIntRange (a - b) then .vOk (.vSafeInt (a - b)) else .vErr (.vStr "safe_int_overflow"),
      by simp [evalBinOp]; split <;> rfl, ?_⟩
    rw [valHasType_result_iff]; split
    · rename_i hr; exact Or.inl ⟨.vSafeInt (a - b), rfl, by rw [valHasType_safeInt_iff]; exact ⟨_, rfl, hr⟩⟩
    · exact Or.inr ⟨.vStr "safe_int_overflow", rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_safeInt_iff] at hvl hvr; rcases hvl with ⟨a, rfl, _⟩; rcases hvr with ⟨b, rfl, _⟩
    refine ⟨if inSafeIntRange (a * b) then .vOk (.vSafeInt (a * b)) else .vErr (.vStr "safe_int_overflow"),
      by simp [evalBinOp]; split <;> rfl, ?_⟩
    rw [valHasType_result_iff]; split
    · rename_i hr; exact Or.inl ⟨.vSafeInt (a * b), rfl, by rw [valHasType_safeInt_iff]; exact ⟨_, rfl, hr⟩⟩
    · exact Or.inr ⟨.vStr "safe_int_overflow", rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_safeInt_iff] at hvl hvr; rcases hvl with ⟨a, rfl, _⟩; rcases hvr with ⟨b, rfl, _⟩
    refine ⟨if b == 0 then .vErr (.vStr "division_by_zero") else
        if inSafeIntRange (a / b) then .vOk (.vSafeInt (a / b)) else .vErr (.vStr "safe_int_overflow"),
      by simp [evalBinOp]; split <;> (try rfl); split <;> rfl, ?_⟩
    rw [valHasType_result_iff]; split
    · exact Or.inr ⟨.vStr "division_by_zero", rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
    · split
      · rename_i hr; exact Or.inl ⟨.vSafeInt (a / b), rfl, by rw [valHasType_safeInt_iff]; exact ⟨_, rfl, hr⟩⟩
      · exact Or.inr ⟨.vStr "safe_int_overflow", rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_safeInt_iff] at hvl hvr; rcases hvl with ⟨a, rfl, _⟩; rcases hvr with ⟨b, rfl, _⟩
    exact ⟨.vBool (a == b), rfl, by rw [valHasType_bool_iff]; exact ⟨a == b, rfl⟩⟩
  · (cases lTy <;> try (dsimp only [checkBinOp] at hc; contradiction)); (cases rTy <;> try (dsimp only [checkBinOp] at hc; contradiction))
    cases hc; rw [valHasType_safeInt_iff] at hvl hvr; rcases hvl with ⟨a, rfl, _⟩; rcases hvr with ⟨b, rfl, _⟩
    exact ⟨.vBool (decide (a < b)), rfl, by rw [valHasType_bool_iff]; exact ⟨decide (a < b), rfl⟩⟩

theorem checkExpr_core_sound (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas) (hndF : noDupFuncs pFull.funcs = true) :
    ∀ (sz : Nat) (e : Expr), e.size ≤ sz →
      ∀ (ss : List SchemaDecl) (fs : List FuncDecl) (ffisIgnored : List FfiDecl)
        (Γ : TyEnv) (τ : Ty),
        SchemaSuffix ss pFull.schemas →
        SchemasPredSound ss pFull →
        FuncSuffix fs pFull.funcs →
        FuncsCoreSound fs pFull →
        checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ e = some τ →
        CoreExprSound pFull Γ e τ := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
      intro e hsz ss fs ffisIgnored Γ τ hsufS hPred hsufF hCore hc env henv
      have ihSub : ∀ (e' : Expr), e'.size < e.size →
          ∀ {ss' fs' ffis' Γ' τ'},
            SchemaSuffix ss' pFull.schemas → SchemasPredSound ss' pFull →
            FuncSuffix fs' pFull.funcs → FuncsCoreSound fs' pFull →
            checkExpr .core { schemas := ss', ffis := ffis', funcs := fs' } Γ' e' = some τ' →
            CoreExprSound pFull Γ' e' τ' := by
        intro e' hlt ss' fs' ffis' Γ' τ' hs' hp' hf' hfc' hc'
        have hltSz : e'.size < sz := Nat.lt_of_lt_of_le hlt hsz
        exact ih e'.size hltSz e' (Nat.le_refl _) ss' fs' ffis' Γ' τ' hs' hp' hf' hfc' hc'
      have ihHere : ∀ (e' : Expr), e'.size < e.size →
          ∀ {Γ' τ'},
            checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ' e' = some τ' →
            CoreExprSound pFull Γ' e' τ' :=
        fun e' hlt => ihSub e' hlt hsufS hPred hsufF hCore
      cases e with
      | intLit n =>
          simp only [checkExpr] at hc; cases hc
          exact ⟨.vInt n, 1, by rw [valHasType_int_iff]; exact ⟨n, rfl⟩, fun f hf ffi w h => by cases f with | zero => omega | succ k => rfl⟩
      | safeIntLit n =>
          simp only [checkExpr] at hc
          split at hc
          · rename_i hr; cases hc
            exact ⟨.vSafeInt n, 1, by rw [valHasType_safeInt_iff]; exact ⟨n, rfl, hr⟩, fun f hf ffi w h => by
              cases f with | zero => omega | succ k => simp [evalFuel, hr]⟩
          · cases hc
      | strLit s =>
          simp only [checkExpr] at hc; cases hc
          exact ⟨.vStr s, 1, by rw [valHasType_str_iff]; exact ⟨s, rfl⟩, fun f hf ffi w h => by cases f with | zero => omega | succ k => rfl⟩
      | boolLit b =>
          simp only [checkExpr] at hc; cases hc
          exact ⟨.vBool b, 1, by rw [valHasType_bool_iff]; exact ⟨b, rfl⟩, fun f hf ffi w h => by cases f with | zero => omega | succ k => rfl⟩
      | unitLit =>
          simp only [checkExpr] at hc; cases hc
          exact ⟨.vUnit, 1, by rw [valHasType_unit_iff], fun f hf ffi w h => by cases f with | zero => omega | succ k => rfl⟩
      | var x =>
          simp only [checkExpr] at hc
          rcases henv x τ hc with ⟨v, hlu, hv⟩
          exact ⟨v, 1, hv, fun f hf ffi w h => by
            cases f with | zero => omega | succ k => simp [evalFuel, hlu]⟩
      | letConst x annTy rhs body =>
          simp only [checkExpr] at hc
          split at hc
          · cases hrhs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ rhs with
            | none => simp [hrhs] at hc
            | some rhsTy =>
                simp only [hrhs] at hc
                split at hc
                · rename_i hsub
                  rcases ihHere rhs (by simp [Expr.size]; try omega) hrhs env henv with ⟨vr, f1, hvr, hev1⟩
                  have hvrAnn := valHasType_subsumption hsub hvr
                  rcases ihHere body (by simp [Expr.size]; try omega) hc ((x, vr) :: env)
                    (envHasType_cons henv hvrAnn) with ⟨vb, f2, hvb, hev2⟩
                  refine ⟨vb, max f1 f2 + 1, hvb, fun f hf ffi w h => ?_⟩
                  cases f with
                  | zero => omega
                  | succ k =>
                      have hk1 := hev1 k (Nat.le_trans (Nat.le_max_left f1 f2) (by omega)) ffi w h
                      have hk2 := hev2 k (Nat.le_trans (Nat.le_max_right f1 f2) (by omega)) ffi w h
                      simp only [evalFuel, hk1, hk2]
                · cases hc
          · cases hc
      | unOp op arg =>
          simp only [checkExpr] at hc
          cases harg : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ arg with
          | none => simp [harg] at hc
          | some argTy =>
              simp only [harg] at hc
              rcases ihHere arg (by simp [Expr.size]; try omega) harg env henv with ⟨varg, f1, hvarg, hev1⟩
              rcases checkUnOp_sound hc hvarg with ⟨rv, hrv, hvrv⟩
              refine ⟨rv, f1 + 1, hvrv, fun f hf ffi w h => ?_⟩
              cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega) ffi w h, hrv]
      | binOp op lhs rhs =>
          simp only [checkExpr] at hc
          cases hlhs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ lhs with
          | none => simp [hlhs] at hc
          | some lTy =>
              cases hrhs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ rhs with
              | none => simp [hlhs, hrhs] at hc
              | some rTy =>
                  simp only [hlhs, hrhs] at hc
                  rcases ihHere lhs (by simp [Expr.size]; try omega) hlhs env henv with ⟨vl, f1, hvl, hev1⟩
                  rcases ihHere rhs (by simp [Expr.size]; try omega) hrhs env henv with ⟨vr, f2, hvr, hev2⟩
                  rcases checkBinOp_sound hc hvl hvr with ⟨rv, hrv, hvrv⟩
                  refine ⟨rv, max f1 f2 + 1, hvrv, fun f hf ffi w h => ?_⟩
                  cases f with | zero => omega | succ k =>
                    simp [evalFuel, hev1 k (by omega) ffi w h, hev2 k (by omega) ffi w h, hrv]
      | intToSafeInt arg =>
          simp only [checkExpr] at hc
          cases harg : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ arg with
          | none => simp [harg] at hc
          | some argTy =>
              simp only [harg] at hc
              cases argTy <;> simp only at hc <;> try contradiction
              cases hc
              rcases ihHere arg (by simp [Expr.size]; try omega) harg env henv with ⟨va, f1, hva, hev1⟩
              rw [valHasType_int_iff] at hva; rcases hva with ⟨n, rfl⟩
              refine ⟨if inSafeIntRange n then .vOk (.vSafeInt n) else .vErr (.vStr "safe_int_overflow"),
                f1 + 1, ?_, fun f hf ffi w h => ?_⟩
              · rw [valHasType_result_iff]; split
                · rename_i hr; exact Or.inl ⟨.vSafeInt n, rfl, by rw [valHasType_safeInt_iff]; exact ⟨n, rfl, hr⟩⟩
                · exact Or.inr ⟨.vStr "safe_int_overflow", rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
              · cases f with | zero => omega | succ k =>
                  simp [evalFuel, hev1 k (by omega) ffi w h]
                  split <;> rfl
      | ifElse cond thenBr elseBr =>
          simp only [checkExpr] at hc
          cases hcond : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ cond with
          | none => simp [hcond] at hc
          | some cTy =>
              simp only [hcond] at hc
              cases cTy <;> simp only at hc <;> try contradiction
              cases ht : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ thenBr with
              | none => simp [ht] at hc
              | some t1 =>
                  cases hebr : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ elseBr with
                  | none => simp [ht, hebr] at hc
                  | some t2 =>
                      simp only [ht, hebr] at hc
                      have ⟨hsub1, hsub2⟩ := joinSubTy_sub hc
                      rcases ihHere cond (by simp [Expr.size]; try omega) hcond env henv with ⟨vc, fc, hvc, hevc⟩
                      rw [valHasType_bool_iff] at hvc; rcases hvc with ⟨b, rfl⟩
                      cases b
                      · rcases ihHere elseBr (by simp [Expr.size]; try omega) hebr env henv with ⟨v2, f2, hv2, hev2⟩
                        refine ⟨v2, max fc f2 + 1, valHasType_subsumption hsub2 hv2, fun f hf ffi w h => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevc k (by omega) ffi w h, hev2 k (by omega) ffi w h]
                      · rcases ihHere thenBr (by simp [Expr.size]; try omega) ht env henv with ⟨v1, f1, hv1, hev1⟩
                        refine ⟨v1, max fc f1 + 1, valHasType_subsumption hsub1 hv1, fun f hf ffi w h => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevc k (by omega) ffi w h, hev1 k (by omega) ffi w h]
      | recordLit fields =>
          simp only [checkExpr] at hc
          split at hc
          · rename_i hnd
            cases hcrf : checkRecordFields .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ fields with
            | none => simp [hcrf] at hc
            | some ftys =>
                simp only [hcrf] at hc; cases hc
                rcases evalRecordFields_core_sound pFull { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ env
                  fields ftys hnd hcrf (fun k e' hm ty' hce =>
                    ihHere e' (by have := Expr.fieldsSize_mem hm; simp [Expr.size]; omega) hce)
                  henv with ⟨vfs, f1, hvfs, hev1⟩
                refine ⟨.vRecord vfs, f1 + 1, ?_, fun f hf ffi w h => ?_⟩
                · rw [valHasType_record_iff]; exact ⟨vfs, rfl, hvfs⟩
                · cases f with | zero => omega | succ k =>
                    simp [evalFuel, hev1 k (by omega) ffi w h]
          · cases hc
      | fieldGet target field =>
          simp only [checkExpr] at hc
          cases ht : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ target with
          | none => simp [ht] at hc
          | some tTy =>
              simp only [ht] at hc
              cases tTy <;> simp only at hc <;> try contradiction
              rename_i ftys
              rcases ihHere target (by simp [Expr.size]; try omega) ht env henv with ⟨vt, f1, hvt, hev1⟩
              cases vt with
              | vRecord vfs =>
                  rw [valHasType_record_iff] at hvt
                  rcases hvt with ⟨vfs', heqv, hvfs⟩; cases heqv
                  rcases valRecordHasFields_lookup hvfs hc with ⟨vf, hlu, hvf⟩
                  refine ⟨vf, f1 + 1, hvf, fun f hf ffi w h => ?_⟩
                  cases f with | zero => omega | succ k =>
                    simp [evalFuel, hev1 k (by omega) ffi w h, hlu]
              | _ => rw [valHasType_record_iff] at hvt; rcases hvt with ⟨_, heq, _⟩; cases heq
      | adtCtor tag payload adtTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases adtTy with
            | adt variants =>
                cases hlu : lookupAssoc variants tag with
                | none => simp [hlu] at hc
                | some payloadTy =>
                    cases hpay : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ payload with
                    | none => simp [hlu, hpay] at hc
                    | some actualTy =>
                        simp only [hlu, hpay] at hc
                        split at hc
                        · rename_i hsub
                          cases hc
                          rcases ihHere payload (by simp [Expr.size]; try omega) hpay env henv with ⟨vp, f1, hvp, hev1⟩
                          refine ⟨.vAdt tag vp, f1 + 1, ?_, fun f hf ffi w h => ?_⟩
                          · rw [valHasType_adt_iff]
                            exact ⟨tag, vp, payloadTy, rfl, hlu, valHasType_subsumption hsub hvp⟩
                          · cases f with | zero => omega | succ k =>
                              simp [evalFuel, hev1 k (by omega) ffi w h]
                        · cases hc
            | _ => simp only at hc; contradiction
          · cases hc
      | switch scrut cases =>
          simp only [checkExpr] at hc
          cases hs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ scrut with
          | none => simp [hs] at hc
          | some sTy =>
              simp only [hs] at hc
              cases sTy <;> simp only at hc <;> try contradiction
              rename_i variants
              cases cases with
              | nil => simp [checkSwitchBody] at hc
              | cons c0 crest =>
                  rcases c0 with ⟨t0, b0, e0⟩
                  simp only [checkSwitchBody] at hc
                  split at hc
                  · rename_i hpre
                    simp only [Bool.and_eq_true, List.all_eq_true] at hpre
                    cases hlu0 : lookupAssoc variants t0 with
                    | none => simp [hlu0] at hc
                    | some pty0 =>
                        simp only [hlu0] at hc
                        cases he0 : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs }
                            ((b0, pty0) :: Γ) e0 with
                        | none => simp [he0] at hc
                        | some resTy =>
                            simp only [he0] at hc
                            have ⟨hmono, hmemSpec⟩ := checkSwitchCases_spec pFull .core
                              { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ variants crest resTy τ hc
                            rcases ihHere scrut (by simp [Expr.size]; try omega) hs env henv with ⟨vscr, f1, hvscr, hevs⟩
                            rw [valHasType_adt_iff] at hvscr
                            rcases hvscr with ⟨tag, payload, payloadTy, rfl, hluv, hpay⟩
                            have hall := hpre.2 (tag, payloadTy) (lookupAssoc_some_mem hluv)
                            simp only [hasKey, Option.isSome_iff_exists] at hall
                            rcases hall with ⟨⟨binder, body⟩, hluc⟩
                            have hcmem := lookupAssoc_some_mem hluc
                            simp only [List.mem_cons] at hcmem
                            rcases hcmem with heqc | hrestc
                            · cases heqc
                              rw [hlu0] at hluv; cases hluv
                              rcases ihHere e0 (by simp [Expr.size, Expr.casesSize]; omega) he0
                                ((b0, payload) :: env) (envHasType_cons henv hpay) with ⟨vb, f2, hvb, hevb⟩
                              refine ⟨vb, max f1 f2 + 1, hmono vb hvb, fun f hf ffi w h => ?_⟩
                              cases f with | zero => omega | succ k =>
                                simp [evalFuel, hevs k (by omega) ffi w h, hluc, hevb k (by omega) ffi w h]
                            · rcases hmemSpec tag binder body hrestc with ⟨pty, bTy, hlup, hbody, hsubOut⟩
                              rw [hlup] at hluv; cases hluv
                              have hltb : body.size < (Expr.switch scrut ((t0, b0, e0) :: crest)).size := by
                                have := Expr.casesSize_mem hrestc
                                simp [Expr.size, Expr.casesSize] at this ⊢; omega
                              rcases ihHere body hltb hbody ((binder, payload) :: env)
                                (envHasType_cons henv hpay) with ⟨vb, f2, hvb, hevb⟩
                              refine ⟨vb, max f1 f2 + 1, hsubOut vb hvb, fun f hf ffi w h => ?_⟩
                              cases f with | zero => omega | succ k =>
                                simp [evalFuel, hevs k (by omega) ffi w h, hluc, hevb k (by omega) ffi w h]
                  · simp at hc
      | optNone elemTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases hc
            refine ⟨.vNone, 1, ?_, fun f hf ffi w h => by cases f with | zero => omega | succ k => rfl⟩
            rw [valHasType_option_iff]; exact Or.inl rfl
          · cases hc
      | optSome val =>
          simp only [checkExpr] at hc
          cases hval : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ val with
          | none => simp [hval] at hc
          | some vTy =>
              simp only [hval] at hc; cases hc
              rcases ihHere val (by simp [Expr.size]; try omega) hval env henv with ⟨vv, f1, hvv, hev1⟩
              refine ⟨.vSome vv, f1 + 1, ?_, fun f hf ffi w h => ?_⟩
              · rw [valHasType_option_iff]; exact Or.inr ⟨vv, rfl, hvv⟩
              · cases f with | zero => omega | succ k =>
                  simp [evalFuel, hev1 k (by omega) ffi w h]
      | matchOpt scrut someVar someBr noneBr =>
          simp only [checkExpr] at hc
          cases hs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ scrut with
          | none => simp [hs] at hc
          | some sTy =>
              simp only [hs] at hc
              cases sTy <;> simp only at hc <;> try contradiction
              rename_i elemTy
              cases hsbr : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs }
                  ((someVar, elemTy) :: Γ) someBr with
              | none => simp [hsbr] at hc
              | some t1 =>
                  cases hnbr : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ noneBr with
                  | none => simp [hsbr, hnbr] at hc
                  | some t2 =>
                      simp only [hsbr, hnbr] at hc
                      have ⟨hsub1, hsub2⟩ := joinSubTy_sub hc
                      rcases ihHere scrut (by simp [Expr.size]; try omega) hs env henv with ⟨vscr, f1, hvscr, hevs⟩
                      rw [valHasType_option_iff] at hvscr
                      rcases hvscr with rfl | ⟨x, rfl, hx⟩
                      · rcases ihHere noneBr (by simp [Expr.size]; try omega) hnbr env henv with ⟨vn, f2, hvn, hevn⟩
                        refine ⟨vn, max f1 f2 + 1, valHasType_subsumption hsub2 hvn, fun f hf ffi w h => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevs k (by omega) ffi w h, hevn k (by omega) ffi w h]
                      · rcases ihHere someBr (by simp [Expr.size]; try omega) hsbr ((someVar, x) :: env)
                          (envHasType_cons henv hx) with ⟨vsb, f2, hvsb, hevsb⟩
                        refine ⟨vsb, max f1 f2 + 1, valHasType_subsumption hsub1 hvsb, fun f hf ffi w h => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevs k (by omega) ffi w h, hevsb k (by omega) ffi w h]
      | ok val errTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases hv : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ val with
            | none => simp [hv] at hc
            | some okTy =>
                simp only [hv] at hc; cases hc
                rcases ihHere val (by simp [Expr.size]; try omega) hv env henv with ⟨vv, f1, hvv, hev1⟩
                refine ⟨.vOk vv, f1 + 1, ?_, fun f hf ffi w h => ?_⟩
                · rw [valHasType_result_iff]; exact Or.inl ⟨vv, rfl, hvv⟩
                · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega) ffi w h]
          · cases hc
      | err val okTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases hv : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ val with
            | none => simp [hv] at hc
            | some errTy =>
                simp only [hv] at hc; cases hc
                rcases ihHere val (by simp [Expr.size]; try omega) hv env henv with ⟨ve, f1, hve, hev1⟩
                refine ⟨.vErr ve, f1 + 1, ?_, fun f hf ffi w h => ?_⟩
                · rw [valHasType_result_iff]; exact Or.inr ⟨ve, rfl, hve⟩
                · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega) ffi w h]
          · cases hc
      | matchResult scrut okVar okBr errVar errBr =>
          simp only [checkExpr] at hc
          cases hs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ scrut with
          | none => simp [hs] at hc
          | some sTy =>
              simp only [hs] at hc
              cases sTy <;> simp only at hc <;> try contradiction
              rename_i okTy errTy
              cases hokbr : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs }
                  ((okVar, okTy) :: Γ) okBr with
              | none => simp [hokbr] at hc
              | some t1 =>
                  cases herrbr : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs }
                      ((errVar, errTy) :: Γ) errBr with
                  | none => simp [hokbr, herrbr] at hc
                  | some t2 =>
                      simp only [hokbr, herrbr] at hc
                      have ⟨hsub1, hsub2⟩ := joinSubTy_sub hc
                      rcases ihHere scrut (by simp [Expr.size]; try omega) hs env henv with ⟨vscr, f1, hvscr, hevs⟩
                      rw [valHasType_result_iff] at hvscr
                      rcases hvscr with ⟨x, rfl, hx⟩ | ⟨ev, rfl, hev⟩
                      · rcases ihHere okBr (by simp [Expr.size]; try omega) hokbr ((okVar, x) :: env)
                          (envHasType_cons henv hx) with ⟨vo, f2, hvo, hevo⟩
                        refine ⟨vo, max f1 f2 + 1, valHasType_subsumption hsub1 hvo, fun f hf ffi w h => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevs k (by omega) ffi w h, hevo k (by omega) ffi w h]
                      · rcases ihHere errBr (by simp [Expr.size]; try omega) herrbr ((errVar, ev) :: env)
                          (envHasType_cons henv hev) with ⟨ve, f2, hve, heve⟩
                        refine ⟨ve, max f1 f2 + 1, valHasType_subsumption hsub2 hve, fun f hf ffi w h => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevs k (by omega) ffi w h, heve k (by omega) ffi w h]
      | schemaDecode schemaName raw =>
          simp only [checkExpr] at hc
          cases hlu : lookupSchema ss schemaName with
          | none => simp [hlu] at hc
          | some decl =>
              cases hraw : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ raw with
              | none => simp [hlu, hraw] at hc
              | some rawTy =>
                  simp only [hlu, hraw] at hc
                  split at hc
                  · rename_i hsub
                    cases hc
                    rcases lookupSchemaWithRest_some_of_lookupSchema hlu with ⟨rest, hwr⟩
                    have ⟨hfullWR, hsufDecl⟩ := lookupSchemaWithRest_of_suffix hndS hsufS hwr
                    have hfullLu := lookupSchema_of_lookupSchemaWithRest hfullWR
                    have hsufRest := schemaSuffix_tail hsufDecl
                    have ⟨hbtDecl, _⟩ := lookupSchemaWithRest_baseWellTyped hbtS hfullWR
                    rcases ihHere raw (by simp [Expr.size]; try omega) hraw env henv with ⟨vraw, f1, hvraw, hevr⟩
                    have hvrawBase := valHasType_subsumption hsub hvraw
                    rcases hPred schemaName decl rest hwr vraw hvrawBase with ⟨b, f2, hpred⟩
                    have hvrawRest : ValHasType pFull rest vraw decl.baseTy :=
                      (valHasType_iff_of_schemaSuffix pFull hndS hbtS rest decl.baseTy vraw hsufRest
                        (checkDataTy_to_checkTy true rest decl.baseTy hbtDecl)).mpr hvrawBase
                    cases b
                    · refine ⟨.vErr (.vStr ("schema_failed:" ++ schemaName)), max f1 f2 + 1, ?_, ?_⟩
                      · rw [valHasType_result_iff]; exact Or.inr ⟨_, rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
                      · intro f hf ffi w h
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevr k (by omega) ffi w h, hfullLu, hpred k (by omega) ffi w h]
                    · refine ⟨.vOk (.vBrand schemaName vraw), max f1 f2 + 1, ?_, ?_⟩
                      · rw [valHasType_result_iff]
                        refine Or.inl ⟨.vBrand schemaName vraw, rfl, ?_⟩
                        rw [valHasType_brand_iff]
                        exact ⟨decl, rest, vraw, hfullWR, rfl, hvrawRest, f2, hpred⟩
                      · intro f hf ffi w h
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevr k (by omega) ffi w h, hfullLu, hpred k (by omega) ffi w h]
                  · cases hc
      | brandUnwrap target =>
          simp only [checkExpr] at hc
          cases ht : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ target with
          | none => simp [ht] at hc
          | some tTy =>
              simp only [ht] at hc
              cases tTy <;> simp only at hc <;> try contradiction
              rename_i schemaName
              cases hlu : lookupSchema ss schemaName with
              | none => simp [hlu] at hc
              | some decl =>
                  simp only [hlu] at hc; cases hc
                  rcases lookupSchemaWithRest_some_of_lookupSchema hlu with ⟨rest, hwr⟩
                  have ⟨hfullWR, hsufDecl⟩ := lookupSchemaWithRest_of_suffix hndS hsufS hwr
                  have hsufRest := schemaSuffix_tail hsufDecl
                  have ⟨hbtDecl, _⟩ := lookupSchemaWithRest_baseWellTyped hbtS hfullWR
                  rcases ihHere target (by simp [Expr.size]; try omega) ht env henv with ⟨vt, f1, hvt, hevt⟩
                  rw [valHasType_brand_iff] at hvt
                  rcases hvt with ⟨d', r', raw, hwr', rfl, hrawRest, _⟩
                  rw [hfullWR] at hwr'; cases hwr'
                  have hrawFull : ValHasType pFull pFull.schemas raw decl.baseTy :=
                    (valHasType_iff_of_schemaSuffix pFull hndS hbtS rest decl.baseTy raw hsufRest
                      (checkDataTy_to_checkTy true rest decl.baseTy hbtDecl)).mp hrawRest
                  refine ⟨raw, f1 + 1, hrawFull, fun f hf ffi w h => ?_⟩
                  cases f with | zero => omega | succ k =>
                    simp [evalFuel, hevt k (by omega) ffi w h]
      | listLit elemTy elems =>
          simp only [checkExpr] at hc
          split at hc
          · split at hc
            · rename_i hce
              cases hc
              rcases evalExprList_core_sound_elems pFull { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ env
                elemTy elems hce (fun el hm ty hcel =>
                  ihHere el (by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hcel)
                henv with ⟨vs, f1, hvs, hevs⟩
              refine ⟨.vList vs, f1 + 1, ?_, fun f hf ffi w h => ?_⟩
              · rw [valHasType_list_iff]; exact ⟨vs, rfl, hvs⟩
              · cases f with | zero => omega | succ k => simp [evalFuel, hevs k (by omega) ffi w h]
            · cases hc
          · cases hc
      | listMap xs elemVar body =>
          simp only [checkExpr] at hc
          cases hxs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ xs with
          | none => simp [hxs] at hc
          | some xTy =>
              simp only [hxs] at hc
              cases xTy <;> simp only at hc <;> try contradiction
              rename_i elemTy
              cases hb : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs }
                  ((elemVar, elemTy) :: Γ) body with
              | none => simp [hb] at hc
              | some outTy =>
                  simp only [hb] at hc; cases hc
                  rcases ihHere xs (by simp [Expr.size]; try omega) hxs env henv with ⟨vxs, f1, hvxs, hev1⟩
                  rw [valHasType_list_iff] at hvxs
                  rcases hvxs with ⟨vs, rfl, hvs⟩
                  have hbodySound : CoreExprSound pFull ((elemVar, elemTy) :: Γ) body outTy :=
                    ihHere body (by simp [Expr.size]; try omega) hb
                  rcases evalMapList_core_sound pFull Γ env elemVar body elemTy outTy hbodySound henv
                    vs hvs with ⟨ys, f2, hys, hev2⟩
                  refine ⟨.vList ys, max f1 f2 + 1, ?_, fun f hf ffi w h => ?_⟩
                  · rw [valHasType_list_iff]; exact ⟨ys, rfl, hys⟩
                  · cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega) ffi w h, hev2 k (by omega) ffi w h]
      | listFilter xs elemVar pred =>
          simp only [checkExpr] at hc
          cases hxs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ xs with
          | none => simp [hxs] at hc
          | some xTy =>
              simp only [hxs] at hc
              cases xTy <;> simp only at hc <;> try contradiction
              rename_i elemTy
              cases hp : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs }
                  ((elemVar, elemTy) :: Γ) pred with
              | none => simp [hp] at hc
              | some pTy =>
                  simp only [hp] at hc
                  cases pTy <;> simp only at hc <;> try contradiction
                  cases hc
                  rcases ihHere xs (by simp [Expr.size]; try omega) hxs env henv with ⟨vxs, f1, hvxs, hev1⟩
                  rw [valHasType_list_iff] at hvxs
                  rcases hvxs with ⟨vs, rfl, hvs⟩
                  have hpredSound : CoreExprSound pFull ((elemVar, elemTy) :: Γ) pred .bool :=
                    ihHere pred (by simp [Expr.size]; try omega) hp
                  rcases evalFilterList_core_sound pFull Γ env elemVar pred elemTy hpredSound henv
                    vs hvs with ⟨ys, f2, hys, hev2⟩
                  refine ⟨.vList ys, max f1 f2 + 1, ?_, fun f hf ffi w h => ?_⟩
                  · rw [valHasType_list_iff]; exact ⟨ys, rfl, hys⟩
                  · cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega) ffi w h, hev2 k (by omega) ffi w h]
      | listReduce xs init accVar elemVar body =>
          simp only [checkExpr] at hc
          cases hxs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ xs with
          | none => simp [hxs] at hc
          | some xTy =>
              cases hinit : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ init with
              | none => simp [hxs, hinit] at hc
              | some accTy =>
                  simp only [hxs, hinit] at hc
                  cases xTy <;> simp only at hc <;> try contradiction
                  rename_i elemTy
                  cases hb : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs }
                      ((elemVar, elemTy) :: (accVar, accTy) :: Γ) body with
                  | none => simp [hb] at hc
                  | some nextTy =>
                      simp only [hb] at hc
                      split at hc
                      · rename_i hsub
                        cases hc
                        rcases ihHere xs (by simp [Expr.size]; try omega) hxs env henv with ⟨vxs, f1, hvxs, hev1⟩
                        rw [valHasType_list_iff] at hvxs
                        rcases hvxs with ⟨vs, rfl, hvs⟩
                        rcases ihHere init (by simp [Expr.size]; try omega) hinit env henv with ⟨vacc, f2, hvacc, hev2⟩
                        have hbodySound : CoreExprSound pFull ((elemVar, elemTy) :: (accVar, τ) :: Γ) body nextTy :=
                          ihHere body (by simp [Expr.size]; try omega) hb
                        rcases evalReduceList_core_sound pFull Γ env accVar elemVar body elemTy τ nextTy
                          hsub hbodySound henv vs vacc hvs hvacc with ⟨res, f3, hres, hev3⟩
                        refine ⟨res, max (max f1 f2) f3 + 1, hres, fun f hf ffi w h => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hev1 k (by omega) ffi w h, hev2 k (by omega) ffi w h,
                            hev3 k (by omega) ffi w h]
                      · cases hc
      | callFunc fnName args =>
          simp only [checkExpr] at hc
          cases hlu : lookupFunc fs fnName with
          | none => simp [hlu] at hc
          | some fn =>
              simp only [hlu] at hc
              cases hl : fn.layer with
              | shell => simp [hl] at hc
              | core =>
                  simp only [hl, Bool.true_and] at hc
                  split at hc
                  · rename_i hca
                    cases hc
                    have hfullLu := lookupFunc_of_suffix hndF hsufF hlu
                    rcases evalExprList_core_sound_argList pFull { schemas := ss, ffis := ffisIgnored, funcs := fs }
                      Γ env args fn.params hca (fun el hm ty hcel =>
                        ihHere el (by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hcel)
                      henv with ⟨vs, f1, hvs, hev1⟩
                    rcases hCore fnName fn hlu hl vs hvs with ⟨fnEnv, vret, f2, hbind, hvret, hev2⟩
                    refine ⟨vret, max f1 f2 + 1, hvret, fun f hf ffi w h => ?_⟩
                    cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega) ffi w h, hfullLu, hbind, hev2 k (by omega) ffi w h]
                  · cases hc
      | lam isShell params retTy body =>
          simp only [checkExpr] at hc
          cases isShell with
          | true =>
              change (if true = true then none else _) = some τ at hc
              simp at hc
          | false =>
              simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte] at hc
              split at hc
              · cases hcb : checkExpr .core { schemas := ss, ffis := [], funcs := fs } (params ++ Γ) body with
                | none => simp only [hcb] at hc; cases hc
                | some bodyTy =>
                    simp only [hcb] at hc
                    split at hc
                    · rename_i hsub
                      cases hc
                      refine ⟨.vClosure env params body, 1, ?_, fun f hf ffi w h => ?_⟩
                      · rw [valHasType_fn_core_iff]
                        refine ⟨env, params, body, rfl, fun vs hvs => ?_⟩
                        rcases bindParams_some_of_valListHasTypes hvs with ⟨callEnv, hbind⟩
                        have henvCall := envHasType_bindParams_append henv hbind hvs
                        rcases ihSub body (by simp [Expr.size]; try omega) hsufS hPred hsufF hCore hcb (callEnv ++ env) henvCall with
                          ⟨vret, f0, hvret, hevb⟩
                        exact ⟨callEnv, vret, f0, hbind, valHasType_subsumption hsub hvret, hevb⟩
                      · cases f with | zero => omega | succ k => rfl
                    · cases hc
              · cases hc
      | callClosure callee args =>
          simp only [checkExpr] at hc
          cases hcal : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ callee with
          | none => simp [hcal] at hc
          | some cTy =>
              simp only [hcal] at hc
              cases cTy <;> simp only at hc <;> try contradiction
              rename_i isShell paramTys retTy
              cases isShell with
              | true => simp at hc
              | false =>
                  simp only [Bool.true_and] at hc
                  split at hc
                  · rename_i hca
                    cases hc
                    rcases ihHere callee (by simp [Expr.size]; try omega) hcal env henv with ⟨vc, f1, hvc, hev1⟩
                    rw [valHasType_fn_core_iff] at hvc
                    rcases hvc with ⟨cEnv, params, body, rfl, hfn⟩
                    rcases evalExprList_core_sound_argTypes pFull { schemas := ss, ffis := ffisIgnored, funcs := fs }
                      Γ env args paramTys hca (fun el hm ty hcel =>
                        ihHere el (by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hcel)
                      henv with ⟨vs, f2, hvs, hev2⟩
                    rcases hfn vs hvs with ⟨callEnv, vret, f3, hbind, hvret, hev3⟩
                    refine ⟨vret, max (max f1 f2) f3 + 1, hvret, fun f hf ffi w h => ?_⟩
                    cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega) ffi w h, hev2 k (by omega) ffi w h, hbind,
                        hev3 k (by omega) ffi w h]
                  · cases hc
      | effectSucceed _ _ | effectFail _ _ | effectBind _ _ _ | effectCatch _ _ _ | ffiCall _ _ =>
          simp [checkExpr] at hc
      | throwExpr _ | whileLoop _ _ | mutateHeap _ _ | readHeap _ | impureGlobal _
      | unsafeCast _ _ | forgeBrand _ _ | switchWithDefault _ _ _ | uncheckedSafeIntArith _ _ _ =>
          simp [checkExpr] at hc

/-! ## Module Checker Soundness (`checkSchemas_sound`, `checkFuncs_core_sound`) -/

theorem checkSchemas_sound (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas) (hndF : noDupFuncs pFull.funcs = true) :
    ∀ (ss : List SchemaDecl), SchemaSuffix ss pFull.schemas → checkSchemas ss = true →
      SchemasPredSound ss pFull
  | [], _, _ => by
      intro name decl rest hwr
      simp [lookupSchemaWithRest] at hwr
  | s :: rest, hsuf, hchk => by
      simp only [checkSchemas, Bool.and_eq_true, beq_iff_eq] at hchk
      have hsufRest := schemaSuffix_tail hsuf
      have hPredRest := checkSchemas_sound pFull hndS hbtS hndF rest hsufRest hchk.2
      intro name decl r' hwr v hv
      by_cases heq : s.name = name
      · simp only [lookupSchemaWithRest, heq, beq_self_eq_true, ↓reduceIte] at hwr
        cases hwr
        have henv : EnvHasType pFull pFull.schemas [(s.param, v)] [(s.param, s.baseTy)] :=
          envHasType_cons (envHasType_nil pFull pFull.schemas) hv
        have hsufNil : FuncSuffix [] pFull.funcs := funcSuffix_nil pFull.funcs
        have hCoreNil : FuncsCoreSound [] pFull := fun _ _ hlu => by simp [lookupFunc, lookupFuncWithRest] at hlu
        rcases checkExpr_core_sound pFull hndS hbtS hndF s.pred.size s.pred (Nat.le_refl _)
          rest [] [] [(s.param, s.baseTy)] .bool hsufRest hPredRest hsufNil hCoreNil hchk.1.2
          [(s.param, v)] henv with ⟨vres, f0, hvres, hev⟩
        rw [valHasType_bool_iff] at hvres
        rcases hvres with ⟨b, rfl⟩
        exact ⟨b, f0, hev⟩
      · rw [lookupSchemaWithRest_cons_ne heq] at hwr
        exact hPredRest name decl r' hwr v hv

theorem checkFuncs_core_sound (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas) (hndF : noDupFuncs pFull.funcs = true)
    (hPredFull : SchemasPredSound pFull.schemas pFull) :
    ∀ (fs : List FuncDecl), FuncSuffix fs pFull.funcs → checkFuncs pFull.schemas pFull.ffis fs = true →
      FuncsCoreSound fs pFull
  | [], _, _ => fun _ _ hlu => by simp [lookupFunc, lookupFuncWithRest] at hlu
  | f :: rest, hsuf, hchk => by
      simp only [checkFuncs, Bool.and_eq_true] at hchk
      have hsufRest := funcSuffix_tail hsuf
      have hCoreRest := checkFuncs_core_sound pFull hndS hbtS hndF hPredFull rest hsufRest hchk.2
      intro name fn hlu hlayer vs hvs
      by_cases heq : f.name = name
      · simp only [lookupFunc, lookupFuncWithRest, heq, beq_self_eq_true, ↓reduceIte] at hlu
        cases hlu
        have hbodyChk := hchk.1.2
        rw [hlayer] at hbodyChk
        cases hcb : checkExpr .core { schemas := pFull.schemas, ffis := [], funcs := rest } f.params f.body with
        | none => simp only [hcb] at hbodyChk; cases hbodyChk
        | some bodyTy =>
            simp only [hcb] at hbodyChk
            rcases bindParams_some_of_valListHasTypes hvs with ⟨fnEnv, hbind⟩
            have henv := envHasType_bindParams_of_valList hbind hvs
            rcases checkExpr_core_sound pFull hndS hbtS hndF f.body.size f.body (Nat.le_refl _)
              pFull.schemas rest [] f.params bodyTy (schemaSuffix_refl _) hPredFull hsufRest hCoreRest
              hcb fnEnv henv with ⟨vret, f0, hvret, hev⟩
            exact ⟨fnEnv, vret, f0, hbind, valHasType_subsumption hbodyChk hvret, hev⟩
      · rw [lookupFunc_cons_ne heq] at hlu
        exact hCoreRest name fn hlu hlayer vs hvs

/-! ## Shell & Effect Expression Soundness (`checkExpr_shell_sound`) -/

def ShellExprSound (pFull : Program) (Γ : TyEnv) (e : Expr) (τ : Ty) : Prop :=
  ∀ ffi, FfiWellTyped pFull ffi →
  ∀ env, EnvHasType pFull pFull.schemas env Γ →
  ∀ w h,
    ∃ v h' f0,
      ValHasType pFull pFull.schemas v τ ∧
      ∀ f ≥ f0, evalFuel f pFull ffi w h env e = .ok v h'

private theorem evalExprList_shell_sound_elems (pFull : Program) (prog : Program) (Γ : TyEnv)
    (ffi : FfiImpl) (hffi : FfiWellTyped pFull ffi) (env : Env)
    (henv : EnvHasType pFull pFull.schemas env Γ) (w : ExtWorld) (elemTy : Ty) :
    ∀ (es : List Expr) (h : Heap),
      checkListElems .shell prog Γ elemTy es = true →
      (∀ e ∈ es, ∀ ty, checkExpr .shell prog Γ e = some ty → ShellExprSound pFull Γ e ty) →
      ∃ vs h' f0,
        (∀ v ∈ vs, ValHasType pFull pFull.schemas v elemTy) ∧
        ∀ f ≥ f0, evalExprList (evalFuel f pFull ffi w) h env es = .done vs h'
  | [], h, _, _ => ⟨[], h, 0, fun _ hm => by simp at hm, fun _ _ => rfl⟩
  | e :: es, h, hc, hs => by
      simp only [checkListElems] at hc
      cases he : checkExpr .shell prog Γ e with
      | none => simp [he] at hc
      | some ty =>
          simp only [he, Bool.and_eq_true] at hc
          rcases hs e (List.Mem.head _) ty he ffi hffi env henv w h with ⟨v, h1, f1, hv, hev1⟩
          rcases evalExprList_shell_sound_elems pFull prog Γ ffi hffi env henv w elemTy es h1 hc.2
            (fun x hx => hs x (List.Mem.tail _ hx)) with ⟨vs, h2, f2, hvs, hev2⟩
          refine ⟨v :: vs, h2, max f1 f2, ?_, ?_⟩
          · intro u hu
            rw [List.mem_cons] at hu
            rcases hu with rfl | hutl
            · exact valHasType_subsumption hc.1 hv
            · exact hvs u hutl
          · intro f hf
            have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf)
            have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf)
            simp only [evalExprList, hf1, hf2]

private theorem evalExprList_shell_sound_argList (pFull : Program) (prog : Program) (Γ : TyEnv)
    (ffi : FfiImpl) (hffi : FfiWellTyped pFull ffi) (env : Env)
    (henv : EnvHasType pFull pFull.schemas env Γ) (w : ExtWorld) :
    ∀ (es : List Expr) (ps : List (String × Ty)) (h : Heap),
      checkArgList .shell prog Γ es ps = true →
      (∀ e ∈ es, ∀ ty, checkExpr .shell prog Γ e = some ty → ShellExprSound pFull Γ e ty) →
      ∃ vs h' f0,
        ValListHasTypes pFull pFull.schemas vs (ps.map Prod.snd) ∧
        ∀ f ≥ f0, evalExprList (evalFuel f pFull ffi w) h env es = .done vs h'
  | [], [], h, _, _ => ⟨[], h, 0, by simp [ValListHasTypes], fun _ _ => rfl⟩
  | e :: es, (_, pTy) :: ps, h, hc, hs => by
      simp only [checkArgList] at hc
      cases he : checkExpr .shell prog Γ e with
      | none => simp [he] at hc
      | some ty =>
          simp only [he, Bool.and_eq_true] at hc
          rcases hs e (List.Mem.head _) ty he ffi hffi env henv w h with ⟨v, h1, f1, hv, hev1⟩
          rcases evalExprList_shell_sound_argList pFull prog Γ ffi hffi env henv w es ps h1 hc.2
            (fun x hx => hs x (List.Mem.tail _ hx)) with ⟨vs, h2, f2, hvs, hev2⟩
          refine ⟨v :: vs, h2, max f1 f2, by simp [ValListHasTypes]; exact ⟨valHasType_subsumption hc.1 hv, hvs⟩, ?_⟩
          intro f hf
          have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf)
          have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf)
          simp only [evalExprList, hf1, hf2]
  | [], _ :: _, _, hc, _ | _ :: _, [], _, hc, _ => by simp [checkArgList] at hc

private theorem evalExprList_shell_sound_argTypes (pFull : Program) (prog : Program) (Γ : TyEnv)
    (ffi : FfiImpl) (hffi : FfiWellTyped pFull ffi) (env : Env)
    (henv : EnvHasType pFull pFull.schemas env Γ) (w : ExtWorld) :
    ∀ (es : List Expr) (ps : List Ty) (h : Heap),
      checkArgTypes .shell prog Γ es ps = true →
      (∀ e ∈ es, ∀ ty, checkExpr .shell prog Γ e = some ty → ShellExprSound pFull Γ e ty) →
      ∃ vs h' f0,
        ValListHasTypes pFull pFull.schemas vs ps ∧
        ∀ f ≥ f0, evalExprList (evalFuel f pFull ffi w) h env es = .done vs h'
  | [], [], h, _, _ => ⟨[], h, 0, by simp [ValListHasTypes], fun _ _ => rfl⟩
  | e :: es, pTy :: ps, h, hc, hs => by
      simp only [checkArgTypes] at hc
      cases he : checkExpr .shell prog Γ e with
      | none => simp [he] at hc
      | some ty =>
          simp only [he, Bool.and_eq_true] at hc
          rcases hs e (List.Mem.head _) ty he ffi hffi env henv w h with ⟨v, h1, f1, hv, hev1⟩
          rcases evalExprList_shell_sound_argTypes pFull prog Γ ffi hffi env henv w es ps h1 hc.2
            (fun x hx => hs x (List.Mem.tail _ hx)) with ⟨vs, h2, f2, hvs, hev2⟩
          refine ⟨v :: vs, h2, max f1 f2, by simp [ValListHasTypes]; exact ⟨valHasType_subsumption hc.1 hv, hvs⟩, ?_⟩
          intro f hf
          have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf)
          have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf)
          simp only [evalExprList, hf1, hf2]
  | [], _ :: _, _, hc, _ | _ :: _, [], _, hc, _ => by simp [checkArgTypes] at hc

private theorem evalRecordFields_shell_sound (pFull : Program) (prog : Program) (Γ : TyEnv)
    (ffi : FfiImpl) (hffi : FfiWellTyped pFull ffi) (env : Env)
    (henv : EnvHasType pFull pFull.schemas env Γ) (w : ExtWorld) :
    ∀ (fields : List (String × Expr)) (ftys : List (String × Ty)) (h : Heap),
      noDupKeys fields = true →
      checkRecordFields .shell prog Γ fields = some ftys →
      (∀ k e, (k, e) ∈ fields → ∀ ty, checkExpr .shell prog Γ e = some ty → ShellExprSound pFull Γ e ty) →
      ∃ vfs h' f0,
        ValRecordHasFields pFull pFull.schemas vfs ftys ∧
        ∀ f ≥ f0, evalRecordFields (evalFuel f pFull ffi w) h env fields = .done vfs h'
  | [], ftys, h, _, hc, _ => by
      simp only [checkRecordFields] at hc; cases hc
      exact ⟨[], h, 0, by simp [ValRecordHasFields], fun _ _ => rfl⟩
  | (k, e) :: rest, ftys, h, hnd, hc, hs => by
      simp only [noDupKeys, Bool.and_eq_true] at hnd
      simp only [checkRecordFields] at hc
      cases he : checkExpr .shell prog Γ e with
      | none => simp [he] at hc
      | some t =>
          simp only [he] at hc
          cases hrest : checkRecordFields .shell prog Γ rest with
          | none => simp [hrest] at hc
          | some ts =>
              simp only [hrest] at hc
              cases hc
              rcases hs k e (List.Mem.head _) t he ffi hffi env henv w h with ⟨v, h1, f1, hv, hev1⟩
              rcases evalRecordFields_shell_sound pFull prog Γ ffi hffi env henv w rest ts h1 hnd.2 hrest
                (fun k' e' hm => hs k' e' (List.Mem.tail _ hm)) with ⟨vfs, h2, f2, hvfs, hev2⟩
              have hhk : hasKey vfs k = false := by
                have hk := evalRecordFields_hasKey (evalFuel f2 pFull ffi w) h1 env rest vfs h2
                  (hev2 f2 (Nat.le_refl f2)) k
                rw [hk]
                simpa using hnd.1
              refine ⟨(k, v) :: vfs, h2, max f1 f2, valRecordHasFields_cons_fresh hhk hv hvfs, ?_⟩
              intro f hf
              have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf)
              have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf)
              simp only [evalRecordFields, hf1, hf2]

private theorem evalMapList_shell_sound (pFull : Program) (Γ : TyEnv) (ffi : FfiImpl)
    (hffi : FfiWellTyped pFull ffi) (env : Env) (henv : EnvHasType pFull pFull.schemas env Γ)
    (w : ExtWorld) (elemVar : String) (body : Expr) (elemTy outTy : Ty)
    (hbody : ShellExprSound pFull ((elemVar, elemTy) :: Γ) body outTy) :
    ∀ (vs : List Val) (h : Heap),
      (∀ v ∈ vs, ValHasType pFull pFull.schemas v elemTy) →
      ∃ ys h' f0,
        (∀ y ∈ ys, ValHasType pFull pFull.schemas y outTy) ∧
        ∀ f ≥ f0, evalMapList (evalFuel f pFull ffi w) elemVar body h env vs = .done ys h'
  | [], h, _ => ⟨[], h, 0, fun _ hm => by simp at hm, fun _ _ => rfl⟩
  | x :: xs, h, hvs => by
      have hx : ValHasType pFull pFull.schemas x elemTy := hvs x (List.Mem.head _)
      rcases hbody ffi hffi ((elemVar, x) :: env) (envHasType_cons henv hx) w h with ⟨y, h1, f1, hy, hev1⟩
      rcases evalMapList_shell_sound pFull Γ ffi hffi env henv w elemVar body elemTy outTy hbody xs h1
        (fun u hu => hvs u (List.Mem.tail _ hu)) with ⟨ys, h2, f2, hys, hev2⟩
      refine ⟨y :: ys, h2, max f1 f2, ?_, ?_⟩
      · intro u hu
        rw [List.mem_cons] at hu
        rcases hu with rfl | hutl
        · exact hy
        · exact hys u hutl
      · intro f hf
        have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf)
        have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf)
        simp only [evalMapList, hf1, hf2]

private theorem evalFilterList_shell_sound (pFull : Program) (Γ : TyEnv) (ffi : FfiImpl)
    (hffi : FfiWellTyped pFull ffi) (env : Env) (henv : EnvHasType pFull pFull.schemas env Γ)
    (w : ExtWorld) (elemVar : String) (pred : Expr) (elemTy : Ty)
    (hpred : ShellExprSound pFull ((elemVar, elemTy) :: Γ) pred .bool) :
    ∀ (vs : List Val) (h : Heap),
      (∀ v ∈ vs, ValHasType pFull pFull.schemas v elemTy) →
      ∃ ys h' f0,
        (∀ y ∈ ys, ValHasType pFull pFull.schemas y elemTy) ∧
        ∀ f ≥ f0, evalFilterList (evalFuel f pFull ffi w) elemVar pred h env vs = .done ys h'
  | [], h, _ => ⟨[], h, 0, fun _ hm => by simp at hm, fun _ _ => rfl⟩
  | x :: xs, h, hvs => by
      have hx : ValHasType pFull pFull.schemas x elemTy := hvs x (List.Mem.head _)
      rcases hpred ffi hffi ((elemVar, x) :: env) (envHasType_cons henv hx) w h with ⟨vb, h1, f1, hvb, hev1⟩
      rw [valHasType_bool_iff] at hvb
      rcases hvb with ⟨keep, rfl⟩
      rcases evalFilterList_shell_sound pFull Γ ffi hffi env henv w elemVar pred elemTy hpred xs h1
        (fun u hu => hvs u (List.Mem.tail _ hu)) with ⟨ys, h2, f2, hys, hev2⟩
      refine ⟨if keep then x :: ys else ys, h2, max f1 f2, ?_, ?_⟩
      · intro u hu
        cases keep
        · simp at hu; exact hys u hu
        · simp at hu; rcases hu with rfl | hutl
          · exact hx
          · exact hys u hutl
      · intro f hf
        have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf)
        have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf)
        simp only [evalFilterList, hf1, hf2]

private theorem evalReduceList_shell_sound (pFull : Program) (Γ : TyEnv) (ffi : FfiImpl)
    (hffi : FfiWellTyped pFull ffi) (env : Env) (henv : EnvHasType pFull pFull.schemas env Γ)
    (w : ExtWorld) (accVar elemVar : String) (body : Expr) (elemTy accTy nextTy : Ty)
    (hsub : subTy nextTy accTy = true)
    (hbody : ShellExprSound pFull ((elemVar, elemTy) :: (accVar, accTy) :: Γ) body nextTy) :
    ∀ (vs : List Val) (acc : Val) (h : Heap),
      (∀ v ∈ vs, ValHasType pFull pFull.schemas v elemTy) →
      ValHasType pFull pFull.schemas acc accTy →
      ∃ res h' f0,
        ValHasType pFull pFull.schemas res accTy ∧
        ∀ f ≥ f0, evalReduceList (evalFuel f pFull ffi w) accVar elemVar body h env acc vs = .done res h'
  | [], acc, h, _, hacc => ⟨acc, h, 0, hacc, fun _ _ => rfl⟩
  | x :: xs, acc, h, hvs, hacc => by
      have hx : ValHasType pFull pFull.schemas x elemTy := hvs x (List.Mem.head _)
      rcases hbody ffi hffi ((elemVar, x) :: (accVar, acc) :: env)
        (envHasType_cons (envHasType_cons henv hacc) hx) w h with ⟨acc', h1, f1, hacc', hev1⟩
      have haccSub := valHasType_subsumption hsub hacc'
      rcases evalReduceList_shell_sound pFull Γ ffi hffi env henv w accVar elemVar body elemTy accTy nextTy
        hsub hbody xs acc' h1 (fun u hu => hvs u (List.Mem.tail _ hu)) haccSub with ⟨res, h2, f2, hres, hev2⟩
      refine ⟨res, h2, max f1 f2, hres, ?_⟩
      intro f hf
      have hf1 := hev1 f (Nat.le_trans (Nat.le_max_left f1 f2) hf)
      have hf2 := hev2 f (Nat.le_trans (Nat.le_max_right f1 f2) hf)
      simp only [evalReduceList, hf1, hf2]

theorem checkExpr_shell_sound (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas) (hndF : noDupFuncs pFull.funcs = true)
    (hPredFull : SchemasPredSound pFull.schemas pFull)
    (hFfiChk : checkFfis pFull.schemas pFull.ffis = true) :
    ∀ (sz : Nat) (e : Expr), e.size ≤ sz →
      ∀ (fs : List FuncDecl) (Γ : TyEnv) (τ : Ty),
        FuncSuffix fs pFull.funcs →
        FuncsCoreSound fs pFull →
        FuncsShellSound fs pFull →
        checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ e = some τ →
        ShellExprSound pFull Γ e τ := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
      intro e hsz fs Γ τ hsufF hCore hShell hc ffi hffi env henv w h
      have ihHere : ∀ (e' : Expr), e'.size < e.size →
          ∀ {Γ' τ'},
            checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ' e' = some τ' →
            ShellExprSound pFull Γ' e' τ' := by
        intro e' hlt Γ' τ' hc'
        have hltSz : e'.size < sz := Nat.lt_of_lt_of_le hlt hsz
        exact ih e'.size hltSz e' (Nat.le_refl _) fs Γ' τ' hsufF hCore hShell hc'
      cases e with
      | intLit n =>
          simp only [checkExpr] at hc; cases hc
          exact ⟨.vInt n, h, 1, by rw [valHasType_int_iff]; exact ⟨n, rfl⟩, fun f hf => by cases f with | zero => omega | succ k => rfl⟩
      | safeIntLit n =>
          simp only [checkExpr] at hc
          split at hc
          · rename_i hr; cases hc
            exact ⟨.vSafeInt n, h, 1, by rw [valHasType_safeInt_iff]; exact ⟨n, rfl, hr⟩, fun f hf => by
              cases f with | zero => omega | succ k => simp [evalFuel, hr]⟩
          · cases hc
      | strLit s =>
          simp only [checkExpr] at hc; cases hc
          exact ⟨.vStr s, h, 1, by rw [valHasType_str_iff]; exact ⟨s, rfl⟩, fun f hf => by cases f with | zero => omega | succ k => rfl⟩
      | boolLit b =>
          simp only [checkExpr] at hc; cases hc
          exact ⟨.vBool b, h, 1, by rw [valHasType_bool_iff]; exact ⟨b, rfl⟩, fun f hf => by cases f with | zero => omega | succ k => rfl⟩
      | unitLit =>
          simp only [checkExpr] at hc; cases hc
          exact ⟨.vUnit, h, 1, by rw [valHasType_unit_iff], fun f hf => by cases f with | zero => omega | succ k => rfl⟩
      | var x =>
          simp only [checkExpr] at hc
          rcases henv x τ hc with ⟨v, hlu, hv⟩
          exact ⟨v, h, 1, hv, fun f hf => by cases f with | zero => omega | succ k => simp [evalFuel, hlu]⟩
      | letConst x annTy rhs body =>
          simp only [checkExpr] at hc
          split at hc
          · cases hrhs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ rhs with
            | none => simp [hrhs] at hc
            | some rhsTy =>
                simp only [hrhs] at hc
                split at hc
                · rename_i hsub
                  rcases ihHere rhs (by simp [Expr.size]; try omega) hrhs ffi hffi env henv w h with
                    ⟨vr, h1, f1, hvr, hev1⟩
                  have hvrAnn := valHasType_subsumption hsub hvr
                  rcases ihHere body (by simp [Expr.size]; try omega) hc ffi hffi ((x, vr) :: env)
                    (envHasType_cons henv hvrAnn) w h1 with ⟨vb, h2, f2, hvb, hev2⟩
                  refine ⟨vb, h2, max f1 f2 + 1, hvb, fun f hf => ?_⟩
                  cases f with | zero => omega | succ k =>
                    simp [evalFuel, hev1 k (by omega), hev2 k (by omega)]
                · cases hc
          · cases hc
      | unOp op arg =>
          simp only [checkExpr] at hc
          cases harg : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ arg with
          | none => simp [harg] at hc
          | some argTy =>
              simp only [harg] at hc
              rcases ihHere arg (by simp [Expr.size]; try omega) harg ffi hffi env henv w h with
                ⟨varg, h1, f1, hvarg, hev1⟩
              rcases checkUnOp_sound hc hvarg with ⟨rv, hrv, hvrv⟩
              refine ⟨rv, h1, f1 + 1, hvrv, fun f hf => ?_⟩
              cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega), hrv]
      | binOp op lhs rhs =>
          simp only [checkExpr] at hc
          cases hlhs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ lhs with
          | none => simp [hlhs] at hc
          | some lTy =>
              cases hrhs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ rhs with
              | none => simp [hlhs, hrhs] at hc
              | some rTy =>
                  simp only [hlhs, hrhs] at hc
                  rcases ihHere lhs (by simp [Expr.size]; try omega) hlhs ffi hffi env henv w h with
                    ⟨vl, h1, f1, hvl, hev1⟩
                  rcases ihHere rhs (by simp [Expr.size]; try omega) hrhs ffi hffi env henv w h1 with
                    ⟨vr, h2, f2, hvr, hev2⟩
                  rcases checkBinOp_sound hc hvl hvr with ⟨rv, hrv, hvrv⟩
                  refine ⟨rv, h2, max f1 f2 + 1, hvrv, fun f hf => ?_⟩
                  cases f with | zero => omega | succ k =>
                    simp [evalFuel, hev1 k (by omega), hev2 k (by omega), hrv]
      | intToSafeInt arg =>
          simp only [checkExpr] at hc
          cases harg : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ arg with
          | none => simp [harg] at hc
          | some argTy =>
              simp only [harg] at hc
              cases argTy <;> simp only at hc <;> try contradiction
              cases hc
              rcases ihHere arg (by simp [Expr.size]; try omega) harg ffi hffi env henv w h with
                ⟨va, h1, f1, hva, hev1⟩
              rw [valHasType_int_iff] at hva; rcases hva with ⟨n, rfl⟩
              refine ⟨if inSafeIntRange n then .vOk (.vSafeInt n) else .vErr (.vStr "safe_int_overflow"),
                h1, f1 + 1, ?_, fun f hf => ?_⟩
              · rw [valHasType_result_iff]; split
                · rename_i hr; exact Or.inl ⟨.vSafeInt n, rfl, by rw [valHasType_safeInt_iff]; exact ⟨n, rfl, hr⟩⟩
                · exact Or.inr ⟨.vStr "safe_int_overflow", rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
              · cases f with | zero => omega | succ k =>
                  simp [evalFuel, hev1 k (by omega)]
                  split <;> rfl
      | ifElse cond thenBr elseBr =>
          simp only [checkExpr] at hc
          cases hcond : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ cond with
          | none => simp [hcond] at hc
          | some cTy =>
              simp only [hcond] at hc
              cases cTy <;> simp only at hc <;> try contradiction
              cases ht : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ thenBr with
              | none => simp [ht] at hc
              | some t1 =>
                  cases hebr : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ elseBr with
                  | none => simp [ht, hebr] at hc
                  | some t2 =>
                      simp only [ht, hebr] at hc
                      have ⟨hsub1, hsub2⟩ := joinSubTy_sub hc
                      rcases ihHere cond (by simp [Expr.size]; try omega) hcond ffi hffi env henv w h with
                        ⟨vc, h1, fc, hvc, hevc⟩
                      rw [valHasType_bool_iff] at hvc; rcases hvc with ⟨b, rfl⟩
                      cases b
                      · rcases ihHere elseBr (by simp [Expr.size]; try omega) hebr ffi hffi env henv w h1 with
                          ⟨v2, h2, f2, hv2, hev2⟩
                        refine ⟨v2, h2, max fc f2 + 1, valHasType_subsumption hsub2 hv2, fun f hf => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevc k (by omega), hev2 k (by omega)]
                      · rcases ihHere thenBr (by simp [Expr.size]; try omega) ht ffi hffi env henv w h1 with
                          ⟨v1, h2, f1, hv1, hev1⟩
                        refine ⟨v1, h2, max fc f1 + 1, valHasType_subsumption hsub1 hv1, fun f hf => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevc k (by omega), hev1 k (by omega)]
      | recordLit fields =>
          simp only [checkExpr] at hc
          split at hc
          · rename_i hnd
            cases hcrf : checkRecordFields .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                Γ fields with
            | none => simp [hcrf] at hc
            | some ftys =>
                simp only [hcrf] at hc; cases hc
                rcases evalRecordFields_shell_sound pFull
                  { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ ffi hffi env henv w
                  fields ftys h hnd hcrf (fun k e' hm ty' hce =>
                    ihHere e' (by have := Expr.fieldsSize_mem hm; simp [Expr.size]; omega) hce) with
                  ⟨vfs, h1, f1, hvfs, hev1⟩
                refine ⟨.vRecord vfs, h1, f1 + 1, ?_, fun f hf => ?_⟩
                · rw [valHasType_record_iff]; exact ⟨vfs, rfl, hvfs⟩
                · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega)]
          · cases hc
      | fieldGet target field =>
          simp only [checkExpr] at hc
          cases ht : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ target with
          | none => simp [ht] at hc
          | some tTy =>
              simp only [ht] at hc
              cases tTy <;> simp only at hc <;> try contradiction
              rename_i ftys
              rcases ihHere target (by simp [Expr.size]; try omega) ht ffi hffi env henv w h with
                ⟨vt, h1, f1, hvt, hev1⟩
              cases vt with
              | vRecord vfs =>
                  rw [valHasType_record_iff] at hvt
                  rcases hvt with ⟨vfs', heqv, hvfs⟩; cases heqv
                  rcases valRecordHasFields_lookup hvfs hc with ⟨vf, hlu, hvf⟩
                  refine ⟨vf, h1, f1 + 1, hvf, fun f hf => ?_⟩
                  cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega), hlu]
              | _ => rw [valHasType_record_iff] at hvt; rcases hvt with ⟨_, heq, _⟩; cases heq
      | adtCtor tag payload adtTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases adtTy with
            | adt variants =>
                cases hlu : lookupAssoc variants tag with
                | none => simp [hlu] at hc
                | some payloadTy =>
                    cases hpay : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                        Γ payload with
                    | none => simp [hlu, hpay] at hc
                    | some actualTy =>
                        simp only [hlu, hpay] at hc
                        split at hc
                        · rename_i hsub
                          cases hc
                          rcases ihHere payload (by simp [Expr.size]; try omega) hpay ffi hffi env henv w h with
                            ⟨vp, h1, f1, hvp, hev1⟩
                          refine ⟨.vAdt tag vp, h1, f1 + 1, ?_, fun f hf => ?_⟩
                          · rw [valHasType_adt_iff]
                            exact ⟨tag, vp, payloadTy, rfl, hlu, valHasType_subsumption hsub hvp⟩
                          · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega)]
                        · cases hc
            | _ => simp only at hc; contradiction
          · cases hc
      | switch scrut cases =>
          simp only [checkExpr] at hc
          cases hs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ scrut with
          | none => simp [hs] at hc
          | some sTy =>
              simp only [hs] at hc
              cases sTy <;> simp only at hc <;> try contradiction
              rename_i variants
              cases cases with
              | nil => simp [checkSwitchBody] at hc
              | cons c0 crest =>
                  rcases c0 with ⟨t0, b0, e0⟩
                  simp only [checkSwitchBody] at hc
                  split at hc
                  · rename_i hpre
                    simp only [Bool.and_eq_true, List.all_eq_true] at hpre
                    cases hlu0 : lookupAssoc variants t0 with
                    | none => simp [hlu0] at hc
                    | some pty0 =>
                        simp only [hlu0] at hc
                        cases he0 : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                            ((b0, pty0) :: Γ) e0 with
                        | none => simp [he0] at hc
                        | some resTy =>
                            simp only [he0] at hc
                            have ⟨hmono, hmemSpec⟩ := checkSwitchCases_spec pFull .shell
                              { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                              Γ variants crest resTy τ hc
                            rcases ihHere scrut (by simp [Expr.size]; try omega) hs ffi hffi env henv w h with
                              ⟨vscr, h1, f1, hvscr, hevs⟩
                            rw [valHasType_adt_iff] at hvscr
                            rcases hvscr with ⟨tag, payload, payloadTy, rfl, hluv, hpay⟩
                            have hall := hpre.2 (tag, payloadTy) (lookupAssoc_some_mem hluv)
                            simp only [hasKey, Option.isSome_iff_exists] at hall
                            rcases hall with ⟨⟨binder, body⟩, hluc⟩
                            have hcmem := lookupAssoc_some_mem hluc
                            simp only [List.mem_cons] at hcmem
                            rcases hcmem with heqc | hrestc
                            · cases heqc
                              rw [hlu0] at hluv; cases hluv
                              rcases ihHere e0 (by simp [Expr.size, Expr.casesSize]; omega) he0 ffi hffi
                                ((b0, payload) :: env) (envHasType_cons henv hpay) w h1 with
                                ⟨vb, h2, f2, hvb, hevb⟩
                              refine ⟨vb, h2, max f1 f2 + 1, hmono vb hvb, fun f hf => ?_⟩
                              cases f with | zero => omega | succ k =>
                                simp [evalFuel, hevs k (by omega), hluc, hevb k (by omega)]
                            · rcases hmemSpec tag binder body hrestc with ⟨pty, bTy, hlup, hbody, hsubOut⟩
                              rw [hlup] at hluv; cases hluv
                              have hltb : body.size < (Expr.switch scrut ((t0, b0, e0) :: crest)).size := by
                                have := Expr.casesSize_mem hrestc
                                simp [Expr.size, Expr.casesSize] at this ⊢; omega
                              rcases ihHere body hltb hbody ffi hffi ((binder, payload) :: env)
                                (envHasType_cons henv hpay) w h1 with ⟨vb, h2, f2, hvb, hevb⟩
                              refine ⟨vb, h2, max f1 f2 + 1, hsubOut vb hvb, fun f hf => ?_⟩
                              cases f with | zero => omega | succ k =>
                                simp [evalFuel, hevs k (by omega), hluc, hevb k (by omega)]
                  · simp at hc
      | optNone elemTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases hc
            refine ⟨.vNone, h, 1, ?_, fun f hf => by cases f with | zero => omega | succ k => rfl⟩
            rw [valHasType_option_iff]; exact Or.inl rfl
          · cases hc
      | optSome val =>
          simp only [checkExpr] at hc
          cases hval : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ val with
          | none => simp [hval] at hc
          | some vTy =>
              simp only [hval] at hc; cases hc
              rcases ihHere val (by simp [Expr.size]; try omega) hval ffi hffi env henv w h with
                ⟨vv, h1, f1, hvv, hev1⟩
              refine ⟨.vSome vv, h1, f1 + 1, ?_, fun f hf => ?_⟩
              · rw [valHasType_option_iff]; exact Or.inr ⟨vv, rfl, hvv⟩
              · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega)]
      | matchOpt scrut someVar someBr noneBr =>
          simp only [checkExpr] at hc
          cases hs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ scrut with
          | none => simp [hs] at hc
          | some sTy =>
              simp only [hs] at hc
              cases sTy <;> simp only at hc <;> try contradiction
              rename_i elemTy
              cases hsbr : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                  ((someVar, elemTy) :: Γ) someBr with
              | none => simp [hsbr] at hc
              | some t1 =>
                  cases hnbr : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                      Γ noneBr with
                  | none => simp [hsbr, hnbr] at hc
                  | some t2 =>
                      simp only [hsbr, hnbr] at hc
                      have ⟨hsub1, hsub2⟩ := joinSubTy_sub hc
                      rcases ihHere scrut (by simp [Expr.size]; try omega) hs ffi hffi env henv w h with
                        ⟨vscr, h1, f1, hvscr, hevs⟩
                      rw [valHasType_option_iff] at hvscr
                      rcases hvscr with rfl | ⟨x, rfl, hx⟩
                      · rcases ihHere noneBr (by simp [Expr.size]; try omega) hnbr ffi hffi env henv w h1 with
                          ⟨vn, h2, f2, hvn, hevn⟩
                        refine ⟨vn, h2, max f1 f2 + 1, valHasType_subsumption hsub2 hvn, fun f hf => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevs k (by omega), hevn k (by omega)]
                      · rcases ihHere someBr (by simp [Expr.size]; try omega) hsbr ffi hffi ((someVar, x) :: env)
                          (envHasType_cons henv hx) w h1 with ⟨vsb, h2, f2, hvsb, hevsb⟩
                        refine ⟨vsb, h2, max f1 f2 + 1, valHasType_subsumption hsub1 hvsb, fun f hf => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevs k (by omega), hevsb k (by omega)]
      | ok val errTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases hv : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ val with
            | none => simp [hv] at hc
            | some okTy =>
                simp only [hv] at hc; cases hc
                rcases ihHere val (by simp [Expr.size]; try omega) hv ffi hffi env henv w h with
                  ⟨vv, h1, f1, hvv, hev1⟩
                refine ⟨.vOk vv, h1, f1 + 1, ?_, fun f hf => ?_⟩
                · rw [valHasType_result_iff]; exact Or.inl ⟨vv, rfl, hvv⟩
                · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega)]
          · cases hc
      | err val okTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases hv : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ val with
            | none => simp [hv] at hc
            | some errTy =>
                simp only [hv] at hc; cases hc
                rcases ihHere val (by simp [Expr.size]; try omega) hv ffi hffi env henv w h with
                  ⟨ve, h1, f1, hve, hev1⟩
                refine ⟨.vErr ve, h1, f1 + 1, ?_, fun f hf => ?_⟩
                · rw [valHasType_result_iff]; exact Or.inr ⟨ve, rfl, hve⟩
                · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega)]
          · cases hc
      | matchResult scrut okVar okBr errVar errBr =>
          simp only [checkExpr] at hc
          cases hs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ scrut with
          | none => simp [hs] at hc
          | some sTy =>
              simp only [hs] at hc
              cases sTy <;> simp only at hc <;> try contradiction
              rename_i okTy errTy
              cases hokbr : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                  ((okVar, okTy) :: Γ) okBr with
              | none => simp [hokbr] at hc
              | some t1 =>
                  cases herrbr : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                      ((errVar, errTy) :: Γ) errBr with
                  | none => simp [hokbr, herrbr] at hc
                  | some t2 =>
                      simp only [hokbr, herrbr] at hc
                      have ⟨hsub1, hsub2⟩ := joinSubTy_sub hc
                      rcases ihHere scrut (by simp [Expr.size]; try omega) hs ffi hffi env henv w h with
                        ⟨vscr, h1, f1, hvscr, hevs⟩
                      rw [valHasType_result_iff] at hvscr
                      rcases hvscr with ⟨x, rfl, hx⟩ | ⟨ev, rfl, hev⟩
                      · rcases ihHere okBr (by simp [Expr.size]; try omega) hokbr ffi hffi ((okVar, x) :: env)
                          (envHasType_cons henv hx) w h1 with ⟨vo, h2, f2, hvo, hevo⟩
                        refine ⟨vo, h2, max f1 f2 + 1, valHasType_subsumption hsub1 hvo, fun f hf => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevs k (by omega), hevo k (by omega)]
                      · rcases ihHere errBr (by simp [Expr.size]; try omega) herrbr ffi hffi ((errVar, ev) :: env)
                          (envHasType_cons henv hev) w h1 with ⟨ve, h2, f2, hve, heve⟩
                        refine ⟨ve, h2, max f1 f2 + 1, valHasType_subsumption hsub2 hve, fun f hf => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevs k (by omega), heve k (by omega)]
      | schemaDecode schemaName raw =>
          simp only [checkExpr] at hc
          cases hlu : lookupSchema pFull.schemas schemaName with
          | none => simp [hlu] at hc
          | some decl =>
              cases hraw : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ raw with
              | none => simp [hlu, hraw] at hc
              | some rawTy =>
                  simp only [hlu, hraw] at hc
                  split at hc
                  · rename_i hsub
                    cases hc
                    rcases lookupSchemaWithRest_some_of_lookupSchema hlu with ⟨rest, hfullWR⟩
                    have hsufDecl : SchemaSuffix (decl :: rest) pFull.schemas :=
                      (lookupSchemaWithRest_of_suffix hndS (schemaSuffix_refl _) hfullWR).2
                    have hsufRest := schemaSuffix_tail hsufDecl
                    have ⟨hbtDecl, _⟩ := lookupSchemaWithRest_baseWellTyped hbtS hfullWR
                    rcases ihHere raw (by simp [Expr.size]; try omega) hraw ffi hffi env henv w h with
                      ⟨vraw, h1, f1, hvraw, hevr⟩
                    have hvrawBase := valHasType_subsumption hsub hvraw
                    rcases hPredFull schemaName decl rest hfullWR vraw hvrawBase with ⟨b, f2, hpred⟩
                    have hvrawRest : ValHasType pFull rest vraw decl.baseTy :=
                      (valHasType_iff_of_schemaSuffix pFull hndS hbtS rest decl.baseTy vraw hsufRest
                        (checkDataTy_to_checkTy true rest decl.baseTy hbtDecl)).mpr hvrawBase
                    cases b
                    · refine ⟨.vErr (.vStr ("schema_failed:" ++ schemaName)), h1, max f1 f2 + 1, ?_, ?_⟩
                      · rw [valHasType_result_iff]; exact Or.inr ⟨_, rfl, by rw [valHasType_str_iff]; exact ⟨_, rfl⟩⟩
                      · intro f hf
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevr k (by omega), hlu, hpred k (by omega) ffi w h1]
                    · refine ⟨.vOk (.vBrand schemaName vraw), h1, max f1 f2 + 1, ?_, ?_⟩
                      · rw [valHasType_result_iff]
                        refine Or.inl ⟨.vBrand schemaName vraw, rfl, ?_⟩
                        rw [valHasType_brand_iff]
                        exact ⟨decl, rest, vraw, hfullWR, rfl, hvrawRest, f2, hpred⟩
                      · intro f hf
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hevr k (by omega), hlu, hpred k (by omega) ffi w h1]
                  · cases hc
      | brandUnwrap target =>
          simp only [checkExpr] at hc
          cases ht : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ target with
          | none => simp [ht] at hc
          | some tTy =>
              simp only [ht] at hc
              cases tTy <;> simp only at hc <;> try contradiction
              rename_i schemaName
              cases hlu : lookupSchema pFull.schemas schemaName with
              | none => simp [hlu] at hc
              | some decl =>
                  simp only [hlu] at hc; cases hc
                  rcases lookupSchemaWithRest_some_of_lookupSchema hlu with ⟨rest, hfullWR⟩
                  have hsufDecl : SchemaSuffix (decl :: rest) pFull.schemas :=
                    (lookupSchemaWithRest_of_suffix hndS (schemaSuffix_refl _) hfullWR).2
                  have hsufRest := schemaSuffix_tail hsufDecl
                  have ⟨hbtDecl, _⟩ := lookupSchemaWithRest_baseWellTyped hbtS hfullWR
                  rcases ihHere target (by simp [Expr.size]; try omega) ht ffi hffi env henv w h with
                    ⟨vt, h1, f1, hvt, hevt⟩
                  rw [valHasType_brand_iff] at hvt
                  rcases hvt with ⟨d', r', raw, hwr', rfl, hrawRest, _⟩
                  rw [hfullWR] at hwr'; cases hwr'
                  have hrawFull : ValHasType pFull pFull.schemas raw decl.baseTy :=
                    (valHasType_iff_of_schemaSuffix pFull hndS hbtS rest decl.baseTy raw hsufRest
                      (checkDataTy_to_checkTy true rest decl.baseTy hbtDecl)).mp hrawRest
                  refine ⟨raw, h1, f1 + 1, hrawFull, fun f hf => ?_⟩
                  cases f with | zero => omega | succ k => simp [evalFuel, hevt k (by omega)]
      | listLit elemTy elems =>
          simp only [checkExpr] at hc
          split at hc
          · split at hc
            · rename_i hce
              cases hc
              rcases evalExprList_shell_sound_elems pFull
                { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ ffi hffi env henv w
                elemTy elems h hce (fun el hm ty hcel =>
                  ihHere el (by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hcel) with
                ⟨vs, h1, f1, hvs, hevs⟩
              refine ⟨.vList vs, h1, f1 + 1, ?_, fun f hf => ?_⟩
              · rw [valHasType_list_iff]; exact ⟨vs, rfl, hvs⟩
              · cases f with | zero => omega | succ k => simp [evalFuel, hevs k (by omega)]
            · cases hc
          · cases hc
      | listMap xs elemVar body =>
          simp only [checkExpr] at hc
          cases hxs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ xs with
          | none => simp [hxs] at hc
          | some xTy =>
              simp only [hxs] at hc
              cases xTy <;> simp only at hc <;> try contradiction
              rename_i elemTy
              cases hb : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                  ((elemVar, elemTy) :: Γ) body with
              | none => simp [hb] at hc
              | some outTy =>
                  simp only [hb] at hc; cases hc
                  rcases ihHere xs (by simp [Expr.size]; try omega) hxs ffi hffi env henv w h with
                    ⟨vxs, h1, f1, hvxs, hev1⟩
                  rw [valHasType_list_iff] at hvxs
                  rcases hvxs with ⟨vs, rfl, hvs⟩
                  have hbodySound : ShellExprSound pFull ((elemVar, elemTy) :: Γ) body outTy :=
                    ihHere body (by simp [Expr.size]; try omega) hb
                  rcases evalMapList_shell_sound pFull Γ ffi hffi env henv w elemVar body elemTy outTy
                    hbodySound vs h1 hvs with ⟨ys, h2, f2, hys, hev2⟩
                  refine ⟨.vList ys, h2, max f1 f2 + 1, ?_, fun f hf => ?_⟩
                  · rw [valHasType_list_iff]; exact ⟨ys, rfl, hys⟩
                  · cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega), hev2 k (by omega)]
      | listFilter xs elemVar pred =>
          simp only [checkExpr] at hc
          cases hxs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ xs with
          | none => simp [hxs] at hc
          | some xTy =>
              simp only [hxs] at hc
              cases xTy <;> simp only at hc <;> try contradiction
              rename_i elemTy
              cases hp : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                  ((elemVar, elemTy) :: Γ) pred with
              | none => simp [hp] at hc
              | some pTy =>
                  simp only [hp] at hc
                  cases pTy <;> simp only at hc <;> try contradiction
                  cases hc
                  rcases ihHere xs (by simp [Expr.size]; try omega) hxs ffi hffi env henv w h with
                    ⟨vxs, h1, f1, hvxs, hev1⟩
                  rw [valHasType_list_iff] at hvxs
                  rcases hvxs with ⟨vs, rfl, hvs⟩
                  have hpredSound : ShellExprSound pFull ((elemVar, elemTy) :: Γ) pred .bool :=
                    ihHere pred (by simp [Expr.size]; try omega) hp
                  rcases evalFilterList_shell_sound pFull Γ ffi hffi env henv w elemVar pred elemTy
                    hpredSound vs h1 hvs with ⟨ys, h2, f2, hys, hev2⟩
                  refine ⟨.vList ys, h2, max f1 f2 + 1, ?_, fun f hf => ?_⟩
                  · rw [valHasType_list_iff]; exact ⟨ys, rfl, hys⟩
                  · cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega), hev2 k (by omega)]
      | listReduce xs init accVar elemVar body =>
          simp only [checkExpr] at hc
          cases hxs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ xs with
          | none => simp [hxs] at hc
          | some xTy =>
              cases hinit : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ init with
              | none => simp [hxs, hinit] at hc
              | some accTy =>
                  simp only [hxs, hinit] at hc
                  cases xTy <;> simp only at hc <;> try contradiction
                  rename_i elemTy
                  cases hb : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                      ((elemVar, elemTy) :: (accVar, accTy) :: Γ) body with
                  | none => simp [hb] at hc
                  | some nextTy =>
                      simp only [hb] at hc
                      split at hc
                      · rename_i hsub
                        cases hc
                        rcases ihHere xs (by simp [Expr.size]; try omega) hxs ffi hffi env henv w h with
                          ⟨vxs, h1, f1, hvxs, hev1⟩
                        rw [valHasType_list_iff] at hvxs
                        rcases hvxs with ⟨vs, rfl, hvs⟩
                        rcases ihHere init (by simp [Expr.size]; try omega) hinit ffi hffi env henv w h1 with
                          ⟨vacc, h2, f2, hvacc, hev2⟩
                        have hbodySound : ShellExprSound pFull ((elemVar, elemTy) :: (accVar, τ) :: Γ) body nextTy :=
                          ihHere body (by simp [Expr.size]; try omega) hb
                        rcases evalReduceList_shell_sound pFull Γ ffi hffi env henv w accVar elemVar body
                          elemTy τ nextTy hsub hbodySound vs vacc h2 hvs hvacc with ⟨res, h3, f3, hres, hev3⟩
                        refine ⟨res, h3, max (max f1 f2) f3 + 1, hres, fun f hf => ?_⟩
                        cases f with | zero => omega | succ k =>
                          simp [evalFuel, hev1 k (by omega), hev2 k (by omega), hev3 k (by omega)]
                      · cases hc
      | callFunc fnName args =>
          simp only [checkExpr] at hc
          cases hlu : lookupFunc fs fnName with
          | none => simp [hlu] at hc
          | some fn =>
              simp only [hlu] at hc
              simp only [Bool.true_and] at hc
              split at hc
              · rename_i hca
                cases hc
                have hfullLu := lookupFunc_of_suffix hndF hsufF hlu
                rcases evalExprList_shell_sound_argList pFull
                  { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ ffi hffi env henv w
                  args fn.params h hca (fun el hm ty hcel =>
                    ihHere el (by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hcel) with
                  ⟨vs, h1, f1, hvs, hev1⟩
                cases hl : fn.layer with
                | core =>
                    rcases hCore fnName fn hlu hl vs hvs with ⟨fnEnv, vret, f2, hbind, hvret, hev2⟩
                    refine ⟨vret, h1, max f1 f2 + 1, hvret, fun f hf => ?_⟩
                    cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega), hfullLu, hbind, hev2 k (by omega) ffi w h1]
                | shell =>
                    rcases hShell fnName fn hlu hl ffi hffi vs hvs w h1 with
                      ⟨fnEnv, vret, h2, f2, hbind, hvret, hev2⟩
                    refine ⟨vret, h2, max f1 f2 + 1, hvret, fun f hf => ?_⟩
                    cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega), hfullLu, hbind, hev2 k (by omega)]
              · cases hc
      | lam isShell params retTy body =>
          simp only [checkExpr] at hc
          change (if (false && isShell) = true then none else _) = some τ at hc
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hc
          cases isShell with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hc
              split at hc
              · cases hcb : checkExpr .core { schemas := pFull.schemas, ffis := [], funcs := fs }
                    (params ++ Γ) body with
                | none => simp only [hcb] at hc; cases hc
                | some bodyTy =>
                    simp only [hcb] at hc
                    split at hc
                    · rename_i hsub
                      cases hc
                      refine ⟨.vClosure env params body, h, 1, ?_, fun f hf => ?_⟩
                      · rw [valHasType_fn_core_iff]
                        refine ⟨env, params, body, rfl, fun vs hvs => ?_⟩
                        rcases bindParams_some_of_valListHasTypes hvs with ⟨callEnv, hbind⟩
                        have henvCall := envHasType_bindParams_append henv hbind hvs
                        rcases checkExpr_core_sound pFull hndS hbtS hndF body.size body (Nat.le_refl _)
                          pFull.schemas fs [] (params ++ Γ) bodyTy (schemaSuffix_refl _) hPredFull
                          hsufF hCore hcb (callEnv ++ env) henvCall with ⟨vret, f0, hvret, hevb⟩
                        exact ⟨callEnv, vret, f0, hbind, valHasType_subsumption hsub hvret, hevb⟩
                      · cases f with | zero => omega | succ k => rfl
                    · cases hc
              · cases hc
          | true =>
              simp only [↓reduceIte] at hc
              split at hc
              · cases hcb : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                    (params ++ Γ) body with
                | none => simp only [hcb] at hc; cases hc
                | some bodyTy =>
                    simp only [hcb] at hc
                    split at hc
                    · rename_i hsub
                      cases hc
                      refine ⟨.vClosure env params body, h, 1, ?_, fun f hf => ?_⟩
                      · rw [valHasType_fn_shell_iff]
                        refine ⟨env, params, body, rfl, fun ffi' hffi' vs hvs w' hh' => ?_⟩
                        rcases bindParams_some_of_valListHasTypes hvs with ⟨callEnv, hbind⟩
                        have henvCall := envHasType_bindParams_append henv hbind hvs
                        rcases ihHere body (by simp [Expr.size]; try omega) hcb ffi' hffi' (callEnv ++ env)
                          henvCall w' hh' with ⟨vret, hret, f0, hvret, hevb⟩
                        exact ⟨callEnv, vret, hret, f0, hbind, valHasType_subsumption hsub hvret, hevb⟩
                      · cases f with | zero => omega | succ k => rfl
                    · cases hc
              · cases hc
      | callClosure callee args =>
          simp only [checkExpr] at hc
          cases hcal : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ callee with
          | none => simp [hcal] at hc
          | some cTy =>
              simp only [hcal] at hc
              cases cTy <;> simp only at hc <;> try contradiction
              rename_i isShell paramTys retTy
              simp only [Bool.true_and] at hc
              split at hc
              · rename_i hca
                cases hc
                rcases ihHere callee (by simp [Expr.size]; try omega) hcal ffi hffi env henv w h with
                  ⟨vc, h1, f1, hvc, hev1⟩
                rcases evalExprList_shell_sound_argTypes pFull
                  { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ ffi hffi env henv w
                  args paramTys h1 hca (fun el hm ty hcel =>
                    ihHere el (by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hcel) with
                  ⟨vs, h2, f2, hvs, hev2⟩
                cases isShell with
                | false =>
                    rw [valHasType_fn_core_iff] at hvc
                    rcases hvc with ⟨cEnv, params, body, rfl, hfn⟩
                    rcases hfn vs hvs with ⟨callEnv, vret, f3, hbind, hvret, hev3⟩
                    refine ⟨vret, h2, max (max f1 f2) f3 + 1, hvret, fun f hf => ?_⟩
                    cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega), hev2 k (by omega), hbind, hev3 k (by omega) ffi w h2]
                | true =>
                    rw [valHasType_fn_shell_iff] at hvc
                    rcases hvc with ⟨cEnv, params, body, rfl, hfn⟩
                    rcases hfn ffi hffi vs hvs w h2 with ⟨callEnv, vret, h3, f3, hbind, hvret, hev3⟩
                    refine ⟨vret, h3, max (max f1 f2) f3 + 1, hvret, fun f hf => ?_⟩
                    cases f with | zero => omega | succ k =>
                      simp [evalFuel, hev1 k (by omega), hev2 k (by omega), hbind, hev3 k (by omega)]
              · cases hc
      | effectSucceed val errTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases hval : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ val with
            | none => simp [hval] at hc
            | some okTy =>
                simp only [hval] at hc; cases hc
                rcases ihHere val (by simp [Expr.size]; try omega) hval ffi hffi env henv w h with
                  ⟨vv, h1, f1, hvv, hev1⟩
                refine ⟨.vEffOk vv, h1, f1 + 1, ?_, fun f hf => ?_⟩
                · rw [valHasType_effect_iff]; exact Or.inl ⟨vv, rfl, hvv⟩
                · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega)]
          · cases hc
      | effectFail errExpr okTy =>
          simp only [checkExpr] at hc
          split at hc
          · cases herr : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                Γ errExpr with
            | none => simp [herr] at hc
            | some errTy =>
                simp only [herr] at hc; cases hc
                rcases ihHere errExpr (by simp [Expr.size]; try omega) herr ffi hffi env henv w h with
                  ⟨ve, h1, f1, hve, hev1⟩
                refine ⟨.vEffFail ve, h1, f1 + 1, ?_, fun f hf => ?_⟩
                · rw [valHasType_effect_iff]; exact Or.inr ⟨ve, rfl, hve⟩
                · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega)]
          · cases hc
      | effectBind eff varName cont =>
          simp only [checkExpr] at hc
          cases heff : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ eff with
          | none => simp [heff] at hc
          | some eTy =>
              simp only [heff] at hc
              cases eTy <;> simp only at hc <;> try contradiction
              rename_i aTy eTy1
              cases hcont : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                  ((varName, aTy) :: Γ) cont with
              | none => simp [hcont] at hc
              | some cTy =>
                  simp only [hcont] at hc
                  cases cTy <;> simp only at hc <;> try contradiction
                  rename_i bTy eTy2
                  split at hc
                  · rename_i heeq
                    have hreq : eTy1 = eTy2 := by simpa using heeq
                    subst hreq; cases hc
                    rcases ihHere eff (by simp [Expr.size]; try omega) heff ffi hffi env henv w h with
                      ⟨veff, h1, f1, hveff, hev1⟩
                    rw [valHasType_effect_iff] at hveff
                    rcases hveff with ⟨x, rfl, hx⟩ | ⟨ev, rfl, hev⟩
                    · rcases ihHere cont (by simp [Expr.size]; try omega) hcont ffi hffi ((varName, x) :: env)
                        (envHasType_cons henv hx) w h1 with ⟨vc, h2, f2, hvc, hevc⟩
                      refine ⟨vc, h2, max f1 f2 + 1, hvc, fun f hf => ?_⟩
                      cases f with | zero => omega | succ k =>
                        simp [evalFuel, hev1 k (by omega), hevc k (by omega)]
                    · refine ⟨.vEffFail ev, h1, f1 + 1, ?_, fun f hf => ?_⟩
                      · rw [valHasType_effect_iff]; exact Or.inr ⟨ev, rfl, hev⟩
                      · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega)]
                  · cases hc
      | effectCatch eff errVar handler =>
          simp only [checkExpr] at hc
          cases heff : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ eff with
          | none => simp [heff] at hc
          | some eTy =>
              simp only [heff] at hc
              cases eTy <;> simp only at hc <;> try contradiction
              rename_i aTy eTy1
              cases hhan : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs }
                  ((errVar, eTy1) :: Γ) handler with
              | none => simp [hhan] at hc
              | some hTy =>
                  simp only [hhan] at hc
                  cases hTy <;> simp only at hc <;> try contradiction
                  rename_i aTy2 eTy2
                  cases hj : joinSubTy aTy aTy2 with
                  | none => simp [hj] at hc
                  | some merged =>
                      simp only [hj] at hc; cases hc
                      have ⟨hsub1, hsub2⟩ := joinSubTy_sub hj
                      rcases ihHere eff (by simp [Expr.size]; try omega) heff ffi hffi env henv w h with
                        ⟨veff, h1, f1, hveff, hev1⟩
                      rw [valHasType_effect_iff] at hveff
                      rcases hveff with ⟨x, rfl, hx⟩ | ⟨ev, rfl, hev⟩
                      · refine ⟨.vEffOk x, h1, f1 + 1, ?_, fun f hf => ?_⟩
                        · rw [valHasType_effect_iff]
                          exact Or.inl ⟨x, rfl, valHasType_subsumption hsub1 hx⟩
                        · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega)]
                      · rcases ihHere handler (by simp [Expr.size]; try omega) hhan ffi hffi ((errVar, ev) :: env)
                          (envHasType_cons henv hev) w h1 with ⟨vh, h2, f2, hvh, hevh⟩
                        rw [valHasType_effect_iff] at hvh
                        refine ⟨vh, h2, max f1 f2 + 1, ?_, fun f hf => ?_⟩
                        · rw [valHasType_effect_iff]
                          rcases hvh with ⟨x, rfl, hx2⟩ | ⟨ev2, rfl, hev2⟩
                          · exact Or.inl ⟨x, rfl, valHasType_subsumption hsub2 hx2⟩
                          · exact Or.inr ⟨ev2, rfl, hev2⟩
                        · cases f with | zero => omega | succ k =>
                            simp [evalFuel, hev1 k (by omega), hevh k (by omega)]
      | ffiCall ffiName args =>
          simp only [checkExpr] at hc
          cases hlu : lookupFfi pFull.ffis ffiName with
          | none => simp [hlu] at hc
          | some d =>
              simp only [hlu] at hc
              split at hc
              · rename_i hca
                cases hc
                have ⟨hdp, hok, herr⟩ := checkFfis_lookup hFfiChk hlu
                rcases evalExprList_shell_sound_argList pFull
                  { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ ffi hffi env henv w
                  args d.params h hca (fun el hm ty hcel =>
                    ihHere el (by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hcel) with
                  ⟨vs, h1, f1, hvs, hev1⟩
                have hfargs := ffiArgs_of_valListHasTypes pFull hndS hbtS d.params vs hdp hvs
                rcases hffi ffiName d vs w h1 hlu hfargs with ⟨vret, h2, hvdata, hcall⟩
                refine ⟨vret, h2, f1 + 1, ?_, fun f hf => ?_⟩
                · rw [valHasType_effect_iff]
                  rcases hvdata with ⟨x, rfl, hx⟩ | ⟨ev, rfl, hev⟩
                  · exact Or.inl ⟨x, rfl, (ffiDataHasType_iff_valHasType pFull hndS hbtS pFull.schemas d.okTy x
                      (schemaSuffix_refl _) hok).mp hx⟩
                  · exact Or.inr ⟨ev, rfl, (ffiDataHasType_iff_valHasType pFull hndS hbtS pFull.schemas d.errTy ev
                      (schemaSuffix_refl _) herr).mp hev⟩
                · cases f with | zero => omega | succ k => simp [evalFuel, hev1 k (by omega), hcall]
              · cases hc
      | throwExpr _ | whileLoop _ _ | mutateHeap _ _ | readHeap _ | impureGlobal _
      | unsafeCast _ _ | forgeBrand _ _ | switchWithDefault _ _ _ | uncheckedSafeIntArith _ _ _ =>
          simp [checkExpr] at hc

/-! ## Shell Module & Top-Level Program Soundness -/

theorem checkFuncs_shell_sound (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas) (hndF : noDupFuncs pFull.funcs = true)
    (hPredFull : SchemasPredSound pFull.schemas pFull)
    (hFfiChk : checkFfis pFull.schemas pFull.ffis = true)
    (hCoreFull : FuncsCoreSound pFull.funcs pFull) :
    ∀ (fs : List FuncDecl), FuncSuffix fs pFull.funcs → checkFuncs pFull.schemas pFull.ffis fs = true →
      FuncsShellSound fs pFull
  | [], _, _ => fun _ _ hlu => by simp [lookupFunc, lookupFuncWithRest] at hlu
  | f :: rest, hsuf, hchk => by
      simp only [checkFuncs, Bool.and_eq_true] at hchk
      have hsufRest := funcSuffix_tail hsuf
      have hShellRest := checkFuncs_shell_sound pFull hndS hbtS hndF hPredFull hFfiChk hCoreFull
        rest hsufRest hchk.2
      have hCoreRest := funcsCoreSound_of_suffix hndF hsufRest hCoreFull
      intro name fn hlu hlayer ffi hffi vs hvs w h
      by_cases heq : f.name = name
      · simp only [lookupFunc, lookupFuncWithRest, heq, beq_self_eq_true, ↓reduceIte] at hlu
        cases hlu
        have hbodyChk := hchk.1.2
        rw [hlayer] at hbodyChk
        cases hcb : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := rest }
            f.params f.body with
        | none => simp only [hcb] at hbodyChk; cases hbodyChk
        | some bodyTy =>
            simp only [hcb] at hbodyChk
            rcases bindParams_some_of_valListHasTypes hvs with ⟨fnEnv, hbind⟩
            have henv := envHasType_bindParams_of_valList hbind hvs
            rcases checkExpr_shell_sound pFull hndS hbtS hndF hPredFull hFfiChk f.body.size f.body (Nat.le_refl _)
              rest f.params bodyTy hsufRest hCoreRest hShellRest hcb ffi hffi fnEnv henv w h with
              ⟨vret, h', f0, hvret, hev⟩
            exact ⟨fnEnv, vret, h', f0, hbind, valHasType_subsumption hbodyChk hvret, hev⟩
      · rw [lookupFunc_cons_ne heq] at hlu
        exact hShellRest name fn hlu hlayer ffi hffi vs hvs w h

theorem checkProgram_sound {prog : Program} (hchk : checkProgram prog = true) :
    noDupSchemas prog.schemas = true ∧
    SchemasBaseWellTyped prog.schemas ∧
    noDupFuncs prog.funcs = true ∧
    SchemasPredSound prog.schemas prog ∧
    checkFfis prog.schemas prog.ffis = true ∧
    FuncsCoreSound prog.funcs prog ∧
    FuncsShellSound prog.funcs prog := by
  simp only [checkProgram, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hsch, hffi⟩, hfn⟩
  have hndS := checkSchemas_noDup hsch
  have hbtS := checkSchemas_baseWellTyped hsch
  have hndF := checkFuncs_noDup hfn
  have hPred := checkSchemas_sound prog hndS hbtS hndF prog.schemas (schemaSuffix_refl _) hsch
  have hCore := checkFuncs_core_sound prog hndS hbtS hndF hPred prog.funcs (funcSuffix_refl _) hfn
  have hShell := checkFuncs_shell_sound prog hndS hbtS hndF hPred hffi hCore prog.funcs (funcSuffix_refl _) hfn
  exact ⟨hndS, hbtS, hndF, hPred, hffi, hCore, hShell⟩

/-! ## Exported Theorems (Theorems 1–5, 9–11b, 13–15) -/

/-- Theorem 1 (Core Safety): Checked Core expressions never get stuck or throw uncaught exceptions. -/
theorem soundness_no_stuck_no_throw {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some τ) :
    ∃ v f0,
      ValHasType prog prog.schemas v τ ∧
      ∀ fuel ≥ f0, ∀ ffi w h,
        evalFuel fuel prog ffi w h env e = .ok v h ∧
        evalFuel fuel prog ffi w h env e ≠ .stuck ∧
        ∀ msg h', evalFuel fuel prog ffi w h env e ≠ .thrown msg h' := by
  have ⟨hndS, hbtS, hndF, hPred, _, hCore, _⟩ := checkProgram_sound hchk
  rcases checkExpr_core_sound prog hndS hbtS hndF e.size e (Nat.le_refl _) prog.schemas prog.funcs prog.ffis Γ τ
    (schemaSuffix_refl _) hPred (funcSuffix_refl _) hCore he env henv with ⟨v, f0, hv, hev⟩
  refine ⟨v, f0, hv, fun fuel hf ffi w h => ?_⟩
  have hok := hev fuel hf ffi w h
  refine ⟨hok, ?_, ?_⟩
  · intro hcon; simp only [hok] at hcon; cases hcon
  · intro msg h' hcon; simp only [hok] at hcon; cases hcon

/-- Theorem 2 (Core Termination): Every checked Core expression terminates within finite fuel `f0`. -/
theorem soundness_termination {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some τ)
    (ffi : FfiImpl) (w : ExtWorld) (h : Heap) :
    ∃ v f0,
      ValHasType prog prog.schemas v τ ∧
      ∀ fuel ≥ f0, evalFuel fuel prog ffi w h env e = .ok v h := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, hv, hev⟩
  exact ⟨v, f0, hv, fun fuel hf => (hev fuel hf ffi w h).1⟩

/-- Theorem 3 (Referential Transparency): Core expressions yield the identical value across any `ffi`, `w`, `h`. -/
theorem soundness_referential_transparency {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some τ)
    (ffi1 ffi2 : FfiImpl) (w1 w2 : ExtWorld) (h1 h2 : Heap) :
    ∃ v f0,
      ∀ fuel ≥ f0,
        evalFuel fuel prog ffi1 w1 h1 env e = .ok v h1 ∧
        evalFuel fuel prog ffi2 w2 h2 env e = .ok v h2 := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, _, hev⟩
  exact ⟨v, f0, fun fuel hf => ⟨(hev fuel hf ffi1 w1 h1).1, (hev fuel hf ffi2 w2 h2).1⟩⟩

/-- Theorem 4 (Brand Refinement Guarantee): Any well-typed Brand value satisfies its schema predicate. -/
theorem soundness_brand_predicate_holds {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {name : String}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some (.brand name)) :
    ∃ decl rest raw f0 fpred,
      lookupSchemaWithRest prog.schemas name = some (decl, rest) ∧
      ValHasType prog rest raw decl.baseTy ∧
      (∀ fuel ≥ f0, ∀ ffi w h, evalFuel fuel prog ffi w h env e = .ok (.vBrand name raw) h) ∧
      (∀ fuel ≥ fpred, ∀ ffi w h, evalFuel fuel prog ffi w h [(decl.param, raw)] decl.pred = .ok (.vBool true) h) := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, hv, hev⟩
  rw [valHasType_brand_iff] at hv
  rcases hv with ⟨decl, rest, raw, hwr, rfl, hraw, fpred, hpred⟩
  exact ⟨decl, rest, raw, f0, fpred, hwr, hraw, fun fuel hf ffi w h => (hev fuel hf ffi w h).1, hpred⟩

/-- Theorem 5 (Exhaustive Switch Safety): Checked `switch` expressions never fail pattern matching or get stuck. -/
theorem soundness_switch_exhaustive {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {scrut : Expr} {cases : List (String × String × Expr)} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ (.switch scrut cases) = some τ) :
    ∃ v f0,
      ValHasType prog prog.schemas v τ ∧
      ∀ fuel ≥ f0, ∀ ffi w h, evalFuel fuel prog ffi w h env (.switch scrut cases) = .ok v h := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, hv, hev⟩
  exact ⟨v, f0, hv, fun fuel hf ffi w h => (hev fuel hf ffi w h).1⟩

/-- Function-level Core Soundness (`checked_func_sound`): Checked Core functions evaluate deterministically and safely. -/
theorem checked_func_sound {prog : Program} (hchk : checkProgram prog = true)
    {f : FuncDecl} (hlu : lookupFunc prog.funcs f.name = some f)
    (hcore : f.layer = .core)
    {vs : List Val} (hargs : ArgsHaveType prog prog.schemas vs f.params) :
    ∃ fnEnv v f0,
      bindParams f.params vs = some fnEnv ∧
      ValHasType prog prog.schemas v f.retTy ∧
      ∀ fuel ≥ f0, ∀ ffi w h, evalFuel fuel prog ffi w h fnEnv f.body = .ok v h := by
  have ⟨_, _, _, _, _, hCore, _⟩ := checkProgram_sound hchk
  have hvs := (argsHaveType_iff_valListHasTypes prog prog.schemas vs f.params).mp hargs
  exact hCore f.name f hlu hcore vs hvs

/-- Theorem 9 (Core / FFI Non-Interference): Arbitrary external `FfiImpl`, `ExtWorld`, and `Heap` cannot affect Core. -/
theorem soundness_core_ffi_noninterference {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some τ)
    (ffi1 ffi2 : FfiImpl) (w1 w2 : ExtWorld) (h1 h2 : Heap) :
    ∃ v f0,
      ValHasType prog prog.schemas v τ ∧
      ∀ fuel ≥ f0,
        evalFuel fuel prog ffi1 w1 h1 env e = .ok v h1 ∧
        evalFuel fuel prog ffi2 w2 h2 env e = .ok v h2 := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, hv, hev⟩
  exact ⟨v, f0, hv, fun fuel hf => ⟨(hev fuel hf ffi1 w1 h1).1, (hev fuel hf ffi2 w2 h2).1⟩⟩

/-- Function-level Shell Soundness: Checked Shell functions preserve Effect & Value typing under `FfiWellTyped`. -/
theorem checked_shell_func_sound {prog : Program} (hchk : checkProgram prog = true)
    {f : FuncDecl} (hlu : lookupFunc prog.funcs f.name = some f)
    (hshell : f.layer = .shell)
    {ffi : FfiImpl} (hffi : FfiWellTyped prog ffi)
    {vs : List Val} (hargs : ArgsHaveType prog prog.schemas vs f.params)
    (w : ExtWorld) (h : Heap) :
    ∃ fnEnv v h' f0,
      bindParams f.params vs = some fnEnv ∧
      ValHasType prog prog.schemas v f.retTy ∧
      ∀ fuel ≥ f0, evalFuel fuel prog ffi w h fnEnv f.body = .ok v h' := by
  have ⟨_, _, _, _, _, _, hShell⟩ := checkProgram_sound hchk
  have hvs := (argsHaveType_iff_valListHasTypes prog prog.schemas vs f.params).mp hargs
  exact hShell f.name f hlu hshell ffi hffi vs hvs w h

/-- Theorem 10 (Shell Effect & FFI Isolation Safety): Well-typed Shell effects yield typed `vEffOk` or `vEffFail`. -/
theorem soundness_shell_effect_safety {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {okTy errTy : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .shell prog Γ e = some (.effect okTy errTy))
    {ffi : FfiImpl} (hffi : FfiWellTyped prog ffi)
    (w : ExtWorld) (h : Heap) :
    ∃ v h' f0,
      ((∃ x, v = .vEffOk x ∧ ValHasType prog prog.schemas x okTy) ∨
       (∃ ev, v = .vEffFail ev ∧ ValHasType prog prog.schemas ev errTy)) ∧
      ∀ fuel ≥ f0, evalFuel fuel prog ffi w h env e = .ok v h' := by
  have ⟨hndS, hbtS, hndF, hPred, hFfiChk, hCore, hShell⟩ := checkProgram_sound hchk
  rcases checkExpr_shell_sound prog hndS hbtS hndF hPred hFfiChk e.size e (Nat.le_refl _)
    prog.funcs Γ (.effect okTy errTy) (funcSuffix_refl _) hCore hShell he ffi hffi env henv w h with
    ⟨v, h', f0, hv, hev⟩
  rw [valHasType_effect_iff] at hv
  exact ⟨v, h', f0, hv, hev⟩

/-- Theorem 11a (Effect Monad Left Identity): `Effect.bind(Effect.succeed(val), x => cont)` ≡ `cont[x := v]`. -/
theorem soundness_effect_monad_left_id {prog : Program} {ffi : FfiImpl} {w : ExtWorld}
    {h h1 h2 : Heap} {env : Env} {val cont : Expr} {errTy : Ty} {x : String}
    {v res : Val} {fuel : Nat}
    (hval : evalFuel fuel prog ffi w h env val = .ok v h1)
    (hcont : evalFuel fuel prog ffi w h1 ((x, v) :: env) cont = .ok res h2) :
    evalFuel (fuel + 2) prog ffi w h env (.effectBind (.effectSucceed val errTy) x cont) = .ok res h2 := by
  have hsuc : evalFuel (fuel + 1) prog ffi w h env (.effectSucceed val errTy) = .ok (.vEffOk v) h1 := by
    simp [evalFuel, hval]
  have hmcont : evalFuel (fuel + 1) prog ffi w h1 ((x, v) :: env) cont = .ok res h2 := by
    have hnot : evalFuel fuel prog ffi w h1 ((x, v) :: env) cont ≠ .outOfFuel := by
      rw [hcont]; intro hcon; cases hcon
    have hm := evalFuel_mono (Nat.le_succ fuel) hnot
    rwa [hcont] at hm
  have hstep : evalFuel (fuel + 2) prog ffi w h env (.effectBind (.effectSucceed val errTy) x cont) =
      match evalFuel (fuel + 1) prog ffi w h env (.effectSucceed val errTy) with
      | .ok (.vEffOk v) h1 => evalFuel (fuel + 1) prog ffi w h1 ((x, v) :: env) cont
      | .ok (.vEffFail eVal) h1 => .ok (.vEffFail eVal) h1
      | .ok _ _ => .stuck
      | .thrown msg h1 => .thrown msg h1
      | .stuck => .stuck
      | .outOfFuel => .outOfFuel := rfl
  rw [hstep, hsuc]
  exact hmcont

/-- Theorem 11b (Effect Monad Right Identity): `Effect.bind(eff, x => Effect.succeed(x))` ≡ `eff`. -/
theorem soundness_effect_monad_right_id {prog : Program} {ffi : FfiImpl} {w : ExtWorld}
    {h h1 : Heap} {env : Env} {eff : Expr} {errTy : Ty} {x : String}
    {v : Val} {fuel : Nat}
    (_heff : (evalFuel fuel prog ffi w h env eff = .ok (.vEffOk v) h1 ∨
              evalFuel fuel prog ffi w h env eff = .ok (.vEffFail v) h1)) :
    (evalFuel fuel prog ffi w h env eff = .ok (.vEffOk v) h1 →
      evalFuel (fuel + 2) prog ffi w h env (.effectBind eff x (.effectSucceed (.var x) errTy)) =
        .ok (.vEffOk v) h1) ∧
    (evalFuel fuel prog ffi w h env eff = .ok (.vEffFail v) h1 →
      evalFuel (fuel + 2) prog ffi w h env (.effectBind eff x (.effectSucceed (.var x) errTy)) =
        .ok (.vEffFail v) h1) := by
  constructor
  · intro hok
    have hnot : evalFuel fuel prog ffi w h env eff ≠ .outOfFuel := by
      rw [hok]; intro hcon; cases hcon
    have hm := evalFuel_mono (Nat.le_succ fuel) hnot
    rw [hok] at hm
    have hstep : evalFuel (fuel + 2) prog ffi w h env (.effectBind eff x (.effectSucceed (.var x) errTy)) =
        match evalFuel (fuel + 1) prog ffi w h env eff with
        | .ok (.vEffOk v) h1 => evalFuel (fuel + 1) prog ffi w h1 ((x, v) :: env) (.effectSucceed (.var x) errTy)
        | .ok (.vEffFail eVal) h1 => .ok (.vEffFail eVal) h1
        | .ok _ _ => .stuck
        | .thrown msg h1 => .thrown msg h1
        | .stuck => .stuck
        | .outOfFuel => .outOfFuel := rfl
    rw [hstep, hm]
    cases fuel with
    | zero => simp [evalFuel] at hok
    | succ k => simp [evalFuel, lookupAssoc_cons_eq]
  · intro hfail
    have hnot : evalFuel fuel prog ffi w h env eff ≠ .outOfFuel := by
      rw [hfail]; intro hcon; cases hcon
    have hm := evalFuel_mono (Nat.le_succ fuel) hnot
    rw [hfail] at hm
    have hstep : evalFuel (fuel + 2) prog ffi w h env (.effectBind eff x (.effectSucceed (.var x) errTy)) =
        match evalFuel (fuel + 1) prog ffi w h env eff with
        | .ok (.vEffOk v) h1 => evalFuel (fuel + 1) prog ffi w h1 ((x, v) :: env) (.effectSucceed (.var x) errTy)
        | .ok (.vEffFail eVal) h1 => .ok (.vEffFail eVal) h1
        | .ok _ _ => .stuck
        | .thrown msg h1 => .thrown msg h1
        | .stuck => .stuck
        | .outOfFuel => .outOfFuel := rfl
    rw [hstep, hm]

/-- Theorem 14 (Higher-Order Closure Termination): Every Core closure evaluates & terminates cleanly on all inputs. -/
theorem soundness_higher_order_termination {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {paramTys : List Ty} {retTy : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some (.fn false paramTys retTy)) :
    ∃ cEnv params body f0,
      (∀ fuel ≥ f0, ∀ ffi w h, evalFuel fuel prog ffi w h env e = .ok (.vClosure cEnv params body) h) ∧
      ∀ vs, ValListHasTypes prog prog.schemas vs paramTys →
        ∃ callEnv vret fcall,
          bindParams params vs = some callEnv ∧
          ValHasType prog prog.schemas vret retTy ∧
          ∀ fuel ≥ fcall, ∀ ffi w h, evalFuel fuel prog ffi w h (callEnv ++ cEnv) body = .ok vret h := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, hv, hev⟩
  rw [valHasType_fn_core_iff] at hv
  rcases hv with ⟨cEnv, params, body, rfl, hfn⟩
  exact ⟨cEnv, params, body, f0, fun fuel hf ffi w h => (hev fuel hf ffi w h).1, hfn⟩

/-- Theorem 15 (53-bit SafeInt Boundedness): Core `.safeInt` expressions always evaluate within `±(2^53 - 1)`. -/
theorem soundness_safe_int_53_bounds {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some .safeInt) :
    ∃ n f0,
      MIN_SAFE_INT ≤ n ∧ n ≤ MAX_SAFE_INT ∧
      ∀ fuel ≥ f0, ∀ ffi w h, evalFuel fuel prog ffi w h env e = .ok (.vSafeInt n) h := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, hv, hev⟩
  rw [valHasType_safeInt_iff] at hv
  rcases hv with ⟨n, rfl, hr⟩
  simp only [inSafeIntRange, decide_eq_true_eq] at hr
  exact ⟨n, f0, hr.1, hr.2, fun fuel hf ffi w h => (hev fuel hf ffi w h).1⟩

end SoundTs

