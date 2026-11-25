/-
  SoundTs.Soundness — Core & Layered Effect/FFI Soundness Proofs (Theorems 1–5 and 9–11)
  Zero `sorry` / Zero Custom Axioms

  Theorems 1–5: Pure Core Safety, Total Termination, Referential Transparency, Brand Refinement, Exhaustive Switch
  Theorem 9  (`soundness_core_ffi_noninterference`): Arbitrary FFI / World / Heap cannot influence Pure Core
  Theorem 10 (`soundness_shell_effect_safety`): Well-typed FFI preserves Shell safety, termination & Brand predicates
  Theorem 11 (`soundness_effect_monad_left_id`, `soundness_effect_monad_right_id`): Effect monad left/right identity laws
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
  | s :: rest => checkTy false rest s.baseTy = true ∧ SchemasBaseWellTyped rest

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
    checkTy false rest decl.baseTy = true ∧ SchemasBaseWellTyped rest := by
  induction ss with
  | nil => simp [lookupSchemaWithRest] at hlu
  | cons s tl ih =>
      simp [lookupSchemaWithRest] at hlu
      split at hlu
      · cases hlu
        exact hbt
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
            · cases hlu
              exact ⟨[], rfl⟩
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
        cases h
        exact ⟨[decl], rfl⟩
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

/-! ## Semantic Value Typing (`ValHasType`) -/

mutual
  /--
    Semantic type judgment for runtime values (including `Result`, `Effect`, and Brand predicates).
    Brand predicates are universally quantified across arbitrary `ffi`, `w`, `h`.
  -/
  def ValHasType (pFull : Program) (ss : List SchemaDecl) (v : Val) (τ : Ty) : Prop :=
    match τ with
    | .int => ∃ n, v = .vInt n
    | .str => ∃ s, v = .vStr s
    | .bool => ∃ b, v = .vBool b
    | .unit => v = .vUnit
    | .list elemTy =>
        ∃ xs, v = .vList xs ∧ ∀ x ∈ xs, ValHasType pFull ss x elemTy
    | .record fields =>
        ∃ vfs, v = .vRecord vfs ∧ ValFieldsHaveType pFull ss vfs fields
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

  def ValFieldsHaveType (pFull : Program) (ss : List SchemaDecl) :
      List (String × Val) → List (String × Ty) → Prop
    | [], [] => True
    | (k1, v1) :: vfs, (k2, t2) :: fs =>
        k1 = k2 ∧ ValHasType pFull ss v1 t2 ∧ ValFieldsHaveType pFull ss vfs fs
    | _, _ => False
  termination_by _ fs => (ss.length, 1 + Ty.fieldsSize fs)
  decreasing_by
    all_goals (apply Prod.Lex.right; simp [Ty.fieldsSize]; omega)
end

theorem valHasType_int_iff {pFull ss v} :
    ValHasType pFull ss v .int ↔ ∃ n, v = .vInt n := by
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

theorem valHasType_record_iff {pFull ss v fields} :
    ValHasType pFull ss v (.record fields) ↔
      ∃ vfs, v = .vRecord vfs ∧ ValFieldsHaveType pFull ss vfs fields := by
  simp [ValHasType]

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
          · rintro ⟨t, p, pty, heq, hlu', _⟩
            cases heq
            simp [hlu] at hlu'
      | some payloadTy =>
          constructor
          · intro h; exact ⟨tag, payload, payloadTy, rfl, hlu, h⟩
          · rintro ⟨t, p, pty, heq, hlu', hv⟩
            cases heq
            simp [hlu] at hlu'
            subst hlu'
            exact hv
  | vInt _ | vStr _ | vBool _ | vUnit | vList _ | vRecord _ | vOk _ | vErr _ | vEffOk _ | vEffFail _ | vBrand _ _ =>
      simp [ValHasType]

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
          · rintro ⟨rfl, hraw, hpred⟩
            exact ⟨decl, rest, raw, rfl, rfl, hraw, hpred⟩
          · rintro ⟨d, r, raw', hlu', heq, hraw, hpred⟩
            cases hlu'
            cases heq
            exact ⟨rfl, hraw, hpred⟩
      | vInt _ | vStr _ | vBool _ | vUnit | vList _ | vRecord _ | vAdt _ _ | vOk _ | vErr _ | vEffOk _ | vEffFail _ =>
          constructor
          · intro h; contradiction
          · rintro ⟨d, r, raw, hlu', heq, _⟩; cases heq

theorem valFieldsHaveType_lookup {pFull ss vfs fs k t}
    (hf : ValFieldsHaveType pFull ss vfs fs) (hlu : lookupAssoc fs k = some t) :
    ∃ v, lookupAssoc vfs k = some v ∧ ValHasType pFull ss v t := by
  induction vfs generalizing fs with
  | nil =>
      cases fs with
      | nil => simp [lookupAssoc] at hlu
      | cons => simp [ValFieldsHaveType] at hf
  | cons vhd vtl ih =>
      rcases vhd with ⟨k1, v1⟩
      cases fs with
      | nil => simp [ValFieldsHaveType] at hf
      | cons fhd ftl =>
          rcases fhd with ⟨k2, t2⟩
          simp only [ValFieldsHaveType] at hf
          rcases hf with ⟨hk, hv, hrest⟩
          subst hk
          by_cases heq : k1 = k
          · subst heq
            simp only [lookupAssoc_cons_eq] at hlu ⊢
            cases hlu
            exact ⟨v1, rfl, hv⟩
          · simp only [lookupAssoc_cons_ne _ _ heq] at hlu ⊢
            exact ih hrest hlu

mutual
  /-- Semantic value typing is invariant across valid schema suffixes for well-formed types. -/
  theorem valHasType_iff_full (pFull : Program) (hnd : noDupSchemas pFull.schemas = true)
      (ss : List SchemaDecl) (hsuf : SchemaSuffix ss pFull.schemas) :
      ∀ (v : Val) (τ : Ty), checkTy true ss τ = true →
        (ValHasType pFull ss v τ ↔ ValHasType pFull pFull.schemas v τ)
    | v, .int, _ => by simp [valHasType_int_iff]
    | v, .str, _ => by simp [valHasType_str_iff]
    | v, .bool, _ => by simp [valHasType_bool_iff]
    | v, .unit, _ => by simp [valHasType_unit_iff]
    | v, .list elemTy, hty => by
        simp only [checkTy] at hty
        simp only [valHasType_list_iff]
        constructor
        · rintro ⟨xs, rfl, hxs⟩
          exact ⟨xs, rfl, fun x hx => (valHasType_iff_full pFull hnd ss hsuf x elemTy hty).mp (hxs x hx)⟩
        · rintro ⟨xs, rfl, hxs⟩
          exact ⟨xs, rfl, fun x hx => (valHasType_iff_full pFull hnd ss hsuf x elemTy hty).mpr (hxs x hx)⟩
    | v, .record fields, hty => by
        simp only [checkTy, Bool.and_eq_true] at hty
        simp only [valHasType_record_iff]
        constructor
        · rintro ⟨vfs, rfl, hvfs⟩
          exact ⟨vfs, rfl, (valFieldsHaveType_iff_full pFull hnd ss hsuf vfs fields hty.2).mp hvfs⟩
        · rintro ⟨vfs, rfl, hvfs⟩
          exact ⟨vfs, rfl, (valFieldsHaveType_iff_full pFull hnd ss hsuf vfs fields hty.2).mpr hvfs⟩
    | v, .adt variants, hty => by
        simp only [checkTy, Bool.and_eq_true] at hty
        simp only [valHasType_adt_iff]
        constructor
        · rintro ⟨tag, payload, payloadTy, rfl, hlu, hp⟩
          have hmem := lookupAssoc_some_mem hlu
          have hpty := checkTyFields_mem hty.2 hmem
          exact ⟨tag, payload, payloadTy, rfl, hlu,
            (valHasType_iff_full pFull hnd ss hsuf payload payloadTy hpty).mp hp⟩
        · rintro ⟨tag, payload, payloadTy, rfl, hlu, hp⟩
          have hmem := lookupAssoc_some_mem hlu
          have hpty := checkTyFields_mem hty.2 hmem
          exact ⟨tag, payload, payloadTy, rfl, hlu,
            (valHasType_iff_full pFull hnd ss hsuf payload payloadTy hpty).mpr hp⟩
    | v, .result okTy errTy, hty => by
        simp only [checkTy, Bool.and_eq_true] at hty
        simp only [valHasType_result_iff]
        constructor
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (valHasType_iff_full pFull hnd ss hsuf x okTy hty.1).mp hx⟩
          · exact Or.inr ⟨e, rfl, (valHasType_iff_full pFull hnd ss hsuf e errTy hty.2).mp he⟩
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (valHasType_iff_full pFull hnd ss hsuf x okTy hty.1).mpr hx⟩
          · exact Or.inr ⟨e, rfl, (valHasType_iff_full pFull hnd ss hsuf e errTy hty.2).mpr he⟩
    | v, .effect okTy errTy, hty => by
        simp only [checkTy, Bool.and_eq_true] at hty
        simp only [valHasType_effect_iff]
        constructor
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (valHasType_iff_full pFull hnd ss hsuf x okTy hty.1.2).mp hx⟩
          · exact Or.inr ⟨e, rfl, (valHasType_iff_full pFull hnd ss hsuf e errTy hty.2).mp he⟩
        · rintro (⟨x, rfl, hx⟩ | ⟨e, rfl, he⟩)
          · exact Or.inl ⟨x, rfl, (valHasType_iff_full pFull hnd ss hsuf x okTy hty.1.2).mpr hx⟩
          · exact Or.inr ⟨e, rfl, (valHasType_iff_full pFull hnd ss hsuf e errTy hty.2).mpr he⟩
    | v, .brand name, hty => by
        simp only [checkTy, hasSchemaName] at hty
        cases hlu : lookupSchema ss name with
        | none => simp [hlu] at hty
        | some d =>
            rcases lookupSchemaWithRest_some_of_lookupSchema hlu with ⟨rest, hwr⟩
            have hfull := (lookupSchemaWithRest_of_suffix hnd hsuf hwr).1
            simp only [valHasType_brand_iff]
            constructor
            · rintro ⟨d', r', raw, hwr', rfl, hraw, hpred⟩
              rw [hwr] at hwr'
              cases hwr'
              exact ⟨d, rest, raw, hfull, rfl, hraw, hpred⟩
            · rintro ⟨d', r', raw, hfull', rfl, hraw, hpred⟩
              rw [hfull] at hfull'
              cases hfull'
              exact ⟨d, rest, raw, hwr, rfl, hraw, hpred⟩
  termination_by _ τ _ => τ.size
  decreasing_by
    all_goals
      first
      | (simp [Ty.size] <;> omega)
      | (have := Ty.size_mem_adt (lookupAssoc_some_mem ‹_›); omega)

  theorem valFieldsHaveType_iff_full (pFull : Program) (hnd : noDupSchemas pFull.schemas = true)
      (ss : List SchemaDecl) (hsuf : SchemaSuffix ss pFull.schemas) :
      ∀ (vfs : List (String × Val)) (fs : List (String × Ty)),
        checkTyFields true ss fs = true →
        (ValFieldsHaveType pFull ss vfs fs ↔ ValFieldsHaveType pFull pFull.schemas vfs fs)
    | [], [], _ => by simp [ValFieldsHaveType]
    | (k1, v1) :: vfs, (k2, t2) :: fs, hty => by
        simp only [checkTyFields, Bool.and_eq_true] at hty
        simp only [ValFieldsHaveType]
        constructor
        · rintro ⟨hk, hv, hrest⟩
          exact ⟨hk,
            (valHasType_iff_full pFull hnd ss hsuf v1 t2 hty.1).mp hv,
            (valFieldsHaveType_iff_full pFull hnd ss hsuf vfs fs hty.2).mp hrest⟩
        · rintro ⟨hk, hv, hrest⟩
          exact ⟨hk,
            (valHasType_iff_full pFull hnd ss hsuf v1 t2 hty.1).mpr hv,
            (valFieldsHaveType_iff_full pFull hnd ss hsuf vfs fs hty.2).mpr hrest⟩
    | [], _ :: _, _ | _ :: _, [], _ => by simp [ValFieldsHaveType]
  termination_by _ fs _ => Ty.fieldsSize fs
  decreasing_by
    all_goals (simp [Ty.fieldsSize] <;> omega)
end

/-! ## Environment Typing and Layer Invariants -/

def EnvHasType (pFull : Program) (ss : List SchemaDecl) (env : Env) (Γ : TyEnv) : Prop :=
  ∀ x τ, lookupAssoc Γ x = some τ → ∃ v, lookupAssoc env x = some v ∧ ValHasType pFull ss v τ

theorem envHasType_cons {pFull : Program} {ss : List SchemaDecl} {env : Env} {Γ : TyEnv}
    {x : String} {v : Val} {τ : Ty}
    (henv : EnvHasType pFull ss env Γ) (hv : ValHasType pFull ss v τ) :
    EnvHasType pFull ss ((x, v) :: env) ((x, τ) :: Γ) := by
  intro y σ hlu
  by_cases heq : x = y
  · subst heq
    simp only [lookupAssoc_cons_eq] at hlu ⊢
    cases hlu
    exact ⟨v, rfl, hv⟩
  · simp only [lookupAssoc_cons_ne _ _ heq] at hlu ⊢
    exact henv y σ hlu

def ArgsHaveType (pFull : Program) (ss : List SchemaDecl) :
    List Val → List (String × Ty) → Prop
  | [], [] => True
  | v :: vs, (_, τ) :: ps => ValHasType pFull ss v τ ∧ ArgsHaveType pFull ss vs ps
  | _, _ => False

theorem bindParams_of_argsHaveType {pFull : Program} {ss : List SchemaDecl}
    {vs : List Val} {ps : List (String × Ty)}
    (ha : ArgsHaveType pFull ss vs ps) :
    ∃ fnEnv, bindParams ps vs = some fnEnv ∧ EnvHasType pFull ss fnEnv ps := by
  induction vs generalizing ps with
  | nil =>
      cases ps with
      | nil =>
          refine ⟨[], rfl, ?_⟩
          intro x τ hlu
          simp [lookupAssoc] at hlu
      | cons => cases ha
  | cons v vs ih =>
      cases ps with
      | nil => cases ha
      | cons hd ps' =>
          rcases hd with ⟨x, τ⟩
          simp only [ArgsHaveType] at ha
          rcases ih ha.2 with ⟨fnEnv, hbind, henv⟩
          refine ⟨(x, v) :: fnEnv, ?_, envHasType_cons henv ha.1⟩
          simp [bindParams, hbind]

def SchemasSound (ss : List SchemaDecl) (pFull : Program) : Prop :=
  ∀ name decl rest raw,
    lookupSchemaWithRest ss name = some (decl, rest) →
    ValHasType pFull rest raw decl.baseTy →
    ∃ b f0, ∀ f ≥ f0, ∀ ffi w h,
      evalFuel f pFull ffi w h [(decl.param, raw)] decl.pred = .ok (.vBool b) h

/-- Pure Core function soundness: holds for ANY `ffi`, `w`, `h` with invariant heap! -/
def FuncsCoreSound (fs : List FuncDecl) (pFull : Program) : Prop :=
  ∀ name decl vs fnEnv,
    lookupFunc fs name = some decl →
    decl.layer = .core →
    ArgsHaveType pFull pFull.schemas vs decl.params →
    bindParams decl.params vs = some fnEnv →
    ∃ v f0, ValHasType pFull pFull.schemas v decl.retTy ∧
      ∀ f ≥ f0, ∀ ffi w h, evalFuel f pFull ffi w h fnEnv decl.body = .ok v h

/-- Well-typed external FFI boundary assumption (only required by Shell execution). -/
def FfiWellTyped (pFull : Program) (ffi : FfiImpl) : Prop :=
  ∀ name decl vs w h,
    lookupFfi pFull.ffis name = some decl →
    ArgsHaveType pFull pFull.schemas vs decl.params →
    ∃ v h',
      ValHasType pFull pFull.schemas v (.effect decl.okTy decl.errTy) ∧
      ffi name w h vs = .ok v h'

/-- Shell function soundness (covers both `.core` and `.shell` functions under a valid `FfiImpl`). -/
def FuncsShellSound (fs : List FuncDecl) (pFull : Program) (ffi : FfiImpl) : Prop :=
  ∀ name decl vs fnEnv w h,
    lookupFunc fs name = some decl →
    ArgsHaveType pFull pFull.schemas vs decl.params →
    bindParams decl.params vs = some fnEnv →
    ∃ v h' f0, ValHasType pFull pFull.schemas v decl.retTy ∧
      ∀ f ≥ f0, evalFuel f pFull ffi w h fnEnv decl.body = .ok v h'

/-! ## Helper lemmas for expression checking & fuel monotonicity -/

theorem checkSwitchCases_mem {layer : Layer} {prog : Program} {Γ : TyEnv} {variants : List (String × Ty)}
    {resTy : Ty} {cs : List (String × String × Expr)}
    (h : checkSwitchCases layer prog Γ variants resTy cs = true)
    {tag binder : String} {body : Expr} (hmem : (tag, binder, body) ∈ cs) :
    ∃ payloadTy,
      lookupAssoc variants tag = some payloadTy ∧
      checkExpr layer prog ((binder, payloadTy) :: Γ) body = some resTy := by
  induction cs with
  | nil => simp at hmem
  | cons c tl ih =>
      rcases c with ⟨t', b', e'⟩
      simp only [checkSwitchCases] at h
      cases hlu : lookupAssoc variants t' with
      | none => simp [hlu] at h
      | some pty =>
          simp only [hlu, Bool.and_eq_true, beq_iff_eq] at h
          rw [List.mem_cons] at hmem
          rcases hmem with heq | htl
          · cases heq
            exact ⟨pty, hlu, h.1⟩
          · exact ih h.2 htl

theorem evalExprList_mono_ok {prog : Program} {ffi : FfiImpl} {w : ExtWorld} {h h' : Heap} {env : Env}
    {es : List Expr} {vs : List Val} {f1 f2 : Nat}
    (hle : f1 ≤ f2)
    (heval : evalExprList (evalFuel f1 prog ffi w) h env es = .done vs h') :
    evalExprList (evalFuel f2 prog ffi w) h env es = .done vs h' := by
  have hnot : evalExprList (evalFuel f1 prog ffi w) h env es ≠ .abort .outOfFuel := by
    simp [heval]
  have heq := evalExprList_mono (fun h0 env0 e0 h0not => evalFuel_mono hle h0not) h env es hnot
  simpa [heval] using heq

theorem evalRecordFields_mono_ok {prog : Program} {ffi : FfiImpl} {w : ExtWorld} {h h' : Heap} {env : Env}
    {fs : List (String × Expr)} {vfs : List (String × Val)} {f1 f2 : Nat}
    (hle : f1 ≤ f2)
    (heval : evalRecordFields (evalFuel f1 prog ffi w) h env fs = .done vfs h') :
    evalRecordFields (evalFuel f2 prog ffi w) h env fs = .done vfs h' := by
  have hnot : evalRecordFields (evalFuel f1 prog ffi w) h env fs ≠ .abort .outOfFuel := by
    simp [heval]
  have heq := evalRecordFields_mono (fun h0 env0 e0 h0not => evalFuel_mono hle h0not) h env fs hnot
  simpa [heval] using heq

theorem evalMapList_mono_ok {prog : Program} {ffi : FfiImpl} {w : ExtWorld} {h h' : Heap} {env : Env}
    {elemVar : String} {body : Expr} {xs ys : List Val} {f1 f2 : Nat}
    (hle : f1 ≤ f2)
    (heval : evalMapList (evalFuel f1 prog ffi w) elemVar body h env xs = .done ys h') :
    evalMapList (evalFuel f2 prog ffi w) elemVar body h env xs = .done ys h' := by
  have hnot : evalMapList (evalFuel f1 prog ffi w) elemVar body h env xs ≠ .abort .outOfFuel := by
    simp [heval]
  have heq := evalMapList_mono (fun h0 env0 e0 h0not => evalFuel_mono hle h0not) elemVar body h env xs hnot
  simpa [heval] using heq

theorem evalFilterList_mono_ok {prog : Program} {ffi : FfiImpl} {w : ExtWorld} {h h' : Heap} {env : Env}
    {elemVar : String} {pred : Expr} {xs ys : List Val} {f1 f2 : Nat}
    (hle : f1 ≤ f2)
    (heval : evalFilterList (evalFuel f1 prog ffi w) elemVar pred h env xs = .done ys h') :
    evalFilterList (evalFuel f2 prog ffi w) elemVar pred h env xs = .done ys h' := by
  have hnot : evalFilterList (evalFuel f1 prog ffi w) elemVar pred h env xs ≠ .abort .outOfFuel := by
    simp [heval]
  have heq := evalFilterList_mono (fun h0 env0 e0 h0not => evalFuel_mono hle h0not) elemVar pred h env xs hnot
  simpa [heval] using heq

theorem evalReduceList_mono_ok {prog : Program} {ffi : FfiImpl} {w : ExtWorld} {h h' : Heap} {env : Env}
    {accVar elemVar : String} {body : Expr} {acc res : Val} {xs : List Val} {f1 f2 : Nat}
    (hle : f1 ≤ f2)
    (heval : evalReduceList (evalFuel f1 prog ffi w) accVar elemVar body h env acc xs = .done res h') :
    evalReduceList (evalFuel f2 prog ffi w) accVar elemVar body h env acc xs = .done res h' := by
  have hnot : evalReduceList (evalFuel f1 prog ffi w) accVar elemVar body h env acc xs ≠ .abort .outOfFuel := by
    simp [heval]
  have heq := evalReduceList_mono (fun h0 env0 e0 h0not => evalFuel_mono hle h0not) accVar elemVar body h env acc xs hnot
  simpa [heval] using heq

/-! ## Master Pure Core Soundness Theorem (`checkExpr_core_sound`) -/

/--
  Master soundness theorem for `Layer.core`:
  Completely independent of `FfiDecl`s, arbitrary `ffi : FfiImpl`, `w : ExtWorld`, and `h : Heap`.
-/
theorem checkExpr_core_sound
    (pFull : Program)
    (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas)
    (hsufS : SchemaSuffix ss pFull.schemas)
    (hss : SchemasSound ss pFull)
    (hfs : FuncsCoreSound fs pFull)
    (hfuncsOk : fs = [] ∨ (noDupFuncs pFull.funcs = true ∧ FuncSuffix fs pFull.funcs ∧ ss = pFull.schemas))
    (ffisIgnored : List FfiDecl)
    (Γ : TyEnv) (env : Env) (e : Expr) (τ : Ty)
    (henv : EnvHasType pFull ss env Γ)
    (hchk : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ e = some τ) :
    ∃ v f0,
      ValHasType pFull ss v τ ∧
      ∀ f ≥ f0, ∀ ffi w h, evalFuel f pFull ffi w h env e = .ok v h := by
  suffices hmain : ∀ (sz : Nat) (e : Expr) (Γ : TyEnv) (env : Env) (τ : Ty),
      e.size ≤ sz →
      EnvHasType pFull ss env Γ →
      checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ e = some τ →
      ∃ v f0,
        ValHasType pFull ss v τ ∧
        ∀ f ≥ f0, ∀ ffi w h, evalFuel f pFull ffi w h env e = .ok v h from
    hmain e.size e Γ env τ (Nat.le_refl _) henv hchk
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih_sz =>
  intro e Γ env τ hle henv hchk
  have ih : ∀ (e' : Expr) (Γ' : TyEnv) (env' : Env) (τ' : Ty),
      e'.size < e.size →
      EnvHasType pFull ss env' Γ' →
      checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ' e' = some τ' →
      ∃ v' f0',
        ValHasType pFull ss v' τ' ∧
        ∀ f ≥ f0', ∀ ffi w h, evalFuel f pFull ffi w h env' e' = .ok v' h :=
    fun e' Γ' env' τ' hlt hEnv' hChk' =>
      ih_sz e'.size (Nat.lt_of_lt_of_le hlt hle) e' Γ' env' τ' (Nat.le_refl _) hEnv' hChk'
  cases e with
  | effectSucceed _ _ | effectFail _ _ | effectBind _ _ _ | effectCatch _ _ _ | ffiCall _ _
  | throwExpr _ | whileLoop _ _ | mutateHeap _ _ | readHeap _ | impureGlobal _
  | unsafeCast _ _ | forgeBrand _ _ | switchWithDefault _ _ _ =>
      simp [checkExpr] at hchk
  | intLit n =>
      simp only [checkExpr] at hchk; cases hchk
      refine ⟨.vInt n, 1, (valHasType_int_iff).mpr ⟨n, rfl⟩, ?_⟩
      intro f hf ffi w h; cases f with | zero => omega | succ k => rfl
  | strLit s =>
      simp only [checkExpr] at hchk; cases hchk
      refine ⟨.vStr s, 1, (valHasType_str_iff).mpr ⟨s, rfl⟩, ?_⟩
      intro f hf ffi w h; cases f with | zero => omega | succ k => rfl
  | boolLit b =>
      simp only [checkExpr] at hchk; cases hchk
      refine ⟨.vBool b, 1, (valHasType_bool_iff).mpr ⟨b, rfl⟩, ?_⟩
      intro f hf ffi w h; cases f with | zero => omega | succ k => rfl
  | unitLit =>
      simp only [checkExpr] at hchk; cases hchk
      refine ⟨.vUnit, 1, (valHasType_unit_iff).mpr rfl, ?_⟩
      intro f hf ffi w h; cases f with | zero => omega | succ k => rfl
  | var x =>
      simp only [checkExpr] at hchk
      rcases henv x τ hchk with ⟨v, hlu, hv⟩
      refine ⟨v, 1, hv, ?_⟩
      intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hlu]
  | letConst x annTy rhs body =>
      simp only [checkExpr, allowEffectOfLayer] at hchk
      split at hchk
      · cases hrhs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ rhs with
        | none => simp [hrhs] at hchk
        | some rhsTy =>
            simp only [hrhs] at hchk
            split at hchk
            · rename_i heq
              simp only [beq_iff_eq] at heq
              subst rhsTy
              rcases ih rhs Γ env annTy (by simp [Expr.size]; try omega) henv hrhs with ⟨v1, f1, hv1, he1⟩
              have henv2 : EnvHasType pFull ss ((x, v1) :: env) ((x, annTy) :: Γ) :=
                envHasType_cons henv hv1
              rcases ih body ((x, annTy) :: Γ) ((x, v1) :: env) τ (by simp [Expr.size]; try omega) henv2 hchk with
                ⟨v2, f2, hv2, he2⟩
              refine ⟨v2, max f1 f2 + 1, hv2, ?_⟩
              intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
            · simp at hchk
      · simp at hchk
  | unOp op arg =>
      simp only [checkExpr] at hchk
      cases harg : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ arg with
      | none => simp [harg] at hchk
      | some argTy =>
          simp only [harg] at hchk
          rcases ih arg Γ env argTy (by simp [Expr.size]; try omega) henv harg with ⟨v1, f1, hv1, he1⟩
          cases op <;> cases argTy <;> simp [checkUnOp] at hchk <;> subst hchk
          · rcases (valHasType_int_iff).mp hv1 with ⟨n, rfl⟩
            refine ⟨.vInt (-n), f1 + 1, (valHasType_int_iff).mpr ⟨-n, rfl⟩, ?_⟩
            intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalUnOp, he1 k (by omega) ffi w h]
          · rcases (valHasType_bool_iff).mp hv1 with ⟨b, rfl⟩
            refine ⟨.vBool (!b), f1 + 1, (valHasType_bool_iff).mpr ⟨!b, rfl⟩, ?_⟩
            intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalUnOp, he1 k (by omega) ffi w h]
          · rcases (valHasType_str_iff).mp hv1 with ⟨s, rfl⟩
            refine ⟨.vInt (Int.ofNat s.length), f1 + 1, (valHasType_int_iff).mpr ⟨_, rfl⟩, ?_⟩
            intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalUnOp, he1 k (by omega) ffi w h]
  | binOp op lhs rhs =>
      simp only [checkExpr] at hchk
      cases hl : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ lhs with
      | none => simp [hl] at hchk
      | some lTy =>
          cases hr : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ rhs with
          | none => simp [hl, hr] at hchk
          | some rTy =>
              simp only [hl, hr] at hchk
              rcases ih lhs Γ env lTy (by simp [Expr.size]; omega) henv hl with ⟨v1, f1, hv1, he1⟩
              rcases ih rhs Γ env rTy (by simp [Expr.size]; omega) henv hr with ⟨v2, f2, hv2, he2⟩
              cases op <;> cases lTy <;> cases rTy <;> simp [checkBinOp] at hchk <;> subst hchk
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vInt (a + b), max f1 f2 + 1, (valHasType_int_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vInt (a - b), max f1 f2 + 1, (valHasType_int_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vInt (a * b), max f1 f2 + 1, (valHasType_int_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_str_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_str_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vStr (a ++ b), max f1 f2 + 1, (valHasType_str_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a == b), max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_str_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_str_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a == b), max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_bool_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_bool_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a == b), max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (decide (a < b)), max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_bool_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_bool_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a && b), max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_bool_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_bool_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a || b), max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                by_cases hbz : b = 0
                · refine ⟨.vErr (.vStr "division_by_zero"), max f1 f2 + 1, ?_, ?_⟩
                  · exact (valHasType_result_iff).mpr (Or.inr ⟨_, rfl, (valHasType_str_iff).mpr ⟨_, rfl⟩⟩)
                  · intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, hbz, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
                · refine ⟨.vOk (.vInt (a / b)), max f1 f2 + 1, ?_, ?_⟩
                  · exact (valHasType_result_iff).mpr (Or.inl ⟨_, rfl, (valHasType_int_iff).mpr ⟨_, rfl⟩⟩)
                  · intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, hbz, he1 k (by omega) ffi w h, he2 k (by omega) ffi w h]
  | ifElse cond thenBr elseBr =>
      simp only [checkExpr] at hchk
      cases hc : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ cond with
      | none => simp [hc] at hchk
      | some cTy =>
          cases cTy with
          | bool =>
              simp only [hc] at hchk
              cases ht : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ thenBr with
              | none => simp [ht] at hchk
              | some t1 =>
                  cases he : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ elseBr with
                  | none => simp [ht, he] at hchk
                  | some t2 =>
                      simp only [ht, he] at hchk
                      split at hchk
                      · rename_i heq
                        simp only [beq_iff_eq] at heq
                        subst t2
                        cases hchk
                        rcases ih cond Γ env .bool (by simp [Expr.size]; try omega) henv hc with ⟨vc, fc, hvc, hec⟩
                        rcases (valHasType_bool_iff).mp hvc with ⟨b, rfl⟩
                        cases b with
                        | true =>
                            rcases ih thenBr Γ env τ (by simp [Expr.size]; try omega) henv ht with ⟨vt, ft, hvt, het⟩
                            refine ⟨vt, max fc ft + 1, hvt, ?_⟩
                            intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hec k (by omega) ffi w h, het k (by omega) ffi w h]
                        | false =>
                            rcases ih elseBr Γ env τ (by simp [Expr.size]; try omega) henv he with ⟨ve, fe, hve, hee⟩
                            refine ⟨ve, max fc fe + 1, hve, ?_⟩
                            intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hec k (by omega) ffi w h, hee k (by omega) ffi w h]
                      · simp at hchk
          | int | str | unit | list _ | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [hc] at hchk
  | recordLit fields =>
      simp only [checkExpr] at hchk
      split at hchk
      · cases hrf : checkRecordFields .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ fields with
        | none => simp [hrf] at hchk
        | some ftys =>
            simp only [hrf] at hchk
            cases hchk
            have hfields : ∀ (rfields : List (String × Expr)) (rftys : List (String × Ty)),
                (∀ k e', (k, e') ∈ rfields → e'.size < (Expr.recordLit fields).size) →
                checkRecordFields .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ rfields = some rftys →
                ∃ vfs f0,
                  ValFieldsHaveType pFull ss vfs rftys ∧
                  ∀ f ≥ f0, ∀ ffi w h, evalRecordFields (evalFuel f pFull ffi w) h env rfields = .done vfs h := by
              intro rfields
              induction rfields with
              | nil =>
                  intro rftys _ hrchk
                  simp [checkRecordFields] at hrchk; subst hrchk
                  refine ⟨[], 0, by simp [ValFieldsHaveType], fun _ _ _ _ _ => rfl⟩
              | cons hd tl ih_r =>
                  intro rftys hsz hrchk
                  rcases hd with ⟨k, e'⟩
                  simp only [checkRecordFields] at hrchk
                  cases he' : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ e' with
                  | none => simp [he'] at hrchk
                  | some t' =>
                      cases htl : checkRecordFields .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ tl with
                      | none => simp [he', htl] at hrchk
                      | some ts' =>
                          simp only [he', htl] at hrchk
                          cases hrchk
                          have hlt : e'.size < (Expr.recordLit fields).size := hsz k e' (List.Mem.head _)
                          rcases ih e' Γ env t' hlt henv he' with ⟨v1, f1, hv1, hev1⟩
                          rcases ih_r ts' (fun k0 e0 hmem => hsz k0 e0 (List.Mem.tail _ hmem)) htl with
                            ⟨vfs, f2, hvfs, hevfs⟩
                          refine ⟨(k, v1) :: vfs, max f1 f2, ?_, ?_⟩
                          · simp only [ValFieldsHaveType]; exact ⟨trivial, hv1, hvfs⟩
                          · intro f hf ffi w h; simp [evalRecordFields, hev1 f (by omega) ffi w h, hevfs f (by omega) ffi w h]
            rcases hfields fields ftys
                (fun _ e' hmem => by have := Expr.fieldsSize_mem hmem; simp [Expr.size]; omega)
                hrf with ⟨vfs, f0, hvfs, hevfs⟩
            refine ⟨.vRecord vfs, f0 + 1, (valHasType_record_iff).mpr ⟨vfs, rfl, hvfs⟩, ?_⟩
            intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hevfs k (by omega) ffi w h]
      · simp at hchk
  | fieldGet target field =>
      simp only [checkExpr] at hchk
      cases ht : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ target with
      | none => simp [ht] at hchk
      | some targTy =>
          cases targTy with
          | record ftys =>
              simp only [ht] at hchk
              rcases ih target Γ env (.record ftys) (by simp [Expr.size]; try omega) henv ht with ⟨vt, f1, hvt, het⟩
              rcases (valHasType_record_iff).mp hvt with ⟨vfs, rfl, hvfs⟩
              rcases valFieldsHaveType_lookup hvfs hchk with ⟨vf, hlu, hvf⟩
              refine ⟨vf, f1 + 1, hvf, ?_⟩
              intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, het k (by omega) ffi w h, hlu]
          | int | str | bool | unit | list _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [ht] at hchk
  | adtCtor tag payload adtTy =>
      cases adtTy with
      | adt variants =>
          simp only [checkExpr, allowEffectOfLayer] at hchk
          split at hchk
          · cases hlu : lookupAssoc variants tag with
            | none => simp [hlu] at hchk
            | some payloadTy =>
                cases hp : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ payload with
                | none => simp [hlu, hp] at hchk
                | some actualTy =>
                    simp only [hlu, hp] at hchk
                    split at hchk
                    · rename_i heq
                      simp only [beq_iff_eq] at heq
                      subst payloadTy; cases hchk
                      rcases ih payload Γ env actualTy (by simp [Expr.size]; try omega) henv hp with ⟨vp, f1, hvp, hep⟩
                      refine ⟨.vAdt tag vp, f1 + 1, (valHasType_adt_iff).mpr ⟨tag, vp, actualTy, rfl, hlu, hvp⟩, ?_⟩
                      intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hep k (by omega) ffi w h]
                    · simp at hchk
          · simp at hchk
      | int | str | bool | unit | list _ | record _ | result _ _ | effect _ _ | brand _ =>
          simp [checkExpr, allowEffectOfLayer] at hchk
  | switch scrut cases =>
      simp only [checkExpr] at hchk
      cases hs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ scrut with
      | none => simp [hs] at hchk
      | some scrutTy =>
          cases scrutTy with
          | adt variants =>
              simp only [hs] at hchk
              cases cases with
              | nil => simp [checkSwitchBody] at hchk
              | cons c0 rest =>
                  rcases c0 with ⟨t0, b0, e0⟩
                  simp only [checkSwitchBody] at hchk
                  split at hchk
                  · rename_i hcond
                    simp only [Bool.and_eq_true] at hcond
                    rcases hcond with ⟨⟨⟨_, hndV⟩, hndC⟩, hallC⟩
                    cases hlu0 : lookupAssoc variants t0 with
                    | none => simp [hlu0] at hchk
                    | some pty0 =>
                        cases he0 : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } ((b0, pty0) :: Γ) e0 with
                        | none => simp [hlu0, he0] at hchk
                        | some resTy =>
                            simp only [hlu0, he0] at hchk
                            split at hchk
                            · rename_i hcs
                              cases hchk
                              rcases ih scrut Γ env (.adt variants) (by simp [Expr.size]; omega) henv hs with
                                ⟨vs, f1, hvs, hes⟩
                              rcases (valHasType_adt_iff).mp hvs with ⟨tag, payload, payloadTy, rfl, hluV, hpay⟩
                              have hmemV := lookupAssoc_some_mem hluV
                              have hhasC : hasKey ((t0, b0, e0) :: rest) tag = true := by
                                rw [List.all_eq_true] at hallC
                                exact hallC (tag, payloadTy) hmemV
                              cases hluC : lookupAssoc ((t0, b0, e0) :: rest) tag with
                              | none => simp [hasKey, hluC] at hhasC
                              | some p =>
                                  rcases p with ⟨binder, body⟩
                                  have hmemC := lookupAssoc_some_mem hluC
                                  have hbodyChk : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } ((binder, payloadTy) :: Γ) body = some τ := by
                                    rw [List.mem_cons] at hmemC
                                    rcases hmemC with heq | hmemRest
                                    · cases heq; rw [hlu0] at hluV; cases hluV; exact he0
                                    · rcases checkSwitchCases_mem hcs hmemRest with ⟨pty, hluV', hbChk⟩
                                      rw [hluV] at hluV'; cases hluV'; exact hbChk
                                  have hsz : body.size < (Expr.switch scrut ((t0, b0, e0) :: rest)).size := by
                                    have := Expr.casesSize_mem hmemC; simp [Expr.size]; omega
                                  have henvB : EnvHasType pFull ss ((binder, payload) :: env) ((binder, payloadTy) :: Γ) :=
                                    envHasType_cons henv hpay
                                  rcases ih body ((binder, payloadTy) :: Γ) ((binder, payload) :: env) τ hsz henvB hbodyChk with
                                    ⟨vb, f2, hvb, heb⟩
                                  refine ⟨vb, max f1 f2 + 1, hvb, ?_⟩
                                  intro f hf ffi w h
                                  cases f with | zero => omega | succ k => simp [evalFuel, hes k (by omega) ffi w h, hluC, heb k (by omega) ffi w h]
                            · simp at hchk
                  · simp at hchk
          | int | str | bool | unit | list _ | record _ | result _ _ | effect _ _ | brand _ =>
              simp [hs] at hchk
  | ok val errTy =>
      simp only [checkExpr, allowEffectOfLayer] at hchk
      split at hchk
      · cases hv : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ val with
        | none => simp [hv] at hchk
        | some okTy =>
            simp only [hv] at hchk; cases hchk
            rcases ih val Γ env okTy (by simp [Expr.size]; try omega) henv hv with ⟨v1, f1, hv1, he1⟩
            refine ⟨.vOk v1, f1 + 1, (valHasType_result_iff).mpr (Or.inl ⟨v1, rfl, hv1⟩), ?_⟩
            intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, he1 k (by omega) ffi w h]
      · simp at hchk
  | err val okTy =>
      simp only [checkExpr, allowEffectOfLayer] at hchk
      split at hchk
      · cases hv : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ val with
        | none => simp [hv] at hchk
        | some errTy =>
            simp only [hv] at hchk; cases hchk
            rcases ih val Γ env errTy (by simp [Expr.size]; try omega) henv hv with ⟨v1, f1, hv1, he1⟩
            refine ⟨.vErr v1, f1 + 1, (valHasType_result_iff).mpr (Or.inr ⟨v1, rfl, hv1⟩), ?_⟩
            intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, he1 k (by omega) ffi w h]
      · simp at hchk
  | matchResult scrut okVar okBr errVar errBr =>
      simp only [checkExpr] at hchk
      cases hs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ scrut with
      | none => simp [hs] at hchk
      | some scrutTy =>
          cases scrutTy with
          | result okTy errTy =>
              simp only [hs] at hchk
              cases hok : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } ((okVar, okTy) :: Γ) okBr with
              | none => simp [hok] at hchk
              | some t1 =>
                  cases herr : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } ((errVar, errTy) :: Γ) errBr with
                  | none => simp [hok, herr] at hchk
                  | some t2 =>
                      simp only [hok, herr] at hchk
                      split at hchk
                      · rename_i heq
                        simp only [beq_iff_eq] at heq
                        cases heq; cases hchk
                        rcases ih scrut Γ env (.result okTy errTy) (by simp [Expr.size]; try omega) henv hs with ⟨vs, f1, hvs, hes⟩
                        rcases (valHasType_result_iff).mp hvs with ⟨x, rfl, hx⟩ | ⟨ev, rfl, hev⟩
                        · have henvO : EnvHasType pFull ss ((okVar, x) :: env) ((okVar, okTy) :: Γ) :=
                            envHasType_cons henv hx
                          rcases ih okBr ((okVar, okTy) :: Γ) ((okVar, x) :: env) τ (by simp [Expr.size]; try omega) henvO hok with ⟨v2, f2, hv2, he2⟩
                          refine ⟨v2, max f1 f2 + 1, hv2, ?_⟩
                          intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hes k (by omega) ffi w h, he2 k (by omega) ffi w h]
                        · have henvE : EnvHasType pFull ss ((errVar, ev) :: env) ((errVar, errTy) :: Γ) :=
                            envHasType_cons henv hev
                          rcases ih errBr ((errVar, errTy) :: Γ) ((errVar, ev) :: env) τ (by simp [Expr.size]; try omega) henvE herr with ⟨v2, f2, hv2, he2⟩
                          refine ⟨v2, max f1 f2 + 1, hv2, ?_⟩
                          intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hes k (by omega) ffi w h, he2 k (by omega) ffi w h]
                      · simp at hchk
          | int | str | bool | unit | list _ | record _ | adt _ | effect _ _ | brand _ =>
              simp [hs] at hchk
  | schemaDecode schemaName raw =>
      simp only [checkExpr] at hchk
      cases hls : lookupSchema ss schemaName with
      | none => simp [hls] at hchk
      | some decl =>
          cases hraw : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ raw with
          | none => simp [hls, hraw] at hchk
          | some rawTy =>
              simp only [hls, hraw] at hchk
              split at hchk
              · rename_i heq
                simp only [beq_iff_eq] at heq
                rw [heq] at hraw; cases hchk
                rcases ih raw Γ env decl.baseTy (by simp [Expr.size]; try omega) henv hraw with ⟨vraw, f1, hvraw, heraw⟩
                rcases lookupSchemaWithRest_some_of_lookupSchema hls with ⟨rest, hwr⟩
                have ⟨hfullWR, hsufDecl⟩ := lookupSchemaWithRest_of_suffix hndS hsufS hwr
                have hsufRest := schemaSuffix_tail hsufDecl
                have ⟨hbtDecl, _⟩ := lookupSchemaWithRest_baseWellTyped hbtS hfullWR
                have hbtDeclT := checkTy_core_to_shell rest decl.baseTy hbtDecl
                have hbtSsT := checkTy_of_schemaSuffix (lookupSchemaWithRest_suffix_rest hwr) hbtDeclT
                have hvraw_full : ValHasType pFull pFull.schemas vraw decl.baseTy :=
                  (valHasType_iff_full pFull hndS ss hsufS vraw decl.baseTy hbtSsT).mp hvraw
                have hvraw_rest : ValHasType pFull rest vraw decl.baseTy :=
                  (valHasType_iff_full pFull hndS rest hsufRest vraw decl.baseTy hbtDeclT).mpr hvraw_full
                rcases hss schemaName decl rest vraw hwr hvraw_rest with ⟨b, f2, hepred⟩
                have hfull : lookupSchema pFull.schemas schemaName = some decl :=
                  lookupSchema_of_lookupSchemaWithRest hfullWR
                cases b with
                | true =>
                    refine ⟨.vOk (.vBrand schemaName vraw), max f1 f2 + 1, ?_, ?_⟩
                    · exact (valHasType_result_iff).mpr (Or.inl ⟨.vBrand schemaName vraw, rfl,
                        (valHasType_brand_iff).mpr ⟨decl, rest, vraw, hwr, rfl, hvraw_rest, f2, hepred⟩⟩)
                    · intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, heraw k (by omega) ffi w h, hfull, hepred k (by omega) ffi w h]
                | false =>
                    refine ⟨.vErr (.vStr ("schema_failed:" ++ schemaName)), max f1 f2 + 1, ?_, ?_⟩
                    · exact (valHasType_result_iff).mpr (Or.inr ⟨_, rfl, (valHasType_str_iff).mpr ⟨_, rfl⟩⟩)
                    · intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, heraw k (by omega) ffi w h, hfull, hepred k (by omega) ffi w h]
              · simp at hchk
  | brandUnwrap target =>
      simp only [checkExpr] at hchk
      cases ht : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ target with
      | none => simp [ht] at hchk
      | some targTy =>
          cases targTy with
          | brand schemaName =>
              simp only [ht] at hchk
              cases hls : lookupSchema ss schemaName with
              | none => simp [hls] at hchk
              | some decl =>
                  simp only [hls] at hchk; cases hchk
                  rcases ih target Γ env (.brand schemaName) (by simp [Expr.size]; try omega) henv ht with ⟨vt, f1, hvt, het⟩
                  rcases (valHasType_brand_iff).mp hvt with ⟨decl', rest, raw, hwr', rfl, hraw_rest, _⟩
                  rcases lookupSchemaWithRest_some_of_lookupSchema hls with ⟨rest0, hwr0⟩
                  rw [hwr0] at hwr'; cases hwr'
                  have ⟨hfullWR, hsufDecl⟩ := lookupSchemaWithRest_of_suffix hndS hsufS hwr0
                  have hsufRest := schemaSuffix_tail hsufDecl
                  have ⟨hbtDecl, _⟩ := lookupSchemaWithRest_baseWellTyped hbtS hfullWR
                  have hbtDeclT := checkTy_core_to_shell rest decl.baseTy hbtDecl
                  have hbtSsT := checkTy_of_schemaSuffix (lookupSchemaWithRest_suffix_rest hwr0) hbtDeclT
                  have hraw_full := (valHasType_iff_full pFull hndS rest hsufRest raw decl.baseTy hbtDeclT).mp hraw_rest
                  have hraw_ss := (valHasType_iff_full pFull hndS ss hsufS raw decl.baseTy hbtSsT).mpr hraw_full
                  refine ⟨raw, f1 + 1, hraw_ss, ?_⟩
                  intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, het k (by omega) ffi w h]
          | int | str | bool | unit | list _ | record _ | adt _ | result _ _ | effect _ _ =>
              simp [ht] at hchk
  | listLit elemTy elems =>
      simp only [checkExpr, allowEffectOfLayer] at hchk
      split at hchk
      · split at hchk
        · rename_i hel; cases hchk
          have helem : ∀ es : List Expr,
              (∀ e' ∈ es, e'.size < (Expr.listLit elemTy elems).size) →
              checkListElems .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ elemTy es = true →
              ∃ vs f0, (∀ v ∈ vs, ValHasType pFull ss v elemTy) ∧
                ∀ f ≥ f0, ∀ ffi w h, evalExprList (evalFuel f pFull ffi w) h env es = .done vs h := by
            intro es
            induction es with
            | nil => intro _ _; exact ⟨[], 0, fun _ hm => by simp at hm, fun _ _ _ _ _ => rfl⟩
            | cons e' es' ih_l =>
                intro hsz hechk
                simp only [checkListElems, Bool.and_eq_true, beq_iff_eq] at hechk
                rcases ih e' Γ env elemTy (hsz e' (List.Mem.head _)) henv hechk.1 with ⟨v1, f1, hv1, hev1⟩
                rcases ih_l (fun e0 hm => hsz e0 (List.Mem.tail _ hm)) hechk.2 with ⟨vs, f2, hvs, hevs⟩
                refine ⟨v1 :: vs, max f1 f2, fun v hm => ?_, fun f hf ffi w h => ?_⟩
                · rw [List.mem_cons] at hm; rcases hm with rfl | htl; exact hv1; exact hvs v htl
                · simp [evalExprList, hev1 f (by omega) ffi w h, hevs f (by omega) ffi w h]
          rcases helem elems (fun e' hm => by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hel with ⟨vs, f0, hvs, hevs⟩
          refine ⟨.vList vs, f0 + 1, (valHasType_list_iff).mpr ⟨vs, rfl, hvs⟩, ?_⟩
          intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hevs k (by omega) ffi w h]
        · simp at hchk
      · simp at hchk
  | listMap xs elemVar body =>
      simp only [checkExpr] at hchk
      cases hxs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ xs with
      | none => simp [hxs] at hchk
      | some xsTy =>
          cases xsTy with
          | list elemTy =>
              simp only [hxs] at hchk
              cases hbody : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } ((elemVar, elemTy) :: Γ) body with
              | none => simp [hbody] at hchk
              | some outTy =>
                  simp only [hbody] at hchk; cases hchk
                  rcases ih xs Γ env (.list elemTy) (by simp [Expr.size]; omega) henv hxs with ⟨vx, f1, hvx, hex⟩
                  rcases (valHasType_list_iff).mp hvx with ⟨vs, rfl, hvs⟩
                  have hmap : ∀ items : List Val, (∀ x ∈ items, ValHasType pFull ss x elemTy) →
                      ∃ ys f0, (∀ y ∈ ys, ValHasType pFull ss y outTy) ∧
                        ∀ f ≥ f0, ∀ ffi w h, evalMapList (evalFuel f pFull ffi w) elemVar body h env items = .done ys h := by
                    intro items; induction items with
                    | nil => intro _; exact ⟨[], 0, fun _ hm => by simp at hm, fun _ _ _ _ _ => rfl⟩
                    | cons x xrest ih_m =>
                        intro hxall
                        have hx := hxall x (List.Mem.head _)
                        have henvX : EnvHasType pFull ss ((elemVar, x) :: env) ((elemVar, elemTy) :: Γ) := envHasType_cons henv hx
                        rcases ih body ((elemVar, elemTy) :: Γ) ((elemVar, x) :: env) outTy (by simp [Expr.size]; omega) henvX hbody with ⟨y, fy, hy, hey⟩
                        rcases ih_m (fun z hz => hxall z (List.Mem.tail _ hz)) with ⟨ys, fys, hys, heys⟩
                        refine ⟨y :: ys, max fy fys, fun z hz => ?_, fun f hf ffi w h => ?_⟩
                        · rw [List.mem_cons] at hz; rcases hz with rfl | htl; exact hy; exact hys z htl
                        · simp [evalMapList, hey f (by omega) ffi w h, heys f (by omega) ffi w h]
                  rcases hmap vs hvs with ⟨ys, f2, hys, heys⟩
                  refine ⟨.vList ys, max f1 f2 + 1, (valHasType_list_iff).mpr ⟨ys, rfl, hys⟩, ?_⟩
                  intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hex k (by omega) ffi w h, heys k (by omega) ffi w h]
          | int | str | bool | unit | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [hxs] at hchk
  | listFilter xs elemVar pred =>
      simp only [checkExpr] at hchk
      cases hxs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ xs with
      | none => simp [hxs] at hchk
      | some xsTy =>
          cases xsTy with
          | list elemTy =>
              simp only [hxs] at hchk
              cases hpred : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } ((elemVar, elemTy) :: Γ) pred with
              | none => simp [hpred] at hchk
              | some predTy =>
                  cases predTy with
                  | bool =>
                      simp only [hpred] at hchk; cases hchk
                      rcases ih xs Γ env (.list elemTy) (by simp [Expr.size]; omega) henv hxs with ⟨vx, f1, hvx, hex⟩
                      rcases (valHasType_list_iff).mp hvx with ⟨vs, rfl, hvs⟩
                      have hfilt : ∀ items : List Val, (∀ x ∈ items, ValHasType pFull ss x elemTy) →
                          ∃ ys f0, (∀ y ∈ ys, ValHasType pFull ss y elemTy) ∧
                            ∀ f ≥ f0, ∀ ffi w h, evalFilterList (evalFuel f pFull ffi w) elemVar pred h env items = .done ys h := by
                        intro items; induction items with
                        | nil => intro _; exact ⟨[], 0, fun _ hm => by simp at hm, fun _ _ _ _ _ => rfl⟩
                        | cons x xrest ih_f =>
                            intro hxall
                            have hx := hxall x (List.Mem.head _)
                            have henvX : EnvHasType pFull ss ((elemVar, x) :: env) ((elemVar, elemTy) :: Γ) := envHasType_cons henv hx
                            rcases ih pred ((elemVar, elemTy) :: Γ) ((elemVar, x) :: env) .bool (by simp [Expr.size]; omega) henvX hpred with ⟨vp, fp, hvp, hep⟩
                            rcases (valHasType_bool_iff).mp hvp with ⟨keep, rfl⟩
                            rcases ih_f (fun z hz => hxall z (List.Mem.tail _ hz)) with ⟨ys, fys, hys, heys⟩
                            refine ⟨if keep then x :: ys else ys, max fp fys, fun z hz => ?_, fun f hf ffi w h => ?_⟩
                            · cases keep
                              · simp at hz; exact hys z hz
                              · simp only [ite_true, List.mem_cons] at hz; rcases hz with rfl | htl; exact hx; exact hys z htl
                            · simp [evalFilterList, hep f (by omega) ffi w h, heys f (by omega) ffi w h]
                      rcases hfilt vs hvs with ⟨ys, f2, hys, heys⟩
                      refine ⟨.vList ys, max f1 f2 + 1, (valHasType_list_iff).mpr ⟨ys, rfl, hys⟩, ?_⟩
                      intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hex k (by omega) ffi w h, heys k (by omega) ffi w h]
                  | int | str | unit | list _ | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
                      simp [hpred] at hchk
          | int | str | bool | unit | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [hxs] at hchk
  | listReduce xs init accVar elemVar body =>
      simp only [checkExpr] at hchk
      cases hxs : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ xs with
      | none => simp [hxs] at hchk
      | some xsTy =>
          cases xsTy with
          | list elemTy =>
              cases hinit : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ init with
              | none => simp [hxs, hinit] at hchk
              | some accTy =>
                  simp only [hxs, hinit] at hchk
                  cases hbody : checkExpr .core { schemas := ss, ffis := ffisIgnored, funcs := fs } ((elemVar, elemTy) :: (accVar, accTy) :: Γ) body with
                  | none => simp [hbody] at hchk
                  | some nextTy =>
                      simp only [hbody] at hchk
                      split at hchk
                      · rename_i heq
                        simp only [beq_iff_eq] at heq; subst nextTy; cases hchk
                        rcases ih xs Γ env (.list elemTy) (by simp [Expr.size]; omega) henv hxs with ⟨vx, f1, hvx, hex⟩
                        rcases (valHasType_list_iff).mp hvx with ⟨vs, rfl, hvs⟩
                        rcases ih init Γ env τ (by simp [Expr.size]; omega) henv hinit with ⟨acc0, f2, hacc0, heinit⟩
                        have hred : ∀ (items : List Val) (acc : Val),
                            (∀ x ∈ items, ValHasType pFull ss x elemTy) → ValHasType pFull ss acc τ →
                            ∃ res f0, ValHasType pFull ss res τ ∧
                              ∀ f ≥ f0, ∀ ffi w h, evalReduceList (evalFuel f pFull ffi w) accVar elemVar body h env acc items = .done res h := by
                          intro items; induction items with
                          | nil => intro acc _ hacc; exact ⟨acc, 0, hacc, fun _ _ _ _ _ => rfl⟩
                          | cons x xrest ih_r =>
                              intro acc hxall hacc
                              have hx := hxall x (List.Mem.head _)
                              have henv2 : EnvHasType pFull ss ((elemVar, x) :: (accVar, acc) :: env) ((elemVar, elemTy) :: (accVar, τ) :: Γ) :=
                                envHasType_cons (envHasType_cons (x := accVar) henv hacc) hx
                              rcases ih body ((elemVar, elemTy) :: (accVar, τ) :: Γ) ((elemVar, x) :: (accVar, acc) :: env) τ (by simp [Expr.size]; omega) henv2 hbody with ⟨acc', f_step, hacc', hestep⟩
                              rcases ih_r acc' (fun z hz => hxall z (List.Mem.tail _ hz)) hacc' with ⟨res, f_tail, hres, hetail⟩
                              refine ⟨res, max f_step f_tail, hres, fun f hf ffi w h => ?_⟩
                              simp [evalReduceList, hestep f (by omega) ffi w h, hetail f (by omega) ffi w h]
                        rcases hred vs acc0 hvs hacc0 with ⟨res, f3, hres, hered⟩
                        refine ⟨res, max f1 (max f2 f3) + 1, hres, ?_⟩
                        intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hex k (by omega) ffi w h, heinit k (by omega) ffi w h, hered k (by omega) ffi w h]
                      · simp at hchk
          | int | str | bool | unit | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [hxs] at hchk
  | callFunc fnName args =>
      simp only [checkExpr] at hchk
      cases hlf : lookupFunc fs fnName with
      | none => simp [hlf] at hchk
      | some decl =>
          simp only [hlf] at hchk
          cases hly : decl.layer with
          | shell => simp [hly] at hchk
          | core =>
              simp only [hly, Bool.true_and] at hchk
              split at hchk
              · rename_i hargs
                have hdeclCore : decl.layer = .core := hly
                cases hchk
                have hfs_ne : fs ≠ [] := by
                  intro hemp; subst hemp; simp [lookupFunc, lookupFuncWithRest] at hlf
                rcases hfuncsOk with hemp | ⟨hndF, hsufF, hss_full⟩
                · exact absurd hemp hfs_ne
                · have hevalArgs : ∀ (aes : List Expr) (ps : List (String × Ty)),
                      (∀ e' ∈ aes, e'.size < (Expr.callFunc fnName args).size) →
                      checkArgList .core { schemas := ss, ffis := ffisIgnored, funcs := fs } Γ aes ps = true →
                      ∃ vs f0, ArgsHaveType pFull ss vs ps ∧
                        ∀ f ≥ f0, ∀ ffi w h, evalExprList (evalFuel f pFull ffi w) h env aes = .done vs h := by
                    intro aes; induction aes with
                    | nil =>
                        intro ps _ ha; cases ps with
                        | nil => exact ⟨[], 0, trivial, fun _ _ _ _ _ => rfl⟩
                        | cons => simp [checkArgList] at ha
                    | cons ae aes' ih_a =>
                        intro ps hsz ha; cases ps with
                        | nil => simp [checkArgList] at ha
                        | cons phead ps' =>
                            rcases phead with ⟨_, pTy⟩
                            simp only [checkArgList, Bool.and_eq_true, beq_iff_eq] at ha
                            rcases ih ae Γ env pTy (hsz ae (List.Mem.head _)) henv ha.1 with ⟨v1, f1, hv1, hev1⟩
                            rcases ih_a ps' (fun e0 hm => hsz e0 (List.Mem.tail _ hm)) ha.2 with ⟨vs', f2, hvs', hevs'⟩
                            refine ⟨v1 :: vs', max f1 f2, ⟨hv1, hvs'⟩, fun f hf ffi w h => ?_⟩
                            simp [evalExprList, hev1 f (by omega) ffi w h, hevs' f (by omega) ffi w h]
                  rcases hevalArgs args decl.params
                      (fun e' hm => by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hargs with ⟨vs, f1, hvs_ss, hevs⟩
                  have hvs_full : ArgsHaveType pFull pFull.schemas vs decl.params := by simpa [hss_full] using hvs_ss
                  rcases bindParams_of_argsHaveType hvs_full with ⟨fnEnv, hbind, _⟩
                  rcases hfs fnName decl vs fnEnv hlf hdeclCore hvs_full hbind with ⟨vret, f2, hvret_full, heret⟩
                  have hvret_ss : ValHasType pFull ss vret decl.retTy := by simpa [hss_full] using hvret_full
                  have hfullF : lookupFunc pFull.funcs fnName = some decl := lookupFunc_of_suffix hndF hsufF hlf
                  refine ⟨vret, max f1 f2 + 1, hvret_ss, ?_⟩
                  intro f hf ffi w h; cases f with | zero => omega | succ k => simp [evalFuel, hevs k (by omega) ffi w h, hfullF, hbind, heret k (by omega) ffi w h]
              · simp at hchk

/-! ## Master Shell / Effect / FFI Soundness Theorem (`checkExpr_shell_sound`) -/

/--
  Master soundness theorem for `Layer.shell`:
  Under any `FfiWellTyped prog ffi`, every expression checked in `.shell` (including `effectBind`,
  `effectCatch`, `ffiCall`, `schemaDecode`, `switch`, pure calls, and Effect calls) terminates cleanly
  with a semantically well-typed result (preserving Brand predicates across heap updates `h ↦ h'`).
-/
theorem checkExpr_shell_sound
    (pFull : Program)
    (ffi : FfiImpl) (hffi : FfiWellTyped pFull ffi)
    (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas)
    (hss : SchemasSound pFull.schemas pFull)
    (hndF : noDupFuncs pFull.funcs = true)
    (hsufF : FuncSuffix fs pFull.funcs)
    (hfs : FuncsShellSound fs pFull ffi)
    (Γ : TyEnv) (env : Env) (e : Expr) (τ : Ty)
    (henv : EnvHasType pFull pFull.schemas env Γ)
    (hchk : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ e = some τ) :
    ∀ w h, ∃ v h' f0,
      ValHasType pFull pFull.schemas v τ ∧
      ∀ f ≥ f0, evalFuel f pFull ffi w h env e = .ok v h' := by
  suffices hmain : ∀ (sz : Nat) (e : Expr) (Γ : TyEnv) (env : Env) (τ : Ty) (w : ExtWorld) (h : Heap),
      e.size ≤ sz →
      EnvHasType pFull pFull.schemas env Γ →
      checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ e = some τ →
      ∃ v h' f0,
        ValHasType pFull pFull.schemas v τ ∧
        ∀ f ≥ f0, evalFuel f pFull ffi w h env e = .ok v h' from
    fun w h => hmain e.size e Γ env τ w h (Nat.le_refl _) henv hchk
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih_sz =>
  intro e Γ env τ w h hle henv hchk
  have ih : ∀ (e' : Expr) (Γ' : TyEnv) (env' : Env) (τ' : Ty) (w' : ExtWorld) (h' : Heap),
      e'.size < e.size →
      EnvHasType pFull pFull.schemas env' Γ' →
      checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ' e' = some τ' →
      ∃ v' h'' f0',
        ValHasType pFull pFull.schemas v' τ' ∧
        ∀ f ≥ f0', evalFuel f pFull ffi w' h' env' e' = .ok v' h'' :=
    fun e' Γ' env' τ' w' h' hlt hEnv' hChk' =>
      ih_sz e'.size (Nat.lt_of_lt_of_le hlt hle) e' Γ' env' τ' w' h' (Nat.le_refl _) hEnv' hChk'
  cases e with
  | throwExpr _ | whileLoop _ _ | mutateHeap _ _ | readHeap _ | impureGlobal _
  | unsafeCast _ _ | forgeBrand _ _ | switchWithDefault _ _ _ =>
      simp [checkExpr] at hchk
  | intLit n =>
      simp only [checkExpr] at hchk; cases hchk
      refine ⟨.vInt n, h, 1, (valHasType_int_iff).mpr ⟨n, rfl⟩, ?_⟩
      intro f hf; cases f with | zero => omega | succ k => rfl
  | strLit s =>
      simp only [checkExpr] at hchk; cases hchk
      refine ⟨.vStr s, h, 1, (valHasType_str_iff).mpr ⟨s, rfl⟩, ?_⟩
      intro f hf; cases f with | zero => omega | succ k => rfl
  | boolLit b =>
      simp only [checkExpr] at hchk; cases hchk
      refine ⟨.vBool b, h, 1, (valHasType_bool_iff).mpr ⟨b, rfl⟩, ?_⟩
      intro f hf; cases f with | zero => omega | succ k => rfl
  | unitLit =>
      simp only [checkExpr] at hchk; cases hchk
      refine ⟨.vUnit, h, 1, (valHasType_unit_iff).mpr rfl, ?_⟩
      intro f hf; cases f with | zero => omega | succ k => rfl
  | var x =>
      simp only [checkExpr] at hchk
      rcases henv x τ hchk with ⟨v, hlu, hv⟩
      refine ⟨v, h, 1, hv, ?_⟩
      intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hlu]
  | letConst x annTy rhs body =>
      simp only [checkExpr, allowEffectOfLayer] at hchk
      split at hchk
      · cases hrhs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ rhs with
        | none => simp [hrhs] at hchk
        | some rhsTy =>
            simp only [hrhs] at hchk
            split at hchk
            · rename_i heq
              simp only [beq_iff_eq] at heq; subst rhsTy
              rcases ih rhs Γ env annTy w h (by simp [Expr.size]; try omega) henv hrhs with ⟨v1, h1, f1, hv1, he1⟩
              have henv2 : EnvHasType pFull pFull.schemas ((x, v1) :: env) ((x, annTy) :: Γ) :=
                envHasType_cons henv hv1
              rcases ih body ((x, annTy) :: Γ) ((x, v1) :: env) τ w h1 (by simp [Expr.size]; try omega) henv2 hchk with
                ⟨v2, h2, f2, hv2, he2⟩
              refine ⟨v2, h2, max f1 f2 + 1, hv2, ?_⟩
              intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, he1 k (by omega), he2 k (by omega)]
            · simp at hchk
      · simp at hchk
  | unOp op arg =>
      simp only [checkExpr] at hchk
      cases harg : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ arg with
      | none => simp [harg] at hchk
      | some argTy =>
          simp only [harg] at hchk
          rcases ih arg Γ env argTy w h (by simp [Expr.size]; try omega) henv harg with ⟨v1, h1, f1, hv1, he1⟩
          cases op <;> cases argTy <;> simp [checkUnOp] at hchk <;> subst hchk
          · rcases (valHasType_int_iff).mp hv1 with ⟨n, rfl⟩
            refine ⟨.vInt (-n), h1, f1 + 1, (valHasType_int_iff).mpr ⟨-n, rfl⟩, ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalUnOp, he1 k (by omega)]
          · rcases (valHasType_bool_iff).mp hv1 with ⟨b, rfl⟩
            refine ⟨.vBool (!b), h1, f1 + 1, (valHasType_bool_iff).mpr ⟨!b, rfl⟩, ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalUnOp, he1 k (by omega)]
          · rcases (valHasType_str_iff).mp hv1 with ⟨s, rfl⟩
            refine ⟨.vInt (Int.ofNat s.length), h1, f1 + 1, (valHasType_int_iff).mpr ⟨_, rfl⟩, ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalUnOp, he1 k (by omega)]
  | binOp op lhs rhs =>
      simp only [checkExpr] at hchk
      cases hl : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ lhs with
      | none => simp [hl] at hchk
      | some lTy =>
          cases hr : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ rhs with
          | none => simp [hl, hr] at hchk
          | some rTy =>
              simp only [hl, hr] at hchk
              rcases ih lhs Γ env lTy w h (by simp [Expr.size]; omega) henv hl with ⟨v1, h1, f1, hv1, he1⟩
              rcases ih rhs Γ env rTy w h1 (by simp [Expr.size]; omega) henv hr with ⟨v2, h2, f2, hv2, he2⟩
              cases op <;> cases lTy <;> cases rTy <;> simp [checkBinOp] at hchk <;> subst hchk
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vInt (a + b), h2, max f1 f2 + 1, (valHasType_int_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vInt (a - b), h2, max f1 f2 + 1, (valHasType_int_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vInt (a * b), h2, max f1 f2 + 1, (valHasType_int_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_str_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_str_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vStr (a ++ b), h2, max f1 f2 + 1, (valHasType_str_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a == b), h2, max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_str_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_str_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a == b), h2, max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_bool_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_bool_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a == b), h2, max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (decide (a < b)), h2, max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_bool_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_bool_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a && b), h2, max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_bool_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_bool_iff).mp hv2 with ⟨b, rfl⟩
                refine ⟨.vBool (a || b), h2, max f1 f2 + 1, (valHasType_bool_iff).mpr ⟨_, rfl⟩, ?_⟩
                intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, he1 k (by omega), he2 k (by omega)]
              · rcases (valHasType_int_iff).mp hv1 with ⟨a, rfl⟩
                rcases (valHasType_int_iff).mp hv2 with ⟨b, rfl⟩
                by_cases hbz : b = 0
                · refine ⟨.vErr (.vStr "division_by_zero"), h2, max f1 f2 + 1, ?_, ?_⟩
                  · exact (valHasType_result_iff).mpr (Or.inr ⟨_, rfl, (valHasType_str_iff).mpr ⟨_, rfl⟩⟩)
                  · intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, hbz, he1 k (by omega), he2 k (by omega)]
                · refine ⟨.vOk (.vInt (a / b)), h2, max f1 f2 + 1, ?_, ?_⟩
                  · exact (valHasType_result_iff).mpr (Or.inl ⟨_, rfl, (valHasType_int_iff).mpr ⟨_, rfl⟩⟩)
                  · intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, evalBinOp, hbz, he1 k (by omega), he2 k (by omega)]
  | ifElse cond thenBr elseBr =>
      simp only [checkExpr] at hchk
      cases hc : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ cond with
      | none => simp [hc] at hchk
      | some cTy =>
          cases cTy with
          | bool =>
              simp only [hc] at hchk
              cases ht : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ thenBr with
              | none => simp [ht] at hchk
              | some t1 =>
                  cases he : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ elseBr with
                  | none => simp [ht, he] at hchk
                  | some t2 =>
                      simp only [ht, he] at hchk
                      split at hchk
                      · rename_i heq
                        simp only [beq_iff_eq] at heq; subst t2; cases hchk
                        rcases ih cond Γ env .bool w h (by simp [Expr.size]; try omega) henv hc with ⟨vc, h1, fc, hvc, hec⟩
                        rcases (valHasType_bool_iff).mp hvc with ⟨b, rfl⟩
                        cases b with
                        | true =>
                            rcases ih thenBr Γ env τ w h1 (by simp [Expr.size]; try omega) henv ht with ⟨vt, h2, ft, hvt, het⟩
                            refine ⟨vt, h2, max fc ft + 1, hvt, ?_⟩
                            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hec k (by omega), het k (by omega)]
                        | false =>
                            rcases ih elseBr Γ env τ w h1 (by simp [Expr.size]; try omega) henv he with ⟨ve, h2, fe, hve, hee⟩
                            refine ⟨ve, h2, max fc fe + 1, hve, ?_⟩
                            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hec k (by omega), hee k (by omega)]
                      · simp at hchk
          | int | str | unit | list _ | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [hc] at hchk
  | recordLit fields =>
      simp only [checkExpr] at hchk
      split at hchk
      · cases hrf : checkRecordFields .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ fields with
        | none => simp [hrf] at hchk
        | some ftys =>
            simp only [hrf] at hchk; cases hchk
            have hfields : ∀ (rfields : List (String × Expr)) (rftys : List (String × Ty)) (hcur : Heap),
                (∀ k e', (k, e') ∈ rfields → e'.size < (Expr.recordLit fields).size) →
                checkRecordFields .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ rfields = some rftys →
                ∃ vfs h' f0,
                  ValFieldsHaveType pFull pFull.schemas vfs rftys ∧
                  ∀ f ≥ f0, evalRecordFields (evalFuel f pFull ffi w) hcur env rfields = .done vfs h' := by
              intro rfields; induction rfields with
              | nil =>
                  intro rftys hcur _ hrchk
                  simp [checkRecordFields] at hrchk; subst hrchk
                  exact ⟨[], hcur, 0, by simp [ValFieldsHaveType], fun _ _ => rfl⟩
              | cons hd tl ih_r =>
                  intro rftys hcur hsz hrchk
                  rcases hd with ⟨k, e'⟩
                  simp only [checkRecordFields] at hrchk
                  cases he' : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ e' with
                  | none => simp [he'] at hrchk
                  | some t' =>
                      cases htl : checkRecordFields .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ tl with
                      | none => simp [he', htl] at hrchk
                      | some ts' =>
                          simp only [he', htl] at hrchk; cases hrchk
                          rcases ih e' Γ env t' w hcur (hsz k e' (List.Mem.head _)) henv he' with ⟨v1, h1, f1, hv1, hev1⟩
                          rcases ih_r ts' h1 (fun k0 e0 hm => hsz k0 e0 (List.Mem.tail _ hm)) htl with ⟨vfs, h2, f2, hvfs, hevfs⟩
                          refine ⟨(k, v1) :: vfs, h2, max f1 f2, ?_, fun f hf => ?_⟩
                          · simp only [ValFieldsHaveType]; exact ⟨trivial, hv1, hvfs⟩
                          · simp [evalRecordFields, hev1 f (by omega), hevfs f (by omega)]
            rcases hfields fields ftys h (fun _ e' hm => by have := Expr.fieldsSize_mem hm; simp [Expr.size]; omega) hrf with
              ⟨vfs, h', f0, hvfs, hevfs⟩
            refine ⟨.vRecord vfs, h', f0 + 1, (valHasType_record_iff).mpr ⟨vfs, rfl, hvfs⟩, ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hevfs k (by omega)]
      · simp at hchk
  | fieldGet target field =>
      simp only [checkExpr] at hchk
      cases ht : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ target with
      | none => simp [ht] at hchk
      | some targTy =>
          cases targTy with
          | record ftys =>
              simp only [ht] at hchk
              rcases ih target Γ env (.record ftys) w h (by simp [Expr.size]; try omega) henv ht with ⟨vt, h1, f1, hvt, het⟩
              rcases (valHasType_record_iff).mp hvt with ⟨vfs, rfl, hvfs⟩
              rcases valFieldsHaveType_lookup hvfs hchk with ⟨vf, hlu, hvf⟩
              refine ⟨vf, h1, f1 + 1, hvf, ?_⟩
              intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, het k (by omega), hlu]
          | int | str | bool | unit | list _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [ht] at hchk
  | adtCtor tag payload adtTy =>
      cases adtTy with
      | adt variants =>
          simp only [checkExpr, allowEffectOfLayer] at hchk
          split at hchk
          · cases hlu : lookupAssoc variants tag with
            | none => simp [hlu] at hchk
            | some payloadTy =>
                cases hp : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ payload with
                | none => simp [hlu, hp] at hchk
                | some actualTy =>
                    simp only [hlu, hp] at hchk
                    split at hchk
                    · rename_i heq
                      simp only [beq_iff_eq] at heq; subst payloadTy; cases hchk
                      rcases ih payload Γ env actualTy w h (by simp [Expr.size]; try omega) henv hp with ⟨vp, h1, f1, hvp, hep⟩
                      refine ⟨.vAdt tag vp, h1, f1 + 1, (valHasType_adt_iff).mpr ⟨tag, vp, actualTy, rfl, hlu, hvp⟩, ?_⟩
                      intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hep k (by omega)]
                    · simp at hchk
          · simp at hchk
      | int | str | bool | unit | list _ | record _ | result _ _ | effect _ _ | brand _ =>
          simp [checkExpr, allowEffectOfLayer] at hchk
  | switch scrut cases =>
      simp only [checkExpr] at hchk
      cases hs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ scrut with
      | none => simp [hs] at hchk
      | some scrutTy =>
          cases scrutTy with
          | adt variants =>
              simp only [hs] at hchk
              cases cases with
              | nil => simp [checkSwitchBody] at hchk
              | cons c0 rest =>
                  rcases c0 with ⟨t0, b0, e0⟩
                  simp only [checkSwitchBody] at hchk
                  split at hchk
                  · rename_i hcond
                    simp only [Bool.and_eq_true] at hcond
                    rcases hcond with ⟨⟨⟨_, hndV⟩, hndC⟩, hallC⟩
                    cases hlu0 : lookupAssoc variants t0 with
                    | none => simp [hlu0] at hchk
                    | some pty0 =>
                        cases he0 : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } ((b0, pty0) :: Γ) e0 with
                        | none => simp [hlu0, he0] at hchk
                        | some resTy =>
                            simp only [hlu0, he0] at hchk
                            split at hchk
                            · rename_i hcs
                              cases hchk
                              rcases ih scrut Γ env (.adt variants) w h (by simp [Expr.size]; omega) henv hs with ⟨vs, h1, f1, hvs, hes⟩
                              rcases (valHasType_adt_iff).mp hvs with ⟨tag, payload, payloadTy, rfl, hluV, hpay⟩
                              have hmemV := lookupAssoc_some_mem hluV
                              have hhasC : hasKey ((t0, b0, e0) :: rest) tag = true := by
                                rw [List.all_eq_true] at hallC; exact hallC (tag, payloadTy) hmemV
                              cases hluC : lookupAssoc ((t0, b0, e0) :: rest) tag with
                              | none => simp [hasKey, hluC] at hhasC
                              | some p =>
                                  rcases p with ⟨binder, body⟩
                                  have hmemC := lookupAssoc_some_mem hluC
                                  have hbodyChk : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } ((binder, payloadTy) :: Γ) body = some τ := by
                                    rw [List.mem_cons] at hmemC
                                    rcases hmemC with heq | hmemRest
                                    · cases heq; rw [hlu0] at hluV; cases hluV; exact he0
                                    · rcases checkSwitchCases_mem hcs hmemRest with ⟨pty, hluV', hbChk⟩
                                      rw [hluV] at hluV'; cases hluV'; exact hbChk
                                  have hsz : body.size < (Expr.switch scrut ((t0, b0, e0) :: rest)).size := by
                                    have := Expr.casesSize_mem hmemC; simp [Expr.size]; omega
                                  have henvB : EnvHasType pFull pFull.schemas ((binder, payload) :: env) ((binder, payloadTy) :: Γ) :=
                                    envHasType_cons henv hpay
                                  rcases ih body ((binder, payloadTy) :: Γ) ((binder, payload) :: env) τ w h1 hsz henvB hbodyChk with
                                    ⟨vb, h2, f2, hvb, heb⟩
                                  refine ⟨vb, h2, max f1 f2 + 1, hvb, ?_⟩
                                  intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hes k (by omega), hluC, heb k (by omega)]
                            · simp at hchk
                  · simp at hchk
          | int | str | bool | unit | list _ | record _ | result _ _ | effect _ _ | brand _ =>
              simp [hs] at hchk
  | ok val errTy =>
      simp only [checkExpr, allowEffectOfLayer] at hchk
      split at hchk
      · cases hv : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ val with
        | none => simp [hv] at hchk
        | some okTy =>
            simp only [hv] at hchk; cases hchk
            rcases ih val Γ env okTy w h (by simp [Expr.size]; try omega) henv hv with ⟨v1, h1, f1, hv1, he1⟩
            refine ⟨.vOk v1, h1, f1 + 1, (valHasType_result_iff).mpr (Or.inl ⟨v1, rfl, hv1⟩), ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, he1 k (by omega)]
      · simp at hchk
  | err val okTy =>
      simp only [checkExpr, allowEffectOfLayer] at hchk
      split at hchk
      · cases hv : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ val with
        | none => simp [hv] at hchk
        | some errTy =>
            simp only [hv] at hchk; cases hchk
            rcases ih val Γ env errTy w h (by simp [Expr.size]; try omega) henv hv with ⟨v1, h1, f1, hv1, he1⟩
            refine ⟨.vErr v1, h1, f1 + 1, (valHasType_result_iff).mpr (Or.inr ⟨v1, rfl, hv1⟩), ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, he1 k (by omega)]
      · simp at hchk
  | matchResult scrut okVar okBr errVar errBr =>
      simp only [checkExpr] at hchk
      cases hs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ scrut with
      | none => simp [hs] at hchk
      | some scrutTy =>
          cases scrutTy with
          | result okTy errTy =>
              simp only [hs] at hchk
              cases hok : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } ((okVar, okTy) :: Γ) okBr with
              | none => simp [hok] at hchk
              | some t1 =>
                  cases herr : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } ((errVar, errTy) :: Γ) errBr with
                  | none => simp [hok, herr] at hchk
                  | some t2 =>
                      simp only [hok, herr] at hchk
                      split at hchk
                      · rename_i heq
                        simp only [beq_iff_eq] at heq; cases heq; cases hchk
                        rcases ih scrut Γ env (.result okTy errTy) w h (by simp [Expr.size]; try omega) henv hs with ⟨vs, h1, f1, hvs, hes⟩
                        rcases (valHasType_result_iff).mp hvs with ⟨x, rfl, hx⟩ | ⟨ev, rfl, hev⟩
                        · have henvO : EnvHasType pFull pFull.schemas ((okVar, x) :: env) ((okVar, okTy) :: Γ) :=
                            envHasType_cons henv hx
                          rcases ih okBr ((okVar, okTy) :: Γ) ((okVar, x) :: env) τ w h1 (by simp [Expr.size]; try omega) henvO hok with
                            ⟨v2, h2, f2, hv2, he2⟩
                          refine ⟨v2, h2, max f1 f2 + 1, hv2, ?_⟩
                          intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hes k (by omega), he2 k (by omega)]
                        · have henvE : EnvHasType pFull pFull.schemas ((errVar, ev) :: env) ((errVar, errTy) :: Γ) :=
                            envHasType_cons henv hev
                          rcases ih errBr ((errVar, errTy) :: Γ) ((errVar, ev) :: env) τ w h1 (by simp [Expr.size]; try omega) henvE herr with
                            ⟨v2, h2, f2, hv2, he2⟩
                          refine ⟨v2, h2, max f1 f2 + 1, hv2, ?_⟩
                          intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hes k (by omega), he2 k (by omega)]
                      · simp at hchk
          | int | str | bool | unit | list _ | record _ | adt _ | effect _ _ | brand _ =>
              simp [hs] at hchk
  | schemaDecode schemaName raw =>
      simp only [checkExpr] at hchk
      cases hls : lookupSchema pFull.schemas schemaName with
      | none => simp [hls] at hchk
      | some decl =>
          cases hraw : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ raw with
          | none => simp [hls, hraw] at hchk
          | some rawTy =>
              simp only [hls, hraw] at hchk
              split at hchk
              · rename_i heq
                simp only [beq_iff_eq] at heq; rw [heq] at hraw; cases hchk
                rcases ih raw Γ env decl.baseTy w h (by simp [Expr.size]; try omega) henv hraw with ⟨vraw, h1, f1, hvraw, heraw⟩
                rcases lookupSchemaWithRest_some_of_lookupSchema hls with ⟨rest, hwr⟩
                have hsufRest := lookupSchemaWithRest_suffix_rest hwr
                have ⟨hbtDecl, _⟩ := lookupSchemaWithRest_baseWellTyped hbtS hwr
                have hbtDeclT := checkTy_core_to_shell rest decl.baseTy hbtDecl
                have hvraw_rest : ValHasType pFull rest vraw decl.baseTy :=
                  (valHasType_iff_full pFull hndS rest hsufRest vraw decl.baseTy hbtDeclT).mpr hvraw
                rcases hss schemaName decl rest vraw hwr hvraw_rest with ⟨b, f2, hepred⟩
                cases b with
                | true =>
                    refine ⟨.vOk (.vBrand schemaName vraw), h1, max f1 f2 + 1, ?_, ?_⟩
                    · exact (valHasType_result_iff).mpr (Or.inl ⟨.vBrand schemaName vraw, rfl,
                        (valHasType_brand_iff).mpr ⟨decl, rest, vraw, hwr, rfl, hvraw_rest, f2, hepred⟩⟩)
                    · intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, heraw k (by omega), hls, hepred k (by omega)]
                | false =>
                    refine ⟨.vErr (.vStr ("schema_failed:" ++ schemaName)), h1, max f1 f2 + 1, ?_, ?_⟩
                    · exact (valHasType_result_iff).mpr (Or.inr ⟨_, rfl, (valHasType_str_iff).mpr ⟨_, rfl⟩⟩)
                    · intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, heraw k (by omega), hls, hepred k (by omega)]
              · simp at hchk
  | brandUnwrap target =>
      simp only [checkExpr] at hchk
      cases ht : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ target with
      | none => simp [ht] at hchk
      | some targTy =>
          cases targTy with
          | brand schemaName =>
              simp only [ht] at hchk
              cases hls : lookupSchema pFull.schemas schemaName with
              | none => simp [hls] at hchk
              | some decl =>
                  simp only [hls] at hchk; cases hchk
                  rcases ih target Γ env (.brand schemaName) w h (by simp [Expr.size]; try omega) henv ht with ⟨vt, h1, f1, hvt, het⟩
                  rcases (valHasType_brand_iff).mp hvt with ⟨decl', rest, raw, hwr', rfl, hraw_rest, _⟩
                  rcases lookupSchemaWithRest_some_of_lookupSchema hls with ⟨rest0, hwr0⟩
                  rw [hwr0] at hwr'; cases hwr'
                  have hsufRest := lookupSchemaWithRest_suffix_rest hwr0
                  have ⟨hbtDecl, _⟩ := lookupSchemaWithRest_baseWellTyped hbtS hwr0
                  have hbtDeclT := checkTy_core_to_shell rest decl.baseTy hbtDecl
                  have hraw_full := (valHasType_iff_full pFull hndS rest hsufRest raw decl.baseTy hbtDeclT).mp hraw_rest
                  refine ⟨raw, h1, f1 + 1, hraw_full, ?_⟩
                  intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, het k (by omega)]
          | int | str | bool | unit | list _ | record _ | adt _ | result _ _ | effect _ _ =>
              simp [ht] at hchk
  | listLit elemTy elems =>
      simp only [checkExpr, allowEffectOfLayer] at hchk
      split at hchk
      · split at hchk
        · rename_i hel; cases hchk
          have helem : ∀ (es : List Expr) (hcur : Heap),
              (∀ e' ∈ es, e'.size < (Expr.listLit elemTy elems).size) →
              checkListElems .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ elemTy es = true →
              ∃ vs h' f0, (∀ v ∈ vs, ValHasType pFull pFull.schemas v elemTy) ∧
                ∀ f ≥ f0, evalExprList (evalFuel f pFull ffi w) hcur env es = .done vs h' := by
            intro es; induction es with
            | nil => intro hcur _ _; exact ⟨[], hcur, 0, fun _ hm => by simp at hm, fun _ _ => rfl⟩
            | cons e' es' ih_l =>
                intro hcur hsz hechk
                simp only [checkListElems, Bool.and_eq_true, beq_iff_eq] at hechk
                rcases ih e' Γ env elemTy w hcur (hsz e' (List.Mem.head _)) henv hechk.1 with ⟨v1, h1, f1, hv1, hev1⟩
                rcases ih_l h1 (fun e0 hm => hsz e0 (List.Mem.tail _ hm)) hechk.2 with ⟨vs, h2, f2, hvs, hevs⟩
                refine ⟨v1 :: vs, h2, max f1 f2, fun v hm => ?_, fun f hf => ?_⟩
                · rw [List.mem_cons] at hm; rcases hm with rfl | htl; exact hv1; exact hvs v htl
                · simp [evalExprList, hev1 f (by omega), hevs f (by omega)]
          rcases helem elems h (fun e' hm => by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hel with ⟨vs, h', f0, hvs, hevs⟩
          refine ⟨.vList vs, h', f0 + 1, (valHasType_list_iff).mpr ⟨vs, rfl, hvs⟩, ?_⟩
          intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hevs k (by omega)]
        · simp at hchk
      · simp at hchk
  | listMap xs elemVar body =>
      simp only [checkExpr] at hchk
      cases hxs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ xs with
      | none => simp [hxs] at hchk
      | some xsTy =>
          cases xsTy with
          | list elemTy =>
              simp only [hxs] at hchk
              cases hbody : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } ((elemVar, elemTy) :: Γ) body with
              | none => simp [hbody] at hchk
              | some outTy =>
                  simp only [hbody] at hchk; cases hchk
                  rcases ih xs Γ env (.list elemTy) w h (by simp [Expr.size]; omega) henv hxs with ⟨vx, h1, f1, hvx, hex⟩
                  rcases (valHasType_list_iff).mp hvx with ⟨vs, rfl, hvs⟩
                  have hmap : ∀ (items : List Val) (hcur : Heap),
                      (∀ x ∈ items, ValHasType pFull pFull.schemas x elemTy) →
                      ∃ ys h' f0, (∀ y ∈ ys, ValHasType pFull pFull.schemas y outTy) ∧
                        ∀ f ≥ f0, evalMapList (evalFuel f pFull ffi w) elemVar body hcur env items = .done ys h' := by
                    intro items; induction items with
                    | nil => intro hcur _; exact ⟨[], hcur, 0, fun _ hm => by simp at hm, fun _ _ => rfl⟩
                    | cons x xrest ih_m =>
                        intro hcur hxall
                        have hx := hxall x (List.Mem.head _)
                        have henvX : EnvHasType pFull pFull.schemas ((elemVar, x) :: env) ((elemVar, elemTy) :: Γ) := envHasType_cons henv hx
                        rcases ih body ((elemVar, elemTy) :: Γ) ((elemVar, x) :: env) outTy w hcur (by simp [Expr.size]; omega) henvX hbody with
                          ⟨y, hy_h, fy, hy, hey⟩
                        rcases ih_m hy_h (fun z hz => hxall z (List.Mem.tail _ hz)) with ⟨ys, hfin, fys, hys, heys⟩
                        refine ⟨y :: ys, hfin, max fy fys, fun z hz => ?_, fun f hf => ?_⟩
                        · rw [List.mem_cons] at hz; rcases hz with rfl | htl; exact hy; exact hys z htl
                        · simp [evalMapList, hey f (by omega), heys f (by omega)]
                  rcases hmap vs h1 hvs with ⟨ys, h2, f2, hys, heys⟩
                  refine ⟨.vList ys, h2, max f1 f2 + 1, (valHasType_list_iff).mpr ⟨ys, rfl, hys⟩, ?_⟩
                  intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hex k (by omega), heys k (by omega)]
          | int | str | bool | unit | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [hxs] at hchk
  | listFilter xs elemVar pred =>
      simp only [checkExpr] at hchk
      cases hxs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ xs with
      | none => simp [hxs] at hchk
      | some xsTy =>
          cases xsTy with
          | list elemTy =>
              simp only [hxs] at hchk
              cases hpred : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } ((elemVar, elemTy) :: Γ) pred with
              | none => simp [hpred] at hchk
              | some predTy =>
                  cases predTy with
                  | bool =>
                      simp only [hpred] at hchk; cases hchk
                      rcases ih xs Γ env (.list elemTy) w h (by simp [Expr.size]; omega) henv hxs with ⟨vx, h1, f1, hvx, hex⟩
                      rcases (valHasType_list_iff).mp hvx with ⟨vs, rfl, hvs⟩
                      have hfilt : ∀ (items : List Val) (hcur : Heap),
                          (∀ x ∈ items, ValHasType pFull pFull.schemas x elemTy) →
                          ∃ ys h' f0, (∀ y ∈ ys, ValHasType pFull pFull.schemas y elemTy) ∧
                            ∀ f ≥ f0, evalFilterList (evalFuel f pFull ffi w) elemVar pred hcur env items = .done ys h' := by
                        intro items; induction items with
                        | nil => intro hcur _; exact ⟨[], hcur, 0, fun _ hm => by simp at hm, fun _ _ => rfl⟩
                        | cons x xrest ih_f =>
                            intro hcur hxall
                            have hx := hxall x (List.Mem.head _)
                            have henvX : EnvHasType pFull pFull.schemas ((elemVar, x) :: env) ((elemVar, elemTy) :: Γ) := envHasType_cons henv hx
                            rcases ih pred ((elemVar, elemTy) :: Γ) ((elemVar, x) :: env) .bool w hcur (by simp [Expr.size]; omega) henvX hpred with
                              ⟨vp, hp_h, fp, hvp, hep⟩
                            rcases (valHasType_bool_iff).mp hvp with ⟨keep, rfl⟩
                            rcases ih_f hp_h (fun z hz => hxall z (List.Mem.tail _ hz)) with ⟨ys, hfin, fys, hys, heys⟩
                            refine ⟨if keep then x :: ys else ys, hfin, max fp fys, fun z hz => ?_, fun f hf => ?_⟩
                            · cases keep
                              · simp at hz; exact hys z hz
                              · simp only [ite_true, List.mem_cons] at hz; rcases hz with rfl | htl; exact hx; exact hys z htl
                            · simp [evalFilterList, hep f (by omega), heys f (by omega)]
                      rcases hfilt vs h1 hvs with ⟨ys, h2, f2, hys, heys⟩
                      refine ⟨.vList ys, h2, max f1 f2 + 1, (valHasType_list_iff).mpr ⟨ys, rfl, hys⟩, ?_⟩
                      intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hex k (by omega), heys k (by omega)]
                  | int | str | unit | list _ | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
                      simp [hpred] at hchk
          | int | str | bool | unit | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [hxs] at hchk
  | listReduce xs init accVar elemVar body =>
      simp only [checkExpr] at hchk
      cases hxs : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ xs with
      | none => simp [hxs] at hchk
      | some xsTy =>
          cases xsTy with
          | list elemTy =>
              cases hinit : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ init with
              | none => simp [hxs, hinit] at hchk
              | some accTy =>
                  simp only [hxs, hinit] at hchk
                  cases hbody : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } ((elemVar, elemTy) :: (accVar, accTy) :: Γ) body with
                  | none => simp [hbody] at hchk
                  | some nextTy =>
                      simp only [hbody] at hchk
                      split at hchk
                      · rename_i heq
                        simp only [beq_iff_eq] at heq; subst nextTy; cases hchk
                        rcases ih xs Γ env (.list elemTy) w h (by simp [Expr.size]; omega) henv hxs with ⟨vx, h1, f1, hvx, hex⟩
                        rcases (valHasType_list_iff).mp hvx with ⟨vs, rfl, hvs⟩
                        rcases ih init Γ env τ w h1 (by simp [Expr.size]; omega) henv hinit with ⟨acc0, h2, f2, hacc0, heinit⟩
                        have hred : ∀ (items : List Val) (acc : Val) (hcur : Heap),
                            (∀ x ∈ items, ValHasType pFull pFull.schemas x elemTy) →
                            ValHasType pFull pFull.schemas acc τ →
                            ∃ res h' f0, ValHasType pFull pFull.schemas res τ ∧
                              ∀ f ≥ f0, evalReduceList (evalFuel f pFull ffi w) accVar elemVar body hcur env acc items = .done res h' := by
                          intro items; induction items with
                          | nil => intro acc hcur _ hacc; exact ⟨acc, hcur, 0, hacc, fun _ _ => rfl⟩
                          | cons x xrest ih_r =>
                              intro acc hcur hxall hacc
                              have hx := hxall x (List.Mem.head _)
                              have henv2 : EnvHasType pFull pFull.schemas ((elemVar, x) :: (accVar, acc) :: env) ((elemVar, elemTy) :: (accVar, τ) :: Γ) :=
                                envHasType_cons (envHasType_cons (x := accVar) henv hacc) hx
                              rcases ih body ((elemVar, elemTy) :: (accVar, τ) :: Γ) ((elemVar, x) :: (accVar, acc) :: env) τ w hcur
                                  (by simp [Expr.size]; omega) henv2 hbody with ⟨acc', h_step, f_step, hacc', hestep⟩
                              rcases ih_r acc' h_step (fun z hz => hxall z (List.Mem.tail _ hz)) hacc' with
                                ⟨res, h_fin, f_tail, hres, hetail⟩
                              refine ⟨res, h_fin, max f_step f_tail, hres, fun f hf => ?_⟩
                              simp [evalReduceList, hestep f (by omega), hetail f (by omega)]
                        rcases hred vs acc0 h2 hvs hacc0 with ⟨res, h3, f3, hres, hered⟩
                        refine ⟨res, h3, max f1 (max f2 f3) + 1, hres, ?_⟩
                        intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hex k (by omega), heinit k (by omega), hered k (by omega)]
                      · simp at hchk
          | int | str | bool | unit | record _ | adt _ | result _ _ | effect _ _ | brand _ =>
              simp [hxs] at hchk
  | callFunc fnName args =>
      simp only [checkExpr] at hchk
      cases hlf : lookupFunc fs fnName with
      | none => simp [hlf] at hchk
      | some decl =>
          simp only [hlf] at hchk
          split at hchk
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            rcases hcond with ⟨_, hargs⟩
            cases hchk
            have hevalArgs : ∀ (aes : List Expr) (ps : List (String × Ty)) (hcur : Heap),
                (∀ e' ∈ aes, e'.size < (Expr.callFunc fnName args).size) →
                checkArgList .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ aes ps = true →
                ∃ vs h' f0, ArgsHaveType pFull pFull.schemas vs ps ∧
                  ∀ f ≥ f0, evalExprList (evalFuel f pFull ffi w) hcur env aes = .done vs h' := by
              intro aes; induction aes with
              | nil =>
                  intro ps hcur _ ha; cases ps with
                  | nil => exact ⟨[], hcur, 0, trivial, fun _ _ => rfl⟩
                  | cons => simp [checkArgList] at ha
              | cons ae aes' ih_a =>
                  intro ps hcur hsz ha; cases ps with
                  | nil => simp [checkArgList] at ha
                  | cons phead ps' =>
                      rcases phead with ⟨_, pTy⟩
                      simp only [checkArgList, Bool.and_eq_true, beq_iff_eq] at ha
                      rcases ih ae Γ env pTy w hcur (hsz ae (List.Mem.head _)) henv ha.1 with ⟨v1, h1, f1, hv1, hev1⟩
                      rcases ih_a ps' h1 (fun e0 hm => hsz e0 (List.Mem.tail _ hm)) ha.2 with ⟨vs', h2, f2, hvs', hevs'⟩
                      refine ⟨v1 :: vs', h2, max f1 f2, ⟨hv1, hvs'⟩, fun f hf => ?_⟩
                      simp [evalExprList, hev1 f (by omega), hevs' f (by omega)]
            rcases hevalArgs args decl.params h
                (fun e' hm => by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hargs with ⟨vs, h1, f1, hvs, hevs⟩
            rcases bindParams_of_argsHaveType hvs with ⟨fnEnv, hbind, _⟩
            rcases hfs fnName decl vs fnEnv w h1 hlf hvs hbind with ⟨vret, h2, f2, hvret, heret⟩
            have hfullF : lookupFunc pFull.funcs fnName = some decl := lookupFunc_of_suffix hndF hsufF hlf
            refine ⟨vret, h2, max f1 f2 + 1, hvret, ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hevs k (by omega), hfullF, hbind, heret k (by omega)]
          · simp at hchk
  | effectSucceed val errTy =>
      simp only [checkExpr] at hchk
      split at hchk
      · cases hv : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ val with
        | none => simp [hv] at hchk
        | some okTy =>
            simp only [hv] at hchk; cases hchk
            rcases ih val Γ env okTy w h (by simp [Expr.size]; try omega) henv hv with ⟨v1, h1, f1, hv1, he1⟩
            refine ⟨.vEffOk v1, h1, f1 + 1, (valHasType_effect_iff).mpr (Or.inl ⟨v1, rfl, hv1⟩), ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, he1 k (by omega)]
      · simp at hchk
  | effectFail errExpr okTy =>
      simp only [checkExpr] at hchk
      split at hchk
      · cases hv : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ errExpr with
        | none => simp [hv] at hchk
        | some errTy =>
            simp only [hv] at hchk; cases hchk
            rcases ih errExpr Γ env errTy w h (by simp [Expr.size]; try omega) henv hv with ⟨v1, h1, f1, hv1, he1⟩
            refine ⟨.vEffFail v1, h1, f1 + 1, (valHasType_effect_iff).mpr (Or.inr ⟨v1, rfl, hv1⟩), ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, he1 k (by omega)]
      · simp at hchk
  | effectBind eff varName cont =>
      simp only [checkExpr] at hchk
      cases heff : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ eff with
      | none => simp [heff] at hchk
      | some effTy =>
          cases effTy with
          | effect aTy eTy1 =>
              simp only [heff] at hchk
              cases hcont : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } ((varName, aTy) :: Γ) cont with
              | none => simp [hcont] at hchk
              | some contTy =>
                  cases contTy with
                  | effect bTy eTy2 =>
                      simp only [hcont] at hchk
                      split at hchk
                      · rename_i heq
                        simp only [beq_iff_eq] at heq; subst eTy2; cases hchk
                        rcases ih eff Γ env (.effect aTy eTy1) w h (by simp [Expr.size]; omega) henv heff with ⟨ve, h1, f1, hve, hee⟩
                        rcases (valHasType_effect_iff).mp hve with ⟨v, rfl, hv⟩ | ⟨ev, rfl, hev⟩
                        · have henvC : EnvHasType pFull pFull.schemas ((varName, v) :: env) ((varName, aTy) :: Γ) :=
                            envHasType_cons henv hv
                          rcases ih cont ((varName, aTy) :: Γ) ((varName, v) :: env) (.effect bTy eTy1) w h1
                              (by simp [Expr.size]; omega) henvC hcont with ⟨vr, h2, f2, hvr, her⟩
                          refine ⟨vr, h2, max f1 f2 + 1, hvr, ?_⟩
                          intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hee k (by omega), her k (by omega)]
                        · refine ⟨.vEffFail ev, h1, f1 + 1, (valHasType_effect_iff).mpr (Or.inr ⟨ev, rfl, hev⟩), ?_⟩
                          intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hee k (by omega)]
                      · simp at hchk
                  | int | str | bool | unit | list _ | record _ | adt _ | result _ _ | brand _ =>
                      simp [hcont] at hchk
          | int | str | bool | unit | list _ | record _ | adt _ | result _ _ | brand _ =>
              simp [heff] at hchk
  | effectCatch eff errVar handler =>
      simp only [checkExpr] at hchk
      cases heff : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ eff with
      | none => simp [heff] at hchk
      | some effTy =>
          cases effTy with
          | effect aTy eTy1 =>
              simp only [heff] at hchk
              cases hhan : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } ((errVar, eTy1) :: Γ) handler with
              | none => simp [hhan] at hchk
              | some hanTy =>
                  cases hanTy with
                  | effect aTy2 eTy2 =>
                      simp only [hhan] at hchk
                      split at hchk
                      · rename_i heq
                        simp only [beq_iff_eq] at heq; subst aTy2; cases hchk
                        rcases ih eff Γ env (.effect aTy eTy1) w h (by simp [Expr.size]; omega) henv heff with ⟨ve, h1, f1, hve, hee⟩
                        rcases (valHasType_effect_iff).mp hve with ⟨v, rfl, hv⟩ | ⟨ev, rfl, hev⟩
                        · refine ⟨.vEffOk v, h1, f1 + 1, (valHasType_effect_iff).mpr (Or.inl ⟨v, rfl, hv⟩), ?_⟩
                          intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hee k (by omega)]
                        · have henvH : EnvHasType pFull pFull.schemas ((errVar, ev) :: env) ((errVar, eTy1) :: Γ) :=
                            envHasType_cons henv hev
                          rcases ih handler ((errVar, eTy1) :: Γ) ((errVar, ev) :: env) (.effect aTy eTy2) w h1
                              (by simp [Expr.size]; omega) henvH hhan with ⟨vr, h2, f2, hvr, her⟩
                          refine ⟨vr, h2, max f1 f2 + 1, hvr, ?_⟩
                          intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hee k (by omega), her k (by omega)]
                      · simp at hchk
                  | int | str | bool | unit | list _ | record _ | adt _ | result _ _ | brand _ =>
                      simp [hhan] at hchk
          | int | str | bool | unit | list _ | record _ | adt _ | result _ _ | brand _ =>
              simp [heff] at hchk
  | ffiCall ffiName args =>
      simp only [checkExpr] at hchk
      cases hlf : lookupFfi pFull.ffis ffiName with
      | none => simp [hlf] at hchk
      | some decl =>
          simp only [hlf] at hchk
          split at hchk
          · rename_i hargs; cases hchk
            have hevalArgs : ∀ (aes : List Expr) (ps : List (String × Ty)) (hcur : Heap),
                (∀ e' ∈ aes, e'.size < (Expr.ffiCall ffiName args).size) →
                checkArgList .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := fs } Γ aes ps = true →
                ∃ vs h' f0, ArgsHaveType pFull pFull.schemas vs ps ∧
                  ∀ f ≥ f0, evalExprList (evalFuel f pFull ffi w) hcur env aes = .done vs h' := by
              intro aes; induction aes with
              | nil =>
                  intro ps hcur _ ha; cases ps with
                  | nil => exact ⟨[], hcur, 0, trivial, fun _ _ => rfl⟩
                  | cons => simp [checkArgList] at ha
              | cons ae aes' ih_a =>
                  intro ps hcur hsz ha; cases ps with
                  | nil => simp [checkArgList] at ha
                  | cons phead ps' =>
                      rcases phead with ⟨_, pTy⟩
                      simp only [checkArgList, Bool.and_eq_true, beq_iff_eq] at ha
                      rcases ih ae Γ env pTy w hcur (hsz ae (List.Mem.head _)) henv ha.1 with ⟨v1, h1, f1, hv1, hev1⟩
                      rcases ih_a ps' h1 (fun e0 hm => hsz e0 (List.Mem.tail _ hm)) ha.2 with ⟨vs', h2, f2, hvs', hevs'⟩
                      refine ⟨v1 :: vs', h2, max f1 f2, ⟨hv1, hvs'⟩, fun f hf => ?_⟩
                      simp [evalExprList, hev1 f (by omega), hevs' f (by omega)]
            rcases hevalArgs args decl.params h
                (fun e' hm => by have := Expr.listSize_mem hm; simp [Expr.size]; omega) hargs with ⟨vs, h1, f1, hvs, hevs⟩
            rcases hffi ffiName decl vs w h1 hlf hvs with ⟨vret, h2, hvret, hffires⟩
            refine ⟨vret, h2, f1 + 1, hvret, ?_⟩
            intro f hf; cases f with | zero => omega | succ k => simp [evalFuel, hevs k (by omega), hffires]
          · simp at hchk

/-! ## Schema & Function DAG Soundness (Core & Shell) -/

theorem checkSchemas_sound (pFull : Program) (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas) :
    ∀ ss : List SchemaDecl,
      SchemaSuffix ss pFull.schemas →
      checkSchemas ss = true →
      SchemasSound ss pFull
  | [], _, _ => by
      intro name decl rest raw hlu _; simp [lookupSchemaWithRest] at hlu
  | s :: rest, hsuf, hchk => by
      simp only [checkSchemas, Bool.and_eq_true, beq_iff_eq] at hchk
      have hsuf_rest := schemaSuffix_tail hsuf
      have ih_rest := checkSchemas_sound pFull hndS hbtS rest hsuf_rest hchk.2
      intro name decl tail raw hlu hraw
      by_cases hname : s.name = name
      · simp only [lookupSchemaWithRest, hname, beq_self_eq_true, ↓reduceIte] at hlu
        cases hlu
        have henv : EnvHasType pFull rest [(s.param, raw)] [(s.param, s.baseTy)] :=
          envHasType_cons (fun _ _ h => by simp [lookupAssoc] at h) hraw
        rcases checkExpr_core_sound pFull hndS hbtS hsuf_rest ih_rest
            (fun _ _ _ _ hlf _ _ _ => by simp [lookupFunc, lookupFuncWithRest] at hlf)
            (Or.inl rfl) [] [(s.param, s.baseTy)] [(s.param, raw)] s.pred .bool henv hchk.1.2 with ⟨v, f0, hv, hev⟩
        rcases (valHasType_bool_iff).mp hv with ⟨b, rfl⟩
        exact ⟨b, f0, hev⟩
      · rw [lookupSchemaWithRest_cons_ne hname] at hlu
        exact ih_rest name decl tail raw hlu hraw

theorem checkFuncs_core_sound (pFull : Program)
    (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas)
    (hss : SchemasSound pFull.schemas pFull)
    (hndF : noDupFuncs pFull.funcs = true) :
    ∀ fs : List FuncDecl,
      FuncSuffix fs pFull.funcs →
      checkFuncs pFull.schemas pFull.ffis fs = true →
      FuncsCoreSound fs pFull
  | [], _, _ => by
      intro name decl vs fnEnv hlu _ _ _; simp [lookupFunc, lookupFuncWithRest] at hlu
  | f :: rest, hsuf, hchk => by
      simp only [checkFuncs, Bool.and_eq_true, beq_iff_eq] at hchk
      have hsuf_rest := funcSuffix_tail hsuf
      have ih_rest := checkFuncs_core_sound pFull hndS hbtS hss hndF rest hsuf_rest hchk.2
      intro name decl vs fnEnv hlu hcore hargs hbind
      by_cases hname : f.name = name
      · simp only [lookupFunc, lookupFuncWithRest, hname, beq_self_eq_true, ↓reduceIte, Option.map] at hlu
        cases hlu
        have hflayer : f.layer = .core := hcore
        have hbodyChk : checkExpr .core { schemas := pFull.schemas, ffis := [], funcs := rest } f.params f.body = some f.retTy := by
          simpa [hflayer] using hchk.1.2
        rcases bindParams_of_argsHaveType hargs with ⟨fnEnv', hbind', henv'⟩
        rw [hbind] at hbind'; cases hbind'
        exact checkExpr_core_sound pFull hndS hbtS (schemaSuffix_refl pFull.schemas) hss
          ih_rest (Or.inr ⟨hndF, hsuf_rest, rfl⟩) [] f.params fnEnv f.body f.retTy henv' hbodyChk
      · rw [lookupFunc_cons_ne hname] at hlu
        exact ih_rest name decl vs fnEnv hlu hcore hargs hbind

theorem checkFuncs_shell_sound (pFull : Program)
    (ffi : FfiImpl) (hffi : FfiWellTyped pFull ffi)
    (hndS : noDupSchemas pFull.schemas = true)
    (hbtS : SchemasBaseWellTyped pFull.schemas)
    (hss : SchemasSound pFull.schemas pFull)
    (hndF : noDupFuncs pFull.funcs = true)
    (hfc : FuncsCoreSound pFull.funcs pFull) :
    ∀ fs : List FuncDecl,
      FuncSuffix fs pFull.funcs →
      checkFuncs pFull.schemas pFull.ffis fs = true →
      FuncsShellSound fs pFull ffi
  | [], _, _ => by
      intro name decl vs fnEnv _ _ hlu _ _; simp [lookupFunc, lookupFuncWithRest] at hlu
  | f :: rest, hsuf, hchk => by
      simp only [checkFuncs, Bool.and_eq_true, beq_iff_eq] at hchk
      have hsuf_rest := funcSuffix_tail hsuf
      have ih_rest := checkFuncs_shell_sound pFull ffi hffi hndS hbtS hss hndF hfc rest hsuf_rest hchk.2
      intro name decl vs fnEnv w h hlu hargs hbind
      by_cases hname : f.name = name
      · simp only [lookupFunc, lookupFuncWithRest, hname, beq_self_eq_true, ↓reduceIte, Option.map] at hlu
        cases hlu
        cases hlayer : f.layer with
        | core =>
            have hfullF : lookupFunc pFull.funcs f.name = some f :=
              lookupFunc_of_suffix hndF hsuf (by simp [lookupFunc, lookupFuncWithRest])
            rcases hfc f.name f vs fnEnv hfullF hlayer hargs hbind with ⟨v, f0, hv, hev⟩
            exact ⟨v, h, f0, hv, fun fuel hf => hev fuel hf ffi w h⟩
        | shell =>
            have hbodyChk : checkExpr .shell { schemas := pFull.schemas, ffis := pFull.ffis, funcs := rest } f.params f.body = some f.retTy := by
              simpa [hlayer] using hchk.1.2
            rcases bindParams_of_argsHaveType hargs with ⟨fnEnv', hbind', henv'⟩
            rw [hbind] at hbind'; cases hbind'
            exact checkExpr_shell_sound pFull ffi hffi hndS hbtS hss hndF hsuf_rest ih_rest
              f.params fnEnv f.body f.retTy henv' hbodyChk w h
      · rw [lookupFunc_cons_ne hname] at hlu
        exact ih_rest name decl vs fnEnv w h hlu hargs hbind

/-- Combined soundness invariant extracted from `checkProgram prog = true`. -/
theorem checkProgram_sound (prog : Program) (hchk : checkProgram prog = true) :
    noDupSchemas prog.schemas = true ∧
    SchemasBaseWellTyped prog.schemas ∧
    SchemasSound prog.schemas prog ∧
    noDupFuncs prog.funcs = true ∧
    FuncsCoreSound prog.funcs prog ∧
    checkFuncs prog.schemas prog.ffis prog.funcs = true := by
  simp only [checkProgram, Bool.and_eq_true] at hchk
  have hndS := checkSchemas_noDup hchk.1.1
  have hbtS := checkSchemas_baseWellTyped hchk.1.1
  have hss := checkSchemas_sound prog hndS hbtS prog.schemas (schemaSuffix_refl prog.schemas) hchk.1.1
  have hndF := checkFuncs_noDup hchk.2
  have hfc := checkFuncs_core_sound prog hndS hbtS hss hndF prog.funcs (funcSuffix_refl prog.funcs) hchk.2
  exact ⟨hndS, hbtS, hss, hndF, hfc, hchk.2⟩

/-- Core function-level evaluation lemma (holds across all `ffi`, `w`, `h`). -/
theorem checked_func_sound {prog : Program} (hchk : checkProgram prog = true)
    {f : FuncDecl} (hlu : lookupFunc prog.funcs f.name = some f) (hcore : f.layer = .core)
    {vs : List Val} (hargs : ArgsHaveType prog prog.schemas vs f.params) :
    ∃ fnEnv v f0,
      bindParams f.params vs = some fnEnv ∧
      ValHasType prog prog.schemas v f.retTy ∧
      ∀ fuel ≥ f0, ∀ ffi w h, evalFuel fuel prog ffi w h fnEnv f.body = .ok v h := by
  rcases checkProgram_sound prog hchk with ⟨_, _, _, _, hfc, _⟩
  rcases bindParams_of_argsHaveType hargs with ⟨fnEnv, hbind, _⟩
  rcases hfc f.name f vs fnEnv hlu hcore hargs hbind with ⟨v, f0, hv, hev⟩
  exact ⟨fnEnv, v, f0, hbind, hv, hev⟩

/-! ## Headline Theorems 1–5 (Pure Core Formal Guarantees) -/

/--
  Theorem 1 (Type Safety & Exception Freedom):
  Any expression accepted by `checkExpr .core` in a valid program evaluates without ever getting `.stuck`
  or throwing (`.thrown`), producing a value matching its static type `τ`.
-/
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
  rcases checkProgram_sound prog hchk with ⟨hndS, hbtS, hss, hndF, hfc, _⟩
  have he' : checkExpr .core { schemas := prog.schemas, ffis := prog.ffis, funcs := prog.funcs } Γ e = some τ := he
  rcases checkExpr_core_sound prog hndS hbtS (schemaSuffix_refl prog.schemas) hss
      hfc (Or.inr ⟨hndF, funcSuffix_refl prog.funcs, rfl⟩) prog.ffis Γ env e τ henv he' with ⟨v, f0, hv, hev⟩
  refine ⟨v, f0, hv, ?_⟩
  intro fuel hf ffi w h
  have hok := hev fuel hf ffi w h
  refine ⟨hok, ?_, ?_⟩
  · rw [hok]; intro hcon; cases hcon
  · intro msg h' hcon; rw [hok] at hcon; cases hcon

/--
  Theorem 2 (Total Termination):
  Every well-checked Core expression terminates in finitely many steps `f0`, never returning `.outOfFuel`.
-/
theorem soundness_termination {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some τ) :
    ∃ f0, ∀ fuel ≥ f0, ∀ ffi w h, evalFuel fuel prog ffi w h env e ≠ .outOfFuel := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, _, hev⟩
  refine ⟨f0, ?_⟩
  intro fuel hf ffi w h hcon
  have hok := (hev fuel hf ffi w h).1
  rw [hok] at hcon
  cases hcon

/--
  Theorem 3 (Purity, Referential Transparency & Heap Immutability):
  Pure Core result values are completely invariant across external worlds `w₁, w₂`, heaps `h₁, h₂`,
  and arbitrary `ffi`, leaving the heap unchanged (`h' = h`).
-/
theorem soundness_purity {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some τ) :
    ∃ v f0, ∀ fuel ≥ f0, ∀ ffi w1 w2 h1 h2,
      evalFuel fuel prog ffi w1 h1 env e = .ok v h1 ∧
      evalFuel fuel prog ffi w2 h2 env e = .ok v h2 := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, _, hev⟩
  refine ⟨v, f0, ?_⟩
  intro fuel hf ffi w1 w2 h1 h2
  exact ⟨(hev fuel hf ffi w1 h1).1, (hev fuel hf ffi w2 h2).1⟩

/--
  Theorem 4 (Brand / Refinement Type Soundness):
  Any expression type-checked at `.brand name` evaluates to `.vBrand name raw` whose schema
  predicate `decl.pred` holds (`= .vBool true`) on `raw`.
-/
theorem soundness_brand_refinement {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {name : String}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some (.brand name)) :
    ∃ decl rest raw f0 fPred,
      lookupSchemaWithRest prog.schemas name = some (decl, rest) ∧
      ValHasType prog rest raw decl.baseTy ∧
      (∀ f ≥ fPred, ∀ ffi w h, evalFuel f prog ffi w h [(decl.param, raw)] decl.pred = .ok (.vBool true) h) ∧
      ∀ fuel ≥ f0, ∀ ffi w h, evalFuel fuel prog ffi w h env e = .ok (.vBrand name raw) h := by
  rcases checkProgram_sound prog hchk with ⟨hndS, hbtS, hss, hndF, hfc, _⟩
  have he' : checkExpr .core { schemas := prog.schemas, ffis := prog.ffis, funcs := prog.funcs } Γ e = some (.brand name) := he
  rcases checkExpr_core_sound prog hndS hbtS (schemaSuffix_refl prog.schemas) hss
      hfc (Or.inr ⟨hndF, funcSuffix_refl prog.funcs, rfl⟩) prog.ffis Γ env e (.brand name) henv he' with
    ⟨v, f0, hv, hev⟩
  rcases (valHasType_brand_iff).mp hv with ⟨decl, rest, raw, hwr, rfl, hraw, fPred, hpred⟩
  exact ⟨decl, rest, raw, f0, fPred, hwr, hraw, hpred, hev⟩

/--
  Theorem 5 (Exhaustive Switch Guarantee):
  For any `.switch scrut cases` accepted by `checkExpr .core`, the scrutinee evaluates to an ADT
  `.vAdt tag payload` that ALWAYS matches a branch in `cases`.
-/
theorem soundness_switch_exhaustive {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {scrut : Expr} {cases : List (String × String × Expr)} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ (.switch scrut cases) = some τ) :
    ∃ tag payload binder body v f0,
      lookupAssoc cases tag = some (binder, body) ∧
      (∀ fuel ≥ f0, ∀ ffi w h,
        evalFuel fuel prog ffi w h env scrut = .ok (.vAdt tag payload) h ∧
        evalFuel fuel prog ffi w h env (.switch scrut cases) = .ok v h) := by
  rcases checkProgram_sound prog hchk with ⟨hndS, hbtS, hss, hndF, hfc, _⟩
  have he' : checkExpr .core { schemas := prog.schemas, ffis := prog.ffis, funcs := prog.funcs } Γ (.switch scrut cases) = some τ := he
  have hbase := checkExpr_core_sound prog hndS hbtS (schemaSuffix_refl prog.schemas) hss
    hfc (Or.inr ⟨hndF, funcSuffix_refl prog.funcs, rfl⟩) prog.ffis Γ env (.switch scrut cases) τ henv he'
  rcases hbase with ⟨v, fSw, hv, heSw⟩
  simp only [checkExpr] at he
  cases hs : checkExpr .core prog Γ scrut with
  | none => simp [hs] at he
  | some scrutTy =>
      cases scrutTy with
      | adt variants =>
          have hscrut := checkExpr_core_sound prog hndS hbtS (schemaSuffix_refl prog.schemas) hss
            hfc (Or.inr ⟨hndF, funcSuffix_refl prog.funcs, rfl⟩) prog.ffis Γ env scrut (.adt variants) henv hs
          rcases hscrut with ⟨vs, fSc, hvs, heSc⟩
          rcases (valHasType_adt_iff).mp hvs with ⟨tag, payload, payloadTy, rfl, hluV, _⟩
          simp only [hs] at he
          cases cases with
          | nil => simp [checkSwitchBody] at he
          | cons c0 rest =>
              rcases c0 with ⟨t0, b0, e0⟩
              simp only [checkSwitchBody] at he
              split at he
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                have hallC := hcond.2
                rw [List.all_eq_true] at hallC
                have hhasC := hallC (tag, payloadTy) (lookupAssoc_some_mem hluV)
                cases hluC : lookupAssoc ((t0, b0, e0) :: rest) tag with
                | none => simp [hasKey, hluC] at hhasC
                | some p =>
                    rcases p with ⟨binder, body⟩
                    refine ⟨tag, payload, binder, body, v, max fSc fSw, hluC, ?_⟩
                    intro fuel hf ffi w h
                    exact ⟨heSc fuel (by omega) ffi w h, heSw fuel (by omega) ffi w h⟩
              · simp at he
      | int | str | bool | unit | list _ | record _ | result _ _ | effect _ _ | brand _ =>
          simp [hs] at he

/-! ## Headline Theorems 9–11 (Layer Non-Interference, Shell Effect Safety & Effect Monad Laws) -/

/--
  Theorem 9 (Core ↔ FFI Non-Interference):
  Even when `ffi1` and `ffi2` are COMPLETELY ARBITRARY (potentially buggy, throwing, or divergent),
  evaluating any `Layer.core`-checked expression produces the exact same value and leaves heaps unchanged.
-/
theorem soundness_core_ffi_noninterference {prog : Program} (hchk : checkProgram prog = true)
    {Γ : TyEnv} {env : Env} {e : Expr} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .core prog Γ e = some τ) :
    ∃ v f0, ∀ fuel ≥ f0, ∀ (ffi1 ffi2 : FfiImpl) w1 w2 h1 h2,
      evalFuel fuel prog ffi1 w1 h1 env e = .ok v h1 ∧
      evalFuel fuel prog ffi2 w2 h2 env e = .ok v h2 := by
  rcases soundness_no_stuck_no_throw hchk henv he with ⟨v, f0, _, hev⟩
  refine ⟨v, f0, ?_⟩
  intro fuel hf ffi1 ffi2 w1 w2 h1 h2
  exact ⟨(hev fuel hf ffi1 w1 h1).1, (hev fuel hf ffi2 w2 h2).1⟩

/--
  Theorem 10 (Shell / Effect / FFI Safety & Brand Preservation):
  Under any `FfiWellTyped prog ffi`, any expression checked in `Layer.shell` terminates cleanly
  with a semantically well-typed result (including `.effect` outcomes and verified Brand predicates).
-/
theorem soundness_shell_effect_safety {prog : Program} (hchk : checkProgram prog = true)
    {ffi : FfiImpl} (hffi : FfiWellTyped prog ffi)
    {Γ : TyEnv} {env : Env} {e : Expr} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .shell prog Γ e = some τ) :
    ∀ w h, ∃ v h' f0,
      ValHasType prog prog.schemas v τ ∧
      ∀ fuel ≥ f0,
        evalFuel fuel prog ffi w h env e = .ok v h' ∧
        evalFuel fuel prog ffi w h env e ≠ .stuck ∧
        evalFuel fuel prog ffi w h env e ≠ .outOfFuel ∧
        ∀ msg h'', evalFuel fuel prog ffi w h env e ≠ .thrown msg h'' := by
  rcases checkProgram_sound prog hchk with ⟨hndS, hbtS, hss, hndF, hfc, hchkF⟩
  have hfs := checkFuncs_shell_sound prog ffi hffi hndS hbtS hss hndF hfc prog.funcs (funcSuffix_refl prog.funcs) hchkF
  intro w h
  rcases checkExpr_shell_sound prog ffi hffi hndS hbtS hss hndF (funcSuffix_refl prog.funcs) hfs
      Γ env e τ henv he w h with ⟨v, h', f0, hv, hev⟩
  refine ⟨v, h', f0, hv, ?_⟩
  intro fuel hf
  have hok := hev fuel hf
  refine ⟨hok, ?_, ?_, ?_⟩
  · rw [hok]; intro hcon; cases hcon
  · rw [hok]; intro hcon; cases hcon
  · intro msg h'' hcon; rw [hok] at hcon; cases hcon

private theorem evalFuel_succ_var (k : Nat) (prog : Program) (ffi : FfiImpl) (w : ExtWorld) (h : Heap)
    (env : Env) (x : String) :
    evalFuel (k + 1) prog ffi w h env (.var x) =
      match lookupAssoc env x with
      | some v => .ok v h
      | none => .stuck := rfl

private theorem evalFuel_succ_letConst (k : Nat) (prog : Program) (ffi : FfiImpl) (w : ExtWorld) (h : Heap)
    (env : Env) (x : String) (ty : Ty) (rhs body : Expr) :
    evalFuel (k + 1) prog ffi w h env (.letConst x ty rhs body) =
      match evalFuel k prog ffi w h env rhs with
      | .ok v h1 => evalFuel k prog ffi w h1 ((x, v) :: env) body
      | .thrown msg h1 => .thrown msg h1
      | .stuck => .stuck
      | .outOfFuel => .outOfFuel := rfl

private theorem evalFuel_succ_effectSucceed (k : Nat) (prog : Program) (ffi : FfiImpl) (w : ExtWorld)
    (h : Heap) (env : Env) (val : Expr) (errTy : Ty) :
    evalFuel (k + 1) prog ffi w h env (.effectSucceed val errTy) =
      match evalFuel k prog ffi w h env val with
      | .ok v h1 => .ok (.vEffOk v) h1
      | .thrown msg h1 => .thrown msg h1
      | .stuck => .stuck
      | .outOfFuel => .outOfFuel := rfl

private theorem evalFuel_succ_effectBind (k : Nat) (prog : Program) (ffi : FfiImpl) (w : ExtWorld)
    (h : Heap) (env : Env) (eff : Expr) (x : String) (cont : Expr) :
    evalFuel (k + 1) prog ffi w h env (.effectBind eff x cont) =
      match evalFuel k prog ffi w h env eff with
      | .ok (.vEffOk v) h1 => evalFuel k prog ffi w h1 ((x, v) :: env) cont
      | .ok (.vEffFail eVal) h1 => .ok (.vEffFail eVal) h1
      | .ok _ _ => .stuck
      | .thrown msg h1 => .thrown msg h1
      | .stuck => .stuck
      | .outOfFuel => .outOfFuel := rfl

/--
  Theorem 11a (Effect Monad Left Identity):
  `Effect.flatMap(Effect.succeed(e), x => cont)` evaluates identically (exact same value and final heap)
  to `const x = e; cont`.
-/
theorem soundness_effect_monad_left_id {prog : Program} (hchk : checkProgram prog = true)
    {ffi : FfiImpl} (hffi : FfiWellTyped prog ffi)
    {Γ : TyEnv} {env : Env} {e cont : Expr} {x : String} {errTy : Ty} {okTy : Ty} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .shell prog Γ (.effectBind (.effectSucceed e errTy) x cont) = some τ) :
    ∀ w h, ∃ v h' f0,
      ValHasType prog prog.schemas v τ ∧
      ∀ fuel ≥ f0,
        evalFuel fuel prog ffi w h env (.effectBind (.effectSucceed e errTy) x cont) = .ok v h' ∧
        evalFuel fuel prog ffi w h env (.letConst x okTy e cont) = .ok v h' := by
  rcases checkProgram_sound prog hchk with ⟨hndS, hbtS, hss, hndF, hfc, hchkF⟩
  have hfs := checkFuncs_shell_sound prog ffi hffi hndS hbtS hss hndF hfc prog.funcs (funcSuffix_refl prog.funcs) hchkF
  simp only [checkExpr] at he
  cases hce : checkTy true prog.schemas errTy with
  | false => simp [hce] at he
  | true =>
      simp only [hce, ↓reduceIte] at he
      cases hv : checkExpr .shell prog Γ e with
      | none => simp [hv] at he
      | some aTy =>
          simp only [hv] at he
          cases hcont : checkExpr .shell prog ((x, aTy) :: Γ) cont with
          | none => simp [hcont] at he
          | some contTy =>
              cases contTy with
              | effect bTy eTy2 =>
                  simp only [hcont] at he
                  split at he
                  · rename_i heq
                    simp only [beq_iff_eq] at heq; subst eTy2; cases he
                    intro w h
                    rcases checkExpr_shell_sound prog ffi hffi hndS hbtS hss hndF (funcSuffix_refl prog.funcs) hfs
                        Γ env e aTy henv hv w h with ⟨ve, h1, f1, hve, hee⟩
                    have henvC : EnvHasType prog prog.schemas ((x, ve) :: env) ((x, aTy) :: Γ) :=
                      envHasType_cons henv hve
                    rcases checkExpr_shell_sound prog ffi hffi hndS hbtS hss hndF (funcSuffix_refl prog.funcs) hfs
                        ((x, aTy) :: Γ) ((x, ve) :: env) cont (.effect bTy errTy) henvC hcont w h1 with
                      ⟨vr, h2, f2, hvr, her⟩
                    refine ⟨vr, h2, max f1 f2 + 2, hvr, ?_⟩
                    intro fuel hf
                    cases fuel with
                    | zero => omega
                    | succ f_1 =>
                        cases f_1 with
                        | zero => omega
                        | succ m =>
                            constructor
                            · rw [evalFuel_succ_effectBind, evalFuel_succ_effectSucceed, hee m (by omega)]
                              exact her (m + 1) (by omega)
                            · rw [evalFuel_succ_letConst, hee (m + 1) (by omega)]
                              exact her (m + 1) (by omega)
                  · simp at he
              | int | str | bool | unit | list _ | record _ | adt _ | result _ _ | brand _ =>
                  simp [hcont] at he

/--
  Theorem 11b (Effect Monad Right Identity):
  `Effect.flatMap(eff, x => Effect.succeed(x))` evaluates identically (exact same value and final heap)
  to `eff`.
-/
theorem soundness_effect_monad_right_id {prog : Program} (hchk : checkProgram prog = true)
    {ffi : FfiImpl} (hffi : FfiWellTyped prog ffi)
    {Γ : TyEnv} {env : Env} {eff : Expr} {x : String} {errTy : Ty} {τ : Ty}
    (henv : EnvHasType prog prog.schemas env Γ)
    (he : checkExpr .shell prog Γ (.effectBind eff x (.effectSucceed (.var x) errTy)) = some τ) :
    ∀ w h, ∃ v h' f0,
      ValHasType prog prog.schemas v τ ∧
      ∀ fuel ≥ f0,
        evalFuel fuel prog ffi w h env (.effectBind eff x (.effectSucceed (.var x) errTy)) = .ok v h' ∧
        evalFuel fuel prog ffi w h env eff = .ok v h' := by
  rcases checkProgram_sound prog hchk with ⟨hndS, hbtS, hss, hndF, hfc, hchkF⟩
  have hfs := checkFuncs_shell_sound prog ffi hffi hndS hbtS hss hndF hfc prog.funcs (funcSuffix_refl prog.funcs) hchkF
  simp only [checkExpr] at he
  cases heff : checkExpr .shell prog Γ eff with
  | none => simp [heff] at he
  | some effTy =>
      cases effTy with
      | effect aTy eTy1 =>
          simp only [heff] at he
          cases hce : checkTy true prog.schemas errTy with
          | false => simp [hce] at he
          | true =>
              simp only [hce, ↓reduceIte, lookupAssoc_cons_eq] at he
              split at he
              · rename_i heq
                simp only [beq_iff_eq] at heq; subst errTy; cases he
                intro w h
                rcases checkExpr_shell_sound prog ffi hffi hndS hbtS hss hndF (funcSuffix_refl prog.funcs) hfs
                    Γ env eff (.effect aTy eTy1) henv heff w h with ⟨ve, h1, f1, hve, hee⟩
                refine ⟨ve, h1, f1 + 3, hve, ?_⟩
                intro fuel hf
                cases fuel with
                | zero => omega
                | succ f_1 =>
                    cases f_1 with
                    | zero => omega
                    | succ f_2 =>
                        cases f_2 with
                        | zero => omega
                        | succ m =>
                            rcases (valHasType_effect_iff).mp hve with ⟨v, rfl, _⟩ | ⟨ev, rfl, _⟩
                            · constructor
                              · rw [evalFuel_succ_effectBind, hee (m + 2) (by omega)]
                                dsimp only
                                rw [show m + 2 = (m + 1) + 1 from rfl, evalFuel_succ_effectSucceed,
                                    evalFuel_succ_var, lookupAssoc_cons_eq]
                              · exact hee (m + 3) (by omega)
                            · constructor
                              · rw [evalFuel_succ_effectBind, hee (m + 2) (by omega)]
                              · exact hee (m + 3) (by omega)
              · simp at he
      | int | str | bool | unit | list _ | record _ | adt _ | result _ _ | brand _ =>
          simp [heff] at he

end SoundTs
