/-
  SoundTs.Checker — Subtyping-Aware, Layer-Isolated Decidable Type & Safety Checker
-/
import SoundTs.Syntax
import SoundTs.Semantics

namespace SoundTs

abbrev TyEnv := List (String × Ty)

def allowEffectOfLayer : Layer → Bool
  | .core => false
  | .shell => true

/-! ## Decidable Type Well-Formedness (`checkDataTy` and `checkTy`) -/

mutual
  /-- Serialisable data types allowed across external FFI boundaries (forbids `.effect` and `.fn`). -/
  def checkDataTy (schemas : List SchemaDecl) : Ty → Bool
    | .int | .safeInt | .str | .bool | .unit => true
    | .list elem | .option elem => checkDataTy schemas elem
    | .record fields => noDupKeys fields && checkDataTyFields schemas fields
    | .adt variants => !variants.isEmpty && noDupKeys variants && checkDataTyFields schemas variants
    | .result okTy errTy => checkDataTy schemas okTy && checkDataTy schemas errTy
    | .effect _ _ | .fn _ _ _ => false
    | .brand name => hasSchemaName schemas name

  def checkDataTyFields (schemas : List SchemaDecl) : List (String × Ty) → Bool
    | [] => true
    | (_, t) :: rest => checkDataTy schemas t && checkDataTyFields schemas rest
end

mutual
  /--
    Verify a `Ty` has unique record/adt keys, non-empty ADTs, and only declared Brand names.
    When `allowEffect = false` (`Layer.core`), `.effect` and `.fn true` types are forbidden.
  -/
  def checkTy (allowEffect : Bool) (schemas : List SchemaDecl) : Ty → Bool
    | .int | .safeInt | .str | .bool | .unit => true
    | .list elem | .option elem => checkTy allowEffect schemas elem
    | .record fields => noDupKeys fields && checkTyFields allowEffect schemas fields
    | .adt variants => !variants.isEmpty && noDupKeys variants && checkTyFields allowEffect schemas variants
    | .result okTy errTy => checkTy allowEffect schemas okTy && checkTy allowEffect schemas errTy
    | .effect okTy errTy => allowEffect && checkTy allowEffect schemas okTy && checkTy allowEffect schemas errTy
    | .fn isShell params retTy =>
        (!isShell || allowEffect) &&
        checkTyList (allowEffect && isShell) schemas params &&
        checkTy (allowEffect && isShell) schemas retTy
    | .brand name => hasSchemaName schemas name

  def checkTyFields (allowEffect : Bool) (schemas : List SchemaDecl) : List (String × Ty) → Bool
    | [] => true
    | (_, t) :: rest => checkTy allowEffect schemas t && checkTyFields allowEffect schemas rest

  def checkTyList (allowEffect : Bool) (schemas : List SchemaDecl) : List Ty → Bool
    | [] => true
    | t :: rest => checkTy allowEffect schemas t && checkTyList allowEffect schemas rest
end

theorem checkTyFields_mem {allowEffect : Bool} {schemas : List SchemaDecl} {fs : List (String × Ty)}
    (h : checkTyFields allowEffect schemas fs = true) {k : String} {t : Ty} (hmem : (k, t) ∈ fs) :
    checkTy allowEffect schemas t = true := by
  induction fs with
  | nil => simp at hmem
  | cons hd tl ih =>
      rcases hd with ⟨k', t'⟩
      simp [checkTyFields] at h
      rw [List.mem_cons] at hmem
      rcases hmem with heq | htl
      · cases heq
        exact h.1
      · exact ih h.2 htl

theorem checkTyList_mem {allowEffect : Bool} {schemas : List SchemaDecl} {ts : List Ty}
    (h : checkTyList allowEffect schemas ts = true) {t : Ty} (hmem : t ∈ ts) :
    checkTy allowEffect schemas t = true := by
  induction ts with
  | nil => simp at hmem
  | cons hd tl ih =>
      simp [checkTyList] at h
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · exact h.1
      · exact ih h.2 htl

mutual
  theorem checkDataTy_to_checkTy (allowEffect : Bool) (schemas : List SchemaDecl) :
      ∀ (τ : Ty), checkDataTy schemas τ = true → checkTy allowEffect schemas τ = true
    | .int, h | .safeInt, h | .str, h | .bool, h | .unit, h | .brand _, h => by
        simp only [checkDataTy, checkTy] at h ⊢ <;> exact h
    | .list elem, h | .option elem, h => by
        simp only [checkDataTy, checkTy] at h ⊢
        exact checkDataTy_to_checkTy allowEffect schemas elem h
    | .record fs, h | .adt fs, h => by
        simp only [checkDataTy, checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, checkDataTyFields_to_checkTyFields allowEffect schemas fs h.2⟩
    | .result o e, h => by
        simp only [checkDataTy, checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨checkDataTy_to_checkTy allowEffect schemas o h.1,
               checkDataTy_to_checkTy allowEffect schemas e h.2⟩
    | .effect _ _, h | .fn _ _ _, h => by simp [checkDataTy] at h
  termination_by τ _ => τ.size
  decreasing_by
    all_goals (simp [Ty.size] <;> omega)

  theorem checkDataTyFields_to_checkTyFields (allowEffect : Bool) (schemas : List SchemaDecl) :
      ∀ (fs : List (String × Ty)), checkDataTyFields schemas fs = true → checkTyFields allowEffect schemas fs = true
    | [], _ => by simp [checkTyFields]
    | (_, t) :: rest, h => by
        simp only [checkDataTyFields, checkTyFields, Bool.and_eq_true] at h ⊢
        exact ⟨checkDataTy_to_checkTy allowEffect schemas t h.1,
               checkDataTyFields_to_checkTyFields allowEffect schemas rest h.2⟩
  termination_by fs _ => Ty.fieldsSize fs
  decreasing_by
    all_goals (simp [Ty.fieldsSize] <;> omega)
end

mutual
  /-- Extending `schemas` preserves `checkTy` monotonicity. -/
  theorem checkTy_cons (allowEffect : Bool) (s : SchemaDecl) (ss : List SchemaDecl) :
      ∀ (τ : Ty), checkTy allowEffect ss τ = true → checkTy allowEffect (s :: ss) τ = true
    | .int, _ | .safeInt, _ | .str, _ | .bool, _ | .unit, _ => by simp [checkTy]
    | .list elem, h | .option elem, h => by
        simp only [checkTy] at h ⊢
        exact checkTy_cons allowEffect s ss elem h
    | .record fields, h | .adt fields, h => by
        simp only [checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, checkTyFields_cons allowEffect s ss fields h.2⟩
    | .result okTy errTy, h => by
        simp only [checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨checkTy_cons allowEffect s ss okTy h.1, checkTy_cons allowEffect s ss errTy h.2⟩
    | .effect okTy errTy, h => by
        simp only [checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, checkTy_cons allowEffect s ss okTy h.1.2⟩, checkTy_cons allowEffect s ss errTy h.2⟩
    | .fn isShell ps retTy, h => by
        simp only [checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, checkTyList_cons (allowEffect && isShell) s ss ps h.1.2⟩,
               checkTy_cons (allowEffect && isShell) s ss retTy h.2⟩
    | .brand name, h => by
        simp only [checkTy, hasSchemaName] at h ⊢
        cases hlu : lookupSchema ss name with
        | none => simp [hlu] at h
        | some _ =>
            by_cases heq : s.name = name
            · simp [lookupSchema, lookupSchemaWithRest, heq]
            · simp [lookupSchema, lookupSchemaWithRest, heq] at h ⊢
              exact h
  termination_by τ _ => τ.size
  decreasing_by
    all_goals (simp [Ty.size] <;> omega)

  theorem checkTyFields_cons (allowEffect : Bool) (s : SchemaDecl) (ss : List SchemaDecl) :
      ∀ (fs : List (String × Ty)), checkTyFields allowEffect ss fs = true → checkTyFields allowEffect (s :: ss) fs = true
    | [], _ => by simp [checkTyFields]
    | (_, t) :: tl, h => by
        simp only [checkTyFields, Bool.and_eq_true] at h ⊢
        exact ⟨checkTy_cons allowEffect s ss t h.1, checkTyFields_cons allowEffect s ss tl h.2⟩
  termination_by fs _ => Ty.fieldsSize fs
  decreasing_by
    all_goals (simp [Ty.fieldsSize] <;> omega)

  theorem checkTyList_cons (allowEffect : Bool) (s : SchemaDecl) (ss : List SchemaDecl) :
      ∀ (ts : List Ty), checkTyList allowEffect ss ts = true → checkTyList allowEffect (s :: ss) ts = true
    | [], _ => by simp [checkTyList]
    | t :: tl, h => by
        simp only [checkTyList, Bool.and_eq_true] at h ⊢
        exact ⟨checkTy_cons allowEffect s ss t h.1, checkTyList_cons allowEffect s ss tl h.2⟩
  termination_by ts _ => Ty.listSize ts
  decreasing_by
    all_goals (simp [Ty.listSize] <;> omega)
end

mutual
  /-- Any pure `core` type (`checkTy false`) is also valid in `shell` (`checkTy true`). -/
  theorem checkTy_core_to_shell (ss : List SchemaDecl) :
      ∀ (τ : Ty), checkTy false ss τ = true → checkTy true ss τ = true
    | .int, h | .safeInt, h | .str, h | .bool, h | .unit, h | .brand _, h => by
        simp only [checkTy] at h ⊢ <;> exact h
    | .list elem, h | .option elem, h => by
        simp only [checkTy] at h ⊢
        exact checkTy_core_to_shell ss elem h
    | .record fields, h | .adt fields, h => by
        simp only [checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, checkTyFields_core_to_shell ss fields h.2⟩
    | .result okTy errTy, h => by
        simp only [checkTy, Bool.and_eq_true] at h ⊢
        exact ⟨checkTy_core_to_shell ss okTy h.1, checkTy_core_to_shell ss errTy h.2⟩
    | .fn isShell ps retTy, h => by
        cases isShell with
        | true => simp [checkTy] at h
        | false =>
            simp only [checkTy, Bool.and_false, Bool.and_self, Bool.and_eq_true] at h ⊢
            exact ⟨⟨rfl, h.1.2⟩, h.2⟩
    | .effect _ _, h => by simp [checkTy] at h
  termination_by τ _ => τ.size
  decreasing_by
    all_goals (simp [Ty.size] <;> omega)

  theorem checkTyFields_core_to_shell (ss : List SchemaDecl) :
      ∀ (fs : List (String × Ty)), checkTyFields false ss fs = true → checkTyFields true ss fs = true
    | [], _ => by simp [checkTyFields]
    | (_, t) :: tl, h => by
        simp only [checkTyFields, Bool.and_eq_true] at h ⊢
        exact ⟨checkTy_core_to_shell ss t h.1, checkTyFields_core_to_shell ss tl h.2⟩
  termination_by fs _ => Ty.fieldsSize fs
  decreasing_by
    all_goals (simp [Ty.fieldsSize] <;> omega)
end

/-! ## Unary / Binary operator typing -/

def checkUnOp (op : UnOp) (argTy : Ty) : Option Ty :=
  match op, argTy with
  | .negInt, .int => some .int
  | .negSafeInt, .safeInt => some .safeInt
  | .safeIntToInt, .safeInt => some .int
  | .notBool, .bool => some .bool
  | .strLen, .str => some .int
  | _, _ => none

def checkBinOp (op : BinOp) (lhsTy rhsTy : Ty) : Option Ty :=
  match op, lhsTy, rhsTy with
  | .add, .int, .int => some .int
  | .sub, .int, .int => some .int
  | .mul, .int, .int => some .int
  | .strConcat, .str, .str => some .str
  | .eqInt, .int, .int => some .bool
  | .eqStr, .str, .str => some .bool
  | .eqBool, .bool, .bool => some .bool
  | .ltInt, .int, .int => some .bool
  | .andBool, .bool, .bool => some .bool
  | .orBool, .bool, .bool => some .bool
  | .safeDiv, .int, .int => some (.result .int .str)
  | .safeAdd, .safeInt, .safeInt => some (.result .safeInt .str)
  | .safeSub, .safeInt, .safeInt => some (.result .safeInt .str)
  | .safeMul, .safeInt, .safeInt => some (.result .safeInt .str)
  | .safeDiv53, .safeInt, .safeInt => some (.result .safeInt .str)
  | .eqSafeInt, .safeInt, .safeInt => some .bool
  | .ltSafeInt, .safeInt, .safeInt => some .bool
  | _, _, _ => none

def joinSubTy (t1 t2 : Ty) : Option Ty :=
  if subTy t1 t2 then some t2 else if subTy t2 t1 then some t1 else none

theorem joinSubTy_sub {t1 t2 m : Ty} (h : joinSubTy t1 t2 = some m) :
    subTy t1 m = true ∧ subTy t2 m = true := by
  unfold joinSubTy at h
  split at h
  · rename_i h12; cases h; exact ⟨h12, subTy_refl t2⟩
  · split at h
    · rename_i h21; cases h; exact ⟨subTy_refl t1, h21⟩
    · cases h

/-! ## Layer-Aware Subtyping Type Checker (`checkExpr`) -/

mutual
  def checkExpr (layer : Layer) (prog : Program) (Γ : TyEnv) (e : Expr) : Option Ty :=
    match e with
    | .intLit _ => some .int
    | .safeIntLit n => if inSafeIntRange n then some .safeInt else none
    | .strLit _ => some .str
    | .boolLit _ => some .bool
    | .unitLit => some .unit
    | .var x => lookupAssoc Γ x
    | .letConst x annTy rhs body =>
        if checkTy (allowEffectOfLayer layer) prog.schemas annTy then
          match checkExpr layer prog Γ rhs with
          | some rhsTy =>
              if subTy rhsTy annTy then checkExpr layer prog ((x, annTy) :: Γ) body
              else none
          | none => none
        else none
    | .unOp op arg =>
        match checkExpr layer prog Γ arg with
        | some argTy => checkUnOp op argTy
        | none => none
    | .binOp op lhs rhs =>
        match checkExpr layer prog Γ lhs, checkExpr layer prog Γ rhs with
        | some lTy, some rTy => checkBinOp op lTy rTy
        | _, _ => none
    | .intToSafeInt arg =>
        match checkExpr layer prog Γ arg with
        | some .int => some (.result .safeInt .str)
        | _ => none
    | .ifElse cond thenBr elseBr =>
        match checkExpr layer prog Γ cond with
        | some .bool =>
            match checkExpr layer prog Γ thenBr, checkExpr layer prog Γ elseBr with
            | some t1, some t2 => joinSubTy t1 t2
            | _, _ => none
        | _ => none
    | .recordLit fields =>
        if noDupKeys fields then
          match checkRecordFields layer prog Γ fields with
          | some ftys => some (.record ftys)
          | none => none
        else none
    | .fieldGet target field =>
        match checkExpr layer prog Γ target with
        | some (.record ftys) => lookupAssoc ftys field
        | _ => none
    | .adtCtor tag payload adtTy =>
        if checkTy (allowEffectOfLayer layer) prog.schemas adtTy then
          match adtTy with
          | .adt variants =>
              match lookupAssoc variants tag, checkExpr layer prog Γ payload with
              | some payloadTy, some actualTy =>
                  if subTy actualTy payloadTy then some adtTy else none
              | _, _ => none
          | _ => none
        else none
    | .switch scrut cases =>
        match checkExpr layer prog Γ scrut with
        | some (.adt variants) => checkSwitchBody layer prog Γ variants cases
        | _ => none
    | .optNone elemTy =>
        if checkTy (allowEffectOfLayer layer) prog.schemas elemTy then some (.option elemTy) else none
    | .optSome val =>
        match checkExpr layer prog Γ val with
        | some vTy => some (.option vTy)
        | none => none
    | .matchOpt scrut someVar someBr noneBr =>
        match checkExpr layer prog Γ scrut with
        | some (.option elemTy) =>
            match checkExpr layer prog ((someVar, elemTy) :: Γ) someBr,
                  checkExpr layer prog Γ noneBr with
            | some t1, some t2 => joinSubTy t1 t2
            | _, _ => none
        | _ => none
    | .ok val errTy =>
        if checkTy (allowEffectOfLayer layer) prog.schemas errTy then
          match checkExpr layer prog Γ val with
          | some okTy => some (.result okTy errTy)
          | none => none
        else none
    | .err val okTy =>
        if checkTy (allowEffectOfLayer layer) prog.schemas okTy then
          match checkExpr layer prog Γ val with
          | some errTy => some (.result okTy errTy)
          | none => none
        else none
    | .matchResult scrut okVar okBr errVar errBr =>
        match checkExpr layer prog Γ scrut with
        | some (.result okTy errTy) =>
            match checkExpr layer prog ((okVar, okTy) :: Γ) okBr,
                  checkExpr layer prog ((errVar, errTy) :: Γ) errBr with
            | some t1, some t2 => joinSubTy t1 t2
            | _, _ => none
        | _ => none
    | .schemaDecode schemaName raw =>
        match lookupSchema prog.schemas schemaName, checkExpr layer prog Γ raw with
        | some decl, some rawTy =>
            if subTy rawTy decl.baseTy then some (.result (.brand schemaName) .str) else none
        | _, _ => none
    | .brandUnwrap target =>
        match checkExpr layer prog Γ target with
        | some (.brand schemaName) =>
            match lookupSchema prog.schemas schemaName with
            | some decl => some decl.baseTy
            | none => none
        | _ => none
    | .listLit elemTy elems =>
        if checkTy (allowEffectOfLayer layer) prog.schemas elemTy then
          if checkListElems layer prog Γ elemTy elems then some (.list elemTy) else none
        else none
    | .listMap xs elemVar body =>
        match checkExpr layer prog Γ xs with
        | some (.list elemTy) =>
            match checkExpr layer prog ((elemVar, elemTy) :: Γ) body with
            | some outTy => some (.list outTy)
            | none => none
        | _ => none
    | .listFilter xs elemVar pred =>
        match checkExpr layer prog Γ xs with
        | some (.list elemTy) =>
            match checkExpr layer prog ((elemVar, elemTy) :: Γ) pred with
            | some .bool => some (.list elemTy)
            | _ => none
        | _ => none
    | .listReduce xs init accVar elemVar body =>
        match checkExpr layer prog Γ xs, checkExpr layer prog Γ init with
        | some (.list elemTy), some accTy =>
            match checkExpr layer prog ((elemVar, elemTy) :: (accVar, accTy) :: Γ) body with
            | some nextTy => if subTy nextTy accTy then some accTy else none
            | none => none
        | _, _ => none
    | .callFunc fnName args =>
        match lookupFunc prog.funcs fnName with
        | some f =>
            let layerAllowed := match layer, f.layer with | .core, .shell => false | _, _ => true
            if layerAllowed && checkArgList layer prog Γ args f.params then some f.retTy else none
        | none => none
    | .lam isShell params retTy body =>
        if layer == .core && isShell then none
        else
          let lamLayer := if isShell then Layer.shell else Layer.core
          let allowEff := allowEffectOfLayer lamLayer
          if noDupKeys params && params.all (fun p => checkTy allowEff prog.schemas p.2) &&
              checkTy allowEff prog.schemas retTy then
            let lamProg : Program := if isShell then prog else { schemas := prog.schemas, ffis := [], funcs := prog.funcs }
            match checkExpr lamLayer lamProg (params ++ Γ) body with
            | some bodyTy =>
                if subTy bodyTy retTy then some (.fn isShell (params.map Prod.snd) retTy)
                else none
            | none => none
          else none
    | .callClosure callee args =>
        match checkExpr layer prog Γ callee with
        | some (.fn isShell paramTys retTy) =>
            let layerAllowed := match layer, isShell with | .core, true => false | _, _ => true
            if layerAllowed && checkArgTypes layer prog Γ args paramTys then some retTy else none
        | _ => none
    -- Effect & FFI Shell constructs (forbidden in `.core`)
    | .effectSucceed val errTy =>
        match layer with
        | .core => none
        | .shell =>
            if checkTy true prog.schemas errTy then
              match checkExpr .shell prog Γ val with
              | some okTy => some (.effect okTy errTy)
              | none => none
            else none
    | .effectFail errExpr okTy =>
        match layer with
        | .core => none
        | .shell =>
            if checkTy true prog.schemas okTy then
              match checkExpr .shell prog Γ errExpr with
              | some errTy => some (.effect okTy errTy)
              | none => none
            else none
    | .effectBind eff varName cont =>
        match layer with
        | .core => none
        | .shell =>
            match checkExpr .shell prog Γ eff with
            | some (.effect aTy eTy1) =>
                match checkExpr .shell prog ((varName, aTy) :: Γ) cont with
                | some (.effect bTy eTy2) =>
                    if eTy1 == eTy2 then some (.effect bTy eTy1) else none
                | _ => none
            | _ => none
    | .effectCatch eff errVar handler =>
        match layer with
        | .core => none
        | .shell =>
            match checkExpr .shell prog Γ eff with
            | some (.effect aTy eTy1) =>
                match checkExpr .shell prog ((errVar, eTy1) :: Γ) handler with
                | some (.effect aTy2 eTy2) =>
                    match joinSubTy aTy aTy2 with
                    | some merged => some (.effect merged eTy2)
                    | none => none
                | _ => none
            | _ => none
    | .ffiCall ffiName args =>
        match layer with
        | .core => none
        | .shell =>
            match lookupFfi prog.ffis ffiName with
            | some d =>
                if checkArgList .shell prog Γ args d.params then some (.effect d.okTy d.errTy) else none
            | none => none
    -- All Dirty TS constructs are unconditionally rejected in all layers
    | .throwExpr _ => none
    | .whileLoop _ _ => none
    | .mutateHeap _ _ => none
    | .readHeap _ => none
    | .impureGlobal _ => none
    | .unsafeCast _ _ => none
    | .forgeBrand _ _ => none
    | .switchWithDefault _ _ _ => none
    | .uncheckedSafeIntArith _ _ _ => none

  def checkRecordFields (layer : Layer) (prog : Program) (Γ : TyEnv) :
      List (String × Expr) → Option (List (String × Ty))
    | [] => some []
    | (k, e) :: rest =>
        match checkExpr layer prog Γ e, checkRecordFields layer prog Γ rest with
        | some t, some ts => some ((k, t) :: ts)
        | _, _ => none

  def checkSwitchBody (layer : Layer) (prog : Program) (Γ : TyEnv) (variants : List (String × Ty)) :
      List (String × String × Expr) → Option Ty
    | [] => none
    | (t0, b0, e0) :: rest =>
        if !variants.isEmpty && noDupKeys variants && noDupKeys ((t0, b0, e0) :: rest) &&
            variants.all (fun v => hasKey ((t0, b0, e0) :: rest) v.1) then
          match lookupAssoc variants t0 with
          | none => none
          | some pty0 =>
              match checkExpr layer prog ((b0, pty0) :: Γ) e0 with
              | none => none
              | some resTy => checkSwitchCases layer prog Γ variants resTy rest
        else none

  def checkSwitchCases (layer : Layer) (prog : Program) (Γ : TyEnv) (variants : List (String × Ty)) :
      Ty → List (String × String × Expr) → Option Ty
    | accTy, [] => some accTy
    | accTy, (tag, binder, body) :: rest =>
        match lookupAssoc variants tag with
        | none => none
        | some payloadTy =>
            match checkExpr layer prog ((binder, payloadTy) :: Γ) body with
            | some bTy =>
                match joinSubTy accTy bTy with
                | some merged => checkSwitchCases layer prog Γ variants merged rest
                | none => none
            | none => none

  def checkListElems (layer : Layer) (prog : Program) (Γ : TyEnv) (elemTy : Ty) : List Expr → Bool
    | [] => true
    | e :: es =>
        match checkExpr layer prog Γ e with
        | some t => subTy t elemTy && checkListElems layer prog Γ elemTy es
        | none => false

  def checkArgList (layer : Layer) (prog : Program) (Γ : TyEnv) : List Expr → List (String × Ty) → Bool
    | [], [] => true
    | e :: es, (_, pTy) :: ps =>
        match checkExpr layer prog Γ e with
        | some t => subTy t pTy && checkArgList layer prog Γ es ps
        | none => false
    | _, _ => false

  def checkArgTypes (layer : Layer) (prog : Program) (Γ : TyEnv) : List Expr → List Ty → Bool
    | [], [] => true
    | e :: es, pTy :: ps =>
        match checkExpr layer prog Γ e with
        | some t => subTy t pTy && checkArgTypes layer prog Γ es ps
        | none => false
    | _, _ => false
end

/-! ## Module DAG Checkers -/

/-- Validate schema declarations in stack order (pure `core` predicates only). -/
def checkSchemas : List SchemaDecl → Bool
  | [] => true
  | s :: rest =>
      !hasSchemaName rest s.name &&
        checkDataTy rest s.baseTy &&
        (checkExpr .core { schemas := rest, ffis := [], funcs := [] } [(s.param, s.baseTy)] s.pred == some .bool) &&
        checkSchemas rest

/-- Validate FFI boundary declarations (unique names, pure serializable boundary types only). -/
def checkFfis (schemas : List SchemaDecl) : List FfiDecl → Bool
  | [] => true
  | d :: rest =>
      !hasFfiName rest d.name &&
        noDupKeys d.params &&
        d.params.all (fun p => checkDataTy schemas p.2) &&
        checkDataTy schemas d.okTy &&
        checkDataTy schemas d.errTy &&
        checkFfis schemas rest

/-- Validate function declarations in stack order with strict Core vs Shell isolation. -/
def checkFuncs (schemas : List SchemaDecl) (ffis : List FfiDecl) : List FuncDecl → Bool
  | [] => true
  | f :: rest =>
      let allowEff := allowEffectOfLayer f.layer
      let bodyProg : Program :=
        match f.layer with
        | .core => { schemas := schemas, ffis := [], funcs := rest }
        | .shell => { schemas := schemas, ffis := ffis, funcs := rest }
      let bodyOk :=
        match checkExpr f.layer bodyProg f.params f.body with
        | some bodyTy => subTy bodyTy f.retTy
        | none => false
      !hasFuncName rest f.name &&
        noDupKeys f.params &&
        f.params.all (fun p => checkTy allowEff schemas p.2) &&
        checkTy allowEff schemas f.retTy &&
        bodyOk &&
        checkFuncs schemas ffis rest

/-- Top-level layered program verifier. -/
def checkProgram (prog : Program) : Bool :=
  checkSchemas prog.schemas && checkFfis prog.schemas prog.ffis && checkFuncs prog.schemas prog.ffis prog.funcs

/-! ## PBT Coverage Checker -/

structure PbtEntry where
  targetFunc : String
  seed       : Nat
  usesMock   : Bool
  numRuns    : Nat
  inputs     : List (List Val)
  deriving Repr

abbrev PbtSuite := List PbtEntry

/-- Verify every exported function in `prog` has a mock-free, positive-run deterministic-seed PBT entry. -/
def checkPbtCoverage (prog : Program) (suite : PbtSuite) : Bool :=
  prog.funcs.all fun f =>
    !f.exported || suite.any fun entry =>
      (entry.targetFunc == f.name) && !entry.usesMock && decide (0 < entry.numRuns)

end SoundTs
