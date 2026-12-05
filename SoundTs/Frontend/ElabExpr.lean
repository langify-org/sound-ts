import SoundTs.Model.Contract
import SoundTs.Model.Effect
import SoundTs.Frontend.Ir
import SoundTs.Frontend.TypeRes
import SoundTs.Frontend.Narrow

/-!
  SoundTs/Frontend/ElabExpr.lean
  ===============================
  Frontend Layer C (imports ONLY `SoundTs.Model.Contract`, `SoundTs.Frontend.Ir`,
  `SoundTs.Frontend.TypeRes`, and `SoundTs.Frontend.Narrow`):
  - Bidirectional expression & statement elaborator (`synthExpr` / `checkExpr` / `checkStmts`)
    returning indexed `RefTerm`s so every `τ₁ → τ₂` value flow (`checkExpr`, `checkStmts`,
    function arguments, returns, typed `const` bindings, record/union construction, narrowed
    variables, and `Brand.wrap` / `Opaque.wrap`) MUST pass through the single audited
    `coerceRefTerm` / `coerceRefTermM` funnel in `SoundTs.Frontend.Narrow`.

  ZERO `Lean`, `Std`, `Ts.Cst`, `Extract`, `Elaborate`, `Verify`, `Cli`.
  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

private def bigArithOp? : String → Option (TsOp2 .big .big .big)
  | "-" => some .bigSub
  | "*" => some .bigMul
  | _   => none

private def bigCmpOp? : String → Option (TsPred2 .big .big × Bool)
  | "<"  => some (.bigLt, false)
  | "<=" => some (.bigLe, false)
  | ">"  => some (.bigLt, true)
  | ">=" => some (.bigLe, true)
  | _    => none

private def checkValidRawFields (fp : String) (fs : List (String × RawExpr)) (sp : Span) :
    ElabM { sorted : List (String × RawExpr) // sizeOf sorted = sizeOf fs } := do
  if hasDuplicateNames (fs.map (·.1)) then
    elabFail fp "E_DUPLICATE_FIELD" "Duplicate property name in object literal." sp
  for (k, _) in fs do
    checkValidFieldName fp k sp
  pure ⟨sortFields fs, sizeOf_sortFields fs⟩

mutual
  def synthExpr {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (raw : RawExpr) →
      ElabM (Σ τ : RefDataTy (projectPol brands),
        RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ)
    | .strLit s _   => pure ⟨RefDataTy.plain (.plain .str),  ⟨.lit (.str s), []⟩⟩
    | .bigLit n _   => pure ⟨RefDataTy.plain (.plain .big),  ⟨.lit (.big n), []⟩⟩
    | .boolLit b _  => pure ⟨RefDataTy.plain (.plain .bool), ⟨.litBool b, []⟩⟩
    | .undefLit sp  =>
        elabFail env.fp "E_UNDEF_NEEDS_TYPE" "'undefined' requires an expected 'T | undefined' type." sp
    | .var name sp  =>
        match ctx.lookup name with
        | some ⟨.val τ, mem⟩ => pure ⟨τ, ⟨.var mem, []⟩⟩
        | some ⟨.narrowedSingle _ _ _ origBase origRef, _⟩
        | some ⟨.narrowedSub _ _ origBase origRef, _⟩
        | some ⟨.narrowedStrLit _ origBase origRef, _⟩
        | some ⟨.narrowedStrEnum _ origBase origRef, _⟩ =>
            match ctx.lookupOrigBase name origBase with
            | some origMem => pure ⟨⟨.plain origBase, ⟨origRef, []⟩⟩, ⟨.var origMem, []⟩⟩
            | none => elabFail env.fp "E_UNKNOWN_VAR" s!"Unknown identifier '{name}'." sp
        | some ⟨.fn _ _ _, _⟩ =>
            elabFail env.fp "E_FIRST_ORDER" s!"Function '{name}' is first-order and cannot be used as a value." sp
        | _ =>
            if (lookupAssoc env.shapeScope name).isSome then
              elabFail env.fp "E_SHAPE_AS_VALUE"
                s!"Shape descriptor '{name}' cannot be used as a runtime data value in expressions." sp
            else
              elabFail env.fp "E_UNKNOWN_VAR" s!"Unknown identifier '{name}'." sp
    | .un "!" a _ => do
        let rt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) a
        let res := match rt.term with
          | .litBool b => .litBool (!b)
          | t          => .ite t (.litBool false) (.litBool true)
        pure ⟨RefDataTy.plain (.plain .bool), ⟨res, rt.obls⟩⟩
    | .un "-" a _ => do
        let rt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) a
        pure ⟨RefDataTy.plain (.plain .big), ⟨.prim1 .bigNeg rt.term, rt.obls⟩⟩
    | .un op _ sp => elabFail env.fp "E_UNSUPPORTED_OP" s!"Unsupported unary operator '{op}'." sp
    | .bin "&&" l r sp => do
        let ⟨es, _hSz⟩ := flattenAndPair l r sp
        let rt ← elabAndChainBool env octx pf ctx es
        pure ⟨RefDataTy.plain (.plain .bool), rt⟩
    | .bin "||" l r sp => do
        let ⟨es, _hSz⟩ := flattenOrPair l r sp
        let rt ← elabOrChainBool env octx pf ctx es
        pure ⟨RefDataTy.plain (.plain .bool), rt⟩
    | .bin "+" l r sp => do
        let ⟨τl, lRt⟩ ← synthExpr env octx pf ctx l
        match τl, lRt with
        | ⟨⟨true, _⟩, _⟩, _ => elabFail env.fp "E_TYPE_MISMATCH" "Cannot apply '+' to optional value." sp
        | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨lt, lObs⟩ =>
            match unwrapTransparent rb lt with
            | ⟨.str, _, ls⟩ =>
                let rRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .str)) r
                pure ⟨RefDataTy.plain (.plain .str), ⟨.prim2 .strConcat ls rRt.term, lObs ++ rRt.obls⟩⟩
            | ⟨.strEnum lits, _, le⟩ =>
                let rRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .str)) r
                pure ⟨RefDataTy.plain (.plain .str), ⟨.prim2 .strConcat (strEnumToStringTerm lits le) rRt.term, lObs ++ rRt.obls⟩⟩
            | ⟨.big, _, lb⟩ =>
                let rRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) r
                pure ⟨RefDataTy.plain (.plain .big), ⟨.prim2 .bigAdd lb rRt.term, lObs ++ rRt.obls⟩⟩
            | ⟨other, _, _⟩ =>
                elabFail env.fp "E_TYPE_MISMATCH" s!"Operator '+' requires string or bigint, got '{other.pretty}'." sp
    | .bin "===" (.undefLit _) e sp | .bin "===" e (.undefLit _) sp => do
        let rt ← synthUndefCmp env octx pf ctx e true sp
        pure ⟨RefDataTy.plain (.plain .bool), rt⟩
    | .bin "!==" (.undefLit _) e sp | .bin "!==" e (.undefLit _) sp => do
        let rt ← synthUndefCmp env octx pf ctx e false sp
        pure ⟨RefDataTy.plain (.plain .bool), rt⟩
    | .bin "===" l r sp => do
        let rt ← synthEq env octx pf ctx l r false sp
        pure ⟨RefDataTy.plain (.plain .bool), rt⟩
    | .bin "!==" l r sp => do
        let rt ← synthEq env octx pf ctx l r true sp
        pure ⟨RefDataTy.plain (.plain .bool), rt⟩
    | .bin op l r sp =>
        if let some aop := bigArithOp? op then do
          let lRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) l
          let rRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) r
          pure ⟨RefDataTy.plain (.plain .big), ⟨.prim2 aop lRt.term rRt.term, lRt.obls ++ rRt.obls⟩⟩
        else if let some (cop, flip) := bigCmpOp? op then do
          let lRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) l
          let rRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) r
          let cmpT := if flip then .pred2 cop rRt.term lRt.term else .pred2 cop lRt.term rRt.term
          pure ⟨RefDataTy.plain (.plain .bool), ⟨cmpT, lRt.obls ++ rRt.obls⟩⟩
        else elabFail env.fp "E_UNSUPPORTED_OP" s!"Unsupported binary operator '{op}'." sp
    | .obj fs sp => do
        let ⟨sorted, hSz⟩ ← checkValidRawFields env.fp fs sp
        have : sizeOf sorted < 1 + sizeOf fs + sizeOf sp := by rw [hSz]; omega
        let (⟨fields, rfs, t⟩, obs) ← synthRecordFields env octx pf ctx sorted
        pure ⟨⟨.plain (.record fields), ⟨.record rfs [], []⟩⟩, ⟨t, obs⟩⟩
    | .prop target field sp => do
        let narrowedHit? : Option (ElabM (Σ τ : RefDataTy (projectPol brands),
            RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ)) :=
          match target with
          | .var vName _ =>
              match ctx.lookup vName with
              | some ⟨.narrowedSingle disc tag rfs _ _, mem⟩ =>
                  some (
                    if field == disc then
                      pure ⟨RefDataTy.plain (.plain .str), ⟨.lit (.str tag), []⟩⟩
                    else
                      match projectRefField field rfs (.var mem) with
                      | some ⟨τ, ft⟩ => pure ⟨τ, ⟨ft, []⟩⟩
                      | none => elabFail env.fp "E_UNKNOWN_FIELD"
                          s!"Variant '{tag}' has no field '.{field}'." sp)
              | some ⟨.narrowedSub disc (vs := remVs) _ _ _, mem⟩ =>
                  some (
                    if field == disc then
                      pure ⟨RefDataTy.plain (.plain .str), ⟨readDiscriminantTerm remVs (.var mem), []⟩⟩
                    else
                      elabFail env.fp "E_UNKNOWN_FIELD"
                        s!"Cannot read property '.{field}' on union before narrowing on '.{disc}'." sp)
              | _ => none
          | _ => none
        if let some res := narrowedHit? then
          res
        else
          let ⟨τ, rt⟩ ← synthExpr env octx pf ctx target
          match τ, rt with
          | ⟨⟨true, b⟩, _⟩, _ =>
              elabFail env.fp "E_NULLABLE_DEREF"
                s!"Cannot read property '.{field}' on optional '{b.pretty} | undefined' before narrowing." sp
          | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
              match unwrapTransparent rb t with
              | ⟨.record _, .record rfs _, recT⟩ =>
                  match projectRefField field rfs recT with
                  | some ⟨fτ, ft⟩ => pure ⟨fτ, ⟨ft, obs⟩⟩
                  | none => elabFail env.fp "E_UNKNOWN_FIELD" s!"Record has no field '.{field}'." sp
              | ⟨.union disc vs, _, ut⟩ =>
                  if field == disc then
                    pure ⟨RefDataTy.plain (.plain .str), ⟨readDiscriminantTerm vs ut, obs⟩⟩
                  else
                    elabFail env.fp "E_UNKNOWN_FIELD"
                      s!"Cannot read property '.{field}' on union before narrowing on '.{disc}'." sp
              | ⟨other, _, _⟩ =>
                  elabFail env.fp "E_NOT_RECORD" s!"Cannot read property '.{field}' on '{other.pretty}'." sp
    | .ite _ _ _ sp =>
        elabFail env.fp "E_ITE_NEEDS_TYPE"
          "Ternary expression requires an expected type (return, typed const, argument, or typed field)." sp
    | .call fnName args sp =>
        match ctx.lookup fnName with
        | some ⟨.fn sig paramRefs retRef, mem⟩ => do
            let (argTerms, argObs) ← checkArgTerms env octx pf ctx paramRefs args sp
            let res := applyArgTerms (.var mem) argTerms
            let callObs : List (CallObl (projectPol brands) impTys) ←
              if octx.emitCalls then
                match lookupAssoc octx.contractScope fnName with
                | some cis =>
                    if cis.hasReq then
                      if hSig : cis.sig = sig then
                        let closedArgs := closeArgTerms octx.lc extra (hSig ▸ argTerms)
                        let cobl : CallObl (projectPol brands) impTys := {
                          callerMod     := env.modName
                          fnName        := octx.fnName
                          paramNames    := octx.paramNames
                          paramTys      := octx.paramTys
                          paramRefs     := octx.paramRefs
                          gateΓ         := extra ++ impTys
                          path          := pf
                          calleeMod     := cis.calleeMod
                          calleeDepIdx? := cis.calleeDepIdx?
                          calleeName    := cis.calleeName
                          calleeParams  := cis.sig.params
                          calleeImpTys  := cis.calleeImpTys
                          argsTerm      := argTermsToTuple closedArgs
                          calleeReq     := cis.calleeReq
                          kind          := "callRequires"
                        }
                        pure [cobl]
                      else
                        elabFail env.fp "E_CONTRACT_SIG_MISMATCH"
                          s!"Internal contract signature mismatch for '{fnName}'." sp
                    else pure []
                | none => pure []
              else pure []
            pure ⟨⟨sig.ret, retRef⟩, ⟨res, argObs ++ callObs⟩⟩
        | some ⟨.val τ, _⟩ =>
            elabFail env.fp "E_NOT_CALLABLE" s!"Value '{fnName}' of type '{τ.erased.pretty}' is not callable." sp
        | _ =>
            if env.effFnNames.contains fnName then
              elabFail env.fp (if env.inPredFn then "E_EFF_IN_PRED" else "E_EFF_IN_PURE")
                s!"Effectful function '{fnName}' cannot be called inside a pure function or refinement predicate." sp
            else if (lookupAssoc env.shapeScope fnName).isSome then
              elabFail env.fp "E_NOT_CALLABLE" s!"Shape descriptor '{fnName}' is not callable." sp
            else
              elabFail env.fp "E_UNKNOWN_FN" s!"Unknown function '{fnName}'." sp
    | .methodCall objName methName _ sp =>
        elabFail env.fp "E_SYNTAX"
          s!"Method call '{objName}.{methName}(...)' is not supported in pure expressions." sp
    | .effPure _ sp | .effFail _ sp | .effBind _ _ _ _ sp | .effPar _ _ sp
    | .effBracket _ _ _ _ _ sp | .effDo _ sp =>
        if !env.hasEffImport then
          elabFail env.fp "E_UNKNOWN_VAR" "'Eff' requires 'import { Eff } from \"sound-ts\"'." sp
        else
          elabFail env.fp (if env.inPredFn then "E_EFF_IN_PRED" else "E_EFF_IN_PURE")
            "Algebraic effect combinators ('Eff.*') cannot be used inside pure functions or refinement predicates." sp
    | .effForbidden meth sp =>
        elabFail env.fp "E_EFF_UNSUPPORTED_STMT"
          s!"'Eff.{meth}(...)' is only allowed in outer JS/TS, never inside '*.sound.ts'." sp
    | .wrap bName arg sp =>
        match lookupAssoc env.tagScope bName with
        | some ⟨tag, car, .brand owner _⟩ =>
            if hIntro : (projectPol brands).canIntro tag env.modName = true then do
              let (innerRef, brandRefs) := lookupBrandRefBase env.refTypeEnv bName tag car
              let argRt ← checkExpr env octx pf ctx ⟨.plain car, ⟨innerRef, []⟩⟩ arg
              let rawWrapped : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                  ⟨.plain (.brand tag car), ⟨.brand tag innerRef [], []⟩⟩ :=
                ⟨.wrap tag hIntro argRt.term, argRt.obls⟩
              let targetTy : RefDataTy (projectPol brands) :=
                ⟨.plain (.brand tag car), ⟨.brand tag innerRef brandRefs, []⟩⟩
              let wrappedRt ← coerceRefTermM env.fp sp octx pf rawWrapped targetTy
              pure ⟨targetTy, wrappedRt⟩
            else
              elabFail env.fp "E_UNAUTHORIZED_WRAP"
                s!"Module '{env.modName}' does not own '{tag}' (owner: '{owner}')." sp
        | some ⟨tag, _, .secret⟩ =>
            elabFail env.fp "E_SECRET_OP"
              s!"Secret '{tag}' cannot be wrapped inside '*.sound.ts'." sp
        | none =>
            elabFail env.fp "E_UNKNOWN_BRAND"
              s!"Unknown runtime Brand/Opaque '{bName}' (type-only imports are not values)." sp
    | .unwrap bName arg sp =>
        match lookupAssoc env.tagScope bName with
        | some ⟨tag, car, .brand owner .opaque⟩ =>
            if hElim : (projectPol brands).canElim tag env.modName = true then do
              let (innerRef, brandRefs) := lookupBrandRefBase env.refTypeEnv bName tag car
              let argRt ← checkExpr env octx pf ctx
                ⟨.plain (.brand tag car), ⟨.brand tag innerRef brandRefs, []⟩⟩ arg
              pure ⟨⟨.plain car, ⟨innerRef, []⟩⟩, ⟨.unwrap tag hElim argRt.term, argRt.obls⟩⟩
            else
              elabFail env.fp "E_UNAUTHORIZED_UNWRAP"
                s!"Module '{env.modName}' cannot unwrap Opaque '{tag}' (owner: '{owner}')." sp
        | some ⟨tag, _, .brand _ .transparent⟩ =>
            elabFail env.fp "E_NOT_OPAQUE"
              s!"Cannot call '.unwrap' on transparent Brand '{tag}'; transparent brands expose their carrier directly." sp
        | some ⟨tag, _, .secret⟩ =>
            elabFail env.fp "E_SECRET_OP"
              s!"Secret '{tag}' cannot be unwrapped inside '*.sound.ts'." sp
        | none =>
            elabFail env.fp "E_UNKNOWN_BRAND"
              s!"Unknown runtime Opaque '{bName}' (type-only imports are not values)." sp
  termination_by raw => (sizeOf raw, 0)

  private def synthUndefCmp {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (e : RawExpr) (isEq : Bool) (sp : Span) :
      ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool))) := do
    let ⟨τ, rt⟩ ← synthExpr env octx pf ctx e
    match τ, rt with
    | ⟨⟨true, _⟩, _⟩, ⟨t, obs⟩ =>
        pure ⟨.caseSum t (.litBool (!isEq)) (.litBool isEq), obs⟩
    | ⟨⟨false, b⟩, _⟩, _ =>
        elabFail env.fp "E_TYPE_MISMATCH" s!"Cannot compare non-optional '{b.pretty}' to undefined." sp
  termination_by (sizeOf e, 1)

  private def synthPropStrLitEq {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (target : RawExpr) (field : String) (spProp : Span) (tag : String) (negate : Bool) (sp : Span) :
      ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool))) := do
    let ⟨τ, rt⟩ ← synthExpr env octx pf ctx target
    match τ, rt with
    | ⟨⟨true, b⟩, _⟩, _ =>
        elabFail env.fp "E_NULLABLE_DEREF"
          s!"Cannot read property '.{field}' on optional '{b.pretty} | undefined' before narrowing." spProp
    | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
        match unwrapTransparent rb t with
        | ⟨.union disc vs, _, ut⟩ =>
            if field == disc then
              if (lookupAssoc vs tag).isNone then
                elabFail env.fp "E_UNKNOWN_VARIANT"
                  s!"Unknown variant tag '{tag}' for union discriminant '{disc}'." sp
              else
                let eqTerm := .pred2 .strEq (readDiscriminantTerm vs ut) (.lit (.str tag))
                let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
                pure ⟨res, obs⟩
            else
              elabFail env.fp "E_UNKNOWN_FIELD"
                s!"Cannot read property '.{field}' on union before narrowing on '.{disc}'." spProp
        | ⟨.record _, .record rfs _, recT⟩ =>
            match projectRefField field rfs recT with
            | some ⟨⟨⟨true, _⟩, _⟩, _⟩ =>
                elabFail env.fp "E_TYPE_MISMATCH"
                  "Cannot use '===' / '!==' on optional values except against undefined." sp
            | some ⟨⟨⟨false, _⟩, ⟨frb, _⟩⟩, ft⟩ =>
                match unwrapTransparent frb ft with
                | ⟨.str, _, ls⟩ =>
                    let eqTerm := .pred2 .strEq ls (.lit (.str tag))
                    let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
                    pure ⟨res, obs⟩
                | ⟨.strEnum lits, _, et⟩ =>
                    if !lits.contains tag then
                      elabFail env.fp "E_UNKNOWN_VARIANT"
                        s!"Unknown string literal '{tag}' for enum type '{(BaseTy.strEnum lits).pretty}'." sp
                    else
                      let eqTerm := .pred2 .strEq (strEnumToStringTerm lits et) (.lit (.str tag))
                      let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
                      pure ⟨res, obs⟩
                | ⟨other, _, _⟩ =>
                    elabFail env.fp "E_TYPE_MISMATCH" s!"Expected 'string', got '{other.pretty}'." sp
            | none =>
                elabFail env.fp "E_UNKNOWN_FIELD" s!"Record has no field '.{field}'." spProp
        | ⟨other, _, _⟩ =>
            elabFail env.fp "E_NOT_RECORD" s!"Cannot read property '.{field}' on '{other.pretty}'." spProp
  termination_by (sizeOf target, 1)

  private def synthExprStrLitEq {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (e : RawExpr) (tag : String) (negate : Bool) (sp : Span) :
      ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool))) := do
    let ⟨τ, rt⟩ ← synthExpr env octx pf ctx e
    match τ, rt with
    | ⟨⟨true, _⟩, _⟩, _ =>
        elabFail env.fp "E_TYPE_MISMATCH" "Cannot use '===' / '!==' on optional values except against undefined." sp
    | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
        match unwrapTransparent rb t with
        | ⟨.str, _, ls⟩ =>
            let eqTerm := .pred2 .strEq ls (.lit (.str tag))
            let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
            pure ⟨res, obs⟩
        | ⟨.strEnum lits, _, et⟩ =>
            if !lits.contains tag then
              elabFail env.fp "E_UNKNOWN_VARIANT"
                s!"Unknown string literal '{tag}' for enum type '{(BaseTy.strEnum lits).pretty}'." sp
            else
              let eqTerm := .pred2 .strEq (strEnumToStringTerm lits et) (.lit (.str tag))
              let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
              pure ⟨res, obs⟩
        | ⟨other, _, _⟩ =>
            elabFail env.fp "E_TYPE_MISMATCH" s!"Expected 'string', got '{other.pretty}'." sp
  termination_by (sizeOf e, 1)

  private def synthEqCore {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (l r : RawExpr) (negate : Bool) (sp : Span) :
      ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool))) := do
    have := rawExpr_sizeOf_pos l
    have := rawExpr_sizeOf_pos r
    let ⟨τl, lRt⟩ ← synthExpr env octx pf ctx l
    match τl, lRt with
    | ⟨⟨true, _⟩, _⟩, _ =>
        elabFail env.fp "E_TYPE_MISMATCH" "Cannot use '===' / '!==' on optional values except against undefined." sp
    | ⟨⟨false, _⟩, ⟨lrb, _⟩⟩, ⟨lt, lObs⟩ =>
        let (eqTerm, rObs) ← match unwrapTransparent lrb lt with
          | ⟨.str, _, ls⟩ => do
              let rRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .str)) r
              pure (.pred2 .strEq ls rRt.term, rRt.obls)
          | ⟨.strEnum lits, _, le⟩ => do
              let ⟨τr, rRt⟩ ← synthExpr env octx pf ctx r
              match τr, rRt with
              | ⟨⟨true, _⟩, _⟩, _ =>
                  elabFail env.fp "E_TYPE_MISMATCH"
                    "Cannot use '===' / '!==' on optional values except against undefined." sp
              | ⟨⟨false, _⟩, ⟨rrb, _⟩⟩, ⟨rt, rObs⟩ =>
                  match unwrapTransparent rrb rt with
                  | ⟨.str, _, rs⟩ =>
                      pure (.pred2 .strEq (strEnumToStringTerm lits le) rs, rObs)
                  | ⟨.strEnum lits₂, _, re⟩ =>
                      if lits.any (fun s => lits₂.contains s) then
                        pure (.pred2 .strEq (strEnumToStringTerm lits le) (strEnumToStringTerm lits₂ re), rObs)
                      else
                        elabFail env.fp "E_TYPE_MISMATCH"
                          s!"Cannot compare disjoint enum types '{(BaseTy.strEnum lits).pretty}' and '{(BaseTy.strEnum lits₂).pretty}'." sp
                  | ⟨other, _, _⟩ =>
                      elabFail env.fp "E_TYPE_MISMATCH"
                        s!"Expected '{(BaseTy.strEnum lits).pretty}' or 'string', got '{other.pretty}'." sp
          | ⟨.big, _, lb⟩ => do
              let rRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .big)) r
              pure (.pred2 .bigEq lb rRt.term, rRt.obls)
          | ⟨.bool, _, lb⟩ => do
              let rRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) r
              pure (.ite lb rRt.term (.ite rRt.term (.litBool false) (.litBool true)), rRt.obls)
          | ⟨other, _, _⟩ =>
              elabFail env.fp "E_TYPE_MISMATCH" s!"Equality only supported on string, bigint, boolean; got '{other.pretty}'." sp
        let res := if negate then .ite eqTerm (.litBool false) (.litBool true) else eqTerm
        pure ⟨res, lObs ++ rObs⟩
  termination_by (sizeOf l + sizeOf r, 1)

  private def synthEq {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (l r : RawExpr) (negate : Bool) (sp : Span) :
      ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool))) := do
    match l, r with
    | .prop (.var vName spVar) field spProp, .strLit tag spLit =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        match checkVarDiscLitCmp (brands := brands) ctx vName field tag negate with
        | .fold b => pure ⟨.litBool b, []⟩
        | .unknownVariant disc badTag =>
            elabFail env.fp "E_UNKNOWN_VARIANT"
              s!"Unknown variant tag '{badTag}' for union discriminant '{disc}'." sp
        | .passthrough =>
            synthExprStrLitEq env octx pf ctx (.prop (.var vName spVar) field spProp) tag negate sp
    | .strLit tag spLit, .prop (.var vName spVar) field spProp =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        match checkVarDiscLitCmp (brands := brands) ctx vName field tag negate with
        | .fold b => pure ⟨.litBool b, []⟩
        | .unknownVariant disc badTag =>
            elabFail env.fp "E_UNKNOWN_VARIANT"
              s!"Unknown variant tag '{badTag}' for union discriminant '{disc}'." sp
        | .passthrough =>
            synthExprStrLitEq env octx pf ctx (.prop (.var vName spVar) field spProp) tag negate sp
    | .var vName spVar, .strLit tag spLit =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        match checkVarStrEnumLitCmp (brands := brands) ctx vName tag negate with
        | .fold b => pure ⟨.litBool b, []⟩
        | .unknownVariant expectedStr badTag =>
            elabFail env.fp "E_UNKNOWN_VARIANT"
              s!"Unknown string literal '{badTag}' for enum type '{expectedStr}'." sp
        | .passthrough =>
            synthExprStrLitEq env octx pf ctx (.var vName spVar) tag negate sp
    | .strLit tag spLit, .var vName spVar =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        match checkVarStrEnumLitCmp (brands := brands) ctx vName tag negate with
        | .fold b => pure ⟨.litBool b, []⟩
        | .unknownVariant expectedStr badTag =>
            elabFail env.fp "E_UNKNOWN_VARIANT"
              s!"Unknown string literal '{badTag}' for enum type '{expectedStr}'." sp
        | .passthrough =>
            synthExprStrLitEq env octx pf ctx (.var vName spVar) tag negate sp
    | .prop target field spProp, .strLit tag _
    | .strLit tag _, .prop target field spProp =>
        synthPropStrLitEq env octx pf ctx target field spProp tag negate sp
    | e, .strLit tag spLit =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        synthExprStrLitEq env octx pf ctx e tag negate sp
    | .strLit tag spLit, e =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        synthExprStrLitEq env octx pf ctx e tag negate sp
    | l', r' =>
        synthEqCore env octx pf ctx l' r' negate sp
  termination_by (sizeOf l + sizeOf r, 2)

  private def elabAndChainBool {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (es : List RawExpr) →
      ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool)))
    | [] => pure ⟨.litBool true, []⟩
    | [e] => checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e
    | e :: e₂ :: rest =>
        have := rawExpr_sizeOf_pos e
        have := rawExpr_sizeOf_pos e₂
        have := list_len_lt_sizeOf rest
        elabSingleNarrowBranch env octx pf ctx e
          (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e)
          (fun pf' ctx' => elabAndChainBool env octx pf' ctx' (e₂ :: rest))
          (fun _ _ => pure ⟨.litBool false, []⟩)
  termination_by es => (sizeOf es - es.length, 2)

  private def elabOrChainBool {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (es : List RawExpr) →
      ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool)))
    | [] => pure ⟨.litBool false, []⟩
    | [e] => checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e
    | e :: e₂ :: rest =>
        have := rawExpr_sizeOf_pos e
        have := rawExpr_sizeOf_pos e₂
        have := list_len_lt_sizeOf rest
        elabSingleNarrowBranch env octx pf ctx e
          (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e)
          (fun _ _ => pure ⟨.litBool true, []⟩)
          (fun pf' ctx' => elabOrChainBool env octx pf' ctx' (e₂ :: rest))
  termination_by es => (sizeOf es - es.length, 2)

  private def elabAndBundle {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (es : List RawExpr) →
      ElabM (AndRes (projectPol brands) env.modName (extra ++ Γ_mod) ×
        List (CallObl (projectPol brands) impTys))
    | [] => pure (.plain (.litBool true) [], [])
    | e :: rest => do
        have := rawExpr_sizeOf_pos e
        have := list_len_lt_sizeOf rest
        match findUndefNarrow ctx e with
        | some ⟨vName, base, baseRef, false, mem⟩ =>
            let splitC := octx.lc.closeSmart extra (.var mem)
            let pfPos := pf.append (.assumeInl splitC .nil)
            let entry : CtxEntry (projectPol brands) := .val ⟨.plain base, ⟨baseRef, []⟩⟩
            let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
            let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
            pure (wrapAndNarrowInl vName entry (.var mem) restRes, restObs)
        | _ =>
            match findDiscNarrow (brands := brands) (m := env.modName) ctx e with
            | some ⟨vName, disc, tag, isEq, origBase, origRef,
                    ⟨targetFs, targetRefFs, remVs, remRefVs, hRemNe, splitTerm⟩⟩ =>
                if isEq then
                  let splitC := octx.lc.closeSmart extra splitTerm
                  let pfPos := pf.append (.assumeInl splitC .nil)
                  let entry : CtxEntry (projectPol brands) := .narrowedSingle disc tag targetRefFs origBase origRef
                  let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
                  let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
                  pure (wrapAndNarrowInl vName entry splitTerm restRes, restObs)
                else
                  let ⟨entry, hEntry⟩ := discMissEntry disc origBase origRef remRefVs hRemNe
                  let splitTerm' : Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod)
                      (.sum (fieldsToRTy targetFs) entry.toRTy) := hEntry.symm ▸ splitTerm
                  let splitC := octx.lc.closeSmart extra splitTerm'
                  let pfPos := pf.append (.assumeInr splitC .nil)
                  let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
                  let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
                  pure (wrapAndNarrowInr vName entry splitTerm' restRes, restObs)
            | none =>
                match findStrEnumNarrow (brands := brands) (m := env.modName) ctx e with
                | some ⟨vName, lit, isEq, origBase, origRef, ⟨remLits, hRemNe, splitTerm⟩⟩ =>
                    if isEq then
                      let splitC := octx.lc.closeSmart extra splitTerm
                      let pfPos := pf.append (.assumeInl splitC .nil)
                      let entry : CtxEntry (projectPol brands) := .narrowedStrLit lit origBase origRef
                      let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
                      let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
                      pure (wrapAndNarrowInl vName entry splitTerm restRes, restObs)
                    else
                      let ⟨entry, hEntry⟩ := strEnumMissEntry origBase origRef remLits hRemNe
                      let splitTerm' : Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod)
                          (.sum (.base .unit) entry.toRTy) := hEntry.symm ▸ splitTerm
                      let splitC := octx.lc.closeSmart extra splitTerm'
                      let pfPos := pf.append (.assumeInr splitC .nil)
                      let ctxPos : Ctx (projectPol brands) ((entry.toRTy :: extra) ++ Γ_mod) := Ctx.cons vName entry ctx
                      let (restRes, restObs) ← elabAndBundle env octx pfPos ctxPos rest
                      pure (wrapAndNarrowInr vName entry splitTerm' restRes, restObs)
                | none =>
                    let condRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) e
                    let condC := octx.lc.closeSmart extra condRt.term
                    let (ctxNext, addedRefs) := match findPredNarrow env ctx e with
                      | some ⟨vName, true, c, pr⟩ => (ctx.refineVar vName pr, [(vName, ⟨c, pr⟩)])
                      | _                         => (ctx, [])
                    let (restRes, restObs) ← elabAndBundle env octx (pf.append (.assumeTrue condC .nil)) ctxNext rest
                    pure (wrapAndPlain condRt.term addedRefs restRes, condRt.obls ++ restObs)
  termination_by es => (sizeOf es - es.length, 2)

  private def checkIte {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (expected : RefDataTy (projectPol brands)) (c t e : RawExpr) :
      ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys expected) :=
    have := rawExpr_sizeOf_pos c
    have := rawExpr_sizeOf_pos t
    have := rawExpr_sizeOf_pos e
    match c with
    | .bin "&&" l r sp => do
        let ⟨es, hSz⟩ := flattenAndPair l r sp
        have : sizeOf es - es.length < sizeOf (RawExpr.bin "&&" l r sp) + sizeOf t + sizeOf e := by omega
        let (andRes, condObs) ← elabAndBundle env octx pf ctx es
        finishAndBranch octx pf ctx andRes condObs
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected t)
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected e)
    | c' =>
        elabSingleNarrowBranch env octx pf ctx c'
          (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) c')
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected t)
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected e)
  termination_by (sizeOf c + sizeOf t + sizeOf e, 2)

  private def synthRecordFields {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
      (rawFs : List (String × RawExpr)) →
      ElabM ((Σ fs : List (String × Bool × BaseTy),
        RefFields (projectPol brands) fs ×
        Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (fieldsToRTy fs)) ×
        List (CallObl (projectPol brands) impTys))
    | [] => pure (⟨[], .nil, .lit .unit⟩, [])
    | (k, rawE) :: rest => do
        let ⟨τ, rt⟩ ← synthExpr env octx pf ctx rawE
        let (⟨fs', rfs', t'⟩, obs2) ← synthRecordFields env octx pf ctx rest
        pure (⟨(k, τ.erased.opt, τ.erased.base) :: fs',
          .cons k τ.erased.opt τ.base τ.optRefs rfs', .pair rt.term t'⟩, rt.obls ++ obs2)
  termination_by rawFs => (sizeOf rawFs, 0)

  def checkExpr {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (expected : RefDataTy (projectPol brands)) (raw : RawExpr) :
      ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys expected) :=
    let fallback : ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys expected) := do
      let ⟨_, rt⟩ ← synthExpr env octx pf ctx raw
      coerceRefTermM env.fp (rawSpan raw) octx pf rt expected
    match raw with
    | .undefLit sp => do
        match expected with
        | ⟨⟨true, b⟩, ⟨expBase, _⟩⟩ =>
            let rawUndef : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                ⟨.optional b, ⟨expBase, []⟩⟩ := ⟨.inr (.litBool false), []⟩
            coerceRefTermM env.fp sp octx pf rawUndef expected
        | _ => fallback
    | .strLit s sp => do
        match expected with
        | ⟨⟨_, .strEnum lits⟩, _⟩ =>
            match injectStrEnumTerm s lits with
            | some enumT =>
                let rawEnum : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                    (RefDataTy.plain (.plain (.strEnum lits))) := ⟨enumT, []⟩
                coerceRefTermM env.fp sp octx pf rawEnum expected
            | none =>
                elabFail env.fp "E_UNKNOWN_VARIANT"
                  s!"Unknown string literal '{s}' for enum type '{(BaseTy.strEnum lits).pretty}'." sp
        | _ => fallback
    | .obj rawFs sp => do
        match expected with
        | ⟨⟨_, .record expFs⟩, ⟨.record expRfs _, _⟩⟩ =>
            let ⟨sorted, hSz⟩ ← checkValidRawFields env.fp rawFs sp
            if sorted.map (·.1) != expFs.map (·.1) then
              elabFail env.fp "E_FIELD_MISMATCH"
                s!"Object literal keys [{String.intercalate ", " (sorted.map (·.1))}] do not match expected [{String.intercalate ", " (expFs.map (·.1))}]." sp
            else
              have : sizeOf sorted < 1 + sizeOf rawFs + sizeOf sp := by rw [hSz]; omega
              let (inner, obs) ← checkRecordFields env octx pf ctx expRfs sorted sp
              let rawRec : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                  ⟨.plain (.record expFs), ⟨.record expRfs [], []⟩⟩ := ⟨inner, obs⟩
              coerceRefTermM env.fp sp octx pf rawRec expected
        | ⟨⟨_, .union disc variants⟩, ⟨.union _ expRvs _, _⟩⟩ =>
            let ⟨sorted, hSz⟩ ← checkValidRawFields env.fp rawFs sp
            let some discExpr := lookupAssoc sorted disc
              | elabFail env.fp "E_FIELD_MISMATCH"
                  s!"Union object literal is missing discriminant field '{disc}'." sp
            let tag ← match discExpr with
              | .strLit s _ => pure s
              | _ =>
                  elabFail env.fp "E_INVALID_DISCRIMINANT"
                    s!"Discriminant field '{disc}' in union literal must be a string literal." sp
            let some ⟨expFs, expRfs⟩ := lookupRefVariant tag expRvs
              | elabFail env.fp "E_UNKNOWN_VARIANT"
                  s!"Unknown variant tag '{tag}' for union discriminant '{disc}'." sp
            let payloadRawFs := sorted.filter (fun p => p.1 != disc)
            if payloadRawFs.map (·.1) != expFs.map (·.1) then
              elabFail env.fp "E_FIELD_MISMATCH"
                s!"Union variant '{tag}' keys [{String.intercalate ", " (payloadRawFs.map (·.1))}] do not match expected [{String.intercalate ", " (expFs.map (·.1))}]." sp
            else
              have hFilt : sizeOf payloadRawFs ≤ sizeOf sorted := sizeOf_filter_le _ sorted
              have : sizeOf payloadRawFs < 1 + sizeOf rawFs + sizeOf sp := by rw [hSz] at hFilt; omega
              let (payloadT, obs) ← checkRecordFields env octx pf ctx expRfs payloadRawFs sp
              let some unionT := injectVariantTerm tag variants expFs payloadT
                | elabFail env.fp "E_UNKNOWN_VARIANT"
                    s!"Internal variant injection failure for '{tag}'." sp
              let rawUnion : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                  ⟨.plain (.union disc variants), ⟨.union disc expRvs [], []⟩⟩ := ⟨unionT, obs⟩
              coerceRefTermM env.fp sp octx pf rawUnion expected
        | _ => fallback
    | .ite c t e _ => checkIte env octx pf ctx expected c t e
    | .var name sp => do
        match ctx.lookup name with
        | some ⟨.narrowedSub disc (vs := remVs) remRefVs _ _, mem⟩ =>
            let subRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                ⟨.plain (.union disc remVs), ⟨.union disc remRefVs [], []⟩⟩ := ⟨.var mem, []⟩
            match coerceRefTerm octx pf subRt expected with
            | some coerced => pure coerced
            | none =>
                let ⟨_, rt⟩ ← synthExpr env octx pf ctx (.var name sp)
                coerceRefTermM env.fp sp octx pf rt expected
        | some ⟨.narrowedSingle disc tag (fs := fs) refFs origBase origRef, mem⟩ =>
            let origHit? := do
              let origMem ← ctx.lookupOrigBase name origBase
              let origRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                  ⟨.plain origBase, ⟨origRef, []⟩⟩ := ⟨.var origMem, []⟩
              coerceRefTerm octx pf origRt expected
            match origHit? with
            | some coerced => pure coerced
            | none =>
                match expected with
                | ⟨⟨_, .union disc2 vs2⟩, ⟨.union _ rvs2 _, _⟩⟩ =>
                    if disc2 == disc then
                      match lookupRefVariant tag rvs2 with
                      | some ⟨expFs2, expRfs2⟩ =>
                          let payloadRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                              ⟨.plain (.record fs), ⟨.record refFs [], []⟩⟩ := ⟨.var mem, []⟩
                          let targetRecTy : RefDataTy (projectPol brands) :=
                            ⟨.plain (.record expFs2), ⟨.record expRfs2 [], []⟩⟩
                          match coerceRefTerm octx pf payloadRt targetRecTy with
                          | some coercedPayload =>
                              match injectVariantTerm tag vs2 expFs2 coercedPayload.term with
                              | some inj =>
                                  let injRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                                      ⟨.plain (.union disc2 vs2), ⟨.union disc2 rvs2 [], []⟩⟩ :=
                                    ⟨inj, coercedPayload.obls⟩
                                  coerceRefTermM env.fp sp octx pf injRt expected
                              | none =>
                                  elabFail env.fp "E_TYPE_MISMATCH"
                                    s!"Expected '{expected.erased.pretty}', got variant '{tag}' of '{origBase.pretty}'." sp
                          | none =>
                              elabFail env.fp "E_TYPE_MISMATCH"
                                s!"Expected '{expected.erased.pretty}', got variant '{tag}' of '{origBase.pretty}'." sp
                      | none =>
                          elabFail env.fp "E_TYPE_MISMATCH"
                            s!"Expected '{expected.erased.pretty}', got variant '{tag}' of '{origBase.pretty}'." sp
                    else
                      elabFail env.fp "E_TYPE_MISMATCH"
                        s!"Expected '{expected.erased.pretty}', got '{origBase.pretty}'." sp
                | _ =>
                    elabFail env.fp "E_TYPE_MISMATCH"
                      s!"Expected '{expected.erased.pretty}', got '{origBase.pretty}'." sp
        | some ⟨.narrowedStrLit lit origBase origRef, _⟩ =>
            match expected with
            | ⟨⟨_, .str⟩, _⟩ =>
                let litRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                    (RefDataTy.plain (.plain .str)) := ⟨.lit (.str lit), []⟩
                coerceRefTermM env.fp sp octx pf litRt expected
            | ⟨⟨opt, .strEnum expLits⟩, _⟩ =>
                let origHit? := do
                  let origMem ← ctx.lookupOrigBase name origBase
                  let origRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                      ⟨.plain origBase, ⟨origRef, []⟩⟩ := ⟨.var origMem, []⟩
                  coerceRefTerm octx pf origRt expected
                match origHit? with
                | some coerced => pure coerced
                | none =>
                    match injectStrEnumTerm lit expLits with
                    | some inj =>
                        let injRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                            (RefDataTy.plain (.plain (.strEnum expLits))) := ⟨inj, []⟩
                        coerceRefTermM env.fp sp octx pf injRt expected
                    | none =>
                        elabFail env.fp "E_TYPE_MISMATCH"
                          s!"Expected '{(⟨opt, .strEnum expLits⟩ : DataTy).pretty}', got literal '\"{lit}\"' of '{origBase.pretty}'." sp
            | _ =>
                let origHit? := do
                  let origMem ← ctx.lookupOrigBase name origBase
                  let origRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                      ⟨.plain origBase, ⟨origRef, []⟩⟩ := ⟨.var origMem, []⟩
                  coerceRefTerm octx pf origRt expected
                match origHit? with
                | some coerced => pure coerced
                | none =>
                    elabFail env.fp "E_TYPE_MISMATCH"
                      s!"Expected '{expected.erased.pretty}', got '{origBase.pretty}'." sp
        | some ⟨.narrowedStrEnum remLits origBase origRef, mem⟩ =>
            let remRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                (RefDataTy.plain (.plain (.strEnum remLits))) := ⟨.var mem, []⟩
            let exactOrStr? :=
              if expected.erased.base == .str || expected.erased.base == .strEnum remLits then
                coerceRefTerm octx pf remRt expected
              else none
            match exactOrStr? with
            | some coerced => pure coerced
            | none =>
                let origHit? := do
                  let origMem ← ctx.lookupOrigBase name origBase
                  let origRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                      ⟨.plain origBase, ⟨origRef, []⟩⟩ := ⟨.var origMem, []⟩
                  coerceRefTerm octx pf origRt expected
                match origHit? with
                | some coerced => pure coerced
                | none =>
                    match coerceRefTerm octx pf remRt expected with
                    | some coerced => pure coerced
                    | none =>
                        elabFail env.fp "E_TYPE_MISMATCH"
                          s!"Expected '{expected.erased.pretty}', got '{(BaseTy.strEnum remLits).pretty}'." sp
        | _ =>
            let ⟨_, rt⟩ ← synthExpr env octx pf ctx (.var name sp)
            coerceRefTermM env.fp sp octx pf rt expected
    | _ => fallback
  termination_by (sizeOf raw, 1)

  private def checkRecordFields {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      {expFs : List (String × Bool × BaseTy)} (expRfs : RefFields (projectPol brands) expFs)
      (rawFs : List (String × RawExpr)) (sp : Span) :
      ElabM (Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (fieldsToRTy expFs) ×
        List (CallObl (projectPol brands) impTys)) :=
    match expFs, expRfs with
    | [], .nil =>
        match rawFs with
        | [] => pure (.lit .unit, [])
        | _  => elabFail env.fp "E_FIELD_MISMATCH" "Record field count mismatch." sp
    | (_, opt, b) :: _, .cons _ _ hb hOpt restE =>
        match rawFs with
        | (_, rawE) :: restR => do
            let vRt ← checkExpr env octx pf ctx ⟨⟨opt, b⟩, ⟨hb, hOpt⟩⟩ rawE
            let (r, obs2) ← checkRecordFields env octx pf ctx restE restR sp
            pure (.pair vRt.term r, vRt.obls ++ obs2)
        | [] => elabFail env.fp "E_FIELD_MISMATCH" "Record field count mismatch." sp
  termination_by (sizeOf rawFs, 0)

  private def checkArgTerms {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      {ps : List DataTy} (psRef : RefParams (projectPol brands) ps)
      (args : List RawExpr) (sp : Span) :
      ElabM (ArgTerms (projectPol brands) env.modName (extra ++ Γ_mod) ps ×
        List (CallObl (projectPol brands) impTys)) :=
    match ps, psRef with
    | [], .nil =>
        match args with
        | [] => pure (.nil, [])
        | _  => elabFail env.fp "E_ARITY_MISMATCH" s!"Expected 0 argument(s), got {args.length}." sp
    | p :: tail, .cons pRef psRef =>
        match args with
        | a :: rest => do
            let aRt ← checkExpr env octx pf ctx ⟨p, pRef⟩ a
            let (restT, restObs) ← checkArgTerms env octx pf ctx psRef rest sp
            pure (.cons aRt.term restT, aRt.obls ++ restObs)
        | [] =>
            elabFail env.fp "E_ARITY_MISMATCH" s!"Expected {tail.length + 1} argument(s), got 0." sp
  termination_by (sizeOf args, 0)
end

private structure SwitchItem (topCases : List RawSwitchCase) where
  label  : String
  body   : List RawStmt
  span   : Span
  hBound : sizeOf body < sizeOf topCases

private structure SwitchDefault (topCases : List RawSwitchCase) where
  body   : List RawStmt
  span   : Span
  hBound : sizeOf body < sizeOf topCases

private inductive SwitchDomain where
  | union   (disc : String) (tags : List String)
  | strEnum (lits : List String)
  | str

private inductive SwitchScrutPlan (pol : BoundaryPolicy) (m : Mod)
    (Γ impTys : List (RTy tsPrimSig)) where
  | direct (dom : SwitchDomain)
  | bound  (dom : SwitchDomain) (τ : RefDataTy pol) (rt : RefTerm pol m Γ impTys τ)

private def expandSwitchCasesAux {topCases : List RawSwitchCase} (fp : String) :
    (cases : List RawSwitchCase) → sizeOf cases ≤ sizeOf topCases →
    ElabM (List (SwitchItem topCases) × Option (SwitchDefault topCases))
  | [], _ => pure ([], none)
  | c :: rest, hLe => do
      have hBody : sizeOf c.stmts < sizeOf topCases := by
        have : sizeOf c.stmts < sizeOf (c :: rest) := by
          cases c; simp; omega
        omega
      have hRest : sizeOf rest ≤ sizeOf topCases := by
        have : sizeOf rest < sizeOf (c :: rest) := by simp; omega
        omega
      let (restItems, restDef?) ← expandSwitchCasesAux fp rest hRest
      if c.labels.isEmpty then
        if restDef?.isSome then
          elabFail fp "E_SWITCH_SYNTAX" "Duplicate 'default:' clause in 'switch' statement." c.span
        else
          pure (restItems, some ⟨c.stmts, c.span, hBody⟩)
      else
        let curItems := c.labels.map fun lbl => ⟨lbl, c.stmts, c.span, hBody⟩
        pure (curItems ++ restItems, restDef?)

private def validateSwitchItems {topCases : List RawSwitchCase} (fp : String) (dom : SwitchDomain)
    (items : List (SwitchItem topCases)) (default? : Option (SwitchDefault topCases))
    (switchSp : Span) : ElabM Unit := do
  let mut seen : List String := []
  for item in items do
    match dom with
    | .union disc tags =>
        if !tags.contains item.label then
          elabFail fp "E_UNKNOWN_VARIANT"
            s!"Unknown variant tag '{item.label}' for union discriminant '{disc}'." item.span
    | .strEnum lits =>
        if !lits.contains item.label then
          elabFail fp "E_UNKNOWN_ENUM_LIT"
            s!"Unknown string literal '{item.label}' for enum type '{(BaseTy.strEnum lits).pretty}'." item.span
    | .str => pure ()
    if seen.contains item.label then
      elabFail fp "E_DUPLICATE_CASE"
        s!"Duplicate 'case \"{item.label}\":' label in 'switch' statement." item.span
    seen := item.label :: seen
  match dom with
  | .union disc tags =>
      let missing := tags.filter fun t => !seen.contains t
      match default? with
      | none =>
          if !missing.isEmpty then
            let quoted := missing.map fun s => "\"" ++ s ++ "\""
            elabFail fp "E_NON_EXHAUSTIVE_SWITCH"
              s!"Non-exhaustive 'switch' on discriminant '{disc}'; missing variant(s): {String.intercalate ", " quoted}." switchSp
      | some d =>
          if missing.isEmpty then
            elabFail fp "E_UNREACHABLE_DEFAULT"
              s!"Unreachable 'default:' clause: all variants of discriminant '{disc}' are already covered." d.span
  | .strEnum lits =>
      let missing := lits.filter fun l => !seen.contains l
      match default? with
      | none =>
          if !missing.isEmpty then
            let quoted := missing.map fun s => "\"" ++ s ++ "\""
            elabFail fp "E_NON_EXHAUSTIVE_SWITCH"
              s!"Non-exhaustive 'switch' on string-literal enum; missing case(s): {String.intercalate ", " quoted}." switchSp
      | some d =>
          if missing.isEmpty then
            elabFail fp "E_UNREACHABLE_DEFAULT"
              "Unreachable 'default:' clause: all enum literals are already covered." d.span
  | .str =>
      if default?.isNone then
        elabFail fp "E_NON_EXHAUSTIVE_SWITCH"
          "Switch over 'string' requires a 'default:' clause." switchSp

private def classifySwitchScrut {brands : List BrandMeta}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) env.modName
      (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (scrut : RawExpr) :
    ElabM (SwitchScrutPlan (projectPol brands) env.modName (extra ++ Γ_mod) impTys) := do
  let directHit? : Option (ElabM (SwitchScrutPlan (projectPol brands) env.modName (extra ++ Γ_mod) impTys)) :=
    match scrut with
    | .prop (.var vName _) field _ =>
        match ctx.lookup vName with
        | some ⟨.narrowedSingle disc curTag _ _ _, _⟩ =>
            if field == disc then some (pure (.direct (.union disc [curTag])))
            else none
        | some ⟨.narrowedSub disc (vs := remVs) _ _ _, _⟩ =>
            if field == disc then some (pure (.direct (.union disc (remVs.map (·.1)))))
            else none
        | some ⟨.val ⟨⟨false, origBase⟩, _⟩, _⟩ =>
            match unwrapBaseUnion brands origBase with
            | some (disc, vs) =>
                if field == disc then some (pure (.direct (.union disc (vs.map (·.1)))))
                else none
            | none => none
        | _ => none
    | .var vName spVar =>
        match ctx.lookup vName with
        | some ⟨.narrowedStrLit curLit _ _, _⟩ =>
            some (pure (.direct (.strEnum [curLit])))
        | some ⟨.narrowedStrEnum remLits _ _, _⟩ =>
            some (pure (.direct (.strEnum remLits)))
        | some ⟨.val ⟨⟨false, _⟩, ⟨origRef, _⟩⟩, mem⟩ =>
            match unwrapTransparent (brands := brands) (m := env.modName) origRef (.var mem) with
            | ⟨.strEnum lits, _, _⟩ => some (pure (.direct (.strEnum lits)))
            | ⟨.str, _, _⟩          => some (pure (.direct .str))
            | ⟨other, _, _⟩ =>
                some (elabFail env.fp "E_SWITCH_SCRUTINEE"
                  s!"Unsupported 'switch' scrutinee type '{other.pretty}'; expected a discriminated union tag, string-literal enum, or string." spVar)
        | some ⟨.val ⟨⟨true, b⟩, _⟩, _⟩ =>
            some (elabFail env.fp "E_SWITCH_SCRUTINEE"
              s!"Cannot 'switch' on optional type '{b.pretty} | undefined' before narrowing." spVar)
        | _ => none
    | _ => none
  if let some res := directHit? then
    res
  else
    let ⟨τ, rt⟩ ← synthExpr env octx pf ctx scrut
    match τ, rt with
    | ⟨⟨true, b⟩, _⟩, _ =>
        elabFail env.fp "E_SWITCH_SCRUTINEE"
          s!"Cannot 'switch' on optional type '{b.pretty} | undefined' before narrowing." (rawSpan scrut)
    | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, _⟩ =>
        match unwrapTransparent (brands := brands) (m := env.modName) rb t with
        | ⟨.strEnum lits, _, _⟩ => pure (.bound (.strEnum lits) τ rt)
        | ⟨.str, _, _⟩          => pure (.bound .str τ rt)
        | ⟨other, _, _⟩ =>
            elabFail env.fp "E_SWITCH_SCRUTINEE"
              s!"Unsupported 'switch' scrutinee type '{other.pretty}'; expected a discriminated union tag, string-literal enum, or string." (rawSpan scrut)

private def elabSwitchItems {brands : List BrandMeta}
    {impTys Γ_mod : List (RTy tsPrimSig)}
    {topCases : List RawSwitchCase}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
    (ret : RefDataTy (projectPol brands))
    (scrutExpr : RawExpr)
    (elabBody : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      (body : List RawStmt) → sizeOf body < sizeOf topCases → Span →
      ElabM (RefTerm (projectPol brands) env.modName (extra' ++ Γ_mod) impTys ret))
    (default? : Option (SwitchDefault topCases))
    {extra : List (RTy tsPrimSig)}
    (pf : PathFrame tsPrimSig (projectPol brands) env.modName
      (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) :
    (items : List (SwitchItem topCases)) →
    ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys ret)
  | [] =>
      match default? with
      | some d => elabBody pf ctx d.body d.hBound d.span
      | none =>
          elabFail env.fp "E_NON_EXHAUSTIVE_SWITCH"
            "Non-exhaustive 'switch' statement." (rawSpan scrutExpr)
  | [item] =>
      match default? with
      | none =>
          elabBody pf ctx item.body item.hBound item.span
      | some d =>
          let cond : RawExpr := .bin "===" scrutExpr (.strLit item.label item.span) item.span
          elabSingleNarrowBranch env octx pf ctx cond
            (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
            (fun pf' ctx' => elabBody pf' ctx' item.body item.hBound item.span)
            (fun pf' ctx' => elabBody pf' ctx' d.body d.hBound d.span)
  | item :: next :: rest =>
      let cond : RawExpr := .bin "===" scrutExpr (.strLit item.label item.span) item.span
      elabSingleNarrowBranch env octx pf ctx cond
        (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
        (fun pf' ctx' => elabBody pf' ctx' item.body item.hBound item.span)
        (fun pf' ctx' =>
          elabSwitchItems env octx ret scrutExpr elabBody default? pf' ctx' (next :: rest))

def checkStmts {brands : List BrandMeta}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) env.modName
      (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (ret : RefDataTy (projectPol brands)) (stmts : List RawStmt) (spFallback : Span) :
    ElabM (RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys ret) :=
  match stmts with
  | [] => elabFail env.fp "E_MISSING_RETURN" "Control path reaches end of block without returning." spFallback
  | [.ret expr _] => checkExpr env octx pf ctx ret expr
  | .ret _ sp :: _ :: _ => elabFail env.fp "E_UNREACHABLE_CODE" "Unreachable statement after 'return'." sp
  | .constYield _ _ _ sp :: _ | .yieldStmt _ sp :: _ | .retYield _ sp :: _ =>
      elabFail env.fp "E_EFF_UNSUPPORTED_STMT" "'yield*' is only allowed inside 'Eff.do(function* () { ... })'." sp
  | .constDecl name ty? init sp :: rest => do
      checkFreshBind env ctx name sp
      let ⟨τ, rhsRt⟩ : Σ τ : RefDataTy (projectPol brands),
          RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ ← match ty? with
        | some rawTy => do
            let τ ← resolveRawType env.fp env.typeResCtx sp rawTy
            let rt ← checkExpr env octx pf ctx τ init
            pure ⟨τ, rt⟩
        | none => synthExpr env octx pf ctx init
      let rhsC := octx.lc.closeSmart extra rhsRt.term
      let pfNext := pf.append (.bindLet rhsC .nil)
      let ctxNext : Ctx (projectPol brands) ((τ.erased.toRTy :: extra) ++ Γ_mod) := .cons name (.val τ) ctx
      let bodyRt ← checkStmts env octx pfNext ctxNext ret rest sp
      pure ⟨termLetIn rhsRt.term bodyRt.term, rhsRt.obls ++ bodyRt.obls⟩
  | .ifStmt cond thn els sp :: rest => do
      if !els.isEmpty && !rest.isEmpty then
        elabFail env.fp "E_TRAILING_STMT"
          "Statements after an if/else block are not supported; place them inside the branches or use early return." sp
      else
        let ⟨elsStmts, _hEls⟩ :
            { s : List RawStmt // sizeOf s < 1 + (1 + sizeOf cond + sizeOf thn + sizeOf els + sizeOf sp) + sizeOf rest } :=
          match hE : els with
          | []           => ⟨rest, by omega⟩
          | eHead :: eTl => ⟨eHead :: eTl, by rw [← hE]; omega⟩
        match hCond : cond with
        | .bin "&&" l r spAnd =>
            have : sizeOf elsStmts <
                1 + (1 + sizeOf (RawExpr.bin "&&" l r spAnd) + sizeOf thn + sizeOf els + sizeOf sp) + sizeOf rest := by
              rw [← hCond]; exact _hEls
            let ⟨es, _⟩ := flattenAndPair l r spAnd
            let (andRes, condObs) ← elabAndBundle env octx pf ctx es
            finishAndBranch octx pf ctx andRes condObs
              (fun pf' ctx' => checkStmts env octx pf' ctx' ret thn sp)
              (fun pf' ctx' => checkStmts env octx pf' ctx' ret elsStmts sp)
        | _ =>
            elabSingleNarrowBranch env octx pf ctx cond
              (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
              (fun pf' ctx' => checkStmts env octx pf' ctx' ret thn sp)
              (fun pf' ctx' => checkStmts env octx pf' ctx' ret elsStmts sp)
  | .switchStmt scrut cases sp :: rest => do
      if !rest.isEmpty then
        elabFail env.fp "E_TRAILING_STMT"
          "Statements after a 'switch' statement are not supported; return from every branch." sp
      else if cases.isEmpty then
        elabFail env.fp "E_SWITCH_EMPTY" "Empty 'switch' statement is not allowed." sp
      else
        let (items, default?) ← expandSwitchCasesAux (topCases := cases) env.fp cases (Nat.le_refl _)
        let plan ← classifySwitchScrut env octx pf ctx scrut
        let elabBody : ∀ {extra'},
            PathFrame tsPrimSig (projectPol brands) env.modName
              (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
            Ctx (projectPol brands) (extra' ++ Γ_mod) →
            (body : List RawStmt) → sizeOf body < sizeOf cases → Span →
            ElabM (RefTerm (projectPol brands) env.modName (extra' ++ Γ_mod) impTys ret) :=
          fun pf' ctx' body hLt sp' =>
            have : sizeOf body < 1 + (1 + sizeOf scrut + sizeOf cases + sizeOf sp) + sizeOf rest := by omega
            checkStmts env octx pf' ctx' ret body sp'
        match plan with
        | .direct dom =>
            validateSwitchItems env.fp dom items default? sp
            elabSwitchItems env octx ret scrut elabBody default? pf ctx items
        | .bound dom τ rhsRt =>
            validateSwitchItems env.fp dom items default? sp
            let rhsC := octx.lc.closeSmart extra rhsRt.term
            let pfNext := pf.append (.bindLet rhsC .nil)
            let ctxNext : Ctx (projectPol brands) ((τ.erased.toRTy :: extra) ++ Γ_mod) :=
              .cons "<switch-scrut>" (.val τ) ctx
            let bodyRt ← elabSwitchItems env octx ret (.var "<switch-scrut>" sp) elabBody default? pfNext ctxNext items
            pure ⟨termLetIn rhsRt.term bodyRt.term, rhsRt.obls ++ bodyRt.obls⟩
termination_by sizeOf stmts

/-! ## 2. Algebraic Effect Elaborator (`Eff.*`, `Eff.do`, Capabilities & Resources) -/

abbrev EffCapScope (pol : BoundaryPolicy) := List (String × ResolvedCapType pol)

private def lookupCapPath {pol : BoundaryPolicy} (capScope : EffCapScope pol) :
    RawExpr → Option (ResolvedCapType pol)
  | .var name _ => lookupAssoc capScope name
  | .prop target field _ =>
      match lookupCapPath capScope target with
      | some (.capRecord fs) => lookupAssoc fs field
      | _ => none
  | _ => none

private def isEffRawExpr {pol : BoundaryPolicy} {effΓ : List (RTy tsPrimSig)}
    (capScope : EffCapScope pol) (effVars : EffVarCtx pol effΓ) : RawExpr → Bool
  | .effPure .. | .effFail .. | .effBind .. | .effPar ..
  | .effBracket .. | .effDo .. | .effForbidden .. => true
  | .var name _ => effVars.contains name
  | .call name _ _ => (lookupAssoc capScope name).isSome
  | .methodCall obj meth _ _ =>
      match lookupAssoc capScope obj with
      | some (.capRecord fs) => (lookupAssoc fs meth).isSome
      | _ => false
  | _ => false

private def checkFreshEffName {brands : List BrandMeta} {Γ effΓ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ)
    (effVars : EffVarCtx (projectPol brands) effΓ)
    (capScope : EffCapScope (projectPol brands)) (name : String) (sp : Span) : ElabM Unit := do
  checkFreshBind env ctx name sp
  if effVars.contains name || (lookupAssoc capScope name).isSome then
    elabFail env.fp "E_SHADOWING" s!"Identifier '{name}' shadows an existing capability or effect binding in scope." sp

private def mkSlotVar {pol : BoundaryPolicy} {m : Mod}
    (extra effΓ : List (RTy tsPrimSig)) (slot : EffSlot) (restSlots : List EffSlot)
    (Γ_mod : List (RTy tsPrimSig)) :
    Term tsPrimSig pol m
      (extra ++ (effΓ ++ ((slot :: restSlots).map EffSlot.toRTy ++ Γ_mod))) slot.toRTy :=
  have h : (extra ++ effΓ) ++ (slot.toRTy :: (restSlots.map EffSlot.toRTy ++ Γ_mod)) =
           extra ++ (effΓ ++ ((slot :: restSlots).map EffSlot.toRTy ++ Γ_mod)) := by
    simp [List.append_assoc]
  .var (h ▸ memHereAfter (extra ++ effΓ))

private def mkEffVarTerm {pol : BoundaryPolicy} {m : Mod}
    (extra : List (RTy tsPrimSig)) {effΓ : List (RTy tsPrimSig)}
    (mem : Mem (sig := tsPrimSig) (.tvar "Eff") effΓ) (Γ_mod : List (RTy tsPrimSig)) :
    Term tsPrimSig pol m (extra ++ (effΓ ++ ([] ++ Γ_mod))) (.tvar "Eff") :=
  .var (memWeakenLeft extra (mem.weakenRight (Δ := [] ++ Γ_mod)))

private def mkPureEffRes {pol : BoundaryPolicy} {m : Mod}
    {extra effΓ Γ_mod impTys : List (RTy tsPrimSig)} {allowedCaps allowedRes : List String}
    (τ : RefDataTy pol) (rt : RefTerm pol m (extra ++ Γ_mod) impTys τ) :
    EffTermRes pol m extra effΓ Γ_mod impTys allowedCaps allowedRes :=
  let slot : EffSlot := .pure τ.erased
  let slotVar := mkSlotVar extra effΓ slot [] Γ_mod
  let argLift := liftPureTermToEff extra effΓ [slot] rt.term
  {
    retTy         := τ
    slots         := [slot]
    hSlotsAllowed := hSlotsAllowed_cons trivial (fun _ h => by cases h)
    term          := .app slotVar argLift
    obls          := rt.obls
  }

private def mkBindEffRes {pol : BoundaryPolicy} {m : Mod}
    {extra effΓ Γ_mod impTys : List (RTy tsPrimSig)} {allowedCaps allowedRes : List String}
    (mRes : EffTermRes pol m extra effΓ Γ_mod impTys allowedCaps allowedRes)
    (kRetTy : RefDataTy pol) (kSlots : List EffSlot)
    (hKAllowed : ∀ s ∈ kSlots, s.allowedIn allowedCaps allowedRes)
    (kLam : Term tsPrimSig pol m
      (extra ++ (effΓ ++ (kSlots.map EffSlot.toRTy ++ Γ_mod)))
      (.arr mRes.retTy.erased.toRTy (.tvar "Eff")))
    (kObls : List (CallObl pol impTys)) :
    EffTermRes pol m extra effΓ Γ_mod impTys allowedCaps allowedRes :=
  let bindSlot : EffSlot := .bind mRes.retTy.erased
  let allTail := mRes.slots ++ kSlots
  let bindVar := mkSlotVar extra effΓ bindSlot allTail Γ_mod
  let mTail := mRes.weakenSlotsRight kSlots
  let mFull : Term tsPrimSig pol m
      (extra ++ (effΓ ++ ((bindSlot :: allTail).map EffSlot.toRTy ++ Γ_mod))) (.tvar "Eff") :=
    have h1 : extra ++ (effΓ ++ (allTail.map EffSlot.toRTy ++ Γ_mod)) =
              (extra ++ effΓ) ++ (allTail.map EffSlot.toRTy ++ Γ_mod) := by
      simp [List.append_assoc]
    have h2 : (extra ++ effΓ) ++ (bindSlot.toRTy :: (allTail.map EffSlot.toRTy ++ Γ_mod)) =
              extra ++ (effΓ ++ ((bindSlot :: allTail).map EffSlot.toRTy ++ Γ_mod)) := by
      simp [List.append_assoc]
    (h1 ▸ mTail).rename fun x => h2 ▸ memInsertAt (extra ++ effΓ) x
  let kFull : Term tsPrimSig pol m
      (extra ++ (effΓ ++ ((bindSlot :: allTail).map EffSlot.toRTy ++ Γ_mod)))
      (.arr mRes.retTy.erased.toRTy (.tvar "Eff")) :=
    have h1 : extra ++ (effΓ ++ (kSlots.map EffSlot.toRTy ++ Γ_mod)) =
              (extra ++ effΓ) ++ (kSlots.map EffSlot.toRTy ++ Γ_mod) := by
      simp [List.append_assoc]
    have h2 : (extra ++ effΓ) ++ ((bindSlot :: mRes.slots).map EffSlot.toRTy ++ kSlots.map EffSlot.toRTy ++ Γ_mod) =
              extra ++ (effΓ ++ ((bindSlot :: allTail).map EffSlot.toRTy ++ Γ_mod)) := by
      simp [allTail, List.append_assoc, List.map_append]
    (h1 ▸ kLam).rename fun x =>
      h2 ▸ memWeakenMiddleLeft (extra ++ effΓ) ((bindSlot :: mRes.slots).map EffSlot.toRTy)
        (kSlots.map EffSlot.toRTy) x
  {
    retTy         := kRetTy
    slots         := bindSlot :: allTail
    hSlotsAllowed := hSlotsAllowed_cons trivial (hSlotsAllowed_append mRes.hSlotsAllowed hKAllowed)
    term          := .app (.app bindVar mFull) kFull
    obls          := mRes.obls ++ kObls
  }

private def coerceEffRes {brands : List BrandMeta}
    {impTys Γ_mod loc effΓ : List (RTy tsPrimSig)} {allowedCaps allowedRes : List String}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) env.modName
      (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ impTys))
    (res : EffTermRes (projectPol brands) env.modName
      (loc ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes)
    (expected : RefDataTy (projectPol brands)) (sp : Span) :
    ElabM (EffTermRes (projectPol brands) env.modName
      (loc ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes) := do
  let fastOk : Bool :=
    if hEq : res.retTy.erased = expected.erased then
      res.retTy.ref.coversRefs (hEq ▸ expected.ref)
    else false
  if fastOk then
    pure { res with retTy := expected }
  else
    let a := res.retTy.erased
    let octx' : OblCtx (projectPol brands) env.modName impTys Γ_mod := {
      octx with
      paramNames := "<eff-val>" :: octx.paramNames
      paramTys   := a :: octx.paramTys
      paramRefs  := .cons res.retTy.ref octx.paramRefs
    }
    let pf' := PathFrame.insertParam a.toRTy loc pf
    let varMem : Mem a.toRTy ((loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) ++ Γ_mod) :=
      have h : loc ++ a.toRTy :: (octx.paramTys.map DataTy.toRTy ++ Γ_mod) =
               (loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) ++ Γ_mod := by
        simp [List.append_assoc]
      h ▸ memHereAfter loc
    let rawRt : RefTerm (projectPol brands) env.modName
        ((loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) ++ Γ_mod) impTys res.retTy :=
      ⟨.var varMem, []⟩
    let coercedRt ← coerceRefTermM env.fp sp octx' pf' rawRt expected
    let pureSlot : EffSlot := .pure expected.erased
    let pureBody : Term tsPrimSig (projectPol brands) env.modName
        ((loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) ++ (effΓ ++ ([pureSlot].map EffSlot.toRTy ++ Γ_mod)))
        (.tvar "Eff") :=
      let sVar := mkSlotVar (loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) effΓ pureSlot [] Γ_mod
      let argLift := liftPureTermToEff (loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) effΓ [pureSlot] coercedRt.term
      .app sVar argLift
    let lamBody : Term tsPrimSig (projectPol brands) env.modName
        (a.toRTy :: ((loc ++ octx.paramTys.map DataTy.toRTy) ++ (effΓ ++ ([pureSlot].map EffSlot.toRTy ++ Γ_mod))))
        (.tvar "Eff") :=
      have h1 : (loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) ++ (effΓ ++ ([pureSlot].map EffSlot.toRTy ++ Γ_mod)) =
                loc ++ a.toRTy :: (octx.paramTys.map DataTy.toRTy ++ (effΓ ++ ([pureSlot].map EffSlot.toRTy ++ Γ_mod))) := by
        simp [List.append_assoc]
      have h2 : a.toRTy :: (loc ++ (octx.paramTys.map DataTy.toRTy ++ (effΓ ++ ([pureSlot].map EffSlot.toRTy ++ Γ_mod)))) =
                a.toRTy :: ((loc ++ octx.paramTys.map DataTy.toRTy) ++ (effΓ ++ ([pureSlot].map EffSlot.toRTy ++ Γ_mod))) := by
        simp [List.append_assoc]
      (h1 ▸ pureBody).rename fun x => h2 ▸ memMoveToHead loc x
    pure (mkBindEffRes res expected [pureSlot]
      (hSlotsAllowed_cons trivial (fun _ h => by cases h)) (.lam lamBody) coercedRt.obls)

private def checkOptionalAnn {brands : List BrandMeta} (env : ElabEnv brands)
    (actual : RefDataTy (projectPol brands)) (ann? : Option RawType) (label : String) (sp : Span) :
    ElabM Unit := do
  if let some rawAnn := ann? then
    let annRef ← resolveRawType env.fp env.typeResCtx sp rawAnn
    if hEq : actual.erased = annRef.erased then
      if !actual.ref.coversRefs (hEq ▸ annRef.ref) then
        elabFail env.fp "E_TYPE_MISMATCH"
          s!"{label} refinement annotation is not guaranteed by actual type." sp
    else
      elabFail env.fp "E_TYPE_MISMATCH"
        s!"{label} annotation '{annRef.erased.pretty}' does not match '{actual.erased.pretty}'." sp

private def elabEffSwitchItems {brands : List BrandMeta}
    {impTys Γ_mod effΓ : List (RTy tsPrimSig)}
    {allowedCaps allowedRes : List String}
    {topCases : List RawSwitchCase}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
    (scrutExpr : RawExpr)
    (elabBody : ∀ {loc' : List (RTy tsPrimSig)},
      PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ impTys) →
      Ctx (projectPol brands) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) →
      (body : List RawStmt) → sizeOf body < sizeOf topCases → Span →
      ElabM (EffTermRes (projectPol brands) env.modName
        (loc' ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes))
    (default? : Option (SwitchDefault topCases))
    {loc : List (RTy tsPrimSig)}
    (pf : PathFrame tsPrimSig (projectPol brands) env.modName
      (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ impTys))
    (ctx : Ctx (projectPol brands) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod)) :
    (items : List (SwitchItem topCases)) →
    ElabM (EffTermRes (projectPol brands) env.modName
      (loc ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes)
  | [] =>
      match default? with
      | some d => elabBody pf ctx d.body d.hBound d.span
      | none =>
          elabFail env.fp "E_NON_EXHAUSTIVE_SWITCH"
            "Non-exhaustive 'switch' statement." (rawSpan scrutExpr)
  | [item] =>
      match default? with
      | none => elabBody pf ctx item.body item.hBound item.span
      | some d =>
          let cond : RawExpr := .bin "===" scrutExpr (.strLit item.label item.span) item.span
          elabSingleNarrowBranchEff env octx pf ctx cond
            (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
            (fun pf' ctx' => elabBody pf' ctx' item.body item.hBound item.span)
            (fun pf' ctx' => elabBody pf' ctx' d.body d.hBound d.span)
  | item :: next :: rest =>
      let cond : RawExpr := .bin "===" scrutExpr (.strLit item.label item.span) item.span
      elabSingleNarrowBranchEff env octx pf ctx cond
        (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
        (fun pf' ctx' => elabBody pf' ctx' item.body item.hBound item.span)
        (fun pf' ctx' =>
          elabEffSwitchItems env octx scrutExpr elabBody default? pf' ctx' (next :: rest))

private def moveParamToHead {pol : BoundaryPolicy} {m : Mod}
    (loc paramΓ effΓ slotΓ Γ_mod : List (RTy tsPrimSig)) {a τ : RTy tsPrimSig}
    (t : Term tsPrimSig pol m ((loc ++ a :: paramΓ) ++ (effΓ ++ (slotΓ ++ Γ_mod))) τ) :
    Term tsPrimSig pol m (a :: ((loc ++ paramΓ) ++ (effΓ ++ (slotΓ ++ Γ_mod)))) τ :=
  have h1 : (loc ++ a :: paramΓ) ++ (effΓ ++ (slotΓ ++ Γ_mod)) =
            loc ++ a :: (paramΓ ++ (effΓ ++ (slotΓ ++ Γ_mod))) := by
    simp [List.append_assoc]
  have h2 : a :: (loc ++ (paramΓ ++ (effΓ ++ (slotΓ ++ Γ_mod)))) =
            a :: ((loc ++ paramΓ) ++ (effΓ ++ (slotΓ ++ Γ_mod))) := by
    simp [List.append_assoc]
  (h1 ▸ t).rename fun x => h2 ▸ memMoveToHead loc x

private def moveEffVarToHead {pol : BoundaryPolicy} {m : Mod}
    (extra effΓ slotΓ Γ_mod : List (RTy tsPrimSig)) {τ : RTy tsPrimSig}
    (t : Term tsPrimSig pol m (extra ++ ((.tvar "Eff" :: effΓ) ++ (slotΓ ++ Γ_mod))) τ) :
    Term tsPrimSig pol m (.tvar "Eff" :: (extra ++ (effΓ ++ (slotΓ ++ Γ_mod)))) τ :=
  have h1 : extra ++ ((.tvar "Eff" :: effΓ) ++ (slotΓ ++ Γ_mod)) =
            extra ++ .tvar "Eff" :: (effΓ ++ (slotΓ ++ Γ_mod)) := by
    simp
  (h1 ▸ t).rename (memMoveToHead extra)

private def checkEffImportVal (fp : String) (hasEffImport : Bool) (sp : Span) : ElabM Unit :=
  if !hasEffImport then
    elabFail fp "E_UNKNOWN_VAR" "'Eff' requires 'import { Eff } from \"sound-ts\"'." sp
  else pure ()

mutual
  def elabEffExpr {brands : List BrandMeta}
      {impTys Γ_mod loc effΓ : List (RTy tsPrimSig)}
      {allowedCaps allowedRes : List String}
      (env : ElabEnv brands)
      (capScope : EffCapScope (projectPol brands))
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ impTys))
      (ctx : Ctx (projectPol brands) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod))
      (effVars : EffVarCtx (projectPol brands) effΓ)
      (expected? : Option (RefDataTy (projectPol brands))) :
      (raw : RawExpr) →
      ElabM (EffTermRes (projectPol brands) env.modName
        (loc ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes)
    | .effForbidden meth sp =>
        elabFail env.fp "E_EFF_UNSUPPORTED_STMT"
          s!"'Eff.{meth}(...)' is only allowed in outer JS/TS, never inside '*.sound.ts'." sp
    | .effPure argExpr sp => do
        checkEffImportVal env.fp env.hasEffImport sp
        match expected? with
        | some exp =>
            let rt ← checkExpr env octx pf ctx exp argExpr
            pure (mkPureEffRes exp rt)
        | none =>
            let ⟨τ, rt⟩ ← synthExpr env octx pf ctx argExpr
            pure (mkPureEffRes τ rt)
    | .effFail reasonExpr sp => do
        checkEffImportVal env.fp env.hasEffImport sp
        let rt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .str)) reasonExpr
        let extra := loc ++ octx.paramTys.map DataTy.toRTy
        let slot : EffSlot := .fail
        let sVar := mkSlotVar extra effΓ slot [] Γ_mod
        let argLift := liftPureTermToEff extra effΓ [slot] rt.term
        pure {
          retTy         := expected?.getD (RefDataTy.plain (.plain .str))
          slots         := [slot]
          hSlotsAllowed := hSlotsAllowed_cons trivial (fun _ h => by cases h)
          term          := .app sVar argLift
          obls          := rt.obls
        }
    | .effPar e1 e2 sp => do
        checkEffImportVal env.fp env.hasEffImport sp
        let r1 ← elabEffExpr env capScope octx pf ctx effVars none e1
        let r2 ← elabEffExpr env capScope octx pf ctx effVars none e2
        let extra := loc ++ octx.paramTys.map DataTy.toRTy
        let pairFields : List (String × Bool × BaseTy) :=
          [("left", r1.retTy.erased.opt, r1.retTy.erased.base),
           ("right", r2.retTy.erased.opt, r2.retTy.erased.base)]
        let pairRefFields : RefFields (projectPol brands) pairFields :=
          .cons "left" r1.retTy.erased.opt r1.retTy.base r1.retTy.optRefs
            (.cons "right" r2.retTy.erased.opt r2.retTy.base r2.retTy.optRefs .nil)
        let pairTy : RefDataTy (projectPol brands) :=
          ⟨.plain (.record pairFields), ⟨.record pairRefFields [], []⟩⟩
        let parSlot : EffSlot := .par
        let tailSlots := r1.slots ++ r2.slots
        let parVar := mkSlotVar extra effΓ parSlot tailSlots Γ_mod
        let liftOne {ts : List EffSlot}
            (t : Term tsPrimSig (projectPol brands) env.modName
              (extra ++ (effΓ ++ (ts.map EffSlot.toRTy ++ Γ_mod))) (.tvar "Eff")) :
            Term tsPrimSig (projectPol brands) env.modName
              (extra ++ (effΓ ++ ((parSlot :: ts).map EffSlot.toRTy ++ Γ_mod))) (.tvar "Eff") :=
          have h1 : extra ++ (effΓ ++ (ts.map EffSlot.toRTy ++ Γ_mod)) =
                    (extra ++ effΓ) ++ (ts.map EffSlot.toRTy ++ Γ_mod) := by simp [List.append_assoc]
          have h2 : (extra ++ effΓ) ++ (parSlot.toRTy :: (ts.map EffSlot.toRTy ++ Γ_mod)) =
                    extra ++ (effΓ ++ ((parSlot :: ts).map EffSlot.toRTy ++ Γ_mod)) := by simp [List.append_assoc]
          (h1 ▸ t).rename fun x => h2 ▸ memInsertAt (extra ++ effΓ) x
        let t1 := liftOne (r1.weakenSlotsRight r2.slots)
        let t2 := liftOne (r2.weakenSlotsLeft r1.slots)
        let parRes : EffTermRes (projectPol brands) env.modName extra effΓ Γ_mod impTys allowedCaps allowedRes := {
          retTy         := pairTy
          slots         := parSlot :: tailSlots
          hSlotsAllowed := hSlotsAllowed_cons trivial (hSlotsAllowed_append r1.hSlotsAllowed r2.hSlotsAllowed)
          term          := .app (.app parVar t1) t2
          obls          := r1.obls ++ r2.obls
        }
        match expected? with
        | some exp => coerceEffRes env octx pf parRes exp sp
        | none     => pure parRes
    | .effBind mExpr pName pTy? body sp => do
        checkEffImportVal env.fp env.hasEffImport sp
        checkFreshEffName env ctx effVars capScope pName sp
        let mRes ← elabEffExpr env capScope octx pf ctx effVars none mExpr
        checkOptionalAnn env mRes.retTy pTy? s!"Eff.bind parameter '{pName}'" sp
        let a := mRes.retTy.erased
        let octx' : OblCtx (projectPol brands) env.modName impTys Γ_mod := {
          octx with
          paramNames := pName :: octx.paramNames
          paramTys   := a :: octx.paramTys
          paramRefs  := .cons mRes.retTy.ref octx.paramRefs
        }
        let pf' := PathFrame.insertParam a.toRTy loc pf
        let ctx' := Ctx.insertParam loc pName mRes.retTy ctx
        let kRes ← elabEffFnBlock env capScope octx' pf' ctx' effVars expected? body sp
        let kLam : Term tsPrimSig (projectPol brands) env.modName
            ((loc ++ octx.paramTys.map DataTy.toRTy) ++ (effΓ ++ (kRes.slots.map EffSlot.toRTy ++ Γ_mod)))
            (.arr a.toRTy (.tvar "Eff")) :=
          .lam (moveParamToHead loc (octx.paramTys.map DataTy.toRTy) effΓ (kRes.slots.map EffSlot.toRTy) Γ_mod kRes.term)
        pure (mkBindEffRes mRes kRes.retTy kRes.slots kRes.hSlotsAllowed kLam kRes.obls)
    | .effBracket resExpr argExpr hName hTy? body sp => do
        checkEffImportVal env.fp env.hasEffImport sp
        checkFreshEffName env ctx effVars capScope hName sp
        let some (.res resName argRef handleRef) := lookupCapPath capScope resExpr
          | elabFail env.fp "E_TYPE_MISMATCH"
              "Eff.bracket first argument must be a 'Resource<...>' capability in scope." sp
        let spec : ResSpec := ⟨resName, argRef.erased, handleRef.erased⟩
        if hAllow : resName ∈ allowedRes then
          let argRt ← checkExpr env octx pf ctx argRef argExpr
          checkOptionalAnn env handleRef hTy? s!"Eff.bracket handle '{hName}'" sp
          let hTy := handleRef.erased
          let octx' : OblCtx (projectPol brands) env.modName impTys Γ_mod := {
            octx with
            paramNames := hName :: octx.paramNames
            paramTys   := hTy :: octx.paramTys
            paramRefs  := .cons handleRef.ref octx.paramRefs
          }
          let pf' := PathFrame.insertParam hTy.toRTy loc pf
          let ctx' := Ctx.insertParam loc hName handleRef ctx
          let bodyRes ← elabEffFnBlock env capScope octx' pf' ctx' effVars expected? body sp
          let extra := loc ++ octx.paramTys.map DataTy.toRTy
          let resSlot : EffSlot := .res spec
          let allSlots := resSlot :: bodyRes.slots
          let resVar := mkSlotVar extra effΓ resSlot bodyRes.slots Γ_mod
          let argLift := liftPureTermToEff extra effΓ allSlots argRt.term
          let useBody : Term tsPrimSig (projectPol brands) env.modName
              (hTy.toRTy :: (extra ++ (effΓ ++ (bodyRes.slots.map EffSlot.toRTy ++ Γ_mod)))) (.tvar "Eff") :=
            moveParamToHead loc (octx.paramTys.map DataTy.toRTy) effΓ (bodyRes.slots.map EffSlot.toRTy) Γ_mod bodyRes.term
          let useLam0 : Term tsPrimSig (projectPol brands) env.modName
              (extra ++ (effΓ ++ (bodyRes.slots.map EffSlot.toRTy ++ Γ_mod))) (.arr hTy.toRTy (.tvar "Eff")) :=
            .lam useBody
          let useLam : Term tsPrimSig (projectPol brands) env.modName
              (extra ++ (effΓ ++ (allSlots.map EffSlot.toRTy ++ Γ_mod))) (.arr hTy.toRTy (.tvar "Eff")) :=
            have h1 : extra ++ (effΓ ++ (bodyRes.slots.map EffSlot.toRTy ++ Γ_mod)) =
                      (extra ++ effΓ) ++ (bodyRes.slots.map EffSlot.toRTy ++ Γ_mod) := by simp [List.append_assoc]
            have h2 : (extra ++ effΓ) ++ (resSlot.toRTy :: (bodyRes.slots.map EffSlot.toRTy ++ Γ_mod)) =
                      extra ++ (effΓ ++ (allSlots.map EffSlot.toRTy ++ Γ_mod)) := by simp [allSlots, List.append_assoc]
            (h1 ▸ useLam0).rename fun x => h2 ▸ memInsertAt (extra ++ effΓ) x
          pure {
            retTy         := bodyRes.retTy
            slots         := allSlots
            hSlotsAllowed := hSlotsAllowed_cons hAllow bodyRes.hSlotsAllowed
            term          := .app (.app resVar argLift) useLam
            obls          := argRt.obls ++ bodyRes.obls
          }
        else
          elabFail env.fp "E_UNDECLARED_CAP"
            s!"Resource '{resName}' is not declared in this function's 'Eff<...>' capability row." sp
    | .effDo stmts sp => do
        checkEffImportVal env.fp env.hasEffImport sp
        elabEffDoStmts env capScope octx pf ctx effVars expected? stmts sp
    | .call name args sp => do
        match lookupAssoc capScope name with
        | some (.cap capName argRef resRef) =>
            let spec : CapSpec := ⟨capName, argRef.erased, resRef.erased⟩
            match args with
            | [argExpr] =>
                if hAllow : capName ∈ allowedCaps then
                  let argRt ← checkExpr env octx pf ctx argRef argExpr
                  let extra := loc ++ octx.paramTys.map DataTy.toRTy
                  let capSlot : EffSlot := .cap spec
                  let capVar := mkSlotVar extra effΓ capSlot [] Γ_mod
                  let argLift := liftPureTermToEff extra effΓ [capSlot] argRt.term
                  let capRes : EffTermRes (projectPol brands) env.modName extra effΓ Γ_mod impTys allowedCaps allowedRes := {
                    retTy         := resRef
                    slots         := [capSlot]
                    hSlotsAllowed := hSlotsAllowed_cons hAllow (fun _ h => by cases h)
                    term          := .app capVar argLift
                    obls          := argRt.obls
                  }
                  match expected? with
                  | some exp => coerceEffRes env octx pf capRes exp sp
                  | none     => pure capRes
                else
                  elabFail env.fp "E_UNDECLARED_CAP"
                    s!"Capability '{capName}' is not declared in this function's 'Eff<...>' capability row." sp
            | _ =>
                elabFail env.fp "E_ARITY_MISMATCH"
                  s!"Capability '{name}' expects 1 argument, got {args.length}." sp
        | some (.res resName _ _) =>
            elabFail env.fp "E_NOT_CALLABLE"
              s!"Resource '{resName}' cannot be called directly; use 'Eff.bracket({name}, arg, (h) => ...)'." sp
        | some (.capRecord _) =>
            elabFail env.fp "E_NOT_CALLABLE" s!"Capability record '{name}' is not directly callable." sp
        | none =>
            elabFail env.fp "E_TYPE_MISMATCH"
              s!"Expected an 'Eff<...>' expression; '{name}(...)' is not a capability in scope." sp
    | .methodCall objName methName args sp => do
        match lookupAssoc capScope objName with
        | some (.capRecord fs) =>
            match lookupAssoc fs methName with
            | some (.cap capName argRef resRef) =>
                let spec : CapSpec := ⟨capName, argRef.erased, resRef.erased⟩
                match args with
                | [argExpr] =>
                    if hAllow : capName ∈ allowedCaps then
                      let argRt ← checkExpr env octx pf ctx argRef argExpr
                      let extra := loc ++ octx.paramTys.map DataTy.toRTy
                      let capSlot : EffSlot := .cap spec
                      let capVar := mkSlotVar extra effΓ capSlot [] Γ_mod
                      let argLift := liftPureTermToEff extra effΓ [capSlot] argRt.term
                      let capRes : EffTermRes (projectPol brands) env.modName extra effΓ Γ_mod impTys allowedCaps allowedRes := {
                        retTy         := resRef
                        slots         := [capSlot]
                        hSlotsAllowed := hSlotsAllowed_cons hAllow (fun _ h => by cases h)
                        term          := .app capVar argLift
                        obls          := argRt.obls
                      }
                      match expected? with
                      | some exp => coerceEffRes env octx pf capRes exp sp
                      | none     => pure capRes
                    else
                      elabFail env.fp "E_UNDECLARED_CAP"
                        s!"Capability '{capName}' is not declared in this function's 'Eff<...>' capability row." sp
                | _ =>
                    elabFail env.fp "E_ARITY_MISMATCH"
                      s!"Capability '{objName}.{methName}' expects 1 argument, got {args.length}." sp
            | some (.res resName _ _) =>
                elabFail env.fp "E_NOT_CALLABLE"
                  s!"Resource '{resName}' cannot be called directly; use 'Eff.bracket({objName}.{methName}, arg, (h) => ...)'." sp
            | some (.capRecord _) =>
                elabFail env.fp "E_NOT_CALLABLE" s!"'{objName}.{methName}' is a capability record, not a callable capability." sp
            | none =>
                elabFail env.fp "E_UNKNOWN_FIELD" s!"Capability record '{objName}' has no field '.{methName}'." sp
        | _ =>
            elabFail env.fp "E_SYNTAX" s!"Method call '{objName}.{methName}(...)' is not a capability in scope." sp
    | .var name sp => do
        match effVars.lookup name with
        | some (τ, mem) =>
            let extra := loc ++ octx.paramTys.map DataTy.toRTy
            let varRes : EffTermRes (projectPol brands) env.modName extra effΓ Γ_mod impTys allowedCaps allowedRes := {
              retTy         := τ
              slots         := []
              hSlotsAllowed := fun _ h => by cases h
              term          := mkEffVarTerm extra mem Γ_mod
              obls          := []
            }
            match expected? with
            | some exp => coerceEffRes env octx pf varRes exp sp
            | none     => pure varRes
        | none =>
            elabFail env.fp "E_TYPE_MISMATCH" s!"Identifier '{name}' is not an 'Eff<...>' descriptor." sp
    | .ite cond thn els sp => do
        match cond with
        | .bin "&&" l r spAnd =>
            let ⟨es, _⟩ := flattenAndPair l r spAnd
            let (andRes, condObs) ← elabAndBundle env octx pf ctx es
            finishAndBranchEff env.fp sp octx pf ctx andRes condObs
              (fun pf' ctx' => elabEffExpr env capScope octx pf' ctx' effVars expected? thn)
              (fun pf' ctx' => elabEffExpr env capScope octx pf' ctx' effVars expected? els)
        | _ =>
            elabSingleNarrowBranchEff env octx pf ctx cond
              (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
              (fun pf' ctx' => elabEffExpr env capScope octx pf' ctx' effVars expected? thn)
              (fun pf' ctx' => elabEffExpr env capScope octx pf' ctx' effVars expected? els)
    | other =>
        elabFail env.fp "E_TYPE_MISMATCH" "Expected an 'Eff<...>' expression." (rawSpan other)
  termination_by raw => (sizeOf raw, 0)

  def elabEffDoStmts {brands : List BrandMeta}
      {impTys Γ_mod loc effΓ : List (RTy tsPrimSig)}
      {allowedCaps allowedRes : List String}
      (env : ElabEnv brands)
      (capScope : EffCapScope (projectPol brands))
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ impTys))
      (ctx : Ctx (projectPol brands) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod))
      (effVars : EffVarCtx (projectPol brands) effΓ)
      (expected? : Option (RefDataTy (projectPol brands)))
      (stmts : List RawStmt) (spFallback : Span) :
      ElabM (EffTermRes (projectPol brands) env.modName
        (loc ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes) :=
    match stmts with
    | [] => elabFail env.fp "E_MISSING_RETURN" "Control path reaches end of 'Eff.do' block without returning." spFallback
    | [.ret expr _] => do
        match expected? with
        | some exp =>
            let rt ← checkExpr env octx pf ctx exp expr
            pure (mkPureEffRes exp rt)
        | none =>
            let ⟨τ, rt⟩ ← synthExpr env octx pf ctx expr
            pure (mkPureEffRes τ rt)
    | [.retYield effExpr _] =>
        elabEffExpr env capScope octx pf ctx effVars expected? effExpr
    | .ret _ sp :: _ :: _ | .retYield _ sp :: _ :: _ =>
        elabFail env.fp "E_UNREACHABLE_CODE" "Unreachable statement after 'return'." sp
    | .constYield name ty? effExpr sp :: rest => do
        checkFreshEffName env ctx effVars capScope name sp
        let effRes ← elabEffExpr env capScope octx pf ctx effVars none effExpr
        let a := effRes.retTy.erased
        let octx' : OblCtx (projectPol brands) env.modName impTys Γ_mod := {
          octx with
          paramNames := name :: octx.paramNames
          paramTys   := a :: octx.paramTys
          paramRefs  := .cons effRes.retTy.ref octx.paramRefs
        }
        let pf' := PathFrame.insertParam a.toRTy loc pf
        match ty? with
        | none =>
            let ctx' := Ctx.insertParam loc name effRes.retTy ctx
            let kRes ← elabEffDoStmts env capScope octx' pf' ctx' effVars expected? rest sp
            let kLam : Term tsPrimSig (projectPol brands) env.modName
                ((loc ++ octx.paramTys.map DataTy.toRTy) ++ (effΓ ++ (kRes.slots.map EffSlot.toRTy ++ Γ_mod)))
                (.arr a.toRTy (.tvar "Eff")) :=
              .lam (moveParamToHead loc (octx.paramTys.map DataTy.toRTy) effΓ (kRes.slots.map EffSlot.toRTy) Γ_mod kRes.term)
            pure (mkBindEffRes effRes kRes.retTy kRes.slots kRes.hSlotsAllowed kLam kRes.obls)
        | some rawAnn =>
            let annTy ← resolveRawType env.fp env.typeResCtx sp rawAnn
            let rawMem : Mem a.toRTy ((loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) ++ Γ_mod) :=
              have h : loc ++ a.toRTy :: (octx.paramTys.map DataTy.toRTy ++ Γ_mod) =
                       (loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) ++ Γ_mod := by simp [List.append_assoc]
              h ▸ memHereAfter loc
            let rawRt : RefTerm (projectPol brands) env.modName
                ((loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy) ++ Γ_mod) impTys effRes.retTy :=
              ⟨.var rawMem, []⟩
            let coercedRt ← coerceRefTermM env.fp sp octx' pf' rawRt annTy
            let extra' := loc ++ a.toRTy :: octx.paramTys.map DataTy.toRTy
            let rhsC := octx'.lc.closeSmart extra' coercedRt.term
            let pfNext := pf'.append (.bindLet rhsC .nil)
            let ctxRaw := Ctx.insertParam loc "<yield-raw>" effRes.retTy ctx
            let ctxNext : Ctx (projectPol brands) (((annTy.erased.toRTy :: loc) ++ octx'.paramTys.map DataTy.toRTy) ++ Γ_mod) :=
              .cons name (.val annTy) ctxRaw
            let kRes ← elabEffDoStmts (loc := annTy.erased.toRTy :: loc) env capScope octx' pfNext ctxNext effVars expected? rest sp
            let rhsLift := liftPureTermToEff extra' effΓ kRes.slots coercedRt.term
            let letWrapped := termLetIn rhsLift kRes.term
            let kLam : Term tsPrimSig (projectPol brands) env.modName
                ((loc ++ octx.paramTys.map DataTy.toRTy) ++ (effΓ ++ (kRes.slots.map EffSlot.toRTy ++ Γ_mod)))
                (.arr a.toRTy (.tvar "Eff")) :=
              .lam (moveParamToHead loc (octx.paramTys.map DataTy.toRTy) effΓ (kRes.slots.map EffSlot.toRTy) Γ_mod letWrapped)
            pure (mkBindEffRes effRes kRes.retTy kRes.slots kRes.hSlotsAllowed kLam (coercedRt.obls ++ kRes.obls))
    | .yieldStmt effExpr sp :: rest => do
        let effRes ← elabEffExpr env capScope octx pf ctx effVars none effExpr
        let kRes ← elabEffDoStmts env capScope octx pf ctx effVars expected? rest sp
        let kLam : Term tsPrimSig (projectPol brands) env.modName
            ((loc ++ octx.paramTys.map DataTy.toRTy) ++ (effΓ ++ (kRes.slots.map EffSlot.toRTy ++ Γ_mod)))
            (.arr effRes.retTy.erased.toRTy (.tvar "Eff")) :=
          .lam (kRes.term.rename Mem.there)
        pure (mkBindEffRes effRes kRes.retTy kRes.slots kRes.hSlotsAllowed kLam kRes.obls)
    | .constDecl name ty? init sp :: rest => do
        checkFreshEffName env ctx effVars capScope name sp
        let isEffInit := isEffRawExpr capScope effVars init ||
          (match ty? with | some t => isEffReturnRawType t | none => false)
        if isEffInit then
          let annRet? ← match ty? with
            | some rawTy =>
                match ← resolveEffReturn env.fp env.typeResCtx sp rawTy with
                | some (_, rRef) => pure (some rRef)
                | none =>
                    elabFail env.fp "E_TYPE_MISMATCH"
                      s!"Effect binding '{name}' must have an 'Eff<...>' type annotation." sp
            | none => pure none
          let rhsRes ← elabEffExpr env capScope octx pf ctx effVars annRet? init
          let bodyRes ← elabEffDoStmts env capScope octx pf ctx (.cons name rhsRes.retTy effVars) expected? rest sp
          let extra := loc ++ octx.paramTys.map DataTy.toRTy
          let rhsW := rhsRes.weakenSlotsRight bodyRes.slots
          let bodyW := bodyRes.weakenSlotsLeft rhsRes.slots
          let bodyHead := moveEffVarToHead extra effΓ ((rhsRes.slots ++ bodyRes.slots).map EffSlot.toRTy) Γ_mod bodyW
          pure {
            retTy         := bodyRes.retTy
            slots         := rhsRes.slots ++ bodyRes.slots
            hSlotsAllowed := hSlotsAllowed_append rhsRes.hSlotsAllowed bodyRes.hSlotsAllowed
            term          := termLetIn rhsW bodyHead
            obls          := rhsRes.obls ++ bodyRes.obls
          }
        else
          let extra := loc ++ octx.paramTys.map DataTy.toRTy
          let ⟨τ, rhsRt⟩ : Σ τ : RefDataTy (projectPol brands),
              RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ ← match ty? with
            | some rawTy => do
                let τ ← resolveRawType env.fp env.typeResCtx sp rawTy
                let rt ← checkExpr env octx pf ctx τ init
                pure ⟨τ, rt⟩
            | none => synthExpr env octx pf ctx init
          let rhsC := octx.lc.closeSmart extra rhsRt.term
          let pfNext := pf.append (.bindLet rhsC .nil)
          let ctxNext : Ctx (projectPol brands) (((τ.erased.toRTy :: loc) ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) :=
            .cons name (.val τ) ctx
          let bodyRes ← elabEffDoStmts (loc := τ.erased.toRTy :: loc) env capScope octx pfNext ctxNext effVars expected? rest sp
          let rhsLift := liftPureTermToEff extra effΓ bodyRes.slots rhsRt.term
          pure {
            retTy         := bodyRes.retTy
            slots         := bodyRes.slots
            hSlotsAllowed := bodyRes.hSlotsAllowed
            term          := termLetIn rhsLift bodyRes.term
            obls          := rhsRt.obls ++ bodyRes.obls
          }
    | .ifStmt cond thn els sp :: rest => do
        if !els.isEmpty && !rest.isEmpty then
          elabFail env.fp "E_TRAILING_STMT"
            "Statements after an if/else block are not supported; place them inside the branches or use early return." sp
        else
          let ⟨elsStmts, _hEls⟩ :
              { s : List RawStmt // sizeOf s < 1 + (1 + sizeOf cond + sizeOf thn + sizeOf els + sizeOf sp) + sizeOf rest } :=
            match hE : els with
            | []           => ⟨rest, by omega⟩
            | eHead :: eTl => ⟨eHead :: eTl, by rw [← hE]; omega⟩
          match hCond : cond with
          | .bin "&&" l r spAnd =>
              have : sizeOf elsStmts <
                  1 + (1 + sizeOf (RawExpr.bin "&&" l r spAnd) + sizeOf thn + sizeOf els + sizeOf sp) + sizeOf rest := by
                rw [← hCond]; exact _hEls
              let ⟨es, _⟩ := flattenAndPair l r spAnd
              let (andRes, condObs) ← elabAndBundle env octx pf ctx es
              finishAndBranchEff env.fp sp octx pf ctx andRes condObs
                (fun pf' ctx' => elabEffDoStmts env capScope octx pf' ctx' effVars expected? thn sp)
                (fun pf' ctx' => elabEffDoStmts env capScope octx pf' ctx' effVars expected? elsStmts sp)
          | _ =>
              elabSingleNarrowBranchEff env octx pf ctx cond
                (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
                (fun pf' ctx' => elabEffDoStmts env capScope octx pf' ctx' effVars expected? thn sp)
                (fun pf' ctx' => elabEffDoStmts env capScope octx pf' ctx' effVars expected? elsStmts sp)
    | .switchStmt scrut cases sp :: rest => do
        if !rest.isEmpty then
          elabFail env.fp "E_TRAILING_STMT"
            "Statements after a 'switch' statement are not supported; return from every branch." sp
        else if cases.isEmpty then
          elabFail env.fp "E_SWITCH_EMPTY" "Empty 'switch' statement is not allowed." sp
        else
          let (items, default?) ← expandSwitchCasesAux (topCases := cases) env.fp cases (Nat.le_refl _)
          let plan ← classifySwitchScrut env octx pf ctx scrut
          let elabBody : ∀ {loc' : List (RTy tsPrimSig)},
              PathFrame tsPrimSig (projectPol brands) env.modName
                (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ impTys) →
              Ctx (projectPol brands) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) →
              (body : List RawStmt) → sizeOf body < sizeOf cases → Span →
              ElabM (EffTermRes (projectPol brands) env.modName
                (loc' ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes) :=
            fun pf' ctx' body hLt sp' =>
              have : sizeOf body < 1 + (1 + sizeOf scrut + sizeOf cases + sizeOf sp) + sizeOf rest := by omega
              elabEffDoStmts env capScope octx pf' ctx' effVars expected? body sp'
          match plan with
          | .direct dom =>
              validateSwitchItems env.fp dom items default? sp
              elabEffSwitchItems env octx scrut elabBody default? pf ctx items
          | .bound dom τ rhsRt =>
              validateSwitchItems env.fp dom items default? sp
              let extra := loc ++ octx.paramTys.map DataTy.toRTy
              let rhsC := octx.lc.closeSmart extra rhsRt.term
              let pfNext := pf.append (.bindLet rhsC .nil)
              let ctxNext : Ctx (projectPol brands) (((τ.erased.toRTy :: loc) ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) :=
                .cons "<switch-scrut>" (.val τ) ctx
              let bodyRes ← elabEffSwitchItems env octx (.var "<switch-scrut>" sp) elabBody default? pfNext ctxNext items
              let rhsLift := liftPureTermToEff extra effΓ bodyRes.slots rhsRt.term
              pure {
                retTy         := bodyRes.retTy
                slots         := bodyRes.slots
                hSlotsAllowed := bodyRes.hSlotsAllowed
                term          := termLetIn rhsLift bodyRes.term
                obls          := rhsRt.obls ++ bodyRes.obls
              }
  termination_by (sizeOf stmts, 1)

  def elabEffFnBlock {brands : List BrandMeta}
      {impTys Γ_mod loc effΓ : List (RTy tsPrimSig)}
      {allowedCaps allowedRes : List String}
      (env : ElabEnv brands)
      (capScope : EffCapScope (projectPol brands))
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ impTys))
      (ctx : Ctx (projectPol brands) ((loc ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod))
      (effVars : EffVarCtx (projectPol brands) effΓ)
      (expected? : Option (RefDataTy (projectPol brands)))
      (stmts : List RawStmt) (spFallback : Span) :
      ElabM (EffTermRes (projectPol brands) env.modName
        (loc ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes) :=
    match stmts with
    | [] => elabFail env.fp "E_MISSING_RETURN" "Control path reaches end of effectful function without returning." spFallback
    | [.ret expr _] => elabEffExpr env capScope octx pf ctx effVars expected? expr
    | .ret _ sp :: _ :: _ => elabFail env.fp "E_UNREACHABLE_CODE" "Unreachable statement after 'return'." sp
    | .constYield _ _ _ sp :: _ | .yieldStmt _ sp :: _ | .retYield _ sp :: _ =>
        elabFail env.fp "E_EFF_UNSUPPORTED_STMT" "'yield*' is only allowed inside 'Eff.do(function* () { ... })'." sp
    | .constDecl name ty? init sp :: rest => do
        checkFreshEffName env ctx effVars capScope name sp
        let isEffInit := isEffRawExpr capScope effVars init ||
          (match ty? with | some t => isEffReturnRawType t | none => false)
        if isEffInit then
          let annRet? ← match ty? with
            | some rawTy =>
                match ← resolveEffReturn env.fp env.typeResCtx sp rawTy with
                | some (_, rRef) => pure (some rRef)
                | none =>
                    elabFail env.fp "E_TYPE_MISMATCH"
                      s!"Effect binding '{name}' must have an 'Eff<...>' type annotation." sp
            | none => pure none
          let rhsRes ← elabEffExpr env capScope octx pf ctx effVars annRet? init
          let bodyRes ← elabEffFnBlock env capScope octx pf ctx (.cons name rhsRes.retTy effVars) expected? rest sp
          let extra := loc ++ octx.paramTys.map DataTy.toRTy
          let rhsW := rhsRes.weakenSlotsRight bodyRes.slots
          let bodyW := bodyRes.weakenSlotsLeft rhsRes.slots
          let bodyHead := moveEffVarToHead extra effΓ ((rhsRes.slots ++ bodyRes.slots).map EffSlot.toRTy) Γ_mod bodyW
          pure {
            retTy         := bodyRes.retTy
            slots         := rhsRes.slots ++ bodyRes.slots
            hSlotsAllowed := hSlotsAllowed_append rhsRes.hSlotsAllowed bodyRes.hSlotsAllowed
            term          := termLetIn rhsW bodyHead
            obls          := rhsRes.obls ++ bodyRes.obls
          }
        else
          let extra := loc ++ octx.paramTys.map DataTy.toRTy
          let ⟨τ, rhsRt⟩ : Σ τ : RefDataTy (projectPol brands),
              RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ ← match ty? with
            | some rawTy => do
                let τ ← resolveRawType env.fp env.typeResCtx sp rawTy
                let rt ← checkExpr env octx pf ctx τ init
                pure ⟨τ, rt⟩
            | none => synthExpr env octx pf ctx init
          let rhsC := octx.lc.closeSmart extra rhsRt.term
          let pfNext := pf.append (.bindLet rhsC .nil)
          let ctxNext : Ctx (projectPol brands) (((τ.erased.toRTy :: loc) ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) :=
            .cons name (.val τ) ctx
          let bodyRes ← elabEffFnBlock (loc := τ.erased.toRTy :: loc) env capScope octx pfNext ctxNext effVars expected? rest sp
          let rhsLift := liftPureTermToEff extra effΓ bodyRes.slots rhsRt.term
          pure {
            retTy         := bodyRes.retTy
            slots         := bodyRes.slots
            hSlotsAllowed := bodyRes.hSlotsAllowed
            term          := termLetIn rhsLift bodyRes.term
            obls          := rhsRt.obls ++ bodyRes.obls
          }
    | .ifStmt cond thn els sp :: rest => do
        if !els.isEmpty && !rest.isEmpty then
          elabFail env.fp "E_TRAILING_STMT"
            "Statements after an if/else block are not supported; place them inside the branches or use early return." sp
        else
          let ⟨elsStmts, _hEls⟩ :
              { s : List RawStmt // sizeOf s < 1 + (1 + sizeOf cond + sizeOf thn + sizeOf els + sizeOf sp) + sizeOf rest } :=
            match hE : els with
            | []           => ⟨rest, by omega⟩
            | eHead :: eTl => ⟨eHead :: eTl, by rw [← hE]; omega⟩
          match hCond : cond with
          | .bin "&&" l r spAnd =>
              have : sizeOf elsStmts <
                  1 + (1 + sizeOf (RawExpr.bin "&&" l r spAnd) + sizeOf thn + sizeOf els + sizeOf sp) + sizeOf rest := by
                rw [← hCond]; exact _hEls
              let ⟨es, _⟩ := flattenAndPair l r spAnd
              let (andRes, condObs) ← elabAndBundle env octx pf ctx es
              finishAndBranchEff env.fp sp octx pf ctx andRes condObs
                (fun pf' ctx' => elabEffFnBlock env capScope octx pf' ctx' effVars expected? thn sp)
                (fun pf' ctx' => elabEffFnBlock env capScope octx pf' ctx' effVars expected? elsStmts sp)
          | _ =>
              elabSingleNarrowBranchEff env octx pf ctx cond
                (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
                (fun pf' ctx' => elabEffFnBlock env capScope octx pf' ctx' effVars expected? thn sp)
                (fun pf' ctx' => elabEffFnBlock env capScope octx pf' ctx' effVars expected? elsStmts sp)
    | .switchStmt scrut cases sp :: rest => do
        if !rest.isEmpty then
          elabFail env.fp "E_TRAILING_STMT"
            "Statements after a 'switch' statement are not supported; return from every branch." sp
        else if cases.isEmpty then
          elabFail env.fp "E_SWITCH_EMPTY" "Empty 'switch' statement is not allowed." sp
        else
          let (items, default?) ← expandSwitchCasesAux (topCases := cases) env.fp cases (Nat.le_refl _)
          let plan ← classifySwitchScrut env octx pf ctx scrut
          let elabBody : ∀ {loc' : List (RTy tsPrimSig)},
              PathFrame tsPrimSig (projectPol brands) env.modName
                (octx.paramTys.map DataTy.toRTy ++ impTys) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ impTys) →
              Ctx (projectPol brands) ((loc' ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) →
              (body : List RawStmt) → sizeOf body < sizeOf cases → Span →
              ElabM (EffTermRes (projectPol brands) env.modName
                (loc' ++ octx.paramTys.map DataTy.toRTy) effΓ Γ_mod impTys allowedCaps allowedRes) :=
            fun pf' ctx' body hLt sp' =>
              have : sizeOf body < 1 + (1 + sizeOf scrut + sizeOf cases + sizeOf sp) + sizeOf rest := by omega
              elabEffFnBlock env capScope octx pf' ctx' effVars expected? body sp'
          match plan with
          | .direct dom =>
              validateSwitchItems env.fp dom items default? sp
              elabEffSwitchItems env octx scrut elabBody default? pf ctx items
          | .bound dom τ rhsRt =>
              validateSwitchItems env.fp dom items default? sp
              let extra := loc ++ octx.paramTys.map DataTy.toRTy
              let rhsC := octx.lc.closeSmart extra rhsRt.term
              let pfNext := pf.append (.bindLet rhsC .nil)
              let ctxNext : Ctx (projectPol brands) (((τ.erased.toRTy :: loc) ++ octx.paramTys.map DataTy.toRTy) ++ Γ_mod) :=
                .cons "<switch-scrut>" (.val τ) ctx
              let bodyRes ← elabEffSwitchItems env octx (.var "<switch-scrut>" sp) elabBody default? pfNext ctxNext items
              let rhsLift := liftPureTermToEff extra effΓ bodyRes.slots rhsRt.term
              pure {
                retTy         := bodyRes.retTy
                slots         := bodyRes.slots
                hSlotsAllowed := bodyRes.hSlotsAllowed
                term          := termLetIn rhsLift bodyRes.term
                obls          := rhsRt.obls ++ bodyRes.obls
              }
  termination_by (sizeOf stmts, 1)
end

end SoundTs
