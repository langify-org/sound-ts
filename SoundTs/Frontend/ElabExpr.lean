import SoundTs.Model.Contract
import SoundTs.Frontend.Ir
import SoundTs.Frontend.TypeRes
import SoundTs.Frontend.Narrow

/-!
  SoundTs/Frontend/ElabExpr.lean
  ===============================
  Frontend Layer C (imports ONLY `SoundTs.Model.Contract`, `SoundTs.Frontend.Ir`,
  `SoundTs.Frontend.TypeRes`, and `SoundTs.Frontend.Narrow`):
  - Pure bidirectional expression & statement elaborator (`synthExpr` / `checkExpr` / `checkStmts`)
    returning indexed `RefTerm`s so every `τ₁ → τ₂` value flow (`checkExpr`, `checkStmts`,
    function arguments, returns, typed `const` bindings, record/union construction, narrowed
    variables, and `Brand.wrap` / `Opaque.wrap`) MUST pass through the single audited
    `coerceRefTerm` / `coerceRefTermM` funnel in `SoundTs.Frontend.Narrow`.

  ZERO `Lean`, `Std`, `Ts.Cst`, `Extract`, `ElabEff`, `Elaborate`, `Verify`, `Cli`.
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

private def tryCoerceOrigVar {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m
      (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (name : String) (origBase : BaseTy) (origRef : RefBaseTy (projectPol brands) origBase)
    (expected : RefDataTy (projectPol brands)) (sp : Span) :
    Option (RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys expected) := do
  let origMem ← ctx.lookupOrigBase name origBase
  let origRt : RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys
      ⟨.plain origBase, ⟨origRef, []⟩⟩ := ⟨.var origMem, []⟩
  coerceRefTerm octx pf origRt expected sp

private def checkValidRawFields (fp : String) (fs : List (String × RawExpr)) (sp : Span) :
    ElabM { sorted : List (String × RawExpr) //
      sizeOf sorted = sizeOf fs ∧ fieldExprsWeight sorted = fieldExprsWeight fs } := do
  if hasDuplicateNames (fs.map (·.1)) then
    elabFail fp "E_DUPLICATE_FIELD" "Duplicate property name in object literal." sp
  for (k, _) in fs do
    checkValidFieldName fp k sp
  pure ⟨sortFields fs, sizeOf_sortFields fs, fieldExprsWeight_sortFields fs⟩

def checkOptionalAnn {brands : List BrandMeta} (env : ElabEnv brands)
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

private def memPushUnderLocal {a b : RTy tsPrimSig} {Γ : List (RTy tsPrimSig)} :
    ∀ {σ}, Mem (sig := tsPrimSig) σ (a :: Γ) → Mem (sig := tsPrimSig) σ (b :: a :: Γ)
  | _, .here    => .there .here
  | _, .there x => .there (.there x)

private def memPushUnderTwo {a b c : RTy tsPrimSig} {Γ : List (RTy tsPrimSig)} :
    ∀ {σ}, Mem (sig := tsPrimSig) σ (a :: Γ) → Mem (sig := tsPrimSig) σ (b :: c :: a :: Γ)
  | _, .here    => .there (.there .here)
  | _, .there x => .there (.there (.there x))

private def mkQuantifierTerm {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy tsPrimSig)} {elemRTy : RTy tsPrimSig}
    (isSome : Bool)
    (xsTerm : Term tsPrimSig pol m Γ (.list elemRTy))
    (predInParam : Term tsPrimSig pol m (elemRTy :: Γ) .bool) :
    Term tsPrimSig pol m Γ .bool :=
  let predInStep := predInParam.rename memPushUnderTwo
  let stepBody :=
    if isSome then Term.ite (.var .here) (.litBool true) predInStep
    else Term.ite (.var .here) predInStep (.litBool false)
  let stepCps := Term.lam (.lam (.lam (.app (.var (.there .here)) stepBody)))
  Term.app (.foldr stepCps (.lam (.var .here)) xsTerm) (.litBool (!isSome))

private def lookupRefFieldTy {pol : BoundaryPolicy} (target : String) :
    {fs : List (String × Bool × BaseTy)} → RefFields pol fs → Option (RefDataTy pol)
  | [], .nil => none
  | (k, opt, b) :: _, .cons _ _ hb hOpt rest =>
      if k == target then some ⟨⟨opt, b⟩, ⟨hb, hOpt⟩⟩ else lookupRefFieldTy target rest

private def needsCheckedForField (baseTy : DataTy) : RawExpr → Bool
  | .undefLit _ => true
  | .arrLit [] _ => true
  | .strLit _ _ => match baseTy.base with | .strEnum _ => true | _ => false
  | .obj _ _ => match baseTy.base with | .union _ _ => true | _ => false
  | .ite _ _ _ _ => baseTy.opt || match baseTy.base with | .strEnum _ | .union _ _ => true | _ => false
  | _ => false

private def asPlainRecord? {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    {b : BaseTy} → RefBaseTy pol b → Term tsPrimSig pol m Γ b.toRTy →
    Option (Σ fs : List (String × Bool × BaseTy), RefFields pol fs × Term tsPrimSig pol m Γ (fieldsToRTy fs))
  | .record fs, .record rfs _, t => some ⟨fs, rfs, t⟩
  | .str, _, _ | .big, _, _ | .bool, _, _ | .strEnum _, _, _
  | .list _ _, _, _ | .union _ _, _, _ | .brand _ _, _, _ => none

private def assembleSynthSpreadFields {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy tsPrimSig)} {recRTy : RTy tsPrimSig}
    (ovMap : List (String × Σ τ : RefDataTy pol, Term tsPrimSig pol m Γ τ.erased.toRTy)) :
    {baseFs : List (String × Bool × BaseTy)} → RefFields pol baseFs →
    Term tsPrimSig pol m (recRTy :: Γ) (fieldsToRTy baseFs) →
    (Σ resFs : List (String × Bool × BaseTy),
      RefFields pol resFs × Term tsPrimSig pol m (recRTy :: Γ) (fieldsToRTy resFs))
  | [], .nil, _ => ⟨[], .nil, .lit .unit⟩
  | (k, opt, b) :: _, .cons _ _ hb hOpt restRfs, curRec =>
      let ⟨tailFs, tailRfs, tailT⟩ := assembleSynthSpreadFields ovMap restRfs (.snd curRec)
      match lookupAssoc ovMap k with
      | some ⟨ovTy, ovT⟩ =>
          ⟨(k, ovTy.erased.opt, ovTy.erased.base) :: tailFs,
           .cons k ovTy.erased.opt ovTy.base ovTy.optRefs tailRfs,
           .pair (ovT.rename .there) tailT⟩
      | none =>
          ⟨(k, opt, b) :: tailFs,
           .cons k opt hb hOpt tailRfs,
           .pair (.fst curRec) tailT⟩

private def assembleCheckedSpreadFields {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)} {recRTy : RTy tsPrimSig}
    (fp : String) (sp : Span)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pfNext : PathFrame tsPrimSig (projectPol brands) m
      (octx.paramTys.map DataTy.toRTy ++ impTys) ((recRTy :: extra) ++ impTys))
    (ovMap : List (String × Σ τ : RefDataTy (projectPol brands),
      Term tsPrimSig (projectPol brands) m (extra ++ Γ_mod) τ.erased.toRTy)) :
    {baseFs : List (String × Bool × BaseTy)} → RefFields (projectPol brands) baseFs →
    {expFs : List (String × Bool × BaseTy)} → RefFields (projectPol brands) expFs →
    Term tsPrimSig (projectPol brands) m ((recRTy :: extra) ++ Γ_mod) (fieldsToRTy baseFs) →
    ElabM (Term tsPrimSig (projectPol brands) m ((recRTy :: extra) ++ Γ_mod) (fieldsToRTy expFs) ×
      List (CallObl (projectPol brands) impTys))
  | [], .nil, expFs, expRfs, _ =>
      match expFs, expRfs with
      | [], .nil => pure (.lit .unit, [])
      | _ :: _, .cons _ _ _ _ _ => elabFail fp "E_FIELD_MISMATCH" "Record spread field count mismatch." sp
  | (bk, bOpt, bBase) :: _, .cons _ _ bHb bHOpt bRest, expFs, expRfs, curRec =>
      match expFs, expRfs with
      | [], .nil => elabFail fp "E_FIELD_MISMATCH" "Record spread field count mismatch." sp
      | (ek, eOpt, eBase) :: _, .cons _ _ eHb eHOpt eRest => do
          if bk != ek then
            elabFail fp "E_FIELD_MISMATCH" s!"Record spread field '{bk}' does not match expected '{ek}'." sp
          let (tailT, tailObs) ← assembleCheckedSpreadFields fp sp octx pfNext ovMap bRest eRest (.snd curRec)
          let expFieldTy : RefDataTy (projectPol brands) := ⟨⟨eOpt, eBase⟩, ⟨eHb, eHOpt⟩⟩
          match lookupAssoc ovMap ek with
          | some ⟨ovTy, ovT⟩ =>
              if hEq : ovTy.erased = expFieldTy.erased then
                let headT : Term tsPrimSig (projectPol brands) m ((recRTy :: extra) ++ Γ_mod) expFieldTy.erased.toRTy :=
                  (hEq ▸ ovT).rename .there
                pure (.pair headT tailT, tailObs)
              else
                elabFail fp "E_TYPE_MISMATCH"
                  s!"Spread override for '.{ek}' has type '{ovTy.erased.pretty}', expected '{expFieldTy.erased.pretty}'." sp
          | none =>
              let projRt : RefTerm (projectPol brands) m ((recRTy :: extra) ++ Γ_mod) impTys
                  ⟨⟨bOpt, bBase⟩, ⟨bHb, bHOpt⟩⟩ := ⟨.fst curRec, []⟩
              let coerced ← coerceRefTermM fp sp octx pfNext projRt expFieldTy
              pure (.pair coerced.term tailT, coerced.obls ++ tailObs)

private def memInsertCpsK {τB τA : RTy tsPrimSig} {Γ : List (RTy tsPrimSig)} :
    ∀ {σ}, Mem (sig := tsPrimSig) σ (τB :: τA :: Γ) →
      Mem (sig := tsPrimSig) σ (τB :: .arr τB τB :: τA :: Γ)
  | _, .here             => .here
  | _, .there .here      => .there (.there .here)
  | _, .there (.there y) => .there (.there (.there y))

private def memComposeTwo {τB τA : RTy tsPrimSig} {Γ₁ Γ₂ Γ₃ : List (RTy tsPrimSig)}
    (fAcc : ∀ {σ}, Mem (sig := tsPrimSig) σ Γ₁ → Mem (sig := tsPrimSig) σ (τB :: Γ₂))
    (fItem : ∀ {σ}, Mem (sig := tsPrimSig) σ Γ₂ → Mem (sig := tsPrimSig) σ (τA :: Γ₃))
    {σ : RTy tsPrimSig} (m : Mem (sig := tsPrimSig) σ Γ₁) :
    Mem (sig := tsPrimSig) σ (τB :: τA :: Γ₃) :=
  match fAcc m with
  | .here    => .here
  | .there x => .there (fItem x)

private def withCallbackParam {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)} {α : Type}
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m
      (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (name : String) (ty : RefDataTy (projectPol brands))
    (k : CallbackScope (projectPol brands) m impTys Γ_mod extra octx ty → ElabM α) : ElabM α :=
  k (enterCallbackParam octx pf ctx name ty)

private theorem lex3_of_le_lt {w₁ w₂ s₁ s₂ t₁ t₂ : Nat}
    (hw : w₁ ≤ w₂) (hs : s₁ < s₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (w₁, s₁, t₁) (w₂, s₂, t₂) :=
  match Nat.lt_or_eq_of_le hw with
  | .inl h => .left _ _ h
  | .inr h => h ▸ .right _ (.left _ _ hs)

private theorem lex3_of_eq_eq_lt {w s t₁ t₂ : Nat} (ht : t₁ < t₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (w, s, t₁) (w, s, t₂) :=
  .right _ (.right _ ht)

local macro "elab_dec" : tactic =>
  `(tactic|
    all_goals (
      try dsimp only [WellFoundedRelation.rel, InvImage]
      first
      | exact .left _ _ (by omega)
      | exact lex3_of_eq_eq_lt (by omega)
      | (try simp only [exprWeight, exprsWeight, fieldExprsWeight, stmtsWeight, stmtWeight, switchCasesWeight,
           RawExpr.bin.sizeOf_spec, RawExpr.un.sizeOf_spec, RawExpr.obj.sizeOf_spec,
           RawExpr.objSpread.sizeOf_spec, RawExpr.arrLit.sizeOf_spec, RawExpr.prop.sizeOf_spec,
           RawExpr.listLen.sizeOf_spec, RawExpr.listMap.sizeOf_spec, RawExpr.listFilter.sizeOf_spec,
           RawExpr.listSome.sizeOf_spec, RawExpr.listEvery.sizeOf_spec, RawExpr.listIncludes.sizeOf_spec,
           RawExpr.listReduce.sizeOf_spec,
           RawExpr.strStartsWith.sizeOf_spec, RawExpr.ite.sizeOf_spec, RawExpr.call.sizeOf_spec,
           RawExpr.wrap.sizeOf_spec, RawExpr.unwrap.sizeOf_spec,
           RawStmt.constDecl.sizeOf_spec, RawStmt.ifStmt.sizeOf_spec, RawStmt.switchStmt.sizeOf_spec,
           RawStmt.ret.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec,
           List.length_cons, List.length_nil, Prod.mk.sizeOf_spec,
           Option.some.sizeOf_spec, Option.none.sizeOf_spec]
         first
         | exact .left _ _ (by omega)
         | exact lex3_of_le_lt (by omega) (by omega)
         | exact lex3_of_eq_eq_lt (by omega))))

def splitIfElseStmts (fp : String) (cond : RawExpr) (thn els rest : List RawStmt) (sp : Span) :
    ElabM { s : List RawStmt //
      sizeOf s < 1 + (1 + sizeOf cond + sizeOf thn + sizeOf els + sizeOf sp) + sizeOf rest ∧
      stmtsWeight s ≤ stmtsWeight (.ifStmt cond thn els sp :: rest) } :=
  if !els.isEmpty && !rest.isEmpty then
    elabFail fp "E_TRAILING_STMT"
      "Statements after an if/else block are not supported; place them inside the branches or use early return." sp
  else
    pure <| match hE : els with
      | []           => ⟨rest, by omega, by simp [stmtsWeight, stmtWeight]⟩
      | eHead :: eTl => ⟨eHead :: eTl, by rw [← hE]; omega, by simp [stmtsWeight, stmtWeight]; omega⟩

private structure SwitchItem (topCases : List RawSwitchCase) where
  label   : String
  body    : List RawStmt
  span    : Span
  hBound  : sizeOf body < sizeOf topCases
  hWBound : stmtsWeight body < 1 + switchCasesWeight topCases

private structure SwitchDefault (topCases : List RawSwitchCase) where
  body    : List RawStmt
  span    : Span
  hBound  : sizeOf body < sizeOf topCases
  hWBound : stmtsWeight body < 1 + switchCasesWeight topCases

private inductive SwitchDomain where
  | union   (disc : String) (tags : List String)
  | strEnum (lits : List String)
  | str

private inductive SwitchScrutPlan (pol : BoundaryPolicy) (m : Mod)
    (Γ impTys : List (RTy tsPrimSig)) (scrut : RawExpr) where
  | direct (dom : SwitchDomain) (hZero : exprWeight scrut = 0)
  | bound  (dom : SwitchDomain) (τ : RefDataTy pol) (rt : RefTerm pol m Γ impTys τ)

private def expandSwitchCasesAux {topCases : List RawSwitchCase} (fp : String) :
    (cases : List RawSwitchCase) → sizeOf cases ≤ sizeOf topCases →
    switchCasesWeight cases ≤ switchCasesWeight topCases →
    ElabM (List (SwitchItem topCases) × Option (SwitchDefault topCases))
  | [], _, _ => pure ([], none)
  | c :: rest, hLe, hWLe => do
      have hBody : sizeOf c.stmts < sizeOf topCases := by
        have : sizeOf c.stmts < sizeOf (c :: rest) := by
          cases c; simp; omega
        omega
      have hRest : sizeOf rest ≤ sizeOf topCases := by
        have : sizeOf rest < sizeOf (c :: rest) := by simp; omega
        omega
      have hWBody : stmtsWeight c.stmts < 1 + switchCasesWeight topCases := by
        cases c with | mk _ ss _ =>
          simp only [switchCasesWeight] at hWLe
          dsimp only
          omega
      have hWRest : switchCasesWeight rest ≤ switchCasesWeight topCases := by
        cases c with | mk _ ss _ =>
          simp only [switchCasesWeight] at hWLe
          omega
      let (restItems, restDef?) ← expandSwitchCasesAux fp rest hRest hWRest
      if c.labels.isEmpty then
        if restDef?.isSome then
          elabFail fp "E_SWITCH_SYNTAX" "Duplicate 'default:' clause in 'switch' statement." c.span
        else
          pure (restItems, some ⟨c.stmts, c.span, hBody, hWBody⟩)
      else
        let curItems := c.labels.map fun lbl => ⟨lbl, c.stmts, c.span, hBody, hWBody⟩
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
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (scrut : RawExpr)
    (synthScrut : ElabM (Σ τ : RefDataTy (projectPol brands),
      RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ)) :
    ElabM (SwitchScrutPlan (projectPol brands) env.modName (extra ++ Γ_mod) impTys scrut) := do
  let directHit? : Option (ElabM (SwitchScrutPlan (projectPol brands) env.modName (extra ++ Γ_mod) impTys scrut)) :=
    match scrut with
    | .prop (.var vName _) field _ =>
        match ctx.lookup vName with
        | some ⟨.narrowedSingle disc curTag _ _ _, _⟩ =>
            if field == disc then some (pure (.direct (.union disc [curTag]) rfl))
            else none
        | some ⟨.narrowedSub disc (vs := remVs) _ _ _, _⟩ =>
            if field == disc then some (pure (.direct (.union disc (remVs.map (·.1))) rfl))
            else none
        | some ⟨.val ⟨⟨false, origBase⟩, _⟩, _⟩ =>
            match unwrapBaseUnion brands origBase with
            | some (disc, vs) =>
                if field == disc then some (pure (.direct (.union disc (vs.map (·.1))) rfl))
                else none
            | none => none
        | _ => none
    | .var vName spVar =>
        match ctx.lookup vName with
        | some ⟨.narrowedStrLit curLit _ _, _⟩ =>
            some (pure (.direct (.strEnum [curLit]) rfl))
        | some ⟨.narrowedStrEnum remLits _ _, _⟩ =>
            some (pure (.direct (.strEnum remLits) rfl))
        | some ⟨.val ⟨⟨false, _⟩, ⟨origRef, _⟩⟩, mem⟩ =>
            match unwrapTransparent (brands := brands) (m := env.modName) origRef (.var mem) with
            | ⟨.strEnum lits, _, _⟩ => some (pure (.direct (.strEnum lits) rfl))
            | ⟨.str, _, _⟩          => some (pure (.direct .str rfl))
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
    let ⟨τ, rt⟩ ← synthScrut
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

private structure ValidatedSwitch (pol : BoundaryPolicy) (m : Mod)
    (Γ impTys : List (RTy tsPrimSig)) (scrut : RawExpr) (topCases : List RawSwitchCase) where
  items    : List (SwitchItem topCases)
  default? : Option (SwitchDefault topCases)
  scrutRes : PLift (exprWeight scrut = 0) ⊕ (Σ τ : RefDataTy pol, RefTerm pol m Γ impTys τ)

private def prepareSwitch {brands : List BrandMeta}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (env : ElabEnv brands)
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (scrut : RawExpr) (cases : List RawSwitchCase) (rest : List RawStmt) (sp : Span)
    (synthScrut : ElabM (Σ τ : RefDataTy (projectPol brands),
      RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ)) :
    ElabM (ValidatedSwitch (projectPol brands) env.modName (extra ++ Γ_mod) impTys scrut cases) := do
  if !rest.isEmpty then
    elabFail env.fp "E_TRAILING_STMT"
      "Statements after a 'switch' statement are not supported; return from every branch." sp
  else if cases.isEmpty then
    elabFail env.fp "E_SWITCH_EMPTY" "Empty 'switch' statement is not allowed." sp
  else
    let (items, default?) ← expandSwitchCasesAux (topCases := cases) env.fp cases (Nat.le_refl _) (Nat.le_refl _)
    let plan ← classifySwitchScrut env ctx scrut synthScrut
    match plan with
    | .direct dom hZero =>
        validateSwitchItems env.fp dom items default? sp
        pure { items := items, default? := default?, scrutRes := .inl ⟨hZero⟩ }
    | .bound dom τ rhsRt =>
        validateSwitchItems env.fp dom items default? sp
        pure { items := items, default? := default?, scrutRes := .inr ⟨τ, rhsRt⟩ }

/-- Unified `switch` statement elaborator (validation + direct/bound scrutinee dispatch +
    decision-chain emission) shared across pure (`checkStmts`) and effect (`elabEffStmts`) blocks. -/
def elabSwitchStmt {brands : List BrandMeta}
    {impTys Γ_mod idx : List (RTy tsPrimSig)}
    (toExtra : List (RTy tsPrimSig) → List (RTy tsPrimSig))
    (hCons : ∀ a l, toExtra (a :: l) = a :: toExtra l)
    (Res : List (RTy tsPrimSig) → Type)
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) env.modName
      (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra idx ++ impTys))
    (ctx : Ctx (projectPol brands) (toExtra idx ++ Γ_mod))
    (scrut : RawExpr) (cases : List RawSwitchCase) (rest : List RawStmt) (sp : Span)
    (synthScrut : ElabM (Σ τ : RefDataTy (projectPol brands),
      RefTerm (projectPol brands) env.modName (toExtra idx ++ Γ_mod) impTys τ))
    (branchSingle : ∀ {idx' : List (RTy tsPrimSig)},
      PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra idx' ++ impTys) →
      Ctx (projectPol brands) (toExtra idx' ++ Γ_mod) →
      (cond : RawExpr) → exprWeight cond = 0 →
      (∀ {k},
        PathFrame tsPrimSig (projectPol brands) env.modName
          (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra k ++ impTys) →
        Ctx (projectPol brands) (toExtra k ++ Γ_mod) → ElabM (Res k)) →
      (∀ {k},
        PathFrame tsPrimSig (projectPol brands) env.modName
          (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra k ++ impTys) →
        Ctx (projectPol brands) (toExtra k ++ Γ_mod) → ElabM (Res k)) →
      ElabM (Res idx'))
    (wrapLet : ∀ {τ : RefDataTy (projectPol brands)},
      RefTerm (projectPol brands) env.modName (toExtra idx ++ Γ_mod) impTys τ →
      Res (τ.erased.toRTy :: idx) → Res idx)
    (elabBody : ∀ {idx'},
      PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra idx' ++ impTys) →
      Ctx (projectPol brands) (toExtra idx' ++ Γ_mod) →
      (body : List RawStmt) → sizeOf body < sizeOf cases →
      stmtsWeight body < 1 + switchCasesWeight cases → Span →
      ElabM (Res idx')) :
    ElabM (Res idx) := do
  let sw ← prepareSwitch env ctx scrut cases rest sp synthScrut
  let rec go (scrutExpr : RawExpr) (hScrutW : exprWeight scrutExpr = 0) {cur : List (RTy tsPrimSig)}
      (pfC : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra cur ++ impTys))
      (ctxC : Ctx (projectPol brands) (toExtra cur ++ Γ_mod)) :
      List (SwitchItem cases) → ElabM (Res cur)
    | [] =>
        match sw.default? with
        | some d => elabBody pfC ctxC d.body d.hBound d.hWBound d.span
        | none =>
            elabFail env.fp "E_NON_EXHAUSTIVE_SWITCH"
              "Non-exhaustive 'switch' statement." (rawSpan scrutExpr)
    | [item] =>
        match sw.default? with
        | none => elabBody pfC ctxC item.body item.hBound item.hWBound item.span
        | some d =>
            let cond : RawExpr := .bin "===" scrutExpr (.strLit item.label item.span) item.span
            have hCondW : exprWeight cond = 0 := by simp [cond, exprWeight, hScrutW]
            branchSingle pfC ctxC cond hCondW
              (fun pf' ctx' => elabBody pf' ctx' item.body item.hBound item.hWBound item.span)
              (fun pf' ctx' => elabBody pf' ctx' d.body d.hBound d.hWBound d.span)
    | item :: next :: tail =>
        let cond : RawExpr := .bin "===" scrutExpr (.strLit item.label item.span) item.span
        have hCondW : exprWeight cond = 0 := by simp [cond, exprWeight, hScrutW]
        branchSingle pfC ctxC cond hCondW
          (fun pf' ctx' => elabBody pf' ctx' item.body item.hBound item.hWBound item.span)
          (fun pf' ctx' => go scrutExpr hScrutW pf' ctx' (next :: tail))
  match sw.scrutRes with
  | .inl ⟨hZero⟩ => go scrut hZero pf ctx sw.items
  | .inr ⟨τ, rhsRt⟩ =>
      let rhsC := octx.lc.closeSmart (toExtra idx) rhsRt.term
      let pfNext : PathFrame tsPrimSig (projectPol brands) env.modName
          (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra (τ.erased.toRTy :: idx) ++ impTys) :=
        hCons τ.erased.toRTy idx ▸ pf.append (.bindLet rhsC .nil)
      let ctxNext : Ctx (projectPol brands) (toExtra (τ.erased.toRTy :: idx) ++ Γ_mod) :=
        hCons τ.erased.toRTy idx ▸ .cons "<switch-scrut>" (.val τ) ctx
      let bodyRes ← go (.var "<switch-scrut>" sp) rfl (cur := τ.erased.toRTy :: idx) pfNext ctxNext sw.items
      pure (wrapLet rhsRt bodyRes)

set_option maxHeartbeats 1000000 in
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
        let ⟨es, hSz, hW⟩ := flattenAndPair l r sp
        have : sizeOf es - es.length < 1 + sizeOf "&&" + sizeOf l + sizeOf r + sizeOf sp := by
          simp only [RawExpr.bin.sizeOf_spec] at hSz; exact hSz
        have : exprsWeight es = exprWeight l + exprWeight r := by simpa [exprWeight] using hW
        let rt ← elabAndChainBool env octx pf ctx es
        pure ⟨RefDataTy.plain (.plain .bool), rt⟩
    | .bin "||" l r sp => do
        let ⟨es, hSz, hW⟩ := flattenOrPair l r sp
        have : sizeOf es - es.length < 1 + sizeOf "||" + sizeOf l + sizeOf r + sizeOf sp := by
          simp only [RawExpr.bin.sizeOf_spec] at hSz; exact hSz
        have : exprsWeight es = exprWeight l + exprWeight r := by simpa [exprWeight] using hW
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
        let ⟨sorted, hSz, hW⟩ ← checkValidRawFields env.fp fs sp
        have : sizeOf sorted < 1 + sizeOf fs + sizeOf sp := by rw [hSz]; omega
        have : fieldExprsWeight sorted ≤ fieldExprsWeight fs := by rw [hW]; exact Nat.le_refl _
        let (⟨fields, rfs, t⟩, obs) ← synthRecordFields env octx pf ctx sorted
        pure ⟨⟨.plain (.record fields), ⟨.record rfs [], []⟩⟩, ⟨t, obs⟩⟩
    | .objSpread base overrides sp => do
        let ⟨baseTy, baseRt⟩ ← synthExpr env octx pf ctx base
        match baseTy, baseRt with
        | ⟨⟨true, b⟩, _⟩, _ =>
            elabFail env.fp "E_SPREAD_UNSUPPORTED"
              s!"Cannot spread optional type '{b.pretty} | undefined'; only plain non-optional records can be spread." sp
        | ⟨⟨false, other⟩, ⟨rb, _⟩⟩, ⟨baseT, baseObs⟩ =>
            match asPlainRecord? rb baseT with
            | some ⟨baseFs, baseRfs, recT⟩ =>
                let ⟨sortedOvs, hSz, hW⟩ ← checkValidRawFields env.fp overrides sp
                have : sizeOf sortedOvs < 1 + sizeOf base + sizeOf overrides + sizeOf sp := by rw [hSz]; omega
                have : fieldExprsWeight sortedOvs ≤ exprWeight base + fieldExprsWeight overrides := by rw [hW]; omega
                let (ovMap, ovObs) ← elabSpreadOverrides false env octx pf ctx baseRfs sortedOvs sp
                let ⟨resFs, resRfs, bodyT⟩ := assembleSynthSpreadFields (recRTy := fieldsToRTy baseFs) ovMap baseRfs (.var .here)
                pure ⟨⟨.plain (.record resFs), ⟨.record resRfs [], []⟩⟩, ⟨termLetIn recT bodyT, baseObs ++ ovObs⟩⟩
            | none =>
                elabFail env.fp "E_SPREAD_UNSUPPORTED"
                  s!"Object spread is only allowed on plain records, not '{other.pretty}' (Brand, Opaque, Secret, union, and list spreads are forbidden)." sp
    | .arrLit elems sp =>
        match elems with
        | [] =>
            elabFail env.fp "E_EMPTY_ARRAY_NEEDS_TYPE"
              "Empty array literal '[]' requires an expected 'List<T>' / 'readonly T[]' type." sp
        | [e0] => do
            let ⟨τ0, rt0⟩ ← synthExpr env octx pf ctx e0
            pure ⟨⟨.plain (.list τ0.erased.opt τ0.erased.base),
                   ⟨.list τ0.erased.opt τ0.base τ0.optRefs [], []⟩⟩,
                  ⟨.cons rt0.term .nil, rt0.obls⟩⟩
        | e0 :: rest => do
            let ⟨τ0, rt0⟩ ← synthExpr env octx pf ctx e0
            let elemPlain := RefDataTy.plain τ0.erased
            let (restT, restObs) ← checkArrayElems env octx pf ctx elemPlain rest
            pure ⟨⟨.plain (.list τ0.erased.opt τ0.erased.base),
                   ⟨.list τ0.erased.opt (RefBaseTy.plain τ0.erased.base) [] [], []⟩⟩,
                  ⟨.cons rt0.term restT, rt0.obls ++ restObs⟩⟩
    | .listLen target sp => do
        let ⟨τ, rt⟩ ← synthExpr env octx pf ctx target
        match τ, rt with
        | ⟨⟨true, b⟩, _⟩, _ =>
            elabFail env.fp "E_NULLABLE_DEREF"
              s!"Cannot read '.length' on optional '{b.pretty} | undefined' before narrowing." sp
        | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
            match unwrapTransparent rb t with
            | ⟨.list elemOpt elemBase, _, listT⟩ =>
                let lenStep : Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod)
                    (.arr (optRTy elemOpt elemBase.toRTy) (.arr (.base .big) (.base .big))) :=
                  .lam (.lam (.prim2 .bigAdd (.var .here) (.lit (.big 1))))
                pure ⟨RefDataTy.plain (.plain .big), ⟨.foldr lenStep (.lit (.big 0)) listT, obs⟩⟩
            | ⟨.str, _, _⟩ =>
                elabFail env.fp "E_NUMBER_FORBIDDEN"
                  "'string.length' is not supported; '.length' is only supported on List<T> via BigInt(xs.length) or literal comparison." sp
            | ⟨other, _, _⟩ =>
                elabFail env.fp "E_TYPE_MISMATCH"
                  s!"'.length' requires 'List<T>' / 'readonly T[]', got '{other.pretty}'." sp
    | .strStartsWith target prefExpr sp => do
        let ⟨τ, rt⟩ ← synthExpr env octx pf ctx target
        match τ, rt with
        | ⟨⟨true, b⟩, _⟩, _ =>
            elabFail env.fp "E_NULLABLE_DEREF"
              s!"Cannot call '.startsWith' on optional '{b.pretty} | undefined' before narrowing." sp
        | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
            let sTerm ← match unwrapTransparent rb t with
              | ⟨.str, _, ls⟩          => pure ls
              | ⟨.strEnum lits, _, le⟩ => pure (strEnumToStringTerm lits le)
              | ⟨other, _, _⟩ =>
                  elabFail env.fp "E_TYPE_MISMATCH"
                    s!"'.startsWith' requires 'string', got '{other.pretty}'." sp
            let prefRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain .str)) prefExpr
            pure ⟨RefDataTy.plain (.plain .bool), ⟨.pred2 .strStartsWith sTerm prefRt.term, obs ++ prefRt.obls⟩⟩
    | .listMap target pName pTy? retTy? body sp =>
        elabListMap env octx pf ctx none target pName pTy? retTy? body sp
    | .listFilter target pName pTy? retTy? body sp => do
        let ⟨xsTy, xsRt⟩ ← synthExpr env octx pf ctx target
        match xsTy, xsRt with
        | ⟨⟨true, b⟩, _⟩, _ =>
            elabFail env.fp "E_NULLABLE_DEREF"
              s!"Cannot call '.filter' on optional '{b.pretty} | undefined' before narrowing." sp
        | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
            match unwrapTransparent rb t with
            | ⟨.list elemOpt elemBase, .list _ elemRb elemOptRefs _, xsTerm⟩ =>
                checkFreshBind env ctx pName sp
                let itemTy : RefDataTy (projectPol brands) := ⟨⟨elemOpt, elemBase⟩, ⟨elemRb, elemOptRefs⟩⟩
                checkOptionalAnn env itemTy pTy? s!"'.filter' parameter '{pName}'" sp
                checkOptionalAnn env (RefDataTy.plain (.plain .bool)) retTy? "'.filter' return type" sp
                withCallbackParam octx pf ctx pName itemTy fun sc => do
                  let predRt ← checkStmts env sc.octx' sc.pf' sc.ctx' (RefDataTy.plain (.plain .bool)) body sp
                  let predInStep := (sc.toHead predRt.term).rename memPushUnderLocal
                  let step := Term.lam (.lam (.ite predInStep (.cons (.var (.there .here)) (.var .here)) (.var .here)))
                  pure ⟨⟨.plain (.list elemOpt elemBase), ⟨.list elemOpt elemRb elemOptRefs [], []⟩⟩,
                        ⟨.foldr step .nil xsTerm, obs ++ predRt.obls⟩⟩
            | ⟨other, _, _⟩ =>
                elabFail env.fp "E_TYPE_MISMATCH"
                  s!"'.filter' requires 'List<T>' / 'readonly T[]', got '{other.pretty}'." sp
    | .listSome target pName pTy? retTy? body sp => do
        let ⟨xsTy, xsRt⟩ ← synthExpr env octx pf ctx target
        match xsTy, xsRt with
        | ⟨⟨true, b⟩, _⟩, _ =>
            elabFail env.fp "E_NULLABLE_DEREF"
              s!"Cannot call '.some' on optional '{b.pretty} | undefined' before narrowing." sp
        | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
            match unwrapTransparent rb t with
            | ⟨.list elemOpt elemBase, .list _ elemRb elemOptRefs _, xsTerm⟩ =>
                checkFreshBind env ctx pName sp
                let itemTy : RefDataTy (projectPol brands) := ⟨⟨elemOpt, elemBase⟩, ⟨elemRb, elemOptRefs⟩⟩
                checkOptionalAnn env itemTy pTy? s!"'.some' parameter '{pName}'" sp
                checkOptionalAnn env (RefDataTy.plain (.plain .bool)) retTy? "'.some' return type" sp
                withCallbackParam octx pf ctx pName itemTy fun sc => do
                  let predRt ← checkStmts env sc.octx' sc.pf' sc.ctx' (RefDataTy.plain (.plain .bool)) body sp
                  pure ⟨RefDataTy.plain (.plain .bool),
                        ⟨mkQuantifierTerm true xsTerm (sc.toHead predRt.term), obs ++ predRt.obls⟩⟩
            | ⟨other, _, _⟩ =>
                elabFail env.fp "E_TYPE_MISMATCH"
                  s!"'.some' requires 'List<T>' / 'readonly T[]', got '{other.pretty}'." sp
    | .listEvery target pName pTy? retTy? body sp => do
        let ⟨xsTy, xsRt⟩ ← synthExpr env octx pf ctx target
        match xsTy, xsRt with
        | ⟨⟨true, b⟩, _⟩, _ =>
            elabFail env.fp "E_NULLABLE_DEREF"
              s!"Cannot call '.every' on optional '{b.pretty} | undefined' before narrowing." sp
        | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
            match unwrapTransparent rb t with
            | ⟨.list elemOpt elemBase, .list _ elemRb elemOptRefs _, xsTerm⟩ =>
                checkFreshBind env ctx pName sp
                let itemTy : RefDataTy (projectPol brands) := ⟨⟨elemOpt, elemBase⟩, ⟨elemRb, elemOptRefs⟩⟩
                checkOptionalAnn env itemTy pTy? s!"'.every' parameter '{pName}'" sp
                checkOptionalAnn env (RefDataTy.plain (.plain .bool)) retTy? "'.every' return type" sp
                withCallbackParam octx pf ctx pName itemTy fun sc => do
                  let predRt ← checkStmts env sc.octx' sc.pf' sc.ctx' (RefDataTy.plain (.plain .bool)) body sp
                  pure ⟨RefDataTy.plain (.plain .bool),
                        ⟨mkQuantifierTerm false xsTerm (sc.toHead predRt.term), obs ++ predRt.obls⟩⟩
            | ⟨other, _, _⟩ =>
                elabFail env.fp "E_TYPE_MISMATCH"
                  s!"'.every' requires 'List<T>' / 'readonly T[]', got '{other.pretty}'." sp
    | .listIncludes target arg sp => do
        let ⟨xsTy, xsRt⟩ ← synthExpr env octx pf ctx target
        match xsTy, xsRt with
        | ⟨⟨true, b⟩, _⟩, _ =>
            elabFail env.fp "E_NULLABLE_DEREF"
              s!"Cannot call '.includes' on optional '{b.pretty} | undefined' before narrowing." sp
        | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
            let primErr := "'.includes' is only supported on lists of immutable primitives (string, bigint, boolean, string-literal enum, or transparent Brand over them) to preserve Lean ≡ V8 equality semantics."
            match unwrapTransparent rb t with
            | ⟨.list true _, _, _⟩ =>
                elabFail env.fp "E_TYPE_MISMATCH" primErr sp
            | ⟨.list false elemBase, .list _ elemRb _ _, xsTerm⟩ =>
                let elemRTy := elemBase.toRTy
                let itemVar : Term tsPrimSig (projectPol brands) env.modName
                    (.bool :: .arr .bool .bool :: elemRTy :: elemRTy :: (extra ++ Γ_mod)) elemRTy :=
                  .var (.there (.there .here))
                let valVar : Term tsPrimSig (projectPol brands) env.modName
                    (.bool :: .arr .bool .bool :: elemRTy :: elemRTy :: (extra ++ Γ_mod)) elemRTy :=
                  .var (.there (.there (.there .here)))
                let eqTerm? : Option (Term tsPrimSig (projectPol brands) env.modName
                    (.bool :: .arr .bool .bool :: elemRTy :: elemRTy :: (extra ++ Γ_mod)) .bool) :=
                  match unwrapTransparent (brands := brands) (m := env.modName) elemRb itemVar,
                        unwrapTransparent (brands := brands) (m := env.modName) elemRb valVar with
                  | ⟨.str, _, iT⟩, ⟨.str, _, vT⟩ => some (.pred2 .strEq iT vT)
                  | ⟨.big, _, iT⟩, ⟨.big, _, vT⟩ => some (.pred2 .bigEq iT vT)
                  | ⟨.bool, _, iT⟩, ⟨.bool, _, vT⟩ =>
                      some (.ite iT vT (.ite vT (.litBool false) (.litBool true)))
                  | ⟨.strEnum lits, _, iT⟩, ⟨.strEnum lits₂, _, vT⟩ =>
                      some (.pred2 .strEq (strEnumToStringTerm lits iT) (strEnumToStringTerm lits₂ vT))
                  | _, _ => none
                match eqTerm? with
                | none => elabFail env.fp "E_TYPE_MISMATCH" primErr sp
                | some eqTerm =>
                    let valRt ← checkExpr env octx pf ctx (RefDataTy.plain (.plain elemBase)) arg
                    let stepBody : Term tsPrimSig (projectPol brands) env.modName
                        (.bool :: .arr .bool .bool :: elemRTy :: elemRTy :: (extra ++ Γ_mod)) .bool :=
                      .ite (.var .here) (.litBool true) eqTerm
                    let stepCps : Term tsPrimSig (projectPol brands) env.modName
                        (elemRTy :: (extra ++ Γ_mod))
                        (.arr elemRTy (.arr (.arr .bool .bool) (.arr .bool .bool))) :=
                      .lam (.lam (.lam (.app (.var (.there .here)) stepBody)))
                    let foldRes : Term tsPrimSig (projectPol brands) env.modName
                        (elemRTy :: (extra ++ Γ_mod)) .bool :=
                      .app (.foldr stepCps (.lam (.var .here)) (xsTerm.rename .there)) (.litBool false)
                    pure ⟨RefDataTy.plain (.plain .bool), ⟨termLetIn valRt.term foldRes, obs ++ valRt.obls⟩⟩
            | ⟨other, _, _⟩ =>
                elabFail env.fp "E_TYPE_MISMATCH"
                  s!"'.includes' requires 'List<T>' / 'readonly T[]', got '{other.pretty}'." sp
    | .listReduce target accName accTy? itemName itemTy? retTy? body init sp =>
        elabListReduce env octx pf ctx none target accName accTy? itemName itemTy? retTy? body init sp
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
              | ⟨.list _ _, _, _⟩ =>
                  if field == "length" then
                    elabFail env.fp "E_NUMBER_FORBIDDEN"
                      "Direct '.length' produces JS 'number'; use 'BigInt(xs.length)' or compare against a non-negative integer literal (e.g. 'xs.length > 0')." sp
                  else
                    elabFail env.fp "E_NOT_RECORD" s!"Cannot read property '.{field}' on list." sp
              | ⟨.str, _, _⟩ =>
                  if field == "length" then
                    elabFail env.fp "E_NUMBER_FORBIDDEN"
                      "'string.length' is not supported (produces JS 'number' and UTF-16 code-unit count)." sp
                  else
                    elabFail env.fp "E_NOT_RECORD" s!"Cannot read property '.{field}' on 'string'." sp
              | ⟨other, _, _⟩ =>
                  elabFail env.fp "E_NOT_RECORD" s!"Cannot read property '.{field}' on '{other.pretty}'." sp
    | .ite c t e sp =>
        have := rawExpr_sizeOf_pos c
        have := rawExpr_sizeOf_pos t
        have := rawExpr_sizeOf_pos e
        match c with
        | .bin "&&" l r spAnd => do
            let ⟨es, hSz, hW⟩ := flattenAndPair l r spAnd
            have : sizeOf es - es.length < 1 + (1 + sizeOf "&&" + sizeOf l + sizeOf r + sizeOf spAnd) + sizeOf t + sizeOf e + sizeOf sp := by
              simp only [RawExpr.bin.sizeOf_spec] at hSz; omega
            have : exprsWeight es ≤ exprWeight l + exprWeight r + exprWeight t + exprWeight e := by
              simp only [exprWeight] at hW; omega
            let (andRes, condObs) ← elabAndBundle env octx pf ctx es
            finishAndBranchSynth env.fp sp octx pf ctx andRes condObs
              (fun pf' ctx' => synthExpr env octx pf' ctx' t)
              (fun pf' ctx' => synthExpr env octx pf' ctx' e)
        | c' =>
            elabSingleNarrowBranchSynth env octx pf ctx c' sp
              (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) c')
              (fun pf' ctx' => synthExpr env octx pf' ctx' t)
              (fun pf' ctx' => synthExpr env octx pf' ctx' e)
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
                          spanLine      := sp.line
                          spanCol       := sp.col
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
    | .effBracket _ _ _ _ _ sp | .effDo _ sp | .effForEach _ _ _ _ sp =>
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
  termination_by raw => (exprWeight raw, sizeOf raw, 0)
  decreasing_by elab_dec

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
  termination_by (exprWeight e, sizeOf e, 1)
  decreasing_by elab_dec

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
  termination_by (exprWeight target, sizeOf target, 1)
  decreasing_by elab_dec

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
  termination_by (exprWeight e, sizeOf e, 1)
  decreasing_by elab_dec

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
  termination_by (exprWeight l + exprWeight r, sizeOf l + sizeOf r, 1)
  decreasing_by elab_dec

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
    | .prop (.var vName spVar) field spProp, .strLit tag spLit
    | .strLit tag spLit, .prop (.var vName spVar) field spProp =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        match checkVarDiscLitCmp (brands := brands) ctx vName field tag negate with
        | .fold b => pure ⟨.litBool b, []⟩
        | .unknownVariant disc badTag =>
            elabFail env.fp "E_UNKNOWN_VARIANT"
              s!"Unknown variant tag '{badTag}' for union discriminant '{disc}'." sp
        | .passthrough =>
            synthExprStrLitEq env octx pf ctx (.prop (.var vName spVar) field spProp) tag negate sp
    | .var vName spVar, .strLit tag spLit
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
    | e, .strLit tag spLit
    | .strLit tag spLit, e =>
        have := rawExpr_sizeOf_pos (.strLit tag spLit)
        synthExprStrLitEq env octx pf ctx e tag negate sp
    | l', r' =>
        synthEqCore env octx pf ctx l' r' negate sp
  termination_by (exprWeight l + exprWeight r, sizeOf l + sizeOf r, 2)
  decreasing_by elab_dec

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
  termination_by es => (exprsWeight es, sizeOf es - es.length, 2)
  decreasing_by elab_dec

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
  termination_by es => (exprsWeight es, sizeOf es - es.length, 2)
  decreasing_by elab_dec

  def elabAndBundle {brands : List BrandMeta}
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
  termination_by es => (exprsWeight es, sizeOf es - es.length, 2)
  decreasing_by elab_dec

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
        let ⟨es, hSz, hW⟩ := flattenAndPair l r sp
        have : sizeOf es - es.length < 1 + sizeOf "&&" + sizeOf l + sizeOf r + sizeOf sp + sizeOf t + sizeOf e := by
          simp only [RawExpr.bin.sizeOf_spec] at hSz; omega
        have : exprsWeight es ≤ exprWeight l + exprWeight r + exprWeight t + exprWeight e := by
          simp only [exprWeight] at hW; omega
        let (andRes, condObs) ← elabAndBundle env octx pf ctx es
        finishAndBranch octx pf ctx andRes condObs
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected t)
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected e)
    | c' =>
        elabSingleNarrowBranch env octx pf ctx c'
          (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) c')
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected t)
          (fun pf' ctx' => checkExpr env octx pf' ctx' expected e)
  termination_by (exprWeight c + exprWeight t + exprWeight e, sizeOf c + sizeOf t + sizeOf e, 2)
  decreasing_by elab_dec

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
  termination_by rawFs => (fieldExprsWeight rawFs, sizeOf rawFs, 0)
  decreasing_by elab_dec

  private def elabSpreadOverrides {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (isChecked : Bool)
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      {targetFs : List (String × Bool × BaseTy)} (targetRfs : RefFields (projectPol brands) targetFs) :
      (ovs : List (String × RawExpr)) → Span →
      ElabM (List (String × Σ τ : RefDataTy (projectPol brands),
        Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) τ.erased.toRTy) ×
        List (CallObl (projectPol brands) impTys))
    | [], _ => pure ([], [])
    | (k, rawE) :: rest, sp => do
        let some fieldTy := lookupRefFieldTy k targetRfs
          | elabFail env.fp "E_UNKNOWN_FIELD"
              s!"Cannot override unknown field '.{k}' in record spread (not in '{(BaseTy.record targetFs).pretty}')." sp
        let ⟨ovTy, ovRt⟩ : Σ τ : RefDataTy (projectPol brands),
            RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ ←
          if isChecked then do
            let rt ← checkExpr env octx pf ctx fieldTy rawE
            pure ⟨fieldTy, rt⟩
          else
            let plainFieldTy := RefDataTy.plain fieldTy.erased
            if needsCheckedForField fieldTy.erased rawE then do
              let rt ← checkExpr env octx pf ctx plainFieldTy rawE
              pure ⟨plainFieldTy, rt⟩
            else do
              let ⟨sTy, sRt⟩ ← synthExpr env octx pf ctx rawE
              if sTy.erased == fieldTy.erased then
                pure ⟨sTy, sRt⟩
              else
                let cRt ← coerceRefTermM env.fp (rawSpan rawE) octx pf sRt plainFieldTy
                pure ⟨plainFieldTy, cRt⟩
        let (restMap, restObs) ← elabSpreadOverrides isChecked env octx pf ctx targetRfs rest sp
        pure ((k, ⟨ovTy, ovRt.term⟩) :: restMap, ovRt.obls ++ restObs)
  termination_by ovs _ => (fieldExprsWeight ovs, sizeOf ovs, 0)
  decreasing_by elab_dec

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
            let ⟨sorted, hSz, hW⟩ ← checkValidRawFields env.fp rawFs sp
            if sorted.map (·.1) != expFs.map (·.1) then
              elabFail env.fp "E_FIELD_MISMATCH"
                s!"Object literal keys [{String.intercalate ", " (sorted.map (·.1))}] do not match expected [{String.intercalate ", " (expFs.map (·.1))}]." sp
            else
              have : sizeOf sorted < 1 + sizeOf rawFs + sizeOf sp := by rw [hSz]; omega
              have : fieldExprsWeight sorted ≤ fieldExprsWeight rawFs := by rw [hW]; exact Nat.le_refl _
              let (inner, obs) ← checkRecordFields env octx pf ctx expRfs sorted sp
              let rawRec : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                  ⟨.plain (.record expFs), ⟨.record expRfs [], []⟩⟩ := ⟨inner, obs⟩
              coerceRefTermM env.fp sp octx pf rawRec expected
        | ⟨⟨_, .union disc variants⟩, ⟨.union _ expRvs _, _⟩⟩ =>
            let ⟨sorted, hSz, hW⟩ ← checkValidRawFields env.fp rawFs sp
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
              have hFilt : sizeOf (sorted.filter (fun p => p.1 != disc)) ≤ sizeOf sorted :=
                sizeOf_filter_le _ sorted
              have : sizeOf (sorted.filter (fun p => p.1 != disc)) < 1 + sizeOf rawFs + sizeOf sp := by
                rw [hSz] at hFilt; omega
              have : fieldExprsWeight (sorted.filter (fun p => p.1 != disc)) ≤ fieldExprsWeight rawFs := by
                rw [← hW]; exact fieldExprsWeight_filter_le _ sorted
              let (payloadT, obs) ← checkRecordFields env octx pf ctx expRfs payloadRawFs sp
              let some unionT := injectVariantTerm tag variants expFs payloadT
                | elabFail env.fp "E_UNKNOWN_VARIANT"
                    s!"Internal variant injection failure for '{tag}'." sp
              let rawUnion : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                  ⟨.plain (.union disc variants), ⟨.union disc expRvs [], []⟩⟩ := ⟨unionT, obs⟩
              coerceRefTermM env.fp sp octx pf rawUnion expected
        | _ => fallback
    | .objSpread base overrides sp => do
        match expected with
        | ⟨⟨_, .record expFs⟩, ⟨.record expRfs _, _⟩⟩ =>
            let ⟨baseTy, baseRt⟩ ← synthExpr env octx pf ctx base
            match baseTy, baseRt with
            | ⟨⟨true, b⟩, _⟩, _ =>
                elabFail env.fp "E_SPREAD_UNSUPPORTED"
                  s!"Cannot spread optional type '{b.pretty} | undefined'; only plain non-optional records can be spread." sp
            | ⟨⟨false, other⟩, ⟨rb, _⟩⟩, ⟨baseT, baseObs⟩ =>
                match asPlainRecord? rb baseT with
                | some ⟨baseFs, baseRfs, recT⟩ =>
                    let ⟨sortedOvs, hSz, hW⟩ ← checkValidRawFields env.fp overrides sp
                    for (k, _) in sortedOvs do
                      if (lookupRefFieldTy k baseRfs).isNone then
                        elabFail env.fp "E_UNKNOWN_FIELD"
                          s!"Cannot override unknown field '.{k}' in record spread (not in '{(BaseTy.record baseFs).pretty}')." sp
                    if baseFs.map (·.1) != expFs.map (·.1) then
                      elabFail env.fp "E_FIELD_MISMATCH"
                        s!"Record spread keys [{String.intercalate ", " (baseFs.map (·.1))}] do not match expected [{String.intercalate ", " (expFs.map (·.1))}]." sp
                    else
                      have : sizeOf sortedOvs < 1 + sizeOf base + sizeOf overrides + sizeOf sp := by rw [hSz]; omega
                      have : fieldExprsWeight sortedOvs ≤ exprWeight base + fieldExprsWeight overrides := by rw [hW]; omega
                      let (ovMap, ovObs) ← elabSpreadOverrides true env octx pf ctx expRfs sortedOvs sp
                      let baseC := octx.lc.closeSmart extra recT
                      let pfNext := pf.append (.bindLet baseC .nil)
                      let (bodyT, projObs) ← assembleCheckedSpreadFields (recRTy := fieldsToRTy baseFs)
                        env.fp sp octx pfNext ovMap baseRfs expRfs (.var .here)
                      let rawRec : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                          ⟨.plain (.record expFs), ⟨.record expRfs [], []⟩⟩ :=
                        ⟨termLetIn recT bodyT, baseObs ++ ovObs ++ projObs⟩
                      coerceRefTermM env.fp sp octx pf rawRec expected
                | none =>
                    elabFail env.fp "E_SPREAD_UNSUPPORTED"
                      s!"Object spread is only allowed on plain records, not '{other.pretty}' (Brand, Opaque, Secret, union, and list spreads are forbidden)." sp
        | _ => fallback
    | .arrLit elems sp => do
        match expected with
        | ⟨⟨_, .list expOpt expB⟩, ⟨.list _ expEb expEo _, _⟩⟩ =>
            let elemExp : RefDataTy (projectPol brands) := ⟨⟨expOpt, expB⟩, ⟨expEb, expEo⟩⟩
            let (listT, obs) ← checkArrayElems env octx pf ctx elemExp elems
            let rawList : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                ⟨.plain (.list expOpt expB), ⟨.list expOpt expEb expEo [], []⟩⟩ := ⟨listT, obs⟩
            coerceRefTermM env.fp sp octx pf rawList expected
        | _ => fallback
    | .listMap target pName pTy? retTy? body sp => do
        let elemExp? : Option (RefDataTy (projectPol brands)) :=
          match expected with
          | ⟨⟨_, .list expOpt expB⟩, ⟨.list _ expEb expEo _, _⟩⟩ =>
              some ⟨⟨expOpt, expB⟩, ⟨expEb, expEo⟩⟩
          | _ => none
        let ⟨_, rt⟩ ← elabListMap env octx pf ctx elemExp? target pName pTy? retTy? body sp
        coerceRefTermM env.fp sp octx pf rt expected
    | .listReduce target accName accTy? itemName itemTy? retTy? body init sp => do
        let ⟨_, rt⟩ ← elabListReduce env octx pf ctx (some expected) target accName accTy? itemName itemTy? retTy? body init sp
        coerceRefTermM env.fp sp octx pf rt expected
    | .ite c t e _ => checkIte env octx pf ctx expected c t e
    | .var name sp => do
        match ctx.lookup name with
        | some ⟨.narrowedSub disc (vs := remVs) remRefVs _ _, mem⟩ =>
            let subRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                ⟨.plain (.union disc remVs), ⟨.union disc remRefVs [], []⟩⟩ := ⟨.var mem, []⟩
            match coerceRefTerm octx pf subRt expected sp with
            | some coerced => pure coerced
            | none =>
                let ⟨_, rt⟩ ← synthExpr env octx pf ctx (.var name sp)
                coerceRefTermM env.fp sp octx pf rt expected
        | some ⟨.narrowedSingle disc tag (fs := fs) refFs origBase origRef, mem⟩ =>
            match tryCoerceOrigVar octx pf ctx name origBase origRef expected sp with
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
                          match coerceRefTerm octx pf payloadRt targetRecTy sp with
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
                match tryCoerceOrigVar octx pf ctx name origBase origRef expected sp with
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
                match tryCoerceOrigVar octx pf ctx name origBase origRef expected sp with
                | some coerced => pure coerced
                | none =>
                    elabFail env.fp "E_TYPE_MISMATCH"
                      s!"Expected '{expected.erased.pretty}', got '{origBase.pretty}'." sp
        | some ⟨.narrowedStrEnum remLits origBase origRef, mem⟩ =>
            let remRt : RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys
                (RefDataTy.plain (.plain (.strEnum remLits))) := ⟨.var mem, []⟩
            let exactOrStr? :=
              if expected.erased.base == .str || expected.erased.base == .strEnum remLits then
                coerceRefTerm octx pf remRt expected sp
              else none
            match exactOrStr? with
            | some coerced => pure coerced
            | none =>
                match tryCoerceOrigVar octx pf ctx name origBase origRef expected sp with
                | some coerced => pure coerced
                | none =>
                    match coerceRefTerm octx pf remRt expected sp with
                    | some coerced => pure coerced
                    | none =>
                        elabFail env.fp "E_TYPE_MISMATCH"
                          s!"Expected '{expected.erased.pretty}', got '{(BaseTy.strEnum remLits).pretty}'." sp
        | _ =>
            let ⟨_, rt⟩ ← synthExpr env octx pf ctx (.var name sp)
            coerceRefTermM env.fp sp octx pf rt expected
    | _ => fallback
  termination_by (exprWeight raw, sizeOf raw, 1)
  decreasing_by elab_dec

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
  termination_by (fieldExprsWeight rawFs, sizeOf rawFs, 0)
  decreasing_by elab_dec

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
  termination_by (exprsWeight args, sizeOf args, 0)
  decreasing_by elab_dec

  private def checkArrayElems {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (elemExp : RefDataTy (projectPol brands)) :
      (elems : List RawExpr) →
      ElabM (Term tsPrimSig (projectPol brands) env.modName (extra ++ Γ_mod) (.list elemExp.erased.toRTy) ×
        List (CallObl (projectPol brands) impTys))
    | [] => pure (.nil, [])
    | e :: rest => do
        let eRt ← checkExpr env octx pf ctx elemExp e
        let (restT, restObs) ← checkArrayElems env octx pf ctx elemExp rest
        pure (.cons eRt.term restT, eRt.obls ++ restObs)
  termination_by elems => (exprsWeight elems, sizeOf elems, 0)
  decreasing_by elab_dec

  private def elabListMap {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (elemExp? : Option (RefDataTy (projectPol brands)))
      (target : RawExpr) (pName : String) (pTy? retTy? : Option RawType)
      (body : List RawStmt) (sp : Span) :
      ElabM (Σ τ : RefDataTy (projectPol brands),
        RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ) := do
    let ⟨xsTy, xsRt⟩ ← synthExpr env octx pf ctx target
    match xsTy, xsRt with
    | ⟨⟨true, b⟩, _⟩, _ =>
        elabFail env.fp "E_NULLABLE_DEREF"
          s!"Cannot call '.map' on optional '{b.pretty} | undefined' before narrowing." sp
    | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
        match unwrapTransparent rb t with
        | ⟨.list elemOpt elemBase, .list _ elemRb elemOptRefs _, xsTerm⟩ =>
            checkFreshBind env ctx pName sp
            let itemTy : RefDataTy (projectPol brands) := ⟨⟨elemOpt, elemBase⟩, ⟨elemRb, elemOptRefs⟩⟩
            checkOptionalAnn env itemTy pTy? s!"'.map' parameter '{pName}'" sp
            withCallbackParam octx pf ctx pName itemTy fun sc => do
              let ⟨outTy, bodyRt⟩ ← match retTy? with
                | some rawRet => do
                    let rTy ← resolveRawType env.fp env.typeResCtx sp rawRet
                    let bRt ← checkStmts env sc.octx' sc.pf' sc.ctx' rTy body sp
                    pure ⟨rTy, bRt⟩
                | none =>
                    match elemExp? with
                    | some expElem => do
                        let bRt ← checkStmts env sc.octx' sc.pf' sc.ctx' expElem body sp
                        pure ⟨expElem, bRt⟩
                    | none =>
                        synthStmts env sc.octx' sc.pf' sc.ctx' body sp
              let bodyInStep := (sc.toHead bodyRt.term).rename memPushUnderLocal
              let step := Term.lam (.lam (.cons bodyInStep (.var .here)))
              pure ⟨⟨.plain (.list outTy.erased.opt outTy.erased.base),
                     ⟨.list outTy.erased.opt outTy.base outTy.optRefs [], []⟩⟩,
                    ⟨.foldr step .nil xsTerm, obs ++ bodyRt.obls⟩⟩
        | ⟨other, _, _⟩ =>
            elabFail env.fp "E_TYPE_MISMATCH"
              s!"'.map' requires 'List<T>' / 'readonly T[]', got '{other.pretty}'." sp
  termination_by (exprWeight target + 1 + stmtsWeight body, sizeOf target + sizeOf body, 0)
  decreasing_by elab_dec

  private def elabListReduce {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (expected? : Option (RefDataTy (projectPol brands)))
      (target : RawExpr) (accName : String) (accTy? : Option RawType)
      (itemName : String) (itemTy? retTy? : Option RawType)
      (body : List RawStmt) (init : RawExpr) (sp : Span) :
      ElabM (Σ τ : RefDataTy (projectPol brands),
        RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ) := do
    let ⟨xsTy, xsRt⟩ ← synthExpr env octx pf ctx target
    match xsTy, xsRt with
    | ⟨⟨true, b⟩, _⟩, _ =>
        elabFail env.fp "E_NULLABLE_DEREF"
          s!"Cannot call '.reduce' on optional '{b.pretty} | undefined' before narrowing." sp
    | ⟨⟨false, _⟩, ⟨rb, _⟩⟩, ⟨t, obs⟩ =>
        match unwrapTransparent rb t with
        | ⟨.list elemOpt elemBase, .list _ elemRb elemOptRefs _, xsTerm⟩ =>
            checkFreshBind env ctx itemName sp
            let itemTy : RefDataTy (projectPol brands) := ⟨⟨elemOpt, elemBase⟩, ⟨elemRb, elemOptRefs⟩⟩
            checkOptionalAnn env itemTy itemTy? s!"'.reduce' item parameter '{itemName}'" sp
            let ⟨accTy, initRt⟩ ← match accTy? with
              | some rawAcc => do
                  let aTy ← resolveRawType env.fp env.typeResCtx sp rawAcc
                  checkOptionalAnn env aTy retTy? "'.reduce' return type" sp
                  let iRt ← checkExpr env octx pf ctx aTy init
                  pure ⟨aTy, iRt⟩
              | none =>
                  match retTy? with
                  | some rawRet => do
                      let aTy ← resolveRawType env.fp env.typeResCtx sp rawRet
                      let iRt ← checkExpr env octx pf ctx aTy init
                      pure ⟨aTy, iRt⟩
                  | none =>
                      match expected? with
                      | some exp =>
                          let forceExp : Bool :=
                            !exp.erased.opt ||
                            match init with
                            | .undefLit _ | .arrLit [] _ | .ite .. => true
                            | _ => false
                          if forceExp then do
                            let iRt ← checkExpr env octx pf ctx exp init
                            pure ⟨exp, iRt⟩
                          else do
                            let ⟨sTy, sRt⟩ ← synthExpr env octx pf ctx init
                            if !sTy.erased.opt then
                              if _hEq : sTy.erased.base = exp.erased.base then
                                let refinedAcc : RefDataTy (projectPol brands) :=
                                  ⟨.plain exp.erased.base, ⟨exp.base, []⟩⟩
                                let iRt ← coerceRefTermM env.fp (rawSpan init) octx pf sRt refinedAcc
                                pure ⟨refinedAcc, iRt⟩
                              else pure ⟨sTy, sRt⟩
                            else pure ⟨sTy, sRt⟩
                      | none => synthExpr env octx pf ctx init
            withCallbackParam octx pf ctx itemName itemTy fun scItem => do
              checkFreshBind env scItem.ctx' accName sp
              withCallbackParam scItem.octx' scItem.pf' scItem.ctx' accName accTy fun scAcc => do
                let bodyRt ← checkStmts env scAcc.octx' scAcc.pf' scAcc.ctx' accTy body sp
                let stepBody := bodyRt.term.rename fun m =>
                  memInsertCpsK (memComposeTwo scAcc.toHeadMem scItem.toHeadMem m)
                let stepCps := Term.lam (.lam (.lam (.app (.var (.there .here)) stepBody)))
                let reduceTerm := Term.app (.foldr stepCps (.lam (.var .here)) xsTerm) initRt.term
                pure ⟨accTy, ⟨reduceTerm, obs ++ initRt.obls ++ bodyRt.obls⟩⟩
        | ⟨other, _, _⟩ =>
            elabFail env.fp "E_TYPE_MISMATCH"
              s!"'.reduce' requires 'List<T>' / 'readonly T[]', got '{other.pretty}'." sp
  termination_by (exprWeight target + exprWeight init + 1 + stmtsWeight body,
                  sizeOf target + sizeOf init + sizeOf body, 0)
  decreasing_by elab_dec

  def elabPureConstRhs {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (ty? : Option RawType) (init : RawExpr) (sp : Span) :
      ElabM (Σ τ : RefDataTy (projectPol brands),
        RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ) :=
    match ty? with
    | some rawTy => do
        let τ ← resolveRawType env.fp env.typeResCtx sp rawTy
        let rt ← checkExpr env octx pf ctx τ init
        pure ⟨τ, rt⟩
    | none => synthExpr env octx pf ctx init
  termination_by (exprWeight init, sizeOf init, 2)
  decreasing_by elab_dec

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
        let ⟨τ, rhsRt⟩ ← elabPureConstRhs env octx pf ctx ty? init sp
        let rhsC := octx.lc.closeSmart extra rhsRt.term
        let pfNext := pf.append (.bindLet rhsC .nil)
        let ctxNext : Ctx (projectPol brands) ((τ.erased.toRTy :: extra) ++ Γ_mod) := .cons name (.val τ) ctx
        let bodyRt ← checkStmts env octx pfNext ctxNext ret rest sp
        pure ⟨termLetIn rhsRt.term bodyRt.term, rhsRt.obls ++ bodyRt.obls⟩
    | .ifStmt (.bin "&&" l r spAnd) thn els sp :: rest => do
        let ⟨elsStmts, hEls, hWEls⟩ ← splitIfElseStmts env.fp (.bin "&&" l r spAnd) thn els rest sp
        have : sizeOf elsStmts <
            1 + (1 + (1 + sizeOf "&&" + sizeOf l + sizeOf r + sizeOf spAnd) + sizeOf thn + sizeOf els + sizeOf sp) +
              sizeOf rest := by
          simp only [RawExpr.bin.sizeOf_spec] at hEls; exact hEls
        have : stmtsWeight elsStmts ≤
            exprWeight l + exprWeight r + stmtsWeight thn + stmtsWeight els + stmtsWeight rest := by
          simp only [stmtsWeight, stmtWeight, exprWeight] at hWEls; omega
        let ⟨es, hESz, hEW⟩ := flattenAndPair l r spAnd
        have : sizeOf es - es.length < 1 + sizeOf "&&" + sizeOf l + sizeOf r + sizeOf spAnd := by
          simp only [RawExpr.bin.sizeOf_spec] at hESz; exact hESz
        have : exprsWeight es ≤ exprWeight l + exprWeight r := by
          simp only [exprWeight] at hEW; omega
        let (andRes, condObs) ← elabAndBundle env octx pf ctx es
        finishAndBranch octx pf ctx andRes condObs
          (fun pf' ctx' => checkStmts env octx pf' ctx' ret thn sp)
          (fun pf' ctx' => checkStmts env octx pf' ctx' ret elsStmts sp)
    | .ifStmt cond thn els sp :: rest => do
        let ⟨elsStmts, _hEls, hWEls⟩ ← splitIfElseStmts env.fp cond thn els rest sp
        have : stmtsWeight elsStmts ≤
            exprWeight cond + stmtsWeight thn + stmtsWeight els + stmtsWeight rest := by
          simp only [stmtsWeight, stmtWeight] at hWEls; omega
        elabSingleNarrowBranch env octx pf ctx cond
          (checkExpr env octx pf ctx (RefDataTy.plain (.plain .bool)) cond)
          (fun pf' ctx' => checkStmts env octx pf' ctx' ret thn sp)
          (fun pf' ctx' => checkStmts env octx pf' ctx' ret elsStmts sp)
    | .switchStmt scrut cases sp :: rest =>
        elabSwitchStmt id (fun _ _ => rfl)
          (fun e' => RefTerm (projectPol brands) env.modName (e' ++ Γ_mod) impTys ret)
          env octx pf ctx scrut cases rest sp
          (synthExpr env octx pf ctx scrut)
          (fun pf' ctx' cond hCondW onT onF =>
            have : exprWeight cond < stmtsWeight (.switchStmt scrut cases sp :: rest) := by
              simp [stmtsWeight, stmtWeight, hCondW]; omega
            elabSingleNarrowBranch env octx pf' ctx' cond
              (checkExpr env octx pf' ctx' (RefDataTy.plain (.plain .bool)) cond) onT onF)
          (fun rhsRt bodyRt => ⟨termLetIn rhsRt.term bodyRt.term, rhsRt.obls ++ bodyRt.obls⟩)
          (fun pf' ctx' body hLt hWLt sp' =>
            have : sizeOf body < 1 + (1 + sizeOf scrut + sizeOf cases + sizeOf sp) + sizeOf rest := by omega
            have : stmtsWeight body < stmtsWeight (.switchStmt scrut cases sp :: rest) := by
              simp [stmtsWeight, stmtWeight]; omega
            checkStmts env octx pf' ctx' ret body sp')
  termination_by (stmtsWeight stmts, sizeOf stmts, 0)
  decreasing_by elab_dec

  private def synthStmts {brands : List BrandMeta}
      {impTys Γ_mod extra : List (RTy tsPrimSig)}
      (env : ElabEnv brands)
      (octx : OblCtx (projectPol brands) env.modName impTys Γ_mod)
      (pf : PathFrame tsPrimSig (projectPol brands) env.modName
        (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
      (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
      (stmts : List RawStmt) (spFallback : Span) :
      ElabM (Σ τ : RefDataTy (projectPol brands),
        RefTerm (projectPol brands) env.modName (extra ++ Γ_mod) impTys τ) :=
    match stmts with
    | [] => elabFail env.fp "E_MISSING_RETURN" "Control path reaches end of block without returning." spFallback
    | [.ret expr _] => synthExpr env octx pf ctx expr
    | .ret _ sp :: _ :: _ => elabFail env.fp "E_UNREACHABLE_CODE" "Unreachable statement after 'return'." sp
    | .constYield _ _ _ sp :: _ | .yieldStmt _ sp :: _ | .retYield _ sp :: _ =>
        elabFail env.fp "E_EFF_UNSUPPORTED_STMT" "'yield*' is only allowed inside 'Eff.do(function* () { ... })'." sp
    | .constDecl name ty? init sp :: rest => do
        checkFreshBind env ctx name sp
        let ⟨τ, rhsRt⟩ ← elabPureConstRhs env octx pf ctx ty? init sp
        let rhsC := octx.lc.closeSmart extra rhsRt.term
        let pfNext := pf.append (.bindLet rhsC .nil)
        let ctxNext : Ctx (projectPol brands) ((τ.erased.toRTy :: extra) ++ Γ_mod) := .cons name (.val τ) ctx
        let ⟨retTy, bodyRt⟩ ← synthStmts env octx pfNext ctxNext rest sp
        pure ⟨retTy, ⟨termLetIn rhsRt.term bodyRt.term, rhsRt.obls ++ bodyRt.obls⟩⟩
    | .ifStmt _ _ _ sp :: _ | .switchStmt _ _ sp :: _ =>
        elabFail env.fp "E_ITE_NEEDS_TYPE"
          "Branching inside an arrow callback requires an explicit return type annotation." sp
  termination_by (stmtsWeight stmts, sizeOf stmts, 0)
  decreasing_by elab_dec
end

end SoundTs
