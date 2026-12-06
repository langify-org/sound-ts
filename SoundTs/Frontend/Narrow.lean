import SoundTs.Model.Contract
import SoundTs.Frontend.Ir
import SoundTs.Frontend.TypeRes
import SoundTs.Frontend.Typing

/-!
  SoundTs/Frontend/Narrow.lean
  ============================
  Pure bidirectional union / string-enum / optional / predicate narrowing and `&&` / `||`
  compound narrowing bundles (zero `SoundTs.Model.Effect` dependency).
-/

namespace SoundTs

open Residual

/-! ## 4. Field Projection, Union / StrEnum Splitting & Single-Branch Narrowing -/

def projectRefField {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} (target : String) :
    {fs : List (String × Bool × BaseTy)} → RefFields pol fs →
    Term tsPrimSig pol m Γ (fieldsToRTy fs) →
    Option (Σ τ : RefDataTy pol, Term tsPrimSig pol m Γ τ.erased.toRTy)
  | [], .nil, _ => none
  | (k, opt, b) :: _, .cons _ _ hb hOpt rest, e =>
      if k == target then some ⟨⟨⟨opt, b⟩, ⟨hb, hOpt⟩⟩, .fst e⟩
      else projectRefField target rest (.snd e)

def readDiscriminantTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)} :
    (vs : List (String × List (String × Bool × BaseTy))) →
    Term tsPrimSig pol m Γ (variantsToRTy vs) →
    Term tsPrimSig pol m Γ (.base .str)
  | [], _ => .lit (.str "")
  | [(tag, _)], _ => .lit (.str tag)
  | (tag, _) :: v :: rest, scrut =>
      .caseSum scrut (.lit (.str tag)) (readDiscriminantTerm (v :: rest) (.var .here))

structure SplitRefVariantRes (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  targetFs     : List (String × Bool × BaseTy)
  targetRefFs  : RefFields pol targetFs
  remVs        : List (String × List (String × Bool × BaseTy))
  remRefVs     : RefVariants pol remVs
  hRemNonEmpty : remVs ≠ []
  term         : Term tsPrimSig pol m Γ (.sum (fieldsToRTy targetFs) (variantsToRTy remVs))

def splitRefVariantTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (targetTag : String) :
    {vs : List (String × List (String × Bool × BaseTy))} → RefVariants pol vs →
    Term tsPrimSig pol m Γ (variantsToRTy vs) →
    Option (SplitRefVariantRes pol m Γ)
  | [], .nil, _ | [_], .cons _ _ .nil, _ => none
  | [(t₁, fs₁), (t₂, fs₂)], .cons _ rfs₁ (.cons _ rfs₂ .nil), scrut =>
      if t₁ == targetTag then
        some ⟨fs₁, rfs₁, [(t₂, fs₂)], .cons t₂ rfs₂ .nil, by simp, scrut⟩
      else if t₂ == targetTag then
        some ⟨fs₂, rfs₂, [(t₁, fs₁)], .cons t₁ rfs₁ .nil, by simp,
          .caseSum scrut (.inr (.var .here)) (.inl (.var .here))⟩
      else none
  | (t, fs) :: v₁ :: v₂ :: rest, .cons _ rfs rTail, scrut =>
      if t == targetTag then
        some ⟨fs, rfs, v₁ :: v₂ :: rest, rTail, by simp, scrut⟩
      else
        match splitRefVariantTerm targetTag rTail (.var .here) with
        | none => none
        | some ⟨tFs, tRfs, remTail, remRefTail, hNe, subSplit⟩ =>
            match remTail, remRefTail, hNe, subSplit with
            | [], _, hNe, _ => False.elim (hNe rfl)
            | (rHeadTag, _) :: rRest', .cons _ rHeadFs rRestRef, _, subSplit' =>
                some ⟨tFs, tRfs, (t, fs) :: (rHeadTag, _) :: rRest',
                  .cons t rfs (.cons rHeadTag rHeadFs rRestRef), by simp,
                  .caseSum scrut
                    (.inr (.inl (.var .here)))
                    (.caseSum subSplit'
                      (.inl (.var .here))
                      (.inr (.inr (.var .here))))⟩

private def extractUndefTest : RawExpr → Option (String × Bool)
  | .bin "===" (.var n _) (.undefLit _) _ | .bin "===" (.undefLit _) (.var n _) _ => some (n, true)
  | .bin "!==" (.var n _) (.undefLit _) _ | .bin "!==" (.undefLit _) (.var n _) _ => some (n, false)
  | .un "!" inner _ => (extractUndefTest inner).map fun (n, eq) => (n, !eq)
  | _ => none

structure UndefNarrow (pol : BoundaryPolicy) (Γ : List (RTy tsPrimSig)) where
  name      : String
  base      : BaseTy
  baseRef   : RefBaseTy pol base
  isEqUndef : Bool
  mem       : Mem (DataTy.optional base).toRTy Γ

def findUndefNarrow {pol : BoundaryPolicy} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx pol Γ) (cond : RawExpr) : Option (UndefNarrow pol Γ) := do
  let (vName, isEqUndef) ← extractUndefTest cond
  match ctx.lookup vName with
  | some ⟨.val ⟨⟨true, base⟩, ⟨baseRef, _⟩⟩, mem⟩ => some ⟨vName, base, baseRef, isEqUndef, mem⟩
  | _ => none

private def extractDiscTest : RawExpr → Option (String × String × String × Bool)
  | .bin "===" (.prop (.var vName _) field _) (.strLit tag _) _
  | .bin "===" (.strLit tag _) (.prop (.var vName _) field _) _ => some (vName, field, tag, true)
  | .bin "!==" (.prop (.var vName _) field _) (.strLit tag _) _
  | .bin "!==" (.strLit tag _) (.prop (.var vName _) field _) _ => some (vName, field, tag, false)
  | .un "!" inner _ => (extractDiscTest inner).map fun (v, f, t, eq) => (v, f, t, !eq)
  | _ => none

structure DiscNarrow (brands : List BrandMeta) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  name     : String
  disc     : String
  tag      : String
  isEq     : Bool
  origBase : BaseTy
  origRef  : RefBaseTy (projectPol brands) origBase
  split    : SplitRefVariantRes (projectPol brands) m Γ

def unwrapBaseUnion (brands : List BrandMeta) : BaseTy →
    Option (String × List (String × List (String × Bool × BaseTy)))
  | .union disc vs => some (disc, vs)
  | .brand tag inner =>
      if isTransparentBrand brands tag then unwrapBaseUnion brands inner else none
  | _ => none

inductive DiscLitCmpRes where
  | fold           (b : Bool)
  | unknownVariant (disc tag : String)
  | passthrough

def checkVarDiscLitCmp {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx (projectPol brands) Γ) (vName field tag : String) (negate : Bool) : DiscLitCmpRes :=
  match ctx.lookup vName with
  | some ⟨.narrowedSingle disc curTag _ origBase _, _⟩ =>
      if field == disc then
        match unwrapBaseUnion brands origBase with
        | some (origDisc, origVs) =>
            if origDisc == disc && (lookupAssoc origVs tag).isNone then
              .unknownVariant disc tag
            else
              let eq := curTag == tag
              .fold (if negate then !eq else eq)
        | none =>
            let eq := curTag == tag
            .fold (if negate then !eq else eq)
      else .passthrough
  | some ⟨.narrowedSub disc (vs := remVs) _ origBase _, _⟩ =>
      if field == disc then
        match unwrapBaseUnion brands origBase with
        | some (origDisc, origVs) =>
            if origDisc == disc && (lookupAssoc origVs tag).isNone then
              .unknownVariant disc tag
            else if (lookupAssoc remVs tag).isNone then
              .fold negate
            else .passthrough
        | none => .passthrough
      else .passthrough
  | some ⟨.val ⟨⟨false, origBase⟩, _⟩, _⟩ =>
      match unwrapBaseUnion brands origBase with
      | some (disc, vs) =>
          if field == disc && (lookupAssoc vs tag).isNone then
            .unknownVariant disc tag
          else .passthrough
      | none => .passthrough
  | _ => .passthrough

def findDiscNarrow {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx (projectPol brands) Γ) (cond : RawExpr) : Option (DiscNarrow brands m Γ) := do
  let (vName, field, tag, isEq) ← extractDiscTest cond
  match ctx.lookup vName with
  | some ⟨.val ⟨⟨false, origBase⟩, ⟨origRef, _⟩⟩, mem⟩ =>
      match unwrapTransparent (brands := brands) (m := m) origRef (.var mem) with
      | ⟨.union disc _, .union _ rvs _, scrut⟩ =>
          if field == disc then
            (splitRefVariantTerm tag rvs scrut).map fun sp =>
              ⟨vName, disc, tag, isEq, origBase, origRef, sp⟩
          else none
      | _ => none
  | some ⟨.narrowedSub disc remRefVs origBase origRef, mem⟩ =>
      if field == disc then
        (splitRefVariantTerm tag remRefVs (.var mem)).map fun sp =>
          ⟨vName, disc, tag, isEq, origBase, origRef, sp⟩
      else none
  | _ => none

structure SplitStrEnumRes (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  remLits      : List String
  hRemNonEmpty : remLits ≠ []
  term         : Term tsPrimSig pol m Γ (.sum (.base .unit) (strEnumToRTy remLits))

def splitStrEnumTerm {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (target : String) :
    (lits : List String) →
    Term tsPrimSig pol m Γ (strEnumToRTy lits) →
    Option (SplitStrEnumRes pol m Γ)
  | [], _ | [_], _ => none
  | [s₁, s₂], scrut =>
      if s₁ == target then
        some ⟨[s₂], by simp, scrut⟩
      else if s₂ == target then
        some ⟨[s₁], by simp,
          .caseSum scrut (.inr (.var .here)) (.inl (.var .here))⟩
      else none
  | s :: s₁ :: s₂ :: rest, scrut =>
      if s == target then
        some ⟨s₁ :: s₂ :: rest, by simp, scrut⟩
      else
        match splitStrEnumTerm target (s₁ :: s₂ :: rest) (.var .here) with
        | none => none
        | some ⟨remTail, hNe, subSplit⟩ =>
            match remTail, hNe, subSplit with
            | [], hNe, _ => False.elim (hNe rfl)
            | rHead :: rRest, _, subSplit' =>
                some ⟨s :: rHead :: rRest, by simp,
                  .caseSum scrut
                    (.inr (.inl (.var .here)))
                    (.caseSum subSplit'
                      (.inl (.var .here))
                      (.inr (.inr (.var .here))))⟩

private def extractStrEnumTest : RawExpr → Option (String × String × Bool)
  | .bin "===" (.var vName _) (.strLit lit _) _
  | .bin "===" (.strLit lit _) (.var vName _) _ => some (vName, lit, true)
  | .bin "!==" (.var vName _) (.strLit lit _) _
  | .bin "!==" (.strLit lit _) (.var vName _) _ => some (vName, lit, false)
  | .un "!" inner _ => (extractStrEnumTest inner).map fun (v, l, eq) => (v, l, !eq)
  | _ => none

structure StrEnumNarrow (brands : List BrandMeta) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  name     : String
  lit      : String
  isEq     : Bool
  origBase : BaseTy
  origRef  : RefBaseTy (projectPol brands) origBase
  split    : SplitStrEnumRes (projectPol brands) m Γ

def unwrapBaseStrEnum (brands : List BrandMeta) : BaseTy → Option (List String)
  | .strEnum lits => some lits
  | .brand tag inner =>
      if isTransparentBrand brands tag then unwrapBaseStrEnum brands inner else none
  | _ => none

def checkVarStrEnumLitCmp {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx (projectPol brands) Γ) (vName lit : String) (negate : Bool) : DiscLitCmpRes :=
  match ctx.lookup vName with
  | some ⟨.narrowedStrLit curLit origBase _, _⟩ =>
      match unwrapBaseStrEnum brands origBase with
      | some origLits =>
          if !origLits.contains lit then
            .unknownVariant (BaseTy.strEnum origLits).pretty lit
          else
            let eq := curLit == lit
            .fold (if negate then !eq else eq)
      | none =>
          let eq := curLit == lit
          .fold (if negate then !eq else eq)
  | some ⟨.narrowedStrEnum remLits origBase _, _⟩ =>
      match unwrapBaseStrEnum brands origBase with
      | some origLits =>
          if !origLits.contains lit then
            .unknownVariant (BaseTy.strEnum origLits).pretty lit
          else if !remLits.contains lit then
            .fold negate
          else .passthrough
      | none => .passthrough
  | some ⟨.val ⟨⟨false, origBase⟩, _⟩, _⟩ =>
      match unwrapBaseStrEnum brands origBase with
      | some lits =>
          if !lits.contains lit then
            .unknownVariant (BaseTy.strEnum lits).pretty lit
          else .passthrough
      | none => .passthrough
  | _ => .passthrough

def findStrEnumNarrow {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx (projectPol brands) Γ) (cond : RawExpr) : Option (StrEnumNarrow brands m Γ) := do
  let (vName, lit, isEq) ← extractStrEnumTest cond
  match ctx.lookup vName with
  | some ⟨.val ⟨⟨false, origBase⟩, ⟨origRef, _⟩⟩, mem⟩ =>
      match unwrapTransparent (brands := brands) (m := m) origRef (.var mem) with
      | ⟨.strEnum lits, _, scrut⟩ =>
          (splitStrEnumTerm lit lits scrut).map fun sp =>
            ⟨vName, lit, isEq, origBase, origRef, sp⟩
      | _ => none
  | some ⟨.narrowedStrEnum remLits origBase origRef, mem⟩ =>
      (splitStrEnumTerm lit remLits (.var mem)).map fun sp =>
        ⟨vName, lit, isEq, origBase, origRef, sp⟩
  | _ => none

private def extractPredCall : RawExpr → Option (String × String × Bool)
  | .call predName [.var vName _] _ => some (predName, vName, true)
  | .un "!" inner _ => (extractPredCall inner).map fun (p, v, isPos) => (p, v, !isPos)
  | _ => none

structure PredNarrow (pol : BoundaryPolicy) where
  vName     : String
  isPos     : Bool
  carrierTy : RTy tsPrimSig
  predRef   : PredRef pol carrierTy

def findPredNarrow {brands : List BrandMeta} {Γ : List (RTy tsPrimSig)}
    (env : ElabEnv brands) (ctx : Ctx (projectPol brands) Γ) (cond : RawExpr) :
    Option (PredNarrow (projectPol brands)) := do
  let (predName, vName, isPos) ← extractPredCall cond
  let entry ← lookupAssoc env.predScope predName
  if !entry.isRuntime then none
  else
    match ctx.lookup vName with
    | some ⟨.val τ, _⟩ =>
        if h : entry.carrierTy = τ.erased then
          some ⟨vName, isPos, τ.erased.toRTy, h ▸ entry.predRef⟩
        else none
    | some ⟨.narrowedSingle _ _ _ origBase _, _⟩
    | some ⟨.narrowedSub _ _ origBase _, _⟩
    | some ⟨.narrowedStrLit _ origBase _, _⟩
    | some ⟨.narrowedStrEnum _ origBase _, _⟩ =>
        if h : entry.carrierTy = .plain origBase then
          have hR : entry.carrierTy.toRTy = origBase.toRTy := by rw [h]
          some ⟨vName, isPos, origBase.toRTy, hR ▸ entry.predRef⟩
        else none
    | _ => none

def discMissEntry {pol : BoundaryPolicy} (disc : String) (origBase : BaseTy)
    (origRef : RefBaseTy pol origBase) :
    {remVs : List (String × List (String × Bool × BaseTy))} →
    RefVariants pol remVs → remVs ≠ [] →
    { e : CtxEntry pol // e.toRTy = variantsToRTy remVs }
  | [], _, hNe => False.elim (hNe rfl)
  | [(otherTag, _)], .cons _ otherRefFs .nil, _ =>
      ⟨.narrowedSingle disc otherTag otherRefFs origBase origRef, rfl⟩
  | _ :: _ :: _, rvs, _ =>
      ⟨.narrowedSub disc rvs origBase origRef, rfl⟩

def strEnumMissEntry {pol : BoundaryPolicy} (origBase : BaseTy)
    (origRef : RefBaseTy pol origBase) :
    (remLits : List String) → remLits ≠ [] →
    { e : CtxEntry pol // e.toRTy = strEnumToRTy remLits }
  | [], hNe => False.elim (hNe rfl)
  | [otherLit], _ => ⟨.narrowedStrLit otherLit origBase origRef, rfl⟩
  | l₁ :: l₂ :: rest, _ => ⟨.narrowedStrEnum (l₁ :: l₂ :: rest) origBase origRef, rfl⟩

/-- Unified result of recognizing a single sum-splitting narrowing condition
    (`x !== undefined`, `x.disc === "tag"`, or `x === "lit"`). -/
structure SumSplitNarrow (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  inlName   : String
  inlEntry  : CtxEntry pol
  inrName   : String
  inrEntry  : CtxEntry pol
  inlIsThn  : Bool
  splitTerm : Term tsPrimSig pol m Γ (.sum inlEntry.toRTy inrEntry.toRTy)

def findSumSplitNarrow {brands : List BrandMeta} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx (projectPol brands) Γ) (cond : RawExpr) :
    Option (SumSplitNarrow (projectPol brands) m Γ) :=
  match findUndefNarrow ctx cond with
  | some ⟨vName, base, baseRef, isEqUndef, mem⟩ =>
      some {
        inlName   := vName
        inlEntry  := .val ⟨.plain base, ⟨baseRef, []⟩⟩
        inrName   := "<undef>"
        inrEntry  := .val (RefDataTy.plain (.plain .bool))
        inlIsThn  := !isEqUndef
        splitTerm := .var mem
      }
  | none =>
      match findDiscNarrow (brands := brands) (m := m) ctx cond with
      | some ⟨vName, disc, tag, isEq, origBase, origRef,
              ⟨_, targetRefFs, _, remRefVs, hRemNe, splitTerm⟩⟩ =>
          let ⟨missEntry, hMiss⟩ := discMissEntry disc origBase origRef remRefVs hRemNe
          some {
            inlName   := vName
            inlEntry  := .narrowedSingle disc tag targetRefFs origBase origRef
            inrName   := vName
            inrEntry  := missEntry
            inlIsThn  := isEq
            splitTerm := hMiss.symm ▸ splitTerm
          }
      | none =>
          match findStrEnumNarrow (brands := brands) (m := m) ctx cond with
          | some ⟨vName, lit, isEq, origBase, origRef, ⟨remLits, hRemNe, splitTerm⟩⟩ =>
              let ⟨missEntry, hMiss⟩ := strEnumMissEntry origBase origRef remLits hRemNe
              some {
                inlName   := vName
                inlEntry  := .narrowedStrLit lit origBase origRef
                inrName   := vName
                inrEntry  := missEntry
                inlIsThn  := isEq
                splitTerm := hMiss.symm ▸ splitTerm
              }
          | none => none

/-- Abstract branch-combining algebra unifying Checked (`RefTerm`), Synthesized
    (`Σ τ, RefTerm τ`), and Effectful (`EffTermRes`) single-condition narrowing and
    compound `&&`-bundle unpacking. -/
structure BranchAlgebra (pol : BoundaryPolicy) (m : Mod)
    (impTys Γ_mod : List (RTy tsPrimSig))
    (toExtra : List (RTy tsPrimSig) → List (RTy tsPrimSig))
    (Res : List (RTy tsPrimSig) → Type) where
  mkCaseSum : ∀ {loc : List (RTy tsPrimSig)} {τ₁ τ₂ : RTy tsPrimSig},
    Term tsPrimSig pol m (toExtra loc ++ Γ_mod) (.sum τ₁ τ₂) →
    List (CallObl pol impTys) →
    Res (τ₁ :: loc) → Res (τ₂ :: loc) → ElabM (Res loc)
  mkIte : ∀ {loc : List (RTy tsPrimSig)},
    Term tsPrimSig pol m (toExtra loc ++ Γ_mod) .bool →
    List (CallObl pol impTys) →
    Res loc → Res loc → ElabM (Res loc)
  mkUnpackPair : ∀ {loc : List (RTy tsPrimSig)} {τ₁ τ₂ : RTy tsPrimSig},
    Res (τ₂ :: τ₁ :: (.pair τ₁ τ₂) :: loc) → ElabM (Res ((.pair τ₁ τ₂) :: loc))

def elabSingleNarrowBranchWith {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod loc : List (RTy tsPrimSig)}
    (toExtra : List (RTy tsPrimSig) → List (RTy tsPrimSig))
    (hCons : ∀ a xs, toExtra (a :: xs) = a :: toExtra xs)
    (Res : List (RTy tsPrimSig) → Type)
    (alg : BranchAlgebra (projectPol brands) m impTys Γ_mod toExtra Res)
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m
      (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra loc ++ impTys))
    (ctx : Ctx (projectPol brands) (toExtra loc ++ Γ_mod)) (cond : RawExpr)
    (elabCond : ElabM (RefTerm (projectPol brands) m (toExtra loc ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool))))
    (elabThn : ∀ {loc'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra loc' ++ impTys) →
      Ctx (projectPol brands) (toExtra loc' ++ Γ_mod) → ElabM (Res loc'))
    (elabEls : ∀ {loc'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra loc' ++ impTys) →
      Ctx (projectPol brands) (toExtra loc' ++ Γ_mod) → ElabM (Res loc')) :
    ElabM (Res loc) := do
  match findSumSplitNarrow (brands := brands) (m := m) ctx cond with
  | some s =>
      let splitC := octx.lc.closeSmart (toExtra loc) s.splitTerm
      let pfInl : PathFrame tsPrimSig (projectPol brands) m
          (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra (s.inlEntry.toRTy :: loc) ++ impTys) :=
        hCons s.inlEntry.toRTy loc ▸ pf.append (.assumeInl splitC .nil)
      let pfInr : PathFrame tsPrimSig (projectPol brands) m
          (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra (s.inrEntry.toRTy :: loc) ++ impTys) :=
        hCons s.inrEntry.toRTy loc ▸ pf.append (.assumeInr splitC .nil)
      let ctxInl : Ctx (projectPol brands) (toExtra (s.inlEntry.toRTy :: loc) ++ Γ_mod) :=
        hCons s.inlEntry.toRTy loc ▸ Ctx.cons s.inlName s.inlEntry ctx
      let ctxInr : Ctx (projectPol brands) (toExtra (s.inrEntry.toRTy :: loc) ++ Γ_mod) :=
        hCons s.inrEntry.toRTy loc ▸ Ctx.cons s.inrName s.inrEntry ctx
      if s.inlIsThn then
        let inlRes ← elabThn (loc' := s.inlEntry.toRTy :: loc) pfInl ctxInl
        let inrRes ← elabEls (loc' := s.inrEntry.toRTy :: loc) pfInr ctxInr
        alg.mkCaseSum s.splitTerm [] inlRes inrRes
      else
        let inrRes ← elabThn (loc' := s.inrEntry.toRTy :: loc) pfInr ctxInr
        let inlRes ← elabEls (loc' := s.inlEntry.toRTy :: loc) pfInl ctxInl
        alg.mkCaseSum s.splitTerm [] inlRes inrRes
  | none =>
      let condRt ← elabCond
      let condC := octx.lc.closeSmart (toExtra loc) condRt.term
      let (ctxThn, ctxEls) := match findPredNarrow env ctx cond with
        | some ⟨vName, true, _, pr⟩  => (ctx.refineVar vName pr, ctx)
        | some ⟨vName, false, _, pr⟩ => (ctx, ctx.refineVar vName pr)
        | none                       => (ctx, ctx)
      let thnRes ← elabThn (loc' := loc) (pf.append (.assumeTrue condC .nil)) ctxThn
      let elsRes ← elabEls (loc' := loc) (pf.append (.assumeFalse condC .nil)) ctxEls
      alg.mkIte condRt.term condRt.obls thnRes elsRes

private def checkedBranchAlg {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod : List (RTy tsPrimSig)} (τ : RefDataTy pol) :
    BranchAlgebra pol m impTys Γ_mod id (fun extra => RefTerm pol m (extra ++ Γ_mod) impTys τ) where
  mkCaseSum scrut extraObls inlRt inrRt :=
    pure ⟨.caseSum scrut inlRt.term inrRt.term, extraObls ++ inlRt.obls ++ inrRt.obls⟩
  mkIte condT extraObls thnRt elsRt :=
    pure ⟨.ite condT thnRt.term elsRt.term, extraObls ++ thnRt.obls ++ elsRt.obls⟩
  mkUnpackPair innerRt :=
    pure ⟨termLetIn (.fst (.var .here)) (termLetIn (.snd (.var (.there .here))) innerRt.term), innerRt.obls⟩

def elabSingleNarrowBranch {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)} {τ : RefDataTy (projectPol brands)}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) (cond : RawExpr)
    (elabCond : ElabM (RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool))))
    (elabThn : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (RefTerm (projectPol brands) m (extra' ++ Γ_mod) impTys τ))
    (elabEls : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (RefTerm (projectPol brands) m (extra' ++ Γ_mod) impTys τ)) :
    ElabM (RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys τ) :=
  elabSingleNarrowBranchWith id (fun _ _ => rfl) _ (checkedBranchAlg τ) env octx pf ctx cond elabCond elabThn elabEls

/-! ## 5. Compound `&&` / `||` Flattening & Narrowing Bundle Helpers -/

theorem list_len_lt_sizeOf {α : Type} [SizeOf α] :
    ∀ (xs : List α), xs.length < sizeOf xs
  | []      => by simp
  | _ :: xs => by
      have ih := list_len_lt_sizeOf xs
      simp; omega

theorem span_sizeOf_pos (sp : Span) : 0 < sizeOf sp := by
  cases sp; simp; omega

theorem rawExpr_bin_sizeOf_gt (op : String) (l r : RawExpr) (sp : Span) :
    sizeOf l + sizeOf r + 1 < sizeOf (RawExpr.bin op l r sp) := by
  have hsp := span_sizeOf_pos sp
  simp; omega

mutual
  /-- Additive count of pure callback & switch nodes for termination of mutual expression/statement elaboration. -/
  def exprWeight : RawExpr → Nat
    | .bin _ l r _ => exprWeight l + exprWeight r
    | .un _ a _ => exprWeight a
    | .obj fs _ => fieldExprsWeight fs
    | .objSpread base ovs _ => exprWeight base + fieldExprsWeight ovs
    | .arrLit es _ => exprsWeight es
    | .prop t _ _ => exprWeight t
    | .listLen t _ => exprWeight t
    | .listMap t _ _ _ body _ => exprWeight t + 1 + stmtsWeight body
    | .listFilter t _ _ _ body _ => exprWeight t + 1 + stmtsWeight body
    | .listSome t _ _ _ body _ => exprWeight t + 1 + stmtsWeight body
    | .listEvery t _ _ _ body _ => exprWeight t + 1 + stmtsWeight body
    | .listIncludes t a _ => exprWeight t + exprWeight a
    | .listReduce t _ _ _ _ _ body init _ => exprWeight t + exprWeight init + 1 + stmtsWeight body
    | .strStartsWith t p _ => exprWeight t + exprWeight p
    | .ite c t e _ => exprWeight c + exprWeight t + exprWeight e
    | .call _ args _ => exprsWeight args
    | .methodCall _ _ args _ => exprsWeight args
    | .wrap _ a _ => exprWeight a
    | .unwrap _ a _ => exprWeight a
    | _ => 0

  def exprsWeight : List RawExpr → Nat
    | [] => 0
    | e :: rest => exprWeight e + exprsWeight rest

  def fieldExprsWeight : List (String × RawExpr) → Nat
    | [] => 0
    | (_, e) :: rest => exprWeight e + fieldExprsWeight rest

  def stmtsWeight : List RawStmt → Nat
    | [] => 0
    | s :: rest => stmtWeight s + stmtsWeight rest

  def switchCasesWeight : List RawSwitchCase → Nat
    | [] => 0
    | ⟨_, ss, _⟩ :: rest => stmtsWeight ss + switchCasesWeight rest

  def stmtWeight : RawStmt → Nat
    | .constDecl _ _ init _ => exprWeight init
    | .ifStmt c t e _ => exprWeight c + stmtsWeight t + stmtsWeight e
    | .switchStmt scrut cs _ => exprWeight scrut + 1 + switchCasesWeight cs
    | .ret e _ => exprWeight e
    | _ => 0
end

private theorem fieldExprsWeight_eq_sum :
    ∀ (xs : List (String × RawExpr)), fieldExprsWeight xs = (xs.map fun p => exprWeight p.2).sum
  | [] => rfl
  | (_, e) :: rest => by simp [fieldExprsWeight, fieldExprsWeight_eq_sum rest]

theorem fieldExprsWeight_sortFields (xs : List (String × RawExpr)) :
    fieldExprsWeight (sortFields xs) = fieldExprsWeight xs := by
  rw [fieldExprsWeight_eq_sum, fieldExprsWeight_eq_sum, sum_sortFields]

theorem fieldExprsWeight_filter_le (p : String × RawExpr → Bool) :
    ∀ (xs : List (String × RawExpr)), fieldExprsWeight (xs.filter p) ≤ fieldExprsWeight xs
  | [] => Nat.le_refl _
  | (k, e) :: rest => by
      have ih := fieldExprsWeight_filter_le p rest
      simp only [List.filter, fieldExprsWeight]
      cases p (k, e) <;> simp [fieldExprsWeight] <;> omega

theorem rawExpr_sizeOf_pos (r : RawExpr) : 0 < sizeOf r := by
  cases r <;> simp <;> omega

private def flattenAndAux : (e : RawExpr) → (acc : List RawExpr) →
    { xs : List RawExpr //
      sizeOf xs + acc.length ≤ sizeOf e + sizeOf acc + xs.length ∧
      exprsWeight xs = exprWeight e + exprsWeight acc }
  | .bin "&&" l r sp, acc =>
      let ⟨rAcc, hrSz, hrW⟩ := flattenAndAux r acc
      let ⟨lAcc, hlSz, hlW⟩ := flattenAndAux l rAcc
      ⟨lAcc, by have hBin := rawExpr_bin_sizeOf_gt "&&" l r sp; omega,
        by simp only [exprWeight]; omega⟩
  | e, acc =>
      ⟨e :: acc, by simp; omega, rfl⟩

def flattenAndPair (l r : RawExpr) (sp : Span) :
    { xs : List RawExpr //
      sizeOf xs - xs.length < sizeOf (RawExpr.bin "&&" l r sp) ∧
      exprsWeight xs = exprWeight (RawExpr.bin "&&" l r sp) } :=
  let ⟨rAcc, hrSz, hrW⟩ := flattenAndAux r []
  let ⟨lAcc, hlSz, hlW⟩ := flattenAndAux l rAcc
  ⟨lAcc, by
    have hBin := rawExpr_bin_sizeOf_gt "&&" l r sp
    simp at hrSz
    omega,
    by simp only [exprWeight, exprsWeight] at hrW ⊢; omega⟩

private def flattenOrAux : (e : RawExpr) → (acc : List RawExpr) →
    { xs : List RawExpr //
      sizeOf xs + acc.length ≤ sizeOf e + sizeOf acc + xs.length ∧
      exprsWeight xs = exprWeight e + exprsWeight acc }
  | .bin "||" l r sp, acc =>
      let ⟨rAcc, hrSz, hrW⟩ := flattenOrAux r acc
      let ⟨lAcc, hlSz, hlW⟩ := flattenOrAux l rAcc
      ⟨lAcc, by have hBin := rawExpr_bin_sizeOf_gt "||" l r sp; omega,
        by simp only [exprWeight]; omega⟩
  | e, acc =>
      ⟨e :: acc, by simp; omega, rfl⟩

def flattenOrPair (l r : RawExpr) (sp : Span) :
    { xs : List RawExpr //
      sizeOf xs - xs.length < sizeOf (RawExpr.bin "||" l r sp) ∧
      exprsWeight xs = exprWeight (RawExpr.bin "||" l r sp) } :=
  let ⟨rAcc, hrSz, hrW⟩ := flattenOrAux r []
  let ⟨lAcc, hlSz, hlW⟩ := flattenOrAux l rAcc
  ⟨lAcc, by
    have hBin := rawExpr_bin_sizeOf_gt "||" l r sp
    simp at hrSz
    omega,
    by simp only [exprWeight, exprsWeight] at hrW ⊢; omega⟩

def bundleRTy {pol : BoundaryPolicy} : List (String × CtxEntry pol) → RTy tsPrimSig
  | []           => .base .unit
  | (_, e) :: rs => .pair e.toRTy (bundleRTy rs)

abbrev RefinedVarList (pol : BoundaryPolicy) :=
  List (String × Σ c : RTy tsPrimSig, PredRef pol c)

def applyRefinedVars {pol : BoundaryPolicy} {Γ : List (RTy tsPrimSig)}
    (ctx : Ctx pol Γ) : RefinedVarList pol → Ctx pol Γ
  | []                  => ctx
  | (v, ⟨_, pr⟩) :: rs => applyRefinedVars (ctx.refineVar v pr) rs

inductive AndRes (pol : BoundaryPolicy) (m : Mod) (Γ : List (RTy tsPrimSig)) where
  | plain  (cond : Term tsPrimSig pol m Γ .bool) (refs : RefinedVarList pol)
  | narrow (bindings : List (String × CtxEntry pol))
           (refs : RefinedVarList pol)
           (bundle : Term tsPrimSig pol m Γ (.sum (bundleRTy bindings) .bool))

def wrapAndPlain {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    (condT : Term tsPrimSig pol m Γ .bool) (extraRefs : RefinedVarList pol)
    (restRes : AndRes pol m Γ) : AndRes pol m Γ :=
  match condT, restRes with
  | .litBool false, .narrow bindings refs _ => .narrow bindings (extraRefs ++ refs) (.inr (.litBool false))
  | .litBool false, .plain _ _              => .plain (.litBool false) []
  | .litBool true,  .plain r refs           => .plain r (extraRefs ++ refs)
  | .litBool true,  .narrow bs refs bT      => .narrow bs (extraRefs ++ refs) bT
  | c, .plain (.litBool true) refs          => .plain c (extraRefs ++ refs)
  | _, .plain (.litBool false) _            => .plain (.litBool false) []
  | c, .plain restBool refs                 => .plain (.ite c restBool (.litBool false)) (extraRefs ++ refs)
  | c, .narrow bindings refs bundleT        =>
      .narrow bindings (extraRefs ++ refs) (.ite c bundleT (.inr (.litBool false)))

def wrapAndNarrowInl {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    {rightTy : RTy tsPrimSig}
    (vName : String) (entry : CtxEntry pol)
    (splitTerm : Term tsPrimSig pol m Γ (.sum entry.toRTy rightTy))
    (restRes : AndRes pol m (entry.toRTy :: Γ)) :
    AndRes pol m Γ :=
  match restRes with
  | .plain (.litBool false) _ => .plain (.litBool false) []
  | .plain (.litBool true) refs =>
      .narrow [(vName, entry)] refs
        (.caseSum splitTerm
          (.inl (.pair (.var .here) (.lit .unit)))
          (.inr (.litBool false)))
  | .plain restBool refs =>
      .narrow [(vName, entry)] refs
        (.caseSum splitTerm
          (.ite restBool (.inl (.pair (.var .here) (.lit .unit))) (.inr (.litBool false)))
          (.inr (.litBool false)))
  | .narrow tailBindings refs restBundle =>
      .narrow ((vName, entry) :: tailBindings) refs
        (.caseSum splitTerm
          (.caseSum restBundle
            (.inl (.pair (.var (.there .here)) (.var .here)))
            (.inr (.litBool false)))
          (.inr (.litBool false)))

def wrapAndNarrowInr {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy tsPrimSig)}
    {leftTy : RTy tsPrimSig}
    (vName : String) (entry : CtxEntry pol)
    (splitTerm : Term tsPrimSig pol m Γ (.sum leftTy entry.toRTy))
    (restRes : AndRes pol m (entry.toRTy :: Γ)) :
    AndRes pol m Γ :=
  match restRes with
  | .plain (.litBool false) _ => .plain (.litBool false) []
  | .plain (.litBool true) refs =>
      .narrow [(vName, entry)] refs
        (.caseSum splitTerm
          (.inr (.litBool false))
          (.inl (.pair (.var .here) (.lit .unit))))
  | .plain restBool refs =>
      .narrow [(vName, entry)] refs
        (.caseSum splitTerm
          (.inr (.litBool false))
          (.ite restBool (.inl (.pair (.var .here) (.lit .unit))) (.inr (.litBool false))))
  | .narrow tailBindings refs restBundle =>
      .narrow ((vName, entry) :: tailBindings) refs
        (.caseSum splitTerm
          (.inr (.litBool false))
          (.caseSum restBundle
            (.inl (.pair (.var (.there .here)) (.var .here)))
            (.inr (.litBool false))))

private def unpackAndBundleWith {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod : List (RTy tsPrimSig)}
    (toExtra : List (RTy tsPrimSig) → List (RTy tsPrimSig))
    (hCons : ∀ a xs, toExtra (a :: xs) = a :: toExtra xs)
    (Res : List (RTy tsPrimSig) → Type)
    (alg : BranchAlgebra (projectPol brands) m impTys Γ_mod toExtra Res)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod) :
    (remBindings : List (String × CtxEntry (projectPol brands))) →
    {locBase : List (RTy tsPrimSig)} →
    PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys)
      (toExtra (bundleRTy remBindings :: locBase) ++ impTys) →
    Ctx (projectPol brands) (toExtra (bundleRTy remBindings :: locBase) ++ Γ_mod) →
    (∀ {loc'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra loc' ++ impTys) →
      Ctx (projectPol brands) (toExtra loc' ++ Γ_mod) → ElabM (Res loc')) →
    ElabM (Res (bundleRTy remBindings :: locBase))
  | [], _, pfCur, ctxCur, k => k pfCur ctxCur
  | (vName, entry) :: rest, locBase, pfCur, ctxCur, k => do
      let bTy := bundleRTy ((vName, entry) :: rest)
      let pf0 : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys)
          ((.pair entry.toRTy (bundleRTy rest) :: toExtra locBase) ++ impTys) :=
        hCons bTy locBase ▸ pfCur
      let pf1 : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys)
          ((entry.toRTy :: bTy :: toExtra locBase) ++ impTys) :=
        pf0.append (.bindLet (.fst (.var .here)) .nil)
      let pf2 : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys)
          (toExtra (bundleRTy rest :: entry.toRTy :: bTy :: locBase) ++ impTys) :=
        have h : toExtra (bundleRTy rest :: entry.toRTy :: bTy :: locBase) =
                 bundleRTy rest :: entry.toRTy :: bTy :: toExtra locBase := by
          simp [hCons]
        h.symm ▸ pf1.append (.bindLet (.snd (.var (.there .here))) .nil)
      let ctx1 : Ctx (projectPol brands) ((entry.toRTy :: bTy :: toExtra locBase) ++ Γ_mod) :=
        Ctx.cons vName entry (hCons bTy locBase ▸ ctxCur)
      let ctx2 : Ctx (projectPol brands) (toExtra (bundleRTy rest :: entry.toRTy :: bTy :: locBase) ++ Γ_mod) :=
        have h : toExtra (bundleRTy rest :: entry.toRTy :: bTy :: locBase) =
                 bundleRTy rest :: entry.toRTy :: bTy :: toExtra locBase := by
          simp [hCons]
        h.symm ▸ Ctx.cons "<bundle>" (.hidden (bundleRTy rest)) ctx1
      let innerRes ←
        unpackAndBundleWith toExtra hCons Res alg octx rest
          (locBase := entry.toRTy :: bTy :: locBase) pf2 ctx2 k
      alg.mkUnpackPair innerRes

def finishAndBranchWith {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod loc : List (RTy tsPrimSig)}
    (toExtra : List (RTy tsPrimSig) → List (RTy tsPrimSig))
    (hCons : ∀ a xs, toExtra (a :: xs) = a :: toExtra xs)
    (Res : List (RTy tsPrimSig) → Type)
    (alg : BranchAlgebra (projectPol brands) m impTys Γ_mod toExtra Res)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra loc ++ impTys))
    (ctx : Ctx (projectPol brands) (toExtra loc ++ Γ_mod))
    (andRes : AndRes (projectPol brands) m (toExtra loc ++ Γ_mod))
    (condObs : List (CallObl (projectPol brands) impTys))
    (elabThn : ∀ {loc'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra loc' ++ impTys) →
      Ctx (projectPol brands) (toExtra loc' ++ Γ_mod) → ElabM (Res loc'))
    (elabEls : ∀ {loc'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra loc' ++ impTys) →
      Ctx (projectPol brands) (toExtra loc' ++ Γ_mod) → ElabM (Res loc')) :
    ElabM (Res loc) := do
  match andRes with
  | .plain condT refs =>
      let condC := octx.lc.closeSmart (toExtra loc) condT
      let thnRes ← elabThn (loc' := loc) (pf.append (.assumeTrue condC .nil)) (applyRefinedVars ctx refs)
      let elsRes ← elabEls (loc' := loc) (pf.append (.assumeFalse condC .nil)) ctx
      alg.mkIte condT condObs thnRes elsRes
  | .narrow bindings refs bundleT =>
      let bundleC := octx.lc.closeSmart (toExtra loc) bundleT
      let pfThn0 : PathFrame tsPrimSig (projectPol brands) m
          (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra (bundleRTy bindings :: loc) ++ impTys) :=
        hCons (bundleRTy bindings) loc ▸
          match bundleT with
          | .inr _ => pf.append (.assumeTrue (.litBool false) (.assumeInl bundleC .nil))
          | _      => pf.append (.assumeInl bundleC .nil)
      let ctxThn0 : Ctx (projectPol brands) (toExtra (bundleRTy bindings :: loc) ++ Γ_mod) :=
        hCons (bundleRTy bindings) loc ▸ Ctx.cons "<bundle>" (.hidden (bundleRTy bindings)) ctx
      let thnRes ← unpackAndBundleWith toExtra hCons Res alg octx bindings (locBase := loc) pfThn0 ctxThn0
        fun pf' ctx' => elabThn pf' (applyRefinedVars ctx' refs)
      let pfEls : PathFrame tsPrimSig (projectPol brands) m
          (octx.paramTys.map DataTy.toRTy ++ impTys) (toExtra (.bool :: loc) ++ impTys) :=
        hCons .bool loc ▸ pf.append (.assumeInr bundleC .nil)
      let ctxEls : Ctx (projectPol brands) (toExtra (.bool :: loc) ++ Γ_mod) :=
        hCons .bool loc ▸ Ctx.cons "<and-else>" (.val (RefDataTy.plain (.plain .bool))) ctx
      let elsRes ← elabEls (loc' := .bool :: loc) pfEls ctxEls
      alg.mkCaseSum bundleT condObs thnRes elsRes

def finishAndBranch {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)} {τ : RefDataTy (projectPol brands)}
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (andRes : AndRes (projectPol brands) m (extra ++ Γ_mod))
    (condObs : List (CallObl (projectPol brands) impTys))
    (elabThn : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (RefTerm (projectPol brands) m (extra' ++ Γ_mod) impTys τ))
    (elabEls : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (RefTerm (projectPol brands) m (extra' ++ Γ_mod) impTys τ)) :
    ElabM (RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys τ) :=
  finishAndBranchWith id (fun _ _ => rfl) _ (checkedBranchAlg τ) octx pf ctx andRes condObs elabThn elabEls

def mergeSynthBranches {pol : BoundaryPolicy} {m : Mod} {Γ₁ Γ₂ impTys : List (RTy tsPrimSig)}
    (fp : String) (sp : Span)
    (r₁ : Σ τ : RefDataTy pol, RefTerm pol m Γ₁ impTys τ)
    (r₂ : Σ τ : RefDataTy pol, RefTerm pol m Γ₂ impTys τ) :
    ElabM (Σ τ : RefDataTy pol,
      Term tsPrimSig pol m Γ₁ τ.erased.toRTy ×
      Term tsPrimSig pol m Γ₂ τ.erased.toRTy ×
      List (CallObl pol impTys)) :=
  let ⟨τ₁, rt₁⟩ := r₁
  let ⟨τ₂, rt₂⟩ := r₂
  if hEq : τ₁.erased = τ₂.erased then
    let r₂' : RefOf pol τ₁.erased := hEq ▸ τ₂.ref
    let t₂' : Term tsPrimSig pol m Γ₂ τ₁.erased.toRTy := hEq ▸ rt₂.term
    let refJoin : RefOf pol τ₁.erased :=
      if r₂'.coversRefs τ₁.ref then τ₁.ref
      else if τ₁.ref.coversRefs r₂' then r₂'
      else (RefDataTy.plain τ₁.erased).ref
    pure ⟨⟨τ₁.erased, refJoin⟩, rt₁.term, t₂', rt₁.obls ++ rt₂.obls⟩
  else
    elabFail fp "E_ITE_NEEDS_TYPE"
      s!"Ternary expression arms have incompatible types '{τ₁.erased.pretty}' and '{τ₂.erased.pretty}' and require an expected type." sp

private def synthBranchAlg {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod : List (RTy tsPrimSig)} (fp : String) (sp : Span) :
    BranchAlgebra pol m impTys Γ_mod id
      (fun extra => Σ τ : RefDataTy pol, RefTerm pol m (extra ++ Γ_mod) impTys τ) where
  mkCaseSum scrut extraObls inlR inrR := do
    let ⟨τ, inlT, inrT, obs⟩ ← mergeSynthBranches fp sp inlR inrR
    pure ⟨τ, ⟨.caseSum scrut inlT inrT, extraObls ++ obs⟩⟩
  mkIte condT extraObls thnR elsR := do
    let ⟨τ, thnT, elsT, obs⟩ ← mergeSynthBranches fp sp thnR elsR
    pure ⟨τ, ⟨.ite condT thnT elsT, extraObls ++ obs⟩⟩
  mkUnpackPair innerR :=
    let ⟨τ, innerRt⟩ := innerR
    pure ⟨τ, ⟨termLetIn (.fst (.var .here)) (termLetIn (.snd (.var (.there .here))) innerRt.term), innerRt.obls⟩⟩

def elabSingleNarrowBranchSynth {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (env : ElabEnv brands)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod)) (cond : RawExpr) (sp : Span)
    (elabCond : ElabM (RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys (RefDataTy.plain (.plain .bool))))
    (elabThn : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (Σ τ : RefDataTy (projectPol brands), RefTerm (projectPol brands) m (extra' ++ Γ_mod) impTys τ))
    (elabEls : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (Σ τ : RefDataTy (projectPol brands), RefTerm (projectPol brands) m (extra' ++ Γ_mod) impTys τ)) :
    ElabM (Σ τ : RefDataTy (projectPol brands), RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys τ) :=
  elabSingleNarrowBranchWith id (fun _ _ => rfl) _ (synthBranchAlg env.fp sp) env octx pf ctx cond elabCond elabThn elabEls

def finishAndBranchSynth {brands : List BrandMeta} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (fp : String) (sp : Span)
    (octx : OblCtx (projectPol brands) m impTys Γ_mod)
    (pf : PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx (projectPol brands) (extra ++ Γ_mod))
    (andRes : AndRes (projectPol brands) m (extra ++ Γ_mod))
    (condObs : List (CallObl (projectPol brands) impTys))
    (elabThn : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (Σ τ : RefDataTy (projectPol brands), RefTerm (projectPol brands) m (extra' ++ Γ_mod) impTys τ))
    (elabEls : ∀ {extra'},
      PathFrame tsPrimSig (projectPol brands) m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) →
      Ctx (projectPol brands) (extra' ++ Γ_mod) →
      ElabM (Σ τ : RefDataTy (projectPol brands), RefTerm (projectPol brands) m (extra' ++ Γ_mod) impTys τ)) :
    ElabM (Σ τ : RefDataTy (projectPol brands), RefTerm (projectPol brands) m (extra ++ Γ_mod) impTys τ) :=
  finishAndBranchWith id (fun _ _ => rfl) _ (synthBranchAlg fp sp) octx pf ctx andRes condObs elabThn elabEls

/-! ## Pure Callback Parameter Scope Insertion -/

def memInsertAt {a τ : RTy tsPrimSig} :
    ∀ (pre : List (RTy tsPrimSig)) {Γ : List (RTy tsPrimSig)},
      Mem (sig := tsPrimSig) τ (pre ++ Γ) → Mem (sig := tsPrimSig) τ (pre ++ a :: Γ)
  | [],      _, x        => .there x
  | _ :: _,  _, .here    => .here
  | _ :: ps, _, .there x => .there (memInsertAt ps x)

def Ctx.insertAt {pol : BoundaryPolicy} :
    ∀ (loc : List (RTy tsPrimSig)) (_name : String) (entry : CtxEntry pol) {rest : List (RTy tsPrimSig)},
      Ctx pol (loc ++ rest) → Ctx pol (loc ++ entry.toRTy :: rest)
  | [], name, entry, _, ctx => .cons name entry ctx
  | _ :: locRest, name, entry, _, .cons n e ctxRest =>
      .cons n e (Ctx.insertAt locRest name entry ctxRest)

def Ctx.insertParam {pol : BoundaryPolicy} (loc : List (RTy tsPrimSig)) (name : String)
    (τ : RefDataTy pol) {paramΓ Γ_mod : List (RTy tsPrimSig)}
    (ctx : Ctx pol ((loc ++ paramΓ) ++ Γ_mod)) :
    Ctx pol ((loc ++ (τ.erased.toRTy :: paramΓ)) ++ Γ_mod) :=
  have h1 : (loc ++ paramΓ) ++ Γ_mod = loc ++ (paramΓ ++ Γ_mod) := List.append_assoc _ _ _
  have h2 : loc ++ (CtxEntry.val τ).toRTy :: (paramΓ ++ Γ_mod) =
            (loc ++ (τ.erased.toRTy :: paramΓ)) ++ Γ_mod := by simp [CtxEntry.toRTy, List.append_assoc]
  h2 ▸ Ctx.insertAt loc name (.val τ) (h1 ▸ ctx)

private def pathFrameInsertAtAux {pol : BoundaryPolicy} {m : Mod} (a : RTy tsPrimSig) :
    ∀ {pre suf Δ : List (RTy tsPrimSig)},
      PathFrame tsPrimSig pol m (pre ++ suf) Δ →
      Σ (pre' : List (RTy tsPrimSig)),
        PLift (Δ = pre' ++ suf) × PathFrame tsPrimSig pol m (pre ++ a :: suf) (pre' ++ a :: suf)
  | pre, _, _, .nil => ⟨pre, ⟨rfl⟩, .nil⟩
  | pre, _, _, .assumeTrue c rest =>
      let ⟨pre', ⟨hEq⟩, rest'⟩ := pathFrameInsertAtAux a rest
      ⟨pre', ⟨hEq⟩, .assumeTrue (c.rename (memInsertAt pre)) rest'⟩
  | pre, _, _, .assumeFalse c rest =>
      let ⟨pre', ⟨hEq⟩, rest'⟩ := pathFrameInsertAtAux a rest
      ⟨pre', ⟨hEq⟩, .assumeFalse (c.rename (memInsertAt pre)) rest'⟩
  | pre, _, _, .bindLet (a := b) rhs rest =>
      let ⟨pre', ⟨hEq⟩, rest'⟩ := pathFrameInsertAtAux (pre := b :: pre) a rest
      ⟨pre', ⟨hEq⟩, .bindLet (rhs.rename (memInsertAt pre)) rest'⟩
  | pre, _, _, .assumeInl (τ₁ := τ₁) scrut rest =>
      let ⟨pre', ⟨hEq⟩, rest'⟩ := pathFrameInsertAtAux (pre := τ₁ :: pre) a rest
      ⟨pre', ⟨hEq⟩, .assumeInl (scrut.rename (memInsertAt pre)) rest'⟩
  | pre, _, _, .assumeInr (τ₂ := τ₂) scrut rest =>
      let ⟨pre', ⟨hEq⟩, rest'⟩ := pathFrameInsertAtAux (pre := τ₂ :: pre) a rest
      ⟨pre', ⟨hEq⟩, .assumeInr (scrut.rename (memInsertAt pre)) rest'⟩

def PathFrame.insertParam {pol : BoundaryPolicy} {m : Mod} (a : RTy tsPrimSig)
    (loc : List (RTy tsPrimSig)) {paramΓ impTys : List (RTy tsPrimSig)}
    (pf : PathFrame tsPrimSig pol m (paramΓ ++ impTys) ((loc ++ paramΓ) ++ impTys)) :
    PathFrame tsPrimSig pol m ((a :: paramΓ) ++ impTys) ((loc ++ (a :: paramΓ)) ++ impTys) :=
  let ⟨pre', ⟨hEq⟩, pf'⟩ := pathFrameInsertAtAux (pre := []) (suf := paramΓ ++ impTys) a pf
  have hPre : pre' = loc := by
    have h1 : loc ++ (paramΓ ++ impTys) = pre' ++ (paramΓ ++ impTys) := by
      simpa [List.append_assoc] using hEq
    exact (List.append_cancel_right h1).symm
  have hTarget : pre' ++ a :: (paramΓ ++ impTys) = (loc ++ (a :: paramΓ)) ++ impTys := by
    rw [hPre]; simp [List.append_assoc]
  hTarget ▸ pf'

/-- Pure callback parameter scope obtained by inserting `name : τ` into `(octx, pf, ctx)` at the
    parameter boundary, preserving all outer locals, narrowing assumptions, and refinements. -/
structure CallbackScope (pol : BoundaryPolicy) (m : Mod) (impTys Γ_mod extra : List (RTy tsPrimSig))
    (octx : OblCtx pol m impTys Γ_mod) (τ : RefDataTy pol) where
  loc       : List (RTy tsPrimSig)
  hExtra    : extra = loc ++ octx.paramTys.map DataTy.toRTy
  octx'     : OblCtx pol m impTys Γ_mod
  extra'    : List (RTy tsPrimSig)
  pf'       : PathFrame tsPrimSig pol m (octx'.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys)
  ctx'      : Ctx pol (extra' ++ Γ_mod)
  toHeadMem : ∀ {σ : RTy tsPrimSig},
    Mem (sig := tsPrimSig) σ (extra' ++ Γ_mod) →
    Mem (sig := tsPrimSig) σ (τ.erased.toRTy :: (extra ++ Γ_mod))

def CallbackScope.toHead {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    {octx : OblCtx pol m impTys Γ_mod} {τ : RefDataTy pol}
    (sc : CallbackScope pol m impTys Γ_mod extra octx τ) {σ : RTy tsPrimSig}
    (t : Term tsPrimSig pol m (sc.extra' ++ Γ_mod) σ) :
    Term tsPrimSig pol m (τ.erased.toRTy :: (extra ++ Γ_mod)) σ :=
  t.rename sc.toHeadMem

def enterCallbackParam {pol : BoundaryPolicy} {m : Mod}
    {impTys Γ_mod extra : List (RTy tsPrimSig)}
    (octx : OblCtx pol m impTys Γ_mod)
    (pf : PathFrame tsPrimSig pol m (octx.paramTys.map DataTy.toRTy ++ impTys) (extra ++ impTys))
    (ctx : Ctx pol (extra ++ Γ_mod))
    (name : String) (τ : RefDataTy pol) :
    CallbackScope pol m impTys Γ_mod extra octx τ :=
  let a := τ.erased
  let ⟨loc, ⟨hEq⟩, pfRaw⟩ :=
    pathFrameInsertAtAux (pre := []) (suf := octx.paramTys.map DataTy.toRTy ++ impTys) a.toRTy pf
  have hExtra : extra = loc ++ octx.paramTys.map DataTy.toRTy := by
    have h1 : extra ++ impTys = (loc ++ octx.paramTys.map DataTy.toRTy) ++ impTys := by
      simpa [List.append_assoc] using hEq
    exact List.append_cancel_right h1
  let octx' : OblCtx pol m impTys Γ_mod := {
    octx with
    paramNames := name :: octx.paramNames
    paramTys   := a :: octx.paramTys
    paramRefs  := .cons τ.ref octx.paramRefs
  }
  let extra' := loc ++ (a.toRTy :: octx.paramTys.map DataTy.toRTy)
  have hPfEq : loc ++ a.toRTy :: (octx.paramTys.map DataTy.toRTy ++ impTys) = extra' ++ impTys := by
    simp [extra', List.append_assoc]
  let pf' : PathFrame tsPrimSig pol m (octx'.paramTys.map DataTy.toRTy ++ impTys) (extra' ++ impTys) :=
    hPfEq ▸ pfRaw
  let ctx' : Ctx pol (extra' ++ Γ_mod) :=
    Ctx.insertParam loc name τ (hExtra ▸ ctx)
  {
    loc       := loc
    hExtra    := hExtra
    octx'     := octx'
    extra'    := extra'
    pf'       := pf'
    ctx'      := ctx'
    toHeadMem := fun x =>
      have h1 : extra' ++ Γ_mod = loc ++ a.toRTy :: (octx.paramTys.map DataTy.toRTy ++ Γ_mod) := by
        simp [extra', List.append_assoc]
      have h2 : a.toRTy :: (loc ++ (octx.paramTys.map DataTy.toRTy ++ Γ_mod)) =
                a.toRTy :: (extra ++ Γ_mod) := by
        rw [hExtra]; simp [List.append_assoc]
      h2 ▸ memMoveToHead loc (h1 ▸ x)
  }

end SoundTs
