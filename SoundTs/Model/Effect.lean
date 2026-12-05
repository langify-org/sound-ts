import Residual.Bridge.ValueEffect
import SoundTs.Model.Types
import SoundTs.Model.Contract

/-!
  SoundTs/Model/Effect.lean
  ==========================
  Layer 1 pure structured algebraic effects model (imports ONLY `Residual.Bridge.ValueEffect`,
  `SoundTs.Model.Types`, and `SoundTs.Model.Contract`; `Types.lean` MUST NOT import `Effect.lean`):

  - Universe-0 value carrier `TsVal : Type`, `TsEff := ValEff String String TsVal`, and
    `tsEffTypeEnv := valEffTypeEnv String String TsVal (fun _ => Unit)`.
  - Total computable `liftSemData` / `lowerSemData` bridging `SemTy (fun _ => Unit) d.toRTy`
    and `SemTy tsEffTypeEnv d.toRTy`, plus total computable `encodeDataVal` / `decodeDataVal`
    with exact left-inverse roundtrip theorem `decodeDataVal_encodeDataVal`.
  - Capability & resource specifications (`CapSpec`, `ResSpec`), `EffSlot` combinator slots,
    and `EffFnDecl` packaging intrinsically-typed `Residual.Term` bodies assembling `.tvar "Eff"`.
  - Machine-checked `[P]` theorems (`effFn_usesOnly`, `effFn_exec_sound`, `effFn_runScripted_exec`,
    and the slot-level `evalEffSlots_valEffRel` bridge for `Cert.lean`'s `effFn_secret_noninterference`).

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-! ## 1. Universe-0 Effect Value Carrier (`TsVal`) & Type Environment -/

inductive TsVal : Type where
  | str  (s : String)
  | big  (n : Int)
  | bool (b : Bool)
  | unit
  | pair (a b : TsVal)
  | inl  (v : TsVal)
  | inr  (v : TsVal)
  | list (elems : List TsVal)
  deriving Repr

mutual
  def TsVal.decEq : (a b : TsVal) → Decidable (a = b)
    | .str s₁, .str s₂ =>
        match _root_.decEq s₁ s₂ with
        | isTrue h => isTrue (congrArg TsVal.str h)
        | isFalse h => isFalse (fun heq => h (TsVal.str.inj heq))
    | .big n₁, .big n₂ =>
        match _root_.decEq n₁ n₂ with
        | isTrue h => isTrue (congrArg TsVal.big h)
        | isFalse h => isFalse (fun heq => h (TsVal.big.inj heq))
    | .bool b₁, .bool b₂ =>
        match _root_.decEq b₁ b₂ with
        | isTrue h => isTrue (congrArg TsVal.bool h)
        | isFalse h => isFalse (fun heq => h (TsVal.bool.inj heq))
    | .unit, .unit => isTrue rfl
    | .pair a₁ b₁, .pair a₂ b₂ =>
        match TsVal.decEq a₁ a₂, TsVal.decEq b₁ b₂ with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _ => isFalse (fun heq => h (TsVal.pair.inj heq).1)
        | _, isFalse h => isFalse (fun heq => h (TsVal.pair.inj heq).2)
    | .inl v₁, .inl v₂ =>
        match TsVal.decEq v₁ v₂ with
        | isTrue h => isTrue (congrArg TsVal.inl h)
        | isFalse h => isFalse (fun heq => h (TsVal.inl.inj heq))
    | .inr v₁, .inr v₂ =>
        match TsVal.decEq v₁ v₂ with
        | isTrue h => isTrue (congrArg TsVal.inr h)
        | isFalse h => isFalse (fun heq => h (TsVal.inr.inj heq))
    | .list xs₁, .list xs₂ =>
        match TsVal.listDecEq xs₁ xs₂ with
        | isTrue h => isTrue (congrArg TsVal.list h)
        | isFalse h => isFalse (fun heq => h (TsVal.list.inj heq))
    | .str _,     .big _      | .str _,     .bool _     | .str _,     .unit       | .str _,     .pair _ _   | .str _,     .inl _      | .str _,     .inr _      | .str _,     .list _
    | .big _,     .str _      | .big _,     .bool _     | .big _,     .unit       | .big _,     .pair _ _   | .big _,     .inl _      | .big _,     .inr _      | .big _,     .list _
    | .bool _,    .str _      | .bool _,    .big _      | .bool _,    .unit       | .bool _,    .pair _ _   | .bool _,    .inl _      | .bool _,    .inr _      | .bool _,    .list _
    | .unit,      .str _      | .unit,      .big _      | .unit,      .bool _     | .unit,      .pair _ _   | .unit,      .inl _      | .unit,      .inr _      | .unit,      .list _
    | .pair _ _,  .str _      | .pair _ _,  .big _      | .pair _ _,  .bool _     | .pair _ _,  .unit       | .pair _ _,  .inl _      | .pair _ _,  .inr _      | .pair _ _,  .list _
    | .inl _,     .str _      | .inl _,     .big _      | .inl _,     .bool _     | .inl _,     .unit       | .inl _,     .pair _ _   | .inl _,     .inr _      | .inl _,     .list _
    | .inr _,     .str _      | .inr _,     .big _      | .inr _,     .bool _     | .inr _,     .unit       | .inr _,     .pair _ _   | .inr _,     .inl _      | .inr _,     .list _
    | .list _,    .str _      | .list _,    .big _      | .list _,    .bool _     | .list _,    .unit       | .list _,    .pair _ _   | .list _,    .inl _      | .list _,    .inr _ =>
        isFalse (fun h => by cases h)

  def TsVal.listDecEq : (xs ys : List TsVal) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | x :: xs, y :: ys =>
        match TsVal.decEq x y, TsVal.listDecEq xs ys with
        | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
        | isFalse h, _ => isFalse (fun heq => h (List.cons.inj heq).1)
        | _, isFalse h => isFalse (fun heq => h (List.cons.inj heq).2)
end

instance : DecidableEq TsVal := TsVal.decEq

abbrev TsEff := ValEff String String TsVal

abbrev tsEffTypeEnv : String → Type :=
  valEffTypeEnv String String TsVal (fun _ => Unit)

/-! ## 2. Total `SemTy` Transport (`liftSemData` / `lowerSemData`) for `DataTy` -/

private def transportStrEnum {ρ₁ ρ₂ : String → Type} :
    (ls : List String) → SemTy ρ₁ (strEnumToRTy ls) → SemTy ρ₂ (strEnumToRTy ls)
  | [], () => ()
  | [_], () => ()
  | _ :: _ :: _, .inl () => .inl ()
  | _ :: s₂ :: rest, .inr r => .inr (transportStrEnum (s₂ :: rest) r)

private theorem transportStrEnum_inv {ρ₁ ρ₂ : String → Type} :
    ∀ (ls : List String) (v : SemTy ρ₁ (strEnumToRTy ls)),
      transportStrEnum (ρ₁ := ρ₂) (ρ₂ := ρ₁) ls (transportStrEnum ls v) = v
  | [], () => rfl
  | [_], () => rfl
  | _ :: _ :: _, .inl () => rfl
  | _ :: s₂ :: rest, .inr r => congrArg Sum.inr (transportStrEnum_inv (s₂ :: rest) r)

private def transportOptWith {ρ₁ ρ₂ : String → Type} :
    ∀ (opt : Bool) {b : BaseTy},
      (SemTy ρ₁ b.toRTy → SemTy ρ₂ b.toRTy) →
      SemTy ρ₁ (optRTy opt b.toRTy) → SemTy ρ₂ (optRTy opt b.toRTy)
  | false, _, f, v      => f v
  | true,  _, f, .inl x => .inl (f x)
  | true,  _, _, .inr y => .inr y

private theorem list_map_inv {α β : Type} (f : α → β) (g : β → α) (h : ∀ x, g (f x) = x) :
    ∀ xs : List α, (xs.map f).map g = xs
  | [] => rfl
  | x :: xs => by simp [h x, list_map_inv f g h xs]

mutual
  def transportBase {ρ₁ ρ₂ : String → Type} :
      (b : BaseTy) → SemTy ρ₁ b.toRTy → SemTy ρ₂ b.toRTy
    | .str, s => s
    | .big, n => n
    | .bool, b => b
    | .strEnum ls, v => transportStrEnum ls v
    | .list opt b, xs => xs.map (transportOptWith opt (transportBase b))
    | .record fs, v => transportFields fs v
    | .union _ vs, v => transportVariants vs v
    | .brand _ c, v => transportBase c v

  def transportFields {ρ₁ ρ₂ : String → Type} :
      (fs : List (String × Bool × BaseTy)) → SemTy ρ₁ (fieldsToRTy fs) → SemTy ρ₂ (fieldsToRTy fs)
    | [], () => ()
    | (_, opt, b) :: rest, (v, r) =>
        (transportOptWith opt (transportBase b) v, transportFields rest r)

  def transportVariants {ρ₁ ρ₂ : String → Type} :
      (vs : List (String × List (String × Bool × BaseTy))) →
      SemTy ρ₁ (variantsToRTy vs) → SemTy ρ₂ (variantsToRTy vs)
    | [], () => ()
    | [(_, fs)], v => transportFields fs v
    | (_, fs) :: _ :: _, .inl v => .inl (transportFields fs v)
    | (_, _) :: v₂ :: rest, .inr r => .inr (transportVariants (v₂ :: rest) r)
end

private theorem transportOptWith_inv {ρ₁ ρ₂ : String → Type}
    (opt : Bool) {b : BaseTy}
    (f : SemTy ρ₁ b.toRTy → SemTy ρ₂ b.toRTy)
    (g : SemTy ρ₂ b.toRTy → SemTy ρ₁ b.toRTy)
    (hfg : ∀ x, g (f x) = x) :
    ∀ v : SemTy ρ₁ (optRTy opt b.toRTy),
      transportOptWith opt g (transportOptWith opt f v) = v := by
  cases opt with
  | false => intro v; exact hfg v
  | true =>
      intro v; cases v with
      | inl x => exact congrArg Sum.inl (hfg x)
      | inr _ => rfl

mutual
  private theorem transportBase_inv {ρ₁ ρ₂ : String → Type} :
      ∀ (b : BaseTy) (v : SemTy ρ₁ b.toRTy),
        transportBase (ρ₁ := ρ₂) (ρ₂ := ρ₁) b (transportBase b v) = v
    | .str, _ => rfl
    | .big, _ => rfl
    | .bool, _ => rfl
    | .strEnum ls, v => transportStrEnum_inv ls v
    | .list opt b, xs =>
        list_map_inv (transportOptWith opt (transportBase b)) (transportOptWith opt (transportBase b))
          (transportOptWith_inv opt (transportBase b) (transportBase b) (transportBase_inv b)) xs
    | .record fs, v => transportFields_inv fs v
    | .union _ vs, v => transportVariants_inv vs v
    | .brand _ c, v => transportBase_inv c v

  private theorem transportFields_inv {ρ₁ ρ₂ : String → Type} :
      ∀ (fs : List (String × Bool × BaseTy)) (v : SemTy ρ₁ (fieldsToRTy fs)),
        transportFields (ρ₁ := ρ₂) (ρ₂ := ρ₁) fs (transportFields fs v) = v
    | [], () => rfl
    | (_, opt, b) :: rest, (v, r) =>
        Prod.ext
          (transportOptWith_inv opt (transportBase b) (transportBase b) (transportBase_inv b) v)
          (transportFields_inv rest r)

  private theorem transportVariants_inv {ρ₁ ρ₂ : String → Type} :
      ∀ (vs : List (String × List (String × Bool × BaseTy))) (v : SemTy ρ₁ (variantsToRTy vs)),
        transportVariants (ρ₁ := ρ₂) (ρ₂ := ρ₁) vs (transportVariants vs v) = v
    | [], () => rfl
    | [(_, fs)], v => transportFields_inv fs v
    | (_, fs) :: _ :: _, .inl v => congrArg Sum.inl (transportFields_inv fs v)
    | (_, _) :: v₂ :: rest, .inr r => congrArg Sum.inr (transportVariants_inv (v₂ :: rest) r)
end

def liftSemData (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) : SemTy tsEffTypeEnv d.toRTy :=
  transportOptWith d.opt (transportBase d.base) v

def lowerSemData (d : DataTy) (v : SemTy tsEffTypeEnv d.toRTy) : SemTy (fun _ => Unit) d.toRTy :=
  transportOptWith d.opt (transportBase d.base) v

theorem lowerSemData_liftSemData (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) :
    lowerSemData d (liftSemData d v) = v :=
  transportOptWith_inv d.opt (transportBase d.base) (transportBase d.base) (transportBase_inv d.base) v

theorem liftSemData_lowerSemData (d : DataTy) (v : SemTy tsEffTypeEnv d.toRTy) :
    liftSemData d (lowerSemData d v) = v :=
  transportOptWith_inv d.opt (transportBase d.base) (transportBase d.base) (transportBase_inv d.base) v

def liftSemParamEnv :
    (ps : List DataTy) →
    SemEnv (fun _ => Unit) (ps.map DataTy.toRTy) →
    SemEnv tsEffTypeEnv (ps.map DataTy.toRTy)
  | [], () => ()
  | p :: ps, (v, env) => (liftSemData p v, liftSemParamEnv ps env)

/-! ## 3. Total Computable `encodeDataVal` / `decodeDataVal` + Roundtrip -/

private def encodeStrEnum {ρ : String → Type} :
    (ls : List String) → SemTy ρ (strEnumToRTy ls) → TsVal
  | [], () => .unit
  | [_], () => .unit
  | _ :: _ :: _, .inl () => .inl .unit
  | _ :: s₂ :: rest, .inr r => .inr (encodeStrEnum (s₂ :: rest) r)

private def decodeStrEnum {ρ : String → Type} :
    (ls : List String) → TsVal → SemTy ρ (strEnumToRTy ls)
  | [], _ => ()
  | [_], _ => ()
  | _ :: _ :: _, .inl _ => .inl ()
  | _ :: s₂ :: rest, .inr r => .inr (decodeStrEnum (s₂ :: rest) r)
  | _ :: _ :: _, _ => .inl ()

private theorem decodeStrEnum_encodeStrEnum {ρ : String → Type} :
    ∀ (ls : List String) (v : SemTy ρ (strEnumToRTy ls)),
      decodeStrEnum (ρ := ρ) ls (encodeStrEnum ls v) = v
  | [], () => rfl
  | [_], () => rfl
  | _ :: _ :: _, .inl () => rfl
  | _ :: s₂ :: rest, .inr r => congrArg Sum.inr (decodeStrEnum_encodeStrEnum (s₂ :: rest) r)

private def encodeOptWith {ρ : String → Type} :
    ∀ (opt : Bool) {b : BaseTy},
      (SemTy ρ b.toRTy → TsVal) → SemTy ρ (optRTy opt b.toRTy) → TsVal
  | false, _, f, v      => f v
  | true,  _, f, .inl x => .inl (f x)
  | true,  _, _, .inr y => .inr (.bool y)

private def decodeOptWith {ρ : String → Type} :
    ∀ (opt : Bool) {b : BaseTy},
      (TsVal → SemTy ρ b.toRTy) → TsVal → SemTy ρ (optRTy opt b.toRTy)
  | false, _, f, v             => f v
  | true,  _, f, .inl x        => .inl (f x)
  | true,  _, _, .inr (.bool y) => .inr y
  | true,  _, _, _             => .inr false

mutual
  def encodeBaseVal {ρ : String → Type} :
      (b : BaseTy) → SemTy ρ b.toRTy → TsVal
    | .str, s => .str s
    | .big, n => .big n
    | .bool, b => .bool b
    | .strEnum ls, v => encodeStrEnum ls v
    | .list opt b, xs => .list (xs.map (encodeOptWith opt (encodeBaseVal b)))
    | .record fs, v => encodeFieldsVal fs v
    | .union _ vs, v => encodeVariantsVal vs v
    | .brand _ c, v => encodeBaseVal c v

  def encodeFieldsVal {ρ : String → Type} :
      (fs : List (String × Bool × BaseTy)) → SemTy ρ (fieldsToRTy fs) → TsVal
    | [], () => .unit
    | (_, opt, b) :: rest, (v, r) =>
        .pair (encodeOptWith opt (encodeBaseVal b) v) (encodeFieldsVal rest r)

  def encodeVariantsVal {ρ : String → Type} :
      (vs : List (String × List (String × Bool × BaseTy))) → SemTy ρ (variantsToRTy vs) → TsVal
    | [], () => .unit
    | [(_, fs)], v => encodeFieldsVal fs v
    | (_, fs) :: _ :: _, .inl v => .inl (encodeFieldsVal fs v)
    | (_, _) :: v₂ :: rest, .inr r => .inr (encodeVariantsVal (v₂ :: rest) r)
end

mutual
  def decodeBaseVal {ρ : String → Type} :
      (b : BaseTy) → TsVal → SemTy ρ b.toRTy
    | .str, .str s => s
    | .str, _ => ""
    | .big, .big n => n
    | .big, _ => (0 : Int)
    | .bool, .bool b => b
    | .bool, _ => false
    | .strEnum ls, v => decodeStrEnum ls v
    | .list opt b, .list xs => xs.map (decodeOptWith opt (decodeBaseVal b))
    | .list _ _, _ => []
    | .record fs, v => decodeFieldsVal fs v
    | .union _ vs, v => decodeVariantsVal vs v
    | .brand _ c, v => decodeBaseVal c v

  def decodeFieldsVal {ρ : String → Type} :
      (fs : List (String × Bool × BaseTy)) → TsVal → SemTy ρ (fieldsToRTy fs)
    | [], _ => ()
    | (_, opt, b) :: rest, .pair a r =>
        (decodeOptWith opt (decodeBaseVal b) a, decodeFieldsVal rest r)
    | (_, opt, b) :: rest, _ =>
        (decodeOptWith opt (decodeBaseVal b) .unit, decodeFieldsVal rest .unit)

  def decodeVariantsVal {ρ : String → Type} :
      (vs : List (String × List (String × Bool × BaseTy))) → TsVal → SemTy ρ (variantsToRTy vs)
    | [], _ => ()
    | [(_, fs)], v => decodeFieldsVal fs v
    | (_, fs) :: _ :: _, .inl v => .inl (decodeFieldsVal fs v)
    | (_, _) :: v₂ :: rest, .inr r => .inr (decodeVariantsVal (v₂ :: rest) r)
    | (_, fs) :: _ :: _, _ => .inl (decodeFieldsVal fs .unit)
end

def encodeDataVal {ρ : String → Type} (d : DataTy) (v : SemTy ρ d.toRTy) : TsVal :=
  encodeOptWith d.opt (encodeBaseVal d.base) v

def decodeDataVal {ρ : String → Type} (d : DataTy) (v : TsVal) : SemTy ρ d.toRTy :=
  decodeOptWith d.opt (decodeBaseVal d.base) v

private theorem decodeOptWith_encodeOptWith {ρ : String → Type}
    (opt : Bool) {b : BaseTy}
    (enc : SemTy ρ b.toRTy → TsVal)
    (dec : TsVal → SemTy ρ b.toRTy)
    (hInv : ∀ x, dec (enc x) = x) :
    ∀ v : SemTy ρ (optRTy opt b.toRTy),
      decodeOptWith opt dec (encodeOptWith opt enc v) = v := by
  cases opt with
  | false => intro v; exact hInv v
  | true =>
      intro v; cases v with
      | inl x => exact congrArg Sum.inl (hInv x)
      | inr _ => rfl

mutual
  private theorem decodeBaseVal_encodeBaseVal {ρ : String → Type} :
      ∀ (b : BaseTy) (v : SemTy ρ b.toRTy),
        decodeBaseVal (ρ := ρ) b (encodeBaseVal b v) = v
    | .str, _ => rfl
    | .big, _ => rfl
    | .bool, _ => rfl
    | .strEnum ls, v => decodeStrEnum_encodeStrEnum ls v
    | .list opt b, xs =>
        list_map_inv (encodeOptWith opt (encodeBaseVal b)) (decodeOptWith opt (decodeBaseVal b))
          (decodeOptWith_encodeOptWith opt (encodeBaseVal b) (decodeBaseVal b)
            (decodeBaseVal_encodeBaseVal b)) xs
    | .record fs, v => decodeFieldsVal_encodeFieldsVal fs v
    | .union _ vs, v => decodeVariantsVal_encodeVariantsVal vs v
    | .brand _ c, v => decodeBaseVal_encodeBaseVal c v

  private theorem decodeFieldsVal_encodeFieldsVal {ρ : String → Type} :
      ∀ (fs : List (String × Bool × BaseTy)) (v : SemTy ρ (fieldsToRTy fs)),
        decodeFieldsVal (ρ := ρ) fs (encodeFieldsVal fs v) = v
    | [], () => rfl
    | (_, opt, b) :: rest, (v, r) =>
        Prod.ext
          (decodeOptWith_encodeOptWith opt (encodeBaseVal b) (decodeBaseVal b)
            (decodeBaseVal_encodeBaseVal b) v)
          (decodeFieldsVal_encodeFieldsVal rest r)

  private theorem decodeVariantsVal_encodeVariantsVal {ρ : String → Type} :
      ∀ (vs : List (String × List (String × Bool × BaseTy))) (v : SemTy ρ (variantsToRTy vs)),
        decodeVariantsVal (ρ := ρ) vs (encodeVariantsVal vs v) = v
    | [], () => rfl
    | [(_, fs)], v => decodeFieldsVal_encodeFieldsVal fs v
    | (_, fs) :: _ :: _, .inl v => congrArg Sum.inl (decodeFieldsVal_encodeFieldsVal fs v)
    | (_, _) :: v₂ :: rest, .inr r => congrArg Sum.inr (decodeVariantsVal_encodeVariantsVal (v₂ :: rest) r)
end

theorem decodeDataVal_encodeDataVal {ρ : String → Type} (d : DataTy) (v : SemTy ρ d.toRTy) :
    decodeDataVal (ρ := ρ) d (encodeDataVal d v) = v :=
  decodeOptWith_encodeOptWith d.opt (encodeBaseVal d.base) (decodeBaseVal d.base)
    (decodeBaseVal_encodeBaseVal d.base) v

/-! ## 4. First-Order Erasure Facts (`noEffFirstOrder` ↔ `firstOrderBoxPred`) -/

private theorem strEnumToRTy_noEffFirstOrder (pubTag : Tag → Bool) :
    ∀ (ls : List String), (strEnumToRTy ls).noEffFirstOrder pubTag = true
  | [] => rfl
  | [_] => rfl
  | _ :: s₂ :: rest => by
      simp [strEnumToRTy, RTy.noEffFirstOrder, strEnumToRTy_noEffFirstOrder pubTag (s₂ :: rest)]

private theorem strEnumToRTy_firstOrderBoxPred (pubTag : Tag → Bool) :
    ∀ (ls : List String), (strEnumToRTy ls).firstOrderBoxPred pubTag = true
  | [] => rfl
  | [_] => rfl
  | _ :: s₂ :: rest => by
      have ih := strEnumToRTy_firstOrderBoxPred pubTag (s₂ :: rest)
      simp only [RTy.firstOrderBoxPred] at ih ⊢
      simp [strEnumToRTy, RTy.firstOrderPred, ih]

mutual
  theorem BaseTy.toRTy_noEffFirstOrder_eq_boxPred (pubTag : Tag → Bool) :
      ∀ (b : BaseTy), b.toRTy.noEffFirstOrder pubTag = b.toRTy.firstOrderBoxPred pubTag
    | .str => rfl
    | .big => rfl
    | .bool => rfl
    | .strEnum ls => by
        simp [BaseTy.toRTy, strEnumToRTy_noEffFirstOrder, strEnumToRTy_firstOrderBoxPred]
    | .list opt b => by
        have hb := BaseTy.toRTy_noEffFirstOrder_eq_boxPred pubTag b
        cases opt <;>
          simp [BaseTy.toRTy, optRTy, RTy.noEffFirstOrder, RTy.firstOrderBoxPred, RTy.firstOrderPred] at hb ⊢ <;>
          exact hb
    | .record fs => fieldsToRTy_noEffFirstOrder_eq_boxPred pubTag fs
    | .union _ vs => variantsToRTy_noEffFirstOrder_eq_boxPred pubTag vs
    | .brand t c => by
        simp [BaseTy.toRTy, RTy.noEffFirstOrder, RTy.firstOrderBoxPred, RTy.firstOrderPred,
          BaseTy.toRTy_noEffFirstOrder_eq_boxPred pubTag c]

  private theorem fieldsToRTy_noEffFirstOrder_eq_boxPred (pubTag : Tag → Bool) :
      ∀ (fs : List (String × Bool × BaseTy)),
        (fieldsToRTy fs).noEffFirstOrder pubTag = (fieldsToRTy fs).firstOrderBoxPred pubTag
    | [] => rfl
    | (_, opt, b) :: rest => by
        have hb := BaseTy.toRTy_noEffFirstOrder_eq_boxPred pubTag b
        have hr := fieldsToRTy_noEffFirstOrder_eq_boxPred pubTag rest
        cases opt <;>
          simp [fieldsToRTy, optRTy, RTy.noEffFirstOrder, RTy.firstOrderBoxPred,
            RTy.firstOrderPred] at hb hr ⊢ <;>
          simp [hb, hr]

  private theorem variantsToRTy_noEffFirstOrder_eq_boxPred (pubTag : Tag → Bool) :
      ∀ (vs : List (String × List (String × Bool × BaseTy))),
        (variantsToRTy vs).noEffFirstOrder pubTag = (variantsToRTy vs).firstOrderBoxPred pubTag
    | [] => rfl
    | [(_, fs)] => fieldsToRTy_noEffFirstOrder_eq_boxPred pubTag fs
    | (_, fs) :: v₂ :: rest => by
        have hf := fieldsToRTy_noEffFirstOrder_eq_boxPred pubTag fs
        have hr := variantsToRTy_noEffFirstOrder_eq_boxPred pubTag (v₂ :: rest)
        simp [variantsToRTy, RTy.noEffFirstOrder, RTy.firstOrderBoxPred, RTy.firstOrderPred] at hf hr ⊢
        simp [hf, hr]
end

theorem DataTy.toRTy_noEffFirstOrder_eq_boxPred (pubTag : Tag → Bool) (d : DataTy) :
    d.toRTy.noEffFirstOrder pubTag = d.toRTy.firstOrderBoxPred pubTag := by
  cases d with
  | mk opt b =>
    have hb := BaseTy.toRTy_noEffFirstOrder_eq_boxPred pubTag b
    cases opt <;>
      simp [DataTy.toRTy, optRTy, RTy.noEffFirstOrder, RTy.firstOrderBoxPred, RTy.firstOrderPred] at hb ⊢ <;>
      exact hb

mutual
  theorem BaseTy.toRTy_noEffFirstOrder_all :
      ∀ (b : BaseTy), b.toRTy.noEffFirstOrder (fun _ => true) = true
    | .str => rfl
    | .big => rfl
    | .bool => rfl
    | .strEnum ls => strEnumToRTy_noEffFirstOrder (fun _ => true) ls
    | .list opt b => by
        cases opt <;> simp [BaseTy.toRTy, optRTy, RTy.noEffFirstOrder, BaseTy.toRTy_noEffFirstOrder_all b]
    | .record fs => fieldsToRTy_noEffFirstOrder_all fs
    | .union _ vs => variantsToRTy_noEffFirstOrder_all vs
    | .brand _ c => by simp [BaseTy.toRTy, RTy.noEffFirstOrder, BaseTy.toRTy_noEffFirstOrder_all c]

  private theorem fieldsToRTy_noEffFirstOrder_all :
      ∀ (fs : List (String × Bool × BaseTy)), (fieldsToRTy fs).noEffFirstOrder (fun _ => true) = true
    | [] => rfl
    | (_, opt, b) :: rest => by
        cases opt <;>
          simp [fieldsToRTy, optRTy, RTy.noEffFirstOrder,
            BaseTy.toRTy_noEffFirstOrder_all b, fieldsToRTy_noEffFirstOrder_all rest]

  private theorem variantsToRTy_noEffFirstOrder_all :
      ∀ (vs : List (String × List (String × Bool × BaseTy))),
        (variantsToRTy vs).noEffFirstOrder (fun _ => true) = true
    | [] => rfl
    | [(_, fs)] => fieldsToRTy_noEffFirstOrder_all fs
    | (_, fs) :: v₂ :: rest => by
        simp [variantsToRTy, RTy.noEffFirstOrder,
          fieldsToRTy_noEffFirstOrder_all fs, variantsToRTy_noEffFirstOrder_all (v₂ :: rest)]
end

theorem DataTy.toRTy_noEffFirstOrder_all (d : DataTy) :
    d.toRTy.noEffFirstOrder (fun _ => true) = true := by
  cases d with
  | mk opt b =>
    cases opt <;> simp [DataTy.toRTy, optRTy, RTy.noEffFirstOrder, BaseTy.toRTy_noEffFirstOrder_all b]

/-! ## 5. Capabilities, Resources, `EffSlot`, & `EffFnDecl` -/

structure CapSpec where
  capName : String
  argTy   : DataTy
  resTy   : DataTy
  deriving DecidableEq

structure ResSpec where
  resName  : String
  argTy    : DataTy
  handleTy : DataTy
  deriving DecidableEq

/-- Sequential fail-fast effect traversal over a list, built purely from `ValEff.pure` and `ValEff.bind`. -/
def valEffForEach (dA dB : DataTy)
    (f : SemTy tsEffTypeEnv dA.toRTy → TsEff) :
    List (SemTy tsEffTypeEnv dA.toRTy) → TsEff
  | [] => ValEff.pure (.list [])
  | a :: rest =>
      ValEff.bind (f a) fun vb =>
        ValEff.bind (valEffForEach dA dB f rest) fun vr =>
          match vr with
          | .list ys => ValEff.pure (.list (vb :: ys))
          | _        => ValEff.pure (.list [vb])

theorem valEffForEach_usesOnly (allowedCaps allowedRes : List String)
    (dA dB : DataTy) (f : SemTy tsEffTypeEnv dA.toRTy → TsEff)
    (hf : ∀ a, UsesOnly (· ∈ allowedCaps) (· ∈ allowedRes) (f a)) :
    ∀ xs, UsesOnly (· ∈ allowedCaps) (· ∈ allowedRes) (valEffForEach dA dB f xs)
  | [] => .pure
  | a :: rest =>
      .bind (hf a) fun _ =>
        .bind (valEffForEach_usesOnly allowedCaps allowedRes dA dB f hf rest) fun vr => by
          cases vr <;> exact .pure

private theorem valEffForEach_congr (dA dB : DataTy)
    {f₁ f₂ : SemTy tsEffTypeEnv dA.toRTy → TsEff}
    (hf : ∀ a, f₁ a = f₂ a) :
    ∀ xs, valEffForEach dA dB f₁ xs = valEffForEach dA dB f₂ xs
  | [] => rfl
  | a :: rest => by
      simp only [valEffForEach, hf a, valEffForEach_congr dA dB hf rest]

theorem valEffForEach_valEffRel
    (isSecretTag : Tag → Prop) (extObs resObs : String → Prop)
    (dA dB : DataTy)
    {f₁ f₂ : SemTy tsEffTypeEnv dA.toRTy → TsEff}
    (hf : ∀ a₁ a₂,
      Rel (valEffVarRel (fun _ => Unit) (ValEffRel extObs resObs Eq))
        (NegBoxRelSet isSecretTag) dA.toRTy a₁ a₂ →
      ValEffRel extObs resObs Eq (f₁ a₁) (f₂ a₂)) :
    ∀ {xs₁ xs₂ : List (SemTy tsEffTypeEnv dA.toRTy)},
      ListRel (Rel (valEffVarRel (fun _ => Unit) (ValEffRel extObs resObs Eq))
        (NegBoxRelSet isSecretTag) dA.toRTy) xs₁ xs₂ →
      ValEffRel extObs resObs Eq (valEffForEach dA dB f₁ xs₁) (valEffForEach dA dB f₂ xs₂)
  | [], [], .nil => .pure rfl
  | _ :: _, _ :: _, .cons ha hrest =>
      .bind (hf _ _ ha) fun v₁ v₂ hv => by
        subst hv
        exact .bind (valEffForEach_valEffRel isSecretTag extObs resObs dA dB hf hrest) fun vr₁ vr₂ hvr => by
          subst hvr
          cases vr₁ <;> exact .pure rfl

inductive EffSlot where
  | pure    (d : DataTy)
  | fail
  | bind    (d : DataTy)
  | par
  | forEach (dA dB : DataTy)
  | cap     (s : CapSpec)
  | res     (s : ResSpec)
  deriving DecidableEq

@[reducible] def EffSlot.toRTy : EffSlot → RTy tsPrimSig
  | .pure d        => .arr d.toRTy (.tvar "Eff")
  | .fail          => .arr (.base .str) (.tvar "Eff")
  | .bind d        => .arr (.tvar "Eff") (.arr (.arr d.toRTy (.tvar "Eff")) (.tvar "Eff"))
  | .par           => .arr (.tvar "Eff") (.arr (.tvar "Eff") (.tvar "Eff"))
  | .forEach dA _  => .arr (.list dA.toRTy) (.arr (.arr dA.toRTy (.tvar "Eff")) (.tvar "Eff"))
  | .cap s         => .arr s.argTy.toRTy (.tvar "Eff")
  | .res s         => .arr s.argTy.toRTy (.arr (.arr s.handleTy.toRTy (.tvar "Eff")) (.tvar "Eff"))

/-- Computable denotation of an effect combinator/capability/resource slot into `TsEff`.
    `Eff.par` pairs branch outputs into `{ left, right }` (`fieldsToRTy` canonical pair). -/
def EffSlot.eval : (s : EffSlot) → SemTy tsEffTypeEnv s.toRTy
  | .pure d        => fun x => ValEff.pure (encodeDataVal d x)
  | .fail          => fun msg => ValEff.fail (.str msg)
  | .bind d        => fun m k => ValEff.bind m (fun v => k (decodeDataVal d v))
  | .par           => fun e₁ e₂ => ValEff.par e₁ e₂ (fun v₁ v₂ => .pair v₁ (.pair v₂ .unit))
  | .forEach dA dB => fun xs f => valEffForEach dA dB f xs
  | .cap s         => fun x => ValEff.perform s.capName (encodeDataVal s.argTy x)
  | .res s         => fun x use => ValEff.bracket s.resName (encodeDataVal s.argTy x)
                        (fun h => use (decodeDataVal s.handleTy h))

def EffSlot.allowedIn (allowedCaps allowedRes : List String) : EffSlot → Prop
  | .pure _      => True
  | .fail        => True
  | .bind _      => True
  | .par         => True
  | .forEach _ _ => True
  | .cap s       => s.capName ∈ allowedCaps
  | .res s       => s.resName ∈ allowedRes

def evalEffSlots : (slots : List EffSlot) → SemEnv tsEffTypeEnv (slots.map EffSlot.toRTy)
  | []        => ()
  | s :: rest => (s.eval, evalEffSlots rest)

/-- Verified algebraic effect function declaration inside module `m`:
    carries intrinsically-typed `body : Term ... (.tvar "Eff")`, static slot containment proof
    `hSlotsAllowed`, capability/resource metadata, and any pure `callObls` emitted inside `Eff.do`. -/
structure EffFnDecl (pol : BoundaryPolicy) (m : Mod) (impTys : List (RTy tsPrimSig)) where
  fnName        : String
  isBoundary    : Bool := false
  paramNames    : List String
  paramTys      : List DataTy
  paramRefs     : RefParams pol paramTys := RefParams.plain paramTys
  allowedCaps   : List String
  allowedRes    : List String
  retTy         : DataTy
  capSpecs      : List CapSpec
  resSpecs      : List ResSpec
  slots         : List EffSlot
  hSlotsAllowed : ∀ s ∈ slots, s.allowedIn allowedCaps allowedRes
  body          : Term tsPrimSig pol m (slots.map (·.toRTy) ++ paramTys.map DataTy.toRTy ++ impTys) (.tvar "Eff")
  callObls      : List (CallObl pol impTys) := []

/-- Computable evaluation of an `EffFnDecl` into a cold Universe-0 `TsEff` tree. -/
def EffFnDecl.evalEff {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl pol m impTys)
    (depEnv : SemEnv tsEffTypeEnv impTys)
    (args : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy)) : TsEff :=
  denote (ρ := tsEffTypeEnv) fn.body
    (appendEnv (appendEnv (evalEffSlots fn.slots) args) depEnv)

/-- Computable deterministic scripted runner for an `EffFnDecl`. -/
def EffFnDecl.runScripted {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl pol m impTys)
    (extH : String → TsVal → Except TsVal TsVal)
    (resH : String → TsVal → Except TsVal TsVal)
    (depEnv : SemEnv tsEffTypeEnv impTys)
    (args : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy)) :
    ValOutcome TsVal × List (ValEvent String String TsVal) :=
  runScriptedValEff extH resH (fn.evalEff depEnv args)

/-- Boolean observability test for capability `name`: true iff every slot & spec for `name`
    accepts only secret-free arguments (`firstOrderBoxPred isOwnedTag = true`). -/
def EffFnDecl.isObsCapBool (isOwnedTag : Tag → Bool)
    {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl pol m impTys) (name : String) : Bool :=
  fn.slots.all (fun
    | .cap s => if s.capName == name then s.argTy.toRTy.firstOrderBoxPred isOwnedTag else true
    | _ => true) &&
  fn.capSpecs.all (fun s =>
    if s.capName == name then s.argTy.toRTy.firstOrderBoxPred isOwnedTag else true)

/-- Boolean observability test for resource `r`: true iff every slot & spec for `r`
    accepts only secret-free acquisition arguments (`firstOrderBoxPred isOwnedTag = true`). -/
def EffFnDecl.isObsResBool (isOwnedTag : Tag → Bool)
    {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl pol m impTys) (r : String) : Bool :=
  fn.slots.all (fun
    | .res s => if s.resName == r then s.argTy.toRTy.firstOrderBoxPred isOwnedTag else true
    | _ => true) &&
  fn.resSpecs.all (fun s =>
    if s.resName == r then s.argTy.toRTy.firstOrderBoxPred isOwnedTag else true)

/-- True iff every `.pure d` slot in `fn.slots` carries a secret-free value type. -/
def EffFnDecl.allPurePublic (isOwnedTag : Tag → Bool)
    {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl pol m impTys) : Bool :=
  fn.slots.all fun
    | .pure d => d.toRTy.firstOrderBoxPred isOwnedTag
    | _ => true

/-! ## 6. Machine-Checked `[P]` Capability, Conservation, & Non-Interference Bridges -/

theorem relEnv_append {sig : PrimSig} {ρ₁ ρ₂ : String → Type}
    {Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop} {Rbox : BoxRel (sig := sig) ρ₁ ρ₂} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)}
      {e₁ : SemEnv ρ₁ Γ₁} {e₁' : SemEnv ρ₂ Γ₁}
      {e₂ : SemEnv ρ₁ Γ₂} {e₂' : SemEnv ρ₂ Γ₂},
      RelEnv Rvar Rbox e₁ e₁' →
      RelEnv Rvar Rbox e₂ e₂' →
      RelEnv Rvar Rbox (appendEnv e₁ e₂) (appendEnv e₁' e₂')
  | [], _, (), (), _, _, _, h₂ => h₂
  | _ :: _, _, (_, _), (_, _), _, _, ⟨ha, hr⟩, h₂ => ⟨ha, relEnv_append hr h₂⟩

private theorem evalEffSlots_valCapPreserves
    (allowedCaps allowedRes : List String) :
    ∀ (slots : List EffSlot),
      (∀ s ∈ slots, s.allowedIn allowedCaps allowedRes) →
      ValCapEnvPreserves (fun _ => Unit)
        (UsesOnly (· ∈ allowedCaps) (· ∈ allowedRes)) (evalEffSlots slots)
  | [], _ => trivial
  | s :: rest, hAll => by
      have hs : s.allowedIn allowedCaps allowedRes := hAll s (List.mem_cons_self ..)
      have hRest := evalEffSlots_valCapPreserves allowedCaps allowedRes rest
        (fun x hx => hAll x (List.mem_cons_of_mem s hx))
      refine ⟨?_, hRest⟩
      cases s with
      | pure d =>
          exact valCap_pure (fun _ => Unit) (· ∈ allowedCaps) (· ∈ allowedRes)
            (DataTy.toRTy_noEffFirstOrder_all d) (encodeDataVal d)
      | fail =>
          exact valCap_fail (sig := tsPrimSig) (fun _ => Unit) (· ∈ allowedCaps) (· ∈ allowedRes)
            (τArg := .base .str) rfl TsVal.str
      | bind d =>
          exact valCap_bind (fun _ => Unit) (· ∈ allowedCaps) (· ∈ allowedRes)
            (DataTy.toRTy_noEffFirstOrder_all d) (decodeDataVal d)
      | par =>
          exact valCap_parWith (sig := tsPrimSig) (fun _ => Unit) (· ∈ allowedCaps) (· ∈ allowedRes)
            (fun v₁ v₂ : TsVal => TsVal.pair v₁ (TsVal.pair v₂ TsVal.unit))
      | forEach dA dB =>
          intro xs₁ xs₂ hxs f₁ f₂ hf
          have hListNoEff : (RTy.list dA.toRTy).noEffFirstOrder (fun _ => true) = true := by
            simpa [RTy.noEffFirstOrder] using DataTy.toRTy_noEffFirstOrder_all dA
          have hxsEq : xs₁ = xs₂ :=
            valEff_rel_eq_of_noEff (fun _ => Unit) _ (fun _ _ inner => inner) (fun _ => true)
              (fun _ _ _ _ _ _ hi => hi) hListNoEff hxs
          subst hxsEq
          have hfPoint : ∀ a, f₁ a = f₂ a ∧ UsesOnly (· ∈ allowedCaps) (· ∈ allowedRes) (f₁ a) := by
            intro a
            have hRefl := valEff_rel_refl_of_noEff (fun _ => Unit)
              (fun x y => x = y ∧ UsesOnly (· ∈ allowedCaps) (· ∈ allowedRes) x)
              (fun _ _ inner => inner) (fun _ _ _ _ hv => hv)
              (DataTy.toRTy_noEffFirstOrder_all dA) a
            exact (valEffVarRel_eff (fun _ => Unit) _ _ _).mp (hf a a hRefl)
          exact (valEffVarRel_eff (fun _ => Unit) _ _ _).mpr
            ⟨valEffForEach_congr dA dB (fun a => (hfPoint a).1) xs₁,
             valEffForEach_usesOnly allowedCaps allowedRes dA dB f₁ (fun a => (hfPoint a).2) xs₁⟩
      | cap spec =>
          exact valCap_perform (fun _ => Unit) (· ∈ allowedCaps) (· ∈ allowedRes)
            spec.capName hs (DataTy.toRTy_noEffFirstOrder_all spec.argTy) (encodeDataVal spec.argTy)
      | res spec =>
          exact valCap_bracket (fun _ => Unit) (· ∈ allowedCaps) (· ∈ allowedRes)
            spec.resName hs
            (DataTy.toRTy_noEffFirstOrder_all spec.argTy)
            (DataTy.toRTy_noEffFirstOrder_all spec.handleTy)
            (encodeDataVal spec.argTy) (decodeDataVal spec.handleTy)

private theorem paramArgs_valCapPreserves (P : TsEff → Prop) :
    ∀ (ps : List DataTy) (args : SemEnv tsEffTypeEnv (ps.map DataTy.toRTy)),
      ValCapEnvPreserves (fun _ => Unit) P args
  | [], () => trivial
  | p :: ps, (v, rest) =>
      ⟨valEff_rel_refl_of_noEff (fun _ => Unit) (fun a b => a = b ∧ P a)
          (fun _ _ inner => inner) (fun _ _ _ _ hv => hv)
          (DataTy.toRTy_noEffFirstOrder_all p) v,
       paramArgs_valCapPreserves P ps rest⟩

/-- **Static Capability Containment (`[P]`)**: any `EffFnDecl` evaluated under a
    capability-preserving dependency environment produces a `ValEff` tree satisfying
    `UsesOnly (· ∈ fn.allowedCaps) (· ∈ fn.allowedRes)` without AST inspection. -/
theorem effFn_usesOnly {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl pol m impTys)
    (depEnv : SemEnv tsEffTypeEnv impTys)
    (hDep : ValCapEnvPreserves (fun _ => Unit)
      (UsesOnly (· ∈ fn.allowedCaps) (· ∈ fn.allowedRes)) depEnv)
    (args : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy)) :
    UsesOnly (· ∈ fn.allowedCaps) (· ∈ fn.allowedRes) (fn.evalEff depEnv args) :=
  valEff_parametric_capability_preservation (fun _ => Unit)
    (UsesOnly (· ∈ fn.allowedCaps) (· ∈ fn.allowedRes))
    fn.body
    (appendEnv (appendEnv (evalEffSlots fn.slots) args) depEnv)
    (relEnv_append
      (relEnv_append
        (evalEffSlots_valCapPreserves fn.allowedCaps fn.allowedRes fn.slots fn.hSlotsAllowed)
        (paramArgs_valCapPreserves _ fn.paramTys args))
      hDep)

/-- **All-in-One Effect Execution Soundness (`[P]`)**: every `ValExec` execution of `fn.evalEff`
    is guaranteed `(r, handle)`-balanced (`ValBalanced`), prefix-safe (`ValPrefixSafe`), and
    contained within `(fn.allowedCaps, fn.allowedRes)`. -/
theorem effFn_exec_sound {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl pol m impTys)
    (depEnv : SemEnv tsEffTypeEnv impTys)
    (hDep : ValCapEnvPreserves (fun _ => Unit)
      (UsesOnly (· ∈ fn.allowedCaps) (· ∈ fn.allowedRes)) depEnv)
    (args : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy))
    {out : ValOutcome TsVal} {tr : List (ValEvent String String TsVal)}
    (hExec : ValExec (fn.evalEff depEnv args) out tr) :
    ValBalanced tr ∧ ValPrefixSafe tr ∧
    (∀ name arg resp, ValEvent.ext name arg resp ∈ tr → name ∈ fn.allowedCaps) ∧
    (∀ r h, ValEvent.acquire r h ∈ tr → r ∈ fn.allowedRes) ∧
    (∀ r h, ValEvent.release r h ∈ tr → r ∈ fn.allowedRes) :=
  let hCons := valEff_resource_conservation hExec
  let hCont := valEff_usesOnly_exec (effFn_usesOnly fn depEnv hDep args) hExec
  ⟨hCons.1, hCons.2, hCont.1, hCont.2.1, hCont.2.2⟩

/-- **Computable Scripted Runner Soundness (`[P]`)**: `fn.runScripted` satisfies `ValExec`,
    `ValBalanced`, `ValPrefixSafe`, and exact `(allowedCaps, allowedRes)` containment. -/
theorem effFn_runScripted_exec {pol : BoundaryPolicy} {m : Mod} {impTys : List (RTy tsPrimSig)}
    (fn : EffFnDecl pol m impTys)
    (extH : String → TsVal → Except TsVal TsVal)
    (resH : String → TsVal → Except TsVal TsVal)
    (depEnv : SemEnv tsEffTypeEnv impTys)
    (hDep : ValCapEnvPreserves (fun _ => Unit)
      (UsesOnly (· ∈ fn.allowedCaps) (· ∈ fn.allowedRes)) depEnv)
    (args : SemEnv tsEffTypeEnv (fn.paramTys.map DataTy.toRTy)) :
    let res := fn.runScripted extH resH depEnv args
    ValExec (fn.evalEff depEnv args) res.1 res.2 ∧
    ValBalanced res.2 ∧ ValPrefixSafe res.2 ∧
    (∀ name arg resp, ValEvent.ext name arg resp ∈ res.2 → name ∈ fn.allowedCaps) ∧
    (∀ r h, ValEvent.acquire r h ∈ res.2 → r ∈ fn.allowedRes) ∧
    (∀ r h, ValEvent.release r h ∈ res.2 → r ∈ fn.allowedRes) := by
  have hExec := runScriptedValEff_exec extH resH (fn.evalEff depEnv args)
  exact ⟨hExec, effFn_exec_sound fn depEnv hDep args hExec⟩

/-- Slot-environment relational preservation under `NegBoxRelSet isSecretTag`:
    every slot in `fn.slots` preserves `ValEffRel extObs resObs Eq` whenever all `.pure` slots
    are public and every secret-taking capability/resource slot is excluded from `extObs`/`resObs`. -/
theorem evalEffSlots_valEffRel
    (isSecretTag : Tag → Prop)
    (isOwnedTag : Tag → Bool)
    (hPub : ∀ tag, isOwnedTag tag = true → ¬ isSecretTag tag)
    (extObs resObs : String → Prop) :
    ∀ (slots : List EffSlot),
      (∀ d, EffSlot.pure d ∈ slots → d.toRTy.firstOrderBoxPred isOwnedTag = true) →
      (∀ s, EffSlot.cap s ∈ slots → s.argTy.toRTy.firstOrderBoxPred isOwnedTag = false → ¬ extObs s.capName) →
      (∀ s, EffSlot.res s ∈ slots → s.argTy.toRTy.firstOrderBoxPred isOwnedTag = false → ¬ resObs s.resName) →
      RelEnv (valEffVarRel (fun _ => Unit) (ValEffRel extObs resObs Eq))
        (NegBoxRelSet isSecretTag) (evalEffSlots slots) (evalEffSlots slots)
  | [], _, _, _ => trivial
  | s :: rest, hPure, hCap, hRes => by
      have hRest := evalEffSlots_valEffRel isSecretTag isOwnedTag hPub extObs resObs rest
        (fun d hd => hPure d (List.mem_cons_of_mem s hd))
        (fun c hc => hCap c (List.mem_cons_of_mem s hc))
        (fun r hr => hRes r (List.mem_cons_of_mem s hr))
      refine ⟨?_, hRest⟩
      cases s with
      | pure d =>
          have hNoSec : d.toRTy.noEffFirstOrder isOwnedTag = true := by
            rw [DataTy.toRTy_noEffFirstOrder_eq_boxPred]
            exact hPure d (List.mem_cons_self ..)
          exact valEffRel_pure (fun _ => Unit) isSecretTag extObs resObs Eq (fun _ => rfl)
            isOwnedTag hPub hNoSec (encodeDataVal d)
      | fail =>
          exact valEffRel_fail (sig := tsPrimSig) (fun _ => Unit) isSecretTag extObs resObs Eq (fun _ => rfl)
            isOwnedTag hPub (τArg := .base .str) rfl TsVal.str
      | bind d =>
          exact valEffRel_bind_eq (fun _ => Unit) isSecretTag extObs resObs
            (DataTy.toRTy_noEffFirstOrder_all d) (decodeDataVal d)
      | par =>
          exact valEffRel_parWith_eq (sig := tsPrimSig) (fun _ => Unit) isSecretTag extObs resObs
            (fun v₁ v₂ : TsVal => TsVal.pair v₁ (TsVal.pair v₂ TsVal.unit))
      | forEach dA dB =>
          intro xs₁ xs₂ hxs f₁ f₂ hf
          exact (valEffVarRel_eff (fun _ => Unit) _ _ _).mpr
            (valEffForEach_valEffRel isSecretTag extObs resObs dA dB
              (fun a₁ a₂ ha => (valEffVarRel_eff (fun _ => Unit) _ _ _).mp (hf a₁ a₂ ha)) hxs)
      | cap spec =>
          cases hBox : spec.argTy.toRTy.firstOrderBoxPred isOwnedTag with
          | true =>
              have hNoSec : spec.argTy.toRTy.noEffFirstOrder isOwnedTag = true := by
                rw [DataTy.toRTy_noEffFirstOrder_eq_boxPred]; exact hBox
              exact valEffRel_perform_obs (fun _ => Unit) isSecretTag extObs resObs Eq (fun _ => rfl)
                spec.capName isOwnedTag hPub hNoSec (encodeDataVal spec.argTy)
          | false =>
              have hNotObs : ¬ extObs spec.capName := hCap spec (List.mem_cons_self ..) hBox
              exact valEffRel_perform_secret (fun _ => Unit) isSecretTag extObs resObs Eq (fun _ => rfl)
                spec.capName hNotObs spec.argTy.toRTy (encodeDataVal spec.argTy)
      | res spec =>
          cases hBox : spec.argTy.toRTy.firstOrderBoxPred isOwnedTag with
          | true =>
              have hNoSec : spec.argTy.toRTy.noEffFirstOrder isOwnedTag = true := by
                rw [DataTy.toRTy_noEffFirstOrder_eq_boxPred]; exact hBox
              exact valEffRel_bracket_obs (fun _ => Unit) isSecretTag extObs resObs Eq
                spec.resName isOwnedTag hPub hNoSec
                (DataTy.toRTy_noEffFirstOrder_all spec.handleTy)
                (encodeDataVal spec.argTy) (decodeDataVal spec.handleTy)
          | false =>
              have hNotObs : ¬ resObs spec.resName := hRes spec (List.mem_cons_self ..) hBox
              exact valEffRel_bracket_secret (fun _ => Unit) isSecretTag extObs resObs Eq
                spec.resName hNotObs spec.argTy.toRTy
                (DataTy.toRTy_noEffFirstOrder_all spec.handleTy)
                (encodeDataVal spec.argTy) (decodeDataVal spec.handleTy)

end SoundTs
