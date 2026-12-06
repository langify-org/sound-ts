import Residual.Kernel.Boundary

/-!
  SoundTs/Model/Prim.lean
  ==================
  Minimal `Residual.PrimSig` instantiation for SoundTS v0.1:
  - `str`:  UTF-16 well-formed JS strings (`String`; lone surrogates rejected at JS boundary)
  - `big`:  arbitrary-precision JS `bigint` (`Int`) with total `+`, `-`, `*`, unary `-`, and
            comparisons (`/` `%` `**` excluded; V8 BigInt memory limit in `[P]` with OOM)
  - `unit`: `Unit` (for empty records and 0-arg functions)

  Built-in `RTy.int` is unused so all integer values share a single exact `bigint` domain.
-/

namespace SoundTs

open Residual

inductive TsBase where
  | str
  | big
  | unit
  deriving DecidableEq, Repr

inductive TsLit : TsBase → Type where
  | str  (s : String) : TsLit .str
  | big  (n : Int)    : TsLit .big
  | unit              : TsLit .unit

inductive TsOp1 : TsBase → TsBase → Type where
  | bigNeg : TsOp1 .big .big

inductive TsOp2 : TsBase → TsBase → TsBase → Type where
  | bigAdd    : TsOp2 .big .big .big
  | bigSub    : TsOp2 .big .big .big
  | bigMul    : TsOp2 .big .big .big
  | strConcat : TsOp2 .str .str .str

inductive TsPred2 : TsBase → TsBase → Type where
  | strEq         : TsPred2 .str .str
  | strStartsWith : TsPred2 .str .str
  | bigEq         : TsPred2 .big .big
  | bigLt         : TsPred2 .big .big
  | bigLe         : TsPred2 .big .big

@[reducible] def TsBase.sem : TsBase → Type
  | .str  => String
  | .big  => Int
  | .unit => Unit

def tsPrimSig : PrimSig where
  Base      := TsBase
  Lit       := TsLit
  Op1       := TsOp1
  Op2       := TsOp2
  Pred1     := fun _ => Empty
  Pred2     := TsPred2
  Sem       := TsBase.sem
  evalLit   := fun {b} c =>
    match b, c with
    | .str,  .str s => s
    | .big,  .big n => n
    | .unit, .unit  => ()
  evalOp1   := fun op x =>
    match op with
    | .bigNeg => -x
  evalOp2   := fun op x y =>
    match op with
    | .bigAdd    => x + y
    | .bigSub    => x - y
    | .bigMul    => x * y
    | .strConcat => x ++ y
  evalPred1 := fun op => Empty.elim op
  evalPred2 := fun op x y =>
    match op with
    | .strEq         => decide (x = y)
    | .strStartsWith => x.startsWith y
    | .bigEq         => decide (x = y)
    | .bigLt         => decide (x < y)
    | .bigLe         => decide (x ≤ y)

def TsLit.pretty : ∀ {b : TsBase}, TsLit b → String
  | .str,  .str s => s!"\"{s}\""
  | .big,  .big n => s!"{n}n"
  | .unit, .unit  => "undefined"

def TsOp1.pretty : ∀ {a b : TsBase}, TsOp1 a b → String
  | _, _, .bigNeg => "-"

def TsOp2.pretty : ∀ {a b c : TsBase}, TsOp2 a b c → String
  | _, _, _, .bigAdd    => "+"
  | _, _, _, .bigSub    => "-"
  | _, _, _, .bigMul    => "*"
  | _, _, _, .strConcat => "+"

def TsPred2.pretty : ∀ {a b : TsBase}, TsPred2 a b → String
  | _, _, .strEq         => "==="
  | _, _, .strStartsWith => "startsWith"
  | _, _, .bigEq         => "==="
  | _, _, .bigLt         => "<"
  | _, _, .bigLe         => "<="

end SoundTs
