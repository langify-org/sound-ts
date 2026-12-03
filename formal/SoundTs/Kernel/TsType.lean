import SoundTs.Interval
import SoundTs.Kernel.MiniTsSpec
import SoundTs.Kernel.RawAst

/-!
# SoundTs.Kernel.TsType

Single unified semantic type representation (`MiniTy`) decoded once from TypeScript's mechanically
dumped `typeTable : Array RawTsType`. Replaces 19-bit `TM_*` bitmasks, `CoreType`, and duplicate
cross-module type expansion with ONE clean, cycle-safe algebraic type over which:
- Axiom 2 recursive disjoint-shape compatibility (`MiniTy.shapeCompat`),
- strict boolean / operator / parametricity / observability / deep-mutability / unsafe-any checks,
- `IntRange` bounds, `Sealed` brand provenance, callable return types, own properties, tuple lengths,
- and Phase 2/3 `FiniteDomain` witness construction (`Checker.lean`)
all operate directly.
-/

namespace SoundTs.Kernel

abbrev TypeTable := Array RawTsType

inductive MiniTy where
  | never
  | prim          (kind : String) -- "number" | "string" | "boolean" | "bigint" | "undefined" | "null" | "void"
  | numLit        (raw : String) (val : Option Int)
  | strLit        (val : String)
  | boolLit       (val : Bool)
  | intRange      (brands : List String) (lo hi : Int)
  | sealed        (brands : List String) (inner : MiniTy)
  | array         (isReadonly : Bool) (elem : MiniTy)
  | tuple         (isReadonly : Bool) (isFixed : Bool) (elems : List MiniTy)
  | record        (fields : List (String × MiniTy × Bool)) -- (name, ty, isMutable)
  | fn            (sigs : List (List MiniTy × MiniTy))
  | effect        (tArgs : List MiniTy)
  | decoder       (tArgs : List MiniTy)
  | intRangeBrand (bounds : Option (Int × Int)) (tArgs : List MiniTy)
  | brandObj      (symName : String) (tArgs : List MiniTy)
  | tparam        (base : Option MiniTy)
  | union         (members : List MiniTy)
  | inter         (members : List MiniTy)
  | cycle         -- back-edge of a cyclic TS type (neutral for deep flags, non-observable, non-finite)
  | depthCutoff   -- fail-closed depth cutoff: counts as unsafeAny, typeParam, deepMut, and nonObs!
  | unsafeOther   (tArgs : List MiniTy) -- any / unknown / symbol / object / defaultLib class
  deriving Repr

instance : Inhabited MiniTy := ⟨.unsafeOther []⟩

/-! ### 1. Decode `TypeTable` Entry → Single `MiniTy` (Cycle-Safe, Fail-Closed) -/

private def isRuntimeBrandProp (p : RawTsProp) : Bool :=
  p.fromRuntime && (p.name.startsWith "__@" || p.name == "__soundts_nominal")

private def isRuntimeOpaqueName (symName : String) : Bool :=
  symName == "Effect" || symName == "Decoder" || symName == "IntRangeBrand" ||
  symName == "SealedBrand" || symName == "OpaqueBrand"

private def isPhantomBrandType (tt : TypeTable) (id : Nat) : Bool :=
  match tt.getD id .other with
  | .record "runtime" "SealedNominalMarker" _ _ => true
  | .record _ symName _ props =>
      !isRuntimeOpaqueName symName && !props.isEmpty && props.all isRuntimeBrandProp
  | _ => false

private def parseSafeInt53Text (raw : String) : Option Int :=
  match (raw.replace "_" "").toInt? with
  | some n => if SoundTs.isSafeInt53Bool n then some n else none
  | none   => none

private def readNumLitId (tt : TypeTable) (id : Nat) : Option Int :=
  match tt.getD id .other with
  | .numLit t => parseSafeInt53Text t
  | _         => none

private def extractBrandMeta (tt : TypeTable) (id : Nat) : List String × Option (Int × Int) :=
  match tt.getD id .other with
  | .record _ _ _ props =>
      props.foldl (fun (bs, rb) p =>
        if !isRuntimeBrandProp p then (bs, rb)
        else if (p.name.splitOn "SEALED_BRAND").length > 1 then
          let more := match tt.getD p.tyId .other with
            | .record _ _ _ bProps => bProps.map (·.name)
            | _ => []
          (bs ++ more, rb)
        else if (p.name.splitOn "RANGE_META").length > 1 then
          let newRb := match tt.getD p.tyId .other with
            | .tuple _ _ [loId, hiId] =>
                match readNumLitId tt loId, readNumLitId tt hiId with
                | some lo, some hi => some (lo, hi)
                | _, _ => none
            | _ => none
          (bs, rb.orElse fun _ => newRb)
        else (bs, rb)) ([], none)
  | _ => ([], none)

private def decodeMiniTyAux (tt : TypeTable) : Nat → List Nat → Nat → MiniTy
  | 0, _, _ => .depthCutoff -- fail-closed depth cutoff!
  | fuel + 1, seen, id =>
      if seen.any (· == id) then .cycle
      else
        let seen' := id :: seen
        let go := decodeMiniTyAux tt fuel seen'
        match tt.getD id .other with
        | .prim "never"     => .never
        | .prim "number"    => .prim "number"
        | .prim "string"    => .prim "string"
        | .prim "boolean"   => .prim "boolean"
        | .prim "bigint"    => .prim "bigint"
        | .prim "undefined" => .prim "undefined"
        | .prim "null"      => .prim "null"
        | .prim "void"      => .prim "void"
        | .prim _           => .unsafeOther []
        | .numLit t         => .numLit t (parseSafeInt53Text t)
        | .strLit s         => .strLit s
        | .boolLit b        => .boolLit b
        | .tparam baseOpt   => .tparam (baseOpt.map go)
        | .union ms         => .union (ms.map go)
        | .inter ms         =>
            let (brands, rangeOpt) := ms.foldl (fun (bs, rb) m =>
              let (b1, r1) := extractBrandMeta tt m
              (bs ++ b1, rb.orElse fun _ => r1)) ([], none)
            let realIds := ms.filter fun m => !isPhantomBrandType tt m
            let active := if realIds.isEmpty then ms else realIds
            let decoded := active.map go
            let inner := match decoded with | [single] => single | _ => .inter decoded
            match rangeOpt with
            | some (lo, hi) => .intRange brands.eraseDups lo hi
            | none =>
                if !brands.isEmpty then .sealed brands.eraseDups inner
                else inner
        | .tuple isRo isFixed elems => .tuple isRo isFixed (elems.map go)
        | .array isRo elemId        => .array isRo (go elemId)
        | .fn sigs => .fn (sigs.map fun (ps, r) => (ps.map go, go r))
        | .record origin symName tArgs props =>
            let dtArgs := tArgs.map go
            if origin == "runtime" && symName == "Effect" then .effect dtArgs
            else if origin == "runtime" && symName == "Decoder" then .decoder dtArgs
            else if origin == "runtime" && symName == "IntRangeBrand" then
              let bnds := match tArgs with
                | [_, loId, hiId] =>
                    match readNumLitId tt loId, readNumLitId tt hiId with
                    | some lo, some hi => some (lo, hi)
                    | _, _ => none
                | _ => none
              .intRangeBrand bnds dtArgs
            else if origin == "runtime" && (symName == "SealedBrand" || symName == "OpaqueBrand") then
              .brandObj symName dtArgs
            else if origin == "defaultLib" then .unsafeOther dtArgs
            else
              let fields := props.filterMap fun p =>
                if isRuntimeBrandProp p || p.fromDefaultLib then none
                else some (p.name, go p.tyId, p.isMutable)
              .record fields
        | .other => .unsafeOther []

def decodeMiniTy (tt : TypeTable) (id : Nat) : MiniTy :=
  decodeMiniTyAux tt 10 [] id

/-! ### 2. Structural Queries on `MiniTy` (ZERO 19-Bit Bitmasks!) -/

partial def MiniTy.hasUnsafeAny : MiniTy → Bool
  | .depthCutoff | .unsafeOther _ => true
  | .sealed _ i | .array _ i => i.hasUnsafeAny
  | .tparam (some b) => b.hasUnsafeAny
  | .tuple _ _ es | .union es | .inter es | .effect es | .decoder es
  | .intRangeBrand _ es | .brandObj _ es => es.any MiniTy.hasUnsafeAny
  | .record fs => fs.any fun (_, t, _) => t.hasUnsafeAny
  | .fn sigs => sigs.any fun (ps, r) => r.hasUnsafeAny || ps.any MiniTy.hasUnsafeAny
  | _ => false

partial def MiniTy.hasTypeParam : MiniTy → Bool
  | .depthCutoff | .tparam _ => true
  | .sealed _ i | .array _ i => i.hasTypeParam
  | .tuple _ _ es | .union es | .inter es | .effect es | .decoder es
  | .intRangeBrand _ es | .brandObj _ es | .unsafeOther es => es.any MiniTy.hasTypeParam
  | .record fs => fs.any fun (_, t, _) => t.hasTypeParam
  | .fn sigs => sigs.any fun (ps, r) => r.hasTypeParam || ps.any MiniTy.hasTypeParam
  | _ => false

partial def MiniTy.hasDeepMut : MiniTy → Bool
  | .depthCutoff | .array false _ | .tuple false _ _ => true
  | .array true i | .sealed _ i => i.hasDeepMut
  | .tparam (some b) => b.hasDeepMut
  | .tuple true _ es | .union es | .inter es | .effect es | .decoder es
  | .intRangeBrand _ es | .brandObj _ es | .unsafeOther es => es.any MiniTy.hasDeepMut
  | .record fs => fs.any fun (_, t, isMut) => isMut || t.hasDeepMut
  | .fn sigs => sigs.any fun (ps, r) => r.hasDeepMut || ps.any MiniTy.hasDeepMut
  | _ => false

partial def MiniTy.hasNonObs : MiniTy → Bool
  | .fn _ | .effect _ | .decoder _ | .intRangeBrand _ _ | .brandObj _ _ | .depthCutoff | .unsafeOther _ | .cycle => true
  | .sealed _ i | .array _ i => i.hasNonObs
  | .tparam (some b) => b.hasNonObs
  | .tuple _ _ es | .union es | .inter es => es.any MiniTy.hasNonObs
  | .record fs => fs.any fun (_, t, _) => t.hasNonObs
  | _ => false

/-- Check whether every non-`never` top-level branch satisfies `pred` (and at least one branch exists). -/
private partial def MiniTy.allBranches (pred : MiniTy → Bool) : MiniTy → Bool
  | .never => true
  | .sealed _ i => i.allBranches pred
  | .union ms | .inter ms => ms.all (MiniTy.allBranches pred)
  | t => pred t

private partial def MiniTy.isNeverLike : MiniTy → Bool
  | .never | .cycle => true
  | .sealed _ i => i.isNeverLike
  | .union ms | .inter ms => ms.all MiniTy.isNeverLike
  | _ => false

private partial def MiniTy.anyBranch (pred : MiniTy → Bool) : MiniTy → Bool
  | .sealed _ i => i.anyBranch pred
  | .union ms | .inter ms => ms.any (MiniTy.anyBranch pred)
  | t => pred t

def MiniTy.onlyWhere (pred : MiniTy → Bool) (t : MiniTy) : Bool :=
  !t.isNeverLike && t.allBranches pred

def MiniTy.isNumLeaf : MiniTy → Bool
  | .prim "number" | .numLit _ _ | .intRange _ _ _ => true | _ => false
def MiniTy.isStrLeaf : MiniTy → Bool
  | .prim "string" | .strLit _ => true | _ => false
def MiniTy.isBoolLeaf : MiniTy → Bool
  | .prim "boolean" | .boolLit _ => true | _ => false
def MiniTy.isBigIntLeaf : MiniTy → Bool
  | .prim "bigint" => true | _ => false
def MiniTy.isNullishLeaf : MiniTy → Bool
  | .prim "undefined" | .prim "null" | .prim "void" => true | _ => false
def MiniTy.isPrimEqLeaf (t : MiniTy) : Bool :=
  t.isNumLeaf || t.isStrLeaf || t.isBoolLeaf || t.isBigIntLeaf || t.isNullishLeaf
def MiniTy.isArrLeaf : MiniTy → Bool
  | .array _ _ | .tuple _ _ _ => true | _ => false
def MiniTy.isRoTupLeaf : MiniTy → Bool
  | .tuple true true _ => true | _ => false
def MiniTy.isRecLeaf : MiniTy → Bool
  | .record _ => true | _ => false

def MiniTy.isOnlyNum      (t : MiniTy) : Bool := t.onlyWhere MiniTy.isNumLeaf
def MiniTy.isOnlyStr      (t : MiniTy) : Bool := t.onlyWhere MiniTy.isStrLeaf
def MiniTy.isOnlyBool     (t : MiniTy) : Bool := t.onlyWhere MiniTy.isBoolLeaf
def MiniTy.isOnlyBigInt   (t : MiniTy) : Bool := t.onlyWhere MiniTy.isBigIntLeaf
def MiniTy.isOnlyNullish  (t : MiniTy) : Bool := t.onlyWhere MiniTy.isNullishLeaf
def MiniTy.isOnlyPrimEqOrNever (t : MiniTy) : Bool := t.allBranches MiniTy.isPrimEqLeaf
def MiniTy.isOnlyArr      (t : MiniTy) : Bool := t.onlyWhere MiniTy.isArrLeaf
def MiniTy.isOnlyRoTup    (t : MiniTy) : Bool := t.onlyWhere MiniTy.isRoTupLeaf
def MiniTy.hasArr         (t : MiniTy) : Bool := t.anyBranch MiniTy.isArrLeaf
def MiniTy.hasStr         (t : MiniTy) : Bool := t.anyBranch MiniTy.isStrLeaf
def MiniTy.hasEffect      (t : MiniTy) : Bool := t.anyBranch fun | .effect _ => true | _ => false

partial def MiniTy.retTys : MiniTy → List MiniTy
  | .fn sigs => sigs.map (·.2)
  | .sealed _ i => i.retTys
  | .inter ms => ms.flatMap MiniTy.retTys
  | _ => []

def MiniTy.retTy? (t : MiniTy) : Option MiniTy :=
  match t.retTys with
  | [] => none
  | [r] => some r
  | rs => some (.union rs)

partial def MiniTy.tupleLen? : MiniTy → Option Nat
  | .tuple true true es => some es.length
  | .sealed _ i => i.tupleLen?
  | .inter ms => ms.findSome? MiniTy.tupleLen?
  | _ => none

partial def MiniTy.rangeBounds? : MiniTy → Option (Int × Int)
  | .intRange _ lo hi => some (lo, hi)
  | .sealed _ i => i.rangeBounds?
  | .inter ms => ms.findSome? MiniTy.rangeBounds?
  | _ => none

partial def MiniTy.brandBounds? : MiniTy → Option (Int × Int)
  | .intRangeBrand b _ => b
  | .sealed _ i => i.brandBounds?
  | .inter ms => ms.findSome? MiniTy.brandBounds?
  | _ => none

private partial def MiniTy.ownPropsRaw : MiniTy → List String
  | .tparam (some b) => b.ownPropsRaw
  | .sealed _ i => i.ownPropsRaw
  | .inter ms => (ms.flatMap MiniTy.ownPropsRaw).eraseDups
  | .union [] => []
  | .union (m :: ms) =>
      ms.foldl (fun acc nxt => let np := nxt.ownPropsRaw; acc.filter fun k => np.any (· == k)) m.ownPropsRaw
  | .brandObj "SealedBrand" _ => ["name", "predicate", "trySeal"]
  | .brandObj "OpaqueBrand" _ => ["name"]
  | .intRangeBrand _ _        => ["name", "min", "max", "trySeal"]
  | .record fs => fs.map (·.1)
  | _ => []

def MiniTy.ownProps (t : MiniTy) : List String :=
  let nonRecOnly :=
    t.anyBranch (fun x => x.isArrLeaf || x.isPrimEqLeaf || match x with | .fn _ => true | _ => false) &&
    !t.anyBranch MiniTy.isRecLeaf
  if nonRecOnly then [] else t.ownPropsRaw

/-! ### 3. Axiom 2: Recursive Disjoint-Shape Compatibility Directly on `MiniTy` -/

private def MiniTy.shapeTag : MiniTy → String
  | .prim "number" | .numLit _ _ | .intRange _ _ _ => "num"
  | .prim "string" | .strLit _ => "str"
  | .prim "boolean" | .boolLit _ => "bool"
  | .prim "bigint" => "bigint"
  | .prim "undefined" | .prim "null" | .prim "void" => "nullish"
  | .array _ _ | .tuple _ _ _ => "arr"
  | .record _ => "rec"
  | .fn _ => "fn"
  | .effect _ => "effect"
  | .decoder _ | .intRangeBrand _ _ => "decoder"
  | .brandObj _ _ => "brand"
  | _ => "other"

private partial def MiniTy.collectRecordFields : MiniTy → List (String × MiniTy)
  | .record fs => fs.map fun (k, t, _) => (k, t)
  | .sealed _ i => i.collectRecordFields
  | .inter ms => ms.flatMap MiniTy.collectRecordFields
  | _ => []

partial def MiniTy.shapeCompat (act tgt : MiniTy) : Bool :=
  match act, tgt with
  | .never, _ | .cycle, _ | _, .cycle => true
  | .sealed _ ai, _ => ai.shapeCompat tgt
  | _, .sealed _ ti => act.shapeCompat ti
  | _, .tparam (some b) => act.shapeCompat b
  | _, .tparam none => true
  | .tparam (some b), _ => b.shapeCompat tgt
  | .tparam none, _ => true
  | _, .depthCutoff | _, .unsafeOther _ => true
  | .union ams, _ => ams.all (·.shapeCompat tgt)
  | _, .union tms => tms.any (act.shapeCompat ·)
  | _, .inter tms => tms.all (act.shapeCompat ·)
  | .inter ams, .record tfs =>
      let afs := act.collectRecordFields
      if afs.isEmpty then ams.any (·.shapeCompat tgt)
      else tfs.all fun (k, tty, _) =>
        match afs.find? (·.1 == k) with
        | some (_, aty) => aty.shapeCompat tty
        | none => false
  | .inter ams, _ => ams.any (·.shapeCompat tgt)
  | .fn aSigs, .fn tSigs =>
      match aSigs.head?, tSigs.head? with
      | some (aPs, aRet), some (tPs, tRet) =>
          aRet.shapeCompat tRet && (aPs.zip tPs).all fun (ap, tp) => tp.shapeCompat ap
      | _, _ => true
  | .array _ aEl, .array _ tEl => aEl.shapeCompat tEl
  | .tuple _ _ aEls, .array _ tEl => aEls.all (·.shapeCompat tEl)
  | .tuple _ _ aEls, .tuple _ _ tEls => (aEls.zip tEls).all fun (a, t) => a.shapeCompat t
  | .record afs, .record tfs =>
      tfs.all fun (k, tty, _) =>
        match afs.find? (·.1 == k) with
        | some (_, aty, _) => aty.shapeCompat tty
        | none => false
  | a, t => a.shapeTag == t.shapeTag

def tsShapeCompat (tt : TypeTable) (actId tgtId : Nat) : Bool :=
  actId == tgtId || (decodeMiniTy tt actId).shapeCompat (decodeMiniTy tt tgtId)

end SoundTs.Kernel
