import Lean.Data.Json
import SoundTs.Model.Cert
import SoundTs.Verify.Discharge
import SoundTs.Verify.Witness

/-!
  SoundTs/Cli/Pbt.lean
  =====================
  Untrusted Layer 3 contract proposer & Concrete/Abstract PBT runner over `VerifiedProject`.
  Imports ONLY `SoundTs.Model.Cert`, `SoundTs.Verify.Discharge`, `SoundTs.Verify.Witness`, and
  `Lean.Data.Json` (NEVER `SoundTs.Frontend.*` or `SoundTs.Ts.*`; NEVER imported by `Model` or `Verify`):

  1. Pure deterministic SplitMix64 PRNG (zero `IO` randomness, reproducible across runs).
  2. Constant & boundary scraper over `Residual.Term` and `Residual.PathFrame`.
  3. Typed `DataTy` boundary + seeded random generators and `SemEnv` counterexample pretty-printer.
  4. Per-obligation pipeline:
     - Trusted `Verify.Discharge.dischargeTool` first (`[P]` exact discharge or refutation).
     - Concrete PBT + trusted `Verify.Witness.checkProjectWitness` (`REFUTED` or `VACUOUS`).
     - Abstract Mode (Assume–Guarantee callee mutation within `callee.ens`) + trusted
       `Verify.Witness.checkScopedWitness` (`ABSTRACT_FAIL` catching undocumented impl dependencies).
     - Otherwise `TESTED` (`Stratum.testing` `[T]`).
  5. Graded evidence propagation over `ModuleDAG` using `Residual.Stratum.join` (never laundering
     `[T]` into `[P]`).
-/

namespace SoundTs

open Residual

/-! ## 1. Verdicts, Graded Results & Deterministic SplitMix64 PRNG -/

inductive OblVerdict where
  | proved
  | tested
  | vacuous
  | abstractFail
  | refuted
  deriving DecidableEq, Repr

def OblVerdict.pretty : OblVerdict → String
  | .proved       => "PROVED"
  | .tested       => "TESTED"
  | .vacuous      => "VACUOUS"
  | .abstractFail => "ABSTRACT_FAIL"
  | .refuted      => "REFUTED"

def OblVerdict.rank : OblVerdict → Nat
  | .proved       => 0
  | .tested       => 1
  | .vacuous      => 2
  | .abstractFail => 3
  | .refuted      => 4

def OblVerdict.join (a b : OblVerdict) : OblVerdict :=
  if a.rank ≤ b.rank then b else a

def stratumLabel : Stratum → String
  | .platform => "[P]"
  | .spec     => "[S]"
  | .testing  => "[T]"
  | .external => "[E]"

structure OblCheckResult where
  kind           : ContractOblKind
  fnName         : String
  verdict        : OblVerdict
  stratum        : Stratum
  trials         : Nat
  valid          : Nat
  counterexample : Option String := none
  abstractDetail : Option String := none
  deriving Repr

structure ModPbtResult where
  modIdx      : Nat
  grade       : OblVerdict
  stratum     : Stratum
  obligations : List OblCheckResult
  deriving Repr

structure Rng where
  state : UInt64
  deriving Repr

def Rng.next (r : Rng) : UInt64 × Rng :=
  let s := r.state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  let z := z ^^^ (z >>> 31)
  (z, { state := s })

def Rng.nextNat (r : Rng) (bound : Nat) : Nat × Rng :=
  if bound == 0 then (0, r)
  else
    let (v, r') := r.next
    (v.toNat % bound, r')

def Rng.nextBool (r : Rng) : Bool × Rng :=
  let (v, r') := r.next
  ((v &&& 1) == 1, r')

def Rng.nextIntRange (r : Rng) (lo hi : Int) : Int × Rng :=
  if hi ≤ lo then (lo, r)
  else
    let span := (hi - lo + 1).toNat
    let (k, r') := r.nextNat span
    (lo + Int.ofNat k, r')

private def seedOf (modName fnName : String) (oblIdx : Nat) : Rng :=
  let h1 := modName.foldl (fun acc c => acc * 1099511628211 ^^^ UInt64.ofNat c.toNat) 14695981039346656037
  let h2 := fnName.foldl (fun acc c => acc * 1099511628211 ^^^ UInt64.ofNat c.toNat) h1
  { state := h2 ^^^ (UInt64.ofNat (oblIdx + 1) * 0x9e3779b97f4a7c15) }

/-! ## 2. Constant & Boundary Scraper over `Residual.Term` and `PathFrame` -/

structure ScrapedPools where
  bigs : List Int := []
  strs : List String := []
  deriving Repr

def ScrapedPools.append (a b : ScrapedPools) : ScrapedPools :=
  { bigs := a.bigs ++ b.bigs, strs := a.strs ++ b.strs }

private def dedupList {α : Type} [BEq α] : List α → List α
  | []      => []
  | x :: xs =>
      let rest := dedupList xs
      if rest.contains x then rest else x :: rest

private def dedupKeepFirst {α : Type} [BEq α] (xs : List α) : List α :=
  (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).reverse

def scrapeTerm {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ τ}, Term tsPrimSig pol m Γ τ → ScrapedPools
  | _, _, .litInt n                       => { bigs := [n] }
  | _, _, .litBool _                      => {}
  | _, _, .lit (.str s)                   => { strs := [s] }
  | _, _, .lit (.big n)                   => { bigs := [n] }
  | _, _, .lit .unit                      => {}
  | _, _, .prim1 .bigNeg (.lit (.big n))  => { bigs := [-n, n] }
  | _, _, .prim1 _ e                      => scrapeTerm e
  | _, _, .prim2 _ e₁ e₂                  => (scrapeTerm e₁).append (scrapeTerm e₂)
  | _, _, .pred1 op _                     => Empty.elim op
  | _, _, .pred2 _ e₁ e₂                  => (scrapeTerm e₁).append (scrapeTerm e₂)
  | _, _, .addInt e₁ e₂                   => (scrapeTerm e₁).append (scrapeTerm e₂)
  | _, _, .eqInt e₁ e₂                    => (scrapeTerm e₁).append (scrapeTerm e₂)
  | _, _, .ltInt e₁ e₂                    => (scrapeTerm e₁).append (scrapeTerm e₂)
  | _, _, .var _                          => {}
  | _, _, .pair e₁ e₂                     => (scrapeTerm e₁).append (scrapeTerm e₂)
  | _, _, .fst e                          => scrapeTerm e
  | _, _, .snd e                          => scrapeTerm e
  | _, _, .inl e                          => scrapeTerm e
  | _, _, .inr e                          => scrapeTerm e
  | _, _, .caseSum e l r                  => ((scrapeTerm e).append (scrapeTerm l)).append (scrapeTerm r)
  | _, _, .nil                            => {}
  | _, _, .cons h t                       => (scrapeTerm h).append (scrapeTerm t)
  | _, _, .foldr f z xs                   => ((scrapeTerm f).append (scrapeTerm z)).append (scrapeTerm xs)
  | _, _, .lam body                       => scrapeTerm body
  | _, _, .app f a                        => (scrapeTerm f).append (scrapeTerm a)
  | _, _, .ite c t f                      => ((scrapeTerm c).append (scrapeTerm t)).append (scrapeTerm f)
  | _, _, .wrap _ _ e                     => scrapeTerm e
  | _, _, .trySeal _ _ p e                => (scrapeTerm p).append (scrapeTerm e)
  | _, _, .unwrap _ _ e                   => scrapeTerm e

def scrapePath {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ Δ}, PathFrame tsPrimSig pol m Γ Δ → ScrapedPools
  | _, _, .nil                  => {}
  | _, _, .assumeTrue c rest    => (scrapeTerm c).append (scrapePath rest)
  | _, _, .assumeFalse c rest   => (scrapeTerm c).append (scrapePath rest)
  | _, _, .bindLet rhs rest     => (scrapeTerm rhs).append (scrapePath rest)
  | _, _, .assumeInl scrut rest => (scrapeTerm scrut).append (scrapePath rest)
  | _, _, .assumeInr scrut rest => (scrapeTerm scrut).append (scrapePath rest)

private structure GenPools where
  bigs : Array Int
  strs : Array String

private def buildGenPools (scraped : ScrapedPools) : GenPools :=
  let expandedBigs := scraped.bigs.flatMap fun k => [k - 1, k, k + 1]
  let bigList := dedupKeepFirst ([0, 1, -1, 2, -2, 10, -10] ++ expandedBigs)
  let strList := dedupKeepFirst (["", "a", "x"] ++ scraped.strs ++ scraped.strs.map (· ++ "!"))
  { bigs := bigList.toArray, strs := strList.toArray }

/-! ## 3. Typed `SemEnv` Pretty-Printer, Value Equality & Sample Pool Extractor -/

mutual
  def prettyBaseVal : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → String
    | .str,       (s : String) => s!"\"{s}\""
    | .big,       (n : Int)    => s!"{n}n"
    | .bool,      (b : Bool)   => if b then "true" else "false"
    | .brand _ c, v            => prettyBaseVal c v
    | .record fs, v            =>
        if fs.isEmpty then "{}"
        else "{ " ++ String.intercalate ", " (prettyFieldsVal fs v) ++ " }"

  def prettyFieldsVal : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → List String
    | [], _ => []
    | (k, opt, b) :: rest, (v, r) =>
        s!"{k}: {prettyOptBaseVal opt b v}" :: prettyFieldsVal rest r

  def prettyOptBaseVal : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → String
    | false, b, v      => prettyBaseVal b v
    | true,  b, .inl x => prettyBaseVal b x
    | true,  _, .inr _ => "undefined"
end

def prettyDataVal (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) : String :=
  prettyOptBaseVal d.opt d.base v

def prettyParamEnv : (names : List String) → (tys : List DataTy) →
    SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → String
  | _, [], _ => "()"
  | ns, tys, env => String.intercalate ", " (go ns tys env 0)
where
  go : List String → (tys : List DataTy) →
      SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → Nat → List String
    | _,       [],      (),       _   => []
    | n :: ns, t :: ts, (v, env), idx => s!"{n} = {prettyDataVal t v}" :: go ns ts env (idx + 1)
    | [],      t :: ts, (v, env), idx => s!"arg{idx} = {prettyDataVal t v}" :: go [] ts env (idx + 1)

mutual
  private def baseValEq : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → SemTy (fun _ => Unit) b.toRTy → Bool
    | .str,       (a : String), (b : String) => a == b
    | .big,       (a : Int),    (b : Int)    => a == b
    | .bool,      (a : Bool),   (b : Bool)   => a == b
    | .brand _ c, a,            b            => baseValEq c a b
    | .record fs, a,            b            => fieldsValEq fs a b

  private def fieldsValEq : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → SemTy (fun _ => Unit) (fieldsToRTy fs) → Bool
    | [], (), () => true
    | (_, opt, b) :: rest, (v₁, r₁), (v₂, r₂) =>
        optBaseValEq opt b v₁ v₂ && fieldsValEq rest r₁ r₂

  private def optBaseValEq : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → SemTy (fun _ => Unit) (optRTy opt b.toRTy) → Bool
    | false, b, a,      c      => baseValEq b a c
    | true,  b, .inl a, .inl c => baseValEq b a c
    | true,  _, .inr _, .inr _ => true
    | true,  _, _,      _      => false
end

private def dataValEq (d : DataTy) (a b : SemTy (fun _ => Unit) d.toRTy) : Bool :=
  optBaseValEq d.opt d.base a b

mutual
  private def extractBasePools : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → ScrapedPools
    | .str,       s => { strs := [s] }
    | .big,       n => { bigs := [n] }
    | .bool,      _ => {}
    | .brand _ c, v => extractBasePools c v
    | .record fs, v => extractFieldsPools fs v

  private def extractFieldsPools : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → ScrapedPools
    | [], () => {}
    | (_, opt, b) :: rest, (v, r) =>
        (extractOptPools opt b v).append (extractFieldsPools rest r)

  private def extractOptPools : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → ScrapedPools
    | false, b, v      => extractBasePools b v
    | true,  b, .inl x => extractBasePools b x
    | true,  _, .inr _ => {}
end

private def extractParamPools : (tys : List DataTy) →
    SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → ScrapedPools
  | [],      ()       => {}
  | t :: ts, (v, env) => (extractOptPools t.opt t.base v).append (extractParamPools ts env)

/-! ## 4. Typed Value Generators (Boundary + Seeded Random) -/

private def cartesianCap {α β γ : Type} (cap : Nat) (f : α → β → γ) (xs : List α) (ys : List β) : List γ :=
  let rec goX (rem : Nat) : List α → List γ
    | []      => []
    | x :: xt =>
        if rem == 0 then []
        else
          let row := (ys.take rem).map (f x)
          row ++ goX (rem - row.length) xt
  goX cap xs

mutual
  private def boundaryBaseVals (pools : GenPools) (cap : Nat) :
      (b : BaseTy) → List (SemTy (fun _ => Unit) b.toRTy)
    | .str       => pools.strs.toList.take cap
    | .big       => pools.bigs.toList.take cap
    | .bool      => [false, true].take cap
    | .brand _ c => boundaryBaseVals pools cap c
    | .record fs => boundaryFieldsVals pools cap fs

  private def boundaryFieldsVals (pools : GenPools) (cap : Nat) :
      (fs : List (String × Bool × BaseTy)) → List (SemTy (fun _ => Unit) (fieldsToRTy fs))
    | [] => [()]
    | (_, opt, b) :: rest =>
        let fieldCap := if rest.isEmpty then cap else min 4 cap
        let vs := boundaryOptVals pools fieldCap opt b
        let rs := boundaryFieldsVals pools cap rest
        cartesianCap cap Prod.mk vs rs

  private def boundaryOptVals (pools : GenPools) (cap : Nat) :
      (opt : Bool) → (b : BaseTy) → List (SemTy (fun _ => Unit) (optRTy opt b.toRTy))
    | false, b => boundaryBaseVals pools cap b
    | true,  b => (.inr false :: (boundaryBaseVals pools cap b).map .inl).take cap
end

private def boundaryDataVals (pools : GenPools) (cap : Nat) (d : DataTy) :
    List (SemTy (fun _ => Unit) d.toRTy) :=
  boundaryOptVals pools cap d.opt d.base

private def boundaryParamEnvs (pools : GenPools) (maxCombos : Nat) :
    (tys : List DataTy) → List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy))
  | [] => [()]
  | [t] => (boundaryDataVals pools (min 16 maxCombos) t).map fun v => (v, ())
  | t :: ts =>
      let perParam := if ts.length == 1 then 8 else if ts.length == 2 then 4 else 3
      let vs := boundaryDataVals pools perParam t
      let rs := boundaryParamEnvs pools maxCombos ts
      cartesianCap maxCombos Prod.mk vs rs

private def randAsciiStr (r : Rng) : String × Rng :=
  let alphabet : Array Char := #['a', 'b', 'c', 'x', 'y', 'z', '0', '1', '_']
  let (len, r1) := r.nextNat 6
  let rec go (k : Nat) (acc : List Char) (rng : Rng) : List Char × Rng :=
    match k with
    | 0 => (acc.reverse, rng)
    | n + 1 =>
        let (idx, rng') := rng.nextNat alphabet.size
        let ch := alphabet.getD idx 'a'
        go n (ch :: acc) rng'
  let (cs, r2) := go len [] r1
  (String.ofList cs, r2)

mutual
  private def genRandBaseVal (pools : GenPools) :
      (b : BaseTy) → Rng → SemTy (fun _ => Unit) b.toRTy × Rng
    | .str, r =>
        let (bucket, r1) := r.nextNat 10
        if bucket < 7 && !pools.strs.isEmpty then
          let (idx, r2) := r1.nextNat pools.strs.size
          (pools.strs.getD idx "", r2)
        else
          randAsciiStr r1
    | .big, r =>
        let (bucket, r1) := r.nextNat 20
        if bucket < 10 && !pools.bigs.isEmpty then
          let (idx, r2) := r1.nextNat pools.bigs.size
          let base := pools.bigs.getD idx 0
          if bucket < 7 then (base, r2)
          else
            let (delta, r3) := r2.nextIntRange (-2) 2
            (base + delta, r3)
        else if bucket < 17 then
          r1.nextIntRange (-20) 20
        else
          r1.nextIntRange (-1000) 1000
    | .bool, r => r.nextBool
    | .brand _ c, r => genRandBaseVal pools c r
    | .record fs, r => genRandFieldsVal pools fs r

  private def genRandFieldsVal (pools : GenPools) :
      (fs : List (String × Bool × BaseTy)) → Rng →
      SemTy (fun _ => Unit) (fieldsToRTy fs) × Rng
    | [], r => ((), r)
    | (_, opt, b) :: rest, r =>
        let (v, r1) := genRandOptVal pools opt b r
        let (rs, r2) := genRandFieldsVal pools rest r1
        ((v, rs), r2)

  private def genRandOptVal (pools : GenPools) :
      (opt : Bool) → (b : BaseTy) → Rng → SemTy (fun _ => Unit) (optRTy opt b.toRTy) × Rng
    | false, b, r => genRandBaseVal pools b r
    | true,  b, r =>
        let (pick, r1) := r.nextNat 4
        if pick == 0 then (.inr false, r1)
        else
          let (v, r2) := genRandBaseVal pools b r1
          (.inl v, r2)
end

private def genRandParamEnv (pools : GenPools) :
    (tys : List DataTy) → Rng → SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) × Rng
  | [],      r => ((), r)
  | t :: ts, r =>
      let (v, r1) := genRandOptVal pools t.opt t.base r
      let (env, r2) := genRandParamEnv pools ts r1
      ((v, env), r2)

private def genRandParamEnvs (pools : GenPools) (tys : List DataTy) (count : Nat) (r : Rng) :
    List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy)) :=
  let rec go (k : Nat) (rng : Rng) (acc : List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy))) :
      List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy)) :=
    match k with
    | 0 => acc.reverse
    | n + 1 =>
        let (env, rng') := genRandParamEnv pools tys rng
        go n rng' (env :: acc)
  go count r []

/-! ## 5. Abstract Mode Callee Mutation (`mutDepEnv` + `Verify.Witness.checkScopedWitness`) -/

private def buildMutatedDepEnv (p : VerifiedProject) (i targetDep : Fin p.numMods)
    (mutExpVal : SemTy (fun _ => Unit) (exportsToRTy (p.dag.impl targetDep).surface.exports)) :
    Option (SemEnv (fun _ => Unit) (p.dag.impl i).impTys) :=
  buildSemEnv (ρ := fun _ => Unit) (p.dag.impl i).impTys
    ((p.dag.deps i).map fun j =>
      if j = targetDep then
        some ⟨exportsToRTy (p.dag.impl targetDep).surface.exports, mutExpVal⟩
      else
        some ⟨exportsToRTy (p.dag.impl j).surface.exports, p.eval j⟩)

private def replaceExportFn (targetName : String) (targetSig : FnSig)
    (replacement : SemTy (fun _ => Unit) targetSig.toRTy → SemTy (fun _ => Unit) targetSig.toRTy) :
    (es : List (String × ExportSig)) →
    SemTy (fun _ => Unit) (exportsToRTy es) →
    SemTy (fun _ => Unit) (exportsToRTy es)
  | [], v => v
  | (k, .fn sig) :: rest, (v, r) =>
      if k == targetName then
        if h : sig = targetSig then
          (h ▸ replacement (h.symm ▸ v), r)
        else
          (v, replaceExportFn targetName targetSig replacement rest r)
      else
        (v, replaceExportFn targetName targetSig replacement rest r)
  | (_, .val _) :: rest, (v, r) =>
      (v, replaceExportFn targetName targetSig replacement rest r)

private def wrapContractedFn {pol : BoundaryPolicy} {m : Mod} {depImpTys : List (RTy tsPrimSig)}
    {sig : FnSig} (ec : ExportContract pol m depImpTys sig)
    (calleeDepEnv : SemEnv (fun _ => Unit) depImpTys)
    (origFn : SemTy (fun _ => Unit) sig.toRTy)
    (proposeAlts : SemEnv (fun _ => Unit) (sig.params.map DataTy.toRTy) →
      SemTy (fun _ => Unit) sig.ret.toRTy → List (SemTy (fun _ => Unit) sig.ret.toRTy)) :
    SemTy (fun _ => Unit) sig.toRTy :=
  sig.toRTy_eq_arrs.symm ▸
    curryEnv fun args =>
      let res := evalAppEnv (sig.toRTy_eq_arrs ▸ origFn) args
      if denote (ρ := fun _ => Unit) ec.req (appendEnv args calleeDepEnv) then
        match (proposeAlts args res).find? fun alt =>
            denote (ρ := fun _ => Unit) ec.ens (alt, appendEnv args calleeDepEnv) with
        | some alt => alt
        | none     => res
      else
        res

private def buildAbstractPools (samplePools oblPools : ScrapedPools) : GenPools :=
  let sampleBigAlts := samplePools.bigs.flatMap fun v => [v + 1, v - 1, v]
  let oblBigAlts := oblPools.bigs.flatMap fun k => [k + 1, k - 1, k]
  let bigList := dedupKeepFirst
    (sampleBigAlts ++ oblBigAlts ++ [0, 1, -1, 2, -2, 100, -100, 1000000, -1000000])
  let strList := dedupKeepFirst
    (samplePools.strs.map (· ++ "!") ++ samplePools.strs ++ oblPools.strs ++ ["", "a", "__mutated__"])
  { bigs := bigList.toArray, strs := strList.toArray }

mutual
  private def perturbBaseVal (pools : GenPools) :
      (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → List (SemTy (fun _ => Unit) b.toRTy)
    | .str,       (s : String) =>
        (dedupKeepFirst (α := String) ([s ++ "!", "", "a", "__mutated__"] ++ pools.strs.toList.take 6) : List String)
    | .big,       (n : Int)    =>
        (dedupKeepFirst (α := Int) [n + 1, n - 1, n + 2, n - 2, n + 10, n - 10, n + 1000, n - 1000, -n, 0] : List Int)
    | .bool,      (b : Bool)   => ([!b] : List Bool)
    | .brand _ c, v            => perturbBaseVal pools c v
    | .record fs, v            => perturbFieldsVal pools fs v

  private def perturbFieldsVal (pools : GenPools) :
      (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → List (SemTy (fun _ => Unit) (fieldsToRTy fs))
    | [], () => []
    | (_, opt, b) :: rest, (v, r) =>
        let headAlts := (perturbOptVal pools opt b v).take 4 |>.map fun v' => (v', r)
        let tailAlts := (perturbFieldsVal pools rest r).take 4 |>.map fun r' => (v, r')
        headAlts ++ tailAlts

  private def perturbOptVal (pools : GenPools) :
      (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → List (SemTy (fun _ => Unit) (optRTy opt b.toRTy))
    | false, b, v      => perturbBaseVal pools b v
    | true,  b, .inl x => .inr false :: (perturbBaseVal pools b x).map .inl
    | true,  b, .inr _ => (boundaryBaseVals pools 6 b).map .inl
end

private def perturbDataVal (pools : GenPools) (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) :
    List (SemTy (fun _ => Unit) d.toRTy) :=
  perturbOptVal pools d.opt d.base v

private def runAbstractCheckForCallee (p : VerifiedProject) (i depIdx : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (oblPools : ScrapedPools)
    (validSamples : List (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)))
    (calleeName : String) (calleeSig : FnSig)
    (calleeEc : ExportContract p.pol (p.dag.impl depIdx).surface.modName (p.dag.impl depIdx).impTys calleeSig) :
    Option (String × String) :=
  let depCm := p.dag.impl depIdx
  let depModName := depCm.surface.modName
  let depEnv := p.evalDepEnv depIdx
  let calleePools := (scrapeTerm calleeEc.req).append (scrapeTerm calleeEc.ens)
  let baseOblPools := oblPools.append calleePools
  -- Phase 1: Exact constant overrides per sample (yields exact mutated return value in report)
  let phase1 := validSamples.findSome? fun γ =>
    let sPools := buildAbstractPools (extractParamPools mobl.paramTys γ) baseOblPools
    let cands := boundaryDataVals sPools 24 calleeSig.ret
    cands.findSome? fun c =>
      let mutExpVal := replaceExportFn calleeName calleeSig
        (fun origFn => wrapContractedFn calleeEc depEnv origFn (fun _ _ => [c]))
        depCm.surface.exports (p.eval depIdx)
      match buildMutatedDepEnv p i depIdx mutExpVal with
      | none => none
      | some mutDepEnv =>
          if checkScopedWitness p i mobl mutDepEnv γ then
            let cex := prettyParamEnv mobl.paramNames mobl.paramTys γ
            let detail :=
              s!"callee '{depModName}.{calleeName}' returned {prettyDataVal calleeSig.ret c} (allowed by its ensures) which violated caller obligation"
            some (cex, detail)
          else none
  match phase1 with
  | some hit => some hit
  | none =>
      -- Phase 2: Relative perturbations (res ± δ, negated, arg-relative)
      let pPools := buildGenPools baseOblPools
      let pickIndices : List Nat := [0, 1, 2, 3]
      pickIndices.findSome? fun pickIdx =>
        let mutExpVal := replaceExportFn calleeName calleeSig
          (fun origFn => wrapContractedFn calleeEc depEnv origFn fun args res =>
            let argPools := buildAbstractPools (extractParamPools calleeSig.params args) baseOblPools
            let rawAlts := (perturbDataVal pPools calleeSig.ret res) ++
              (boundaryDataVals argPools 8 calleeSig.ret)
            let diffAlts := rawAlts.filter (fun alt => !dataValEq calleeSig.ret alt res)
            let validAlts := diffAlts.filter (fun alt =>
              denote (ρ := fun _ => Unit) calleeEc.ens (alt, appendEnv args depEnv))
            match validAlts[pickIdx]? with
            | some chosen => [chosen]
            | none        => [])
          depCm.surface.exports (p.eval depIdx)
        match buildMutatedDepEnv p i depIdx mutExpVal with
        | none => none
        | some mutDepEnv =>
            validSamples.findSome? fun γ =>
              if checkScopedWitness p i mobl mutDepEnv γ then
                let cex := prettyParamEnv mobl.paramNames mobl.paramTys γ
                let detail :=
                  s!"callee '{depModName}.{calleeName}' returned a contract-valid alternative value (allowed by its ensures) which violated caller obligation"
                some (cex, detail)
              else none

private def runAbstractMode (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (oblPools : ScrapedPools)
    (validSamples : List (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))) :
    Option (String × String) :=
  let deps : List (Fin p.numMods) := p.dag.deps i
  -- Prioritize the direct calleeDepIdx? if recorded, then scan all remaining upstream deps
  let orderedDeps : List (Fin p.numMods) :=
    match mobl.calleeDepIdx? with
    | some (targetIdx, _) =>
        let matching := deps.filter (fun (j : Fin p.numMods) => j.val == targetIdx)
        let rest := deps.filter (fun (j : Fin p.numMods) => j.val != targetIdx)
        matching ++ rest
    | none => deps
  orderedDeps.findSome? fun (depIdx : Fin p.numMods) =>
    let depContracts : List (String × Σ sig : FnSig,
        ExportContract p.pol (p.dag.impl depIdx).surface.modName (p.dag.impl depIdx).impTys sig) :=
      (p.dag.impl depIdx).contracts.exportContracts
    let nonTrivContracts : List (String × Σ sig : FnSig,
        ExportContract p.pol (p.dag.impl depIdx).surface.modName (p.dag.impl depIdx).impTys sig) :=
      depContracts.filter fun entry => !entry.2.2.ens.isLitTrue
    let orderedContracts : List (String × Σ sig : FnSig,
        ExportContract p.pol (p.dag.impl depIdx).surface.modName (p.dag.impl depIdx).impTys sig) :=
      match mobl.calleeDepIdx? with
      | some (targetIdx, targetName) =>
          if depIdx.val == targetIdx then
            nonTrivContracts.filter (fun entry => entry.1 == targetName) ++
              nonTrivContracts.filter (fun entry => entry.1 != targetName)
          else nonTrivContracts
      | none => nonTrivContracts
    orderedContracts.findSome? fun entry =>
      runAbstractCheckForCallee p i depIdx mobl oblPools validSamples entry.1 entry.2.1 entry.2.2

/-! ## 6. Per-Obligation Pipeline & DAG Graded Evidence Propagation -/

private def evalOblPath (p : VerifiedProject) (i : Fin p.numMods)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (depEnv : SemEnv (fun _ => Unit) (p.dag.impl i).impTys)
    (γ : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)) :
    Option (SemEnv (fun _ => Unit) mobl.obl.gateΓ) :=
  evalPath (ρ := fun _ => Unit) mobl.obl.path (appendEnv (mobl.hParamΓ.symm ▸ γ) depEnv)

def checkModObl (p : VerifiedProject) (i : Fin p.numMods) (oblIdx : Nat)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (maxRandTrials : Nat := 256) (minValid : Nat := 16) : OblCheckResult :=
  let depEnv := p.evalDepEnv i
  let fobl := mobl.toFixedEnvObl depEnv
  -- Step 1: Trusted exact `[P]` discharger first (`Verify.Discharge.dischargeTool`)
  match (dischargeTool p).run fobl with
  | .exact [] =>
      { kind := mobl.kind, fnName := mobl.fnName, verdict := .proved, stratum := .platform,
        trials := 0, valid := 0 }
  | .refuted =>
      let cex :=
        match mobl.paramTys with
        | [] => "()"
        | _  =>
            let oblPools := (scrapePath mobl.obl.path).append (scrapeTerm mobl.obl.check)
            let genPools := buildGenPools oblPools
            match (boundaryParamEnvs genPools 32 mobl.paramTys).find? (checkProjectWitness p i mobl) with
            | some γ => prettyParamEnv mobl.paramNames mobl.paramTys γ
            | none   => "<default witness>"
      { kind := mobl.kind, fnName := mobl.fnName, verdict := .refuted, stratum := .platform,
        trials := 1, valid := 1, counterexample := some cex }
  | _ =>
      -- Step 2: Concrete PBT (boundary combinations first + deterministic SplitMix64 random samples)
      let oblPools := (scrapePath mobl.obl.path).append (scrapeTerm mobl.obl.check)
      let genPools := buildGenPools oblPools
      let boundaryCands := boundaryParamEnvs genPools 64 mobl.paramTys
      let rng := seedOf (p.dag.impl i).surface.modName mobl.fnName oblIdx
      let randCands := genRandParamEnvs genPools mobl.paramTys maxRandTrials rng
      let allCands := boundaryCands ++ randCands
      let rec runConcrete (trials valid : Nat)
          (validRev : List (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy))) :
          List (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)) →
          Except (Nat × Nat × String) (Nat × Nat × List (SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy)))
        | [] => .ok (trials, valid, validRev.reverse)
        | γ :: rest =>
            let trials' := trials + 1
            match evalOblPath p i mobl depEnv γ with
            | none => runConcrete trials' valid validRev rest
            | some _ =>
                let valid' := valid + 1
                if checkProjectWitness p i mobl γ then
                  .error (trials', valid', prettyParamEnv mobl.paramNames mobl.paramTys γ)
                else
                  let validRev' := if validRev.length < 32 then γ :: validRev else validRev
                  runConcrete trials' valid' validRev' rest
      match runConcrete 0 0 [] allCands with
      | .error (trials, valid, cex) =>
          { kind := mobl.kind, fnName := mobl.fnName, verdict := .refuted, stratum := .testing,
            trials := trials, valid := valid, counterexample := some cex }
      | .ok (trials, valid, validSamples) =>
          if valid < minValid then
            { kind := mobl.kind, fnName := mobl.fnName, verdict := .vacuous, stratum := .testing,
              trials := trials, valid := valid }
          else
            -- Step 3: Abstract Mode (undocumented implementation dependency detector)
            match runAbstractMode p i mobl oblPools validSamples with
            | some (cex, detail) =>
                { kind := mobl.kind, fnName := mobl.fnName, verdict := .abstractFail, stratum := .testing,
                  trials := trials, valid := valid,
                  counterexample := some cex, abstractDetail := some detail }
            | none =>
                -- Step 4: Passed Concrete + Abstract PBT → `[T]` TESTED
                { kind := mobl.kind, fnName := mobl.fnName, verdict := .tested, stratum := .testing,
                  trials := trials, valid := valid }

/-- Verify all contract obligations across `p.dag` in topological order and propagate weakest-link
    graded trust strata via `Residual.Stratum.join` (never laundering `[T]` into `[P]`). -/
def verifyProjectContracts (p : VerifiedProject) : Array ModPbtResult := Id.run do
  let mut results : Array ModPbtResult := Array.mkEmpty p.numMods
  for hIdx : idx in [0:p.numMods] do
    let i : Fin p.numMods := ⟨idx, hIdx.upper⟩
    let cm := p.dag.impl i
    let oblResults := (cm.contracts.localObls.zipIdx).map fun (mobl, oIdx) =>
      checkModObl p i oIdx mobl
    let localGrade := oblResults.foldl (fun g r => g.join r.verdict) .proved
    let localStratum := oblResults.foldl (fun s r => s.join r.stratum) .platform
    let mut modGrade := localGrade
    let mut modStratum := localStratum
    for dep in p.dag.deps i do
      if hDep : dep.val < results.size then
        let depRes := results[dep.val]
        modGrade := modGrade.join depRes.grade
        modStratum := modStratum.join depRes.stratum
    results := results.push {
      modIdx      := idx
      grade       := modGrade
      stratum     := modStratum
      obligations := oblResults
    }
  return results

end SoundTs
