import Lean.Data.Json
import Std.Data.HashSet
import SoundTs.Model.Cert
import SoundTs.Verify.Discharge
import SoundTs.Verify.Arith
import SoundTs.Verify.Witness

/-!
  SoundTs/Cli/Pbt.lean
  =====================
  Untrusted Layer 3 contract proposer & Concrete/Abstract PBT runner over `VerifiedProject`.
  Imports ONLY `SoundTs.Model.Cert`, `SoundTs.Verify.Discharge`, `SoundTs.Verify.Witness`,
  `Std.Data.HashSet`, and `Lean.Data.Json` (NEVER `SoundTs.Frontend.*` or `SoundTs.Ts.*`;
  NEVER imported by `Model` or `Verify`):

  1. Pure deterministic SplitMix64 PRNG (zero `IO` randomness, reproducible across runs).
  2. Constant & boundary scraper over `Residual.Term` and `Residual.PathFrame`, prioritizing
     exact scraped literals ahead of generic defaults.
  3. Typed `DataTy` strided/round-robin boundary + seeded random generators, canonical injective
     input keys (distinct-input vacuity counting), and `SemEnv` counterexample pretty-printer.
  4. Per-obligation pipeline (for `ensures` `ModObl` and unified `callRequires` `CallObl`):
     - Trusted `Verify.Discharge.{dischargeEnsures, dischargeCall}` first (`[P]` exact
       syntactic & exhaustive finite-domain `PROVED` / `REFUTED`, instant `[E]` `VACUOUS`
       on `ensures`, or `[P]` `PROVED` on dead/unreachable `callRequires`).
     - Trusted `Verify.Arith.{buildSelectiveSymTableStep, buildSelectiveSymTable,
       arithDischargeEnsuresWithTable, arithCertifyEnsuresWithTable,
       arithDischargeCallWithTable}` second (selective per-claim Assume–Guarantee Symbolic
       Contract Cut cutting ONLY previously certified `[P]` upstream exports and leaving all
       `[T]`/`[E]`/`REFUTED` exports uncut — backed by `arithSelective_contracts_hold`,
       `arithSelective_call_sound`, `arithSelectivePrefix_contracts_hold`, and
       `arithSelectivePrefix_call_sound`, with machine-checked concrete non-vacuity witness
       for `ensures` and ZERO Abstract Mode veto after `[P]`).
     - Concrete PBT (16 distinct boundary + ≥16 distinct random valid samples) + trusted
       `Verify.Witness.{checkProjectWitness, checkCallWitness}` (`REFUTED` at `[P]` because
       it is a machine-checked mathematical disproof; or `VACUOUS` at `[E]` if fewer than
       `minValid` distinct reaching inputs exist — `16` for `ensures`, `1` for `callRequires`).
     - Abstract Mode (Assume–Guarantee callee mutation within `callee.ens`, strictly respecting
       `[P]` parametricity by never forging unintroducible `Brand`/`Opaque`/`Secret` values) +
       trusted `Verify.Witness.{checkScopedWitness, checkScopedCallWitness}` (`ABSTRACT_FAIL`
       at `[T]`).
     - Otherwise `TESTED` (`Stratum.testing` `[T]`).
  5. Graded evidence propagation over `ModuleDAG` wired directly through `Residual.checklistStratum`
     and `Residual.Stratum.join` (never laundering `[E]` or `[T]` into stronger strata).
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
  kind           : String
  fnName         : String
  calleeMod      : Option String := none
  calleeName     : Option String := none
  verdict        : OblVerdict
  stratum        : Stratum
  frameCertified : Bool := false
  trials         : Nat
  valid          : Nat
  spanLine       : Nat := 0
  spanCol        : Nat := 0
  counterexample : Option String := none
  abstractDetail : Option String := none
  deriving Repr

structure ClaimDepReport where
  modName : String
  fnName  : String
  stratum : Stratum
  deriving Repr

structure ClaimCheckResult where
  fnName         : String
  isEffect       : Bool
  localGrade     : OblVerdict
  localStratum   : Stratum
  deps           : List ClaimDepReport
  grade          : OblVerdict
  stratum        : Stratum
  frameCertified : Bool := false
  oblCount       : Nat
  provedCount    : Nat
  testedCount    : Nat
  vacuousCount   : Nat
  refutedCount   : Nat
  deriving Repr

structure ClaimCounts where
  proved  : Nat := 0
  tested  : Nat := 0
  vacuous : Nat := 0
  refuted : Nat := 0
  deriving Repr, DecidableEq

structure ModPbtResult where
  modIdx      : Nat
  grade       : OblVerdict
  stratum     : Stratum
  obligations : List OblCheckResult
  claims      : List ClaimCheckResult := []
  claimCounts : ClaimCounts := {}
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

private def scrapePredRefs {pol : BoundaryPolicy} {carrier : RTy tsPrimSig}
    (ps : List (PredRef pol carrier)) : ScrapedPools :=
  ps.foldl (fun acc pr => acc.append (scrapeTerm pr.predTerm)) {}

mutual
  private def scrapeRefBaseTy {pol : BoundaryPolicy} : ∀ {b : BaseTy}, RefBaseTy pol b → ScrapedPools
    | .str, .str refs => scrapePredRefs refs
    | .big, .big refs => scrapePredRefs refs
    | .bool, .bool refs => scrapePredRefs refs
    | .strEnum _, .strEnum _ refs => scrapePredRefs refs
    | .list _ _, .list _ eb eo refs =>
        ((scrapeRefBaseTy eb).append (scrapePredRefs eo)).append (scrapePredRefs refs)
    | .brand _ _, .brand _ inner refs => (scrapeRefBaseTy inner).append (scrapePredRefs refs)
    | .record _, .record fs refs => (scrapeRefFields fs).append (scrapePredRefs refs)
    | .union _ _, .union _ vs refs => (scrapeRefVariants vs).append (scrapePredRefs refs)

  private def scrapeRefFields {pol : BoundaryPolicy} :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → ScrapedPools
    | [], .nil => {}
    | (_, _, _) :: _, .cons _ _ hb hOpt rest =>
        ((scrapeRefBaseTy hb).append (scrapePredRefs hOpt)).append (scrapeRefFields rest)

  private def scrapeRefVariants {pol : BoundaryPolicy} :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants pol vs → ScrapedPools
    | [], .nil => {}
    | (_, _) :: _, .cons _ rfs rest =>
        (scrapeRefFields rfs).append (scrapeRefVariants rest)
end

private def scrapeRefOf {pol : BoundaryPolicy} {d : DataTy} (r : RefOf pol d) : ScrapedPools :=
  (scrapeRefBaseTy r.base).append (scrapePredRefs r.optRefs)

private def scrapeRefParams {pol : BoundaryPolicy} :
    ∀ {ps : List DataTy}, RefParams pol ps → ScrapedPools
  | [], .nil => {}
  | _ :: _, .cons pRef rest => (scrapeRefOf pRef).append (scrapeRefParams rest)

private def scrapeModule {pol : BoundaryPolicy} (cm : CheckedMod pol) : ScrapedPools :=
  let bodyPools := scrapeTerm cm.body
  let ecPools := cm.contracts.exportContracts.foldl (fun acc (_, ⟨_, ec⟩) =>
    (((acc.append (scrapeTerm ec.req)).append (scrapeTerm ec.ens)).append
      (scrapeRefParams ec.paramRefs)).append (scrapeRefOf ec.retRef)) {}
  let moblPools := cm.contracts.localObls.foldl (fun acc m =>
    ((acc.append (scrapePath m.obl.path)).append (scrapeTerm m.obl.check)).append
      (scrapeRefParams m.paramRefs)) {}
  let coblPools := cm.contracts.callObls.foldl (fun acc c =>
    (((acc.append (scrapePath c.path)).append (scrapeTerm c.argsTerm)).append
      (scrapeTerm c.calleeReq)).append (scrapeRefParams c.paramRefs)) {}
  ((bodyPools.append ecPools).append moblPools).append coblPools

/-- Project-wide literal scraper across module `i` and its transitive runtime `deps` AND
    type-only `specDepNames` (single reverse topological pass). -/
private def scrapeTransitiveMods (p : VerifiedProject) (i : Fin p.numMods) : ScrapedPools := Id.run do
  let mut visited : Array Bool := Array.replicate p.numMods false
  visited := visited.set! i.val true
  let mut pools : ScrapedPools := {}
  let mut k := i.val + 1
  while k > 0 do
    k := k - 1
    if h : k < p.numMods then
      if visited[k]! then
        let fk : Fin p.numMods := ⟨k, h⟩
        let cm := p.dag.impl fk
        pools := pools.append (scrapeModule cm)
        for dep in p.dag.deps fk do
          visited := visited.set! dep.val true
        for specName in cm.contracts.specDepNames do
          for j in List.finRange p.numMods do
            if j.val < k && (p.dag.impl j).surface.modName == specName then
              visited := visited.set! j.val true
  return pools

private structure GenPools where
  bigs : Array Int
  strs : Array String

private def buildGenPools (oblPools : ScrapedPools) (projectPools : ScrapedPools := {}) : GenPools :=
  let exactBigs := dedupKeepFirst oblPools.bigs
  let neighborBigs := exactBigs.flatMap fun k => [k - 1, k + 1]
  let projBigs := dedupKeepFirst projectPools.bigs
  let projNeighbors := projBigs.flatMap fun k => [k - 1, k + 1]
  let bigList := dedupKeepFirst
    (exactBigs ++ neighborBigs ++ [0, 1, -1] ++ projBigs ++ projNeighbors ++ [2, -2, 10, -10])
  let exactStrs := dedupKeepFirst oblPools.strs
  let projStrs := dedupKeepFirst projectPools.strs
  let strList := dedupKeepFirst
    (exactStrs ++ ["", "a", "x"] ++ projStrs ++ exactStrs.map (· ++ "!"))
  { bigs := bigList.toArray, strs := strList.toArray }

/-! ## 3. Typed `SemEnv` Pretty-Printer, Value Equality & Sample Pool Extractor -/

mutual
  def prettyBaseVal : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → String
    | .str,        (s : String) => s!"\"{s}\""
    | .big,        (n : Int)    => s!"{n}n"
    | .bool,       (b : Bool)   => if b then "true" else "false"
    | .strEnum ls, v            => s!"\"{strEnumTagVal ls v}\""
    | .list opt b, xs           => "[" ++ String.intercalate ", " (prettyListVal opt b xs) ++ "]"
    | .brand _ c,  v            => prettyBaseVal c v
    | .record fs,  v            =>
        if fs.isEmpty then "{}"
        else "{ " ++ String.intercalate ", " (prettyFieldsVal fs v) ++ " }"
    | .union d vs, v            => prettyVariantsVal d vs v

  def strEnumTagVal : (ls : List String) → SemTy (fun _ => Unit) (strEnumToRTy ls) → String
    | [], ()                  => ""
    | [s], ()                 => s
    | s :: _ :: _, .inl ()    => s
    | _ :: s₂ :: rest, .inr r => strEnumTagVal (s₂ :: rest) r

  def prettyFieldsVal : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → List String
    | [], _ => []
    | (k, opt, b) :: rest, (v, r) =>
        s!"{k}: {prettyOptBaseVal opt b v}" :: prettyFieldsVal rest r

  def prettyVariantsVal (disc : String) :
      (vs : List (String × List (String × Bool × BaseTy))) →
      SemTy (fun _ => Unit) (variantsToRTy vs) → String
    | [], () => "{}"
    | [(t, fs)], v =>
        "{ " ++ String.intercalate ", " (s!"{disc}: \"{t}\"" :: prettyFieldsVal fs v) ++ " }"
    | (t, fs) :: _ :: _, .inl v =>
        "{ " ++ String.intercalate ", " (s!"{disc}: \"{t}\"" :: prettyFieldsVal fs v) ++ " }"
    | _ :: v :: rest, .inr r => prettyVariantsVal disc (v :: rest) r

  def prettyOptBaseVal : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → String
    | false, b, v      => prettyBaseVal b v
    | true,  b, .inl x => prettyBaseVal b x
    | true,  _, .inr _ => "undefined"

  def prettyListVal (opt : Bool) (b : BaseTy) :
      List (SemTy (fun _ => Unit) (optRTy opt b.toRTy)) → List String
    | []        => []
    | x :: rest => prettyOptBaseVal opt b x :: prettyListVal opt b rest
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
  private def baseValKey : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → String
    | .str,        (s : String) => s!"S{s.length}:{s}"
    | .big,        (n : Int)    => s!"B{n}"
    | .bool,       (b : Bool)   => if b then "T" else "F"
    | .strEnum ls, v            =>
        let s := strEnumTagVal ls v
        s!"E{s.length}:{s}"
    | .list opt b, xs           => "L[" ++ String.intercalate "," (listValKey opt b xs) ++ "]"
    | .brand _ c,  v            => baseValKey c v
    | .record fs,  v            => "R(" ++ String.intercalate "," (fieldsValKey fs v) ++ ")"
    | .union _ vs, v            => variantsValKey vs v

  private def fieldsValKey : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → List String
    | [], () => []
    | (_, opt, b) :: rest, (v, r) => optBaseValKey opt b v :: fieldsValKey rest r

  private def variantsValKey :
      (vs : List (String × List (String × Bool × BaseTy))) →
      SemTy (fun _ => Unit) (variantsToRTy vs) → String
    | [], () => "V0:()"
    | [(t, fs)], v => s!"V{t.length}:{t}(" ++ String.intercalate "," (fieldsValKey fs v) ++ ")"
    | (t, fs) :: _ :: _, .inl v =>
        s!"V{t.length}:{t}(" ++ String.intercalate "," (fieldsValKey fs v) ++ ")"
    | _ :: v :: rest, .inr r => variantsValKey (v :: rest) r

  private def optBaseValKey : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → String
    | false, b, v      => baseValKey b v
    | true,  b, .inl x => "I(" ++ baseValKey b x ++ ")"
    | true,  _, .inr _ => "U"

  private def listValKey (opt : Bool) (b : BaseTy) :
      List (SemTy (fun _ => Unit) (optRTy opt b.toRTy)) → List String
    | []        => []
    | x :: rest => optBaseValKey opt b x :: listValKey opt b rest
end

private def dataValEq (d : DataTy) (a b : SemTy (fun _ => Unit) d.toRTy) : Bool :=
  optBaseValKey d.opt d.base a == optBaseValKey d.opt d.base b

private def paramEnvKey : (tys : List DataTy) →
    SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → String
  | [],      ()       => "()"
  | t :: ts, (v, env) => optBaseValKey t.opt t.base v ++ ";" ++ paramEnvKey ts env

mutual
  private def extractBasePools : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → ScrapedPools
    | .str,        s => { strs := [s] }
    | .big,        n => { bigs := [n] }
    | .bool,       _ => {}
    | .strEnum ls, v => { strs := [strEnumTagVal ls v] }
    | .list opt b, xs => extractListPools opt b xs
    | .brand _ c,  v => extractBasePools c v
    | .record fs,  v => extractFieldsPools fs v
    | .union _ vs, v => extractVariantsPools vs v

  private def extractFieldsPools : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → ScrapedPools
    | [], () => {}
    | (_, opt, b) :: rest, (v, r) =>
        (extractOptPools opt b v).append (extractFieldsPools rest r)

  private def extractVariantsPools :
      (vs : List (String × List (String × Bool × BaseTy))) →
      SemTy (fun _ => Unit) (variantsToRTy vs) → ScrapedPools
    | [], () => {}
    | [(_, fs)], v => extractFieldsPools fs v
    | (_, fs) :: _ :: _, .inl v => extractFieldsPools fs v
    | _ :: v :: rest, .inr r => extractVariantsPools (v :: rest) r

  private def extractOptPools : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → ScrapedPools
    | false, b, v      => extractBasePools b v
    | true,  b, .inl x => extractBasePools b x
    | true,  _, .inr _ => {}

  private def extractListPools (opt : Bool) (b : BaseTy) :
      List (SemTy (fun _ => Unit) (optRTy opt b.toRTy)) → ScrapedPools
    | []        => {}
    | x :: rest => (extractOptPools opt b x).append (extractListPools opt b rest)
end

private def extractParamPools : (tys : List DataTy) →
    SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → ScrapedPools
  | [],      ()       => {}
  | t :: ts, (v, env) => (extractOptPools t.opt t.base v).append (extractParamPools ts env)

/-! ## 4. Typed Value Generators (Unified Concrete & Policy-Aware Boundary + Seeded Random) -/

private abbrev ArgBrandPool := List (Σ b : BaseTy, SemTy (fun _ => Unit) b.toRTy)

private def lookupArgBrands (pool : ArgBrandPool) (target : BaseTy) :
    List (SemTy (fun _ => Unit) target.toRTy) :=
  pool.filterMap fun ⟨b, v⟩ =>
    if h : b = target then some (h ▸ v) else none

/-- Round-robin / diagonal-strided Cartesian product capped at `cap` items:
    bijectively enumerates all `xs × ys` pairs without duplicates when `xs.length * ys.length ≤ cap`,
    and evenly covers all positions in `xs` and `ys` when capped (never starving `xs` at index 0). -/
private def cartesianCap {α β γ : Type} (cap : Nat) (f : α → β → γ) (xs : List α) (ys : List β) : List γ :=
  let xa := xs.toArray
  let ya := ys.toArray
  let nx := xa.size
  let ny := ya.size
  if nx == 0 || ny == 0 || cap == 0 then []
  else
    let total := min cap (nx * ny)
    (List.range total).filterMap fun k =>
      let r := k / nx
      let c := k % nx
      let j := (r + c) % ny
      match xa[c]?, ya[j]? with
      | some x, some y => some (f x y)
      | _, _ => none

/-- Round-robin interleaving across variant buckets capped at `cap` items so every union variant
    receives fair boundary representation (never starved by an earlier variant's larger payload). -/
private def interleaveCapAux {α : Type} : Nat → List (List α) → List α
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, buckets =>
      let heads := buckets.filterMap (·.head?)
      let tails := buckets.filterMap fun
        | _ :: tl => if tl.isEmpty then none else some tl
        | [] => none
      heads ++ interleaveCapAux fuel tails

private def interleaveCap {α : Type} (cap : Nat) (buckets : List (List α)) : List α :=
  (interleaveCapAux cap buckets).take cap

private def allStrEnumVals : (ls : List String) → List (SemTy (fun _ => Unit) (strEnumToRTy ls))
  | []             => [()]
  | [_]            => [()]
  | _ :: s₂ :: rest => .inl () :: (allStrEnumVals (s₂ :: rest)).map .inr

mutual
  /-- Unified boundary value generator for both Concrete PBT (`brandPolicy? = none`) and
      policy-aware Abstract Mode (`brandPolicy? = some (pol, calleeMod, argBrands)`).
      In Abstract Mode, whenever `pol.canIntro tag calleeMod == false` (non-owner `Brand`,
      non-owner `Opaque`, or `Secret`), NEVER synthesizes a fresh carrier value — only selects
      values of that exact `.brand tag c` type already present in `argBrands` (respecting `[P]`
      parametricity, including inside union variants). -/
  private def boundaryBaseVals (brandPolicy? : Option (BoundaryPolicy × Mod × ArgBrandPool))
      (pools : GenPools) (cap : Nat) :
      (b : BaseTy) → List (SemTy (fun _ => Unit) b.toRTy)
    | .str        => pools.strs.toList.take cap
    | .big        => pools.bigs.toList.take cap
    | .bool       => [false, true].take cap
    | .strEnum ls => (allStrEnumVals ls).take cap
    | .list opt b =>
        let elems := boundaryOptVals brandPolicy? pools (min 6 cap) opt b
        let singles := elems.map fun x => [x]
        let pairs := cartesianCap (min 8 cap) (fun x y => [x, y]) (elems.take 4) (elems.take 4)
        let triples :=
          match elems with
          | a :: b' :: c :: _ => [[a, b', c], [a, a, b']]
          | [a, b']           => [[a, b', a], [b', a, b']]
          | [a]               => [[a, a, a]]
          | []                => []
        ([] :: singles ++ pairs ++ triples).take cap
    | .brand tag c =>
        match brandPolicy? with
        | none => boundaryBaseVals none pools cap c
        | some (pol, calleeMod, argBrands) =>
            if pol.canIntro tag calleeMod then
              boundaryBaseVals brandPolicy? pools cap c
            else
              (lookupArgBrands argBrands (.brand tag c)).take cap
    | .record fs  => boundaryFieldsVals brandPolicy? pools cap fs
    | .union _ vs =>
        let nVars := max 1 vs.length
        let perVar := max 2 ((cap + nVars - 1) / nVars)
        interleaveCap cap (boundaryVariantsBuckets brandPolicy? pools perVar vs)
  termination_by b => (sizeOf b, 0)

  private def boundaryFieldsVals (brandPolicy? : Option (BoundaryPolicy × Mod × ArgBrandPool))
      (pools : GenPools) (cap : Nat) :
      (fs : List (String × Bool × BaseTy)) → List (SemTy (fun _ => Unit) (fieldsToRTy fs))
    | [] => [()]
    | [(_, opt, b)] => (boundaryOptVals brandPolicy? pools cap opt b).map fun v => (v, ())
    | (_, opt, b) :: rest =>
        let fieldCap := min 4 cap
        let vs := boundaryOptVals brandPolicy? pools fieldCap opt b
        let rs := boundaryFieldsVals brandPolicy? pools cap rest
        cartesianCap cap Prod.mk vs rs
  termination_by fs => (sizeOf fs, 0)

  private def boundaryVariantsBuckets (brandPolicy? : Option (BoundaryPolicy × Mod × ArgBrandPool))
      (pools : GenPools) (perVar : Nat) :
      (vs : List (String × List (String × Bool × BaseTy))) →
      List (List (SemTy (fun _ => Unit) (variantsToRTy vs)))
    | [] => [[()]]
    | [(_, fs)] => [boundaryFieldsVals brandPolicy? pools perVar fs]
    | (_, fs) :: v :: rest =>
        let headBucket := (boundaryFieldsVals brandPolicy? pools perVar fs).map Sum.inl
        let tailBuckets := (boundaryVariantsBuckets brandPolicy? pools perVar (v :: rest)).map (·.map Sum.inr)
        headBucket :: tailBuckets
  termination_by vs => (sizeOf vs, 0)

  private def boundaryOptVals (brandPolicy? : Option (BoundaryPolicy × Mod × ArgBrandPool))
      (pools : GenPools) (cap : Nat) :
      (opt : Bool) → (b : BaseTy) → List (SemTy (fun _ => Unit) (optRTy opt b.toRTy))
    | false, b => boundaryBaseVals brandPolicy? pools cap b
    | true,  b => (.inr false :: (boundaryBaseVals brandPolicy? pools cap b).map .inl).take cap
  termination_by _ b => (sizeOf b, 1)
end

private def boundaryDataVals (brandPolicy? : Option (BoundaryPolicy × Mod × ArgBrandPool))
    (pools : GenPools) (cap : Nat) (d : DataTy) :
    List (SemTy (fun _ => Unit) d.toRTy) :=
  boundaryOptVals brandPolicy? pools cap d.opt d.base

private def boundaryParamEnvsAux (pools : GenPools) (perParam maxCombos : Nat) :
    (tys : List DataTy) → List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy))
  | []      => [()]
  | [t]     => (boundaryDataVals none pools (min perParam maxCombos) t).map fun v => (v, ())
  | t :: ts =>
      let vs := boundaryDataVals none pools perParam t
      let rs := boundaryParamEnvsAux pools perParam maxCombos ts
      cartesianCap maxCombos Prod.mk vs rs

private def boundaryParamEnvs (pools : GenPools) (maxCombos : Nat)
    (tys : List DataTy) : List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy)) :=
  let perParam := match tys.length with
    | 0 | 1 => min 16 maxCombos
    | 2     => 8
    | 3     => 4
    | _     => 3
  boundaryParamEnvsAux pools perParam maxCombos tys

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

private def genStrEnumAt : (ls : List String) → Nat → SemTy (fun _ => Unit) (strEnumToRTy ls)
  | [], _                   => ()
  | [_], _                  => ()
  | _ :: _ :: _, 0          => .inl ()
  | _ :: s₂ :: rest, idx + 1 => .inr (genStrEnumAt (s₂ :: rest) idx)

private def genListN {α : Type} (len : Nat) (draw : Rng → α × Rng) (r : Rng) : List α × Rng :=
  let rec go (k : Nat) (rng : Rng) (acc : List α) : List α × Rng :=
    match k with
    | 0 => (acc.reverse, rng)
    | n + 1 =>
        let (x, rng') := draw rng
        go n rng' (x :: acc)
  go len r []

private def genOptListN {α : Type} (len : Nat) (draw : Rng → Option α × Rng) (r : Rng) :
    Option (List α) × Rng :=
  let rec go (k : Nat) (rng : Rng) (acc : List α) : Option (List α) × Rng :=
    match k with
    | 0 => (some acc.reverse, rng)
    | n + 1 =>
        let (x?, rng') := draw rng
        match x? with
        | some x => go n rng' (x :: acc)
        | none   => (none, rng')
  go len r []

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
    | .strEnum ls, r =>
        let (idx, r1) := r.nextNat ls.length
        (genStrEnumAt ls idx, r1)
    | .list opt b, r =>
        let (len, r1) := r.nextNat 5
        genListN len (genRandOptVal pools opt b) r1
    | .brand _ c, r => genRandBaseVal pools c r
    | .record fs, r => genRandFieldsVal pools fs r
    | .union _ vs, r =>
        let (idx, r1) := r.nextNat vs.length
        genRandVariantAt pools vs idx r1
  termination_by b _ => (sizeOf b, 0)

  private def genRandFieldsVal (pools : GenPools) :
      (fs : List (String × Bool × BaseTy)) → Rng →
      SemTy (fun _ => Unit) (fieldsToRTy fs) × Rng
    | [], r => ((), r)
    | (_, opt, b) :: rest, r =>
        let (v, r1) := genRandOptVal pools opt b r
        let (rs, r2) := genRandFieldsVal pools rest r1
        ((v, rs), r2)
  termination_by fs _ => (sizeOf fs, 0)

  private def genRandVariantAt (pools : GenPools) :
      (vs : List (String × List (String × Bool × BaseTy))) → Nat → Rng →
      SemTy (fun _ => Unit) (variantsToRTy vs) × Rng
    | [], _, r => ((), r)
    | [(_, fs)], _, r => genRandFieldsVal pools fs r
    | (_, fs) :: _ :: _, 0, r =>
        let (v, r') := genRandFieldsVal pools fs r
        (.inl v, r')
    | _ :: v :: rest, idx + 1, r =>
        let (v', r') := genRandVariantAt pools (v :: rest) idx r
        (.inr v', r')
  termination_by vs _ _ => (sizeOf vs, 0)

  private def genRandOptVal (pools : GenPools) :
      (opt : Bool) → (b : BaseTy) → Rng → SemTy (fun _ => Unit) (optRTy opt b.toRTy) × Rng
    | false, b, r => genRandBaseVal pools b r
    | true,  b, r =>
        let (pick, r1) := r.nextNat 4
        if pick == 0 then (.inr false, r1)
        else
          let (v, r2) := genRandBaseVal pools b r1
          (.inl v, r2)
  termination_by _ b _ => (sizeOf b, 1)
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

/-! ## 4b. Independent Per-Parameter Valid Pool Generators (Refined Σ-Types) -/

private def dedupByKey {α : Type} (keyOf : α → String) (xs : List α) : List α := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut acc : List α := []
  for x in xs do
    let k := keyOf x
    if !seen.contains k then
      seen := seen.insert k
      acc := x :: acc
  return acc.reverse

mutual
  private def validBoundaryBaseVals {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
      (pools : GenPools) (cap : Nat) :
      ∀ {b : BaseTy}, RefBaseTy pol b → List (SemTy (fun _ => Unit) b.toRTy)
    | .str, .str refs =>
        let raw := pools.strs.toList
        let filt := if refs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv refs)
        filt.take cap
    | .big, .big refs =>
        let raw :=
          if refs.isEmpty then pools.bigs.toList
          else dedupKeepFirst (pools.bigs.toList ++
            [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 50, 100,
             -1, -2, -3, -4, -5, -10, -20, -100])
        let filt := if refs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv refs)
        filt.take cap
    | .bool, .bool refs =>
        let raw := [false, true]
        let filt := if refs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv refs)
        filt.take cap
    | .strEnum ls, .strEnum _ refs =>
        let raw := allStrEnumVals ls
        let filt := if refs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv refs)
        filt.take cap
    | .list opt _, .list _ eb eo refs =>
        let innerCap := if refs.isEmpty then cap else max 32 (cap * 3)
        let elems := validBoundaryOptVals resolveEnv pools (min 8 innerCap) opt eb eo
        let singles := elems.map fun x => [x]
        let pairs := cartesianCap (min 12 innerCap) (fun x y => [x, y]) (elems.take 5) (elems.take 5)
        let triples :=
          match elems with
          | a :: b' :: c :: _ => [[a, b', c], [b', c, a], [a, a, b']]
          | [a, b']           => [[a, b', a], [b', a, b']]
          | [a]               => [[a, a, a]]
          | []                => []
        let raw := [] :: singles ++ pairs ++ triples
        let filt := if refs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv refs)
        filt.take cap
    | .brand tag car, .brand _ inner refs =>
        let innerCap := if refs.isEmpty then cap else max 32 (cap * 3)
        let raw : List (SemTy (fun _ => Unit) (BaseTy.brand tag car).toRTy) :=
          validBoundaryBaseVals resolveEnv pools innerCap (b := car) inner
        let filt := if refs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv refs)
        filt.take cap
    | .record _, .record fs refs =>
        let innerCap := if refs.isEmpty then cap else max 64 (cap * 4)
        let raw := validBoundaryFieldsVals resolveEnv pools innerCap fs
        let filt := if refs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv refs)
        filt.take cap
    | .union _ vs, .union _ rvs refs =>
        let innerCap := if refs.isEmpty then cap else max 48 (cap * 3)
        let nVars := max 1 vs.length
        let perVar := max 2 ((innerCap + nVars - 1) / nVars)
        let raw := interleaveCap innerCap (validBoundaryVariantsBuckets resolveEnv pools perVar rvs)
        let filt := if refs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv refs)
        filt.take cap
  termination_by b _ => (sizeOf b, 0)

  private def validBoundaryFieldsVals {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
      (pools : GenPools) (cap : Nat) :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs →
      List (SemTy (fun _ => Unit) (fieldsToRTy fs))
    | [], .nil => [()]
    | [(_, opt, _)], .cons _ _ hb hOpt .nil =>
        (validBoundaryOptVals resolveEnv pools cap opt hb hOpt).map fun v => (v, ())
    | (_, opt, _) :: _ :: _, .cons _ _ hb hOpt rest =>
        let fieldCap := min (max 6 (cap / 2)) cap
        let vs := validBoundaryOptVals resolveEnv pools fieldCap opt hb hOpt
        let rs := validBoundaryFieldsVals resolveEnv pools cap rest
        cartesianCap cap Prod.mk vs rs
  termination_by fs _ => (sizeOf fs, 0)

  private def validBoundaryVariantsBuckets {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
      (pools : GenPools) (perVar : Nat) :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants pol vs →
      List (List (SemTy (fun _ => Unit) (variantsToRTy vs)))
    | [], .nil => [[()]]
    | [(_, _)], .cons _ rfs .nil => [validBoundaryFieldsVals resolveEnv pools perVar rfs]
    | (_, _) :: _ :: _, .cons _ rfs rest =>
        let headBucket := (validBoundaryFieldsVals resolveEnv pools perVar rfs).map Sum.inl
        let tailBuckets := (validBoundaryVariantsBuckets resolveEnv pools perVar rest).map (·.map Sum.inr)
        headBucket :: tailBuckets
  termination_by vs _ => (sizeOf vs, 0)

  private def validBoundaryOptVals {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
      (pools : GenPools) (cap : Nat) :
      (opt : Bool) → ∀ {b : BaseTy}, RefBaseTy pol b → List (PredRef pol (optRTy opt b.toRTy)) →
      List (SemTy (fun _ => Unit) (optRTy opt b.toRTy))
    | false, _, rb, optRefs =>
        let innerCap := if optRefs.isEmpty then cap else max 32 (cap * 3)
        let raw := validBoundaryBaseVals resolveEnv pools innerCap rb
        let filt := if optRefs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv optRefs)
        filt.take cap
    | true, _, rb, optRefs =>
        let innerCap := if optRefs.isEmpty then cap else max 32 (cap * 3)
        let raw := .inr false :: (validBoundaryBaseVals resolveEnv pools innerCap rb).map .inl
        let filt := if optRefs.isEmpty then raw else raw.filter (PredRef.allValidAt resolveEnv optRefs)
        filt.take cap
  termination_by _ b _ _ => (sizeOf b, 1)
end

private def retryPred {α : Type} (retries : Nat) (draw : Rng → Option α × Rng)
    (pred : α → Bool) (r : Rng) : Option α × Rng :=
  match retries with
  | 0 => (none, r)
  | n + 1 =>
      let (v?, r1) := draw r
      match v? with
      | some v => if pred v then (some v, r1) else retryPred n draw pred r1
      | none   => retryPred n draw pred r1

mutual
  private def genRandValidBase {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
      (pools : GenPools) :
      ∀ {b : BaseTy}, RefBaseTy pol b → Rng → Option (SemTy (fun _ => Unit) b.toRTy) × Rng
    | .str, .str refs, r =>
        if refs.isEmpty then
          let (v, r') := genRandBaseVal pools .str r
          (some v, r')
        else
          retryPred 32 (fun rng => let (v, rng') := genRandBaseVal pools .str rng; (some v, rng'))
            (PredRef.allValidAt resolveEnv refs) r
    | .big, .big refs, r =>
        if refs.isEmpty then
          let (v, r') := genRandBaseVal pools .big r
          (some v, r')
        else
          retryPred 32 (fun rng => let (v, rng') := genRandBaseVal pools .big rng; (some v, rng'))
            (PredRef.allValidAt resolveEnv refs) r
    | .bool, .bool refs, r =>
        if refs.isEmpty then
          let (v, r') := genRandBaseVal pools .bool r
          (some v, r')
        else
          retryPred 8 (fun rng => let (v, rng') := genRandBaseVal pools .bool rng; (some v, rng'))
            (PredRef.allValidAt resolveEnv refs) r
    | .strEnum ls, .strEnum _ refs, r =>
        if refs.isEmpty then
          let (v, r') := genRandBaseVal pools (.strEnum ls) r
          (some v, r')
        else
          retryPred 16 (fun rng => let (v, rng') := genRandBaseVal pools (.strEnum ls) rng; (some v, rng'))
            (PredRef.allValidAt resolveEnv refs) r
    | .list opt _, .list _ eb eo refs, r =>
        let drawList (rng : Rng) :=
          let (len, rng1) := rng.nextNat 5
          genOptListN len (fun r' => genRandValidOpt resolveEnv pools opt eb eo r') rng1
        if refs.isEmpty then drawList r
        else retryPred 32 drawList (PredRef.allValidAt resolveEnv refs) r
    | .brand tag car, .brand _ inner refs, r =>
        let drawInner (rng : Rng) : Option (SemTy (fun _ => Unit) (BaseTy.brand tag car).toRTy) × Rng :=
          genRandValidBase resolveEnv pools (b := car) inner rng
        if refs.isEmpty then drawInner r
        else retryPred 32 drawInner (PredRef.allValidAt resolveEnv refs) r
    | .record _, .record fs refs, r =>
        if refs.isEmpty then genRandValidFields resolveEnv pools fs r
        else retryPred 32 (fun rng => genRandValidFields resolveEnv pools fs rng)
          (PredRef.allValidAt resolveEnv refs) r
    | .union _ vs, .union _ rvs refs, r =>
        let drawVar rng :=
          let (idx, rng1) := rng.nextNat vs.length
          genRandValidVariantAt resolveEnv pools rvs idx rng1
        if refs.isEmpty then drawVar r
        else retryPred 32 drawVar (PredRef.allValidAt resolveEnv refs) r
  termination_by b _ _ => (sizeOf b, 0)

  private def genRandValidFields {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
      (pools : GenPools) :
      ∀ {fs : List (String × Bool × BaseTy)}, RefFields pol fs → Rng →
      Option (SemTy (fun _ => Unit) (fieldsToRTy fs)) × Rng
    | [], .nil, r => (some (), r)
    | (_, opt, _) :: _, .cons _ _ hb hOpt rest, r =>
        let (v?, r1) := genRandValidOpt resolveEnv pools opt hb hOpt r
        match v? with
        | none => (none, r1)
        | some v =>
            let (rs?, r2) := genRandValidFields resolveEnv pools rest r1
            match rs? with
            | none => (none, r2)
            | some rs => (some (v, rs), r2)
  termination_by fs _ _ => (sizeOf fs, 0)

  private def genRandValidVariantAt {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
      (pools : GenPools) :
      ∀ {vs : List (String × List (String × Bool × BaseTy))}, RefVariants pol vs → Nat → Rng →
      Option (SemTy (fun _ => Unit) (variantsToRTy vs)) × Rng
    | [], .nil, _, r => (some (), r)
    | [(_, _)], .cons _ rfs .nil, _, r => genRandValidFields resolveEnv pools rfs r
    | (_, _) :: _ :: _, .cons _ rfs _, 0, r =>
        let (v?, r') := genRandValidFields resolveEnv pools rfs r
        (v?.map Sum.inl, r')
    | (_, _) :: _ :: _, .cons _ _ rest, idx + 1, r =>
        let (v?, r') := genRandValidVariantAt resolveEnv pools rest idx r
        (v?.map Sum.inr, r')
  termination_by vs _ _ _ => (sizeOf vs, 0)

  private def genRandValidOpt {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
      (pools : GenPools) :
      (opt : Bool) → ∀ {b : BaseTy}, RefBaseTy pol b → List (PredRef pol (optRTy opt b.toRTy)) → Rng →
      Option (SemTy (fun _ => Unit) (optRTy opt b.toRTy)) × Rng
    | false, _, rb, optRefs, r =>
        if optRefs.isEmpty then genRandValidBase resolveEnv pools rb r
        else retryPred 32 (fun rng => genRandValidBase resolveEnv pools rb rng)
          (PredRef.allValidAt resolveEnv optRefs) r
    | true, _, rb, optRefs, r =>
        let drawOpt rng :=
          let (pick, rng1) := rng.nextNat 4
          if pick == 0 then (some (.inr false), rng1)
          else
            let (v?, rng2) := genRandValidBase resolveEnv pools rb rng1
            (v?.map .inl, rng2)
        if optRefs.isEmpty then drawOpt r
        else retryPred 32 drawOpt (PredRef.allValidAt resolveEnv optRefs) r
  termination_by _ b _ _ _ => (sizeOf b, 1)
end

private structure ParamPool (d : DataTy) where
  bPool   : List (SemTy (fun _ => Unit) d.toRTy)
  rPool?  : Option (Array (SemTy (fun _ => Unit) d.toRTy))

private def buildSingleParamPool {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
    (pools : GenPools) (perParam : Nat) {d : DataTy} (pRef : RefOf pol d) (r : Rng) :
    ParamPool d × Rng :=
  if !pRef.hasRefs then
    ({ bPool := boundaryOptVals none pools perParam d.opt d.base, rPool? := none }, r)
  else
    let keyOf := optBaseValKey d.opt d.base
    let rawBVals := validBoundaryOptVals resolveEnv pools (max 24 perParam) d.opt pRef.base pRef.optRefs
    let bVals := dedupByKey keyOf (rawBVals.filter (pRef.validAt resolveEnv))
    let rec drawPool (steps target : Nat) (rng : Rng)
        (seen : Std.HashSet String) (acc : List (SemTy (fun _ => Unit) d.toRTy)) :
        List (SemTy (fun _ => Unit) d.toRTy) × Rng :=
      match steps with
      | 0 => (acc.reverse, rng)
      | n + 1 =>
          if acc.length ≥ target then (acc.reverse, rng)
          else
            let (v?, rng') := genRandValidOpt resolveEnv pools d.opt pRef.base pRef.optRefs rng
            match v? with
            | some v =>
                if pRef.validAt resolveEnv v then
                  let k := keyOf v
                  if seen.contains k then drawPool n target rng' seen acc
                  else drawPool n target rng' (seen.insert k) (v :: acc)
                else drawPool n target rng' seen acc
            | none => drawPool n target rng' seen acc
    let (rVals, r') := drawPool 96 64 r {} []
    let bPool := (dedupByKey keyOf (bVals ++ rVals)).take perParam
    let rPool := (dedupByKey keyOf (rVals ++ bVals)).toArray
    ({ bPool := bPool, rPool? := some rPool }, r')

private inductive ParamPools : List DataTy → Type where
  | nil  : ParamPools []
  | cons : {d : DataTy} → {ds : List DataTy} → ParamPool d → ParamPools ds → ParamPools (d :: ds)

private def buildAllParamPools {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
    (pools : GenPools) (perParam : Nat) :
    ∀ {ps : List DataTy}, RefParams pol ps → Rng → ParamPools ps × Rng
  | [], .nil, r => (.nil, r)
  | _ :: _, .cons pRef rest, r =>
      let (p, r1) := buildSingleParamPool resolveEnv pools perParam pRef r
      let (ps', r2) := buildAllParamPools resolveEnv pools perParam rest r1
      (.cons p ps', r2)

private def boundaryEnvsFromPools (maxCombos : Nat) :
    ∀ {ps : List DataTy}, ParamPools ps → List (SemEnv (fun _ => Unit) (ps.map DataTy.toRTy))
  | [], .nil => [()]
  | [_], .cons p .nil => (p.bPool.take maxCombos).map fun v => (v, ())
  | _ :: _ :: _, .cons p rest =>
      let rs := boundaryEnvsFromPools maxCombos rest
      cartesianCap maxCombos Prod.mk p.bPool rs

private def drawRandEnvFromPools (pools : GenPools) :
    ∀ {ps : List DataTy}, ParamPools ps → Rng →
    Option (SemEnv (fun _ => Unit) (ps.map DataTy.toRTy)) × Rng
  | [], .nil, r => (some (), r)
  | d :: _, .cons p rest, r =>
      let (v?, r1) :=
        match p.rPool? with
        | none =>
            let (v, r') := genRandOptVal pools d.opt d.base r
            (some v, r')
        | some arr =>
            if arr.size == 0 then (none, r)
            else
              let (idx, r') := r.nextNat arr.size
              (arr[idx]?, r')
      match v? with
      | none => (none, r1)
      | some v =>
          let (env?, r2) := drawRandEnvFromPools pools rest r1
          (env?.map fun env => (v, env), r2)

private def genRandEnvsFromPools (pools : GenPools) {ps : List DataTy} (pp : ParamPools ps)
    (count : Nat) (r : Rng) : List (SemEnv (fun _ => Unit) (ps.map DataTy.toRTy)) :=
  let rec go (k : Nat) (rng : Rng) (acc : List (SemEnv (fun _ => Unit) (ps.map DataTy.toRTy))) :
      List (SemEnv (fun _ => Unit) (ps.map DataTy.toRTy)) :=
    match k with
    | 0 => acc.reverse
    | n + 1 =>
        let (env?, rng') := drawRandEnvFromPools pools pp rng
        match env? with
        | some env => go n rng' (env :: acc)
        | none     => acc.reverse
  go count r []

private def buildRefParamCands {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
    (pools : GenPools) (maxCombos maxRandTrials : Nat)
    {ps : List DataTy} (paramRefs : RefParams pol ps) (r : Rng) :
    List (SemEnv (fun _ => Unit) (ps.map DataTy.toRTy)) ×
      List (SemEnv (fun _ => Unit) (ps.map DataTy.toRTy)) :=
  if !paramRefs.hasRefs then
    (boundaryParamEnvs pools maxCombos ps, genRandParamEnvs pools ps maxRandTrials r)
  else
    let perParam := match ps.length with
      | 0 | 1 => min 16 maxCombos
      | 2     => 8
      | 3     => 5
      | _     => 4
    let (pp, r1) := buildAllParamPools resolveEnv pools perParam paramRefs r
    (boundaryEnvsFromPools maxCombos pp, genRandEnvsFromPools pools pp maxRandTrials r1)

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
    (calleeResolveEnv : PredEnvResolver)
    (calleeDepEnv : SemEnv (fun _ => Unit) depImpTys)
    (origFn : SemTy (fun _ => Unit) sig.toRTy)
    (proposeAlts : SemEnv (fun _ => Unit) (sig.params.map DataTy.toRTy) →
      SemTy (fun _ => Unit) sig.ret.toRTy → List (SemTy (fun _ => Unit) sig.ret.toRTy)) :
    SemTy (fun _ => Unit) sig.toRTy :=
  sig.toRTy_eq_arrs.symm ▸
    curryEnv fun args =>
      let res := evalAppEnv (sig.toRTy_eq_arrs ▸ origFn) args
      if ec.paramRefs.allValidAt calleeResolveEnv args &&
          denote (ρ := fun _ => Unit) ec.req (appendEnv args calleeDepEnv) then
        match (proposeAlts args res).find? fun alt =>
            ec.retRef.validAt calleeResolveEnv alt &&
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
  private def hasUnintroducibleBrandBase (pol : BoundaryPolicy) (calleeMod : Mod) : BaseTy → Bool
    | .str | .big | .bool | .strEnum _ => false
    | .list _ e    => hasUnintroducibleBrandBase pol calleeMod e
    | .brand tag c => (!pol.canIntro tag calleeMod) || hasUnintroducibleBrandBase pol calleeMod c
    | .record fs   => hasUnintroducibleBrandFields pol calleeMod fs
    | .union _ vs  => hasUnintroducibleBrandVariants pol calleeMod vs

  private def hasUnintroducibleBrandFields (pol : BoundaryPolicy) (calleeMod : Mod) :
      List (String × Bool × BaseTy) → Bool
    | [] => false
    | (_, _, b) :: rest =>
        hasUnintroducibleBrandBase pol calleeMod b || hasUnintroducibleBrandFields pol calleeMod rest

  private def hasUnintroducibleBrandVariants (pol : BoundaryPolicy) (calleeMod : Mod) :
      List (String × List (String × Bool × BaseTy)) → Bool
    | [] => false
    | (_, fs) :: rest =>
        hasUnintroducibleBrandFields pol calleeMod fs || hasUnintroducibleBrandVariants pol calleeMod rest
end

mutual
  private def collectArgBrandsBase (pol : BoundaryPolicy) (calleeMod : Mod) :
      (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → ArgBrandPool
    | .str, _ | .big, _ | .bool, _ | .strEnum _, _ => []
    | .list opt b, xs => collectArgBrandsList pol calleeMod opt b xs
    | .brand tag c, v =>
        let self : ArgBrandPool := [⟨.brand tag c, v⟩]
        if pol.canElim tag calleeMod then
          self ++ collectArgBrandsBase pol calleeMod c v
        else
          self
    | .record fs, v   => collectArgBrandsFields pol calleeMod fs v
    | .union _ vs, v  => collectArgBrandsVariants pol calleeMod vs v

  private def collectArgBrandsFields (pol : BoundaryPolicy) (calleeMod : Mod) :
      (fs : List (String × Bool × BaseTy)) → SemTy (fun _ => Unit) (fieldsToRTy fs) → ArgBrandPool
    | [], () => []
    | (_, opt, b) :: rest, (v, r) =>
        collectArgBrandsOpt pol calleeMod opt b v ++ collectArgBrandsFields pol calleeMod rest r

  private def collectArgBrandsVariants (pol : BoundaryPolicy) (calleeMod : Mod) :
      (vs : List (String × List (String × Bool × BaseTy))) →
      SemTy (fun _ => Unit) (variantsToRTy vs) → ArgBrandPool
    | [], () => []
    | [(_, fs)], v => collectArgBrandsFields pol calleeMod fs v
    | (_, fs) :: _ :: _, .inl v => collectArgBrandsFields pol calleeMod fs v
    | _ :: v :: rest, .inr r => collectArgBrandsVariants pol calleeMod (v :: rest) r

  private def collectArgBrandsOpt (pol : BoundaryPolicy) (calleeMod : Mod) :
      (opt : Bool) → (b : BaseTy) → SemTy (fun _ => Unit) (optRTy opt b.toRTy) → ArgBrandPool
    | false, b, v      => collectArgBrandsBase pol calleeMod b v
    | true,  b, .inl x => collectArgBrandsBase pol calleeMod b x
    | true,  _, .inr _ => []

  private def collectArgBrandsList (pol : BoundaryPolicy) (calleeMod : Mod) (opt : Bool) (b : BaseTy) :
      List (SemTy (fun _ => Unit) (optRTy opt b.toRTy)) → ArgBrandPool
    | []        => []
    | x :: rest => collectArgBrandsOpt pol calleeMod opt b x ++ collectArgBrandsList pol calleeMod opt b rest
end

private def collectArgBrandsEnv (pol : BoundaryPolicy) (calleeMod : Mod) :
    (tys : List DataTy) → SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → ArgBrandPool
  | [],      ()       => []
  | t :: ts, (v, env) =>
      collectArgBrandsOpt pol calleeMod t.opt t.base v ++ collectArgBrandsEnv pol calleeMod ts env

mutual
  /-- Policy-aware value perturbation for Abstract Mode callee return mutations:
      never forges/perturbs carriers of unintroducible `.brand tag c` types. -/
  private def abstractPerturbBaseVal (pol : BoundaryPolicy) (calleeMod : Mod)
      (argBrands : ArgBrandPool) (pools : GenPools) :
      (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → List (SemTy (fun _ => Unit) b.toRTy)
    | .str,       (s : String) =>
        (dedupKeepFirst (α := String) ([s ++ "!", "", "a", "__mutated__"] ++ pools.strs.toList.take 6) : List String)
    | .big,       (n : Int)    =>
        (dedupKeepFirst (α := Int) [n + 1, n - 1, n + 2, n - 2, n + 10, n - 10, n + 1000, n - 1000, -n, 0] : List Int)
    | .bool,      (b : Bool)   => ([!b] : List Bool)
    | .strEnum ls, v           =>
        let curTag := strEnumTagVal ls v
        (allStrEnumVals ls).filter fun alt => strEnumTagVal ls alt != curTag
    | .list opt b, xs          =>
        match xs with
        | [] =>
            (boundaryOptVals (some (pol, calleeMod, argBrands)) pools 4 opt b).map fun x => [x]
        | x :: rest =>
            let headPerturbs := (abstractPerturbOptVal pol calleeMod argBrands pools opt b x).take 3 |>.map (· :: rest)
            [rest, [], x :: x :: rest] ++ headPerturbs
    | .brand tag c, v =>
        if pol.canIntro tag calleeMod then
          abstractPerturbBaseVal pol calleeMod argBrands pools c v
        else
          lookupArgBrands argBrands (.brand tag c)
    | .record fs, v            => abstractPerturbFieldsVal pol calleeMod argBrands pools fs v
    | .union _ vs, v           => abstractPerturbVariantsVal pol calleeMod argBrands pools vs v

  private def abstractPerturbFieldsVal (pol : BoundaryPolicy) (calleeMod : Mod)
      (argBrands : ArgBrandPool) (pools : GenPools) :
      (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → List (SemTy (fun _ => Unit) (fieldsToRTy fs))
    | [], () => []
    | (_, opt, b) :: rest, (v, r) =>
        let headAlts := (abstractPerturbOptVal pol calleeMod argBrands pools opt b v).take 4 |>.map fun v' => (v', r)
        let tailAlts := (abstractPerturbFieldsVal pol calleeMod argBrands pools rest r).take 4 |>.map fun r' => (v, r')
        headAlts ++ tailAlts

  private def abstractPerturbVariantsVal (pol : BoundaryPolicy) (calleeMod : Mod)
      (argBrands : ArgBrandPool) (pools : GenPools) :
      (vs : List (String × List (String × Bool × BaseTy))) →
      SemTy (fun _ => Unit) (variantsToRTy vs) → List (SemTy (fun _ => Unit) (variantsToRTy vs))
    | [], () => []
    | [(_, fs)], v => abstractPerturbFieldsVal pol calleeMod argBrands pools fs v
    | (_, fs) :: _ :: _, .inl v =>
        (abstractPerturbFieldsVal pol calleeMod argBrands pools fs v).map Sum.inl
    | _ :: v :: rest, .inr r =>
        (abstractPerturbVariantsVal pol calleeMod argBrands pools (v :: rest) r).map Sum.inr

  private def abstractPerturbOptVal (pol : BoundaryPolicy) (calleeMod : Mod)
      (argBrands : ArgBrandPool) (pools : GenPools) :
      (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → List (SemTy (fun _ => Unit) (optRTy opt b.toRTy))
    | false, b, v      => abstractPerturbBaseVal pol calleeMod argBrands pools b v
    | true,  b, .inl x => .inr false :: (abstractPerturbBaseVal pol calleeMod argBrands pools b x).map .inl
    | true,  b, .inr _ => (boundaryBaseVals (some (pol, calleeMod, argBrands)) pools 6 b).map .inl
end

private def abstractPerturbDataVal (pol : BoundaryPolicy) (calleeMod : Mod)
    (argBrands : ArgBrandPool) (pools : GenPools) (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) :
    List (SemTy (fun _ => Unit) d.toRTy) :=
  abstractPerturbOptVal pol calleeMod argBrands pools d.opt d.base v

private def runAbstractCheckForCallee (p : VerifiedProject) (i depIdx : Fin p.numMods)
    (paramNames : List String) (paramTys : List DataTy)
    (checkWit : SemEnv (fun _ => Unit) (p.dag.impl i).impTys →
      SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (oblPools : ScrapedPools)
    (validSamples : List (SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy)))
    (calleeName : String) (calleeSig : FnSig)
    (calleeEc : ExportContract p.pol (p.dag.impl depIdx).surface.modName (p.dag.impl depIdx).impTys calleeSig) :
    Option (String × String) :=
  let depCm := p.dag.impl depIdx
  let depModName := depCm.surface.modName
  let depEnv := p.evalDepEnv depIdx
  let calleeResolveEnv := p.resolvePredEnv depIdx
  let calleePools :=
    (((scrapeTerm calleeEc.req).append (scrapeTerm calleeEc.ens)).append
      (scrapeRefParams calleeEc.paramRefs)).append (scrapeRefOf calleeEc.retRef)
  let baseOblPools := oblPools.append calleePools
  -- Phase 1: Exact constant overrides per sample (ONLY when return type contains no unintroducible
  -- Brand/Opaque/Secret, so Phase 1 never forges a brand outside its owner module).
  let phase1 : Option (String × String) :=
    if hasUnintroducibleBrandBase p.pol depModName calleeSig.ret.base then
      none
    else
      validSamples.findSome? fun γ =>
        let sPools := buildAbstractPools (extractParamPools paramTys γ) baseOblPools
        let cands := boundaryDataVals (some (p.pol, depModName, [])) sPools 24 calleeSig.ret
        cands.findSome? fun c =>
          let mutExpVal := replaceExportFn calleeName calleeSig
            (fun origFn => wrapContractedFn calleeEc calleeResolveEnv depEnv origFn (fun _ _ => [c]))
            depCm.surface.exports (p.eval depIdx)
          match buildMutatedDepEnv p i depIdx mutExpVal with
          | none => none
          | some mutDepEnv =>
              if checkWit mutDepEnv γ then
                let cex := prettyParamEnv paramNames paramTys γ
                let detail :=
                  s!"callee '{depModName}.{calleeName}' returned {prettyDataVal calleeSig.ret c} (allowed by its ensures) which violated caller obligation"
                some (cex, detail)
              else none
  match phase1 with
  | some hit => some hit
  | none =>
      -- Phase 2: Relative perturbations & arg-derived brand selections (strictly `[P]`-parametric)
      let pPools := buildGenPools baseOblPools
      let pickIndices : List Nat := [0, 1, 2, 3]
      pickIndices.findSome? fun pickIdx =>
        let mutExpVal := replaceExportFn calleeName calleeSig
          (fun origFn => wrapContractedFn calleeEc calleeResolveEnv depEnv origFn fun args res =>
            let argBrands := collectArgBrandsEnv p.pol depModName calleeSig.params args
            let argPools := buildAbstractPools (extractParamPools calleeSig.params args) baseOblPools
            let rawAlts :=
              (abstractPerturbDataVal p.pol depModName argBrands pPools calleeSig.ret res) ++
              (boundaryDataVals (some (p.pol, depModName, argBrands)) argPools 8 calleeSig.ret)
            let diffAlts := rawAlts.filter (fun alt => !dataValEq calleeSig.ret alt res)
            let validAlts := diffAlts.filter (fun alt =>
              calleeEc.retRef.validAt calleeResolveEnv alt &&
              denote (ρ := fun _ => Unit) calleeEc.ens (alt, appendEnv args depEnv))
            match validAlts[pickIdx]? with
            | some chosen => [chosen]
            | none        => [])
          depCm.surface.exports (p.eval depIdx)
        match buildMutatedDepEnv p i depIdx mutExpVal with
        | none => none
        | some mutDepEnv =>
            validSamples.findSome? fun γ =>
              if checkWit mutDepEnv γ then
                let cex := prettyParamEnv paramNames paramTys γ
                let detail :=
                  s!"callee '{depModName}.{calleeName}' returned a contract-valid alternative value (allowed by its ensures) which violated caller obligation"
                some (cex, detail)
              else none

private def runAbstractMode (p : VerifiedProject) (i : Fin p.numMods)
    (paramNames : List String) (paramTys : List DataTy)
    (calleeDepIdx? : Option (Nat × String))
    (checkWit : SemEnv (fun _ => Unit) (p.dag.impl i).impTys →
      SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (oblPools : ScrapedPools)
    (validSamples : List (SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy))) :
    Option (String × String) :=
  let deps : List (Fin p.numMods) := p.dag.deps i
  -- Prioritize the direct calleeDepIdx? if recorded, then scan all remaining upstream deps
  let orderedDeps : List (Fin p.numMods) :=
    match calleeDepIdx? with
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
      match calleeDepIdx? with
      | some (targetIdx, targetName) =>
          if depIdx.val == targetIdx then
            nonTrivContracts.filter (fun entry => entry.1 == targetName) ++
              nonTrivContracts.filter (fun entry => entry.1 != targetName)
          else nonTrivContracts
      | none => nonTrivContracts
    orderedContracts.findSome? fun entry =>
      runAbstractCheckForCallee p i depIdx paramNames paramTys checkWit oblPools validSamples
        entry.1 entry.2.1 entry.2.2

/-! ## 6. Per-Obligation Pipeline & DAG Graded Evidence Propagation -/

private def runConcretePhase {tys : List DataTy}
    (evalReach : SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → Bool)
    (checkWitness : SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → Bool)
    (paramNames : List String)
    (sampleCap : Nat)
    (trials valid : Nat)
    (seen : Std.HashSet String)
    (samplesRev : List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy))) :
    List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy)) →
    Except (Nat × Nat × String)
      (Nat × Nat × Std.HashSet String × List (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy)))
  | [] => .ok (trials, valid, seen, samplesRev)
  | γ :: rest =>
      let trials' := trials + 1
      if !evalReach γ then
        runConcretePhase evalReach checkWitness paramNames sampleCap trials' valid seen samplesRev rest
      else
        let key := paramEnvKey tys γ
        let isNew := !seen.contains key
        let seen' := if isNew then seen.insert key else seen
        let valid' := if isNew then valid + 1 else valid
        if checkWitness γ then
          .error (trials', valid', prettyParamEnv paramNames tys γ)
        else
          let samplesRev' :=
            if isNew && samplesRev.length < sampleCap then γ :: samplesRev else samplesRev
          runConcretePhase evalReach checkWitness paramNames sampleCap trials' valid' seen' samplesRev' rest

private def runConcreteAndAbstract (p : VerifiedProject) (i : Fin p.numMods) (oblIdx : Nat)
    (kind fnName : String) (calleeMod? calleeName? : Option String)
    (paramNames : List String) (paramTys : List DataTy)
    (paramRefs : RefParams p.pol paramTys)
    (calleeDepIdx? : Option (Nat × String))
    (oblPools projectPools : ScrapedPools)
    (evalReach : SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (checkConcrete : SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (checkScoped : SemEnv (fun _ => Unit) (p.dag.impl i).impTys →
      SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (maxRandTrials : Nat := 256) (minValid : Nat := 16) : OblCheckResult :=
  let resolveEnv := p.resolvePredEnv i
  let genPools := buildGenPools oblPools projectPools
  let rng := seedOf (p.dag.impl i).surface.modName fnName oblIdx
  let (boundaryCands, randCands) :=
    buildRefParamCands resolveEnv genPools 64 maxRandTrials paramRefs rng
  let concreteRes := do
    -- Phase A: up to 16 distinct boundary valid samples (checking all boundary candidates)
    let (t1, v1, seen1, bSamplesRev) ←
      runConcretePhase evalReach checkConcrete paramNames 16 0 0 {} [] boundaryCands
    -- Phase B: at least 16 distinct random valid samples (never starved by boundary candidates)
    let randCap := 32 - bSamplesRev.length
    let (t2, v2, _, rSamplesRev) ←
      runConcretePhase evalReach checkConcrete paramNames randCap t1 v1 seen1 [] randCands
    pure (t2, v2, bSamplesRev.reverse ++ rSamplesRev.reverse)
  match concreteRes with
  | .error (trials, valid, cex) =>
      -- Certified by `Verify.Witness.{checkProjectWitness, checkCallWitness}` (`¬ holds`): `[P]`
      { kind := kind, fnName := fnName, calleeMod := calleeMod?, calleeName := calleeName?,
        verdict := .refuted, stratum := .platform,
        trials := trials, valid := valid, counterexample := some cex }
  | .ok (trials, valid, validSamples) =>
      if valid < minValid then
        -- Vacuous/sparse precondition (< minValid distinct reaching inputs): `[E]` (never `[T]`)
        { kind := kind, fnName := fnName, calleeMod := calleeMod?, calleeName := calleeName?,
          verdict := .vacuous, stratum := .external,
          trials := trials, valid := valid }
      else
        -- Step 3: Abstract Mode (undocumented implementation dependency detector)
        match runAbstractMode p i paramNames paramTys calleeDepIdx? checkScoped (oblPools.append projectPools) validSamples with
        | some (cex, detail) =>
            { kind := kind, fnName := fnName, calleeMod := calleeMod?, calleeName := calleeName?,
              verdict := .abstractFail, stratum := .testing,
              trials := trials, valid := valid,
              counterexample := some cex, abstractDetail := some detail }
        | none =>
            -- Step 4: Passed Concrete + Abstract PBT → `[T]` TESTED
            { kind := kind, fnName := fnName, calleeMod := calleeMod?, calleeName := calleeName?,
              verdict := .tested, stratum := .testing,
              trials := trials, valid := valid }

private def checkOblPipeline (p : VerifiedProject) (i : Fin p.numMods) (oblIdx : Nat)
    (kind fnName : String) (calleeMod? calleeName? : Option String)
    (paramNames : List String) (paramTys : List DataTy)
    (paramRefs : RefParams p.pol paramTys)
    (calleeHint? : Option (Nat × String))
    (outcome : DischargeOutcome (paramTys.map DataTy.toRTy))
    (oblPools : Unit → ScrapedPools)
    (projectPools : Unit → ScrapedPools)
    (evalReach : SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (checkConcrete : SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (checkScoped : SemEnv (fun _ => Unit) (p.dag.impl i).impTys →
      SemEnv (fun _ => Unit) (paramTys.map DataTy.toRTy) → Bool)
    (maxRandTrials : Nat := 256) (minValid : Nat := 16) : OblCheckResult :=
  match outcome with
  | .proved =>
      { kind := kind, fnName := fnName, calleeMod := calleeMod?, calleeName := calleeName?,
        verdict := .proved, stratum := .platform, frameCertified := true, trials := 0, valid := 0 }
  | .refuted witness =>
      { kind := kind, fnName := fnName, calleeMod := calleeMod?, calleeName := calleeName?,
        verdict := .refuted, stratum := .platform, trials := 1, valid := 1,
        counterexample := some (prettyParamEnv paramNames paramTys witness) }
  | .vacuous =>
      { kind := kind, fnName := fnName, calleeMod := calleeMod?, calleeName := calleeName?,
        verdict := .vacuous, stratum := .external, trials := 0, valid := 0 }
  | .unknown =>
      runConcreteAndAbstract p i oblIdx kind fnName calleeMod? calleeName?
        paramNames paramTys paramRefs calleeHint? (oblPools ()) (projectPools ())
        evalReach checkConcrete checkScoped maxRandTrials minValid

private def quickRefBoundaryEnvs {pol : BoundaryPolicy} (resolveEnv : PredEnvResolver)
    (pools : GenPools) (perParam maxCombos : Nat) :
    ∀ {ps : List DataTy}, RefParams pol ps →
    List (SemEnv (fun _ => Unit) (ps.map DataTy.toRTy))
  | [], .nil => [()]
  | [d], .cons pRef .nil =>
      let bVals := (validBoundaryOptVals resolveEnv pools (max 16 perParam) d.opt pRef.base pRef.optRefs).filter
        (pRef.validAt resolveEnv)
      (bVals.take maxCombos).map fun v => (v, ())
  | d :: _ :: _, .cons pRef rest =>
      let bVals := (validBoundaryOptVals resolveEnv pools (max 16 perParam) d.opt pRef.base pRef.optRefs).filter
        (pRef.validAt resolveEnv)
      let rs := quickRefBoundaryEnvs resolveEnv pools perParam maxCombos rest
      cartesianCap maxCombos Prod.mk (bVals.take perParam) rs

/-- Fast single-witness search for `ensures` non-vacuity certification — stops at the very first
    concrete reaching candidate. -/
private def findReachWitness {tys : List DataTy} (p : VerifiedProject) (i : Fin p.numMods)
    (oblIdx : Nat) (fnName : String) (paramRefs : RefParams p.pol tys)
    (oblPools projectPools : ScrapedPools)
    (evalReach : SemEnv (fun _ => Unit) (tys.map DataTy.toRTy) → Bool)
    (maxRandTrials : Nat) :
    Option (SemEnv (fun _ => Unit) (tys.map DataTy.toRTy)) :=
  let resolveEnv := p.resolvePredEnv i
  let genPools := buildGenPools oblPools projectPools
  let rng := seedOf (p.dag.impl i).surface.modName fnName oblIdx
  if !paramRefs.hasRefs then
    match (boundaryParamEnvs genPools 64 tys).find? evalReach with
    | some w => some w
    | none   => (genRandParamEnvs genPools tys maxRandTrials rng).find? evalReach
  else
    let perParam := match tys.length with
      | 0 | 1 => min 16 64
      | 2     => 8
      | 3     => 5
      | _     => 4
    match (quickRefBoundaryEnvs resolveEnv genPools perParam 64 paramRefs).find? evalReach with
    | some w => some w
    | none =>
        let (pp, r1) := buildAllParamPools resolveEnv genPools perParam paramRefs rng
        match (boundaryEnvsFromPools 64 pp).find? evalReach with
        | some w => some w
        | none   => (genRandEnvsFromPools genPools pp maxRandTrials r1).find? evalReach

def checkModObl (p : VerifiedProject) (i : Fin p.numMods) (oblIdx : Nat)
    (mobl : ModObl p.pol (p.dag.impl i).impTys)
    (projectPools : ScrapedPools := {})
    (maxRandTrials : Nat := 256) (minValid : Nat := 16)
    (symTbl? : Option (ProjectSymTable p) := none)
    (agTbl? : Option (Unit → ProjectSymTable p) := none) : OblCheckResult :=
  let depEnv := p.evalDepEnv i
  let resolveEnv := p.resolvePredEnv i
  let oblPoolsThunk : Unit → ScrapedPools := fun () =>
    ((scrapePath mobl.obl.path).append (scrapeTerm mobl.obl.check)).append
      (scrapeRefParams mobl.paramRefs)
  let evalReach : SemEnv (fun _ => Unit) (mobl.paramTys.map DataTy.toRTy) → Bool :=
    fun γ => mobl.paramRefs.allValidAt resolveEnv γ &&
      (evalPath (ρ := fun _ => Unit) mobl.obl.path
        (appendEnv (mobl.hParamΓ.symm ▸ γ) depEnv)).isSome
  let checkScoped := fun mutDepEnv γ =>
    checkScopedWitness p i mobl (p.resolvePredEnvWithSelf i mutDepEnv) mutDepEnv γ
  let outcome0 := dischargeEnsures p i mobl
  let res : OblCheckResult :=
    match outcome0 with
    | .proved | .refuted _ | .vacuous =>
        checkOblPipeline p i oblIdx "ensures" mobl.fnName none none
          mobl.paramNames mobl.paramTys mobl.paramRefs none
          outcome0 oblPoolsThunk (fun () => projectPools)
          evalReach (checkProjectWitness p i mobl) checkScoped maxRandTrials minValid
    | .unknown =>
        let symTbl := match symTbl? with
          | some tbl => tbl
          | none     => buildModularSymTable p
        if arithDischargeEnsuresWithTable p symTbl i mobl then
          let oblPools := oblPoolsThunk ()
          let reachWitness? :=
            findReachWitness p i oblIdx mobl.fnName mobl.paramRefs
              oblPools projectPools evalReach maxRandTrials
          match arithCertifyEnsuresWithTable p symTbl i mobl reachWitness? with
          | .proved =>
              { kind := "ensures", fnName := mobl.fnName, calleeMod := none, calleeName := none,
                verdict := .proved, stratum := .platform, frameCertified := true, trials := 0, valid := 0 }
          | _ =>
              runConcreteAndAbstract p i oblIdx "ensures" mobl.fnName none none
                mobl.paramNames mobl.paramTys mobl.paramRefs none oblPools projectPools
                evalReach (checkProjectWitness p i mobl) checkScoped maxRandTrials minValid
        else
          -- Stage 2 (conditional Assume–Guarantee over upstream `[T]` contracts, NEVER `[E]`/`REFUTED`):
          -- marks `verdict := .tested, stratum := .testing, frameCertified := false` so NEITHER the
          -- obligation line NOR the claim grade can ever appear as `[P]`!
          let agCert? : Option OblCheckResult :=
            match agTbl? with
            | none => none
            | some mkAgTbl =>
                let agTbl := mkAgTbl ()
                if arithDischargeEnsuresWithTable p agTbl i mobl then
                  let oblPools := oblPoolsThunk ()
                  let reachWitness? :=
                    findReachWitness p i oblIdx mobl.fnName mobl.paramRefs
                      oblPools projectPools evalReach maxRandTrials
                  match arithCertifyEnsuresWithTable p agTbl i mobl reachWitness? with
                  | .proved =>
                      some { kind := "ensures", fnName := mobl.fnName, calleeMod := none, calleeName := none,
                             verdict := .tested, stratum := .testing, frameCertified := false,
                             trials := 0, valid := 0 }
                  | _ => none
                else none
          match agCert? with
          | some r => r
          | none =>
              runConcreteAndAbstract p i oblIdx "ensures" mobl.fnName none none
                mobl.paramNames mobl.paramTys mobl.paramRefs none (oblPoolsThunk ()) projectPools
                evalReach (checkProjectWitness p i mobl) checkScoped maxRandTrials minValid
  { res with spanLine := mobl.spanLine, spanCol := mobl.spanCol }

def checkCallObl (p : VerifiedProject) (i : Fin p.numMods) (oblIdx : Nat)
    (cobl : CallObl p.pol (p.dag.impl i).impTys)
    (projectPools : ScrapedPools := {})
    (maxRandTrials : Nat := 256) (minValid : Nat := 1)
    (symTbl? : Option (ProjectSymTable p) := none)
    (agTbl? : Option (Unit → ProjectSymTable p) := none) : OblCheckResult :=
  let res : OblCheckResult :=
    match p.resolveCalleeDepEnv? i cobl with
    | none =>
        { kind := cobl.kind, fnName := cobl.fnName,
          calleeMod := some cobl.calleeMod, calleeName := some cobl.calleeName,
          verdict := .refuted, stratum := .platform, trials := 1, valid := 1,
          counterexample := some "<unresolved callee dependency>" }
    | some calleeDepEnv =>
        let depEnv := p.evalDepEnv i
        let resolveEnv := p.resolvePredEnv i
        let calleeHint? := cobl.calleeDepIdx?.map (fun idx => (idx, cobl.calleeName))
        let oblPoolsThunk : Unit → ScrapedPools := fun () =>
          (((scrapePath cobl.path).append (scrapeTerm cobl.argsTerm)).append
            (scrapeTerm cobl.calleeReq)).append (scrapeRefParams cobl.paramRefs)
        let evalReach : SemEnv (fun _ => Unit) (cobl.paramTys.map DataTy.toRTy) → Bool :=
          fun γ => cobl.paramRefs.allValidAt resolveEnv γ &&
            (evalPath (ρ := fun _ => Unit) cobl.path (appendEnv γ depEnv)).isSome
        let checkScoped mutDepEnv γ :=
          let mutResolve := p.resolvePredEnvWithSelf i mutDepEnv
          match cobl.calleeDepIdx? with
          | none =>
              if hImp : (p.dag.impl i).impTys = cobl.calleeImpTys then
                checkScopedCallWitness cobl mutResolve mutDepEnv (hImp ▸ mutDepEnv) γ
              else
                checkScopedCallWitness cobl mutResolve mutDepEnv calleeDepEnv γ
          | some _ =>
              checkScopedCallWitness cobl mutResolve mutDepEnv calleeDepEnv γ
        let outcome0 := dischargeCall p i cobl
        match outcome0 with
        | .proved | .refuted _ | .vacuous =>
            checkOblPipeline p i oblIdx cobl.kind cobl.fnName (some cobl.calleeMod) (some cobl.calleeName)
              cobl.paramNames cobl.paramTys cobl.paramRefs calleeHint?
              outcome0 oblPoolsThunk (fun () => projectPools)
              evalReach (checkCallWitness p i cobl) checkScoped maxRandTrials minValid
        | .unknown =>
            let symTbl := match symTbl? with
              | some tbl => tbl
              | none     => buildModularSymTable p
            if arithDischargeCallWithTable p symTbl i cobl then
              { kind := cobl.kind, fnName := cobl.fnName,
                calleeMod := some cobl.calleeMod, calleeName := some cobl.calleeName,
                verdict := .proved, stratum := .platform, frameCertified := true, trials := 0, valid := 0 }
            else
              let agProved : Bool :=
                match agTbl? with
                | none => false
                | some mkAgTbl => arithDischargeCallWithTable p (mkAgTbl ()) i cobl
              if agProved then
                { kind := cobl.kind, fnName := cobl.fnName,
                  calleeMod := some cobl.calleeMod, calleeName := some cobl.calleeName,
                  verdict := .tested, stratum := .testing, frameCertified := false, trials := 0, valid := 0 }
              else
                runConcreteAndAbstract p i oblIdx cobl.kind cobl.fnName (some cobl.calleeMod) (some cobl.calleeName)
                  cobl.paramNames cobl.paramTys cobl.paramRefs calleeHint? (oblPoolsThunk ()) projectPools
                  evalReach (checkCallWitness p i cobl) checkScoped maxRandTrials minValid
  { res with spanLine := cobl.spanLine, spanCol := cobl.spanCol }

private def symKey (m s : String) : String :=
  m ++ "\x00" ++ s

private def pushUnvisitedSyms (xs : List (String × String))
    (visited : Std.HashSet String) (work acc : List (String × String)) :
    Std.HashSet String × List (String × String) × List (String × String) :=
  xs.foldl (fun (vis, w, a) pair =>
    let k := symKey pair.1 pair.2
    if vis.contains k then (vis, w, a)
    else (vis.insert k, pair :: w, pair :: a)) (visited, work, acc)

private def reachSymsAux
    (lookupEdges : String → String → List (String × String)) :
    Nat → List (String × String) → Std.HashSet String → List (String × String) →
    List (String × String) × Bool
  | 0, [], _, acc => (acc, false)
  | 0, _ :: _, _, acc => (acc, true)
  | _ + 1, [], _, acc => (acc, false)
  | fuel + 1, (m, s) :: rest, visited, acc =>
      let (visited', work', acc') := pushUnvisitedSyms (lookupEdges m s) visited rest acc
      reachSymsAux lookupEdges fuel work' visited' acc'

private def reachSyms
    (lookupEdges : String → String → List (String × String))
    (fuel : Nat) (selfMod selfFn : String) : List (String × String) × Bool :=
  let visited0 : Std.HashSet String := ({} : Std.HashSet String).insert (symKey selfMod selfFn)
  let (visited1, work1, acc1) := pushUnvisitedSyms (lookupEdges selfMod selfFn) visited0 [] []
  reachSymsAux lookupEdges fuel work1 visited1 acc1

private def insertSortedClaimDep {α : Type} (item : (String × String) × α) :
    List ((String × String) × α) → List ((String × String) × α)
  | [] => [item]
  | hd :: tl =>
      let lt := item.1.1 < hd.1.1 || (item.1.1 == hd.1.1 && item.1.2 < hd.1.2)
      if lt then item :: hd :: tl
      else hd :: insertSortedClaimDep item tl

private def sortClaimDepEntries {α : Type} :
    List ((String × String) × α) → List ((String × String) × α)
  | [] => []
  | hd :: tl => insertSortedClaimDep hd (sortClaimDepEntries tl)

private structure SymLocalInfo where
  modName    : String
  fnName     : String
  isEffect   : Bool
  isClaim    : Bool
  hasRecord  : Bool
  localGrade : OblVerdict
  localStrat : Stratum

private def lookupSymLocal (tbl : List SymLocalInfo) (m s : String) : Option SymLocalInfo :=
  tbl.find? fun e => e.modName == m && e.fnName == s

/-- Verify all contract obligations (`ensures` `ModObl` + unified `callRequires`/`refinement` `CallObl`)
    across `p.dag` in topological order using an incremental selective Symbolic Contract Cut table
    (`buildSelectiveSymTableStep`) that cuts ONLY upstream exports already certified `[P]` (zero
    contract assumption on any `[T]`/`[E]`/`REFUTED` export — directly instantiating
    `arithSelectivePrefix_contracts_hold` & `arithSelectivePrefix_call_sound`), while propagating
    weakest-link graded trust strata across BOTH runtime `deps` AND type-only `specDepNames` via
    `Residual.checklistStratum` and `Residual.Stratum.join`, and preserving downward non-laundering
    in the per-claim grading ledger over `fnDeps`. -/
def verifyProjectContracts (p : VerifiedProject) : Array ModPbtResult := Id.run do
  let mut symTbl : ProjectSymTable p := ⟨#[], [], 0, #[]⟩
  let mut agTbl : ProjectSymTable p := ⟨#[], [], 0, #[]⟩
  let mut hasTestedUpstream : Bool := false
  let mut certifiedProved : Array (List String) := Array.mkEmpty p.numMods
  let mut results : Array ModPbtResult := Array.mkEmpty p.numMods
  let mut symLocals : List SymLocalInfo := []
  let mut directEdges : List (String × List (String × List (String × String))) := []
  let mut graphFuel : Nat := 1
  for hIdx : idx in [0:p.numMods] do
    let i : Fin p.numMods := ⟨idx, hIdx.upper⟩
    let cm := p.dag.impl i
    let sm := cm.surface
    let modName := sm.modName
    let projectPools := scrapeTransitiveMods p i
    let agOpt : Option (Unit → ProjectSymTable p) :=
      if hasTestedUpstream then some (fun () => agTbl) else none
    let localOblResults := (cm.contracts.localObls.zipIdx).map fun (mobl, oIdx) =>
      checkModObl p i oIdx mobl projectPools (symTbl? := some symTbl) (agTbl? := agOpt)
    let callOffset := cm.contracts.localObls.length
    let callOblResults := (cm.contracts.callObls.zipIdx).map fun (cobl, cIdx) =>
      checkCallObl p i (callOffset + cIdx) cobl projectPools (symTbl? := some symTbl) (agTbl? := agOpt)
    let oblResults := localOblResults ++ callOblResults
    let localGrade := oblResults.foldl (fun g r => g.join r.verdict) .proved
    let localStratum := Residual.checklistStratum (·.stratum) oblResults
    let runtimeDeps := p.dag.deps i
    let specDepIndices : List (Fin p.numMods) :=
      (List.finRange p.numMods).filter fun j =>
        j.val < i.val && cm.contracts.specDepNames.contains (p.dag.impl j).surface.modName
    let allDepIndices := (runtimeDeps ++ specDepIndices).foldl (fun acc j =>
      if acc.contains j then acc else j :: acc) []
    let depResults := allDepIndices.filterMap fun dep => results[dep.val]?
    let modGrade := depResults.foldl (fun g d => g.join d.grade) localGrade
    let modStratum := localStratum.join (Residual.checklistStratum (·.stratum) depResults)

    -- Collect direct per-symbol edges for this module (`fnDeps` + `callObls` fallback)
    let exportedPureFns : List String := sm.exports.filterMap fun (n, s) =>
      match s with | .fn _ => some n | .val _ => none
    let effFnNames : List String := cm.effFns.map (·.fnName)
    let exportedEffFnNames : List String := (cm.effFns.filter (·.isExported)).map (·.fnName)
    let modSymOrder : List String := dedupKeepFirst
      (sm.fnDeps.map (·.1) ++ exportedPureFns ++ effFnNames ++ oblResults.map (·.fnName))
    let modEdgeList : List (String × List (String × String)) := modSymOrder.map fun fnName =>
      let fromSurface := (sm.fnDeps.find? (fun e => e.1 == fnName)).map (·.2) |>.getD []
      let fromCallObls := (cm.contracts.callObls.filter (fun c => c.fnName == fnName)).map fun c =>
        (c.calleeMod, c.calleeName)
      let merged := dedupKeepFirst ((fromSurface ++ fromCallObls).filter fun pair =>
        !(pair.1 == modName && pair.2 == fnName))
      (fnName, merged)
    directEdges := (modName, modEdgeList) :: directEdges
    graphFuel := graphFuel + 1 + modEdgeList.foldl (fun acc (_, ds) => acc + 1 + ds.length) 0

    -- Record local grade/stratum for every symbol declared in this module
    for fnName in modSymOrder do
      let fnObls := oblResults.filter (fun o => o.fnName == fnName)
      let fnLocalGrade := fnObls.foldl (fun g r => g.join r.verdict) .proved
      let fnLocalStrat := Residual.checklistStratum (·.stratum) fnObls
      let isEff := effFnNames.contains fnName
      let isExpPure := exportedPureFns.contains fnName
      let hasExplicitContract := cm.contracts.exportContracts.any fun (n, ⟨_, ec⟩) =>
        n == fnName && (!ec.req.isLitTrue || !ec.ens.isLitTrue || ec.retRef.hasRefs)
      let isExpPureClaim := isExpPure && (!fnObls.isEmpty || hasExplicitContract)
      let isExpEffClaim := exportedEffFnNames.contains fnName
      let isClaim := isExpPureClaim || isExpEffClaim
      let hasRecord := isClaim || !fnObls.isEmpty || isEff
      symLocals := {
        modName    := modName
        fnName     := fnName
        isEffect   := isEff
        isClaim    := isClaim
        hasRecord  := hasRecord
        localGrade := fnLocalGrade
        localStrat := fnLocalStrat
      } :: symLocals

    let lookupEdges (m s : String) : List (String × String) :=
      match directEdges.find? (fun e => e.1 == m) with
      | none => []
      | some (_, edges) =>
          match edges.find? (fun p => p.1 == s) with
          | some (_, ds) => ds
          | none         => []

    let evalEffective (m s : String) : OblVerdict × Stratum :=
      let (lg, ls) := match lookupSymLocal symLocals m s with
        | some info => (info.localGrade, info.localStrat)
        | none      => (.proved, .platform)
      let (reached, exhausted) := reachSyms lookupEdges graphFuel m s
      let (g0, st0) := if exhausted then (lg.join .tested, ls.join .testing) else (lg, ls)
      reached.foldl (fun (g, st) (rm, rs) =>
        match lookupSymLocal symLocals rm rs with
        | some info => (g.join info.localGrade, st.join info.localStrat)
        | none      => (g, st)) (g0, st0)

    -- Compute per-claim ledger for every exported pure claim and exported Eff function in declaration order
    let mut modClaims : List ClaimCheckResult := []
    for fnName in modSymOrder do
      match lookupSymLocal symLocals modName fnName with
      | some info =>
          if info.isClaim then
            let fnObls := oblResults.filter (fun o => o.fnName == fnName)
            let (reached, exhausted) := reachSyms lookupEdges graphFuel modName fnName
            let recordedDeps := reached.filterMap fun (dm, ds) =>
              match lookupSymLocal symLocals dm ds with
              | some dInfo =>
                  if dInfo.hasRecord then
                    some ((dm, ds), evalEffective dm ds)
                  else none
              | none => none
            let sortedDeps := sortClaimDepEntries recordedDeps
            let depReports : List ClaimDepReport := sortedDeps.map fun ((dm, ds), (_, dStrat)) => {
              modName := dm
              fnName  := ds
              stratum := dStrat
            }
            let allOblsFrameCert := fnObls.all (fun o => o.frameCertified)
            let baseGrade := if exhausted then info.localGrade.join .tested else info.localGrade
            let baseStrat := if exhausted then info.localStrat.join .testing else info.localStrat
            let rawGrade := sortedDeps.foldl (fun g (_, (dg, _)) => g.join dg) baseGrade
            let rawStratum := baseStrat.join
              (Residual.checklistStratum (fun e => e.2.2) sortedDeps)
            -- Hard selective-frame non-laundering gate (ZERO trust in Frontend `fnDeps`!):
            -- Any obligation that needed Stage-2 conditional A-G over a `[T]` callee (`!frameCertified`)
            -- can NEVER yield a claim-level `[P]` verdict!
            let claimGrade := if allOblsFrameCert then rawGrade else rawGrade.join .tested
            let claimStratum := if allOblsFrameCert then rawStratum else rawStratum.join .testing
            let frameCert := allOblsFrameCert && claimGrade == .proved && claimStratum == .platform
            let provedCount := (fnObls.filter (fun o => o.verdict == .proved)).length
            let testedCount := (fnObls.filter (fun o => o.verdict == .tested)).length
            let vacuousCount := (fnObls.filter (fun o => o.verdict == .vacuous)).length
            let refutedCount := (fnObls.filter (fun o =>
              o.verdict == .refuted || o.verdict == .abstractFail)).length
            modClaims := modClaims ++ [{
              fnName         := fnName
              isEffect       := info.isEffect
              localGrade     := info.localGrade
              localStratum   := info.localStrat
              deps           := depReports
              grade          := claimGrade
              stratum        := claimStratum
              frameCertified := frameCert
              oblCount       := fnObls.length
              provedCount    := provedCount
              testedCount    := testedCount
              vacuousCount   := vacuousCount
              refutedCount   := refutedCount
            }]
      | none => pure ()

    let modCertified : List String := modClaims.filterMap fun c =>
      if !c.isEffect && c.frameCertified then some c.fnName else none
    let modTested : List String := modClaims.filterMap fun c =>
      if !c.isEffect && !c.frameCertified && c.grade == .tested && c.stratum == .testing then
        some c.fnName
      else none
    certifiedProved := certifiedProved.push modCertified
    if idx + 1 < p.numMods then
      let allowCutP := fun name => modCertified.contains name
      let nextSymTbl := buildSelectiveSymTableStep p allowCutP i symTbl
      if hasTestedUpstream || !modTested.isEmpty then
        let allowCutPT := fun name => modCertified.contains name || modTested.contains name
        let prevAgTbl := if hasTestedUpstream then agTbl else symTbl
        agTbl := buildSelectiveSymTableStep p allowCutPT i prevAgTbl
        hasTestedUpstream := true
      else
        agTbl := nextSymTbl
      symTbl := nextSymTbl

    let claimCounts : ClaimCounts := modClaims.foldl (fun acc c =>
      match c.grade with
      | .proved                    => { acc with proved  := acc.proved + 1 }
      | .tested                    => { acc with tested  := acc.tested + 1 }
      | .vacuous                   => { acc with vacuous := acc.vacuous + 1 }
      | .abstractFail | .refuted   => { acc with refuted := acc.refuted + 1 }) {}

    results := results.push {
      modIdx      := idx
      grade       := modGrade
      stratum     := modStratum
      obligations := oblResults
      claims      := modClaims
      claimCounts := claimCounts
    }
  return results

end SoundTs
