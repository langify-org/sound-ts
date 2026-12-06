import Lean.Data.Json
import SoundTs.Model.Cert
import SoundTs.Verify.FiberLock
import SoundTs.Cli.Check

/-!
  SoundTs/Cli/Manifest.lean
  ==========================
  Deterministic IR manifest & stratified Residual Checklist Γ renderer ("print what you checked"):
  reports declared 2-bit abstract types (`Brand` `mode="transparent"`, `Opaque` `mode="opaque"`,
  unowned `Secret` tags), module exports, owner-local `.wrap` gates printed directly from
  elaborated `Residual.Term`, declared contracts, per-claim verification verdicts with
  `[P]`/`[S]`/`[T]`/`[E]` graded strata, and the stratified Residual Checklist `Γ` (`[S]` / `[T]` / `[E]`).
-/

namespace SoundTs

open Residual
open Lean (Json ToJson toJson)

/-! ## 1. Reverse-Printing Elaborated `Residual.Term` -/

def prettyRTy : RTy tsPrimSig → String
  | .int         => "int"
  | .bool        => "boolean"
  | .base .str   => "string"
  | .base .big   => "bigint"
  | .base .unit  => "undefined"
  | .tvar v      => v
  | .pair a b    => s!"({prettyRTy a} × {prettyRTy b})"
  | .sum a b     => s!"({prettyRTy a} + {prettyRTy b})"
  | .list a      => s!"readonly ({prettyRTy a})[]"
  | .arr a b     => s!"({prettyRTy a} => {prettyRTy b})"
  | .box tag a   => s!"Box<{tag}>({prettyRTy a})"

private def formatEnvTys (Γ : List (RTy tsPrimSig)) : List String :=
  (Γ.zipIdx).map fun (τ, idx) => s!"#{idx}: {prettyRTy τ}"

private def memName : ∀ {Γ : List (RTy tsPrimSig)} {τ}, Mem τ Γ → List String → String
  | _, _, .here,    n :: _  => n
  | _, _, .here,    []      => "#0"
  | _, _, .there x, _ :: ns => memName x ns
  | _, _, .there x, []      => s!"#{canonicalMemIdx x + 1}"

private def matchDepSndChain (impBase : Nat) :
    ∀ {pol : BoundaryPolicy} {m : Mod} {Γ τ}, Term tsPrimSig pol m Γ τ → Option (Nat × Nat)
  | _, _, _, _, .var x =>
      let idx := canonicalMemIdx x
      if idx ≥ impBase then some (idx - impBase, 0) else none
  | _, _, _, _, .snd e =>
      (matchDepSndChain impBase e).map fun (d, r) => (d, r + 1)
  | _, _, _, _, _ => none

private def lookupDepExport (depExports : List (String × List String)) (depOffset expIdx : Nat) :
    Option String :=
  match depExports[depOffset]? with
  | some (depMod, expNames) =>
      (expNames[expIdx]?).map fun expName => s!"{depMod}.{expName}"
  | none => none

private def isSimpleCallee {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ τ}, Term tsPrimSig pol m Γ τ → Bool
  | _, _, .var _          => true
  | _, _, .fst _          => true
  | _, _, .app (.lam _) _ => false
  | _, _, .app _ _        => true
  | _, _, _               => false

def prettyTerm {pol : BoundaryPolicy} {m : Mod} (names : List String) (depth : Nat := 0)
    (depExports : List (String × List String) := []) (impBase : Nat := names.length) :
    ∀ {Γ τ}, Term tsPrimSig pol m Γ τ → String
  | _, _, .litInt n          => toString n
  | _, _, .litBool b         => if b then "true" else "false"
  | _, _, .lit c             => c.pretty
  | _, _, .prim1 op e        => s!"({op.pretty}{prettyTerm names depth depExports impBase e})"
  | _, _, .prim2 op e₁ e₂    => s!"({prettyTerm names depth depExports impBase e₁} {op.pretty} {prettyTerm names depth depExports impBase e₂})"
  | _, _, .pred1 op _        => Empty.elim op
  | _, _, .pred2 op e₁ e₂    => s!"({prettyTerm names depth depExports impBase e₁} {op.pretty} {prettyTerm names depth depExports impBase e₂})"
  | _, _, .addInt e₁ e₂      => s!"({prettyTerm names depth depExports impBase e₁} + {prettyTerm names depth depExports impBase e₂})"
  | _, _, .eqInt e₁ e₂       => s!"({prettyTerm names depth depExports impBase e₁} === {prettyTerm names depth depExports impBase e₂})"
  | _, _, .ltInt e₁ e₂       => s!"({prettyTerm names depth depExports impBase e₁} < {prettyTerm names depth depExports impBase e₂})"
  | _, _, .var x             => memName x names
  | _, _, .pair e₁ e₂        => s!"({prettyTerm names depth depExports impBase e₁}, {prettyTerm names depth depExports impBase e₂})"
  | _, _, .fst e             =>
      match (matchDepSndChain impBase e).bind (fun (d, r) => lookupDepExport depExports d r) with
      | some qualName => qualName
      | none          => s!"fst({prettyTerm names depth depExports impBase e})"
  | _, _, .snd e             => s!"snd({prettyTerm names depth depExports impBase e})"
  | _, _, .inl e             => s!"inl({prettyTerm names depth depExports impBase e})"
  | _, _, .inr e             => s!"inr({prettyTerm names depth depExports impBase e})"
  | _, _, .caseSum e l r     =>
      let vl := s!"x{depth}"
      let vr := s!"y{depth}"
      s!"match({prettyTerm names depth depExports impBase e}, {vl} => {prettyTerm (vl :: names) (depth + 1) depExports (impBase + 1) l}, {vr} => {prettyTerm (vr :: names) (depth + 1) depExports (impBase + 1) r})"
  | _, _, .nil               => "[]"
  | _, _, .cons h t          => s!"[{prettyTerm names depth depExports impBase h} :: {prettyTerm names depth depExports impBase t}]"
  | _, _, .foldr s z xs      => s!"foldr({prettyTerm names depth depExports impBase xs}, {prettyTerm names depth depExports impBase z}, {prettyTerm names depth depExports impBase s})"
  | _, _, .lam body          =>
      let v := s!"v{depth}"
      s!"({v} => {prettyTerm (v :: names) (depth + 1) depExports (impBase + 1) body})"
  | _, _, .app (.lam body) a =>
      if termUsesVar 0 body then
        match body with
        | .var .here => prettyTerm names depth depExports impBase a
        | _ =>
            match a with
            | .var x =>
                prettyTerm (memName x names :: names) depth depExports (impBase + 1) body
            | .fst inner =>
                match (matchDepSndChain impBase inner).bind (fun (d, r) => lookupDepExport depExports d r) with
                | some qualName =>
                    prettyTerm (qualName :: names) depth depExports (impBase + 1) body
                | none =>
                    let v := s!"v{depth}"
                    s!"(let {v} = {prettyTerm names depth depExports impBase a} in {prettyTerm (v :: names) (depth + 1) depExports (impBase + 1) body})"
            | _ =>
                let v := s!"v{depth}"
                s!"(let {v} = {prettyTerm names depth depExports impBase a} in {prettyTerm (v :: names) (depth + 1) depExports (impBase + 1) body})"
      else
        prettyTerm ("_" :: names) depth depExports (impBase + 1) body
  | _, _, .app f a           =>
      let fStr := prettyTerm names depth depExports impBase f
      let aStr := prettyTerm names depth depExports impBase a
      if isSimpleCallee f then s!"{fStr}({aStr})" else s!"({fStr})({aStr})"
  | _, _, .ite c (.litBool false) (.litBool true) =>
      s!"(!{prettyTerm names depth depExports impBase c})"
  | _, _, .ite c t (.litBool false) =>
      s!"({prettyTerm names depth depExports impBase c} && {prettyTerm names depth depExports impBase t})"
  | _, _, .ite c (.litBool true) f =>
      s!"({prettyTerm names depth depExports impBase c} || {prettyTerm names depth depExports impBase f})"
  | _, _, .ite c t f         =>
      s!"({prettyTerm names depth depExports impBase c} ? {prettyTerm names depth depExports impBase t} : {prettyTerm names depth depExports impBase f})"
  | _, _, .wrap tag _ e      => s!"wrap({tag}, {prettyTerm names depth depExports impBase e})"
  | _, _, .trySeal tag _ p e => s!"trySeal({tag}, {prettyTerm names depth depExports impBase e} | {prettyTerm ["v"] 0 depExports 1 p})"
  | _, _, .unwrap tag _ e    => s!"unwrap({tag}, {prettyTerm names depth depExports impBase e})"

/-! ## 2. Deterministic Manifest & JSON Check Report -/

def soundTsSchemaVersion : Nat := 1
def soundTsKernelVersion : String := "0.1.0"

structure WrapGateJson where
  ownerMod : String
  tag      : String
  envTys   : List String
  expr     : String
  deriving Repr, ToJson

structure BrandManifestJson where
  name     : String
  tag      : String
  ownerMod : String
  mode     : String
  carrier  : String
  deriving Repr, ToJson

structure ContractManifestJson where
  fnName  : String
  sig     : String
  hasReq  : Bool
  hasEns  : Bool
  reqExpr : Option String := none
  ensExpr : Option String := none
  deriving Repr

private def optField {α : Type} [ToJson α] (k : String) : Option α → List (String × Json)
  | some v => [(k, toJson v)]
  | none   => []

instance : ToJson ContractManifestJson where
  toJson c :=
    Json.mkObj ([
      ("fnName", toJson c.fnName),
      ("sig",    toJson c.sig),
      ("hasReq", toJson c.hasReq),
      ("hasEns", toJson c.hasEns)
    ] ++ optField "reqExpr" c.reqExpr ++ optField "ensExpr" c.ensExpr)

structure EffFnManifestJson where
  fnName        : String
  isBoundary    : Bool := false
  params        : List (String × String)
  retTy         : String
  allowedCaps   : List String
  allowedRes    : List String
  obsCaps       : List String
  obsRes        : List String
  secretCaps    : List String
  secretRes     : List String
  allPurePublic : Bool
  stratum       : String
  deriving Repr, ToJson

structure ContractSpanJson where
  line : Nat := 0
  col  : Nat := 0
  deriving Repr, ToJson

structure OblReportJson where
  kind           : String
  fnName         : String
  calleeMod      : Option String := none
  calleeName     : Option String := none
  verdict        : String
  stratum        : String
  frameCertified : Bool := false
  trials         : Nat
  valid          : Nat
  span           : ContractSpanJson := {}
  counterexample : Option String := none
  abstractDetail : Option String := none
  deriving Repr

instance : ToJson OblReportJson where
  toJson o :=
    Json.mkObj ([
      ("kind",           toJson o.kind),
      ("fnName",         toJson o.fnName),
      ("verdict",        toJson o.verdict),
      ("stratum",        toJson o.stratum),
      ("frameCertified", toJson o.frameCertified),
      ("trials",         toJson o.trials),
      ("valid",          toJson o.valid),
      ("span",           toJson o.span)
    ] ++ optField "calleeMod" o.calleeMod
      ++ optField "calleeName" o.calleeName
      ++ optField "counterexample" o.counterexample
      ++ optField "abstractDetail" o.abstractDetail)

structure ContractDiagJson where
  filePath : String
  code     : String
  message  : String
  span     : ContractSpanJson := {}
  deriving Repr, ToJson

structure ClaimDepJson where
  modName : String
  fnName  : String
  stratum : String
  deriving Repr, ToJson

structure ClaimReportJson where
  fnName         : String
  isEffect       : Bool
  localVerdict   : String
  localStratum   : String
  verdict        : String
  stratum        : String
  frameCertified : Bool := false
  oblCount       : Nat
  deps           : List ClaimDepJson
  deriving Repr, ToJson

instance : ToJson ClaimCounts where
  toJson cc := Json.mkObj [
    ("proved",  toJson cc.proved),
    ("tested",  toJson cc.tested),
    ("sparse",  toJson cc.sparse),
    ("vacuous", toJson cc.vacuous),
    ("refuted", toJson cc.refuted)
  ]

structure ModuleManifestJson where
  modName         : String
  filePath        : String
  deps            : List String
  exports         : List (String × String)
  exportKinds     : List (String × String)
  shapes          : List String
  exportedSecrets : List String
  brands          : List BrandManifestJson
  secrets         : List String
  wrapGates       : List WrapGateJson
  grade           : String
  stratum         : String
  claimCounts     : ClaimCounts := {}
  claims          : List ClaimReportJson := []
  contracts       : List ContractManifestJson
  effects         : List EffFnManifestJson
  obligations     : List OblReportJson
  deriving Repr

instance : ToJson ModuleManifestJson where
  toJson m := Json.mkObj [
    ("modName",         toJson m.modName),
    ("filePath",        toJson m.filePath),
    ("deps",            toJson m.deps),
    ("exports",         toJson m.exports),
    ("exportKinds",     Json.mkObj (m.exportKinds.map fun (k, v) => (k, Json.str v))),
    ("shapes",          toJson m.shapes),
    ("exportedSecrets", toJson m.exportedSecrets),
    ("brands",          toJson m.brands),
    ("secrets",         toJson m.secrets),
    ("wrapGates",       toJson m.wrapGates),
    ("grade",           toJson m.grade),
    ("stratum",         toJson m.stratum),
    ("claimCounts",     toJson m.claimCounts),
    ("claims",          toJson m.claims),
    ("contracts",       toJson m.contracts),
    ("effects",         toJson m.effects),
    ("obligations",     toJson m.obligations)
  ]

structure SpecItemJson where
  kind    : String
  modName : String
  fnName  : String
  detail  : String
  deriving Repr, ToJson

structure SpecCountsJson where
  total     : Nat := 0
  contracts : Nat := 0
  effects   : Nat := 0
  deriving Repr, ToJson

structure SpecSurfaceJson where
  counts    : SpecCountsJson
  items     : List SpecItemJson
  canonical : Json
  deriving ToJson

structure DefectResidualJson where
  kind           : String
  stratum        : String
  modName        : String
  oblKind        : String
  fnName         : String
  calleeMod      : Option String := none
  calleeName     : Option String := none
  detail         : String
  trials         : Nat := 0
  valid          : Nat := 0
  span           : ContractSpanJson := {}
  abstractDetail : Option String := none
  deriving Repr

instance : ToJson DefectResidualJson where
  toJson d :=
    Json.mkObj ([
      ("kind",    toJson d.kind),
      ("stratum", toJson d.stratum),
      ("modName", toJson d.modName),
      ("oblKind", toJson d.oblKind),
      ("fnName",  toJson d.fnName),
      ("detail",  toJson d.detail),
      ("trials",  toJson d.trials),
      ("valid",   toJson d.valid),
      ("span",    toJson d.span)
    ] ++ optField "calleeMod" d.calleeMod
      ++ optField "calleeName" d.calleeName
      ++ optField "abstractDetail" d.abstractDetail)

structure KernelResidualJson where
  modName    : String
  kind       : String
  fnName     : String
  calleeMod  : Option String := none
  calleeName : Option String := none
  verdict    : String
  trials     : Nat
  valid      : Nat
  span       : ContractSpanJson := {}
  deriving Repr

instance : ToJson KernelResidualJson where
  toJson t :=
    Json.mkObj ([
      ("modName", toJson t.modName),
      ("kind",    toJson t.kind),
      ("fnName",  toJson t.fnName),
      ("verdict", toJson t.verdict),
      ("trials",  toJson t.trials),
      ("valid",   toJson t.valid),
      ("span",    toJson t.span)
    ] ++ optField "calleeMod" t.calleeMod
      ++ optField "calleeName" t.calleeName)

structure EnvResidualJson where
  kind    : String
  name    : String
  modules : List String := []
  status  : String
  detail  : String
  deriving Repr, ToJson

structure ResidualCountsJson where
  defects    : Nat := 0
  vacuous    : Nat := 0
  sparse     : Nat := 0
  kernel     : Nat := 0
  env        : Nat := 0
  envChecked : Nat := 0
  deriving Repr, ToJson

structure ResidualChecklistJson where
  counts  : ResidualCountsJson
  defects : List DefectResidualJson
  kernel  : List KernelResidualJson
  env     : List EnvResidualJson
  deriving Repr, ToJson

structure CheckReportJson where
  schemaVersion    : Nat := soundTsSchemaVersion
  kernelVersion    : String := soundTsKernelVersion
  ok               : Bool
  manifest         : String
  modules          : List ModuleManifestJson
  totalWrapGates   : Nat
  refuted          : List OblReportJson
  abstractFailures : List OblReportJson
  spec             : SpecSurfaceJson
  residual         : ResidualChecklistJson
  diagnostics      : List ContractDiagJson

instance : ToJson CheckReportJson where
  toJson r :=
    let base : List (String × Json) := [
      ("schemaVersion",    toJson r.schemaVersion),
      ("kernelVersion",    toJson r.kernelVersion),
      ("ok",               toJson r.ok),
      ("manifest",         toJson r.manifest),
      ("modules",          toJson r.modules),
      ("totalWrapGates",   toJson r.totalWrapGates),
      ("refuted",          toJson r.refuted),
      ("abstractFailures", toJson r.abstractFailures),
      ("spec",             toJson r.spec),
      ("residual",         toJson r.residual)
    ]
    let withDiags :=
      if r.diagnostics.isEmpty then []
      else [("diagnostics", toJson r.diagnostics)]
    Json.mkObj (base ++ withDiags)

private def wrapGateToJson? {pol : BoundaryPolicy} : MultiOwnerGate tsPrimSig pol → Option WrapGateJson
  | .wrapSite (m := m) (Γ := Γ) tag inner =>
      some { ownerMod := m, tag := tag, envTys := formatEnvTys Γ, expr := prettyTerm [] 0 [] 0 inner }
  | .trySealPred .. => none

private def renderWrapGateLine (dumpIr : Bool) (g : WrapGateJson) : String :=
  if dumpIr then
    let envPart := if g.envTys.isEmpty then "" else s!" ∀[{String.intercalate ", " g.envTys}]"
    s!"    - [wrap] {g.ownerMod}.{g.tag}{envPart}: {g.expr}"
  else
    s!"    - [wrap] {g.ownerMod}.{g.tag} ({g.envTys.length} env binding(s))"

private def oblToJson (o : OblCheckResult) : OblReportJson := {
  kind           := o.kind
  fnName         := o.fnName
  calleeMod      := o.calleeMod
  calleeName     := o.calleeName
  verdict        := o.verdict.pretty
  stratum        := stratumLabel o.stratum
  frameCertified := o.frameCertified
  trials         := o.trials
  valid          := o.valid
  span           := { line := o.spanLine, col := o.spanCol }
  counterexample := o.counterexample
  abstractDetail := o.abstractDetail
}

private def oblDescParts (kind fnName : String) (calleeMod calleeName : Option String) : String :=
  match kind, calleeMod, calleeName with
  | "callRequires", some cm, some cn => s!"callRequires {fnName} -> {cm}.{cn}"
  | "refinement",   some cm, some cn => s!"refinement {fnName} -> {cm}.{cn}"
  | _, _, _ => s!"{kind} {fnName}"

private def oblDesc (o : OblReportJson) : String :=
  oblDescParts o.kind o.fnName o.calleeMod o.calleeName

private def renderOblLine (o : OblReportJson) : String :=
  let locPart :=
    if o.span.line > 0 then s!" at {o.span.line}:{o.span.col}" else ""
  let base := s!"    - [{o.verdict} {o.stratum}] {oblDesc o}{locPart} (valid={o.valid}/{o.trials})"
  let cexPart := match o.counterexample with
    | some c => s!" counterexample: {c}"
    | none   => ""
  let absPart := match o.abstractDetail with
    | some d => s!" ({d})"
    | none   => ""
  let vacPart :=
    if o.verdict == "VACUOUS" then " [WARNING: proved unsatisfiable precondition]"
    else if o.verdict == "SPARSE" then " [WARNING: sparse precondition (< minValid PBT samples)]"
    else ""
  base ++ cexPart ++ absPart ++ vacPart

private def claimToJson (c : ClaimCheckResult) : ClaimReportJson := {
  fnName         := c.fnName
  isEffect       := c.isEffect
  localVerdict   := c.localGrade.pretty
  localStratum   := stratumLabel c.localStratum
  verdict        := c.grade.pretty
  stratum        := stratumLabel c.stratum
  frameCertified := c.frameCertified
  oblCount       := c.oblCount
  deps           := c.deps.map fun d => {
    modName := d.modName
    fnName  := d.fnName
    stratum := stratumLabel d.stratum
  }
}

private def formatEffRow (allowedCaps allowedRes : List String) : String :=
  let rowAll := allowedCaps ++ allowedRes
  if rowAll.isEmpty then "never"
  else String.intercalate " | " (rowAll.map fun c => s!"\"{c}\"")

private def renderClaimLine (modStratum : String) (c : ClaimReportJson) : String :=
  let base := s!"    - [{c.verdict} {c.stratum}] {c.fnName}"
  let givenPart :=
    if c.deps.isEmpty then ""
    else
      let ds := c.deps.map fun d => s!"{d.modName}.{d.fnName} {d.stratum}"
      s!"given: {String.intercalate ", " ds}"
  let indepPart :=
    if c.verdict == "PROVED" && c.stratum == "[P]" && modStratum != "[P]" then
      s!"local {c.localStratum}; independent of module {modStratum}"
    else ""
  let notes := [givenPart, indepPart].filter fun s => !s.isEmpty
  if notes.isEmpty then base
  else s!"{base} ({String.intercalate "; " notes})"

private def renderModuleText (dumpIr : Bool) (mm : ModuleManifestJson) : String :=
  let claimSummaryParts : List String :=
    (if mm.claimCounts.proved > 0 then [s!"{mm.claimCounts.proved} [P]"] else []) ++
    (if mm.claimCounts.tested > 0 then [s!"{mm.claimCounts.tested} [T]"] else []) ++
    (if mm.claimCounts.sparse > 0 then [s!"{mm.claimCounts.sparse} [T] (sparse)"] else []) ++
    (if mm.claimCounts.vacuous > 0 then [s!"{mm.claimCounts.vacuous} [S] (vacuous)"] else []) ++
    (if mm.claimCounts.refuted > 0 then [s!"{mm.claimCounts.refuted} REFUTED"] else [])
  let showClaimSummary :=
    !mm.claims.isEmpty &&
    ((mm.claimCounts.proved > 0 &&
        (mm.claimCounts.tested > 0 || mm.claimCounts.sparse > 0 || mm.claimCounts.vacuous > 0 || mm.claimCounts.refuted > 0)) ||
      (mm.stratum != "[P]" && mm.claimCounts.proved > 0))
  let header :=
    if showClaimSummary then
      s!"module {mm.modName} ({mm.filePath}) [grade={mm.grade} {mm.stratum}; claims: {String.intercalate ", " claimSummaryParts}]"
    else
      s!"module {mm.modName} ({mm.filePath}) [grade={mm.grade} {mm.stratum}]"
  let depsLine :=
    if mm.deps.isEmpty then "  deps: none"
    else "  deps: " ++ String.intercalate ", " mm.deps
  let brandLines := mm.brands.map fun b =>
    s!"  brand {b.tag} mode={b.mode} carrier={b.carrier}"
  let secretLines :=
    if mm.secrets.isEmpty then []
    else ["  secrets (non-interfering): " ++ String.intercalate ", " mm.secrets]
  let expLines := mm.exports.map fun (n, ty) =>
    s!"  export {n}: {ty}"
  let effLines := mm.effects.map fun e =>
    let pStr := String.intercalate ", " (e.params.map fun (n, t) => s!"{n}: {t}")
    let rowStr := formatEffRow e.allowedCaps e.allowedRes
    let capsStr := "[" ++ String.intercalate ", " e.allowedCaps ++ "]"
    let resStr := "[" ++ String.intercalate ", " e.allowedRes ++ "]"
    let bTag := if e.isBoundary then "[boundary] " else "[internal] "
    let niTag := if e.allPurePublic then ", secret-noninterfering" else ""
    s!"  effect {e.fnName}: {bTag}({pStr}) => Eff<{rowStr}, {e.retTy}> [PROVED {e.stratum}: caps={capsStr}, res={resStr}, bracket-balanced{niTag}]"
  let contractLines := mm.contracts.map fun c =>
    if dumpIr then
      s!"  contract {c.fnName}: requires({c.reqExpr.getD ""}) ensures({c.ensExpr.getD ""})"
    else
      let parts :=
        (if c.hasReq then ["[requires]"] else []) ++
        (if c.hasEns then ["[ensures]"] else [])
      let suffix := if parts.isEmpty then "[none]" else String.intercalate " " parts
      s!"  contract {c.fnName}: {suffix}"
  let claimLines :=
    if mm.claims.isEmpty then []
    else ("  claims:" :: mm.claims.map (renderClaimLine mm.stratum))
  let oblLines :=
    if mm.obligations.isEmpty then []
    else ("  obligations:" :: mm.obligations.map renderOblLine)
  let gateLines :=
    if mm.wrapGates.isEmpty then ["  wrap gates: []"]
    else ("  wrap gates:" :: mm.wrapGates.map (renderWrapGateLine dumpIr))
  String.intercalate "\n"
    ([header, depsLine] ++ brandLines ++ secretLines ++ expLines ++ effLines ++ contractLines ++ claimLines ++ oblLines ++ gateLines)

private def placeholderParamNames (n : Nat) : List String :=
  (List.range n).map fun k => s!"p{k}"

private def paramNamesForContract {pol : BoundaryPolicy} {surface : ModSurfaceMeta}
    {impTys : List (RTy tsPrimSig)} (contracts : ModContractInfo pol surface impTys)
    (fnName : String) (arity : Nat) : List String :=
  match contracts.localObls.find? (fun o => o.fnName == fnName && o.paramNames.length == arity) with
  | some o => o.paramNames
  | none   =>
      match contracts.callObls.find? (fun o => o.fnName == fnName && o.paramNames.length == arity) with
      | some o => o.paramNames
      | none   => placeholderParamNames arity

private def formatNamedFnSig (sig : FnSig) (pNames : List String) : String :=
  let ps := (pNames.zip sig.params).map fun (n, d) => s!"{n}: {d.pretty}"
  s!"({String.intercalate ", " ps}) => {sig.ret.pretty}"

private def truncateSpecExpr (maxLen : Nat) (s : String) : String :=
  if s.length ≤ maxLen then s
  else String.ofList (s.toList.take (maxLen - 3)) ++ "..."

private def modDepExports (p : LinkedProject) (i : Fin p.numMods) : List (String × List String) :=
  (p.dag.deps i).map fun depIdx =>
    ((p.dag.impl depIdx).surface.modName, (p.dag.impl depIdx).surface.exports.map Prod.fst)

mutual
  private def canonicalBaseTy : BaseTy → String
    | .str        => "str"
    | .big        => "big"
    | .bool       => "bool"
    | .strEnum ls => s!"enum({String.intercalate "|" (ls.map reprStr)})"
    | .list opt b => s!"list({canonicalDataTy ⟨opt, b⟩})"
    | .brand t c  => s!"brand({reprStr t},{canonicalBaseTy c})"
    | .record fs  => s!"rec({canonicalFieldsTy fs})"
    | .union d vs => s!"union({reprStr d},{canonicalVariantsTy vs})"
  termination_by b => (sizeOf b, 0)

  private def canonicalDataTy (d : DataTy) : String :=
    if d.opt then s!"opt({canonicalBaseTy d.base})" else canonicalBaseTy d.base
  termination_by (sizeOf d.base, 1)

  private def canonicalFieldsTy : List (String × Bool × BaseTy) → String
    | [] => ""
    | (k, opt, b) :: rest =>
        let head := s!"{reprStr k}:{canonicalDataTy ⟨opt, b⟩}"
        let tail := canonicalFieldsTy rest
        if tail.isEmpty then head else head ++ "," ++ tail
  termination_by fs => (sizeOf fs, 0)

  private def canonicalVariantsTy : List (String × List (String × Bool × BaseTy)) → String
    | [] => ""
    | (t, fs) :: rest =>
        let head := s!"{reprStr t}:({canonicalFieldsTy fs})"
        let tail := canonicalVariantsTy rest
        if tail.isEmpty then head else head ++ "|" ++ tail
  termination_by vs => (sizeOf vs, 0)
end

private def canonicalFnSig (sig : FnSig) : String :=
  let kind := if sig.isBoundary then "boundary" else "internal"
  let ps := String.intercalate "," (sig.params.map canonicalDataTy)
  s!"fn({kind},[{ps}],{canonicalDataTy sig.ret})"

private def canonicalExportSig : ExportSig → String
  | .val d => s!"val({canonicalDataTy d})"
  | .fn f  => canonicalFnSig f

private def brandSpecToJson (b : BrandMeta) : Json := Json.mkObj [
  ("localName", toJson b.localName),
  ("tag",       toJson b.tag),
  ("owner",     toJson b.owner),
  ("mode",      toJson b.mode.pretty),
  ("carrier",   toJson (canonicalBaseTy b.carrier))
]

private def projectSpecToJson (ps : ProjectSpec) : Json := Json.mkObj [
  ("brands",  toJson (ps.brands.map brandSpecToJson)),
  ("modules", toJson (ps.modules.map fun m => Json.mkObj [
    ("modName",         toJson m.modName),
    ("depNames",        toJson m.depNames),
    ("exports",         toJson (m.exports.map fun (n, s) => (n, canonicalExportSig s))),
    ("exportedShapes",  toJson m.exportedShapes),
    ("exportedSecrets", toJson m.exportedSecrets),
    ("brands",          toJson (m.brands.map brandSpecToJson)),
    ("secrets",         toJson m.secrets),
    ("wrapGateTags",    toJson m.wrapGateTags),
    ("contracts",       toJson (m.contracts.map fun c => Json.mkObj [
      ("fnName",      toJson c.fnName),
      ("sig",         toJson (canonicalFnSig c.sig)),
      ("hasReq",      toJson c.hasReq),
      ("hasEns",      toJson c.hasEns),
      ("reqIr",       toJson c.reqIr),
      ("ensIr",       toJson c.ensIr),
      ("paramRefsIr", toJson c.paramRefsIr),
      ("retRefIr",    toJson c.retRefIr)
    ])),
    ("effects",         toJson (m.effects.map fun e => Json.mkObj [
      ("fnName",        toJson e.fnName),
      ("isBoundary",    toJson e.isBoundary),
      ("params",        toJson (e.params.map canonicalDataTy)),
      ("paramRefsIr",   toJson e.paramRefsIr),
      ("retTy",         toJson (canonicalDataTy e.retTy)),
      ("retRefIr",      toJson e.retRefIr),
      ("allowedCaps",   toJson e.allowedCaps),
      ("allowedRes",    toJson e.allowedRes),
      ("capSpecs",      toJson (e.capSpecs.map fun s => Json.mkObj [
        ("capName", toJson s.capName),
        ("argTy",   toJson (canonicalDataTy s.argTy)),
        ("resTy",   toJson (canonicalDataTy s.resTy))
      ])),
      ("resSpecs",      toJson (e.resSpecs.map fun s => Json.mkObj [
        ("resName",  toJson s.resName),
        ("argTy",    toJson (canonicalDataTy s.argTy)),
        ("handleTy", toJson (canonicalDataTy s.handleTy))
      ])),
      ("allPurePublic", toJson e.allPurePublic)
    ])),
    ("specReferencedExports", toJson m.specReferencedExports)
  ]))
]

private def buildSpecSurface (p : LinkedProject) : SpecSurfaceJson :=
  let items : List SpecItemJson :=
    (List.finRange p.numMods).flatMap fun i =>
      let cm := p.dag.impl i
      let sm := cm.surface
      let depExports := modDepExports p i
      let contractSpecs : List SpecItemJson := cm.contracts.exportContracts.filterMap fun (fnName, ⟨sig, ec⟩) =>
        if ec.req.isLitTrue && ec.ens.isLitTrue then none
        else
          let pNames := paramNamesForContract cm.contracts fnName sig.params.length
          let sigStr := formatNamedFnSig sig pNames
          let reqPart :=
            if ec.req.isLitTrue then []
            else [s!"requires: {truncateSpecExpr 200 (prettyTerm (pNames ++ sm.depNames) 0 depExports pNames.length ec.req)}"]
          let ensPart :=
            if ec.ens.isLitTrue then []
            else [s!"ensures: {truncateSpecExpr 200 (prettyTerm ("res" :: pNames ++ sm.depNames) 0 depExports (1 + pNames.length) ec.ens)}"]
          some {
            kind    := "contract"
            modName := sm.modName
            fnName  := fnName
            detail  := String.intercalate " | " (sigStr :: (reqPart ++ ensPart))
          }
      let effSpecs : List SpecItemJson := cm.effFns.map fun fn =>
        let pStr := String.intercalate ", " ((fn.paramNames.zip fn.paramTys).map fun (n, d) => s!"{n}: {d.pretty}")
        let rowStr := formatEffRow fn.allowedCaps fn.allowedRes
        let bTag := if fn.isBoundary then "[boundary] " else ""
        { kind := "effect", modName := sm.modName, fnName := fn.fnName,
          detail := s!"{bTag}({pStr}) => Eff<{rowStr}, {fn.retTy.pretty}>" }
      contractSpecs ++ effSpecs
  let nContracts := (items.filter fun s => s.kind == "contract").length
  let nEffects := (items.filter fun s => s.kind == "effect").length
  {
    counts    := { total := items.length, contracts := nContracts, effects := nEffects }
    items     := items
    canonical := projectSpecToJson (extractProjectSpec p)
  }

private def buildResidualChecklist (modList : List ModuleManifestJson) : ResidualChecklistJson :=
  let defectItems : List DefectResidualJson :=
    modList.flatMap fun m =>
      m.obligations.filterMap fun o =>
        if o.verdict == "REFUTED" then
          some {
            kind := "refuted", stratum := o.stratum, modName := m.modName,
            oblKind := o.kind, fnName := o.fnName, calleeMod := o.calleeMod, calleeName := o.calleeName,
            detail := s!"{oblDesc o} refuted by witness: {o.counterexample.getD "<unknown>"}",
            trials := o.trials, valid := o.valid, span := o.span
          }
        else if o.verdict == "VACUOUS" then
          some {
            kind := "vacuous", stratum := "[S]", modName := m.modName,
            oblKind := o.kind, fnName := o.fnName, calleeMod := o.calleeMod, calleeName := o.calleeName,
            detail := s!"{oblDesc o} (proved unsatisfiable precondition; spec defect)",
            trials := o.trials, valid := o.valid, span := o.span
          }
        else if o.verdict == "ABSTRACT_FAIL" then
          some {
            kind := "abstractFail", stratum := "[T]", modName := m.modName,
            oblKind := o.kind, fnName := o.fnName, calleeMod := o.calleeMod, calleeName := o.calleeName,
            detail := s!"{oblDesc o} ({o.abstractDetail.getD "undocumented implementation dependency"})",
            trials := o.trials, valid := o.valid, span := o.span, abstractDetail := o.abstractDetail
          }
        else if o.verdict == "SPARSE" then
          some {
            kind := "sparse", stratum := "[T]", modName := m.modName,
            oblKind := o.kind, fnName := o.fnName, calleeMod := o.calleeMod, calleeName := o.calleeName,
            detail := s!"{oblDesc o} (valid={o.valid}/{o.trials}; PBT coverage starvation — precondition unreached)",
            trials := o.trials, valid := o.valid, span := o.span
          }
        else none
  let kernelItems : List KernelResidualJson :=
    modList.flatMap fun m =>
      m.obligations.filterMap fun o =>
        if o.verdict == "TESTED" then
          some {
            modName    := m.modName
            kind       := o.kind
            fnName     := o.fnName
            calleeMod  := o.calleeMod
            calleeName := o.calleeName
            verdict    := o.verdict
            trials     := o.trials
            valid      := o.valid
            span       := o.span
          }
        else none
  let allCapNames : List String := dedupKeepFirst <|
    modList.flatMap fun m => m.effects.flatMap fun e => e.allowedCaps
  let capExternals : List EnvResidualJson := allCapNames.map fun capName =>
    let mods := dedupKeepFirst <|
      modList.filterMap fun m =>
        if m.effects.any (fun e => e.allowedCaps.contains capName) then some m.modName else none
    { kind    := "capability"
      name    := capName
      modules := mods
      status  := "external"
      detail  := "Runtime capability handler must implement external semantics & match Shape.cap" }
  let allResNames : List String := dedupKeepFirst <|
    modList.flatMap fun m => m.effects.flatMap fun e => e.allowedRes
  let resExternals : List EnvResidualJson := allResNames.map fun resName =>
    let mods := dedupKeepFirst <|
      modList.filterMap fun m =>
        if m.effects.any (fun e => e.allowedRes.contains resName) then some m.modName else none
    { kind    := "resource"
      name    := resName
      modules := mods
      status  := "external"
      detail  := "Runtime acquire/release handlers must preserve resource semantics & match Shape.res" }
  let outerBoundaryExternals : List EnvResidualJson := [
    { kind    := "outerBoundary"
      name    := "outer-boundary-imports"
      modules := []
      status  := "unchecked"
      detail  := "Outer JS/TS must import only [boundary] exports, Shapes, Secrets, [value] constants, or types (run with --check-outer-imports for static TS AST check)" },
    { kind    := "outerBoundary"
      name    := "eff-boundary-slot-parity"
      modules := []
      status  := "external"
      detail  := "Every trailing Eff boundary cap/res slot must be paired with matching Shape.cap / Shape.res / Shape.capRecord and Eff.capability / Eff.resource" },
    { kind    := "outerBoundary"
      name    := "secret-outer-edge-only"
      modules := []
      status  := "external"
      detail  := "Keep Secret.conceal / Secret.reveal at trusted outer edges; never log raw secrets or pass them to untrusted capabilities" },
    { kind    := "outerBoundary"
      name    := "no-brand-forging"
      modules := []
      status  := "external"
      detail  := "Never forge Brand/Opaque values outside their verified owner *.sound.ts module" }
  ]
  let envItems := capExternals ++ resExternals ++ outerBoundaryExternals
  let vacCount := (defectItems.filter fun d => d.kind == "vacuous").length
  let sparseCount := (defectItems.filter fun d => d.kind == "sparse").length
  let checkedEnvCount := (envItems.filter fun e => e.status == "checked").length
  {
    counts := {
      defects    := defectItems.length
      vacuous    := vacCount
      sparse     := sparseCount
      kernel     := kernelItems.length
      env        := envItems.length
      envChecked := checkedEnvCount
    }
    defects := defectItems
    kernel  := kernelItems
    env     := envItems
  }

private def renderSpecSurfaceText (sp : SpecSurfaceJson) : String :=
  let header :=
    s!"// Semantic Surface Spec [S] (review once for human intent): {sp.counts.total} item(s) ({sp.counts.contracts} contract(s), {sp.counts.effects} effect(s))"
  let lines := sp.items.map fun s =>
    s!"//   - [S {s.kind}] {s.modName}.{s.fnName}: {s.detail}"
  String.intercalate "\n" (header :: lines)

private def renderResidualChecklistText (rc : ResidualChecklistJson) : String :=
  let defectHeader :=
    s!"//   defects (must be 0 in CI): {rc.counts.defects} item(s) ({rc.counts.vacuous} proved VACUOUS [S], {rc.counts.sparse} SPARSE [T])"
  let defectLines := rc.defects.map fun d =>
    let loc := if d.span.line > 0 then s!" at {d.span.line}:{d.span.col}" else ""
    s!"//     - [{d.stratum} {d.kind}] {d.modName}.{d.fnName}{loc}: {d.detail}"
  let kernelHeader :=
    s!"//   [T] Kernel residuals (undischarged by frameTool): {rc.counts.kernel} item(s)"
  let kernelLines := rc.kernel.map fun t =>
    let desc := oblDescParts t.kind t.fnName t.calleeMod t.calleeName
    let loc := if t.span.line > 0 then s!" at {t.span.line}:{t.span.col}" else ""
    s!"//     - [T {t.verdict}] {t.modName}.{desc}{loc} (valid={t.valid}/{t.trials})"
  let envHeader :=
    s!"//   [E] External & outer-caller obligations: {rc.counts.env} total ({rc.counts.envChecked} statically checked, unproved)"
  let envLines := rc.env.map fun e =>
    let modPart := if e.modules.isEmpty then "" else s!" (modules: {String.intercalate ", " e.modules})"
    s!"//     - [E {e.kind}:{e.status}] {e.name}{modPart}: {e.detail}"
  String.intercalate "\n"
    (["// Residual Checklist Γ (obligations & trust boundaries outside [P]):",
      defectHeader] ++ defectLines ++ [kernelHeader] ++ kernelLines ++ [envHeader] ++ envLines)

def buildCheckReport (p : LinkedProject) (dumpIr : Bool := false) : CheckReportJson :=
  let pbtResults := verifyProjectContracts p
  let modList : List ModuleManifestJson := (List.finRange p.numMods).map fun i =>
    let cm := p.dag.impl i
    let sm := cm.surface
    let localBrands := p.brands.filter (fun b => b.owner == sm.modName)
    let brandJsons := localBrands.map fun b => {
      name     := b.localName
      tag      := b.tag
      ownerMod := b.owner
      mode     := b.mode.pretty
      carrier  := b.carrier.pretty
    }
    let effSecretTags := cm.effFns.flatMap p.effFnSecretTags
    let secretTags := dedupKeepFirst (p.collectSecretTags cm.base.expTy ++ effSecretTags)
    let effJsons : List EffFnManifestJson := cm.effFns.map fun fn => {
      fnName        := fn.fnName
      isBoundary    := fn.isBoundary
      params        := (fn.paramNames.zip fn.paramTys).map fun (n, d) => (n, d.pretty)
      retTy         := fn.retTy.pretty
      allowedCaps   := fn.allowedCaps
      allowedRes    := fn.allowedRes
      obsCaps       := fn.allowedCaps.filter (fn.isObsCapBool p.isOwnedTag)
      obsRes        := fn.allowedRes.filter (fn.isObsResBool p.isOwnedTag)
      secretCaps    := fn.allowedCaps.filter (fun c => !fn.isObsCapBool p.isOwnedTag c)
      secretRes     := fn.allowedRes.filter (fun r => !fn.isObsResBool p.isOwnedTag r)
      allPurePublic := fn.allPurePublic p.isOwnedTag
      stratum       := "[P]"
    }
    let gates := (p.localWrapGates i).filterMap wrapGateToJson?
    let pbtRes := pbtResults.getD i.val
      { modIdx := i.val, grade := .proved, stratum := .platform, obligations := [] }
    let depExports := modDepExports p i
    let contractJsons := cm.contracts.exportContracts.filterMap fun (fnName, ⟨sig, ec⟩) =>
      if ec.req.isLitTrue && ec.ens.isLitTrue then none
      else
        let pNames := paramNamesForContract cm.contracts fnName sig.params.length
        some {
          fnName  := fnName
          sig     := sig.pretty
          hasReq  := !ec.req.isLitTrue
          hasEns  := !ec.ens.isLitTrue
          reqExpr := if dumpIr then some (prettyTerm (pNames ++ sm.depNames) 0 depExports pNames.length ec.req) else none
          ensExpr := if dumpIr then some (prettyTerm ("res" :: pNames ++ sm.depNames) 0 depExports (1 + pNames.length) ec.ens) else none
        }
    let oblJsons := pbtRes.obligations.map oblToJson
    let pureExportKinds : List (String × String) := sm.exports.map fun (n, s) =>
      let kind := match s with
        | .fn f  => if f.isBoundary then "boundary" else "internal"
        | .val _ => "value"
      (n, kind)
    let effExportKinds : List (String × String) := cm.effFns.map fun fn =>
      (fn.fnName, if fn.isBoundary then "boundary" else "internal")
    {
      modName         := sm.modName
      filePath        := sm.filePath
      deps            := sm.depNames
      exports         := sm.exports.map fun (n, s) =>
        let tag := match s with
          | .fn f => if f.isBoundary then "[boundary] " else "[internal] "
          | .val _ => "[value] "
        (n, tag ++ s.pretty)
      exportKinds     := pureExportKinds ++ effExportKinds
      shapes          := dedupKeepFirst sm.exportedShapes
      exportedSecrets := dedupKeepFirst sm.exportedSecrets
      brands          := brandJsons
      secrets         := secretTags
      wrapGates       := gates
      grade           := pbtRes.grade.pretty
      stratum         := stratumLabel pbtRes.stratum
      claimCounts     := pbtRes.claimCounts
      claims          := pbtRes.claims.map claimToJson
      contracts       := contractJsons
      effects         := effJsons
      obligations     := oblJsons
    }
  let allRefuted : List OblReportJson :=
    modList.flatMap fun m => m.obligations.filter (fun o => o.verdict == "REFUTED")
  let allAbstractFails : List OblReportJson :=
    modList.flatMap fun m => m.obligations.filter (fun o => o.verdict == "ABSTRACT_FAIL")
  let diags : List ContractDiagJson :=
    modList.flatMap fun m =>
      m.obligations.filterMap fun o =>
        if o.verdict == "REFUTED" then
          some {
            filePath := m.filePath
            code     := "CONTRACT_REFUTED"
            message  := s!"Contract obligation ({oblDesc o}) in module '{m.modName}' REFUTED by witness: {o.counterexample.getD "<unknown>"}"
            span     := o.span
          }
        else if o.verdict == "ABSTRACT_FAIL" then
          some {
            filePath := m.filePath
            code     := "CONTRACT_ABSTRACT_FAIL"
            message  := s!"Contract obligation ({oblDesc o}) in module '{m.modName}' failed Abstract Assume-Guarantee check (counterexample: {o.counterexample.getD "<unknown>"}): {o.abstractDetail.getD "undocumented implementation dependency"}"
            span     := o.span
          }
        else none
  let specSurface := buildSpecSurface p
  let residual := buildResidualChecklist modList
  let manifestHeader :=
    "// SoundTS Verified Manifest (generated directly from Residual.Term IR)\n" ++
    "// [P] Machine-checked in Lean 4 via Layer-2 runFrameProject / frameTool / projectWitnessTool (subject to TRUST.md TCB)\n" ++
    "// [S] Human specification surface (Spec) & proved unsatisfiable preconditions (VACUOUS [S])\n" ++
    "// [T] Empirical testing residuals not discharged at [P] (TESTED [T] / SPARSE [T] coverage starvation)\n" ++
    "// [E] External IO/resource handlers & outer-caller boundary obligations (--check-outer-imports)\n"
  let manifestBody := String.intercalate "\n\n" (modList.map (renderModuleText dumpIr))
  let specText := renderSpecSurfaceText specSurface
  let residualText := renderResidualChecklistText residual
  let totalGates := modList.foldl (fun acc m => acc + m.wrapGates.length) 0
  {
    ok               := allRefuted.isEmpty && allAbstractFails.isEmpty
    manifest         := manifestHeader ++ manifestBody ++ "\n\n" ++ specText ++ "\n\n" ++ residualText
    modules          := modList
    totalWrapGates   := totalGates
    refuted          := allRefuted
    abstractFailures := allAbstractFails
    spec             := specSurface
    residual         := residual
    diagnostics      := diags
  }

end SoundTs
