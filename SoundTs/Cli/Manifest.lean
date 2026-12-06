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
  | _, _, .there x, []      => s!"#{memIdx x + 1}"
where
  memIdx : ∀ {Γ : List (RTy tsPrimSig)} {τ}, Mem τ Γ → Nat
    | _, _, .here    => 0
    | _, _, .there x => 1 + memIdx x

def prettyTerm {pol : BoundaryPolicy} {m : Mod} (names : List String) (depth : Nat := 0) :
    ∀ {Γ τ}, Term tsPrimSig pol m Γ τ → String
  | _, _, .litInt n          => toString n
  | _, _, .litBool b         => if b then "true" else "false"
  | _, _, .lit c             => c.pretty
  | _, _, .prim1 op e        => s!"({op.pretty}{prettyTerm names depth e})"
  | _, _, .prim2 op e₁ e₂    => s!"({prettyTerm names depth e₁} {op.pretty} {prettyTerm names depth e₂})"
  | _, _, .pred1 op _        => Empty.elim op
  | _, _, .pred2 op e₁ e₂    => s!"({prettyTerm names depth e₁} {op.pretty} {prettyTerm names depth e₂})"
  | _, _, .addInt e₁ e₂      => s!"({prettyTerm names depth e₁} + {prettyTerm names depth e₂})"
  | _, _, .eqInt e₁ e₂       => s!"({prettyTerm names depth e₁} === {prettyTerm names depth e₂})"
  | _, _, .ltInt e₁ e₂       => s!"({prettyTerm names depth e₁} < {prettyTerm names depth e₂})"
  | _, _, .var x             => memName x names
  | _, _, .pair e₁ e₂        => s!"({prettyTerm names depth e₁}, {prettyTerm names depth e₂})"
  | _, _, .fst e             => s!"fst({prettyTerm names depth e})"
  | _, _, .snd e             => s!"snd({prettyTerm names depth e})"
  | _, _, .inl e             => s!"inl({prettyTerm names depth e})"
  | _, _, .inr e             => s!"inr({prettyTerm names depth e})"
  | _, _, .caseSum e l r     =>
      let vl := s!"x{depth}"
      let vr := s!"y{depth}"
      s!"match({prettyTerm names depth e}, {vl} => {prettyTerm (vl :: names) (depth + 1) l}, {vr} => {prettyTerm (vr :: names) (depth + 1) r})"
  | _, _, .nil               => "[]"
  | _, _, .cons h t          => s!"[{prettyTerm names depth h} :: {prettyTerm names depth t}]"
  | _, _, .foldr s z xs      => s!"foldr({prettyTerm names depth xs}, {prettyTerm names depth z}, {prettyTerm names depth s})"
  | _, _, .lam body          =>
      let v := s!"v{depth}"
      s!"({v} => {prettyTerm (v :: names) (depth + 1) body})"
  | _, _, .app f a           => s!"({prettyTerm names depth f})({prettyTerm names depth a})"
  | _, _, .ite c t f         => s!"({prettyTerm names depth c} ? {prettyTerm names depth t} : {prettyTerm names depth f})"
  | _, _, .wrap tag _ e      => s!"wrap({tag}, {prettyTerm names depth e})"
  | _, _, .trySeal tag _ p e => s!"trySeal({tag}, {prettyTerm names depth e} | {prettyTerm ["v"] 0 p})"
  | _, _, .unwrap tag _ e    => s!"unwrap({tag}, {prettyTerm names depth e})"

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

structure ClaimCountsJson where
  proved  : Nat := 0
  tested  : Nat := 0
  sparse  : Nat := 0
  vacuous : Nat := 0
  refuted : Nat := 0
  deriving Repr, ToJson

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
  claimCounts     : ClaimCountsJson := {}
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

structure CanonicalBrandSpecJson where
  localName : String
  tag       : String
  owner     : String
  mode      : String
  carrier   : String
  deriving Repr, ToJson

structure CanonicalCapSpecJson where
  capName : String
  argTy   : String
  resTy   : String
  deriving Repr, ToJson

structure CanonicalResSpecJson where
  resName  : String
  argTy    : String
  handleTy : String
  deriving Repr, ToJson

structure CanonicalContractSpecJson where
  fnName      : String
  sig         : String
  hasReq      : Bool
  hasEns      : Bool
  reqIr       : String
  ensIr       : String
  paramRefsIr : List String
  retRefIr    : String
  deriving Repr, ToJson

structure CanonicalEffSpecJson where
  fnName        : String
  isBoundary    : Bool
  params        : List String
  paramRefsIr   : List String
  retTy         : String
  retRefIr      : String
  allowedCaps   : List String
  allowedRes    : List String
  capSpecs      : List CanonicalCapSpecJson
  resSpecs      : List CanonicalResSpecJson
  allPurePublic : Bool
  deriving Repr, ToJson

structure CanonicalModSpecJson where
  modName               : String
  depNames              : List String
  exports               : List (String × String)
  exportedShapes        : List String
  exportedSecrets       : List String
  brands                : List CanonicalBrandSpecJson
  secrets               : List String
  wrapGateTags          : List String
  contracts             : List CanonicalContractSpecJson
  effects               : List CanonicalEffSpecJson
  specReferencedExports : List (String × String)
  deriving Repr, ToJson

structure CanonicalProjectSpecJson where
  brands  : List CanonicalBrandSpecJson
  modules : List CanonicalModSpecJson
  deriving Repr, ToJson

structure SpecSurfaceJson where
  counts    : SpecCountsJson
  items     : List SpecItemJson
  canonical : CanonicalProjectSpecJson
  deriving Repr, ToJson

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
  deriving Repr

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
      some { ownerMod := m, tag := tag, envTys := formatEnvTys Γ, expr := prettyTerm [] 0 inner }
  | .trySealPred .. => none

private def renderWrapGateLine (dumpIr : Bool) (g : WrapGateJson) : String :=
  if dumpIr then
    let envPart := if g.envTys.isEmpty then "" else s!" ∀[{String.intercalate ", " g.envTys}]"
    s!"    - [wrap] {g.ownerMod}.{g.tag}{envPart}: {g.expr}"
  else
    s!"    - [wrap] {g.ownerMod}.{g.tag} ({g.envTys.length} env binding(s))"

private def collectUnownedTags (p : LinkedProject) : RTy tsPrimSig → List String
  | .int | .bool | .base _ | .tvar _ => []
  | .pair a b | .sum a b | .arr a b  => collectUnownedTags p a ++ collectUnownedTags p b
  | .list a                          => collectUnownedTags p a
  | .box tag a =>
      let rest := collectUnownedTags p a
      if p.isOwnedTag tag then rest else tag :: rest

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

private def oblDesc (o : OblReportJson) : String :=
  match o.kind, o.calleeMod, o.calleeName with
  | "callRequires", some cm, some cn => s!"callRequires {o.fnName} -> {cm}.{cn}"
  | "refinement",   some cm, some cn => s!"refinement {o.fnName} -> {cm}.{cn}"
  | _, _, _ => s!"{o.kind} {o.fnName}"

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

private def claimCountsToJson (cc : ClaimCounts) : ClaimCountsJson := {
  proved  := cc.proved
  tested  := cc.tested
  sparse  := cc.sparse
  vacuous := cc.vacuous
  refuted := cc.refuted
}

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
    let rowAll := e.allowedCaps ++ e.allowedRes
    let rowStr :=
      if rowAll.isEmpty then "never"
      else String.intercalate " | " (rowAll.map fun c => s!"\"{c}\"")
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

private def brandSpecToJson (b : BrandMeta) : CanonicalBrandSpecJson := {
  localName := b.localName
  tag       := b.tag
  owner     := b.owner
  mode      := b.mode.pretty
  carrier   := canonicalBaseTy b.carrier
}

private def projectSpecToJson (ps : ProjectSpec) : CanonicalProjectSpecJson := {
  brands  := ps.brands.map brandSpecToJson
  modules := ps.modules.map fun m => {
    modName         := m.modName
    depNames        := m.depNames
    exports         := m.exports.map fun (n, s) => (n, canonicalExportSig s)
    exportedShapes  := m.exportedShapes
    exportedSecrets := m.exportedSecrets
    brands          := m.brands.map brandSpecToJson
    secrets         := m.secrets
    wrapGateTags          := m.wrapGateTags
    contracts             := m.contracts.map fun c => {
      fnName      := c.fnName
      sig         := canonicalFnSig c.sig
      hasReq      := c.hasReq
      hasEns      := c.hasEns
      reqIr       := c.reqIr
      ensIr       := c.ensIr
      paramRefsIr := c.paramRefsIr
      retRefIr    := c.retRefIr
    }
    effects               := m.effects.map fun e => {
      fnName        := e.fnName
      isBoundary    := e.isBoundary
      params        := e.params.map canonicalDataTy
      paramRefsIr   := e.paramRefsIr
      retTy         := canonicalDataTy e.retTy
      retRefIr      := e.retRefIr
      allowedCaps   := e.allowedCaps
      allowedRes    := e.allowedRes
      capSpecs      := e.capSpecs.map fun s => {
        capName := s.capName
        argTy   := canonicalDataTy s.argTy
        resTy   := canonicalDataTy s.resTy
      }
      resSpecs      := e.resSpecs.map fun s => {
        resName  := s.resName
        argTy    := canonicalDataTy s.argTy
        handleTy := canonicalDataTy s.handleTy
      }
      allPurePublic := e.allPurePublic
    }
    specReferencedExports := m.specReferencedExports
  }
}

private def buildSpecSurface (p : LinkedProject) (modList : List ModuleManifestJson) : SpecSurfaceJson :=
  let items : List SpecItemJson :=
    modList.flatMap fun m =>
      let contractSpecs : List SpecItemJson := m.contracts.map fun c =>
        let parts :=
          (if c.hasReq then ["requires"] else []) ++
          (if c.hasEns then ["ensures"] else [])
        let tag := if parts.isEmpty then "contract" else String.intercalate " & " parts
        { kind := "contract", modName := m.modName, fnName := c.fnName,
          detail := s!"{c.sig} ({tag}; verify spec matches human intent)" }
      let effSpecs : List SpecItemJson := m.effects.map fun e =>
        let rowAll := e.allowedCaps ++ e.allowedRes
        let rowStr :=
          if rowAll.isEmpty then "never"
          else String.intercalate " | " (rowAll.map fun c => s!"\"{c}\"")
        { kind := "effect", modName := m.modName, fnName := e.fnName,
          detail := s!"Eff<{rowStr}, {e.retTy}> (verify capability/resource row matches human intent)" }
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
    let desc := match t.kind, t.calleeMod, t.calleeName with
      | "callRequires", some cm, some cn => s!"callRequires {t.fnName} -> {cm}.{cn}"
      | "refinement",   some cm, some cn => s!"refinement {t.fnName} -> {cm}.{cn}"
      | _, _, _ => s!"{t.kind} {t.fnName}"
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
    let effSecretTags := cm.effFns.flatMap fun fn =>
      (fn.paramTys.flatMap fun d => collectUnownedTags p d.toRTy) ++
      collectUnownedTags p fn.retTy.toRTy ++
      (fn.capSpecs.flatMap fun s => collectUnownedTags p s.argTy.toRTy ++ collectUnownedTags p s.resTy.toRTy) ++
      (fn.resSpecs.flatMap fun s => collectUnownedTags p s.argTy.toRTy ++ collectUnownedTags p s.handleTy.toRTy)
    let secretTags := dedupKeepFirst (collectUnownedTags p cm.base.expTy ++ effSecretTags)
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
    let contractJsons := cm.contracts.exportContracts.filterMap fun (fnName, ⟨sig, ec⟩) =>
      if ec.req.isLitTrue && ec.ens.isLitTrue then none
      else
        let pNames := placeholderParamNames sig.params.length
        some {
          fnName  := fnName
          sig     := sig.pretty
          hasReq  := !ec.req.isLitTrue
          hasEns  := !ec.ens.isLitTrue
          reqExpr := if dumpIr then some (prettyTerm pNames 0 ec.req) else none
          ensExpr := if dumpIr then some (prettyTerm ("res" :: pNames) 0 ec.ens) else none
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
      claimCounts     := claimCountsToJson pbtRes.claimCounts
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
  let specSurface := buildSpecSurface p modList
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
