import Lean.Data.Json
import SoundTs.Model.Cert

/-!
  SoundTs/Cli/Manifest.lean
  ==========================
  Deterministic IR manifest renderer ("print what you checked"): reverse-prints elaborated
  `Residual.Term` brand predicates and every residual `MultiOwnerGate` in `p.residualObls`.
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
  | .box tag a   => s!"Brand<{tag}>({prettyRTy a})"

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
  | _, _, .wrap tag _ e      => s!"seal({tag}, {prettyTerm names depth e})"
  | _, _, .trySeal tag _ p e => s!"{tag}.trySeal({prettyTerm names depth e} | pred=(v => {prettyTerm ["v"] 0 p}))"
  | _, _, .unwrap tag _ e    => s!"unwrap({tag}, {prettyTerm names depth e})"

/-! ## 2. Deterministic Manifest & JSON Check Report -/

structure ResidualGateJson where
  ownerMod : String
  tag      : String
  kind     : String
  envTys   : List String
  expr     : String
  deriving Repr, ToJson

structure BrandManifestJson where
  name     : String
  tag      : String
  ownerMod : String
  carrier  : String
  pred     : String
  deriving Repr, ToJson

structure ModuleManifestJson where
  modName       : String
  filePath      : String
  deps          : List String
  exports       : List (String × String)
  brands        : List BrandManifestJson
  secrets       : List String
  localResidual : List ResidualGateJson
  transResidual : List ResidualGateJson
  deriving Repr, ToJson

structure CheckReportJson where
  ok            : Bool
  manifest      : String
  modules       : List ModuleManifestJson
  totalResidual : Nat
  deriving Repr, ToJson

private def gateToJson {pol : BoundaryPolicy} : MultiOwnerGate tsPrimSig pol → ResidualGateJson
  | .wrapSite (m := m) (Γ := Γ) tag inner =>
      { ownerMod := m, tag := tag, kind := "wrap", envTys := formatEnvTys Γ, expr := prettyTerm [] 0 inner }
  | .trySealPred (m := m) (τ := τ) tag pred =>
      { ownerMod := m, tag := tag, kind := "trySeal", envTys := [s!"v: {prettyRTy τ}"], expr := prettyTerm ["v"] 0 pred }

private def renderGateLine (g : ResidualGateJson) : String :=
  let envPart := if g.envTys.isEmpty then "" else s!" ∀[{String.intercalate ", " g.envTys}]"
  s!"    - [{g.kind}] {g.ownerMod}.{g.tag}{envPart}: {g.expr}"

private def dedupStrings : List String → List String
  | []      => []
  | x :: xs =>
      let rest := dedupStrings xs
      if rest.contains x then rest else x :: rest

private def collectUnownedTags (p : VerifiedProject) : RTy tsPrimSig → List String
  | .int | .bool | .base _ | .tvar _ => []
  | .pair a b | .sum a b | .arr a b  => collectUnownedTags p a ++ collectUnownedTags p b
  | .list a                          => collectUnownedTags p a
  | .box tag a =>
      let rest := collectUnownedTags p a
      if p.isOwnedTag tag then rest else tag :: rest

private def renderModuleText (mm : ModuleManifestJson) : String :=
  let header := s!"module {mm.modName} ({mm.filePath})"
  let depsLine :=
    if mm.deps.isEmpty then "  deps: none"
    else "  deps: " ++ String.intercalate ", " mm.deps
  let brandLines := mm.brands.map fun b =>
    s!"  brand {b.tag} carrier={b.carrier} pred=(v => {b.pred})"
  let secretLines :=
    if mm.secrets.isEmpty then []
    else ["  secrets (non-interfering): " ++ String.intercalate ", " mm.secrets]
  let expLines := mm.exports.map fun (n, ty) =>
    s!"  export {n}: {ty}"
  let locLines :=
    if mm.localResidual.isEmpty then ["  local Γ: []"]
    else ("  local Γ:" :: mm.localResidual.map renderGateLine)
  let trLines :=
    if mm.transResidual.isEmpty then ["  transitive Γ: []"]
    else ("  transitive Γ:" :: mm.transResidual.map renderGateLine)
  String.intercalate "\n" ([header, depsLine] ++ brandLines ++ secretLines ++ expLines ++ locLines ++ trLines)

def buildCheckReport (p : VerifiedProject) : CheckReportJson :=
  let modList : List ModuleManifestJson := (List.finRange p.numMods).map fun i =>
    let cm := p.dag.impl i
    let sm := cm.surface
    let localBrands := p.decls.filter (fun cb => cb.info.owner == sm.modName)
    let brandJsons := localBrands.map fun cb => {
      name     := cb.info.localName
      tag      := cb.info.tag
      ownerMod := cb.info.owner
      carrier  := cb.info.carrier.pretty
      pred     := prettyTerm ["v"] 0 cb.pred
    }
    let secretTags := dedupStrings (collectUnownedTags p cm.base.expTy)
    {
      modName       := sm.modName
      filePath      := sm.filePath
      deps          := sm.depNames
      exports       := sm.exports.map fun (n, s) =>
        let tag := match s with
          | .fn f => if f.isBoundary then "[boundary] " else "[internal] "
          | .val _ => "[value] "
        (n, tag ++ s.pretty)
      brands        := brandJsons
      secrets       := secretTags
      localResidual := (p.localResidual i).map gateToJson
      transResidual := (p.residualObls i).map gateToJson
    }
  let manifestHeader :=
    "// SoundTS v0.1 Verified Manifest (generated directly from Residual.Term IR)\n" ++
    "// [P] Intact JS realm + Term seam (parser/elaborator + V8 ≡ Residual.denote) + Value seam (boundary/validateAndFreeze ≡ decodeDataVal + checkDataRel)\n"
  let manifestBody := String.intercalate "\n\n" (modList.map renderModuleText)
  let totalRes := modList.foldl (fun acc m => acc + m.localResidual.length) 0
  {
    ok            := true
    manifest      := manifestHeader ++ manifestBody
    modules       := modList
    totalResidual := totalRes
  }

end SoundTs
