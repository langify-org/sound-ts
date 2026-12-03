import Lean.Data.Json
import SoundTs.Cert

/-!
  SoundTs/Manifest.lean
  ======================
  1. Deterministic IR manifest renderer ("print what you checked"): reverse-prints elaborated
     `Residual.Term` brand predicates and every residual `MultiOwnerGate` in `p.residualObls`.
  2. Tagged JS↔JSON value codec over `DataTy` for differential testing (uses reserved `"$soundts"`
     tag for `undefined` and `bigint` so they are never conflated with `null`, strings, or numbers).
  3. Computational `evalProjectExport` (Term-seam differential oracle running `Residual.evalDAG`)
     and `validateProjectBrand` / `validateProjectBoundary` (Value-seam differential oracles
     running `decodeDataVal` + `checkDataRel`, proved `↔ Rel` by `checkDataRel_iff_rel`).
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

private def renderModuleText (mm : ModuleManifestJson) : String :=
  let header := s!"module {mm.modName} ({mm.filePath})"
  let depsLine :=
    if mm.deps.isEmpty then "  deps: none"
    else "  deps: " ++ String.intercalate ", " mm.deps
  let brandLines := mm.brands.map fun b =>
    s!"  brand {b.tag} carrier={b.carrier} pred=(v => {b.pred})"
  let expLines := mm.exports.map fun (n, ty) =>
    s!"  export {n}: {ty}"
  let locLines :=
    if mm.localResidual.isEmpty then ["  local Γ: []"]
    else ("  local Γ:" :: mm.localResidual.map renderGateLine)
  let trLines :=
    if mm.transResidual.isEmpty then ["  transitive Γ: []"]
    else ("  transitive Γ:" :: mm.transResidual.map renderGateLine)
  String.intercalate "\n" ([header, depsLine] ++ brandLines ++ expLines ++ locLines ++ trLines)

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

/-! ## 3. Tagged JS↔JSON Value Codec over `DataTy` (Differential Test Wire Format) -/

private def mkUndefJson : Json :=
  Json.mkObj [("$soundts", Json.str "undefined")]

private def mkBigIntJson (n : Int) : Json :=
  Json.mkObj [("$soundts", Json.str "bigint"), ("v", Json.str (toString n))]

private def isUndefJson (j : Json) : Bool :=
  match j with
  | .obj kvs => kvs.toList == [("$soundts", Json.str "undefined")]
  | _ => false

private def decodeBigIntJson (j : Json) : Except String Int :=
  match j with
  | .obj kvs =>
      if kvs.toList.length != 2 then .error "expected tagged bigint object"
      else
        match j.getObjVal? "$soundts", j.getObjVal? "v" with
        | .ok (.str "bigint"), .ok (.str s) =>
            match s.toInt? with
            | some n => .ok n
            | none   => .error s!"invalid bigint string '{s}'"
        | _, _ => .error "expected tagged bigint object"
  | _ => .error "expected tagged bigint object"

mutual
  def decodeBaseVal : (b : BaseTy) → Json → Except String (SemTy (fun _ => Unit) b.toRTy)
    | .str,  j => j.getStr?
    | .big,  j => decodeBigIntJson j
    | .bool, j => j.getBool?
    | .brand _ c, j => decodeBaseVal c j
    | .record fs, j =>
        match j with
        | .obj kvs =>
            if kvs.toList.length != fs.length then
              .error s!"record key count mismatch: expected {fs.length}, got {kvs.toList.length}"
            else
              decodeFieldsVal fs j
        | _ => .error "expected JSON object for record"

  def decodeFieldsVal : (fs : List (String × Bool × BaseTy)) → Json →
      Except String (SemTy (fun _ => Unit) (fieldsToRTy fs))
    | [], _ => .ok ()
    | (k, opt, b) :: rest, j => do
        let v ← decodeOptBaseVal opt b (← j.getObjVal? k)
        let r ← decodeFieldsVal rest j
        return (v, r)

  def decodeOptBaseVal : (opt : Bool) → (b : BaseTy) → Json →
      Except String (SemTy (fun _ => Unit) (optRTy opt b.toRTy))
    | false, b, j => decodeBaseVal b j
    | true,  b, j =>
        if isUndefJson j then .ok (.inr false)
        else do return .inl (← decodeBaseVal b j)
end

@[reducible] def decodeDataVal (d : DataTy) (j : Json) :
    Except String (SemTy (fun _ => Unit) d.toRTy) :=
  decodeOptBaseVal d.opt d.base j

mutual
  def encodeBaseVal : (b : BaseTy) → SemTy (fun _ => Unit) b.toRTy → Json
    | .str,  s => Json.str s
    | .big,  n => mkBigIntJson n
    | .bool, b => Json.bool b
    | .brand _ c, v => encodeBaseVal c v
    | .record fs, v => Json.mkObj (encodeFieldsVal fs v)

  def encodeFieldsVal : (fs : List (String × Bool × BaseTy)) →
      SemTy (fun _ => Unit) (fieldsToRTy fs) → List (String × Json)
    | [], _ => []
    | (k, opt, b) :: rest, (v, r) =>
        (k, encodeOptBaseVal opt b v) :: encodeFieldsVal rest r

  def encodeOptBaseVal : (opt : Bool) → (b : BaseTy) →
      SemTy (fun _ => Unit) (optRTy opt b.toRTy) → Json
    | false, b, v => encodeBaseVal b v
    | true,  b, .inl x => encodeBaseVal b x
    | true,  _, .inr _ => mkUndefJson
end

@[reducible] def encodeDataVal (d : DataTy) (v : SemTy (fun _ => Unit) d.toRTy) : Json :=
  encodeOptBaseVal d.opt d.base v

/-! ## 4. Term-Seam (`eval`) & Value-Seam (`validate`) Differential Oracles -/

private def projectSemExport (target : String) :
    (es : List (String × ExportSig)) → SemTy (fun _ => Unit) (exportsToRTy es) →
    Except String (Σ s : ExportSig, SemTy (fun _ => Unit) s.toRTy)
  | [], _ => .error s!"Export '{target}' not found."
  | (k, s) :: rest, (v, r) =>
      if k == target then .ok ⟨s, v⟩ else projectSemExport target rest r

private def applySemFn (ret : DataTy) :
    (ps : List DataTy) → SemTy (fun _ => Unit) (paramsToRTy ps ret.toRTy) →
    List Json → Except String (SemTy (fun _ => Unit) ret.toRTy)
  | [], f, [] => .ok (f ())
  | [p], f, [argJ] => do return f (← decodeDataVal p argJ)
  | p :: p2 :: ps, f, argJ :: rest => do
      let a ← decodeDataVal p argJ
      applySemFn ret (p2 :: ps) (f a) rest
  | _, _, _ => .error "Argument count mismatch."

def evalProjectExport (p : VerifiedProject) (rootMod exportName : String) (args : List Json) :
    Except String Json := do
  let some i := (List.finRange p.numMods).find? (fun i => (p.dag.impl i).base.modName == rootMod)
    | .error s!"Sound module '{rootMod}' not found."
  let cm := p.dag.impl i
  match evalDAG (ρ := fun _ => Unit) (p.dag.mapImpl (·.base)) i with
  | none => .error s!"DAG link evaluation failed at module '{rootMod}'."
  | some ⟨τ, val⟩ =>
      if hEq : τ = exportsToRTy cm.surface.exports then
        let recVal : SemTy (fun _ => Unit) (exportsToRTy cm.surface.exports) := hEq ▸ val
        let ⟨sig, expVal⟩ ← projectSemExport exportName cm.surface.exports recVal
        match sig, expVal with
        | .fn f, fnVal =>
            let out ← applySemFn f.ret f.params fnVal args
            .ok (encodeDataVal f.ret out)
        | .val d, v =>
            if args.isEmpty then .ok (encodeDataVal d v)
            else .error s!"Export '{exportName}' is not a function."
      else .error "Internal export type mismatch in evalDAG."

/-- Value-seam oracle for a declared brand (`Brand.trySeal`): runs `decodeDataVal` followed by
    `checkDataRel` (proved `↔ Rel` by `checkDataRel_iff_rel`). -/
def validateProjectBrand (p : VerifiedProject) (brandTag : String) (valJ : Json) :
    Except String (Bool × String) := do
  let some cb := p.decls.find? (fun b => b.info.tag == brandTag)
    | .error s!"Unknown brand tag '{brandTag}'."
  let d : DataTy := .plain (.brand cb.info.tag cb.info.carrier)
  match decodeDataVal d valJ with
  | .error _ => .ok (false, "shape")
  | .ok v    =>
      if checkDataRel p.decls d v then .ok (true, "ok")
      else .ok (false, "predicate")

private def validateArgList (p : VerifiedProject) : List DataTy → List Json → Bool × String
  | [], [] => (true, "ok")
  | d :: ds, j :: js =>
      match decodeDataVal d j with
      | .error _ => (false, "shape")
      | .ok v =>
          if checkDataRel p.decls d v then validateArgList p ds js
          else (false, "predicate")
  | _, _ => (false, "arity")

/-- Value-seam oracle for an exported `boundary` function's argument tuple: runs `decodeDataVal`
    + `checkDataRel` on every argument. -/
def validateProjectBoundary (p : VerifiedProject) (rootMod exportName : String) (args : List Json) :
    Except String (Bool × String) := do
  let some i := (List.finRange p.numMods).find? (fun i => (p.dag.impl i).base.modName == rootMod)
    | .error s!"Sound module '{rootMod}' not found."
  let cm := p.dag.impl i
  match cm.surface.exports.find? (fun e => e.1 == exportName) with
  | some (_, .fn f) =>
      if f.isBoundary then .ok (validateArgList p f.params args)
      else .error s!"Export '{exportName}' is an internal function, not wrapped in boundary(...)."
  | some (_, .val _) => .error s!"Export '{exportName}' is not a function."
  | none => .error s!"Export '{exportName}' not found in '{rootMod}'."

end SoundTs
