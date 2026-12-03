import SoundTs.Kernel.MiniTsSpec
import SoundTs.Kernel.RawAst
import SoundTs.Kernel.TsType
import SoundTs.Kernel.CoreAst

/-!
# SoundTs.Kernel.Elaborate

Single-pass, define-before-use closed-world whitelist elaborator (`RawTsFile → CoreModule`)
walking TypeScript's mechanically dumped raw `Json` AST directly into 7-ctor `CoreTerm` +
single-stream `sigLines` (ZERO intermediate `Surf*` AST layer!):
- Define-before-use lexical DAG eliminates intra-module recursive types, direct/mutual/indirect
  recursion, and top-level TDZ forward references BY CONSTRUCTION.
- Unified `MiniTy` (`TsType.lean`) + typed `OpSpec`/`MethodSpec` tables enforce Axiom 2 disjoint
  shapes, strict operator typing, array method parametricity, `deepEqual` observability, and deep immutability.
- Capability-attenuation `Sealed.private(name, pred?)` + `export const Brand = sealer.brand`
  eliminates `Sealed.withSeal` and `export { ... }`.
-/

namespace SoundTs.Kernel

open Lean (Json)

/-! ### 1. `ElabM` Monad & Scope Structures -/

private structure ElabScope where
  valScope       : List String := []
  tyScope        : List String := []
  pubValScope    : List String := []
  pubTyScope     : List String := []
  localSealeds   : List (String × String × Bool) := [] -- (localVarName, brandName, hasPred)
  rawAdapterVals : List String := []
  inEffectGen    : Bool := false
  deriving Inhabited

/-- Bind local value names, cleanly shadowing any outer local sealed brand or raw adapter import. -/
private def ElabScope.bindVals (sc : ElabScope) (nms : List String) : ElabScope :=
  { sc with
    valScope       := nms ++ sc.valScope
    localSealeds   := sc.localSealeds.filter fun p => !nms.any (· == p.1)
    rawAdapterVals := sc.rawAdapterVals.filter fun r => !nms.any (· == r) }

private structure ElabState where
  filePath         : String
  typeTable        : TypeTable := #[]
  usedSealedBrands : List String := []
  diags            : List DiagnosticIR := []

private abbrev ElabM := StateM ElabState

private def getTT : ElabM TypeTable := return (← get).typeTable

private def addDiag (code message : String) (sp : SpanIR) : ElabM Unit :=
  modify fun st => { st with diags := st.diags ++ [{ filePath := st.filePath, code, message, span := sp }] }

private def checkModifiers (allowed mods : List String) (sp : SpanIR) : ElabM Unit := do
  for m in mods do
    if !allowed.any (· == m) then
      addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Modifier `{m}` is not allowed here in Mini-TS." sp

private def exprTy (tt : TypeTable) (e : Json) : Option MiniTy :=
  (jMeta e).map fun m => decodeMiniTy tt m.tyId

private def soundTsSym (e : Json) : String := ((jMeta e).map (·.soundTsSymbol)).getD ""

private def isSoundTsIdent (e : Json) (sym : String) : Bool :=
  jKind e == "Identifier" && soundTsSym e == sym

private def isSoundTsMember (e : Json) (nsSym member : String) : Bool :=
  jKind e == "PropertyAccessExpression" && !jHas e "questionDotToken" &&
  match jField? e "expression", (jField? e "name").bind jIdentText? with
  | some obj, some pNm => soundTsSym obj == nsSym && pNm == member
  | _, _ => false

private def isDirectCallOnlySym (sym : String) : Bool :=
  sym == "Sealed" || sym == "IntRange" || sym == "external" || sym == "law" || sym == "deepEqual"

private def parseSafeIntText (raw : String) : Option Int :=
  (raw.replace "_" "").toInt?

private partial def parseIntLitJson (e : Json) : Option Int :=
  match jKind e with
  | "NumericLiteral" => parseSafeIntText (jStr e "srcText")
  | "PrefixUnaryExpression" =>
      if jStr e "operator" == "MinusToken" then (jField? e "operand").bind parseIntLitJson |>.map (- ·)
      else none
  | "ParenthesizedExpression" => (jField? e "expression").bind parseIntLitJson
  | _ => none

private def branchStmts (j : Json) : List Json :=
  if jKind j == "Block" then jArr j "statements" else [j]

/-! ### 2. Fail-Closed Type & Parameter Elaboration Directly on Raw `Json` -/

private def primTypeKeywords : List String :=
  ["StringKeyword", "NumberKeyword", "BooleanKeyword", "BigIntKeyword", "UndefinedKeyword",
   "NullKeyword", "VoidKeyword", "NeverKeyword", "AnyKeyword", "UnknownKeyword", "ObjectKeyword", "SymbolKeyword"]

mutual
  private partial def elabTypeParams (baseTys valScope : List String)
      (tps : List Json) : ElabM (List String × List String) := do
    -- Axiom 3: define-before-use on type parameter constraints (eliminates F-bounded `Omega` loops!).
    let mut tyScopeCur := baseTys
    let mut names : List String := []
    for tp in tps do
      if let some c := jField? tp "constraint" then elabType tyScopeCur valScope c
      if let some d := jField? tp "default" then elabType tyScopeCur valScope d
      let nm := (jField? tp "name").map (jStr · "text") |>.getD ""
      tyScopeCur := nm :: tyScopeCur
      names := names ++ [nm]
    pure (names, tyScopeCur)

  private partial def elabTupleElem (tyScope valScope : List String) (el : Json) : ElabM Unit := do
    let sp := jSpan el
    match jKind el with
    | "NamedTupleMember" =>
        if jHas el "questionToken" then
          addDiag "SOUNDTS_OPTIONAL_PROP_FORBIDDEN"
            "Optional tuple elements (`?`) are forbidden in Mini-TS; use `T | undefined`." sp
        else if let some inner := jField? el "type" then
          if jHas el "dotDotDotToken" && jKind inner == "ArrayType" then
            if let some aEl := jField? inner "elementType" then elabType tyScope valScope aEl
          else elabType tyScope valScope inner
    | "OptionalType" =>
        addDiag "SOUNDTS_OPTIONAL_PROP_FORBIDDEN"
          "Optional tuple elements (`?`) are forbidden in Mini-TS; use `T | undefined`." sp
    | "RestType" =>
        if let some inner := jField? el "type" then
          if jKind inner == "ArrayType" then
            if let some aEl := jField? inner "elementType" then elabType tyScope valScope aEl
          else elabType tyScope valScope inner
    | _ => elabType tyScope valScope el

  private partial def elabType (tyScope valScope : List String) (j : Json) : ElabM Unit := do
    let k := jKind j
    let sp := jSpan j
    if k == "ParenthesizedType" then
      match jField? j "type" with
      | some inner => elabType tyScope valScope inner
      | none => addDiag "SOUNDTS_UNSUPPORTED_TYPE" s!"Type syntax `{k}` is not in the Mini-TS whitelist." sp
    else if primTypeKeywords.any (· == k) then
      if !allowedPrimTypeKeywords.any (· == k) then
        addDiag "SOUNDTS_UNSUPPORTED_TYPE" s!"Type `{k}` is not in the Mini-TS whitelist." sp
    else match k with
    | "LiteralType" =>
        let ok := match jField? j "literal" with
          | some lit =>
              let lk := jKind lit
              lk == "NullKeyword" || lk == "StringLiteral" || lk == "NumericLiteral" ||
              lk == "TrueKeyword" || lk == "FalseKeyword" ||
              (lk == "PrefixUnaryExpression" && jStr lit "operator" == "MinusToken" &&
                (jField? lit "operand").map jKind == some "NumericLiteral")
          | none => false
        if !ok then
          addDiag "SOUNDTS_UNSUPPORTED_TYPE" s!"Type syntax `{k}` is not in the Mini-TS whitelist." sp
    | "UnionType" | "IntersectionType" =>
        for m in jArr j "types" do elabType tyScope valScope m
    | "ArrayType" =>
        addDiag "SOUNDTS_NON_READONLY_ARRAY" "Mutable array type `T[]` is forbidden in Mini-TS; use `readonly T[]`." sp
        if let some el := jField? j "elementType" then elabType tyScope valScope el
    | "TupleType" =>
        addDiag "SOUNDTS_NON_READONLY_ARRAY" "Mutable tuple type `[...]` is forbidden in Mini-TS; use `readonly [...]`." sp
        for el in jArr j "elements" do elabTupleElem tyScope valScope el
    | "TypeOperator" =>
        if jStr j "operator" == "ReadonlyKeyword" then
          match jField? j "type" with
          | some inner =>
              match jKind inner with
              | "ArrayType" =>
                  if let some el := jField? inner "elementType" then elabType tyScope valScope el
              | "TupleType" =>
                  for el in jArr inner "elements" do elabTupleElem tyScope valScope el
              | _ => addDiag "SOUNDTS_UNSUPPORTED_TYPE" "Type syntax `TypeOperator` is not in the Mini-TS whitelist." sp
          | none => addDiag "SOUNDTS_UNSUPPORTED_TYPE" "Type syntax `TypeOperator` is not in the Mini-TS whitelist." sp
        else addDiag "SOUNDTS_UNSUPPORTED_TYPE" "Type syntax `TypeOperator` is not in the Mini-TS whitelist." sp
    | "TypeLiteral" =>
        for m in jArr j "members" do
          let msp := jSpan m
          if jKind m != "PropertySignature" then
            addDiag "SOUNDTS_UNSUPPORTED_TYPE"
              s!"Unsupported object type member `{jKind m}` in Mini-TS; only `readonly` property signatures are allowed." msp
          else match (jField? m "name").bind jStaticKey? with
            | none =>
                addDiag "SOUNDTS_UNSUPPORTED_TYPE"
                  "Unsupported object type member `ComputedPropertySignature` in Mini-TS; only `readonly` property signatures are allowed." msp
            | some fName =>
                if !(jMods m).any (· == "readonly") then
                  addDiag "SOUNDTS_NON_READONLY_PROP" s!"Property `{fName}` in `*.sound.ts` must be `readonly`." msp
                if jHas m "questionToken" then
                  addDiag "SOUNDTS_OPTIONAL_PROP_FORBIDDEN"
                    s!"Optional property (`?`) `{fName}` is forbidden in Mini-TS; use `readonly prop: T | undefined`." msp
                if let some ft := jField? m "type" then elabType tyScope valScope ft
    | "FunctionType" =>
        let (_, tyScope') ← elabTypeParams tyScope valScope (jArr j "typeParameters")
        for p in jArr j "parameters" do
          if jHas p "questionToken" || jHas p "dotDotDotToken" || jHas p "initializer" then
            addDiag "SOUNDTS_UNSUPPORTED_TYPE"
              "Optional (`?`), default, and rest (`...`) parameters are forbidden in Mini-TS function types; use `T | undefined`." (jSpan p)
          if let some pt := jField? p "type" then elabType tyScope' valScope pt
        if let some rt := jField? j "type" then elabType tyScope' valScope rt
    | "TypeQuery" =>
        match (jField? j "exprName").bind jIdentText? with
        | some ident =>
            if !valScope.any (· == ident) then
              addDiag "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT"
                s!"`typeof {ident}` references unavailable or non-exported symbol `{ident}` (must be defined before use)." sp
        | none =>
            addDiag "SOUNDTS_UNSUPPORTED_TYPE" "Type syntax `QualifiedTypeQuery` is not in the Mini-TS whitelist." sp
    | "TypeReference" =>
        match (jField? j "typeName").bind jIdentText? with
        | some name =>
            let tt ← getTT
            if !tyScope.any (· == name) && !allowedAmbientTypes.any (· == name) then
              addDiag "SOUNDTS_UNSUPPORTED_TYPE_REF"
                s!"Type `{name}` is not in the Mini-TS define-before-use type scope (recursive types, non-exported local types, and ambient mutable/unsafe types are forbidden)." sp
            for (actId, tgtId) in jInstPairs j do
              if !tsShapeCompat tt actId tgtId then
                addDiag "SOUNDTS_UNSUPPORTED_TYPE"
                  s!"Type argument to `{name}` violates disjoint-shape constraint (structural upcast into record type is forbidden)." sp
            for a in jArr j "typeArguments" do elabType tyScope valScope a
        | none =>
            addDiag "SOUNDTS_UNSUPPORTED_TYPE" "Type syntax `QualifiedTypeName` is not in the Mini-TS whitelist." sp
    | _ =>
        addDiag "SOUNDTS_UNSUPPORTED_TYPE" s!"Type syntax `{k}` is not in the Mini-TS whitelist." sp
end

private def elabParamList (tyScope valScope : List String) (params : List Json) :
    ElabM (List CoreParam) := do
  let tt ← getTT
  let mut out : List CoreParam := []
  for p in params do
    let sp := jSpan p
    if jHas p "questionToken" then
      addDiag "SOUNDTS_OPTIONAL_PROP_FORBIDDEN"
        "Optional parameter (`?`) is forbidden in Mini-TS; use `x: T | undefined`." sp
    else if jHas p "initializer" then
      addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Default parameter values (`= ...`) are forbidden in Mini-TS." sp
    else if jHas p "dotDotDotToken" then
      addDiag "SOUNDTS_UNSUPPORTED_SYNTAX"
        "Rest parameters (`...args`) are forbidden in Mini-TS; pass a `readonly T[]` parameter." sp
    if let some t := jField? p "type" then elabType tyScope valScope t
    match (jField? p "name").bind jIdentText? with
    | some nm =>
        out := out ++ [{ name := nm, rangeBounds := (jMeta p).bind fun m => (decodeMiniTy tt m.tyId).rangeBounds? }]
    | none =>
        addDiag "SOUNDTS_UNSUPPORTED_SYNTAX"
          "Unsupported parameter pattern in Mini-TS; use simple identifiers." sp
  pure out

/-! ### 3. Unified `MiniTy` Axiom 2, Operator, Boolean & Array-Method Discipline Helpers -/

private def checkShapePair (tt : TypeTable) (actId tgtId : Nat) (sp : SpanIR) : ElabM Unit := do
  if !tsShapeCompat tt actId tgtId then
    addDiag "SOUNDTS_UNSUPPORTED_TYPE"
      "Structural shape upcast (primitive/array/function/brand into an object record type) is forbidden in Mini-TS." sp

private def isSupportedExprNode (e : Json) : Bool :=
  match jKind e with
  | "NumericLiteral" | "StringLiteral" | "TrueKeyword" | "FalseKeyword" | "NullKeyword" | "Identifier"
  | "ParenthesizedExpression" | "PrefixUnaryExpression" | "BinaryExpression" | "ConditionalExpression"
  | "ArrayLiteralExpression" | "ObjectLiteralExpression" | "ArrowFunction" | "FunctionExpression"
  | "YieldExpression" => true
  | "PropertyAccessExpression" | "ElementAccessExpression" | "CallExpression" => !jHas e "questionDotToken"
  | _ => false

private def checkExprTypeAxiom2 (e : Json) : ElabM Unit := do
  if !isSupportedExprNode e then return ()
  let tt ← getTT
  let sp := jSpan e
  match jMeta e with
  | none =>
      addDiag "SOUNDTS_UNSUPPORTED_TYPE" "Cannot verify expression type without TypeChecker metadata (fail-closed)." sp
  | some m =>
      if m.soundTsSymbol.isEmpty && (decodeMiniTy tt m.tyId).hasUnsafeAny then
        addDiag "SOUNDTS_UNSUPPORTED_TYPE"
          s!"Expression type `{m.typeText}` contains forbidden `any`/`unknown`/ambient-class type." sp
      if let some ctxId := m.ctxTyId then
        checkShapePair tt m.tyId ctxId sp
      for (actId, tgtId) in m.callArgPairs do
        checkShapePair tt actId tgtId sp

private def checkBoolExpr (ctx : String) (e : Json) : ElabM Unit := do
  let tt ← getTT
  match jMeta e with
  | some m =>
      let ty := decodeMiniTy tt m.tyId
      if !ty.isOnlyBool || ty.hasTypeParam then
        addDiag "SOUNDTS_NON_BOOLEAN_CONDITION"
          s!"{ctx} requires a strict `boolean` expression (truthiness coercion on `{m.typeText}` is forbidden in Mini-TS)." (jSpan e)
  | none =>
      addDiag "SOUNDTS_NON_BOOLEAN_CONDITION" s!"{ctx} requires TypeChecker metadata for strict `boolean` check." (jSpan e)

/-- Axiom 4: Strict `boolean` return check for ALL predicate callbacks (`filter`/`some`/`every`/`find`/`findIndex`, `Sealed`, `law`). -/
private def checkStrictBoolPred (ctx : String) (fnExpr : Json) : ElabM Unit := do
  let tt ← getTT
  match (exprTy tt fnExpr).bind MiniTy.retTy? with
  | some rty =>
      if !rty.isOnlyBool || rty.hasTypeParam then
        addDiag "SOUNDTS_NON_BOOLEAN_CONDITION"
          s!"{ctx} must return a strict `boolean` (truthiness coercion or non-boolean/curried return is forbidden in Mini-TS)." (jSpan fnExpr)
  | none =>
      addDiag "SOUNDTS_NON_BOOLEAN_CONDITION" s!"{ctx} must be a callable predicate returning strict `boolean`." (jSpan fnExpr)

private def checkBinOpTypes (spec : BinOpSpec) (lhs rhs : Json) (sp : SpanIR) : ElabM Unit := do
  let tt ← getTT
  match jMeta lhs, jMeta rhs with
  | some lm, some rm =>
      let lty := decodeMiniTy tt lm.tyId
      let rty := decodeMiniTy tt rm.tyId
      match spec.rule with
      | .numStrOrBigInt =>
          if lty.hasTypeParam || rty.hasTypeParam then
            addDiag "SOUNDTS_POLYMORPHIC_EQUALITY"
              "`+` is forbidden on generic type parameters (blocks implicit `.toString()` coercion and preserves parametricity)." sp
          else if !((lty.isOnlyNum && rty.isOnlyNum) ||
                    (lty.isOnlyStr && rty.isOnlyStr) ||
                    (lty.isOnlyBigInt && rty.isOnlyBigInt)) then
            addDiag "SOUNDTS_UNSUPPORTED_OPERATOR"
              s!"`+` requires matching `number`, `string`, or `bigint` operands (got `{lm.typeText}` + `{rm.typeText}`; implicit string coercion is forbidden)." sp
      | .numOrBigInt =>
          if !((lty.isOnlyNum && rty.isOnlyNum) || (lty.isOnlyBigInt && rty.isOnlyBigInt)) then
            addDiag "SOUNDTS_UNSUPPORTED_OPERATOR"
              s!"Operator `{spec.sym}` requires matching `number` or `bigint` operands (got `{lm.typeText}`, `{rm.typeText}`)." sp
      | .boolOnly =>
          checkBoolExpr s!"Logical `{spec.sym}` LHS" lhs
          checkBoolExpr s!"Logical `{spec.sym}` RHS" rhs
      | .eqRule =>
          if lty.hasTypeParam || rty.hasTypeParam then
            addDiag "SOUNDTS_POLYMORPHIC_EQUALITY"
              "`===`/`!==` is forbidden on generic type parameters (breaks relational parametricity)." sp
          else if !((lty.isOnlyPrimEqOrNever && rty.isOnlyPrimEqOrNever) ||
                    lty.isOnlyNullish || rty.isOnlyNullish) then
            addDiag "SOUNDTS_UNSUPPORTED_EQUALITY"
              "`===`/`!==` is only allowed on primitive types or `undefined`/`null` checks; use `deepEqual(a, b)` for structural comparison." sp
  | _, _ =>
      addDiag "SOUNDTS_UNSUPPORTED_OPERATOR" s!"Cannot verify operator `{spec.sym}` without TypeChecker metadata." sp

private def checkUnOpTypes (spec : UnOpSpec) (arg : Json) (sp : SpanIR) : ElabM Unit := do
  let tt ← getTT
  match spec.rule with
  | .boolOnly => checkBoolExpr "Logical `!`" arg
  | .numOrBigInt =>
      match jMeta arg with
      | some m =>
          let ty := decodeMiniTy tt m.tyId
          if !(ty.isOnlyNum || ty.isOnlyBigInt) then
            addDiag "SOUNDTS_UNSUPPORTED_OPERATOR"
              s!"Unary `-` requires `number` or `bigint` (got `{m.typeText}`)." sp
      | none =>
          addDiag "SOUNDTS_UNSUPPORTED_OPERATOR" "Cannot verify unary `-` without TypeChecker metadata." sp

private def checkArrayMethodRule (spec : MethodSpec) (args : List Json) : ElabM Unit := do
  if spec.boolRet then
    if let some fnArg := args[0]? then
      checkStrictBoolPred s!"Array `.{spec.name}(...)` callback" fnArg

/-! ### 4. Fail-Closed Expression & Statement Lowering -> 7-Ctor ANF `CoreTerm` -/

mutual
  private partial def elabExpr (sc : ElabScope) (e : Json) : ElabM CoreTerm := do
    checkExprTypeAxiom2 e
    let k := jKind e
    let sp := jSpan e
    match k with
    | "NumericLiteral" =>
        let t := jStr e "srcText"
        pure (match parseSafeIntText t with | some iv => .lit (.int iv) sp | none => .lit (.num t) sp)
    | "StringLiteral" => pure (.lit (.str (jStr e "text")) sp)
    | "TrueKeyword"   => pure (.lit (.bool true) sp)
    | "FalseKeyword"  => pure (.lit (.bool false) sp)
    | "NullKeyword"   => pure (.lit .null sp)
    | "ParenthesizedExpression" =>
        match jField? e "expression" with | some i => elabExpr sc i | none => pure (.lit .unit sp)
    | "Identifier" =>
        let name := jStr e "text"
        let sym := soundTsSym e
        if sc.rawAdapterVals.any (· == name) then
          addDiag "SOUNDTS_RAW_IMPORT_OUTSIDE_EXTERNAL"
            s!"Raw JS value `{name}` from `*.raw.ts` can ONLY be passed as `fn:` inside top-level `external(\{ ... })`." sp
          pure (.lit .unit sp)
        else if isDirectCallOnlySym sym then
          addDiag "SOUNDTS_TOP_LEVEL_FACTORY_ONLY"
            s!"`{sym}` can only appear in direct call position (no aliasing, parenthesization, or wrapping)." sp
          pure (.lit .unit sp)
        else if sc.valScope.any (· == name) || allowedAmbientValues.any (· == name) then
          pure (.var name sp)
        else
          addDiag "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT"
            s!"Identifier `{name}` is not in the Mini-TS define-before-use value scope (recursion, forward TDZ refs, and ambient globals are forbidden)." sp
          pure (.lit .unit sp)
    | "PrefixUnaryExpression" =>
        let op := jStr e "operator"
        match allowedUnaryOps.find? (·.syntaxKind == op), jField? e "operand" with
        | some spec, some arg =>
            checkUnOpTypes spec arg sp
            pure (.app (.un op) [← elabExpr sc arg] sp)
        | _, _ =>
            addDiag "SOUNDTS_UNSUPPORTED_OPERATOR" s!"Unary operator `{op}` is not in the Mini-TS whitelist." sp
            pure (.lit .unit sp)
    | "BinaryExpression" =>
        let op := (jField? e "operatorToken").map jKind |>.getD ""
        match allowedBinaryOps.find? (·.syntaxKind == op), jField? e "left", jField? e "right" with
        | some spec, some lhs, some rhs =>
            checkBinOpTypes spec lhs rhs sp
            pure (.app (.bin op) [← elabExpr sc lhs, ← elabExpr sc rhs] sp)
        | _, _, _ =>
            addDiag "SOUNDTS_UNSUPPORTED_OPERATOR" s!"Binary operator `{op}` is not in the Mini-TS whitelist." sp
            pure (.lit .unit sp)
    | "ConditionalExpression" =>
        match jField? e "condition", jField? e "whenTrue", jField? e "whenFalse" with
        | some c, some t, some f =>
            checkBoolExpr "Ternary condition `?:`" c
            pure (.branch (← elabExpr sc c) (← elabExpr sc t) (← elabExpr sc f) sp)
        | _, _, _ => pure (.lit .unit sp)
    | "ArrayLiteralExpression" => pure (.app .array (← (jArr e "elements").mapM (elabExpr sc)) sp)
    | "ObjectLiteralExpression" =>
        let mut keys : List String := []
        let mut vals : List CoreTerm := []
        for f in jArr e "properties" do
          let fk := jKind f
          let fsp := jSpan f
          match fk with
          | "PropertyAssignment" =>
              match (jField? f "name").bind jStaticKey?, jField? f "initializer" with
              | some key, some ve =>
                  if key == "__proto__" then
                    addDiag "SOUNDTS_FORBIDDEN_MEMBER" "`__proto__` property assignment in object literals is forbidden in Mini-TS." fsp
                  else
                    keys := keys ++ [key]; vals := vals ++ [← elabExpr sc ve]
              | none, _ =>
                  addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Object literal member `ComputedPropertyName` (or computed key) is not in the Mini-TS whitelist." fsp
              | _, none => pure ()
          | "ShorthandPropertyAssignment" =>
              if let some nm := jField? f "name" then
                let key := jStr nm "text"
                if key == "__proto__" then
                  addDiag "SOUNDTS_FORBIDDEN_MEMBER" "`__proto__` property assignment in object literals is forbidden in Mini-TS." fsp
                else
                  keys := keys ++ [key]; vals := vals ++ [← elabExpr sc nm]
          | _ =>
              addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Object literal member `{fk}` (or computed key) is not in the Mini-TS whitelist." fsp
        pure (.app (.obj keys) vals sp)
    | "PropertyAccessExpression" =>
        if jHas e "questionDotToken" then
          addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Expression syntax `OptionalChain` is not in the Mini-TS whitelist." sp
          return .lit .unit sp
        let tt ← getTT
        let obj := (jField? e "expression").getD .null
        match (jField? e "name").bind jIdentText? with
        | none =>
            addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Unsupported non-identifier property access in Mini-TS." sp
            return .lit .unit sp
        | some propName =>
            let objSym := soundTsSym obj
            let objMeta := jMeta obj
            let objTy := (exprTy tt obj).getD .never
            let cObj ← elabExpr sc obj
            if forbiddenProtoProps.any (· == propName) then
              addDiag "SOUNDTS_FORBIDDEN_MEMBER" s!"Prototype/reflection member `.{propName}` is forbidden in Mini-TS." sp
              return .lit .unit sp
            else if objSym == "Effect" then
              if !allowedEffectMembers.any (· == propName) then
                addDiag "SOUNDTS_UNSUPPORTED_MEMBER" s!"`Effect.{propName}` is not in the Mini-TS `Effect` whitelist." sp
            else if objSym == "Decode" then
              if !allowedDecodeMembers.any (· == propName) then
                addDiag "SOUNDTS_UNSUPPORTED_MEMBER" s!"`Decode.{propName}` is not in the Mini-TS `Decode` whitelist." sp
            else if objSym == "Arr" then
              if !allowedArrMembers.any (· == propName) then
                addDiag "SOUNDTS_UNSUPPORTED_MEMBER" s!"`Arr.{propName}` is not in the Mini-TS `Arr` whitelist." sp
            else if objTy.hasArr then
              if objTy.isOnlyArr && allowedBuiltinProps.any (· == propName) then pure ()
              else if objTy.isOnlyArr && allowedArrayMethods.any (·.name == propName) then
                addDiag "SOUNDTS_METHOD_TEAROFF_FORBIDDEN"
                  s!"Detached array method `.{propName}` is forbidden (throws `TypeError` when unbound); invoke `arr.{propName}(...)` directly." sp
              else
                addDiag "SOUNDTS_UNSUPPORTED_ARRAY_METHOD"
                  s!"Array member `.{propName}` is not in the Mini-TS pure whitelist (or receiver is a mixed union)." sp
            else if objTy.hasStr then
              if objTy.isOnlyStr && allowedBuiltinProps.any (· == propName) then pure ()
              else if objTy.isOnlyStr && allowedStringMethods.any (·.name == propName) then
                addDiag "SOUNDTS_METHOD_TEAROFF_FORBIDDEN"
                  s!"Detached string method `.{propName}` is forbidden (throws `TypeError` when unbound); invoke `str.{propName}(...)` directly." sp
              else
                addDiag "SOUNDTS_UNSUPPORTED_MEMBER"
                  s!"String member `.{propName}` is not in the Mini-TS pure whitelist (or receiver is a mixed union)." sp
            else
              match objMeta with
              | some m =>
                  if !(decodeMiniTy tt m.tyId).ownProps.any (· == propName) then
                    addDiag "SOUNDTS_UNSUPPORTED_MEMBER"
                      s!"Property `.{propName}` is not a declared own property on receiver type `{m.typeText}`." sp
              | none =>
                  addDiag "SOUNDTS_UNSUPPORTED_MEMBER"
                    s!"Cannot verify property `.{propName}` without TypeChecker metadata." sp
            pure (.app (if objTy.isOnlyArr && propName == "length" then .arrLen else .prop propName) [cObj] sp)
    | "ElementAccessExpression" =>
        if jHas e "questionDotToken" then
          addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Expression syntax `OptionalChain` is not in the Mini-TS whitelist." sp
          return .lit .unit sp
        let tt ← getTT
        let obj := (jField? e "expression").getD .null
        let idx := (jField? e "argumentExpression").getD .null
        let objTy := (exprTy tt obj).getD .never
        let idxTy := (exprTy tt idx).getD .never
        if objTy.isOnlyRoTup then
          match parseIntLitJson idx, objTy.tupleLen? with
          | some iv, some len =>
              if !(iv >= 0 && iv < len) then
                addDiag "SOUNDTS_DYNAMIC_INDEX" s!"Tuple index {iv} is out of bounds for tuple of length {len}." (jSpan idx)
          | _, _ =>
              addDiag "SOUNDTS_DYNAMIC_INDEX"
                "Dynamic indexing on fixed-length tuples is forbidden (`tsc` does not widen to `| undefined`); use a literal index `tuple[0]`." (jSpan idx)
        else if !(objTy.isOnlyArr && idxTy.isOnlyNum) then
          addDiag "SOUNDTS_DYNAMIC_INDEX"
            "Element indexing is only allowed on arrays with numeric indices or fixed-length tuples with literal indices." sp
        pure (.app .index [← elabExpr sc obj, ← elabExpr sc idx] sp)
    | "ArrowFunction" =>
        checkModifiers [] (jMods e) sp
        let (_, tyScope') ← elabTypeParams sc.tyScope sc.valScope (jArr e "typeParameters")
        let coreParams ← elabParamList tyScope' sc.valScope (jArr e "parameters")
        if let some rt := jField? e "type" then elabType tyScope' sc.valScope rt
        let sc' := { sc.bindVals (coreParams.map (·.name)) with tyScope := tyScope', inEffectGen := false }
        let cBody ← match jField? e "body" with
          | some b => if jKind b == "Block" then elabStmts sc' (jArr b "statements") else elabExpr sc' b
          | none   => pure (.lit .unit sp)
        pure (.lam coreParams cBody sp)
    | "YieldExpression" =>
        if !sc.inEffectGen then
          addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`yield*` is only allowed inside `Effect.gen(function* () { ... })`." sp
          return .lit .unit sp
        if !jHas e "asteriskToken" then
          addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Plain `yield` is forbidden in `Effect.gen`; use `yield*`." sp
          return .lit .unit sp
        match jField? e "expression" with
        | some arg => pure (.app .yieldStar [← elabExpr sc arg] sp)
        | none     => pure (.lit .unit sp)
    | "CallExpression" =>
        if jHas e "questionDotToken" then
          addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Expression syntax `OptionalCall` is not in the Mini-TS whitelist." sp
          return .lit .unit sp
        let callee := (jField? e "expression").getD .null
        let args := jArr e "arguments"
        for ta in jArr e "typeArguments" do elabType sc.tyScope sc.valScope ta
        if isSoundTsMember callee "Effect" "gen" then
          let _ ← elabExpr sc callee
          match args with
          | [g] =>
              if jKind g != "FunctionExpression" then
                addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`Effect.gen` expects a single `function* () { ... }` argument." sp
                return .lit .unit sp
              let gsp := jSpan g
              checkModifiers [] (jMods g) gsp
              if !jHas g "asteriskToken" || !jHas g "body" then
                addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`Effect.gen` only accepts `function* () { ... }`." gsp
                return .lit .unit sp
              if !(jArr g "parameters").isEmpty then
                addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`Effect.gen` generator `function* ()` must not declare parameters." gsp
              if let some rt := jField? g "type" then elabType sc.tyScope sc.valScope rt
              let bodyStmts := (jField? g "body").map (jArr · "statements") |>.getD []
              return .lam [] (← elabStmts { sc with inEffectGen := true } bodyStmts) sp
          | _ =>
              addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`Effect.gen` expects a single `function* () { ... }` argument." sp
              return .lit .unit sp
        if isSoundTsMember callee "Sealed" "seal" then
          match args with
          | [bArg, a0] =>
              match jIdentText? bArg with
              | some bVar =>
                  match sc.localSealeds.find? (·.1 == bVar) with
                  | some (_, bName, hasPred) =>
                      if hasPred then
                        modify fun st => { st with usedSealedBrands := bName :: st.usedSealedBrands }
                      return .app (.seal "unchecked" bName) [← elabExpr sc a0] sp
                  | none =>
                      addDiag "SOUNDTS_SEAL_CAPABILITY_VIOLATION"
                        s!"`Sealed.seal({bVar}, ...)` is ONLY allowed for a `Sealed(...)` brand declared in this same module." (jSpan bArg)
                      return .lit .unit sp
              | none =>
                  addDiag "SOUNDTS_SEAL_CAPABILITY_VIOLATION"
                    "`Sealed.seal(Brand, expr)` first argument must be a local `Sealed(...)` brand identifier." sp
                  return .lit .unit sp
          | _ =>
              addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`Sealed.seal(Brand, expr)` expects 2 arguments." sp
              return .lit .unit sp
        if isSoundTsMember callee "IntRange" "seal" then
          let tt ← getTT
          match args with
          | [bArg, a0] =>
              match jIdentText? bArg with
              | some bNm =>
                  let bsp := jSpan bArg
                  if !sc.valScope.any (· == bNm) then
                    addDiag "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT"
                      s!"`IntRange.seal` brand `{bNm}` is not in the Mini-TS define-before-use value scope." bsp
                  match (jMeta bArg).bind fun m => (decodeMiniTy tt m.tyId).brandBounds? with
                  | some (lo, hi) => return .intSeal lo hi (← elabExpr sc a0) sp
                  | none =>
                      addDiag "SOUNDTS_INVALID_INTRANGE"
                        s!"`IntRange.seal({bNm}, ...)` first argument must be an `IntRange` brand." bsp
                      return .lit .unit sp
              | none =>
                  addDiag "SOUNDTS_UNSUPPORTED_SYNTAX"
                    "`IntRange.seal(Brand, expr)` expects an `IntRange` brand identifier and an integer expression." sp
                  return .lit .unit sp
          | _ =>
              addDiag "SOUNDTS_UNSUPPORTED_SYNTAX"
                "`IntRange.seal(Brand, expr)` expects an `IntRange` brand identifier and an integer expression." sp
              return .lit .unit sp
        let tt ← getTT
        if jKind callee == "PropertyAccessExpression" && !jHas callee "questionDotToken" then
          if let (some obj, some mName) := (jField? callee "expression", (jField? callee "name").bind jIdentText?) then
            let objTy := (exprTy tt obj).getD .never
            if objTy.hasArr || objTy.hasStr then
              let psp := jSpan callee
              let cObj ← elabExpr sc obj
              if objTy.hasArr then
                match allowedArrayMethods.find? (·.name == mName) with
                | some spec =>
                    if !objTy.isOnlyArr then
                      addDiag "SOUNDTS_UNSUPPORTED_ARRAY_METHOD"
                        s!"Array method `.{mName}` cannot be called on a mixed union." psp
                    else if args.length < spec.minArgs || args.length > spec.maxArgs then
                      addDiag "SOUNDTS_UNSAFE_ARRAY_METHOD"
                        s!"Array method `.{mName}` expects {spec.minArgs}..{spec.maxArgs} argument(s)." sp
                    else
                      checkArrayMethodRule spec args
                | none =>
                    addDiag "SOUNDTS_UNSUPPORTED_ARRAY_METHOD"
                      s!"Array method `.{mName}` is not in the Mini-TS purely-parametric total whitelist." psp
              else
                match allowedStringMethods.find? (·.name == mName) with
                | some spec =>
                    if !objTy.isOnlyStr then
                      addDiag "SOUNDTS_UNSUPPORTED_MEMBER" s!"String method `.{mName}` cannot be called on a mixed union." psp
                    else if args.length < spec.minArgs || args.length > spec.maxArgs then
                      addDiag "SOUNDTS_UNSUPPORTED_MEMBER"
                        s!"String method `.{mName}` expects {spec.minArgs}..{spec.maxArgs} argument(s)." sp
                | none =>
                    addDiag "SOUNDTS_UNSUPPORTED_MEMBER" s!"String method `.{mName}` is not in the Mini-TS pure whitelist." psp
              let cArgs ← args.mapM (elabExpr sc)
              return .app (if objTy.isOnlyArr then .arrMethod mName else .method mName) (cObj :: cArgs) sp
        if isSoundTsIdent callee "deepEqual" then
          let cNm := (jIdentText? callee).getD "deepEqual"
          if !sc.valScope.any (· == cNm) then
            addDiag "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT" s!"Identifier `{cNm}` is not in scope." (jSpan callee)
          for arg in args do
            let aty := (exprTy tt arg).getD (.unsafeOther [])
            if aty.hasTypeParam then
              addDiag "SOUNDTS_POLYMORPHIC_EQUALITY"
                "`deepEqual` is forbidden on generic type parameters (breaks relational parametricity)." (jSpan arg)
            else if aty.hasNonObs then
              addDiag "SOUNDTS_UNSUPPORTED_EQUALITY"
                "`deepEqual` is only allowed on observable data (not functions, `Effect`, `Decoder`, or opaque tokens)." (jSpan arg)
          let cArgs ← args.mapM (elabExpr sc)
          return .app .call (.var cNm (jSpan callee) :: cArgs) sp
        let cCallee ← elabExpr sc callee
        let cArgs ← args.mapM (elabExpr sc)
        pure (.app .call (cCallee :: cArgs) sp)
    | "FunctionExpression" =>
        addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Function expressions are only allowed inside `Effect.gen(function* () { ... })`." sp
        pure (.lit .unit sp)
    | _ =>
        addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Expression syntax `{k}` is not in the Mini-TS whitelist." sp
        pure (.lit .unit sp)

  private partial def elabStmts (sc : ElabScope) : List Json → ElabM CoreTerm
    | [] => pure (.lit .unit)
    | st :: rest => do
        let k := jKind st
        let sp := jSpan st
        match k with
        | "EmptyStatement" => elabStmts sc rest
        | "Block" =>
            let cB ← elabStmts sc (jArr st "statements")
            if rest.isEmpty then pure cB else pure (.app .seq [cB, ← elabStmts sc rest] sp)
        | "VariableStatement" =>
            match jField? st "declarationList" with
            | none =>
                addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Statement syntax `{k}` is not in the Mini-TS whitelist." sp
                elabStmts sc rest
            | some dl =>
                if jStr dl "declKind" != "const" then
                  addDiag "SOUNDTS_MUTABLE_BINDING" "Only `const` bindings are allowed in Mini-TS (no `let` or `var`)." sp
                  elabStmts sc rest
                else
                  let rec goDecls (scCur : ElabScope) : List Json → ElabM CoreTerm
                    | [] => elabStmts scCur rest
                    | d :: ds => do
                        let dsp := jSpan d
                        if let some t := jField? d "type" then elabType scCur.tyScope scCur.valScope t
                        match (jField? d "name").bind jIdentText?, jField? d "initializer" with
                        | some nm, some initE =>
                            let tt ← getTT
                            let cInit ← elabExpr scCur initE
                            let dTy := (jMeta d).map fun m => decodeMiniTy tt m.tyId
                            let rb := dTy.bind MiniTy.rangeBounds?
                            let isEff := (dTy.map MiniTy.hasEffect).getD false
                            pure (.letBind nm cInit (← goDecls (scCur.bindVals [nm]) ds) rb isEff dsp)
                        | some _, none =>
                            addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`const` declaration must have an initializer." dsp
                            goDecls scCur ds
                        | none, some initE =>
                            addDiag "SOUNDTS_UNSUPPORTED_SYNTAX"
                              "Destructuring patterns (`const { a }`, `const [a]`) are forbidden in Mini-TS; use `x.a` or `tuple[0]`." dsp
                            let _ ← elabExpr scCur initE
                            goDecls scCur ds
                        | none, none =>
                            addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Unsupported `const` declaration in Mini-TS." dsp
                            goDecls scCur ds
                  goDecls sc (jArr dl "declarations")
        | "IfStatement" =>
            let cond := (jField? st "expression").getD .null
            checkBoolExpr "`if (...)` condition" cond
            let thn := (jField? st "thenStatement").map branchStmts |>.getD []
            let els := (jField? st "elseStatement").map branchStmts |>.getD []
            let br := CoreTerm.branch (← elabExpr sc cond) (← elabStmts sc thn) (← elabStmts sc els) sp
            if rest.isEmpty then pure br else pure (.app .seq [br, ← elabStmts sc rest] sp)
        | "ReturnStatement" =>
            let cR := CoreTerm.app .ret [← match jField? st "expression" with | some e => elabExpr sc e | none => pure (.lit .unit sp)] sp
            if rest.isEmpty then pure cR else pure (.app .seq [cR, ← elabStmts sc rest] sp)
        | "ExpressionStatement" =>
            let expr := (jField? st "expression").getD .null
            if jKind expr == "YieldExpression" then
              if sc.inEffectGen then
                let cY ← elabExpr sc expr
                if rest.isEmpty then pure cY else pure (.app .seq [cY, ← elabStmts sc rest] sp)
              else
                addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`yield*` is only allowed inside `Effect.gen`." sp
                elabStmts sc rest
            else
              let tt ← getTT
              if (exprTy tt expr).map MiniTy.hasEffect |>.getD false then
                addDiag "SOUNDTS_UNUSED_EFFECT" "Unused `Effect` expression statement; bind it with `yield*` or `return`." sp
              else
                addDiag "SOUNDTS_UNSUPPORTED_SYNTAX"
                  "Bare expression statement is forbidden in Mini-TS (pure expressions cannot have side effects)." sp
              elabStmts sc rest
        | _ =>
            addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Statement syntax `{k}` is not in the Mini-TS whitelist." sp
            elabStmts sc rest
end

/-! ### 5. Outer `.ts` Boundary Scan Directly Over Raw `Json` (Zero `collectNestedExprs`!) -/

private def isOuterForbiddenSym (sym : String) : Bool :=
  sym == "Sealed" || sym == "IntRange"

private def outerForbiddenDiag (sym : String) (sp : SpanIR) : ElabM Unit :=
  addDiag (if sym == "IntRange" then "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND" else "SOUNDTS_SEAL_FORBIDDEN_OUTSIDE_SOUND")
    s!"`{sym}` is forbidden outside `*.sound.ts` (define brands in `*.sound.ts` and call `.trySeal(...)` in regular `.ts` files)." sp

private partial def scanOuterJson (j : Json) : ElabM Unit := do
  match j with
  | .arr xs => for x in xs do scanOuterJson x
  | .obj kvs =>
      let k := jKind j
      let sp := jSpan j
      match k with
      | "TypeAliasDeclaration" => pure ()
      | "ImportDeclaration" =>
          if jStr j "resolvedKind" == "sound-ts" then
            if let some ic := jField? j "importClause" then
              if !jBool ic "isTypeOnly" then
                if let some nb := jField? ic "namedBindings" then
                  if jKind nb == "NamespaceImport" then
                    addDiag "SOUNDTS_SEAL_FORBIDDEN_OUTSIDE_SOUND"
                      "Namespace `import * as ... from \"sound-ts\"` is forbidden outside `*.sound.ts` (use named imports)." sp
                  else if jKind nb == "NamedImports" then
                    for el in jArr nb "elements" do
                      if !jBool el "isTypeOnly" then
                        let localNm := (jField? el "name").map (jStr · "text") |>.getD ""
                        let origNm := (jField? el "propertyName").map (jStr · "text") |>.getD localNm
                        if isOuterForbiddenSym origNm then outerForbiddenDiag origNm (jSpan el)
      | "ExportDeclaration" =>
          if jHas j "moduleSpecifier" && jStr j "resolvedKind" == "sound-ts" then
            addDiag "SOUNDTS_SEAL_FORBIDDEN_OUTSIDE_SOUND"
              "Re-exporting from `\"sound-ts\"` is forbidden outside `*.sound.ts`." sp
      | _ =>
          if k == "Identifier" || k == "PropertyAccessExpression" then
            if let some tm := jMeta j then
              if isOuterForbiddenSym tm.soundTsSymbol then outerForbiddenDiag tm.soundTsSymbol sp
          for (fk, v) in kvs.toList do
            if fk != "span" && fk != "tm" && fk != "instPairs" && fk != "argTexts" then
              scanOuterJson v
  | _ => pure ()

/-! ### 6. Top-Level Single-Pass Define-Before-Use Elaboration (`elaborateFile`) -/

private def elabExternalConfig (sc : ElabScope) (fallbackName : String) (cfg : Json) :
    ElabM (String × List CoreTerm) := do
  if jKind cfg != "ObjectLiteralExpression" then
    addDiag "SOUNDTS_UNSUPPORTED_SYNTAX"
      "`external(...)` requires an inline object literal `{ name, fn, decode, onError }`." (jSpan cfg)
    return (fallbackName, [])
  let mut extNm := fallbackName
  let mut terms : List CoreTerm := []
  for f in jArr cfg "properties" do
    let fk := jKind f
    let fsp := jSpan f
    let (keyOpt, valOpt) := match fk with
      | "PropertyAssignment" => ((jField? f "name").bind jStaticKey?, jField? f "initializer")
      | "ShorthandPropertyAssignment" =>
          match jField? f "name" with | some nm => (some (jStr nm "text"), some nm) | none => (none, none)
      | _ => (none, none)
    match keyOpt with
    | none => addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Unsupported member `{fk}` in `external` config." fsp
    | some "name" =>
        match valOpt with
        | some v =>
            if jKind v == "StringLiteral" then extNm := jStr v "text"
            else addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`external({ name })` must be a string literal." (jSpan v)
        | none => addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`external({ name })` must be a string literal." fsp
    | some "fn" =>
        match valOpt.bind jIdentText? with
        | some fnNm =>
            if !sc.rawAdapterVals.any (· == fnNm) then
              addDiag "SOUNDTS_EXTERNAL_FN_MUST_BE_RAW"
                "`external({ fn })` must reference a function imported from a `*.raw.ts` adapter file." fsp
        | none =>
            addDiag "SOUNDTS_EXTERNAL_FN_MUST_BE_RAW"
              "`external({ fn })` must reference a function imported from a `*.raw.ts` adapter file." fsp
    | some "decode" | some "onError" =>
        if let some ve := valOpt then terms := terms ++ [← elabExpr sc ve]
    | some other =>
        addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Unknown field `{other}` in `external(\{ ... })` config." fsp
  pure (extNm, terms)

private structure ModAcc where
  sc             : ElabScope := {}
  imports        : List CoreImport := []
  bodies         : List CoreBody := []
  sealeds        : List CoreSealed := []
  ranges         : List CoreIntRange := []
  externalNames  : List String := []
  externalStamps : List ExternalStampIR := []
  laws           : List CoreLaw := []

private def ModAcc.addVal (ma : ModAcc) (nm : String) (isPub : Bool) : ModAcc :=
  { ma with sc := { ma.sc with
      valScope := nm :: ma.sc.valScope
      pubValScope := if isPub then nm :: ma.sc.pubValScope else ma.sc.pubValScope } }

private def ModAcc.addTy (ma : ModAcc) (nm : String) (isPub : Bool) : ModAcc :=
  { ma with sc := { ma.sc with
      tyScope := nm :: ma.sc.tyScope
      pubTyScope := if isPub then nm :: ma.sc.pubTyScope else ma.sc.pubTyScope } }

private def ModAcc.pubScope (ma : ModAcc) : ElabScope :=
  { ma.sc with valScope := ma.sc.pubValScope, tyScope := ma.sc.pubTyScope }

private def elabRegularConst (ma : ModAcc) (nm : String) (isPub : Bool) (d initE : Json) : ElabM ModAcc := do
  let tt ← getTT
  let cInit ← elabExpr ma.sc initE
  if isPub && ((jMeta d).map fun m => (decodeMiniTy tt m.tyId).hasDeepMut).getD false then
    addDiag "SOUNDTS_NON_READONLY_ARRAY"
      s!"Exported `const {nm}` infers a mutable array, tuple, or object property type; annotate it as `readonly`." (jSpan d)
  let ma1 : ModAcc := { ma with bodies := ma.bodies ++ [{ name := nm, term := cInit }] }
  pure (ma1.addVal nm isPub)

private def elabTopConst (ma : ModAcc) (nm : String) (isPub : Bool) (d initE : Json) : ElabM ModAcc := do
  let dsp := jSpan d
  if jKind initE == "CallExpression" && !jHas initE "questionDotToken" then
    let callee := (jField? initE "expression").getD .null
    let tArgs := jArr initE "typeArguments"
    let args := jArr initE "arguments"
    let sp := jSpan initE
    let checkFactoryTArgs (pubOnly : Bool) : ElabM Unit := do
      let ts := if pubOnly then ma.sc.pubTyScope else ma.sc.tyScope
      let vs := if pubOnly then ma.sc.pubValScope else ma.sc.valScope
      for ta in tArgs do elabType ts vs ta
    if isSoundTsIdent callee "Sealed" then
      checkFactoryTArgs isPub
      match args with
      | [nameArg] =>
          let bName ← if jKind nameArg == "StringLiteral" then pure (jStr nameArg "text")
            else do addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`Sealed(name)` name must be a string literal." (jSpan nameArg); pure ""
          let ma1 : ModAcc := { ma with
            sc := { ma.sc with localSealeds := (nm, bName, false) :: ma.sc.localSealeds }
            sealeds := ma.sealeds ++ [{ name := bName, hasPred := false, span := dsp }] }
          return ma1.addVal nm isPub
      | [nameArg, predArg] =>
          let bName ← if jKind nameArg == "StringLiteral" then pure (jStr nameArg "text")
            else do addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`Sealed(name, predicate)` name must be a string literal." (jSpan nameArg); pure ""
          checkStrictBoolPred s!"`Sealed(\"{bName}\", predicate)`" predArg
          let cPred ← elabExpr (if isPub then ma.pubScope else ma.sc) predArg
          let ma1 : ModAcc := { ma with
            sc := { ma.sc with localSealeds := (nm, bName, true) :: ma.sc.localSealeds }
            bodies := ma.bodies ++ [{ name := bName, term := cPred }]
            sealeds := ma.sealeds ++ [{ name := bName, hasPred := true, span := dsp }] }
          return ma1.addVal nm isPub
      | _ => addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`Sealed(name, predicate?)` requires 1 or 2 arguments." sp; return ma
    else if isSoundTsIdent callee "IntRange" then
      checkFactoryTArgs isPub
      match args with
      | [nameArg, loArg, hiArg] =>
          let rName ← if jKind nameArg == "StringLiteral" then pure (jStr nameArg "text")
            else do addDiag "SOUNDTS_INVALID_INTRANGE" "`IntRange(name, min, max)` name must be a string literal." (jSpan nameArg); pure ""
          match parseIntLitJson loArg, parseIntLitJson hiArg with
          | some lo, some hi =>
              let ma1 : ModAcc := { ma with ranges := ma.ranges ++ [{ name := rName, lo, hi, span := dsp }] }
              return ma1.addVal nm isPub
          | _, _ =>
              addDiag "SOUNDTS_INVALID_INTRANGE" s!"`IntRange(\"{rName}\", ...)` bounds must be integer literals." dsp
              return ma
      | _ => addDiag "SOUNDTS_INVALID_INTRANGE" "`IntRange(name, min, max)` requires 3 arguments." sp; return ma
    else if isSoundTsIdent callee "external" then
      checkFactoryTArgs false
      let (extName, cfgTerms) ← match args with
        | [cfgObj] => elabExternalConfig ma.sc nm cfgObj
        | _ => addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`external(...)` requires a single config object argument." sp; pure (nm, [])
      let tt ← getTT
      match jMeta d with
      | some m =>
          let ty := decodeMiniTy tt m.tyId
          if ty.hasUnsafeAny then
            addDiag "SOUNDTS_UNSUPPORTED_TYPE"
              s!"`external` binding `{nm}` type `{m.typeText}` leaks forbidden `any`/`unknown`/ambient-class type from `*.raw.ts`." dsp
          if ty.hasDeepMut then
            addDiag "SOUNDTS_NON_READONLY_ARRAY"
              s!"`external` binding `{nm}` type `{m.typeText}` exposes mutable array/object parameters from `*.raw.ts`." dsp
      | none =>
          addDiag "SOUNDTS_UNSUPPORTED_TYPE" s!"Cannot verify `external` binding `{nm}` without TypeChecker metadata." dsp
      let extraBodies : List CoreBody := cfgTerms.map fun t => { name := s!"__ext_{nm}", term := t }
      let ma1 : ModAcc := { ma with
        bodies := ma.bodies ++ extraBodies
        externalNames := ma.externalNames ++ [extName]
        externalStamps := ma.externalStamps ++ [{ localName := nm, externalName := extName }] }
      return ma1.addVal nm isPub
    else if isSoundTsIdent callee "law" then
      checkFactoryTArgs true
      let tt ← getTT
      match args with
      | [lawFn] =>
          checkStrictBoolPred s!"`law({nm})`" lawFn
          let cLaw ← elabExpr ma.pubScope lawFn
          let ma1 : ModAcc := { ma with
            bodies := ma.bodies ++ [{ name := nm, term := cLaw }]
            laws := ma.laws ++ [{ name := nm, fnTy := exprTy tt lawFn }] }
          return ma1.addVal nm isPub
      | _ => addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`law(fn)` requires a single function argument." sp; return ma
  elabRegularConst ma nm isPub d initE

/-- Elaborate a single `RawTsFile`:
    - Regular `.ts`: direct raw-JSON boundary scan only.
    - `*.sound.ts`: single-pass define-before-use whitelist elaboration into `CoreModule`. -/
def elaborateFile (typeTable : TypeTable) (f : RawTsFile) : List DiagnosticIR × Option CoreModule :=
  if !f.isSoundFile then
    let (_, st) := (do for item in f.items do scanOuterJson item).run { filePath := f.filePath, typeTable }
    (st.diags, none)
  else
    let run : ElabM ModAcc := do
      let mut ma : ModAcc := {}
      for item in f.items do
        let k := jKind item
        let sp := jSpan item
        match k with
        | "EmptyStatement" => pure ()
        | "ImportDeclaration" =>
            let spec := (jField? item "moduleSpecifier").map (jStr · "text") |>.getD ""
            let rFile := jStr item "resolvedFile"
            let rKind := jStr item "resolvedKind"
            let icOpt := jField? item "importClause"
            let isTypeOnly := icOpt.map (jBool · "isTypeOnly") |>.getD false
            let hasDef := icOpt.map (jHas · "name") |>.getD false
            let nbOpt := icOpt.bind (jField? · "namedBindings")
            let hasNs := nbOpt.map (fun nb => jKind nb == "NamespaceImport") |>.getD false
            let hasNamed := nbOpt.map (fun nb => jKind nb == "NamedImports") |>.getD false
            if !hasNamed || hasNs then
              addDiag "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Unsupported import form in Mini-TS (namespace/side-effect imports are forbidden); use `import { ... }`." sp
            if hasDef then
              addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Default imports are forbidden in Mini-TS; use named imports `{ ... }`." sp
            if !(rKind == "sound-ts" || rKind == "sound-file" || rKind == "raw-file") then
              addDiag "SOUNDTS_FORBIDDEN_IMPORT"
                s!"Import from `{spec}` is forbidden in `*.sound.ts`; only `sound-ts`, `*.sound.ts`, or `*.raw.ts` (for `external` `fn` only) are allowed." sp
            let specNodes := if hasNamed then (nbOpt.map (jArr · "elements") |>.getD []) else []
            for el in specNodes do
              let localNm := (jField? el "name").map (jStr · "text") |>.getD ""
              let origNm := (jField? el "propertyName").map (jStr · "text") |>.getD localNm
              let isSpTy := isTypeOnly || jBool el "isTypeOnly"
              let elSp := jSpan el
              if rKind == "sound-ts" then
                if isSpTy then
                  if !allowedSoundTsTypeImports.any (· == origNm) then
                    addDiag "SOUNDTS_FORBIDDEN_IMPORT" s!"Type `{origNm}` from `sound-ts` is not allowed in `*.sound.ts`." elSp
                else
                  if !allowedSoundTsValueImports.any (· == origNm) then
                    addDiag "SOUNDTS_FORBIDDEN_IMPORT"
                      s!"Value `{origNm}` from `sound-ts` is forbidden in `*.sound.ts` (e.g. `runEffect`/`runDecoder` are outer-`.ts`-only)." elSp
              else if rKind == "raw-file" && isSpTy then
                addDiag "SOUNDTS_FORBIDDEN_IMPORT"
                  s!"Type import `{origNm}` from `*.raw.ts` is forbidden (unverified types could inject `any`/mutability); define shared types in `*.sound.ts` instead." elSp
              if isSpTy then
                ma := ma.addTy localNm true
              else if rKind == "raw-file" then
                ma := { ma with sc := { ma.sc with rawAdapterVals := localNm :: ma.sc.rawAdapterVals } }
              else
                ma := (ma.addVal localNm true).addTy localNm true
            ma := { ma with imports := ma.imports ++ [{ resolvedFile := rFile, resolvedKind := rKind }] }
        | "TypeAliasDeclaration" =>
            let mods := jMods item
            checkModifiers ["export"] mods sp
            let isPub := mods.any (· == "export")
            let nm := (jField? item "name").map (jStr · "text") |>.getD ""
            let baseTys := if isPub then ma.sc.pubTyScope else ma.sc.tyScope
            let baseVals := if isPub then ma.sc.pubValScope else ma.sc.valScope
            let (_, tyScope') ← elabTypeParams baseTys baseVals (jArr item "typeParameters")
            match jField? item "type" with
            | some ty => elabType tyScope' baseVals ty
            | none => addDiag "SOUNDTS_UNSUPPORTED_TYPE" s!"Type syntax `{k}` is not in the Mini-TS whitelist." sp
            ma := ma.addTy nm isPub
        | "FunctionDeclaration" =>
            let mods := jMods item
            checkModifiers ["export"] mods sp
            let isPub := mods.any (· == "export")
            let nm := (jField? item "name").map (jStr · "text") |>.getD ""
            if jHas item "asteriskToken" then
              addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Top-level generator `function* {nm}` is forbidden in Mini-TS; use `Effect.gen`." sp
            else if !jHas item "body" then
              addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Function overload `{nm}` is forbidden in Mini-TS." sp
            else
              let ret := jField? item "type"
              if isPub && ret.isNone then
                addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Exported function `{nm}` must have an explicit return type annotation." sp
              let sigBaseTys := if isPub then ma.sc.pubTyScope else ma.sc.tyScope
              let sigBaseVals := if isPub then ma.sc.pubValScope else ma.sc.valScope
              let (tpNames, sigTyScope) ← elabTypeParams sigBaseTys sigBaseVals (jArr item "typeParameters")
              let coreParams ← elabParamList sigTyScope sigBaseVals (jArr item "parameters")
              if let some rt := ret then elabType sigTyScope sigBaseVals rt
              let fnScope : ElabScope :=
                { ma.sc.bindVals (coreParams.map (·.name)) with tyScope := tpNames ++ ma.sc.tyScope }
              let bodyStmts := (jField? item "body").map (jArr · "statements") |>.getD []
              let cBody ← elabStmts fnScope bodyStmts
              ma := { ma with bodies := ma.bodies ++ [{ name := nm, term := .lam coreParams cBody sp }] }
              ma := ma.addVal nm isPub
        | "VariableStatement" =>
            let mods := jMods item
            checkModifiers ["export"] mods sp
            let isPub := mods.any (· == "export")
            match jField? item "declarationList" with
            | none =>
                addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Top-level syntax `{k}` is not in the Mini-TS whitelist." sp
            | some dl =>
                let decls := jArr dl "declarations"
                if jStr dl "declKind" != "const" then
                  addDiag "SOUNDTS_MUTABLE_BINDING" "Top-level variable must use `const`." sp
                else if decls.length != 1 then
                  addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "Top-level `const` must declare a single binding (split multi-variable declarations)." sp
                else
                  for d in decls do
                    let sigTys := if isPub then ma.sc.pubTyScope else ma.sc.tyScope
                    let sigVals := if isPub then ma.sc.pubValScope else ma.sc.valScope
                    if let some t := jField? d "type" then elabType sigTys sigVals t
                    match (jField? d "name").bind jIdentText?, jField? d "initializer" with
                    | some nm, some initE =>
                        ma ← elabTopConst ma nm isPub d initE
                    | some _, none =>
                        addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" "`const` declaration must have an initializer." (jSpan d)
                    | none, _ =>
                        addDiag "SOUNDTS_UNSUPPORTED_SYNTAX"
                          "Top-level `const` must bind a simple identifier (destructuring is forbidden in Mini-TS)." (jSpan d)
        | "ExportDeclaration" =>
            if jHas item "moduleSpecifier" then
              addDiag "SOUNDTS_FORBIDDEN_IMPORT"
                "`export ... from \"...\"` re-exports are forbidden in Mini-TS; import explicitly." sp
            else
              addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Top-level syntax `{k}` is not in the Mini-TS whitelist." sp
        | _ =>
            addDiag "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Top-level syntax `{k}` is not in the Mini-TS whitelist." sp
      pure ma
    let (ma, st) := run.run { filePath := f.filePath, typeTable }
    let coreMod : CoreModule :=
      { filePath := f.filePath
        isTargetFile := f.isTargetFile
        imports := ma.imports
        bodies := ma.bodies
        sealedDecls := ma.sealeds.map fun s => { s with usedUncheckedSeal := st.usedSealedBrands.any (· == s.name) }
        intRangeDecls := ma.ranges
        externalNames := ma.externalNames
        externalStamps := ma.externalStamps
        lawDecls := ma.laws
        waivers := f.waivers }
    (st.diags, some coreMod)

end SoundTs.Kernel
