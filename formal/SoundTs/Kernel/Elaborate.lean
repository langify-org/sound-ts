import SoundTs.Kernel.MiniTsSpec
import SoundTs.Kernel.RawAst
import SoundTs.Kernel.CoreAst

/-!
# SoundTs.Kernel.Elaborate

Closed-world whitelist elaborator (`RawTsFile → CoreModule`) implemented entirely in Lean 4.

Every accepted `*.sound.ts` construct is lowered into unified Core IR (`CoreType`,
`CoreExpr`, `CoreStmt`, `CoreModule`). Anything not explicitly lowered is rejected
fail-closed (ZERO blacklists!):
1. **Fail-closed type lowering (`elabType`)**: uses TypeScript's own `isTypeNode` flag so
   no type child (`ConstructorType`, `ImportType`, `TemplateLiteralType`, etc.) can ever be
   silently skipped. Rejects mutable props/arrays, optional `?` props/params, and method syntax.
2. **Strict import boundary (`elabImportStmt`)**: named imports only; value imports restricted
   to `sound-ts`, `*.sound.ts`, or `*.raw.ts` (where `*.raw.ts` values are confined strictly
   to `external({ fn })`).
3. **Symbol-resolved SoundTS factories**: uses `RawTypeMeta.soundTsSymbol` (resolved via
   `TypeChecker.getAliasedSymbol`) so `import { external as ext }` cannot hide `[E]`/`[T]`.
4. **Declared-property-only `PropertyAccessExpression`**: rejects prototype/reflection access
   (`fn.constructor.call(...)`), mixed-union array mutation, and un-aliased `IntRange.seal`.
5. **Parametricity-safe equality (`===` / `!==`)**: forbids equality on type parameters and
   non-primitive objects (allowing concrete `x === undefined` checks).
6. **Public-scope enforcement**: exported signatures, `Sealed` predicates, and `law` bodies
   elaborate in `pubScope`, preventing private type/value leakage into `*.sig.ts`.
7. **Outer `.ts` boundary scan**: forbids `IntRange.seal` (including aliases/destructuring)
   and `Sealed.opaque` / `Sealed.withSeal` outside `*.sound.ts`.
-/

namespace SoundTs.Kernel

/-! ### Helper Predicates on `RawTsNode` -/

private def isModifierOrPunct (k : String) : Bool :=
  k == "ExportKeyword" || k == "DefaultKeyword" || k == "ReadonlyKeyword" ||
  k == "DeclareKeyword" || k == "AsyncKeyword" || k == "AsteriskToken" ||
  k == "QuestionToken" || k == "ColonToken" || k == "EqualsGreaterThanToken" ||
  k == "EndOfFileToken" || k == "EmptyStatement" || k == "SemicolonToken"

private def childOfKind? (n : RawTsNode) (k : String) : Option RawTsNode :=
  n.children.find? (fun c => c.kind == k)

private def childrenOfKind (n : RawTsNode) (k : String) : List RawTsNode :=
  n.children.filter (fun c => c.kind == k)

private def typeNodeChildren (n : RawTsNode) : List RawTsNode :=
  n.children.filter (fun c => c.hasFlag "isTypeNode")

private def stripQuotes (s : String) : String :=
  if s.length >= 2 && ((s.startsWith "\"" && s.endsWith "\"") || (s.startsWith "'" && s.endsWith "'")) then
    ((s.drop 1).dropEnd 1).toString
  else
    s

private def parseSafeIntText (raw : String) : Option Int :=
  (raw.replace "_" "").toInt?

private partial def parseIntLiteralNode (n : RawTsNode) : Option Int :=
  if n.kind == "NumericLiteral" then
    parseSafeIntText n.text
  else if n.kind == "PrefixUnaryExpression" && n.op == "MinusToken" then
    match n.children.head? with
    | some arg => (parseIntLiteralNode arg).map (fun x => -x)
    | none     => none
  else if n.kind == "ParenthesizedExpression" then
    match n.children.head? with
    | some inner => parseIntLiteralNode inner
    | none       => none
  else
    none

private def soundTsSym (n : RawTsNode) : String :=
  (n.typeMeta.map (·.soundTsSymbol)).getD ""

private def isSoundTsCall (callee : RawTsNode) (sym : String) : Bool :=
  callee.kind == "Identifier" && soundTsSym callee == sym

private def isSoundTsMethodCall (callee : RawTsNode) (nsSym method : String) : Bool :=
  if callee.kind == "PropertyAccessExpression" then
    match callee.children with
    | [obj, prop] => soundTsSym obj == nsSym && prop.text == method
    | _ => false
  else false

private def isTopLevelOnlyFactorySym (sym : String) : Bool :=
  sym == "Sealed" || sym == "IntRange" || sym == "external" || sym == "law"

/-- Split `CallExpression` children into `(callee, typeArgs, valueArgs)` using TS's `isTypeNode` flag. -/
private def splitCallChildren (n : RawTsNode) : Option (RawTsNode × List RawTsNode × List RawTsNode) :=
  match n.children with
  | [] => none
  | callee :: rest =>
      let typeArgs := rest.filter (fun c => c.hasFlag "isTypeNode")
      let valArgs := rest.filter (fun c => !c.hasFlag "isTypeNode")
      some (callee, typeArgs, valArgs)

/-! ### Scopes & Accumulator State -/

private structure ElabScope where
  valScope       : List String := []
  tyScope        : List String := []
  pubValScope    : List String := []
  pubTyScope     : List String := []
  withSealFns    : List String := []
  opaqueSealers  : List String := []
  rawAdapterVals : List String := []
  inEffectGen    : Bool := false
  deriving Inhabited

private structure ElabAcc where
  diags : List DiagnosticIR := []
  deriving Inhabited

private def ElabAcc.addDiag (acc : ElabAcc) (filePath code message : String) (sp : SpanIR) : ElabAcc :=
  { acc with diags := acc.diags ++ [{ filePath, code, message, span := sp }] }

/-! ### 1. Fail-Closed Type Elaboration (`elabType : RawTsNode → ElabAcc × CoreType`) -/

private partial def elabType (filePath : String) (tyScope valScope : List String)
    (n : RawTsNode) (acc : ElabAcc) : ElabAcc × CoreType :=
  match n.kind with
  | "BooleanKeyword" | "StringKeyword" | "NumberKeyword" | "BigIntKeyword"
  | "UndefinedKeyword" | "VoidKeyword" | "NeverKeyword" | "UnknownKeyword" | "NullKeyword" =>
      (acc, .prim n.kind)
  | "LiteralType" =>
      match n.children.head? with
      | some c =>
          if c.kind == "StringLiteral" || c.kind == "NumericLiteral" ||
             c.kind == "TrueKeyword" || c.kind == "FalseKeyword" ||
             c.kind == "NullKeyword" ||
             (c.kind == "PrefixUnaryExpression" && c.op == "MinusToken") then
            (acc, .lit c.text)
          else
            (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
              s!"Unsupported literal type `{c.kind}` in Mini-TS." n.span, .invalid)
      | none => (acc, .lit "")
  | "ParenthesizedType" =>
      match n.children.head? with
      | some inner => elabType filePath tyScope valScope inner acc
      | none       => (acc, .invalid)
  | "UnionType" =>
      let (acc1, ms) := n.children.foldl (fun (a, out) c =>
        let (a', t) := elabType filePath tyScope valScope c a
        (a', out ++ [t])) (acc, [])
      (acc1, .union ms)
  | "IntersectionType" =>
      let (acc1, ms) := n.children.foldl (fun (a, out) c =>
        let (a', t) := elabType filePath tyScope valScope c a
        (a', out ++ [t])) (acc, [])
      (acc1, .inter ms)
  | "TypeOperator" =>
      if n.hasFlag "readonly" then
        match n.children.head? with
        | some inner =>
            if inner.kind == "ArrayType" then
              match inner.children.head? with
              | some elem =>
                  let (a1, et) := elabType filePath tyScope valScope elem acc
                  (a1, .readonlyArr et)
              | none => (acc, .invalid)
            else if inner.kind == "TupleType" then
              let (a1, elems) := inner.children.foldl (fun (a, out) c =>
                if c.kind == "RestType" then
                  match c.children.head? with
                  | some rc =>
                      -- Inside `readonly [T, ...T[]]`, the rest element is `ArrayType` (`...T[]`)
                      if rc.kind == "ArrayType" then
                        match rc.children.head? with
                        | some elem =>
                            let (a', et) := elabType filePath tyScope valScope elem a
                            (a', out ++ [.readonlyArr et])
                        | none => (a, out)
                      else
                        let (a', rt) := elabType filePath tyScope valScope rc a
                        (a', out ++ [rt])
                  | none => (a, out)
                else if c.kind == "NamedTupleMember" then
                  if c.hasFlag "optional" then
                    (a.addDiag filePath "SOUNDTS_OPTIONAL_PROP_FORBIDDEN"
                      "Optional tuple elements (`?`) are forbidden in Mini-TS; use `T | undefined`." c.span, out)
                  else
                    let tnodes := typeNodeChildren c
                    let (a', ts) := tnodes.foldl (fun (a2, o2) t =>
                      let (a3, ct) := elabType filePath tyScope valScope t a2
                      (a3, o2 ++ [ct])) (a, [])
                    (a', out ++ ts)
                else
                  let (a', ct) := elabType filePath tyScope valScope c a
                  (a', out ++ [ct])) (acc, [])
              (a1, .readonlyTup elems)
            else
              (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
                s!"Unsupported `readonly` type operator target `{inner.kind}` in Mini-TS." n.span, .invalid)
        | none => (acc, .invalid)
      else
        (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
          "Unsupported type operator in Mini-TS (only `readonly T[]` and `readonly [...]` are allowed)." n.span, .invalid)
  | "ArrayType" =>
      (acc.addDiag filePath "SOUNDTS_NON_READONLY_ARRAY"
        "Mutable array type `T[]` is forbidden in Mini-TS; use `readonly T[]`." n.span, .invalid)
  | "TupleType" =>
      (acc.addDiag filePath "SOUNDTS_NON_READONLY_ARRAY"
        "Mutable tuple type `[...]` is forbidden in Mini-TS; use `readonly [...]`." n.span, .invalid)
  | "TypeLiteral" =>
      let (a1, fields) := n.children.foldl (fun (a, fs) member =>
        if member.kind == "PropertySignature" then
          let aRo :=
            if member.hasFlag "readonly" then a
            else a.addDiag filePath "SOUNDTS_NON_READONLY_PROP"
              s!"Object property `{member.text}` in `*.sound.ts` must be `readonly`." member.span
          let aOpt :=
            if member.hasFlag "optional" then
              aRo.addDiag filePath "SOUNDTS_OPTIONAL_PROP_FORBIDDEN"
                s!"Optional property (`?`) `{member.text}` is forbidden in Mini-TS; use `readonly prop: T | undefined`." member.span
            else aRo
          let propNm :=
            match member.children.find? (fun c => c.kind == "Identifier" || c.kind == "StringLiteral") with
            | some k => stripQuotes k.text
            | none   => ""
          let tnodes := typeNodeChildren member
          match tnodes with
          | [t] =>
              let (a2, ct) := elabType filePath tyScope valScope t aOpt
              (a2, fs ++ [(propNm, ct)])
          | _ =>
              let a2 := tnodes.foldl (fun a' t => (elabType filePath tyScope valScope t a').1) aOpt
              (a2, fs ++ [(propNm, .invalid)])
        else
          (a.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
            s!"Unsupported object type member `{member.kind}` in Mini-TS; only `readonly` property signatures are allowed." member.span, fs)
      ) (acc, [])
      (a1, .record fields)
  | "FunctionType" =>
      let tparamNodes := childrenOfKind n "TypeParameter"
      let tparams := tparamNodes.filterMap (fun tp => (childOfKind? tp "Identifier").map (·.text))
      let tyScope' := tparams ++ tyScope
      let aTp := tparamNodes.foldl (fun a tp =>
        (typeNodeChildren tp).foldl (fun a' t => (elabType filePath tyScope' valScope t a').1) a) acc
      let params := childrenOfKind n "Parameter"
      let (aP, coreParams) := params.foldl (fun (a, ps) p =>
        let aChk :=
          if p.hasFlag "optional" || p.hasFlag "rest" || p.hasFlag "hasInitializer" then
            a.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
              "Optional (`?`), default, and rest (`...`) parameters are forbidden in Mini-TS function types; use `T | undefined`." p.span
          else a
        let pNm := (childOfKind? p "Identifier").map (·.text) |>.getD ""
        let tnodes := typeNodeChildren p
        match tnodes with
        | [t] =>
            let (a2, ct) := elabType filePath tyScope' valScope t aChk
            (a2, ps ++ [(pNm, ct)])
        | _ =>
            let a2 := tnodes.foldl (fun a' t => (elabType filePath tyScope' valScope t a').1) aChk
            (a2, ps ++ [(pNm, .invalid)])
      ) (aTp, [])
      let retNodes := typeNodeChildren n
      match retNodes with
      | [rt] =>
          let (aR, coreRet) := elabType filePath tyScope' valScope rt aP
          (aR, .fn tparams coreParams coreRet)
      | _ =>
          let aR := retNodes.foldl (fun a' t => (elabType filePath tyScope' valScope t a').1) aP
          (aR, .fn tparams coreParams .invalid)
  | "TypeQuery" =>
      let name := match n.children.head? with | some c => c.text | none => ""
      if valScope.any (· == name) then
        (acc, .typeOf name)
      else
        (acc.addDiag filePath "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT"
          s!"`typeof {name}` references unavailable or non-exported symbol `{name}`." n.span, .invalid)
  | "TypeReference" =>
      match n.children with
      | [] => (acc, .invalid)
      | nameNode :: typeArgs =>
          let rootName :=
            if nameNode.kind == "QualifiedName" then
              match nameNode.children.head? with | some l => l.text | none => nameNode.text
            else nameNode.text
          let acc1 :=
            if tyScope.any (· == rootName) || allowedAmbientTypes.any (· == rootName) then acc
            else acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE_REF"
              s!"Type `{rootName}` is not in the Mini-TS allowed type scope (use immutable types and export referenced local types)." nameNode.span
          let (acc2, argTys) := typeArgs.foldl (fun (a, out) ta =>
            let (a', ct) := elabType filePath tyScope valScope ta a
            (a', out ++ [ct])) (acc1, [])
          (acc2, .ref rootName argTys)
  | other =>
      (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
        s!"Type syntax `{other}` is not in the Mini-TS whitelist." n.span, .invalid)

/-! ### 2. Parameter & Binding Pattern Elaboration -/

private def elabParamList (filePath : String) (tyScope valScope : List String)
    (params : List RawTsNode) (acc : ElabAcc) : ElabAcc × List CoreParam :=
  params.foldl (fun (a, out) p =>
    let aFlags :=
      if p.hasFlag "optional" then
        a.addDiag filePath "SOUNDTS_OPTIONAL_PROP_FORBIDDEN"
          "Optional parameter (`?`) is forbidden in Mini-TS; use `x: T | undefined`." p.span
      else if p.hasFlag "hasInitializer" then
        a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          "Default parameter values (`= ...`) are forbidden in Mini-TS." p.span
      else if p.hasFlag "rest" then
        a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          "Rest parameters (`...args`) are forbidden in Mini-TS; pass a `readonly T[]` parameter." p.span
      else a
    let aTy := (typeNodeChildren p).foldl (fun a' t => (elabType filePath tyScope valScope t a').1) aFlags
    match childOfKind? p "Identifier" with
    | some id =>
        let rb := p.typeMeta.bind (·.rangeBounds)
        (aTy, out ++ [{ name := id.text, rangeBounds := rb }])
    | none =>
        (aTy.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          "Unsupported parameter pattern in Mini-TS; use simple identifiers." p.span, out)
  ) (acc, [])

private def elabLocalPattern (filePath : String) (nameNode : RawTsNode) (initMeta : Option RawTypeMeta)
    (acc : ElabAcc) : ElabAcc × Option CorePattern :=
  match nameNode.kind with
  | "Identifier" => (acc, some (.ident nameNode.text))
  | "ObjectBindingPattern" =>
      let elems := childrenOfKind nameNode "BindingElement"
      let isRangeBrand := (initMeta.bind (·.brandBounds)).isSome
      let ownProps := (initMeta.map (·.ownProps)).getD []
      let (a1, fields) := elems.foldl (fun (a, fs) el =>
        if el.hasFlag "hasInitializer" || el.hasFlag "rest" then
          (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "Destructuring defaults and `...rest` are forbidden in Mini-TS." el.span, fs)
        else
          let ids := childrenOfKind el "Identifier"
          let nonIdChildren := el.children.filter (fun c => c.kind != "Identifier" && !isModifierOrPunct c.kind)
          if !nonIdChildren.isEmpty then
            (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
              "Nested destructuring patterns are forbidden in Mini-TS; use flat `const { a, b } = x`." el.span, fs)
          else
            let (propNm, locNm) :=
              match ids with
              | [only] => (only.text, only.text)
              | [p, l] => (p.text, l.text)
              | _ => ("", "")
            if propNm.isEmpty || locNm.isEmpty then
              (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Malformed object destructuring element." el.span, fs)
            else if forbiddenProtoProps.any (· == propNm) then
              (a.addDiag filePath "SOUNDTS_FORBIDDEN_MEMBER"
                s!"Destructuring prototype/reflection property `{propNm}` is forbidden in Mini-TS." el.span, fs)
            else if isRangeBrand && propNm == "seal" then
              (a.addDiag filePath "SOUNDTS_SEAL_CAPABILITY_VIOLATION"
                "Extracting `.seal` from an `IntRange` brand via destructuring is forbidden; call `Brand.seal(...)` directly." el.span, fs)
            else if !ownProps.isEmpty && !ownProps.any (· == propNm) then
              (a.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                s!"Property `{propNm}` is not a declared own property of the destructured object." el.span, fs)
            else
              (a, fs ++ [(propNm, locNm)])
      ) (acc, [])
      (a1, some (.objDestr fields))
  | "ArrayBindingPattern" =>
      let elems := childrenOfKind nameNode "BindingElement"
      let nonElem := nameNode.children.filter (fun c => c.kind != "BindingElement" && !isModifierOrPunct c.kind)
      let a0 :=
        if nonElem.isEmpty then acc
        else acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          "Sparse array destructuring holes are forbidden in Mini-TS." nameNode.span
      let (a1, names) := elems.foldl (fun (a, ns) el =>
        if el.hasFlag "hasInitializer" || el.hasFlag "rest" then
          (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "Array destructuring defaults and `...rest` are forbidden in Mini-TS." el.span, ns)
        else
          match el.children with
          | [id] =>
              if id.kind == "Identifier" then (a, ns ++ [id.text])
              else (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Nested array destructuring is forbidden in Mini-TS." el.span, ns)
          | _ =>
              (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Unsupported array destructuring element." el.span, ns)
      ) (a0, [])
      (a1, some (.arrDestr names))
  | other =>
      (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
        s!"Unsupported variable binding pattern `{other}` in Mini-TS." nameNode.span, none)

/-! ### 3. Fail-Closed Expression & Statement Lowering (`elabExpr` / `elabStmt`) -/

private def checkEqualityTypes (filePath : String) (lhs rhs : RawTsNode) (sp : SpanIR) (acc : ElabAcc) : ElabAcc :=
  match lhs.typeMeta, rhs.typeMeta with
  | some lm, some rm =>
      if lm.hasTypeParam || rm.hasTypeParam then
        acc.addDiag filePath "SOUNDTS_POLYMORPHIC_EQUALITY"
          "`===`/`!==` is forbidden on generic type parameters (breaks relational parametricity)." sp
      else if (lm.isPrimitiveEq && rm.isPrimitiveEq) || lm.isUndefinedOrNull || rm.isUndefinedOrNull then
        acc
      else
        acc.addDiag filePath "SOUNDTS_UNSUPPORTED_EQUALITY"
          "`===`/`!==` is only allowed on primitive types or `undefined`/`null` checks; use `deepEqual(a, b)` for structural comparison." sp
  | _, _ => acc

mutual
  private partial def elabExpr (filePath : String) (sc : ElabScope)
      (n : RawTsNode) (acc : ElabAcc) : ElabAcc × CoreExpr :=
    match n.kind with
    | "NumericLiteral" =>
        match parseSafeIntText n.text with
        | some iv => (acc, .intLit iv)
        | none    => (acc, .numLit n.text)
    | "StringLiteral" | "NoSubstitutionTemplateLiteral" =>
        (acc, .strLit (stripQuotes n.text))
    | "TrueKeyword"  => (acc, .boolLit true)
    | "FalseKeyword" => (acc, .boolLit false)
    | "NullKeyword"  => (acc, .nullLit)
    | "TemplateExpression" =>
        let (a1, parts) := n.children.foldl (fun (a, ps) c =>
          if c.kind == "TemplateSpan" then
            match c.children.head? with
            | some e =>
                let (a', ce) := elabExpr filePath sc e a
                (a', ps ++ [ce])
            | none => (a, ps)
          else (a, ps)) (acc, [])
        (a1, .template parts)
    | "Identifier" =>
        let sym := soundTsSym n
        if sc.withSealFns.any (· == n.text) || sc.opaqueSealers.any (· == n.text) then
          (acc.addDiag filePath "SOUNDTS_SEAL_CAPABILITY_VIOLATION"
            s!"Private sealer `{n.text}` can only appear in a direct call (`{n.text}(...)` / `{n.text}.seal(...)`), never as a value." n.span, .invalid)
        else if sc.rawAdapterVals.any (· == n.text) then
          (acc.addDiag filePath "SOUNDTS_RAW_IMPORT_OUTSIDE_EXTERNAL"
            s!"Raw JS value `{n.text}` from `*.raw.ts` can ONLY be passed as `fn:` inside top-level `external(\{ ... })`." n.span, .invalid)
        else if isTopLevelOnlyFactorySym sym then
          (acc.addDiag filePath "SOUNDTS_TOP_LEVEL_FACTORY_ONLY"
            s!"`{sym}` can only be invoked at module top-level `const` declarations." n.span, .invalid)
        else if sc.valScope.any (· == n.text) || allowedAmbientValues.any (· == n.text) then
          (acc, .var n.text n.span)
        else
          (acc.addDiag filePath "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT"
            s!"Identifier `{n.text}` is not in the Mini-TS allowed value scope." n.span, .invalid)
    | "ParenthesizedExpression" =>
        match n.children.head? with
        | some inner => elabExpr filePath sc inner acc
        | none       => (acc, .invalid)
    | "PrefixUnaryExpression" =>
        if allowedUnaryOps.any (fun p => p.1 == n.op) then
          match n.children.head? with
          | some arg =>
              let (a1, ca) := elabExpr filePath sc arg acc
              (a1, .unary n.op ca)
          | none => (acc, .invalid)
        else
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_OPERATOR"
            s!"Unary operator `{n.op}` is not in the Mini-TS whitelist." n.span, .invalid)
    | "BinaryExpression" =>
        if allowedBinaryOps.any (fun p => p.1 == n.op) then
          let exprs := n.children.filter (fun c => !c.kind.endsWith "Token")
          match exprs with
          | [lhs, rhs] =>
              let aEq :=
                if n.op == "EqualsEqualsEqualsToken" || n.op == "ExclamationEqualsEqualsToken" then
                  checkEqualityTypes filePath lhs rhs n.span acc
                else acc
              let (a1, cl) := elabExpr filePath sc lhs aEq
              let (a2, cr) := elabExpr filePath sc rhs a1
              (a2, .binary n.op cl cr)
          | _ =>
              (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Malformed binary expression." n.span, .invalid)
        else
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_OPERATOR"
            s!"Binary operator `{n.op}` is not in the Mini-TS whitelist." n.span, .invalid)
    | "ConditionalExpression" =>
        let exprs := n.children.filter (fun c => c.kind != "QuestionToken" && c.kind != "ColonToken")
        match exprs with
        | [c, t, f] =>
            let (a1, cc) := elabExpr filePath sc c acc
            let (a2, ct) := elabExpr filePath sc t a1
            let (a3, cf) := elabExpr filePath sc f a2
            (a3, .ternary cc ct cf)
        | _ =>
            (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
              "Malformed conditional expression." n.span, .invalid)
    | "ArrayLiteralExpression" =>
        let (a1, elems) := n.children.foldl (fun (a, es) c =>
          let (a', ce) := elabExpr filePath sc c a
          (a', es ++ [ce])) (acc, [])
        (a1, .arrayLit elems)
    | "ObjectLiteralExpression" =>
        let (a1, fields) := n.children.foldl (fun (a, fs) prop =>
          if prop.kind == "PropertyAssignment" then
            match prop.children with
            | [keyNode, valNode] =>
                let a1 :=
                  if keyNode.kind == "Identifier" || keyNode.kind == "StringLiteral" || keyNode.kind == "NumericLiteral" then a
                  else a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    s!"Computed property key `{keyNode.kind}` is not in the Mini-TS whitelist." keyNode.span
                let (a2, cv) := elabExpr filePath sc valNode a1
                (a2, fs ++ [(stripQuotes keyNode.text, cv)])
            | _ =>
                (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed object property." prop.span, fs)
          else if prop.kind == "ShorthandPropertyAssignment" then
            match prop.children.head? with
            | some id =>
                let (a2, cv) := elabExpr filePath sc id a
                (a2, fs ++ [(id.text, cv)])
            | none => (a, fs)
          else
            (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
              s!"Object literal member `{prop.kind}` is not in the Mini-TS whitelist." prop.span, fs)
        ) (acc, [])
        (a1, .objLit fields)
    | "PropertyAccessExpression" =>
        match n.children with
        | [obj, prop] =>
            if prop.kind != "Identifier" then
              (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                s!"Unsupported property name `{prop.kind}` in Mini-TS." prop.span, .invalid)
            else
              let propName := prop.text
              let objSym := soundTsSym obj
              let objMeta := obj.typeMeta
              let (acc1, cObj) := elabExpr filePath sc obj acc
              -- 1. Prototype / reflection names are ALWAYS forbidden
              if forbiddenProtoProps.any (· == propName) then
                (acc1.addDiag filePath "SOUNDTS_FORBIDDEN_MEMBER"
                  s!"Prototype/reflection member `.{propName}` is forbidden in Mini-TS." prop.span, .invalid)
              -- 2. `Effect.*` namespace (resolved via soundTsSymbol, resilient to aliasing!)
              else if objSym == "Effect" then
                if allowedEffectMembers.any (· == propName) then
                  (acc1, .propGet cObj propName)
                else
                  (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                    s!"`Effect.{propName}` is not in the Mini-TS `Effect` whitelist." prop.span, .invalid)
              -- 3. `Decode.*` namespace (parametricity-safe declarative decoders)
              else if objSym == "Decode" then
                if allowedDecodeMembers.any (· == propName) then
                  (acc1, .propGet cObj propName)
                else
                  (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                    s!"`Decode.{propName}` is not in the Mini-TS `Decode` whitelist." prop.span, .invalid)
              -- 4. `IntRange.seal` is NEVER allowed outside direct call position `Brand.seal(expr)`!
              else if (objMeta.bind (·.brandBounds)).isSome && propName == "seal" then
                (acc1.addDiag filePath "SOUNDTS_SEAL_CAPABILITY_VIOLATION"
                  "`IntRange.seal` can only appear in direct call position `Brand.seal(expr)`, never aliased or parenthesized." prop.span, .invalid)
              -- 5. Array / union-of-arrays check (blocks mixed union `.reverse()` bypass!)
              else if (objMeta.map (·.hasArrayLike)).getD false then
                if (objMeta.map (·.isArray)).getD false &&
                   (allowedBuiltinProps.any (· == propName) || allowedArrayMethods.any (· == propName)) then
                  (acc1, .propGet cObj propName)
                else
                  (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_ARRAY_METHOD"
                    s!"Array member `.{propName}` is not in the Mini-TS pure whitelist (or receiver is a mixed union)." prop.span, .invalid)
              -- 6. String / union-of-strings check
              else if (objMeta.map (·.hasStringLike)).getD false then
                if (objMeta.map (·.isString)).getD false &&
                   (allowedBuiltinProps.any (· == propName) || allowedStringMethods.any (· == propName)) then
                  (acc1, .propGet cObj propName)
                else
                  (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                    s!"String member `.{propName}` is not in the Mini-TS pure whitelist (or receiver is a mixed union)." prop.span, .invalid)
              -- 7. Fail-closed declared own-property whitelist (blocks `fn.constructor`, `obj.toString`, etc.)
              else
                match objMeta with
                | some m =>
                    if m.ownProps.any (· == propName) then
                      (acc1, .propGet cObj propName)
                    else
                      (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                        s!"Property `.{propName}` is not a declared own property on receiver type `{m.typeText}`." prop.span, .invalid)
                | none =>
                    (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                      s!"Cannot verify property `.{propName}` without TypeChecker metadata." prop.span, .invalid)
        | _ => (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed property access." n.span, .invalid)
    | "ElementAccessExpression" =>
        match n.children with
        | [obj, idx] =>
            let isArr := (obj.typeMeta.map (·.isArray)).getD false
            let isNumIdx := (idx.typeMeta.map (·.isNumber)).getD false
            let acc1 :=
              if isArr && isNumIdx then acc
              else acc.addDiag filePath "SOUNDTS_DYNAMIC_INDEX"
                "Element indexing is only allowed on arrays/tuples with numeric indices." n.span
            let (acc2, cObj) := elabExpr filePath sc obj acc1
            let (acc3, cIdx) := elabExpr filePath sc idx acc2
            (acc3, .indexGet cObj cIdx)
        | _ => (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed element access." n.span, .invalid)
    | "ArrowFunction" =>
        if n.hasFlag "async" then
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "`async` arrow functions are forbidden in Mini-TS; use `Effect`." n.span, .invalid)
        else
          let tparamNodes := childrenOfKind n "TypeParameter"
          let tparams := tparamNodes.filterMap (fun tp => (childOfKind? tp "Identifier").map (·.text))
          let tyScope' := tparams ++ sc.tyScope
          let accTp := tparamNodes.foldl (fun a tp =>
            (typeNodeChildren tp).foldl (fun a' t => (elabType filePath tyScope' sc.valScope t a').1) a) acc
          let params := childrenOfKind n "Parameter"
          let (acc1, coreParams) := elabParamList filePath tyScope' sc.valScope params accTp
          let retTypes := typeNodeChildren n
          let acc2 := retTypes.foldl (fun a t => (elabType filePath tyScope' sc.valScope t a).1) acc1
          let bodyOpt := n.children.reverse.head?
          let pNames := coreParams.map (·.name)
          let sc' : ElabScope :=
            { sc with
              valScope := pNames ++ sc.valScope
              tyScope := tyScope'
              inEffectGen := false }
          match bodyOpt with
          | some body =>
              if body.kind == "Block" then
                let (acc3, stmts) := elabBlock filePath sc' body acc2
                (acc3, .arrow coreParams (.block stmts))
              else
                let (acc3, ce) := elabExpr filePath sc' body acc2
                (acc3, .arrow coreParams (.expr ce))
          | none => (acc2, .invalid)
    | "YieldExpression" =>
        if !sc.inEffectGen then
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "`yield*` is only allowed inside `Effect.gen(function* () { ... })`." n.span, .invalid)
        else if !n.hasFlag "asterisk" then
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "Plain `yield` is forbidden in `Effect.gen`; use `yield*`." n.span, .invalid)
        else
          match n.children.find? (fun c => c.kind != "AsteriskToken") with
          | some arg =>
              let (a1, ce) := elabExpr filePath sc arg acc
              (a1, .yieldStar ce)
          | none => (acc, .invalid)
    | "CallExpression" =>
        match splitCallChildren n with
        | none => (acc, .invalid)
        | some (callee, typeArgs, valArgs) =>
            let acc0 := typeArgs.foldl (fun a t => (elabType filePath sc.tyScope sc.valScope t a).1) acc
            -- Case 1: Direct call to private `Sealed.withSeal` sealer `sealFn(arg)`
            if callee.kind == "Identifier" && sc.withSealFns.any (· == callee.text) then
              match valArgs with
              | [arg0] =>
                  let (a1, ca) := elabExpr filePath sc arg0 acc0
                  (a1, .sealCall "withSeal" callee.text ca)
              | _ =>
                  (acc0.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    s!"Private sealer `{callee.text}` expects 1 argument." n.span, .invalid)
            -- Case 2: Direct call to private `Sealed.opaque` sealer `sealer.seal(arg)`
            else if callee.kind == "PropertyAccessExpression" &&
                (match callee.children with
                  | [obj, prop] => obj.kind == "Identifier" && sc.opaqueSealers.any (· == obj.text) && prop.text == "seal"
                  | _ => false) then
              let sealerNm := match callee.children.head? with | some o => o.text | none => ""
              match valArgs with
              | [arg0] =>
                  let (a1, ca) := elabExpr filePath sc arg0 acc0
                  (a1, .sealCall "opaque" sealerNm ca)
              | _ =>
                  (acc0.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    s!"Opaque sealer `{sealerNm}.seal` expects 1 argument." n.span, .invalid)
            -- Case 3: `Effect.gen(function* () { ... })` (alias-resilient via soundTsSymbol!)
            else if isSoundTsMethodCall callee "Effect" "gen" then
              let (accC, _) := elabExpr filePath sc callee acc0
              match valArgs with
              | [genFn] =>
                  if genFn.kind == "FunctionExpression" && genFn.hasFlag "asterisk" && !genFn.hasFlag "async" then
                    let genParams := childrenOfKind genFn "Parameter"
                    let accP :=
                      if genParams.isEmpty then accC
                      else accC.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                        "`Effect.gen` generator `function* ()` must not declare parameters." genFn.span
                    let accRT := (typeNodeChildren genFn).foldl (fun a t => (elabType filePath sc.tyScope sc.valScope t a).1) accP
                    match childOfKind? genFn "Block" with
                    | some blk =>
                        let (accB, stmts) := elabBlock filePath { sc with inEffectGen := true } blk accRT
                        (accB, .effectGen stmts)
                    | none =>
                        (accRT.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                          "`Effect.gen` generator must have a block body." genFn.span, .invalid)
                  else
                    (accC.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                      "`Effect.gen` only accepts `function* () { ... }`." genFn.span, .invalid)
              | _ =>
                  (accC.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    "`Effect.gen` expects a single `function* () { ... }` argument." n.span, .invalid)
            -- Case 4: Direct `IntRange.seal(expr)` -> lowered to `.intSeal lo hi arg`!
            else if callee.kind == "PropertyAccessExpression" &&
                (match callee.children with
                  | [obj, prop] => prop.text == "seal" && (obj.typeMeta.bind (·.brandBounds)).isSome
                  | _ => false) then
              match callee.children, valArgs with
              | [obj, _], [arg0] =>
                  -- Elaborate receiver `obj` (NOT `obj.seal`, which is forbidden as a standalone value)
                  let (accObj, _) := elabExpr filePath sc obj acc0
                  let (accArg, cArg) := elabExpr filePath sc arg0 accObj
                  match obj.typeMeta.bind (·.brandBounds) with
                  | some (lo, hi) => (accArg, .intSeal lo hi cArg n.span)
                  | none          => (accArg, .invalid)
              | _, _ =>
                  (acc0.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    "`IntRange.seal` expects 1 argument." n.span, .invalid)
            -- Case 5: Top-level-only factories forbidden inside expressions
            else if isSoundTsMethodCall callee "Sealed" "opaque" || isSoundTsMethodCall callee "Sealed" "withSeal" then
              (acc0.addDiag filePath "SOUNDTS_TOP_LEVEL_FACTORY_ONLY"
                "`Sealed.opaque` / `Sealed.withSeal` can only be declared at module top level." n.span, .invalid)
            -- Case 6: Normal pure function / method call
            else
              let (accC, cCallee) := elabExpr filePath sc callee acc0
              let (accA, cArgs) := valArgs.foldl (fun (a, out) arg =>
                let (a', ca) := elabExpr filePath sc arg a
                (a', out ++ [ca])) (accC, [])
              (accA, .call cCallee cArgs n.span)
    | other =>
        (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          s!"Expression syntax `{other}` is not in the Mini-TS whitelist." n.span, .invalid)

  private partial def elabStmtList (filePath : String) (sc : ElabScope) (inSwitch : Bool)
      (stmts : List RawTsNode) (acc : ElabAcc) : ElabAcc × List CoreStmt × ElabScope :=
    stmts.foldl (fun (a, out, scCur) st =>
      let (a', cStmts, scNext) := elabStmt filePath scCur inSwitch st a
      (a', out ++ cStmts, scNext)) (acc, [], sc)

  private partial def elabBlock (filePath : String) (sc : ElabScope)
      (blk : RawTsNode) (acc : ElabAcc) : ElabAcc × List CoreStmt :=
    let (a1, stmts, _) := elabStmtList filePath sc false blk.children acc
    (a1, stmts)

  private partial def elabStmt (filePath : String) (sc : ElabScope) (inSwitch : Bool)
      (st : RawTsNode) (acc : ElabAcc) : ElabAcc × List CoreStmt × ElabScope :=
    match st.kind with
    | "EmptyStatement" => (acc, [], sc)
    | "Block" =>
        let (a1, stmts) := elabBlock filePath sc st acc
        (a1, [.block stmts], sc)
    | "BreakStatement" =>
        if inSwitch && st.children.isEmpty then
          (acc, [.breakStmt], sc)
        else
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "`break` is only allowed (unlabeled) inside `switch` cases in Mini-TS." st.span, [], sc)
    | "VariableStatement" =>
        match childOfKind? st "VariableDeclarationList" with
        | none => (acc, [], sc)
        | some vlist =>
            if !vlist.hasFlag "const" then
              (acc.addDiag filePath "SOUNDTS_MUTABLE_BINDING"
                "Only `const` bindings are allowed in Mini-TS (no `let` or `var`)." st.span, [], sc)
            else
              vlist.children.foldl (fun (a, out, scCur) decl =>
                if decl.kind != "VariableDeclaration" then (a, out, scCur)
                else
                  match decl.children with
                  | nameNode :: rest =>
                      let tnodes := rest.filter (fun c => c.hasFlag "isTypeNode")
                      let nonTypes := rest.filter (fun c => !c.hasFlag "isTypeNode")
                      let a1 := tnodes.foldl (fun a' t => (elabType filePath scCur.tyScope scCur.valScope t a').1) a
                      match nonTypes with
                      | [init] =>
                          let (a2, patOpt) := elabLocalPattern filePath nameNode init.typeMeta a1
                          let (a3, cInit) := elabExpr filePath scCur init a2
                          match patOpt with
                          | some pat =>
                              let rb := decl.typeMeta.bind (·.rangeBounds)
                              let isEff := (decl.typeMeta.map (·.isEffect)).getD false
                              let scNext := { scCur with valScope := pat.boundNames ++ scCur.valScope }
                              (a3, out ++ [.constDecl pat cInit rb isEff decl.span], scNext)
                          | none => (a3, out, scCur)
                      | _ =>
                          (a1.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                            "`const` declaration must have a single initializer." decl.span, out, scCur)
                  | [] => (a, out, scCur)
              ) (acc, [], sc)
    | "IfStatement" =>
        match st.children with
        | [cond, thenSt] =>
            let (a1, cCond) := elabExpr filePath sc cond acc
            let (a2, cThen, _) := elabStmt filePath sc inSwitch thenSt a1
            (a2, [.ifStmt cCond cThen []], sc)
        | [cond, thenSt, elseSt] =>
            let (a1, cCond) := elabExpr filePath sc cond acc
            let (a2, cThen, _) := elabStmt filePath sc inSwitch thenSt a1
            let (a3, cElse, _) := elabStmt filePath sc inSwitch elseSt a2
            (a3, [.ifStmt cCond cThen cElse], sc)
        | _ => (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed `if` statement." st.span, [], sc)
    | "SwitchStatement" =>
        match st.children with
        | [scrut, caseBlk] =>
            let (a1, cScrut) := elabExpr filePath sc scrut acc
            let (a2, cases) := caseBlk.children.foldl (fun (a, cs) clause =>
              if clause.kind == "CaseClause" then
                match clause.children with
                | [] => (a, cs)
                | pat :: bodyStmts =>
                    let (aP, cPat) := elabExpr filePath sc pat a
                    let (aB, cBody, _) := elabStmtList filePath sc true bodyStmts aP
                    (aB, cs ++ [(some cPat, cBody)])
              else if clause.kind == "DefaultClause" then
                let (aB, cBody, _) := elabStmtList filePath sc true clause.children a
                (aB, cs ++ [(none, cBody)])
              else (a, cs)) (a1, [])
            (a2, [.switchStmt cScrut cases], sc)
        | _ => (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed `switch` statement." st.span, [], sc)
    | "ReturnStatement" =>
        match st.children.head? with
        | some expr =>
            let (a1, ce) := elabExpr filePath sc expr acc
            (a1, [.returnStmt (some ce)], sc)
        | none => (acc, [.returnStmt none], sc)
    | "ExpressionStatement" =>
        match st.children.head? with
        | some expr =>
            if sc.inEffectGen && expr.kind == "YieldExpression" then
              let (a1, ce) := elabExpr filePath sc expr acc
              (a1, [.yieldStmt ce], sc)
            else if (expr.typeMeta.map (·.isEffect)).getD false then
              (acc.addDiag filePath "SOUNDTS_UNUSED_EFFECT"
                "Unused `Effect` expression statement; bind it with `yield*` or `return`." st.span, [], sc)
            else
              (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Bare expression statement is forbidden in Mini-TS (pure expressions cannot have side effects)." st.span, [], sc)
        | none => (acc, [], sc)
    | other =>
        (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          s!"Statement syntax `{other}` is not in the Mini-TS whitelist." st.span, [], sc)
end

/-! ### 4. Outer `.ts` Boundary Check (Forbids `IntRange.seal` & `Sealed.opaque`/`withSeal`) -/

private partial def scanOuterTsBoundary (filePath : String) (n : RawTsNode) (acc : List DiagnosticIR) :
    List DiagnosticIR :=
  let here : List DiagnosticIR :=
    if n.kind == "PropertyAccessExpression" then
      match n.children with
      | [obj, prop] =>
          if prop.text == "seal" && (obj.typeMeta.bind (·.brandBounds)).isSome then
            [{ filePath
               code := "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND"
               message := "`IntRange.seal` is forbidden outside `*.sound.ts` (even aliased); use `.trySeal(...)` in regular `.ts` files."
               span := n.span }]
          else if soundTsSym obj == "Sealed" && (prop.text == "opaque" || prop.text == "withSeal") then
            [{ filePath
               code := "SOUNDTS_SEAL_FORBIDDEN_OUTSIDE_SOUND"
               message := s!"`Sealed.{prop.text}` is forbidden outside `*.sound.ts`; only `*.sound.ts` modules may create opaque/unchecked brands."
               span := n.span }]
          else []
      | _ => []
    else if n.kind == "VariableDeclaration" then
      match n.children with
      | nameNode :: rest =>
          let nonTypes := rest.filter (fun c => !c.hasFlag "isTypeNode")
          match nonTypes.reverse.head? with
          | some init =>
              if nameNode.kind == "ObjectBindingPattern" && (init.typeMeta.bind (·.brandBounds)).isSome then
                let elems := childrenOfKind nameNode "BindingElement"
                let stealsSeal := elems.any fun el =>
                  match (childrenOfKind el "Identifier").head? with
                  | some id => id.text == "seal"
                  | none    => false
                if stealsSeal then
                  [{ filePath
                     code := "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND"
                     message := "Destructuring `.seal` from an `IntRange` brand is forbidden outside `*.sound.ts`."
                     span := nameNode.span }]
                else []
              else []
          | none => []
      | [] => []
    else []
  n.children.foldl (fun a c => scanOuterTsBoundary filePath c a) (acc ++ here)

/-! ### 5. Top-Level Import & Module Elaboration (`elaborateFile`) -/

private def elabImportStmt (filePath : String) (st : RawTsNode) (acc : ElabAcc) :
    ElabAcc × Option CoreImport × List String × List String × List String :=
  match childOfKind? st "ImportClause", childOfKind? st "StringLiteral" with
  | some clause, some modSpec =>
      let spec := stripQuotes modSpec.text
      let isTypeOnly := clause.hasFlag "typeOnly"
      let rKind := st.resolvedImportKind
      let clauseRaw := clause.text
      let clauseText :=
        if isTypeOnly && clauseRaw.startsWith "type " then (clauseRaw.drop 5).toString
        else clauseRaw
      match childOfKind? clause "NamedImports" with
      | none =>
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "Unsupported import form in Mini-TS (namespace/default/side-effect imports are forbidden); use `import { ... }`." st.span,
           none, [], [], [])
      | some ni =>
          let specs := childrenOfKind ni "ImportSpecifier"
          let hasDefaultIdent := (childOfKind? clause "Identifier").isSome
          let aDef :=
            if hasDefaultIdent then
              acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Default imports are forbidden in Mini-TS; use named imports `{ ... }`." clause.span
            else acc
          -- Validate module boundary whitelist
          let kindAllowed :=
            rKind == "sound-ts" || rKind == "sound-file" || rKind == "raw-file" ||
            (isTypeOnly && rKind == "sig-file")
          let aMod :=
            if kindAllowed then aDef
            else aDef.addDiag filePath "SOUNDTS_FORBIDDEN_IMPORT"
              s!"Import from `{spec}` is forbidden in `*.sound.ts`; only `sound-ts`, `*.sound.ts`, `*.raw.ts`, or `import type` from `*.sig.ts` are allowed." modSpec.span
          let (acc1, vals, tys, rawVals, soundTys, typeOnlySpecs) :=
            specs.foldl (fun (a, vs, ts, rvs, stys, toSpecs) sp =>
              let isSpType := isTypeOnly || sp.hasFlag "typeOnly"
              let ids := childrenOfKind sp "Identifier"
              let (origName, localName) :=
                match ids with
                | [only] => (only.text, only.text)
                | [orig, loc] => (orig.text, loc.text)
                | _ => (sp.text, sp.text)
              let a' :=
                if rKind == "sound-ts" then
                  if isSpType then
                    if allowedSoundTsTypeImports.any (· == origName) then a
                    else a.addDiag filePath "SOUNDTS_FORBIDDEN_IMPORT"
                      s!"Type `{origName}` from `sound-ts` is not allowed in `*.sound.ts`." sp.span
                  else
                    if allowedSoundTsValueImports.any (· == origName) then a
                    else a.addDiag filePath "SOUNDTS_FORBIDDEN_IMPORT"
                      s!"Value `{origName}` from `sound-ts` is forbidden in `*.sound.ts` (e.g. `runEffect`/`runDecoder` are outer-`.ts`-only)." sp.span
                else if rKind == "sig-file" && !isSpType then
                  a.addDiag filePath "SOUNDTS_FORBIDDEN_IMPORT"
                    s!"Value import `{origName}` from `*.sig.ts` is forbidden; import runtime values from `*.sound.ts` or use `import type`." sp.span
                else a
              let stys' := if rKind == "sound-ts" then origName :: stys else stys
              let toSpecText := if origName == localName then origName else s!"{origName} as {localName}"
              let toSpecs' := if isSpType then toSpecs ++ [toSpecText] else toSpecs
              if isSpType then
                (a', vs, localName :: ts, rvs, stys', toSpecs')
              else if rKind == "raw-file" then
                -- Values from `*.raw.ts` go ONLY into `rawAdapterVals` (restricted to `external({ fn })`)!
                (a', vs, ts, localName :: rvs, stys', toSpecs')
              else
                (a', localName :: vs, localName :: ts, rvs, stys', toSpecs')
            ) (aMod, [], [], [], [], [])
          let typeOnlyClause :=
            if typeOnlySpecs.isEmpty then ""
            else "{ " ++ String.intercalate ", " typeOnlySpecs ++ " }"
          let imp : CoreImport :=
            { specifier := spec
              resolvedFile := st.resolvedImport
              resolvedKind := rKind
              isTypeOnly := isTypeOnly
              clauseText := clauseText
              typeOnlyClauseText := typeOnlyClause
              importedSoundTsTys := soundTys
              span := st.span }
          (acc1, some imp, vals, tys, rawVals)
  | _, _ =>
      (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
        "Unsupported import declaration in Mini-TS; use `import { ... } from \"...\"`." st.span,
       none, [], [], [])

private def ensureExportPrefix (sig : String) : String :=
  let t := sig.trimAscii.toString
  if t.startsWith "export " then t else "export " ++ t

private def buildFnSigText (fn : RawTsNode) : String :=
  -- `bridge.ts` emits only the signature header (up to `{`) as `fn.text` for `FunctionDeclaration`!
  let header := fn.text.trimAscii.toString
  let decl :=
    if header.startsWith "export function " then
      "export declare function " ++ (header.drop 16).toString
    else if header.startsWith "function " then
      "export declare function " ++ (header.drop 9).toString
    else
      ensureExportPrefix header
  decl ++ ";"

private def extractTypeParamDeclAndArgs (n : RawTsNode) : List String × String × String :=
  let tpNodes := childrenOfKind n "TypeParameter"
  let names := tpNodes.filterMap (fun tp => (childOfKind? tp "Identifier").map (·.text))
  if names.isEmpty then
    ([], "", "")
  else
    let declParts := tpNodes.map (fun tp => tp.text.trimAscii.toString)
    let decl := "<" ++ String.intercalate ", " declParts ++ ">"
    let args := "<" ++ String.intercalate ", " names ++ ">"
    (names, decl, args)

private structure PreScan where
  allVals       : List String := []
  allTys        : List String := []
  pubVals       : List String := []
  pubTys        : List String := []
  withSealFns   : List String := []
  opaqueSealers : List String := []
  reExports     : List String := []

private def preScanModule (stmts : List RawTsNode) : PreScan :=
  let reExps := stmts.flatMap fun st =>
    if st.kind == "ExportDeclaration" then
      match childOfKind? st "NamedExports" with
      | some ne =>
          (childrenOfKind ne "ExportSpecifier").filterMap fun es =>
            (childrenOfKind es "Identifier").head?.map (·.text)
      | none => []
    else []
  let base : PreScan := { reExports := reExps }
  stmts.foldl (fun ps st =>
    let isExp := st.hasFlag "export"
    match st.kind with
    | "FunctionDeclaration" =>
        match childOfKind? st "Identifier" with
        | some id =>
            let nm := id.text
            let pub := isExp || reExps.any (· == nm)
            { ps with
              allVals := nm :: ps.allVals
              pubVals := if pub then nm :: ps.pubVals else ps.pubVals }
        | none => ps
    | "TypeAliasDeclaration" | "InterfaceDeclaration" =>
        match childOfKind? st "Identifier" with
        | some id =>
            let nm := id.text
            let pub := isExp || reExps.any (· == nm)
            { ps with
              allTys := nm :: ps.allTys
              pubTys := if pub then nm :: ps.pubTys else ps.pubTys }
        | none => ps
    | "VariableStatement" =>
        match childOfKind? st "VariableDeclarationList" with
        | none => ps
        | some vlist =>
            vlist.children.foldl (fun ps2 decl =>
              if decl.kind != "VariableDeclaration" then ps2
              else
                match decl.children with
                | nameNode :: rest =>
                    let initOpt := (rest.filter (fun c => !c.hasFlag "isTypeNode")).reverse.head?
                    if nameNode.kind == "ObjectBindingPattern" then
                      let isWithSeal :=
                        match initOpt with
                        | some init =>
                            init.kind == "CallExpression" &&
                            (match splitCallChildren init with
                              | some (callee, _, _) => isSoundTsMethodCall callee "Sealed" "withSeal"
                              | none => false)
                        | none => false
                      let elems := childrenOfKind nameNode "BindingElement"
                      elems.foldl (fun ps3 el =>
                        let ids := childrenOfKind el "Identifier"
                        let (propNm, locNm) :=
                          match ids with
                          | [only] => (only.text, only.text)
                          | [p, l] => (p.text, l.text)
                          | _ => ("", "")
                        if locNm.isEmpty then ps3
                        else if isWithSeal && propNm == "seal" then
                          { ps3 with withSealFns := locNm :: ps3.withSealFns }
                        else
                          let pub := isExp || reExps.any (· == locNm)
                          { ps3 with
                            allVals := locNm :: ps3.allVals
                            pubVals := if pub then locNm :: ps3.pubVals else ps3.pubVals }
                      ) ps2
                    else if nameNode.kind == "Identifier" then
                      let nm := nameNode.text
                      let isOpaque :=
                        match initOpt with
                        | some init =>
                            init.kind == "CallExpression" &&
                            (match splitCallChildren init with
                              | some (callee, _, _) => isSoundTsMethodCall callee "Sealed" "opaque"
                              | none => false)
                        | none => false
                      if isOpaque then
                        { ps2 with opaqueSealers := nm :: ps2.opaqueSealers }
                      else
                        let pub := isExp || reExps.any (· == nm)
                        { ps2 with
                          allVals := nm :: ps2.allVals
                          pubVals := if pub then nm :: ps2.pubVals else ps2.pubVals }
                    else ps2
                | [] => ps2
            ) ps
    | _ => ps
  ) base

/-- Elaborate the config object of `external({ name, fn, decode, onError })`:
    - `fn:` MUST be a raw value imported from `*.raw.ts` (`sc.rawAdapterVals`)
    - `name:` MUST be a string literal
    - `decode:` and `onError:` elaborate as pure Mini-TS expressions! -/
private def elabExternalConfig (filePath : String) (sc : ElabScope) (cfgObj : RawTsNode)
    (fallbackName : String) (acc : ElabAcc) : ElabAcc × String :=
  if cfgObj.kind != "ObjectLiteralExpression" then
    (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
      "`external(...)` requires an inline object literal `{ name, fn, decode, onError }`." cfgObj.span,
     fallbackName)
  else
    cfgObj.children.foldl (fun (a, extNm) prop =>
      if prop.kind == "PropertyAssignment" then
        match prop.children with
        | [keyNode, valNode] =>
            let k := stripQuotes keyNode.text
            if k == "name" then
              if valNode.kind == "StringLiteral" then
                (a, stripQuotes valNode.text)
              else
                (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                  "`external({ name })` must be a string literal." valNode.span, extNm)
            else if k == "fn" then
              if valNode.kind == "Identifier" && sc.rawAdapterVals.any (· == valNode.text) then
                (a, extNm)
              else
                (a.addDiag filePath "SOUNDTS_EXTERNAL_FN_MUST_BE_RAW"
                  "`external({ fn })` must reference a function imported from a `*.raw.ts` adapter file." valNode.span, extNm)
            else if k == "decode" || k == "onError" then
              let (a', _) := elabExpr filePath sc valNode a
              (a', extNm)
            else
              (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                s!"Unknown field `{k}` in `external(\{ ... })` config." keyNode.span, extNm)
        | _ => (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed `external` config property." prop.span, extNm)
      else if prop.kind == "ShorthandPropertyAssignment" then
        match prop.children.head? with
        | some id =>
            if id.text == "fn" then
              if sc.rawAdapterVals.any (· == id.text) then (a, extNm)
              else (a.addDiag filePath "SOUNDTS_EXTERNAL_FN_MUST_BE_RAW"
                "`external({ fn })` must reference a function imported from a `*.raw.ts` adapter file." id.span, extNm)
            else if id.text == "decode" || id.text == "onError" then
              ((elabExpr filePath sc id a).1, extNm)
            else
              (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                s!"Unsupported shorthand field `{id.text}` in `external` config." id.span, extNm)
        | none => (a, extNm)
      else
        (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          s!"Unsupported member `{prop.kind}` in `external` config." prop.span, extNm)
    ) (acc, fallbackName)

private structure ModAcc where
  elabAcc   : ElabAcc := {}
  typeDecls : List CoreTypeDecl := []
  fnDecls   : List CoreFnDecl := []
  valDecls  : List CoreValDecl := []
  sealeds   : List CoreSealed := []
  ranges    : List CoreIntRange := []
  externals : List CoreExternal := []
  laws      : List CoreLaw := []

private def ModAcc.addDiag (ma : ModAcc) (filePath code message : String) (sp : SpanIR) : ModAcc :=
  { ma with elabAcc := ma.elabAcc.addDiag filePath code message sp }

private def ModAcc.withDiag (ma : ModAcc) (acc : ElabAcc) (filePath code message : String) (sp : SpanIR) : ModAcc :=
  { ma with elabAcc := acc.addDiag filePath code message sp }

/-- Elaborate a single `RawTsFile`:
    - Regular `.ts`: boundary scan only (`IntRange.seal` & `Sealed.opaque`/`withSeal` forbidden).
    - `*.sound.ts`: full closed-world whitelist elaboration into unified `CoreModule`. -/
def elaborateFile (f : RawTsFile) : List DiagnosticIR × Option CoreModule :=
  if !f.isSoundFile then
    (scanOuterTsBoundary f.filePath f.root [], none)
  else
    let stmts := f.root.children.filter (fun c => !isModifierOrPunct c.kind)
    let ps := preScanModule stmts

    -- Pass 1: Elaborate all imports first
    let (accImp, coreImps, impVals, impTys, impRawVals) :=
      stmts.foldl (fun (a, imps, vs, ts, rvs) st =>
        if st.kind == "ImportDeclaration" then
          let (a', impOpt, vs', ts', rvs') := elabImportStmt f.filePath st a
          let imps' := match impOpt with | some i => imps ++ [i] | none => imps
          (a', imps', vs' ++ vs, ts' ++ ts, rvs' ++ rvs)
        else (a, imps, vs, ts, rvs)
      ) ({}, [], [], [], [])

    -- Ensure no private sealer was re-exported via `export { ... }`
    let accSealExp :=
      (ps.withSealFns ++ ps.opaqueSealers).foldl (fun a snm =>
        if ps.reExports.any (· == snm) then
          a.addDiag f.filePath "SOUNDTS_SEAL_EXPORTED"
            s!"Private sealer `{snm}` must NOT be exported." {}
        else a) accImp

    let baseScope : ElabScope :=
      { valScope := ps.allVals ++ impVals
        tyScope := ps.allTys ++ impTys
        pubValScope := ps.pubVals ++ impVals
        pubTyScope := ps.pubTys ++ impTys
        withSealFns := ps.withSealFns
        opaqueSealers := ps.opaqueSealers
        rawAdapterVals := impRawVals }

    let pubScope : ElabScope :=
      { baseScope with
        valScope := baseScope.pubValScope
        tyScope := baseScope.pubTyScope }

    -- Pass 2: Elaborate every top-level statement into unified `CoreModule` IR
    let finalMod : ModAcc :=
      stmts.foldl (fun ma st =>
        let isExpStmt := st.hasFlag "export"
        match st.kind with
        | "ImportDeclaration" => ma
        | "ExportDeclaration" =>
            match childOfKind? st "NamedExports" with
            | some _ => ma
            | none   =>
                ma.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                  "Unsupported export declaration in Mini-TS; use `export { ... }`." st.span
        | "TypeAliasDeclaration" =>
            let nm := (childOfKind? st "Identifier").map (·.text) |>.getD ""
            let isPub := isExpStmt || ps.reExports.any (· == nm)
            let (tparams, tpDecl, tpArgs) := extractTypeParamDeclAndArgs st
            let baseTys := if isPub then baseScope.pubTyScope else baseScope.tyScope
            let baseVals := if isPub then baseScope.pubValScope else baseScope.valScope
            let tyScope' := tparams ++ baseTys
            let tpNodes := childrenOfKind st "TypeParameter"
            let aTp := tpNodes.foldl (fun a tp =>
              (typeNodeChildren tp).foldl (fun a' t => (elabType f.filePath tyScope' baseVals t a').1) a) ma.elabAcc
            let rhsNodes := typeNodeChildren st
            let (a1, coreTy) :=
              match rhsNodes with
              | [rhs] => elabType f.filePath tyScope' baseVals rhs aTp
              | _ => (aTp.addDiag f.filePath "SOUNDTS_UNSUPPORTED_TYPE" "Malformed type alias declaration." st.span, .invalid)
            let decl : CoreTypeDecl :=
              { name := nm
                tparams := tparams
                typeParamDecl := tpDecl
                typeParamArgs := tpArgs
                ty := coreTy
                isExported := isPub
                sigText := if isPub then ensureExportPrefix st.text else ""
                span := st.span }
            { ma with elabAcc := a1, typeDecls := ma.typeDecls ++ [decl] }
        | "InterfaceDeclaration" =>
            let nm := (childOfKind? st "Identifier").map (·.text) |>.getD ""
            let isPub := isExpStmt || ps.reExports.any (· == nm)
            let (tparams, tpDecl, tpArgs) := extractTypeParamDeclAndArgs st
            let baseTys := if isPub then baseScope.pubTyScope else baseScope.tyScope
            let baseVals := if isPub then baseScope.pubValScope else baseScope.valScope
            let tyScope' := tparams ++ baseTys
            let tpNodes := childrenOfKind st "TypeParameter"
            let aTp := tpNodes.foldl (fun a tp =>
              (typeNodeChildren tp).foldl (fun a' t => (elabType f.filePath tyScope' baseVals t a').1) a) ma.elabAcc
            let members := st.children.filter (fun c =>
              c.kind != "Identifier" && c.kind != "TypeParameter" && !isModifierOrPunct c.kind)
            let (a1, fields) := members.foldl (fun (a, fs) m =>
              if m.kind == "PropertySignature" then
                let aRo :=
                  if m.hasFlag "readonly" then a
                  else a.addDiag f.filePath "SOUNDTS_NON_READONLY_PROP"
                    s!"Interface property `{m.text}` in `*.sound.ts` must be `readonly`." m.span
                let aOpt :=
                  if m.hasFlag "optional" then
                    aRo.addDiag f.filePath "SOUNDTS_OPTIONAL_PROP_FORBIDDEN"
                      s!"Optional interface property (`?`) `{m.text}` is forbidden in Mini-TS; use `readonly prop: T | undefined`." m.span
                  else aRo
                let propNm :=
                  match m.children.find? (fun c => c.kind == "Identifier" || c.kind == "StringLiteral") with
                  | some k => stripQuotes k.text
                  | none   => ""
                match typeNodeChildren m with
                | [t] =>
                    let (a2, ct) := elabType f.filePath tyScope' baseVals t aOpt
                    (a2, fs ++ [(propNm, ct)])
                | ts =>
                    let a2 := ts.foldl (fun a' t => (elabType f.filePath tyScope' baseVals t a').1) aOpt
                    (a2, fs ++ [(propNm, .invalid)])
              else
                (a.addDiag f.filePath "SOUNDTS_UNSUPPORTED_TYPE"
                  s!"Unsupported interface member `{m.kind}` in Mini-TS." m.span, fs)) (aTp, [])
            let decl : CoreTypeDecl :=
              { name := nm
                tparams := tparams
                typeParamDecl := tpDecl
                typeParamArgs := tpArgs
                ty := .record fields
                isExported := isPub
                sigText := if isPub then ensureExportPrefix st.text else ""
                span := st.span }
            { ma with elabAcc := a1, typeDecls := ma.typeDecls ++ [decl] }
        | "FunctionDeclaration" =>
            let nm := (childOfKind? st "Identifier").map (·.text) |>.getD "<anon>"
            let isPub := isExpStmt || ps.reExports.any (· == nm)
            if st.hasFlag "async" then
              ma.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                s!"`async function {nm}` is forbidden in Mini-TS; return `Effect`." st.span
            else if st.hasFlag "asterisk" then
              ma.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                s!"Top-level generator `function* {nm}` is forbidden in Mini-TS; use `Effect.gen`." st.span
            else
              match childOfKind? st "Block" with
              | none =>
                  ma.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    s!"Function overload `{nm}` is forbidden in Mini-TS." st.span
              | some blk =>
                  let (tparams, _, _) := extractTypeParamDeclAndArgs st
                  -- Exported function signatures elaborate in `pubScope` so private types never leak!
                  let sigBaseTys := if isPub then baseScope.pubTyScope else baseScope.tyScope
                  let sigBaseVals := if isPub then baseScope.pubValScope else baseScope.valScope
                  let sigTyScope := tparams ++ sigBaseTys
                  let tpNodes := childrenOfKind st "TypeParameter"
                  let aTp := tpNodes.foldl (fun a tp =>
                    (typeNodeChildren tp).foldl (fun a' t => (elabType f.filePath sigTyScope sigBaseVals t a').1) a) ma.elabAcc
                  let params := childrenOfKind st "Parameter"
                  let (a1, coreParams) := elabParamList f.filePath sigTyScope sigBaseVals params aTp
                  let retTypes := typeNodeChildren st
                  let a2 := retTypes.foldl (fun a' t => (elabType f.filePath sigTyScope sigBaseVals t a').1) a1
                  let fnScope : ElabScope :=
                    { baseScope with
                      valScope := (coreParams.map (·.name)) ++ baseScope.valScope
                      tyScope := tparams ++ baseScope.tyScope }
                  let (a3, bodyStmts) := elabBlock f.filePath fnScope blk a2
                  let decl : CoreFnDecl :=
                    { name := nm
                      params := coreParams
                      body := .block bodyStmts
                      isExported := isPub
                      sigText := if isPub then buildFnSigText st else ""
                      span := st.span }
                  { ma with elabAcc := a3, fnDecls := ma.fnDecls ++ [decl] }
        | "VariableStatement" =>
            match childOfKind? st "VariableDeclarationList" with
            | none => ma
            | some vlist =>
                if !vlist.hasFlag "const" then
                  ma.addDiag f.filePath "SOUNDTS_MUTABLE_BINDING"
                    "Top-level variable must use `const`." st.span
                else
                  vlist.children.foldl (fun ma0 decl =>
                    if decl.kind != "VariableDeclaration" then ma0
                    else
                      match decl.children with
                      | nameNode :: rest =>
                          let tnodes := rest.filter (fun c => c.hasFlag "isTypeNode")
                          let nonTypes := rest.filter (fun c => !c.hasFlag "isTypeNode")
                          let nm := if nameNode.kind == "Identifier" then nameNode.text else ""
                          let isPub := isExpStmt || (!nm.isEmpty && ps.reExports.any (· == nm))
                          let sigTySc := if isPub then baseScope.pubTyScope else baseScope.tyScope
                          let sigValSc := if isPub then baseScope.pubValScope else baseScope.valScope
                          let aT := tnodes.foldl (fun a' t => (elabType f.filePath sigTySc sigValSc t a').1) ma0.elabAcc
                          match nonTypes with
                          | [init] =>
                              if init.kind == "CallExpression" then
                                match splitCallChildren init with
                                | some (callee, tArgs, vArgs) =>
                                    -- A. `Sealed(name, pred)` (alias-resilient!)
                                    if isSoundTsCall callee "Sealed" && nameNode.kind == "Identifier" then
                                      match vArgs with
                                      | [nameArg, predArg] =>
                                          let aNm :=
                                            if nameArg.kind == "StringLiteral" then aT
                                            else aT.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                              "`Sealed(name, predicate)` name must be a string literal." nameArg.span
                                          let bName := stripQuotes nameArg.text
                                          let (aP, cPred) := elabExpr f.filePath pubScope predArg aNm
                                          let sigT := if isPub then ensureExportPrefix st.text else ""
                                          { ma0 with
                                            elabAcc := aP
                                            sealeds := ma0.sealeds ++
                                              [{ kind := .tryOnly, name := bName, brandId := nameNode.text,
                                                 sealId := "", predBody := some cPred, isExported := isPub,
                                                 sigText := sigT, span := decl.span }] }
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`Sealed(name, predicate)` requires 2 arguments." init.span
                                    -- B. `Sealed.withSeal(name, pred)` (alias-resilient!)
                                    else if isSoundTsMethodCall callee "Sealed" "withSeal" && nameNode.kind == "ObjectBindingPattern" then
                                      match vArgs with
                                      | [nameArg, predArg] =>
                                          let aNm :=
                                            if nameArg.kind == "StringLiteral" then aT
                                            else aT.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                              "`Sealed.withSeal(name, predicate)` name must be a string literal." nameArg.span
                                          let bName := stripQuotes nameArg.text
                                          let elems := childrenOfKind nameNode "BindingElement"
                                          let (brandId, sealId) :=
                                            elems.foldl (fun (bi, si) el =>
                                              let ids := childrenOfKind el "Identifier"
                                              match ids with
                                              | [only] =>
                                                  if only.text == "brand" then (only.text, si)
                                                  else if only.text == "seal" then (bi, only.text)
                                                  else (bi, si)
                                              | [p, l] =>
                                                  if p.text == "brand" then (l.text, si)
                                                  else if p.text == "seal" then (bi, l.text)
                                                  else (bi, si)
                                              | _ => (bi, si)) (bName, "seal")
                                          let aE :=
                                            if isExpStmt then
                                              aNm.addDiag f.filePath "SOUNDTS_SEAL_EXPORTED"
                                                s!"Do not `export` destructuring of `Sealed.withSeal`; export only `brand` (`export \{ {brandId} }`)." decl.span
                                            else aNm
                                          let (aP, cPred) := elabExpr f.filePath pubScope predArg aE
                                          let brandExported := ps.reExports.any (· == brandId)
                                          let sigT :=
                                            if brandExported then s!"export const {brandId} = Sealed(\"{bName}\", {predArg.text});"
                                            else ""
                                          { ma0 with
                                            elabAcc := aP
                                            sealeds := ma0.sealeds ++
                                              [{ kind := .withSeal, name := bName, brandId, sealId,
                                                 predBody := some cPred, isExported := brandExported,
                                                 sigText := sigT, span := decl.span }] }
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`Sealed.withSeal(name, predicate)` requires 2 arguments." init.span
                                    -- C. `Sealed.opaque(name)` (1-arg, supports generic `Saved<T>` AND monomorphic brands!)
                                    else if isSoundTsMethodCall callee "Sealed" "opaque" && nameNode.kind == "Identifier" then
                                      match vArgs with
                                      | [nameArg] =>
                                          let aNm :=
                                            if nameArg.kind == "StringLiteral" then aT
                                            else aT.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                              "`Sealed.opaque(name)` name must be a string literal." nameArg.span
                                          let aE :=
                                            if isExpStmt then
                                              aNm.addDiag f.filePath "SOUNDTS_SEAL_EXPORTED"
                                                s!"Opaque sealer `{nameNode.text}` must NOT be exported; export only `export type Name = SealedValue<\"Name\", ...>`." decl.span
                                            else aNm
                                          let bName := stripQuotes nameArg.text
                                          { ma0 with
                                            elabAcc := aE
                                            sealeds := ma0.sealeds ++
                                              [{ kind := .opaque, name := bName, brandId := "",
                                                 sealId := nameNode.text, predBody := none,
                                                 isExported := false, sigText := "", span := decl.span }] }
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`Sealed.opaque(name)` requires 1 string literal argument." init.span
                                    -- D. `IntRange(name, min, max)` (alias-resilient!)
                                    else if isSoundTsCall callee "IntRange" && nameNode.kind == "Identifier" then
                                      match vArgs with
                                      | [nameArg, loArg, hiArg] =>
                                          let aNm :=
                                            if nameArg.kind == "StringLiteral" then aT
                                            else aT.addDiag f.filePath "SOUNDTS_INVALID_INTRANGE"
                                              "`IntRange(name, min, max)` name must be a string literal." nameArg.span
                                          let rName := stripQuotes nameArg.text
                                          match parseIntLiteralNode loArg, parseIntLiteralNode hiArg with
                                          | some lo, some hi =>
                                              let sigT := if isPub then ensureExportPrefix st.text else ""
                                              { ma0 with
                                                elabAcc := aNm
                                                ranges := ma0.ranges ++
                                                  [{ name := rName, localName := nameNode.text, lo, hi,
                                                     isExported := isPub, sigText := sigT, span := decl.span }] }
                                          | _, _ =>
                                              ma0.withDiag aNm f.filePath "SOUNDTS_INVALID_INTRANGE"
                                                s!"`IntRange(\"{rName}\", ...)` bounds must be integer literals." init.span
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_INVALID_INTRANGE"
                                            "`IntRange(name, min, max)` requires 3 arguments." init.span
                                    -- E. `external({ name, fn, decode, onError })` (alias-resilient!)
                                    else if isSoundTsCall callee "external" && nameNode.kind == "Identifier" then
                                      let aTA := tArgs.foldl (fun a t => (elabType f.filePath baseScope.tyScope baseScope.valScope t a).1) aT
                                      let (aExt, extName) :=
                                        match vArgs with
                                        | [cfgObj] => elabExternalConfig f.filePath baseScope cfgObj nameNode.text aTA
                                        | _ => (aTA.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`external(...)` requires a single config object argument." init.span, nameNode.text)
                                      let fnTy := (decl.typeMeta.map (·.typeText)).getD "unknown"
                                      let valDecl :=
                                        if isPub then
                                          [{ name := nameNode.text, init := .invalid, isExported := true,
                                             sigText := s!"export declare const {nameNode.text}: {fnTy};", span := decl.span }]
                                        else []
                                      { ma0 with
                                        elabAcc := aExt
                                        externals := ma0.externals ++
                                          [{ externalName := extName, localName := nameNode.text,
                                             typeText := fnTy, isExported := isPub, span := decl.span }]
                                        valDecls := ma0.valDecls ++ valDecl }
                                    -- F. `law(fn)` (alias-resilient!)
                                    else if isSoundTsCall callee "law" && nameNode.kind == "Identifier" then
                                      match vArgs with
                                      | [lawFn] =>
                                          let (aL, cLaw) := elabExpr f.filePath pubScope lawFn aT
                                          let params := childrenOfKind lawFn "Parameter"
                                          let isFinite := !params.isEmpty && params.all (fun p => (p.typeMeta.map (·.isFinite)).getD false)
                                          let sigT := if isPub then ensureExportPrefix st.text else ""
                                          { ma0 with
                                            elabAcc := aL
                                            laws := ma0.laws ++
                                              [{ name := nameNode.text, isFiniteDomain := isFinite,
                                                 body := cLaw, isExported := isPub, sigText := sigT, span := decl.span }] }
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`law(fn)` requires a single function argument." init.span
                                    -- G. Regular `const` initialized by a pure call expression
                                    else
                                      let _ := tArgs
                                      let (aE, cInit) := elabExpr f.filePath baseScope init aT
                                      let aPat :=
                                        if nameNode.kind == "Identifier" then aE
                                        else aE.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                          "Top-level `const` must bind a simple identifier (destructuring only allowed for `Sealed.withSeal`)." nameNode.span
                                      let tyText := (decl.typeMeta.map (·.typeText)).getD "unknown"
                                      let sigT := if isPub then s!"export declare const {nm}: {tyText};" else ""
                                      { ma0 with
                                        elabAcc := aPat
                                        valDecls := ma0.valDecls ++
                                          [{ name := nm, init := cInit, isExported := isPub, sigText := sigT, span := decl.span }] }
                                | none => { ma0 with elabAcc := aT }
                              else
                                -- Regular `const` initialized by non-call expression
                                let (aE, cInit) := elabExpr f.filePath baseScope init aT
                                let aPat :=
                                  if nameNode.kind == "Identifier" then aE
                                  else aE.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                    "Top-level `const` must bind a simple identifier." nameNode.span
                                let tyText := (decl.typeMeta.map (·.typeText)).getD "unknown"
                                let sigT := if isPub then s!"export declare const {nm}: {tyText};" else ""
                                { ma0 with
                                  elabAcc := aPat
                                  valDecls := ma0.valDecls ++
                                    [{ name := nm, init := cInit, isExported := isPub, sigText := sigT, span := decl.span }] }
                          | _ =>
                              ma0.withDiag aT f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                "`const` declaration must have a single initializer." decl.span
                      | [] => ma0
                  ) ma
        | other =>
            ma.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
              s!"Top-level syntax `{other}` is not in the Mini-TS whitelist." st.span
      ) { elabAcc := accSealExp }

    let coreMod : CoreModule :=
      { filePath := f.filePath
        sigFilePath := f.sigFilePath
        isTargetFile := f.isTargetFile
        imports := coreImps
        typeDecls := finalMod.typeDecls
        fnDecls := finalMod.fnDecls
        valDecls := finalMod.valDecls
        sealedDecls := finalMod.sealeds
        intRangeDecls := finalMod.ranges
        externalDecls := finalMod.externals
        lawDecls := finalMod.laws
        waivers := f.waivers }
    (finalMod.elabAcc.diags, some coreMod)

end SoundTs.Kernel
