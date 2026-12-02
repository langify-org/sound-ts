import SoundTs.Kernel.MiniTsSpec
import SoundTs.Kernel.RawAst
import SoundTs.Kernel.CoreAst

/-!
# SoundTs.Kernel.Elaborate

Closed-world whitelist elaborator (`RawTsFile → CoreModule`) implemented entirely in Lean 4.

Key security properties by construction (ZERO blacklists!):
1. **Fail-closed syntax & type whitelist**: any `RawTsNode` whose `kind` is not explicitly
   accepted (`any`, `as`, `throw`, loops, `class`, `enum`, `async`, `new`, `try/finally`,
   mutable properties, mutable arrays, method syntax, future TS syntax) is rejected.
2. **Scoped identifier whitelist**: only locally bound variables, explicit imports, and
   `MiniTsSpec.allowedAmbientValues`/`allowedAmbientTypes` are accepted — automatically
   blocking `Object.is`, `Array.isArray`, `JSON.parse`, `Math.random`, `eval`, `fetch`,
   `globalThis`, `runEffect`, etc., without maintaining any global blacklist.
3. **Public-scope elaboration for `Sealed` predicates and `law`**: non-exported same-module
   references are rejected automatically because they are absent from the public scope.
4. **Syntactic call-site-only `seal` capability**: `Sealed.withSeal` and `Sealed.opaque`
   sealers are omitted from the expression value scope and accepted ONLY in direct call
   position `seal(arg)` / `sealer.seal(arg)` — eliminating ad-hoc escape analysis.
5. **Regular `.ts` files**: NOT elaborated as Mini-TS, only checked for the single boundary
   rule forbidding `IntRange.seal(...)` outside `*.sound.ts`.
-/

namespace SoundTs.Kernel

/-! ### Helper Predicates on `RawTsNode` -/

private def isModifierOrPunct (k : String) : Bool :=
  k == "ExportKeyword" || k == "DefaultKeyword" || k == "ReadonlyKeyword" ||
  k == "DeclareKeyword" || k == "AsyncKeyword" || k == "AsteriskToken" ||
  k == "QuestionToken" || k == "ColonToken" || k == "EqualsGreaterThanToken" ||
  k == "EndOfFileToken" || k == "EmptyStatement" || k == "SemicolonToken"

private def isTypeNodeKind (k : String) : Bool :=
  k == "BooleanKeyword" || k == "StringKeyword" || k == "NumberKeyword" ||
  k == "BigIntKeyword" || k == "UndefinedKeyword" || k == "VoidKeyword" ||
  k == "NeverKeyword" || k == "UnknownKeyword" || k == "NullKeyword" ||
  k == "AnyKeyword" || k == "ObjectKeyword" || k == "SymbolKeyword" ||
  k == "LiteralType" || k == "UnionType" || k == "IntersectionType" ||
  k == "ParenthesizedType" || k == "TypeOperator" || k == "ArrayType" ||
  k == "TupleType" || k == "TypeLiteral" || k == "FunctionType" ||
  k == "TypeQuery" || k == "TypeReference" || k == "TypePredicate" ||
  k == "IndexedAccessType" || k == "MappedType" || k == "ConditionalType"

private def childOfKind? (n : RawTsNode) (k : String) : Option RawTsNode :=
  n.children.find? (fun c => c.kind == k)

private def childrenOfKind (n : RawTsNode) (k : String) : List RawTsNode :=
  n.children.filter (fun c => c.kind == k)

private def stripQuotes (s : String) : String :=
  if s.length >= 2 && ((s.startsWith "\"" && s.endsWith "\"") || (s.startsWith "'" && s.endsWith "'")) then
    ((s.drop 1).dropEnd 1).toString
  else
    s

private def parseSafeIntText (raw : String) : Option Int :=
  let cleaned := raw.replace "_" ""
  match cleaned.toInt? with
  | some n => some n
  | none   => none

private partial def parseIntLiteralNode : RawTsNode → Option Int
  | n =>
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

/-- Split `CallExpression` children into `(callee, typeArgs, valueArgs)`.
    In TypeScript's `ts.forEachChild`, `CallExpression` emits `[callee, typeArgs..., args...]`. -/
private def splitCallChildren (n : RawTsNode) : Option (RawTsNode × List RawTsNode × List RawTsNode) :=
  match n.children with
  | [] => none
  | callee :: rest =>
      let typeArgs := rest.filter (fun c => isTypeNodeKind c.kind)
      let valArgs := rest.filter (fun c => !isTypeNodeKind c.kind)
      some (callee, typeArgs, valArgs)

/-! ### Scopes & Accumulator State -/

private structure ElabScope where
  valScope      : List String -- allowed value identifiers (locals + module vals + imports + builtins)
  tyScope       : List String -- allowed type identifiers (typeParams + module types + imports + ambient)
  pubValScope   : List String -- public-only value scope (for Sealed predicates & law)
  pubTyScope    : List String -- public-only type scope (for Sealed predicates & law)
  withSealFns   : List String -- private `seal` functions from `Sealed.withSeal` (call-site ONLY!)
  opaqueSealers : List String -- private sealer objects from `Sealed.opaque` (`sealer.seal(...)` ONLY!)
  topFnNames    : List String -- top-level function names in this module (for recursion DAG)
  inEffectGen   : Bool := false
  currentFn     : String := "<top>"
  fnIntervalEnv : List IntervalVarIR := []
  localLets     : List (String × RawTsNode) := []

private structure ElabAcc where
  diags          : List DiagnosticIR := []
  intRangeChecks : List CoreIntRangeCheck := []
  callEdges      : List CoreCallEdge := []

private def ElabAcc.addDiag (acc : ElabAcc) (filePath code message : String) (sp : SpanIR) : ElabAcc :=
  { acc with diags := acc.diags ++ [{ filePath, code, message, span := sp }] }

private def ElabAcc.addIntervalCheck (acc : ElabAcc) (chk : CoreIntRangeCheck) : ElabAcc :=
  { acc with intRangeChecks := acc.intRangeChecks ++ [chk] }

private def ElabAcc.addCallEdge (acc : ElabAcc) (edge : CoreCallEdge) : ElabAcc :=
  { acc with callEdges := acc.callEdges ++ [edge] }

/-! ### Interval Expression Extraction (Directly from `RawTsNode` in Lean!) -/

private partial def extractRawIntervalExpr (n : RawTsNode) : IntervalExprIR :=
  if n.kind == "ParenthesizedExpression" then
    match n.children.head? with
    | some inner => extractRawIntervalExpr inner
    | none       => .unsupported "empty parens"
  else if let some lit := parseIntLiteralNode n then
    .intLit lit
  else if n.kind == "Identifier" then
    .var n.text
  else if n.kind == "PrefixUnaryExpression" && n.op == "MinusToken" then
    match n.children.head? with
    | some arg => .neg (extractRawIntervalExpr arg)
    | none     => .unsupported "missing unary arg"
  else if n.kind == "BinaryExpression" then
    let exprs := n.children.filter (fun c => !c.kind.endsWith "Token")
    match exprs with
    | [lhs, rhs] =>
        if n.op == "PlusToken" then .add (extractRawIntervalExpr lhs) (extractRawIntervalExpr rhs)
        else if n.op == "MinusToken" then .sub (extractRawIntervalExpr lhs) (extractRawIntervalExpr rhs)
        else if n.op == "AsteriskToken" then .mul (extractRawIntervalExpr lhs) (extractRawIntervalExpr rhs)
        else .unsupported s!"operator {n.op}"
    | _ => .unsupported "malformed binary expression"
  else if n.kind == "CallExpression" then
    match splitCallChildren n with
    | some (callee, _, [arg0]) =>
        if callee.kind == "PropertyAccessExpression" then
          match callee.children with
          | [obj, prop] =>
              if prop.text == "seal" then
                match obj.typeMeta.bind (·.brandBounds) with
                | some (lo, hi) => .seal lo hi (extractRawIntervalExpr arg0)
                | none          => .unsupported "call to non-IntRange .seal"
              else .unsupported s!"call .{prop.text}"
          | _ => .unsupported "malformed property access"
        else .unsupported "call expression"
    | _ => .unsupported "call expression"
  else
    .unsupported n.kind

private def wrapLocalLets (lets : List (String × RawTsNode)) (body : IntervalExprIR) : IntervalExprIR :=
  lets.foldr (fun (name, init) acc => .letE name (extractRawIntervalExpr init) acc) body

/-! ### Whitelist Type Elaboration (`elabType`) -/

private partial def elabType (filePath : String) (tyScope valScope : List String)
    (n : RawTsNode) (acc : ElabAcc) : ElabAcc :=
  match n.kind with
  | "BooleanKeyword" | "StringKeyword" | "NumberKeyword" | "BigIntKeyword"
  | "UndefinedKeyword" | "VoidKeyword" | "NeverKeyword" | "UnknownKeyword" | "NullKeyword" =>
      acc
  | "LiteralType" =>
      -- Only literal values inside LiteralType
      match n.children.head? with
      | some c =>
          if c.kind == "StringLiteral" || c.kind == "NumericLiteral" ||
             c.kind == "TrueKeyword" || c.kind == "FalseKeyword" ||
             c.kind == "NullKeyword" ||
             (c.kind == "PrefixUnaryExpression" && c.op == "MinusToken") then
            acc
          else
            acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
              s!"Unsupported literal type `{n.text}` in Mini-TS." n.span
      | none => acc
  | "UnionType" | "IntersectionType" | "ParenthesizedType" =>
      n.children.foldl (fun a c => elabType filePath tyScope valScope c a) acc
  | "TypeOperator" =>
      if n.hasFlag "readonly" then
        match n.children.head? with
        | some inner =>
            if inner.kind == "ArrayType" then
              match inner.children.head? with
              | some elem => elabType filePath tyScope valScope elem acc
              | none      => acc
            else if inner.kind == "TupleType" then
              inner.children.foldl (fun a c =>
                if c.kind == "RestType" then
                  match c.children.head? with
                  | some rc => elabType filePath tyScope valScope rc a
                  | none    => a
                else if c.kind == "NamedTupleMember" then
                  let tnodes := c.children.filter (fun x => isTypeNodeKind x.kind)
                  tnodes.foldl (fun a2 t => elabType filePath tyScope valScope t a2) a
                else
                  elabType filePath tyScope valScope c a) acc
            else
              acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
                s!"Unsupported `readonly` type operator target `{inner.kind}` in Mini-TS." n.span
        | none => acc
      else
        acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
          s!"Unsupported type operator `{n.text}` in Mini-TS (only `readonly T[]` and `readonly [...]` are allowed)." n.span
  | "ArrayType" =>
      acc.addDiag filePath "SOUNDTS_NON_READONLY_ARRAY"
        s!"Mutable array type `{n.text}` is forbidden in Mini-TS; use `readonly T[]`." n.span
  | "TupleType" =>
      acc.addDiag filePath "SOUNDTS_NON_READONLY_ARRAY"
        s!"Mutable tuple type `{n.text}` is forbidden in Mini-TS; use `readonly [...]`." n.span
  | "TypeLiteral" =>
      n.children.foldl (fun a member =>
        if member.kind == "PropertySignature" then
          let a1 :=
            if member.hasFlag "readonly" then a
            else a.addDiag filePath "SOUNDTS_NON_READONLY_PROP"
              s!"Object property `{member.text}` in `*.sound.ts` must be `readonly`." member.span
          let tnodes := member.children.filter (fun c => isTypeNodeKind c.kind)
          tnodes.foldl (fun a2 t => elabType filePath tyScope valScope t a2) a1
        else
          a.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
            s!"Unsupported object type member `{member.kind}` (`{member.text}`) in Mini-TS; only `readonly` property signatures are allowed." member.span
      ) acc
  | "FunctionType" =>
      let tparams := (childrenOfKind n "TypeParameter").filterMap (fun tp => (childOfKind? tp "Identifier").map (·.text))
      let tyScope' := tparams ++ tyScope
      let params := childrenOfKind n "Parameter"
      let acc1 := params.foldl (fun a p =>
        let tnodes := p.children.filter (fun c => isTypeNodeKind c.kind)
        tnodes.foldl (fun a2 t => elabType filePath tyScope' valScope t a2) a) acc
      let retTypes := n.children.filter (fun c => isTypeNodeKind c.kind)
      retTypes.foldl (fun a t => elabType filePath tyScope' valScope t a) acc1
  | "TypeQuery" =>
      -- `typeof X`: `X` must be in allowed value scope (or an opaque sealer declared in module)
      let name := match n.children.head? with | some c => c.text | none => ""
      if valScope.any (· == name) then acc
      else acc.addDiag filePath "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT"
        s!"`typeof {name}` references unavailable or non-exported symbol `{name}`." n.span
  | "TypeReference" =>
      match n.children with
      | [] => acc
      | nameNode :: typeArgs =>
          let rootName :=
            if nameNode.kind == "QualifiedName" then
              match nameNode.children.head? with | some l => l.text | none => nameNode.text
            else nameNode.text
          let acc1 :=
            if tyScope.any (· == rootName) || allowedAmbientTypes.any (· == rootName) then acc
            else acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE_REF"
              s!"Type `{rootName}` is not in the Mini-TS allowed type scope (use immutable types and export referenced local types)." nameNode.span
          typeArgs.foldl (fun a ta => elabType filePath tyScope valScope ta a) acc1
  | other =>
      acc.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
        s!"Type syntax `{other}` (`{n.text}`) is not in the Mini-TS whitelist." n.span

/-! ### Whitelist Expression & Statement Elaboration (`elabExpr` / `elabStmt`) -/

private def extractParamName (p : RawTsNode) : Option String :=
  match p.children.find? (fun c => c.kind == "Identifier") with
  | some id => some id.text
  | none    => none

private def elabParamList (filePath : String) (tyScope valScope : List String)
    (params : List RawTsNode) (acc : ElabAcc) : ElabAcc × List String × List IntervalVarIR :=
  params.foldl (fun (a, names, ivs) p =>
    let a1 :=
      let tnodes := p.children.filter (fun c => isTypeNodeKind c.kind)
      tnodes.foldl (fun a' t => elabType filePath tyScope valScope t a') a
    match extractParamName p with
    | some nm =>
        let ivs' := match p.typeMeta.bind (·.rangeBounds) with
          | some (lo, hi) => ivs ++ [{ name := nm, lo, hi }]
          | none          => ivs
        (a1, nm :: names, ivs')
    | none =>
        (a1.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          s!"Unsupported parameter pattern `{p.text}` in Mini-TS; use simple identifiers." p.span,
         names, ivs)
  ) (acc, [], [])

mutual
  private partial def elabExpr (filePath : String) (sc : ElabScope)
      (n : RawTsNode) (acc : ElabAcc) : ElabAcc :=
    match n.kind with
    | "NumericLiteral" | "StringLiteral" | "NoSubstitutionTemplateLiteral"
    | "TrueKeyword" | "FalseKeyword" | "NullKeyword" =>
        acc
    | "TemplateExpression" =>
        n.children.foldl (fun a c =>
          if c.kind == "TemplateSpan" then
            match c.children.head? with
            | some e => elabExpr filePath sc e a
            | none   => a
          else a) acc
    | "Identifier" =>
        if sc.withSealFns.any (· == n.text) || sc.opaqueSealers.any (· == n.text) then
          acc.addDiag filePath "SOUNDTS_SEAL_CAPABILITY_VIOLATION"
            s!"Private sealer `{n.text}` can only appear in a direct call (`{n.text}(...)` / `{n.text}.seal(...)`), never as a value." n.span
        else if sc.valScope.any (· == n.text) || allowedAmbientValues.any (· == n.text) then
          acc
        else
          acc.addDiag filePath "SOUNDTS_UNBOUND_OR_FORBIDDEN_IDENT"
            s!"Identifier `{n.text}` is not in the Mini-TS allowed value scope." n.span
    | "ParenthesizedExpression" =>
        match n.children.head? with
        | some inner => elabExpr filePath sc inner acc
        | none       => acc
    | "PrefixUnaryExpression" =>
        if allowedUnaryOps.any (fun p => p.1 == n.op) then
          match n.children.head? with
          | some arg => elabExpr filePath sc arg acc
          | none     => acc
        else
          acc.addDiag filePath "SOUNDTS_UNSUPPORTED_OPERATOR"
            s!"Unary operator `{n.op}` (`{n.text}`) is not in the Mini-TS whitelist." n.span
    | "BinaryExpression" =>
        if allowedBinaryOps.any (fun p => p.1 == n.op) then
          let exprs := n.children.filter (fun c => !c.kind.endsWith "Token")
          exprs.foldl (fun a c => elabExpr filePath sc c a) acc
        else
          acc.addDiag filePath "SOUNDTS_UNSUPPORTED_OPERATOR"
            s!"Binary operator `{n.op}` (`{n.text}`) is not in the Mini-TS whitelist." n.span
    | "ConditionalExpression" =>
        let exprs := n.children.filter (fun c => c.kind != "QuestionToken" && c.kind != "ColonToken")
        exprs.foldl (fun a c => elabExpr filePath sc c a) acc
    | "ArrayLiteralExpression" =>
        n.children.foldl (fun a c => elabExpr filePath sc c a) acc
    | "ObjectLiteralExpression" =>
        n.children.foldl (fun a prop =>
          if prop.kind == "PropertyAssignment" then
            match prop.children with
            | [keyNode, valNode] =>
                let a1 :=
                  if keyNode.kind == "Identifier" || keyNode.kind == "StringLiteral" || keyNode.kind == "NumericLiteral" then a
                  else a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    s!"Computed property key `{keyNode.text}` is not in the Mini-TS whitelist." keyNode.span
                elabExpr filePath sc valNode a1
            | _ => a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    s!"Malformed object property `{prop.text}`." prop.span
          else if prop.kind == "ShorthandPropertyAssignment" then
            match prop.children.head? with
            | some id => elabExpr filePath sc id a
            | none    => a
          else
            a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
              s!"Object literal member `{prop.kind}` (`{prop.text}`) is not in the Mini-TS whitelist." prop.span
        ) acc
    | "PropertyAccessExpression" =>
        match n.children with
        | [obj, prop] =>
            let propName := prop.text
            let acc1 := elabExpr filePath sc obj acc
            let objMeta := obj.typeMeta
            -- Check array / string built-in property/method whitelist when applicable
            if obj.kind == "Identifier" && obj.text == "Effect" then
              if allowedEffectMembers.any (· == propName) then acc1
              else acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                s!"`Effect.{propName}` is not in the Mini-TS `Effect` whitelist." prop.span
            else if (objMeta.map (·.isArray)).getD false then
              if allowedBuiltinProps.any (· == propName) || allowedArrayMethods.any (· == propName) then acc1
              else acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_ARRAY_METHOD"
                s!"Array member `.{propName}` is not in the Mini-TS pure whitelist." prop.span
            else if (objMeta.map (·.isString)).getD false then
              if allowedBuiltinProps.any (· == propName) || allowedStringMethods.any (· == propName) then acc1
              else acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                s!"String member `.{propName}` is not in the Mini-TS pure whitelist." prop.span
            else
              acc1
        | _ => acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" s!"Malformed property access `{n.text}`." n.span
    | "ElementAccessExpression" =>
        match n.children with
        | [obj, idx] =>
            let isArr := (obj.typeMeta.map (·.isArray)).getD false
            let isNumIdx := (idx.typeMeta.map (·.isNumber)).getD false
            let acc1 :=
              if isArr && isNumIdx then acc
              else acc.addDiag filePath "SOUNDTS_DYNAMIC_INDEX"
                s!"Element indexing `{n.text}` is only allowed on arrays/tuples with numeric indices (`ReadonlyMap` for string keys)." n.span
            let acc2 := elabExpr filePath sc obj acc1
            elabExpr filePath sc idx acc2
        | _ => acc
    | "ArrowFunction" =>
        if n.hasFlag "async" then
          acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "`async` arrow functions are forbidden in Mini-TS; use `Effect`." n.span
        else
          let tparams := (childrenOfKind n "TypeParameter").filterMap (fun tp => (childOfKind? tp "Identifier").map (·.text))
          let tyScope' := tparams ++ sc.tyScope
          let params := childrenOfKind n "Parameter"
          let (acc1, pNames, pIvs) := elabParamList filePath tyScope' sc.valScope params acc
          let retTypes := n.children.filter (fun c => isTypeNodeKind c.kind)
          let acc2 := retTypes.foldl (fun a t => elabType filePath tyScope' sc.valScope t a) acc1
          let bodyOpt := n.children.reverse.head?
          let sc' : ElabScope :=
            { sc with
              valScope := pNames ++ sc.valScope
              tyScope := tyScope'
              fnIntervalEnv := sc.fnIntervalEnv ++ pIvs
              inEffectGen := false }
          match bodyOpt with
          | some body =>
              if body.kind == "Block" then elabBlock filePath sc' body acc2
              else elabExpr filePath sc' body acc2
          | none => acc2
    | "YieldExpression" =>
        if !sc.inEffectGen then
          acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "`yield*` is only allowed inside `Effect.gen(function* () { ... })`." n.span
        else if !n.hasFlag "asterisk" then
          acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "Plain `yield` is forbidden in `Effect.gen`; use `yield*`." n.span
        else
          match n.children.find? (fun c => c.kind != "AsteriskToken") with
          | some arg => elabExpr filePath sc arg acc
          | none     => acc
    | "CallExpression" =>
        match splitCallChildren n with
        | none => acc
        | some (callee, typeArgs, valArgs) =>
            let acc0 := typeArgs.foldl (fun a t => elabType filePath sc.tyScope sc.valScope t a) acc
            -- Case 1: Direct call to a private `Sealed.withSeal` sealer `sealFn(arg)` (ONLY allowed position!)
            if callee.kind == "Identifier" && sc.withSealFns.any (· == callee.text) then
              valArgs.foldl (fun a arg => elabExpr filePath sc arg a) acc0
            -- Case 2: Direct call to a private `Sealed.opaque` sealer `sealer.seal(arg)` (ONLY allowed position!)
            else if callee.kind == "PropertyAccessExpression" &&
                (match callee.children with
                  | [obj, prop] => obj.kind == "Identifier" && sc.opaqueSealers.any (· == obj.text) && prop.text == "seal"
                  | _ => false) then
              valArgs.foldl (fun a arg => elabExpr filePath sc arg a) acc0
            -- Case 3: `Effect.gen(function* () { ... })`
            else if callee.kind == "PropertyAccessExpression" && callee.text == "Effect.gen" then
              let accC := elabExpr filePath sc callee acc0
              match valArgs with
              | [genFn] =>
                  if genFn.kind == "FunctionExpression" && genFn.hasFlag "asterisk" && !genFn.hasFlag "async" then
                    match childOfKind? genFn "Block" with
                    | some blk =>
                        elabBlock filePath { sc with inEffectGen := true } blk accC
                    | none =>
                        accC.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                          "`Effect.gen` generator must have a block body." genFn.span
                  else
                    accC.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                      "`Effect.gen` only accepts `function* () { ... }`." genFn.span
              | _ =>
                  accC.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    "`Effect.gen` expects a single `function* () { ... }` argument." n.span
            -- Case 4: `IntRange.seal(expr)` -> record certified 53-bit interval check!
            else if callee.kind == "PropertyAccessExpression" &&
                (match callee.children with
                  | [obj, prop] => prop.text == "seal" && (obj.typeMeta.bind (·.brandBounds)).isSome
                  | _ => false) then
              let accC := elabExpr filePath sc callee acc0
              let accArgs := valArgs.foldl (fun a arg => elabExpr filePath sc arg a) accC
              match callee.children, valArgs with
              | [obj, _], [arg0] =>
                  match obj.typeMeta.bind (·.brandBounds) with
                  | some (lo, hi) =>
                      let inner := wrapLocalLets sc.localLets (extractRawIntervalExpr arg0)
                      accArgs.addIntervalCheck
                        { fnName := sc.currentFn
                          env := sc.fnIntervalEnv
                          expr := .seal lo hi inner
                          span := n.span }
                  | none => accArgs
              | _, _ => accArgs
            -- Case 5: Normal pure function / method call (record intra-module call edge for recursion DAG)
            else
              let acc1 :=
                if callee.kind == "Identifier" && sc.topFnNames.any (· == callee.text) && sc.currentFn != "<top>" then
                  acc0.addCallEdge { caller := sc.currentFn, callee := callee.text, span := n.span }
                else acc0
              let acc2 := elabExpr filePath sc callee acc1
              valArgs.foldl (fun a arg => elabExpr filePath sc arg a) acc2
    | other =>
        acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          s!"Expression syntax `{other}` (`{n.text}`) is not in the Mini-TS whitelist." n.span

  private partial def elabBlock (filePath : String) (sc : ElabScope)
      (blk : RawTsNode) (acc : ElabAcc) : ElabAcc :=
    let rec go (scCur : ElabScope) (stmts : List RawTsNode) (a : ElabAcc) : ElabAcc :=
      match stmts with
      | [] => a
      | st :: rest =>
          let (a', scNext) := elabStmt filePath scCur st a
          go scNext rest a'
    go sc blk.children acc

  private partial def elabStmt (filePath : String) (sc : ElabScope)
      (st : RawTsNode) (acc : ElabAcc) : ElabAcc × ElabScope :=
    match st.kind with
    | "EmptyStatement" => (acc, sc)
    | "Block" => (elabBlock filePath sc st acc, sc)
    | "VariableStatement" =>
        match childOfKind? st "VariableDeclarationList" with
        | none => (acc, sc)
        | some vlist =>
            if !vlist.hasFlag "const" then
              (acc.addDiag filePath "SOUNDTS_MUTABLE_BINDING"
                s!"Only `const` bindings are allowed in Mini-TS (`{st.text}`)." st.span, sc)
            else
              vlist.children.foldl (fun (a, scCur) decl =>
                if decl.kind != "VariableDeclaration" then (a, scCur)
                else
                  let nameOpt := (decl.children.head?).filter (fun c => c.kind == "Identifier")
                  let tnodes := decl.children.filter (fun c => isTypeNodeKind c.kind)
                  let initOpt := decl.children.reverse.head?.filter (fun c => !isTypeNodeKind c.kind && some c.kind != (nameOpt.map (·.kind)) || decl.children.length >= 2)
                  let initNode? :=
                    match decl.children with
                    | [_, init] => if isTypeNodeKind init.kind then none else some init
                    | [_, _, init] => some init
                    | _ => none
                  let _ := initOpt
                  let a1 := tnodes.foldl (fun a' t => elabType filePath scCur.tyScope scCur.valScope t a') a
                  match nameOpt, initNode? with
                  | some idNode, some init =>
                      let a2 := elabExpr filePath scCur init a1
                      let lets' :=
                        if (decl.typeMeta.map (·.isNumber)).getD false then
                          scCur.localLets ++ [(idNode.text, init)]
                        else scCur.localLets
                      let ivs' := match decl.typeMeta.bind (·.rangeBounds) with
                        | some (lo, hi) => scCur.fnIntervalEnv ++ [{ name := idNode.text, lo, hi }]
                        | none          => scCur.fnIntervalEnv
                      (a2, { scCur with
                             valScope := idNode.text :: scCur.valScope
                             fnIntervalEnv := ivs'
                             localLets := lets' })
                  | none, _ =>
                      (a1.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                        s!"Unsupported variable binding pattern `{decl.text}` in Mini-TS." decl.span, scCur)
                  | _, none =>
                      (a1.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                        s!"`const` declaration `{decl.text}` must have an initializer." decl.span, scCur)
              ) (acc, sc)
    | "IfStatement" =>
        match st.children with
        | [cond, thenSt] =>
            let a1 := elabExpr filePath sc cond acc
            let (a2, _) := elabStmt filePath sc thenSt a1
            (a2, sc)
        | [cond, thenSt, elseSt] =>
            let a1 := elabExpr filePath sc cond acc
            let (a2, _) := elabStmt filePath sc thenSt a1
            let (a3, _) := elabStmt filePath sc elseSt a2
            (a3, sc)
        | _ => (acc, sc)
    | "SwitchStatement" =>
        match st.children with
        | [scrut, caseBlk] =>
            let a1 := elabExpr filePath sc scrut acc
            let a2 := caseBlk.children.foldl (fun a clause =>
              if clause.kind == "CaseClause" then
                match clause.children with
                | [] => a
                | pat :: bodyStmts =>
                    let aP := elabExpr filePath sc pat a
                    bodyStmts.foldl (fun a' bs => (elabStmt filePath sc bs a').1) aP
              else if clause.kind == "DefaultClause" then
                clause.children.foldl (fun a' bs => (elabStmt filePath sc bs a').1) a
              else a) a1
            (a2, sc)
        | _ => (acc, sc)
    | "ReturnStatement" =>
        match st.children.head? with
        | some expr => (elabExpr filePath sc expr acc, sc)
        | none      => (acc, sc)
    | "ExpressionStatement" =>
        match st.children.head? with
        | some expr =>
            if sc.inEffectGen && expr.kind == "YieldExpression" then
              (elabExpr filePath sc expr acc, sc)
            else if (expr.typeMeta.map (·.isEffect)).getD false then
              (acc.addDiag filePath "SOUNDTS_UNUSED_EFFECT"
                s!"Unused `Effect` expression statement `{st.text}`; bind it with `yield*` or `return`." st.span, sc)
            else
              (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                s!"Bare expression statement `{st.text}` is forbidden in Mini-TS (pure expressions cannot have side effects)." st.span, sc)
        | none => (acc, sc)
    | other =>
        (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          s!"Statement syntax `{other}` (`{st.text}`) is not in the Mini-TS whitelist." st.span, sc)
end

/-! ### Top-Level Module Elaboration (`elaborateSoundFile`) & Regular `.ts` Boundary Check -/

/-- For regular `.ts` files (outside `*.sound.ts`), enforce ONLY the single boundary rule:
    `IntRange.seal(...)` must NEVER be called outside `*.sound.ts` (use `.trySeal(...)`). -/
private partial def scanOuterTsIntRangeSeal (filePath : String) (n : RawTsNode) (acc : List DiagnosticIR) :
    List DiagnosticIR :=
  let here :=
    if n.kind == "CallExpression" then
      match splitCallChildren n with
      | some (callee, _, _) =>
          if callee.kind == "PropertyAccessExpression" then
            match callee.children with
            | [obj, prop] =>
                if prop.text == "seal" && (obj.typeMeta.bind (·.brandBounds)).isSome then
                  [{ filePath
                     code := "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND"
                     message := s!"`{callee.text}` (`IntRange.seal`) is forbidden outside `*.sound.ts`; use `.trySeal(...)` in regular `.ts` files."
                     span := n.span }]
                else []
            | _ => []
          else []
      | none => []
    else []
  n.children.foldl (fun a c => scanOuterTsIntRangeSeal filePath c a) (acc ++ here)

/-- Extract imported `(valNames, tyNames)` and validate `sound-ts` import whitelist. -/
private def elabImportStmt (filePath : String) (st : RawTsNode) (acc : ElabAcc) :
    ElabAcc × Option CoreImport × List String × List String :=
  match childOfKind? st "ImportClause", childOfKind? st "StringLiteral" with
  | some clause, some modSpec =>
      let spec := stripQuotes modSpec.text
      let isTypeOnly := clause.hasFlag "typeOnly"
      let clauseRaw := clause.text
      let clauseText :=
        if isTypeOnly && clauseRaw.startsWith "type " then (clauseRaw.drop 5).toString
        else clauseRaw
      let isSoundTsPkg := spec == "sound-ts" || spec.endsWith "/runtime.ts"
      let specs :=
        match childOfKind? clause "NamedImports" with
        | some ni => childrenOfKind ni "ImportSpecifier"
        | none    => []
      let (acc1, vals, tys) :=
        specs.foldl (fun (a, vs, ts) sp =>
          let isSpType := isTypeOnly || sp.hasFlag "typeOnly"
          let ids := childrenOfKind sp "Identifier"
          let (origName, localName) :=
            match ids with
            | [only] => (only.text, only.text)
            | [orig, loc] => (orig.text, loc.text)
            | _ => (sp.text, sp.text)
          let a' :=
            if isSoundTsPkg then
              if isSpType then
                if allowedSoundTsTypeImports.any (· == origName) then a
                else a.addDiag filePath "SOUNDTS_FORBIDDEN_IMPORT"
                  s!"Type `{origName}` from `sound-ts` is not allowed in `*.sound.ts`." sp.span
              else
                if allowedSoundTsValueImports.any (· == origName) then a
                else a.addDiag filePath "SOUNDTS_FORBIDDEN_IMPORT"
                  s!"Value `{origName}` from `sound-ts` is forbidden in `*.sound.ts` (e.g. `runEffect` is allowed only in outer `.ts` files)." sp.span
            else a
          if isSpType then (a', vs, localName :: ts)
          else (a', localName :: vs, localName :: ts)
        ) (acc, [], [])
      let imp : CoreImport :=
        { specifier := spec
          resolvedFile := st.resolvedImport
          isTypeOnly := isTypeOnly
          clauseText := clauseText
          span := st.span }
      (acc1, some imp, vals, tys)
  | _, _ =>
      (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
        s!"Unsupported import form `{st.text}` in Mini-TS; use named imports." st.span,
       none, [], [])

/-- Build `export declare function ...;` text from a `FunctionDeclaration` node. -/
private def buildFnSigText (fn : RawTsNode) : String :=
  match childOfKind? fn "Block" with
  | some blk =>
      let full := fn.text
      let bodyText := blk.text
      let header :=
        if full.endsWith bodyText then ((full.dropEnd bodyText.length).toString).trimAscii.toString
        else full
      let decl :=
        if header.startsWith "export function " then
          "export declare function " ++ (header.drop 16).toString
        else header
      decl ++ ";"
  | none => fn.text

/-- Pre-scan top-level statements to collect module value/type names, export lists,
    and private `Sealed` sealer names before elaborating bodies. -/
private structure PreScan where
  allVals       : List String := []
  allTys        : List String := []
  pubVals       : List String := []
  pubTys        : List String := []
  topFnNames    : List String := []
  withSealFns   : List String := []
  opaqueSealers : List String := []
  opaqueInfo    : List (String × String × String) := [] -- (sealId, brandName, innerTypeText)
  reExports     : List String := []

private def preScanModule (stmts : List RawTsNode) : PreScan :=
  -- First pass: gather `export { a, b }` re-export names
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
              pubVals := if pub then nm :: ps.pubVals else ps.pubVals
              topFnNames := nm :: ps.topFnNames }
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
                    let initOpt := rest.reverse.head?.filter (fun c => !isTypeNodeKind c.kind)
                    if nameNode.kind == "ObjectBindingPattern" then
                      -- Check for `const { brand: X, seal: Y } = Sealed.withSeal(...)`
                      let isWithSeal :=
                        match initOpt with
                        | some init =>
                            init.kind == "CallExpression" &&
                            (match splitCallChildren init with
                              | some (callee, _, _) => callee.text == "Sealed.withSeal"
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
                          -- Private sealer: NOT added to `allVals` (only allowed in call-site!)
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
                              | some (callee, _, _) =>
                                  callee.kind == "CallExpression" &&
                                  (match splitCallChildren callee with
                                    | some (innerCallee, _, _) => innerCallee.text == "Sealed.opaque"
                                    | none => false)
                              | none => false)
                        | none => false
                      if isOpaque then
                        let (brandNm, innerTyTxt) :=
                          match initOpt with
                          | some init =>
                              match splitCallChildren init with
                              | some (callee, _, vArgs) =>
                                  let b := match vArgs.head? with | some a => stripQuotes a.text | none => nm
                                  let it := match splitCallChildren callee with
                                    | some (_, tArgs, _) => match tArgs.head? with | some t => t.text | none => "unknown"
                                    | none => "unknown"
                                  (b, it)
                              | none => (nm, "unknown")
                          | none => (nm, "unknown")
                        -- Opaque sealer: NOT added to `allVals`, only `opaqueSealers` (and typeof queries)!
                        { ps2 with
                          opaqueSealers := nm :: ps2.opaqueSealers
                          opaqueInfo := (nm, brandNm, innerTyTxt) :: ps2.opaqueInfo }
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

/-- Elaborate a single `RawTsFile`:
    - Regular `.ts`: boundary scan only (`IntRange.seal` forbidden).
    - `*.sound.ts`: full closed-world whitelist elaboration into `CoreModule`. -/
def elaborateFile (f : RawTsFile) : List DiagnosticIR × Option CoreModule :=
  if !f.isSoundFile then
    (scanOuterTsIntRangeSeal f.filePath f.root [], none)
  else
    let stmts := f.root.children.filter (fun c => !isModifierOrPunct c.kind)
    let ps := preScanModule stmts
    -- Pass 1: Elaborate all imports first to build full & public scopes
    let (accImp, coreImps, impVals, impTys) :=
      stmts.foldl (fun (a, imps, vs, ts) st =>
        if st.kind == "ImportDeclaration" then
          let (a', impOpt, vs', ts') := elabImportStmt f.filePath st a
          let imps' := match impOpt with | some i => imps ++ [i] | none => imps
          (a', imps', vs' ++ vs, ts' ++ ts)
        else (a, imps, vs, ts)
      ) ({}, [], [], [])

    -- Check whether any private sealer (`withSeal` or `opaque`) was exported via `export { ... }`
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
        topFnNames := ps.topFnNames }

    -- Public scope used for `Sealed` predicates and `law` (automatically rejects non-exported local refs!)
    let pubScope : ElabScope :=
      { baseScope with
        valScope := baseScope.pubValScope
        tyScope := baseScope.pubTyScope }

    -- Pass 2: Elaborate every top-level statement in whitelist order
    let (accFinal, sealeds, ranges, externals, laws, exports) :=
      stmts.foldl (fun (a, slds, rngs, exts, lws, exps) st =>
        let isExp := st.hasFlag "export"
        match st.kind with
        | "ImportDeclaration" => (a, slds, rngs, exts, lws, exps)
        | "ExportDeclaration" =>
            -- Only named re-exports `export { X }` allowed
            match childOfKind? st "NamedExports" with
            | some _ => (a, slds, rngs, exts, lws, exps)
            | none   =>
                (a.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                  s!"Unsupported export declaration `{st.text}` in Mini-TS." st.span,
                 slds, rngs, exts, lws, exps)
        | "TypeAliasDeclaration" =>
            let tparams := (childrenOfKind st "TypeParameter").filterMap (fun tp => (childOfKind? tp "Identifier").map (·.text))
            let tyScope' := tparams ++ baseScope.tyScope
            -- Allow `typeof opaqueSealer` inside `export type Saved = Infer<typeof savedSealer>`
            let valScopeWithOpaque := ps.opaqueSealers ++ baseScope.valScope
            let rhsTypes := st.children.filter (fun c => isTypeNodeKind c.kind)
            let a1 := rhsTypes.foldl (fun a' t => elabType f.filePath tyScope' valScopeWithOpaque t a') a
            let nm := (childOfKind? st "Identifier").map (·.text) |>.getD ""
            -- If RHS is `Infer<typeof opaqueSealer>`, project it cleanly to `SealedValue<"Name", InnerTy>`
            -- in `*.sig.ts` so the private sealer identifier never leaks into `*.sig.ts`!
            let projectedSig : String :=
              match rhsTypes.head? with
              | some rhs =>
                  if rhs.kind == "TypeReference" then
                    match rhs.children with
                    | [refId, arg0] =>
                        if refId.text == "Infer" && arg0.kind == "TypeQuery" then
                          let qName := match arg0.children.head? with | some c => c.text | none => ""
                          match ps.opaqueInfo.find? (fun p => p.1 == qName) with
                          | some (_, brandNm, innerTy) =>
                              s!"export type {nm} = SealedValue<\"{brandNm}\", {innerTy}>;"
                          | none => st.text
                        else st.text
                    | _ => st.text
                  else st.text
              | none => st.text
            let exps' := if isExp then exps ++ [{ name := nm, sigText := projectedSig, span := st.span }] else exps
            (a1, slds, rngs, exts, lws, exps')
        | "InterfaceDeclaration" =>
            let tparams := (childrenOfKind st "TypeParameter").filterMap (fun tp => (childOfKind? tp "Identifier").map (·.text))
            let tyScope' := tparams ++ baseScope.tyScope
            let members := st.children.filter (fun c =>
              c.kind != "Identifier" && c.kind != "TypeParameter" && !isModifierOrPunct c.kind)
            let a1 := members.foldl (fun a' m =>
              if m.kind == "PropertySignature" then
                let a2 :=
                  if m.hasFlag "readonly" then a'
                  else a'.addDiag f.filePath "SOUNDTS_NON_READONLY_PROP"
                    s!"Interface property `{m.text}` in `*.sound.ts` must be `readonly`." m.span
                let tnodes := m.children.filter (fun c => isTypeNodeKind c.kind)
                tnodes.foldl (fun a3 t => elabType f.filePath tyScope' baseScope.valScope t a3) a2
              else
                a'.addDiag f.filePath "SOUNDTS_UNSUPPORTED_TYPE"
                  s!"Unsupported interface member `{m.kind}` (`{m.text}`) in Mini-TS." m.span) a
            let nm := (childOfKind? st "Identifier").map (·.text) |>.getD ""
            let exps' := if isExp then exps ++ [{ name := nm, sigText := st.text, span := st.span }] else exps
            (a1, slds, rngs, exts, lws, exps')
        | "FunctionDeclaration" =>
            let nm := (childOfKind? st "Identifier").map (·.text) |>.getD "<anon>"
            if st.hasFlag "async" then
              (a.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                s!"`async function {nm}` is forbidden in Mini-TS; return `Effect`." st.span,
               slds, rngs, exts, lws, exps)
            else if st.hasFlag "asterisk" then
              (a.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                s!"Top-level generator `function* {nm}` is forbidden in Mini-TS; use `Effect.gen`." st.span,
               slds, rngs, exts, lws, exps)
            else
              match childOfKind? st "Block" with
              | none =>
                  (a.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    s!"Function overload `{nm}` is forbidden in Mini-TS." st.span,
                   slds, rngs, exts, lws, exps)
              | some blk =>
                  let tparams := (childrenOfKind st "TypeParameter").filterMap (fun tp => (childOfKind? tp "Identifier").map (·.text))
                  let tyScope' := tparams ++ baseScope.tyScope
                  let params := childrenOfKind st "Parameter"
                  let (a1, pNames, pIvs) := elabParamList f.filePath tyScope' baseScope.valScope params a
                  let retTypes := st.children.filter (fun c => isTypeNodeKind c.kind)
                  let a2 := retTypes.foldl (fun a' t => elabType f.filePath tyScope' baseScope.valScope t a') a1
                  let fnScope : ElabScope :=
                    { baseScope with
                      valScope := pNames ++ baseScope.valScope
                      tyScope := tyScope'
                      currentFn := nm
                      fnIntervalEnv := pIvs }
                  let a3 := elabBlock f.filePath fnScope blk a2
                  let exps' :=
                    if isExp then exps ++ [{ name := nm, sigText := buildFnSigText st, span := st.span }]
                    else exps
                  (a3, slds, rngs, exts, lws, exps')
        | "VariableStatement" =>
            match childOfKind? st "VariableDeclarationList" with
            | none => (a, slds, rngs, exts, lws, exps)
            | some vlist =>
                if !vlist.hasFlag "const" then
                  (a.addDiag f.filePath "SOUNDTS_MUTABLE_BINDING"
                    s!"Top-level variable `{st.text}` must use `const`." st.span,
                   slds, rngs, exts, lws, exps)
                else
                  vlist.children.foldl (fun (a0, slds0, rngs0, exts0, lws0, exps0) decl =>
                    if decl.kind != "VariableDeclaration" then (a0, slds0, rngs0, exts0, lws0, exps0)
                    else
                      match decl.children with
                      | nameNode :: rest =>
                          let tnodes := rest.filter (fun c => isTypeNodeKind c.kind)
                          let aT := tnodes.foldl (fun a' t => elabType f.filePath baseScope.tyScope baseScope.valScope t a') a0
                          let initOpt := rest.reverse.head?.filter (fun c => !isTypeNodeKind c.kind)
                          match initOpt with
                          | none =>
                              (aT.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                s!"`const` declaration `{decl.text}` must have an initializer." decl.span,
                               slds0, rngs0, exts0, lws0, exps0)
                          | some init =>
                              -- Recognize SoundTS core factories purely in Lean!
                              if init.kind == "CallExpression" then
                                match splitCallChildren init with
                                | some (callee, tArgs, vArgs) =>
                                    -- A. `Sealed(name, pred)`
                                    if callee.text == "Sealed" && nameNode.kind == "Identifier" then
                                      match vArgs with
                                      | [nameArg, predArg] =>
                                          let bName := stripQuotes nameArg.text
                                          let aP := elabExpr f.filePath pubScope predArg aT
                                          let sigT := if isExp then st.text else ""
                                          (aP,
                                           slds0 ++ [{ kind := .tryOnly, name := bName, brandId := nameNode.text, sealId := "", sigText := sigT, span := decl.span }],
                                           rngs0, exts0, lws0, exps0)
                                      | _ =>
                                          (aT.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`Sealed(name, predicate)` requires 2 arguments." init.span,
                                           slds0, rngs0, exts0, lws0, exps0)
                                    -- B. `Sealed.withSeal(name, pred)`
                                    else if callee.text == "Sealed.withSeal" && nameNode.kind == "ObjectBindingPattern" then
                                      match vArgs with
                                      | [nameArg, predArg] =>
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
                                            if isExp then
                                              aT.addDiag f.filePath "SOUNDTS_SEAL_EXPORTED"
                                                s!"Do not `export` destructuring of `Sealed.withSeal`; export only `brand` (`export \{ {brandId} }`)." decl.span
                                            else aT
                                          let aP := elabExpr f.filePath pubScope predArg aE
                                          let sigT := s!"export const {brandId} = Sealed(\"{bName}\", {predArg.text});"
                                          (aP,
                                           slds0 ++ [{ kind := .withSeal, name := bName, brandId, sealId, sigText := sigT, span := decl.span }],
                                           rngs0, exts0, lws0, exps0)
                                      | _ =>
                                          (aT.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`Sealed.withSeal(name, predicate)` requires 2 arguments." init.span,
                                           slds0, rngs0, exts0, lws0, exps0)
                                    -- C. `Sealed.opaque<T>()(name)`
                                    else if callee.kind == "CallExpression" && nameNode.kind == "Identifier" &&
                                        (match splitCallChildren callee with
                                          | some (ic, _, _) => ic.text == "Sealed.opaque"
                                          | none => false) then
                                      let innerTArgs := match splitCallChildren callee with | some (_, ta, _) => ta | none => []
                                      let aTA := innerTArgs.foldl (fun a' t => elabType f.filePath baseScope.tyScope baseScope.valScope t a') aT
                                      let aE :=
                                        if isExp then
                                          aTA.addDiag f.filePath "SOUNDTS_SEAL_EXPORTED"
                                            s!"Opaque sealer `{nameNode.text}` must NOT be exported; export only its `Infer<typeof {nameNode.text}>` type." decl.span
                                        else aTA
                                      let bName := match vArgs.head? with | some na => stripQuotes na.text | none => nameNode.text
                                      (aE,
                                       slds0 ++ [{ kind := .opaque, name := bName, brandId := "", sealId := nameNode.text, sigText := "", span := decl.span }],
                                       rngs0, exts0, lws0, exps0)
                                    -- D. `IntRange(name, min, max)`
                                    else if callee.text == "IntRange" && nameNode.kind == "Identifier" then
                                      match vArgs with
                                      | [nameArg, loArg, hiArg] =>
                                          let rName := stripQuotes nameArg.text
                                          match parseIntLiteralNode loArg, parseIntLiteralNode hiArg with
                                          | some lo, some hi =>
                                              let sigT := if isExp then st.text else ""
                                              (aT, slds0,
                                               rngs0 ++ [{ name := rName, lo, hi, sigText := sigT, span := decl.span }],
                                               exts0, lws0, exps0)
                                          | _, _ =>
                                              (aT.addDiag f.filePath "SOUNDTS_INVALID_INTRANGE"
                                                s!"`IntRange(\"{rName}\", ...)` bounds must be integer literals." init.span,
                                               slds0, rngs0, exts0, lws0, exps0)
                                      | _ =>
                                          (aT.addDiag f.filePath "SOUNDTS_INVALID_INTRANGE"
                                            "`IntRange(name, min, max)` requires 3 arguments." init.span,
                                           slds0, rngs0, exts0, lws0, exps0)
                                    -- E. `external({ name, fn, decode, onError })`
                                    else if callee.text == "external" && nameNode.kind == "Identifier" then
                                      let aExt := elabExpr f.filePath baseScope init aT
                                      let extName :=
                                        match vArgs.head? with
                                        | some cfgObj =>
                                            let props := childrenOfKind cfgObj "PropertyAssignment"
                                            match props.find? (fun p => (p.children.head?.map (·.text)) == some "name") with
                                            | some np =>
                                                match np.children with
                                                | [_, v] => stripQuotes v.text
                                                | _ => nameNode.text
                                            | none => nameNode.text
                                        | none => nameNode.text
                                      let fnTy := (decl.typeMeta.map (·.typeText)).getD "unknown"
                                      let exps' :=
                                        if isExp then
                                          exps0 ++ [{ name := nameNode.text, sigText := s!"export declare const {nameNode.text}: {fnTy};", span := decl.span }]
                                        else exps0
                                      (aExt, slds0, rngs0,
                                       exts0 ++ [{ externalName := extName, localName := nameNode.text, typeText := fnTy, isExported := isExp, span := decl.span }],
                                       lws0, exps')
                                    -- F. `law(fn)`
                                    else if callee.text == "law" && nameNode.kind == "Identifier" then
                                      match vArgs with
                                      | [lawFn] =>
                                          let aL := elabExpr f.filePath pubScope lawFn aT
                                          let params := childrenOfKind lawFn "Parameter"
                                          let isFinite := !params.isEmpty && params.all (fun p => (p.typeMeta.map (·.isFinite)).getD false)
                                          let sigT := if isExp then st.text else ""
                                          (aL, slds0, rngs0, exts0,
                                           lws0 ++ [{ name := nameNode.text, isFiniteDomain := isFinite, sigText := sigT, span := decl.span }],
                                           exps0)
                                      | _ =>
                                          (aT.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`law(fn)` requires a single function argument." init.span,
                                           slds0, rngs0, exts0, lws0, exps0)
                                    -- G. Regular `const` initialized by a pure call expression
                                    else
                                      let _ := tArgs
                                      let aE := elabExpr f.filePath baseScope init aT
                                      let exps' :=
                                        if isExp && nameNode.kind == "Identifier" then
                                          let tyText := (decl.typeMeta.map (·.typeText)).getD "unknown"
                                          exps0 ++ [{ name := nameNode.text, sigText := s!"export declare const {nameNode.text}: {tyText};", span := decl.span }]
                                        else exps0
                                      (aE, slds0, rngs0, exts0, lws0, exps')
                                | none => (aT, slds0, rngs0, exts0, lws0, exps0)
                              else
                                -- Regular `const` initialized by non-call expression
                                let aE := elabExpr f.filePath baseScope init aT
                                let exps' :=
                                  if isExp && nameNode.kind == "Identifier" then
                                    let tyText := (decl.typeMeta.map (·.typeText)).getD "unknown"
                                    exps0 ++ [{ name := nameNode.text, sigText := s!"export declare const {nameNode.text}: {tyText};", span := decl.span }]
                                  else exps0
                                (aE, slds0, rngs0, exts0, lws0, exps')
                      | [] => (a0, slds0, rngs0, exts0, lws0, exps0)
                  ) (a, slds, rngs, exts, lws, exps)
        | other =>
            (a.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
              s!"Top-level syntax `{other}` (`{st.text}`) is not in the Mini-TS whitelist." st.span,
             slds, rngs, exts, lws, exps)
      ) (accSealExp, [], [], [], [], [])

    let coreMod : CoreModule :=
      { filePath := f.filePath
        sigFilePath := f.sigFilePath
        imports := coreImps
        sealedDecls := sealeds
        intRangeDecls := ranges
        intRangeChecks := accFinal.intRangeChecks
        externalDecls := externals
        lawDecls := laws
        exportedDecls := exports
        callEdges := accFinal.callEdges
        waivers := f.waivers }
    (accFinal.diags, some coreMod)

end SoundTs.Kernel
