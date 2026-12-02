import SoundTs.Kernel.MiniTsSpec
import SoundTs.Kernel.RawAst
import SoundTs.Kernel.CoreAst

/-!
# SoundTs.Kernel.Elaborate

Closed-world whitelist elaborator (`RawTsFile → CoreModule`) implemented entirely in Lean 4.

Every accepted `*.sound.ts` construct is lowered into unified Core IR (`CoreType`,
`CoreExpr`, `CoreStmt`, `CoreModule`) with full `CoreType` and `SpanIR` metadata.
Anything not explicitly lowered is rejected fail-closed (ZERO blacklists!):
1. **Fail-closed type lowering**: uses TypeScript's `isTypeNode` flag; forbids mutable props/arrays,
   optional `?` props/params, default/rest params, method syntax, and `AbortSignal`.
2. **Strict import/export boundary**: named imports only; `export ... from` forbidden; value imports
   limited to `sound-ts`, `*.sound.ts`, or `*.raw.ts` (`external({ fn })` ONLY); type imports
   limited to `sound-ts` and `*.sound.ts` (NEVER `*.raw.ts` or `*.sig.ts`).
3. **Symbol-resolved SoundTS factories**: `soundTsSymbol` blocks import-aliasing bypasses.
4. **Declared-property-only access & no method tear-off**: forbids prototype/reflection members,
   mixed-union array/string ops, standalone array/string method references (`const f = s.slice`),
   1-arg `.reduce`, 0-arg `.toSorted`, and non-tuple array destructuring / dynamic tuple indexing.
5. **Strict Parametricity & boolean discipline**: forbids `===`/`!==`, `switch`, `deepEqual`,
   `.includes`/`.indexOf`/`.join` on type parameters; requires `boolean` for `!`/`&&`/`||`/`if`/`?:`;
   requires primitive `string | number | boolean` for `${...}` template interpolations.
6. **Public-scope enforcement & outer `.ts` boundary**: exported signatures, `Sealed` preds, and
   `law` bodies elaborate in `pubScope`; outer `.ts` forbids `IntRange.seal` (all forms) and any
   non-direct-call use of `Sealed` (blocking `Sealed.opaque`, `Sealed["withSeal"]`, `{ withSeal } = Sealed`).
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

/-! ### Shared Flat Object-Binding Parser (Used by Local `const`, `preScan`, & `Sealed.withSeal`) -/

private def parseFlatObjectBinding (filePath : String) (pat : RawTsNode) (acc : ElabAcc) :
    ElabAcc × List (String × String × SpanIR) :=
  let elems := childrenOfKind pat "BindingElement"
  elems.foldl (fun (a, fs) el =>
    if el.hasFlag "hasInitializer" || el.hasFlag "rest" then
      (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
        "Destructuring defaults and `...rest` are forbidden in Mini-TS." el.span, fs)
    else
      let nonIdChildren := el.children.filter (fun c => c.kind != "Identifier" && !isModifierOrPunct c.kind)
      if !nonIdChildren.isEmpty then
        (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          "Nested destructuring patterns are forbidden in Mini-TS; use flat `const { a, b } = x`." el.span, fs)
      else
        let ids := childrenOfKind el "Identifier"
        match ids with
        | [only] => (a, fs ++ [(only.text, only.text, el.span)])
        | [p, l] => (a, fs ++ [(p.text, l.text, el.span)])
        | _ =>
            (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
              "Malformed object destructuring element." el.span, fs)
  ) (acc, [])

/-! ### 1. Fail-Closed Type Elaboration (`elabType` + Shared Helpers) -/

mutual
  private partial def elabTypeParams (filePath : String) (baseTys valScope : List String)
      (n : RawTsNode) (acc : ElabAcc) : ElabAcc × List String × List String :=
    let tpNodes := childrenOfKind n "TypeParameter"
    let tparams := tpNodes.filterMap (fun tp => (childOfKind? tp "Identifier").map (·.text))
    let tyScope' := tparams ++ baseTys
    let acc1 := tpNodes.foldl (fun a tp =>
      (typeNodeChildren tp).foldl (fun a' t => (elabType filePath tyScope' valScope t a').1) a) acc
    (acc1, tparams, tyScope')

  private partial def elabPropSig (filePath : String) (tyScope valScope : List String)
      (member : RawTsNode) (acc : ElabAcc) : ElabAcc × (String × CoreType) :=
    let aRo :=
      if member.hasFlag "readonly" then acc
      else acc.addDiag filePath "SOUNDTS_NON_READONLY_PROP"
        s!"Property `{member.text}` in `*.sound.ts` must be `readonly`." member.span
    let aOpt :=
      if member.hasFlag "optional" then
        aRo.addDiag filePath "SOUNDTS_OPTIONAL_PROP_FORBIDDEN"
          s!"Optional property (`?`) `{member.text}` is forbidden in Mini-TS; use `readonly prop: T | undefined`." member.span
      else aRo
    let propNm :=
      match member.children.find? (fun c => c.kind == "Identifier" || c.kind == "StringLiteral") with
      | some k => stripQuotes k.text
      | none   => ""
    match typeNodeChildren member with
    | [t] =>
        let (a2, ct) := elabType filePath tyScope valScope t aOpt
        (a2, (propNm, ct))
    | ts =>
        let a2 := ts.foldl (fun a' t => (elabType filePath tyScope valScope t a').1) aOpt
        (a2, (propNm, .invalid))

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
                      let (a', ts) := (typeNodeChildren c).foldl (fun (a2, o2) t =>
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
            let (a2, fld) := elabPropSig filePath tyScope valScope member a
            (a2, fs ++ [fld])
          else
            (a.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
              s!"Unsupported object type member `{member.kind}` in Mini-TS; only `readonly` property signatures are allowed." member.span, fs)
        ) (acc, [])
        (a1, .record fields)
    | "FunctionType" =>
        let (aTp, tparams, tyScope') := elabTypeParams filePath tyScope valScope n acc
        let params := childrenOfKind n "Parameter"
        let (aP, coreParams) := params.foldl (fun (a, ps) p =>
          let aChk :=
            if p.hasFlag "optional" || p.hasFlag "rest" || p.hasFlag "hasInitializer" then
              a.addDiag filePath "SOUNDTS_UNSUPPORTED_TYPE"
                "Optional (`?`), default, and rest (`...`) parameters are forbidden in Mini-TS function types; use `T | undefined`." p.span
            else a
          let pNm := (childOfKind? p "Identifier").map (·.text) |>.getD ""
          match typeNodeChildren p with
          | [t] =>
              let (a2, ct) := elabType filePath tyScope' valScope t aChk
              (a2, ps ++ [(pNm, ct)])
          | ts =>
              let a2 := ts.foldl (fun a' t => (elabType filePath tyScope' valScope t a').1) aChk
              (a2, ps ++ [(pNm, .invalid)])
        ) (aTp, [])
        match typeNodeChildren n with
        | [rt] =>
            let (aR, coreRet) := elabType filePath tyScope' valScope rt aP
            (aR, .fn tparams coreParams coreRet)
        | rts =>
            let aR := rts.foldl (fun a' t => (elabType filePath tyScope' valScope t a').1) aP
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
end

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
    let (aTy, paramTyOpt) :=
      match typeNodeChildren p with
      | [t] =>
          let (a', ct) := elabType filePath tyScope valScope t aFlags
          (a', some ct)
      | ts =>
          let a' := ts.foldl (fun a2 t => (elabType filePath tyScope valScope t a2).1) aFlags
          (a', none)
    match childOfKind? p "Identifier" with
    | some id =>
        let rb := p.typeMeta.bind (·.rangeBounds)
        (aTy, out ++ [{ name := id.text, ty := paramTyOpt, rangeBounds := rb }])
    | none =>
        (aTy.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          "Unsupported parameter pattern in Mini-TS; use simple identifiers." p.span, out)
  ) (acc, [])

private def elabLocalPattern (filePath : String) (nameNode : RawTsNode) (initMeta : Option RawTypeMeta)
    (acc : ElabAcc) : ElabAcc × Option CorePattern :=
  match nameNode.kind with
  | "Identifier" => (acc, some (.ident nameNode.text))
  | "ObjectBindingPattern" =>
      let (a0, parsed) := parseFlatObjectBinding filePath nameNode acc
      let isRangeBrand := (initMeta.bind (·.brandBounds)).isSome
      let ownProps := (initMeta.map (·.ownProps)).getD []
      let (a1, fields) := parsed.foldl (fun (a, fs) (propNm, locNm, sp) =>
        if forbiddenProtoProps.any (· == propNm) then
          (a.addDiag filePath "SOUNDTS_FORBIDDEN_MEMBER"
            s!"Destructuring prototype/reflection property `{propNm}` is forbidden in Mini-TS." sp, fs)
        else if isRangeBrand && propNm == "seal" then
          (a.addDiag filePath "SOUNDTS_SEAL_CAPABILITY_VIOLATION"
            "Extracting `.seal` from an `IntRange` brand via destructuring is forbidden; call `Brand.seal(...)` directly." sp, fs)
        else if !ownProps.any (· == propNm) then
          (a.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
            s!"Property `{propNm}` is not a declared own property of the destructured record (destructuring arrays/strings/functions is forbidden)." sp, fs)
        else
          (a, fs ++ [(propNm, locNm)])
      ) (a0, [])
      (a1, some (.objDestr fields))
  | "ArrayBindingPattern" =>
      let elems := childrenOfKind nameNode "BindingElement"
      let nonElem := nameNode.children.filter (fun c => c.kind != "BindingElement" && !isModifierOrPunct c.kind)
      let a0 :=
        if nonElem.isEmpty then acc
        else acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
          "Sparse tuple destructuring holes are forbidden in Mini-TS." nameNode.span
      let (a1, names) := elems.foldl (fun (a, ns) el =>
        if el.hasFlag "hasInitializer" || el.hasFlag "rest" then
          (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "Tuple destructuring defaults and `...rest` are forbidden in Mini-TS." el.span, ns)
        else
          match el.children with
          | [id] =>
              if id.kind == "Identifier" then (a, ns ++ [id.text])
              else (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Nested tuple destructuring is forbidden in Mini-TS." el.span, ns)
          | _ =>
              (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Unsupported tuple destructuring element." el.span, ns)
      ) (a0, [])
      -- Soundness: `tsc --noUncheckedIndexedAccess` does NOT guard `const [x] = xs` on arrays/strings!
      -- Allow `ArrayBindingPattern` ONLY on fixed-length non-rest tuples with `names.length <= tupleLen`!
      let aTup :=
        match initMeta with
        | some m =>
            match m.isTuple, m.tupleLen with
            | true, some len =>
                if names.length <= len then a1
                else a1.addDiag filePath "SOUNDTS_UNSAFE_ARRAY_DESTRUCTURE"
                  s!"Tuple destructuring binds {names.length} elements from a tuple of length {len}." nameNode.span
            | _, _ =>
                a1.addDiag filePath "SOUNDTS_UNSAFE_ARRAY_DESTRUCTURE"
                  "Destructuring `[a, b]` is ONLY allowed on fixed-length tuples (not `readonly T[]` or `string`); use checked indexing `xs[0]`." nameNode.span
        | none =>
            a1.addDiag filePath "SOUNDTS_UNSAFE_ARRAY_DESTRUCTURE"
              "Cannot verify fixed-length tuple for `[...]` destructuring." nameNode.span
      (aTup, some (.tupDestr names))
  | other =>
      (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
        s!"Unsupported variable binding pattern `{other}` in Mini-TS." nameNode.span, none)

/-! ### 3. Strict Equality & Boolean Discipline Helpers -/

private def checkEqualityTypes (filePath : String) (lhs rhs : RawTsNode) (sp : SpanIR) (acc : ElabAcc) : ElabAcc :=
  match lhs.typeMeta, rhs.typeMeta with
  | some lm, some rm =>
      if lm.hasTypeParam || rm.hasTypeParam then
        acc.addDiag filePath "SOUNDTS_POLYMORPHIC_EQUALITY"
          "`===`/`!==`/`switch` equality is forbidden on generic type parameters (breaks relational parametricity)." sp
      else if (lm.isPrimitiveEq && rm.isPrimitiveEq) || lm.isUndefinedOrNull || rm.isUndefinedOrNull then
        acc
      else
        acc.addDiag filePath "SOUNDTS_UNSUPPORTED_EQUALITY"
          "`===`/`!==`/`switch` is only allowed on primitive types or `undefined`/`null` checks; use `deepEqual(a, b)` for structural comparison." sp
  | _, _ => acc

private def checkBooleanExpr (filePath : String) (ctx : String) (n : RawTsNode) (acc : ElabAcc) : ElabAcc :=
  match n.typeMeta with
  | some m =>
      if m.isBoolean && !m.hasTypeParam then acc
      else acc.addDiag filePath "SOUNDTS_NON_BOOLEAN_CONDITION"
        s!"{ctx} requires a strict `boolean` expression (truthiness coercion on `{m.typeText}` is forbidden in Mini-TS)." n.span
  | none => acc

/-! ### 4. Fail-Closed Expression & Statement Lowering (`elabExpr` / `elabStmt`) -/

mutual
  private partial def elabExpr (filePath : String) (sc : ElabScope)
      (n : RawTsNode) (acc : ElabAcc) : ElabAcc × CoreExpr :=
    match n.kind with
    | "NumericLiteral" =>
        match parseSafeIntText n.text with
        | some iv => (acc, .intLit iv n.span)
        | none    => (acc, .numLit n.text n.span)
    | "StringLiteral" | "NoSubstitutionTemplateLiteral" =>
        (acc, .strLit (stripQuotes n.text) n.span)
    | "TrueKeyword"  => (acc, .boolLit true n.span)
    | "FalseKeyword" => (acc, .boolLit false n.span)
    | "NullKeyword"  => (acc, .nullLit n.span)
    | "TemplateExpression" =>
        let (a1, quasis, parts) := n.children.foldl (fun (a, qs, ps) c =>
          if c.kind == "TemplateHead" then
            (a, qs ++ [c.text], ps)
          else if c.kind == "TemplateSpan" then
            let tailText := (c.children.find? (fun x => x.kind == "TemplateMiddle" || x.kind == "TemplateTail")).map (·.text) |>.getD ""
            match c.children.head? with
            | some e =>
                let aSafe :=
                  match e.typeMeta with
                  | some m =>
                      if m.isTemplateSafe && !m.hasTypeParam then a
                      else a.addDiag filePath "SOUNDTS_UNSAFE_TEMPLATE_INTERP"
                        s!"Template interpolation `$\{...}` only accepts `string | number | boolean` (got `{m.typeText}`, blocking implicit `.toString()` & parametricity leaks)." e.span
                  | none => a
                let (a', ce) := elabExpr filePath sc e aSafe
                (a', qs ++ [tailText], ps ++ [ce])
            | none => (a, qs ++ [tailText], ps)
          else (a, qs, ps)) (acc, [], [])
        (a1, .template quasis parts n.span)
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
              let aBool :=
                if n.op == "ExclamationToken" then checkBooleanExpr filePath "Logical `!`" arg acc
                else acc
              let (a1, ca) := elabExpr filePath sc arg aBool
              (a1, .unary n.op ca n.span)
          | none => (acc, .invalid)
        else
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_OPERATOR"
            s!"Unary operator `{n.op}` is not in the Mini-TS whitelist." n.span, .invalid)
    | "BinaryExpression" =>
        if allowedBinaryOps.any (fun p => p.1 == n.op) then
          let exprs := n.children.filter (fun c => !c.kind.endsWith "Token")
          match exprs with
          | [lhs, rhs] =>
              let aOp :=
                if n.op == "EqualsEqualsEqualsToken" || n.op == "ExclamationEqualsEqualsToken" then
                  checkEqualityTypes filePath lhs rhs n.span acc
                else if n.op == "AmpersandAmpersandToken" || n.op == "BarBarToken" then
                  checkBooleanExpr filePath "Logical `&&`/`||` RHS" rhs
                    (checkBooleanExpr filePath "Logical `&&`/`||` LHS" lhs acc)
                else acc
              let (a1, cl) := elabExpr filePath sc lhs aOp
              let (a2, cr) := elabExpr filePath sc rhs a1
              (a2, .binary n.op cl cr n.span)
          | _ =>
              (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed binary expression." n.span, .invalid)
        else
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_OPERATOR"
            s!"Binary operator `{n.op}` is not in the Mini-TS whitelist." n.span, .invalid)
    | "ConditionalExpression" =>
        let exprs := n.children.filter (fun c => c.kind != "QuestionToken" && c.kind != "ColonToken")
        match exprs with
        | [c, t, f] =>
            let aBool := checkBooleanExpr filePath "Ternary condition `?:`" c acc
            let (a1, cc) := elabExpr filePath sc c aBool
            let (a2, ct) := elabExpr filePath sc t a1
            let (a3, cf) := elabExpr filePath sc f a2
            (a3, .ternary cc ct cf n.span)
        | _ =>
            (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed conditional expression." n.span, .invalid)
    | "ArrayLiteralExpression" =>
        let (a1, elems) := n.children.foldl (fun (a, es) c =>
          let (a', ce) := elabExpr filePath sc c a
          (a', es ++ [ce])) (acc, [])
        (a1, .arrayLit elems n.span)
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
        (a1, .objLit fields n.span)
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
              -- 2. `Effect.*` namespace
              else if objSym == "Effect" then
                if allowedEffectMembers.any (· == propName) then
                  (acc1, .propGet cObj propName n.span)
                else
                  (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                    s!"`Effect.{propName}` is not in the Mini-TS `Effect` whitelist." prop.span, .invalid)
              -- 3. `Decode.*` namespace
              else if objSym == "Decode" then
                if allowedDecodeMembers.any (· == propName) then
                  (acc1, .propGet cObj propName n.span)
                else
                  (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                    s!"`Decode.{propName}` is not in the Mini-TS `Decode` whitelist." prop.span, .invalid)
              -- 4. `IntRange.seal` NEVER allowed outside direct call position
              else if (objMeta.bind (·.brandBounds)).isSome && propName == "seal" then
                (acc1.addDiag filePath "SOUNDTS_SEAL_CAPABILITY_VIOLATION"
                  "`IntRange.seal` can only appear in direct call position `Brand.seal(expr)`, never aliased or parenthesized." prop.span, .invalid)
              -- 5. Array / union-of-arrays: ONLY `.length` allowed as standalone property (methods must be called directly!)
              else if (objMeta.map (·.hasArrayLike)).getD false then
                if (objMeta.map (·.isArray)).getD false && allowedBuiltinProps.any (· == propName) then
                  (acc1, .propGet cObj propName n.span)
                else if (objMeta.map (·.isArray)).getD false && allowedArrayMethods.any (· == propName) then
                  (acc1.addDiag filePath "SOUNDTS_METHOD_TEAROFF_FORBIDDEN"
                    s!"Detached array method `.{propName}` is forbidden (throws `TypeError` when unbound); invoke `arr.{propName}(...)` directly." prop.span, .invalid)
                else
                  (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_ARRAY_METHOD"
                    s!"Array member `.{propName}` is not in the Mini-TS pure whitelist (or receiver is a mixed union)." prop.span, .invalid)
              -- 6. String / union-of-strings: ONLY `.length` allowed as standalone property
              else if (objMeta.map (·.hasStringLike)).getD false then
                if (objMeta.map (·.isString)).getD false && allowedBuiltinProps.any (· == propName) then
                  (acc1, .propGet cObj propName n.span)
                else if (objMeta.map (·.isString)).getD false && allowedStringMethods.any (· == propName) then
                  (acc1.addDiag filePath "SOUNDTS_METHOD_TEAROFF_FORBIDDEN"
                    s!"Detached string method `.{propName}` is forbidden (throws `TypeError` when unbound); invoke `str.{propName}(...)` directly." prop.span, .invalid)
                else
                  (acc1.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                    s!"String member `.{propName}` is not in the Mini-TS pure whitelist (or receiver is a mixed union)." prop.span, .invalid)
              -- 7. Fail-closed declared own-property whitelist
              else
                match objMeta with
                | some m =>
                    if m.ownProps.any (· == propName) then
                      (acc1, .propGet cObj propName n.span)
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
            let isTup := (obj.typeMeta.map (·.isTuple)).getD false
            let tupLen := obj.typeMeta.bind (·.tupleLen)
            let isArr := (obj.typeMeta.map (·.isArray)).getD false
            let isNumIdx := (idx.typeMeta.map (·.isNumber)).getD false
            let acc1 :=
              if isTup then
                -- Soundness: `tsc --noUncheckedIndexedAccess` does NOT widen `tuple[dynamicIdx]` to `| undefined`!
                -- Require an in-bounds non-negative integer literal on fixed-length tuples!
                match parseIntLiteralNode idx, tupLen with
                | some k, some len =>
                    if k >= 0 && k < len then acc
                    else acc.addDiag filePath "SOUNDTS_DYNAMIC_INDEX"
                      s!"Tuple index {k} is out of bounds for tuple of length {len}." idx.span
                | _, _ =>
                    acc.addDiag filePath "SOUNDTS_DYNAMIC_INDEX"
                      "Dynamic indexing on fixed-length tuples is forbidden (`tsc` does not widen to `| undefined`); use a literal index `tuple[0]`." idx.span
              else if isArr && isNumIdx then
                acc
              else
                acc.addDiag filePath "SOUNDTS_DYNAMIC_INDEX"
                  "Element indexing is only allowed on arrays with numeric indices or fixed-length tuples with literal indices." n.span
            let (acc2, cObj) := elabExpr filePath sc obj acc1
            let (acc3, cIdx) := elabExpr filePath sc idx acc2
            (acc3, .indexGet cObj cIdx n.span)
        | _ => (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed element access." n.span, .invalid)
    | "ArrowFunction" =>
        if n.hasFlag "async" then
          (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
            "`async` arrow functions are forbidden in Mini-TS; use `Effect`." n.span, .invalid)
        else
          let (accTp, _, tyScope') := elabTypeParams filePath sc.tyScope sc.valScope n acc
          let params := childrenOfKind n "Parameter"
          let (acc1, coreParams) := elabParamList filePath tyScope' sc.valScope params accTp
          let acc2 := (typeNodeChildren n).foldl (fun a t => (elabType filePath tyScope' sc.valScope t a).1) acc1
          let bodyOpt := n.children.reverse.head?
          let sc' : ElabScope :=
            { sc with
              valScope := (coreParams.map (·.name)) ++ sc.valScope
              tyScope := tyScope'
              inEffectGen := false }
          match bodyOpt with
          | some body =>
              if body.kind == "Block" then
                let (acc3, stmts) := elabBlock filePath sc' body acc2
                (acc3, .arrow coreParams (.block stmts) n.span)
              else
                let (acc3, ce) := elabExpr filePath sc' body acc2
                (acc3, .arrow coreParams (.expr ce) n.span)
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
              (a1, .yieldStar ce n.span)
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
                  (a1, .sealCall "withSeal" callee.text ca n.span)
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
                  (a1, .sealCall "opaque" sealerNm ca n.span)
              | _ =>
                  (acc0.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    s!"Opaque sealer `{sealerNm}.seal` expects 1 argument." n.span, .invalid)
            -- Case 3: `Effect.gen(function* () { ... })`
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
                        (accB, .effectGen stmts n.span)
                    | none =>
                        (accRT.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                          "`Effect.gen` generator must have a block body." genFn.span, .invalid)
                  else
                    (accC.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                      "`Effect.gen` only accepts `function* () { ... }`." genFn.span, .invalid)
              | _ =>
                  (accC.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    "`Effect.gen` expects a single `function* () { ... }` argument." n.span, .invalid)
            -- Case 4: Direct `IntRange.seal(expr)` -> lowered to `.intSeal lo hi arg`
            else if callee.kind == "PropertyAccessExpression" &&
                (match callee.children with
                  | [obj, prop] => prop.text == "seal" && (obj.typeMeta.bind (·.brandBounds)).isSome
                  | _ => false) then
              match callee.children, valArgs with
              | [obj, _], [arg0] =>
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
            -- Case 6: Direct call to whitelisted array or string method `obj.method(args...)`
            else if callee.kind == "PropertyAccessExpression" &&
                (match callee.children with
                  | [obj, _] =>
                      (obj.typeMeta.map (fun m => m.hasArrayLike || m.hasStringLike)).getD false
                  | _ => false) then
              match callee.children with
              | [obj, prop] =>
                  let mName := prop.text
                  let objMeta := obj.typeMeta
                  let (accObj, cObj) := elabExpr filePath sc obj acc0
                  let accChk :=
                    if (objMeta.map (·.hasArrayLike)).getD false then
                      if !((objMeta.map (·.isArray)).getD false) || !allowedArrayMethods.any (· == mName) then
                        accObj.addDiag filePath "SOUNDTS_UNSUPPORTED_ARRAY_METHOD"
                          s!"Array method `.{mName}` is not in the Mini-TS pure whitelist (or receiver is a mixed union)." prop.span
                      else if (mName == "reduce" || mName == "reduceRight") && valArgs.length != 2 then
                        accObj.addDiag filePath "SOUNDTS_UNSAFE_ARRAY_METHOD"
                          s!"`.{mName}` requires an explicit initial value (2 arguments) so empty arrays never throw `TypeError`." n.span
                      else if mName == "toSorted" && valArgs.length != 1 then
                        accObj.addDiag filePath "SOUNDTS_UNSAFE_ARRAY_METHOD"
                          "`.toSorted` requires an explicit comparator `(a, b) => number` (0-arg lexicographic `.toString()` sort is forbidden)." n.span
                      else if (mName == "includes" || mName == "indexOf" || mName == "join") &&
                              (objMeta.map (·.elemHasTypeParam)).getD false then
                        accObj.addDiag filePath "SOUNDTS_POLYMORPHIC_EQUALITY"
                          s!"Array method `.{mName}` is forbidden on generic type-parameter arrays (breaks relational parametricity)." prop.span
                      else accObj
                    else
                      if !((objMeta.map (·.isString)).getD false) || !allowedStringMethods.any (· == mName) then
                        accObj.addDiag filePath "SOUNDTS_UNSUPPORTED_MEMBER"
                          s!"String method `.{mName}` is not in the Mini-TS pure whitelist (or receiver is a mixed union)." prop.span
                      else accObj
                  let (accArgs, cArgs) := valArgs.foldl (fun (a, out) arg =>
                    let (a', ca) := elabExpr filePath sc arg a
                    (a', out ++ [ca])) (accChk, [])
                  (accArgs, .methodCall cObj mName cArgs n.span)
              | _ => (acc0, .invalid)
            -- Case 7: Normal pure function / record-method call (including `deepEqual` parametricity check!)
            else
              let accDeepEq :=
                if isSoundTsCall callee "deepEqual" then
                  valArgs.foldl (fun a arg =>
                    if (arg.typeMeta.map (·.hasTypeParam)).getD false then
                      a.addDiag filePath "SOUNDTS_POLYMORPHIC_EQUALITY"
                        "`deepEqual` is forbidden on generic type parameters (breaks relational parametricity)." arg.span
                    else a) acc0
                else acc0
              let (accC, cCallee) := elabExpr filePath sc callee accDeepEq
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
                      let (a1, tyOpt) :=
                        match tnodes with
                        | [t] =>
                            let (a', ct) := elabType filePath scCur.tyScope scCur.valScope t a
                            (a', some ct)
                        | ts =>
                            let a' := ts.foldl (fun a2 t => (elabType filePath scCur.tyScope scCur.valScope t a2).1) a
                            (a', none)
                      match nonTypes with
                      | [init] =>
                          let (a2, patOpt) := elabLocalPattern filePath nameNode init.typeMeta a1
                          let (a3, cInit) := elabExpr filePath scCur init a2
                          match patOpt with
                          | some pat =>
                              let rb := decl.typeMeta.bind (·.rangeBounds)
                              let isEff := (decl.typeMeta.map (·.isEffect)).getD false
                              let scNext := { scCur with valScope := pat.boundNames ++ scCur.valScope }
                              (a3, out ++ [.constDecl pat cInit tyOpt rb isEff decl.span], scNext)
                          | none => (a3, out, scCur)
                      | _ =>
                          (a1.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                            "`const` declaration must have a single initializer." decl.span, out, scCur)
                  | [] => (a, out, scCur)
              ) (acc, [], sc)
    | "IfStatement" =>
        match st.children with
        | [cond, thenSt] =>
            let aBool := checkBooleanExpr filePath "`if (...)` condition" cond acc
            let (a1, cCond) := elabExpr filePath sc cond aBool
            let (a2, cThen, _) := elabStmt filePath sc inSwitch thenSt a1
            (a2, [.ifStmt cCond cThen [] st.span], sc)
        | [cond, thenSt, elseSt] =>
            let aBool := checkBooleanExpr filePath "`if (...)` condition" cond acc
            let (a1, cCond) := elabExpr filePath sc cond aBool
            let (a2, cThen, _) := elabStmt filePath sc inSwitch thenSt a1
            let (a3, cElse, _) := elabStmt filePath sc inSwitch elseSt a2
            (a3, [.ifStmt cCond cThen cElse st.span], sc)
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
                    let aEq := checkEqualityTypes filePath scrut pat pat.span a
                    let (aP, cPat) := elabExpr filePath sc pat aEq
                    let (aB, cBody, _) := elabStmtList filePath sc true bodyStmts aP
                    (aB, cs ++ [(some cPat, cBody)])
              else if clause.kind == "DefaultClause" then
                let (aB, cBody, _) := elabStmtList filePath sc true clause.children a
                (aB, cs ++ [(none, cBody)])
              else (a, cs)) (a1, [])
            (a2, [.switchStmt cScrut cases st.span], sc)
        | _ => (acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX" "Malformed `switch` statement." st.span, [], sc)
    | "ReturnStatement" =>
        match st.children.head? with
        | some expr =>
            let (a1, ce) := elabExpr filePath sc expr acc
            (a1, [.returnStmt (some ce) st.span], sc)
        | none => (acc, [.returnStmt none st.span], sc)
    | "ExpressionStatement" =>
        match st.children.head? with
        | some expr =>
            if sc.inEffectGen && expr.kind == "YieldExpression" then
              let (a1, ce) := elabExpr filePath sc expr acc
              (a1, [.yieldStmt ce st.span], sc)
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

/-! ### 5. Outer `.ts` Boundary Check (Blocks ALL `IntRange.seal` & Non-TryOnly `Sealed` Forgeries) -/

private def patternExtractsSealOrRest (pat : RawTsNode) : Bool :=
  (childrenOfKind pat "BindingElement").any fun el =>
    el.hasFlag "rest" ||
    match (childrenOfKind el "Identifier").head? with
    | some id => id.text == "seal"
    | none    => false

private partial def scanOuterTsBoundary (filePath : String) (isDirectCallCallee : Bool)
    (n : RawTsNode) (acc : List DiagnosticIR) : List DiagnosticIR :=
  if n.kind == "ImportDeclaration" then acc
  else
  let here : List DiagnosticIR :=
    -- 1. ANY `Sealed` identifier outside direct `Sealed(name, pred)` call position is forbidden in outer `.ts`!
    --    This blocks `Sealed.opaque`, `Sealed.withSeal`, `Sealed["opaque"]`, `const { withSeal } = Sealed`, `const s = Sealed`!
    if n.kind == "Identifier" && soundTsSym n == "Sealed" && !isDirectCallCallee then
      [{ filePath
         code := "SOUNDTS_SEAL_FORBIDDEN_OUTSIDE_SOUND"
         message := "`Sealed` in outer `.ts` files may ONLY be called directly as `Sealed(name, pred)` (no `.opaque`, `.withSeal`, bracket access, or aliasing)."
         span := n.span }]
    -- 2. `R.seal` property access on any `IntRangeBrand`
    else if n.kind == "PropertyAccessExpression" then
      match n.children with
      | [obj, prop] =>
          if prop.text == "seal" && (obj.typeMeta.bind (·.brandBounds)).isSome then
            [{ filePath
               code := "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND"
               message := "`IntRange.seal` is forbidden outside `*.sound.ts` (even aliased); use `.trySeal(...)` in regular `.ts` files."
               span := n.span }]
          else []
      | _ => []
    -- 3. `R["seal"]` or dynamic `R[k]` bracket access on any `IntRangeBrand`
    else if n.kind == "ElementAccessExpression" then
      match n.children with
      | [obj, _] =>
          if (obj.typeMeta.bind (·.brandBounds)).isSome then
            [{ filePath
               code := "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND"
               message := "Bracket access on `IntRange` brands (e.g. `R[\"seal\"]`) is forbidden outside `*.sound.ts`; use `.trySeal(...)`."
               span := n.span }]
          else []
      | _ => []
    -- 4. Destructuring `{ seal }` or `{ ...rest }` from an `IntRangeBrand` (both `const` AND function parameters!)
    else if n.kind == "VariableDeclaration" || n.kind == "Parameter" then
      match childOfKind? n "ObjectBindingPattern" with
      | some pat =>
          let brandOnNode := (n.typeMeta.bind (·.brandBounds)).isSome
          let brandOnInit :=
            ((n.children.filter (fun c => !c.hasFlag "isTypeNode" && c.kind != "ObjectBindingPattern")).reverse.head?.bind
              (fun init => init.typeMeta.bind (·.brandBounds))).isSome
          if (brandOnNode || brandOnInit) && patternExtractsSealOrRest pat then
            [{ filePath
               code := "SOUNDTS_INTRANGE_SEAL_OUTSIDE_SOUND"
               message := "Destructuring `.seal` (or `...rest`) from an `IntRange` brand is forbidden outside `*.sound.ts`."
               span := pat.span }]
          else []
      | none => []
    else []
  -- Mark ONLY the first child (`callee`) of a `CallExpression` as `isDirectCallCallee := true`
  if n.kind == "CallExpression" then
    match n.children with
    | [] => acc ++ here
    | callee :: rest =>
        let acc1 := scanOuterTsBoundary filePath true callee (acc ++ here)
        rest.foldl (fun a c => scanOuterTsBoundary filePath false c a) acc1
  else
    n.children.foldl (fun a c => scanOuterTsBoundary filePath false c a) (acc ++ here)

/-! ### 6. Top-Level Import & Module Elaboration (`elaborateFile`) -/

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
          let aDef :=
            if (childOfKind? clause "Identifier").isSome then
              acc.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "Default imports are forbidden in Mini-TS; use named imports `{ ... }`." clause.span
            else acc
          -- Strict one-way trust boundary:
          --   `sound-ts`   : whitelisted values & types
          --   `*.sound.ts` : values & types
          --   `*.raw.ts`   : VALUE imports ONLY (confined strictly to `external({ fn })`); NO `import type`!
          --   `*.sig.ts` / `other` (`node:*`, npm, regular `.ts`): FORBIDDEN!
          let kindAllowed := rKind == "sound-ts" || rKind == "sound-file" || rKind == "raw-file"
          let aMod :=
            if kindAllowed then aDef
            else aDef.addDiag filePath "SOUNDTS_FORBIDDEN_IMPORT"
              s!"Import from `{spec}` is forbidden in `*.sound.ts`; only `sound-ts`, `*.sound.ts`, or `*.raw.ts` (for `external` `fn` only) are allowed." modSpec.span
          let (acc1, vals, tys, rawVals, soundTys) :=
            specs.foldl (fun (a, vs, ts, rvs, stys) sp =>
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
                else if rKind == "raw-file" && isSpType then
                  a.addDiag filePath "SOUNDTS_FORBIDDEN_IMPORT"
                    s!"Type import `{origName}` from `*.raw.ts` is forbidden (unverified types could inject `any`/mutability); define shared types in `*.sound.ts` instead." sp.span
                else a
              let stys' := if rKind == "sound-ts" then origName :: stys else stys
              if isSpType then
                (a', vs, localName :: ts, rvs, stys')
              else if rKind == "raw-file" then
                (a', vs, ts, localName :: rvs, stys')
              else
                (a', localName :: vs, localName :: ts, rvs, stys')
            ) (aMod, [], [], [], [])
          let imp : CoreImport :=
            { specifier := spec
              resolvedFile := st.resolvedImport
              resolvedKind := rKind
              isTypeOnly := isTypeOnly
              clauseText := clauseText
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
    if st.kind == "ExportDeclaration" && (childOfKind? st "StringLiteral").isNone then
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
                      let (_, parsed) := parseFlatObjectBinding "" nameNode {}
                      parsed.foldl (fun ps3 (propNm, locNm, _) =>
                        if isWithSeal && propNm == "seal" then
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
              if valNode.kind == "StringLiteral" then (a, stripQuotes valNode.text)
              else (a.addDiag filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                "`external({ name })` must be a string literal." valNode.span, extNm)
            else if k == "fn" then
              if valNode.kind == "Identifier" && sc.rawAdapterVals.any (· == valNode.text) then (a, extNm)
              else (a.addDiag filePath "SOUNDTS_EXTERNAL_FN_MUST_BE_RAW"
                "`external({ fn })` must reference a function imported from a `*.raw.ts` adapter file." valNode.span, extNm)
            else if k == "decode" || k == "onError" then
              ((elabExpr filePath sc valNode a).1, extNm)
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

private def extractArrowParams : CoreExpr → List CoreParam
  | .arrow ps _ _ => ps
  | _             => []

/-- Extract the predicate substring from a top-level `Sealed.withSeal("Name", <pred>)` declaration
    without needing any SoundTS special case in `bridge.ts`! -/
private def extractWithSealPredText (stmtText : String) (brandName : String) : String :=
  -- Locate `"<brandName>"` followed by `,` and slice up to the closing `);`
  let needle := s!"\"{brandName}\""
  let parts := stmtText.splitOn needle
  match parts with
  | _ :: rest :: _ =>
      let afterComma :=
        match rest.splitOn "," with
        | _ :: tail => String.intercalate "," tail
        | [] => ""
      let trimmed := afterComma.trimAscii.toString
      let noSemi := if trimmed.endsWith ";" then (trimmed.dropEnd 1).toString.trimAscii.toString else trimmed
      let noParen := if noSemi.endsWith ")" then (noSemi.dropEnd 1).toString.trimAscii.toString else noSemi
      if noParen.endsWith "," then (noParen.dropEnd 1).toString.trimAscii.toString else noParen
  | _ => ""

private structure ModAcc where
  elabAcc   : ElabAcc := {}
  nextOrder : Nat := 0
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
    - Regular `.ts`: boundary scan only (`IntRange.seal` & non-tryOnly `Sealed` forbidden).
    - `*.sound.ts`: full closed-world whitelist elaboration into unified `CoreModule`. -/
def elaborateFile (f : RawTsFile) : List DiagnosticIR × Option CoreModule :=
  if !f.isSoundFile then
    (scanOuterTsBoundary f.filePath false f.root [], none)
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
        let ord := ma.nextOrder
        let ma := { ma with nextOrder := ord + 1 }
        match st.kind with
        | "ImportDeclaration" => ma
        | "ExportDeclaration" =>
            -- Reject `export { ... } from "..."` (re-exporting arbitrary external modules)
            if (childOfKind? st "StringLiteral").isSome then
              ma.addDiag f.filePath "SOUNDTS_FORBIDDEN_IMPORT"
                "`export ... from \"...\"` re-exports are forbidden in Mini-TS; import explicitly and re-export local bindings." st.span
            else
              match childOfKind? st "NamedExports" with
              | some _ => ma
              | none   =>
                  ma.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                    "Unsupported export declaration in Mini-TS; use `export { ... }`." st.span
        | "TypeAliasDeclaration" =>
            let nm := (childOfKind? st "Identifier").map (·.text) |>.getD ""
            let isPub := isExpStmt || ps.reExports.any (· == nm)
            let (_, tpDecl, tpArgs) := extractTypeParamDeclAndArgs st
            let baseTys := if isPub then baseScope.pubTyScope else baseScope.tyScope
            let baseVals := if isPub then baseScope.pubValScope else baseScope.valScope
            let (aTp, tparams, tyScope') := elabTypeParams f.filePath baseTys baseVals st ma.elabAcc
            let (a1, coreTy) :=
              match typeNodeChildren st with
              | [rhs] => elabType f.filePath tyScope' baseVals rhs aTp
              | _ => (aTp.addDiag f.filePath "SOUNDTS_UNSUPPORTED_TYPE" "Malformed type alias declaration." st.span, .invalid)
            let decl : CoreTypeDecl :=
              { name := nm, tparams, typeParamDecl := tpDecl, typeParamArgs := tpArgs
                ty := coreTy, isExported := isPub
                sigText := if isPub then ensureExportPrefix st.text else "", span := st.span }
            { ma with elabAcc := a1, typeDecls := ma.typeDecls ++ [decl] }
        | "InterfaceDeclaration" =>
            let nm := (childOfKind? st "Identifier").map (·.text) |>.getD ""
            let isPub := isExpStmt || ps.reExports.any (· == nm)
            let (_, tpDecl, tpArgs) := extractTypeParamDeclAndArgs st
            let baseTys := if isPub then baseScope.pubTyScope else baseScope.tyScope
            let baseVals := if isPub then baseScope.pubValScope else baseScope.valScope
            let (aTp, tparams, tyScope') := elabTypeParams f.filePath baseTys baseVals st ma.elabAcc
            let members := st.children.filter (fun c =>
              c.kind != "Identifier" && c.kind != "TypeParameter" && !isModifierOrPunct c.kind)
            let (a1, fields) := members.foldl (fun (a, fs) m =>
              if m.kind == "PropertySignature" then
                let (a2, fld) := elabPropSig f.filePath tyScope' baseVals m a
                (a2, fs ++ [fld])
              else
                (a.addDiag f.filePath "SOUNDTS_UNSUPPORTED_TYPE"
                  s!"Unsupported interface member `{m.kind}` in Mini-TS." m.span, fs)) (aTp, [])
            let decl : CoreTypeDecl :=
              { name := nm, tparams, typeParamDecl := tpDecl, typeParamArgs := tpArgs
                ty := .record fields, isExported := isPub
                sigText := if isPub then ensureExportPrefix st.text else "", span := st.span }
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
                  let sigBaseTys := if isPub then baseScope.pubTyScope else baseScope.tyScope
                  let sigBaseVals := if isPub then baseScope.pubValScope else baseScope.valScope
                  let (aTp, tparams, sigTyScope) := elabTypeParams f.filePath sigBaseTys sigBaseVals st ma.elabAcc
                  let (a1, coreParams) := elabParamList f.filePath sigTyScope sigBaseVals (childrenOfKind st "Parameter") aTp
                  let (a2, retTyOpt) :=
                    match typeNodeChildren st with
                    | [rt] =>
                        let (a', ct) := elabType f.filePath sigTyScope sigBaseVals rt a1
                        (a', some ct)
                    | rts =>
                        let a' := rts.foldl (fun a' t => (elabType f.filePath sigTyScope sigBaseVals t a').1) a1
                        (a', none)
                  let fnScope : ElabScope :=
                    { baseScope with
                      valScope := (coreParams.map (·.name)) ++ baseScope.valScope
                      tyScope := tparams ++ baseScope.tyScope }
                  let (a3, bodyStmts) := elabBlock f.filePath fnScope blk a2
                  let decl : CoreFnDecl :=
                    { name := nm, params := coreParams, retTy := retTyOpt
                      body := .block bodyStmts, declOrder := ord, isExported := isPub
                      sigText := if isPub then buildFnSigText st else "", span := st.span }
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
                          let (aT, valTyOpt) :=
                            match tnodes with
                            | [t] =>
                                let (a', ct) := elabType f.filePath sigTySc sigValSc t ma0.elabAcc
                                (a', some ct)
                            | ts =>
                                let a' := ts.foldl (fun a2 t => (elabType f.filePath sigTySc sigValSc t a2).1) ma0.elabAcc
                                (a', none)
                          match nonTypes with
                          | [init] =>
                              if init.kind == "CallExpression" then
                                match splitCallChildren init with
                                | some (callee, tArgs, vArgs) =>
                                    -- A. `Sealed(name, pred)`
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
                                                 sealId := "", predParams := extractArrowParams cPred,
                                                 predBody := some cPred, declOrder := ord, isExported := isPub,
                                                 sigText := sigT, span := decl.span }] }
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`Sealed(name, predicate)` requires 2 arguments." init.span
                                    -- B. `Sealed.withSeal(name, pred)` (uses shared `parseFlatObjectBinding` -> blocks `...rest`!)
                                    else if isSoundTsMethodCall callee "Sealed" "withSeal" && nameNode.kind == "ObjectBindingPattern" then
                                      match vArgs with
                                      | [nameArg, predArg] =>
                                          let aNm :=
                                            if nameArg.kind == "StringLiteral" then aT
                                            else aT.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                              "`Sealed.withSeal(name, predicate)` name must be a string literal." nameArg.span
                                          let bName := stripQuotes nameArg.text
                                          let (aBind, parsed) := parseFlatObjectBinding f.filePath nameNode aNm
                                          let (aKeys, brandId, sealId) :=
                                            parsed.foldl (fun (a, bi, si) (propNm, locNm, sp) =>
                                              if propNm == "brand" then (a, locNm, si)
                                              else if propNm == "seal" then (a, bi, locNm)
                                              else (a.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                                s!"Unknown destructured property `{propNm}` on `Sealed.withSeal` (only `brand` and `seal` exist)." sp, bi, si)
                                            ) (aBind, bName, "seal")
                                          let aE :=
                                            if isExpStmt then
                                              aKeys.addDiag f.filePath "SOUNDTS_SEAL_EXPORTED"
                                                s!"Do not `export` destructuring of `Sealed.withSeal`; export only `brand` (`export \{ {brandId} }`)." decl.span
                                            else aKeys
                                          let (aP, cPred) := elabExpr f.filePath pubScope predArg aE
                                          let brandExported := ps.reExports.any (· == brandId)
                                          let predText := extractWithSealPredText st.text bName
                                          let sigT :=
                                            if brandExported then s!"export const {brandId} = Sealed(\"{bName}\", {predText});"
                                            else ""
                                          { ma0 with
                                            elabAcc := aP
                                            sealeds := ma0.sealeds ++
                                              [{ kind := .withSeal, name := bName, brandId, sealId,
                                                 predParams := extractArrowParams cPred,
                                                 predBody := some cPred, declOrder := ord, isExported := brandExported,
                                                 sigText := sigT, span := decl.span }] }
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`Sealed.withSeal(name, predicate)` requires 2 arguments." init.span
                                    -- C. `Sealed.opaque(name)` (1-arg, supports generic `Saved<T>` & monomorphic brands)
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
                                                 sealId := nameNode.text, predParams := [], predBody := none,
                                                 declOrder := ord, isExported := false, sigText := "", span := decl.span }] }
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`Sealed.opaque(name)` requires 1 string literal argument." init.span
                                    -- D. `IntRange(name, min, max)`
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
                                                     declOrder := ord, isExported := isPub, sigText := sigT, span := decl.span }] }
                                          | _, _ =>
                                              ma0.withDiag aNm f.filePath "SOUNDTS_INVALID_INTRANGE"
                                                s!"`IntRange(\"{rName}\", ...)` bounds must be integer literals." init.span
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_INVALID_INTRANGE"
                                            "`IntRange(name, min, max)` requires 3 arguments." init.span
                                    -- E. `external({ name, fn, decode, onError })`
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
                                          [{ name := nameNode.text, ty := valTyOpt, init := .invalid,
                                             declOrder := ord, isExported := true,
                                             sigText := s!"export declare const {nameNode.text}: {fnTy};", span := decl.span }]
                                        else []
                                      { ma0 with
                                        elabAcc := aExt
                                        externals := ma0.externals ++
                                          [{ externalName := extName, localName := nameNode.text,
                                             typeText := fnTy, declOrder := ord, isExported := isPub, span := decl.span }]
                                        valDecls := ma0.valDecls ++ valDecl }
                                    -- F. `law(fn)` (finiteness computed PURELY IN LEAN in Checker.lean from CoreType!)
                                    else if isSoundTsCall callee "law" && nameNode.kind == "Identifier" then
                                      match vArgs with
                                      | [lawFn] =>
                                          let (aL, cLaw) := elabExpr f.filePath pubScope lawFn aT
                                          let sigT := if isPub then ensureExportPrefix st.text else ""
                                          { ma0 with
                                            elabAcc := aL
                                            laws := ma0.laws ++
                                              [{ name := nameNode.text, params := extractArrowParams cLaw,
                                                 body := cLaw, declOrder := ord, isExported := isPub,
                                                 sigText := sigT, span := decl.span }] }
                                      | _ =>
                                          ma0.withDiag aT f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                            "`law(fn)` requires a single function argument." init.span
                                    -- G. Regular `const` initialized by pure call expression
                                    else
                                      let _ := tArgs
                                      let (aE, cInit) := elabExpr f.filePath baseScope init aT
                                      let aPat :=
                                        if nameNode.kind == "Identifier" then aE
                                        else aE.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                          "Top-level `const` must bind a simple identifier (destructuring only allowed for `Sealed.withSeal`)." nameNode.span
                                      let aMut :=
                                        if isPub && (decl.typeMeta.map (·.isMutableArray)).getD false then
                                          aPat.addDiag f.filePath "SOUNDTS_NON_READONLY_ARRAY"
                                            s!"Exported `const {nm}` infers a mutable array type; annotate it as `readonly T[]`." decl.span
                                        else aPat
                                      let tyText := (decl.typeMeta.map (·.typeText)).getD "unknown"
                                      let sigT := if isPub then s!"export declare const {nm}: {tyText};" else ""
                                      { ma0 with
                                        elabAcc := aMut
                                        valDecls := ma0.valDecls ++
                                          [{ name := nm, ty := valTyOpt, init := cInit, declOrder := ord,
                                             isExported := isPub, sigText := sigT, span := decl.span }] }
                                | none => { ma0 with elabAcc := aT }
                              else
                                -- Regular `const` initialized by non-call expression
                                let (aE, cInit) := elabExpr f.filePath baseScope init aT
                                let aPat :=
                                  if nameNode.kind == "Identifier" then aE
                                  else aE.addDiag f.filePath "SOUNDTS_UNSUPPORTED_SYNTAX"
                                    "Top-level `const` must bind a simple identifier." nameNode.span
                                let aMut :=
                                  if isPub && (decl.typeMeta.map (·.isMutableArray)).getD false then
                                    aPat.addDiag f.filePath "SOUNDTS_NON_READONLY_ARRAY"
                                      s!"Exported `const {nm}` infers a mutable array type; annotate it as `readonly T[]`." decl.span
                                  else aPat
                                let tyText := (decl.typeMeta.map (·.typeText)).getD "unknown"
                                let sigT := if isPub then s!"export declare const {nm}: {tyText};" else ""
                                { ma0 with
                                  elabAcc := aMut
                                  valDecls := ma0.valDecls ++
                                    [{ name := nm, ty := valTyOpt, init := cInit, declOrder := ord,
                                       isExported := isPub, sigText := sigT, span := decl.span }] }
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
