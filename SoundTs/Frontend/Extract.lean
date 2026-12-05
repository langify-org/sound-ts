import SoundTs.Ts.Cst
import SoundTs.Frontend.Ir

/-!
  SoundTs/Frontend/Extract.lean
  ==============================
  Pure, total, wildcard-free CST → `RawProject` extractor for SoundTS.

  Imports ONLY `SoundTs.Ts.Cst` and `SoundTs.Frontend.Ir`.
  ZERO `Residual.*`, ZERO `SoundTs.Model.*`, ZERO `Lean.Data.Json`, ZERO `IO`,
  ZERO `partial def`, ZERO `sorry`.
-/

namespace SoundTs

abbrev ExtractM (α : Type) := Except (List Diagnostic) α

private def toSpan (sp : TsSpan) : Span :=
  { line := sp.line, col := sp.col }

private def fail {α : Type} (fp code msg : String) (sp : TsSpan := {}) : ExtractM α :=
  .error [{ filePath := fp, code := code, message := msg, span := toSpan sp }]

private def guardSyntax (cond : Bool) (fp msg : String) (sp : TsSpan := {}) : ExtractM Unit :=
  if cond then pure () else fail fp "E_SYNTAX" msg sp

/-! ### Pure POSIX Path Normalization & Import Resolution -/

private def normalizeSegsAux (isAbs : Bool) : List String → List String → List String
  | [], acc => acc.reverse
  | "" :: rest, acc | "." :: rest, acc => normalizeSegsAux isAbs rest acc
  | ".." :: rest, acc =>
      match acc with
      | top :: tl =>
          if top != ".." then normalizeSegsAux isAbs rest tl
          else normalizeSegsAux isAbs rest (".." :: acc)
      | [] =>
          if isAbs then normalizeSegsAux isAbs rest []
          else normalizeSegsAux isAbs rest [".."]
  | seg :: rest, acc => normalizeSegsAux isAbs rest (seg :: acc)

def normalizePosixPath (p : String) : String :=
  let s := p.map (fun c => if c == '\\' then '/' else c)
  let isAbs := s.startsWith "/"
  let joined := String.intercalate "/" (normalizeSegsAux isAbs (s.splitOn "/") [])
  if isAbs then "/" ++ joined else joined

private def stripSuffix (s suf : String) : String :=
  if s.endsWith suf then
    let cs := s.toList
    String.ofList (cs.take (cs.length - suf.toList.length))
  else s

private def stripSoundExt (p : String) : String :=
  if p.endsWith ".sound.ts" then stripSuffix p ".sound.ts"
  else if p.endsWith ".sound.js" then stripSuffix p ".sound.js"
  else if p.endsWith ".ts" then stripSuffix p ".ts"
  else p

def normalizeModName (filePath : String) : String :=
  stripSoundExt (normalizePosixPath filePath)

private def dirnamePosix (p : String) : String :=
  let norm := normalizePosixPath p
  let isAbs := norm.startsWith "/"
  let parent := ((norm.splitOn "/").filter (fun s => !s.isEmpty)).dropLast
  if isAbs then
    if parent.isEmpty then "/" else "/" ++ String.intercalate "/" parent
  else
    String.intercalate "/" parent

def resolveImportTarget (fromFile spec : String) : String × String :=
  if spec == "sound-ts" then
    ("sound-ts", "sound-ts")
  else if spec.startsWith "./" || spec.startsWith "../" then
    let dir := dirnamePosix fromFile
    let joined :=
      if dir.isEmpty then spec
      else if dir == "/" then "/" ++ spec
      else dir ++ "/" ++ spec
    let resolved := normalizePosixPath joined
    if (resolved.endsWith ".sound.ts" || resolved.endsWith ".sound.js") && !spec.endsWith "/" then
      ("sound-file", stripSoundExt resolved)
    else
      ("other", spec)
  else
    ("other", spec)

/-! ### Low-Level CST Helpers (Total with `sizeOf` Bounds) -/

private def isTok (kind raw : String) : TsCstNode → Bool
  | .leaf k _ r none false => k == kind && r == raw
  | _ => false

private def isIdentRaw (name : String) : TsCstNode → Bool
  | .leaf "Identifier" _ r none false => r == name
  | _ => false

private def isReadonlyModList : TsCstNode → Bool
  | .branch "SyntaxList" _ [m] => isTok "ReadonlyKeyword" "readonly" m
  | _ => false

private def unwrapParens : (n : TsCstNode) → { m : TsCstNode // sizeOf m ≤ sizeOf n }
  | .branch k sp [l, inner, r] =>
      if k == "ParenthesizedExpression" && isTok "OpenParenToken" "(" l && isTok "CloseParenToken" ")" r then
        let ⟨m, hm⟩ := unwrapParens inner
        ⟨m, by simp; omega⟩
      else ⟨.branch k sp [l, inner, r], Nat.le_refl _⟩
  | n => ⟨n, Nat.le_refl _⟩

private def expectSyntaxList (fp : String) (n : TsCstNode) (ctx : String) :
    ExtractM { cs : List TsCstNode // sizeOf cs ≤ sizeOf n } :=
  match n with
  | .branch k sp cs => do
      guardSyntax (k == "SyntaxList") fp s!"{ctx}: expected SyntaxList, got '{k}'." sp
      pure ⟨cs, by simp⟩
  | .leaf k sp raw cooked? ill => do
      guardSyntax (k == "SyntaxList" && raw.isEmpty && cooked?.isNone && !ill)
        fp s!"{ctx}: expected SyntaxList, got '{k}'." sp
      pure ⟨[], by simp⟩

private def parseCommaItems (fp : String) (allowTrailing : Bool) :
    (cs : List TsCstNode) → ExtractM { xs : List TsCstNode // sizeOf xs ≤ sizeOf cs }
  | [] => pure ⟨[], Nat.le_refl _⟩
  | [x] => do
      guardSyntax (x.kind != "CommaToken") fp "Unexpected comma." x.span
      pure ⟨[x], Nat.le_refl _⟩
  | [x, sep] => do
      guardSyntax (x.kind != "CommaToken") fp "Unexpected comma." x.span
      guardSyntax (isTok "CommaToken" "," sep) fp s!"Expected ',' separator, got '{sep.kind}'." sep.span
      guardSyntax allowTrailing fp "Trailing comma is not allowed here." sep.span
      pure ⟨[x], by simp⟩
  | x :: sep :: rest => do
      guardSyntax (x.kind != "CommaToken") fp "Unexpected comma." x.span
      guardSyntax (isTok "CommaToken" "," sep) fp s!"Expected ',' separator, got '{sep.kind}'." sep.span
      let ⟨ys, hy⟩ ← parseCommaItems fp allowTrailing rest
      pure ⟨x :: ys, by simp; omega⟩

private def splitCommaList (fp : String) (allowTrailing : Bool) (n : TsCstNode) (ctx : String) :
    ExtractM { xs : List TsCstNode // sizeOf xs ≤ sizeOf n } := do
  let ⟨cs, hc⟩ ← expectSyntaxList fp n ctx
  let ⟨xs, hx⟩ ← parseCommaItems fp allowTrailing cs
  pure ⟨xs, Nat.le_trans hx hc⟩

private def parseBarItems (fp : String) :
    (cs : List TsCstNode) → ExtractM { xs : List TsCstNode // sizeOf xs ≤ sizeOf cs }
  | [] => fail fp "E_SYNTAX" "Empty union type." {}
  | [x] => do
      guardSyntax (x.kind != "BarToken") fp "Unexpected '|' in union type." x.span
      pure ⟨[x], Nat.le_refl _⟩
  | x :: sep :: rest => do
      guardSyntax (x.kind != "BarToken") fp "Unexpected '|' in union type." x.span
      guardSyntax (isTok "BarToken" "|" sep) fp s!"Expected '|' in union type, got '{sep.kind}'." sep.span
      let ⟨ys, hy⟩ ← parseBarItems fp rest
      pure ⟨x :: ys, by simp; omega⟩

private def stripOptSemi : List TsCstNode → List TsCstNode
  | [] => []
  | [tok] => if isTok "SemicolonToken" ";" tok then [] else [tok]
  | x :: rest => x :: stripOptSemi rest

private theorem sizeOf_stripOptSemi_le : ∀ (cs : List TsCstNode), sizeOf (stripOptSemi cs) ≤ sizeOf cs
  | [] => Nat.le_refl _
  | [tok] => by simp [stripOptSemi]; split <;> simp <;> omega
  | x :: y :: rest => by
      have ih := sizeOf_stripOptSemi_le (y :: rest)
      simp only [stripOptSemi, List.cons.sizeOf_spec] at ih ⊢
      omega

private def splitExportMod (fp : String) (cs : List TsCstNode) : ExtractM (Bool × List TsCstNode) :=
  match cs with
  | (.branch "SyntaxList" sp [m]) :: rest => do
      guardSyntax (isTok "ExportKeyword" "export" m)
        fp "Only a single 'export' modifier is allowed on top-level declarations." sp
      pure (true, rest)
  | (.branch "SyntaxList" sp _) :: _ =>
      fail fp "E_SYNTAX" "Only a single 'export' modifier is allowed on top-level declarations." sp
  | (.leaf "SyntaxList" sp _ _ _) :: _ =>
      fail fp "E_SYNTAX" "Unexpected empty modifier list." sp
  | rest => pure (false, rest)

private def expectIdent (fp : String) (n : TsCstNode) (ctx : String) : ExtractM String :=
  match n with
  | .leaf "Identifier" sp raw none false => do
      guardSyntax (!raw.isEmpty && !raw.contains '\\')
        fp s!"{ctx}: unicode-escaped or empty identifier '{raw}' is not allowed." sp
      pure raw
  | other =>
      fail fp "E_SYNTAX" s!"{ctx}: expected plain identifier, got '{other.kind}'." other.span

private def expectStringLit (fp : String) (n : TsCstNode) (ctx : String) : ExtractM String :=
  match n with
  | .leaf "StringLiteral" _ _ (some cooked) false => pure cooked
  | other =>
      fail fp "E_SYNTAX" s!"{ctx}: expected well-formed string literal, got '{other.kind}'." other.span

private def expectPropKey (fp : String) (n : TsCstNode) (ctx : String) : ExtractM String :=
  match n with
  | .leaf "Identifier" _ _ none false => expectIdent fp n ctx
  | .leaf "StringLiteral" _ _ (some cooked) false => pure cooked
  | .leaf "NoSubstitutionTemplateLiteral" _ _ (some cooked) false => pure cooked
  | other =>
      fail fp "E_SYNTAX" s!"{ctx}: expected static identifier or string key, got '{other.kind}'." other.span

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def hasAdjacentUnderscore : List Char → Bool
  | '_' :: '_' :: _ => true
  | _ :: rest => hasAdjacentUnderscore rest
  | [] => false

private def parseDecimalBigInt (fp raw : String) (sp : TsSpan) : ExtractM Int := do
  match raw.toList.reverse with
  | 'n' :: revBody =>
      let body := revBody.reverse
      guardSyntax (!body.isEmpty) fp s!"Invalid bigint literal '{raw}'." sp
      guardSyntax (body.head? != some '_' && body.getLast? != some '_' && !hasAdjacentUnderscore body)
        fp s!"Invalid numeric separator in bigint literal '{raw}'." sp
      guardSyntax (body.all fun c => isAsciiDigit c || c == '_')
        fp s!"Non-decimal bigint literal '{raw}' is not supported in v0.1." sp
      let digits := body.filter isAsciiDigit
      guardSyntax (!digits.isEmpty && !(digits.length > 1 && digits.head? == some '0'))
        fp s!"Invalid decimal bigint literal '{raw}'." sp
      pure (Int.ofNat (digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0))
  | _ => fail fp "E_SYNTAX" s!"Invalid bigint literal '{raw}'." sp

/-! ### 1. Type Extraction (`TsCstNode → RawType`) -/

private def expectTypeQueryIdent (fp : String) (n : TsCstNode) (ctx : String) : ExtractM String :=
  match n with
  | .branch "TypeQuery" sp [toKw, target] => do
      guardSyntax (isTok "TypeOfKeyword" "typeof" toKw)
        fp s!"{ctx}: expected 'typeof <ident>'." sp
      expectIdent fp target ctx
  | other =>
      fail fp "E_SYNTAX" s!"{ctx}: expected 'typeof <ident>', got '{other.kind}'." other.span

private def expectOptTypeQueryIdent (fp : String) (n : TsCstNode) (ctx : String) :
    ExtractM (Option String) := do
  if isTok "UndefinedKeyword" "undefined" n then pure none
  else pure (some (← expectTypeQueryIdent fp n ctx))

mutual
  private def extractType (fp : String) (n : TsCstNode) (allowMutable : Bool := false) : ExtractM RawType :=
    match n with
    | .leaf k sp raw none false =>
        match k, raw with
        | "StringKeyword", "string"       => pure (.prim "string")
        | "BigIntKeyword", "bigint"       => pure (.prim "bigint")
        | "BooleanKeyword", "boolean"     => pure (.prim "boolean")
        | "UndefinedKeyword", "undefined" => pure (.prim "undefined")
        | "NeverKeyword", "never"         => pure (.prim "never")
        | _, _ => fail fp "E_SYNTAX" s!"Unsupported type syntax ({k})." sp
    | .branch k sp cs =>
        match k, cs with
        | "ParenthesizedType", [l, inner, r] => do
            guardSyntax (isTok "OpenParenToken" "(" l && isTok "CloseParenToken" ")" r)
              fp "Malformed parenthesized type." sp
            extractType fp inner allowMutable
        | "TypeReference", [ident] => do
            pure (.ref (← expectIdent fp ident "Type reference"))
        | "TypeReference", [fnIdent, lt, argsNode, gt] => do
            guardSyntax (isTok "LessThanToken" "<" lt && isTok "GreaterThanToken" ">" gt)
              fp "Malformed generic type reference." sp
            if isIdentRaw "Infer" fnIdent then
              match argsNode with
              | .branch "SyntaxList" _ [tqNode] =>
                  pure (.ref (← expectTypeQueryIdent fp tqNode "Infer<typeof ...>"))
              | _ => fail fp "E_SYNTAX" "Infer<...> requires 'Infer<typeof BrandName>'." sp
            else if isIdentRaw "InferShape" fnIdent then
              match argsNode with
              | .branch "SyntaxList" _ [tqNode] =>
                  pure (.inferShape (← expectTypeQueryIdent fp tqNode "InferShape<typeof ...>"))
              | _ => fail fp "E_SYNTAX" "InferShape<...> requires 'InferShape<typeof ShapeName>'." sp
            else if isIdentRaw "Data" fnIdent then
              let ⟨typeArgs, hArgs⟩ ← splitCommaList fp true argsNode "Data"
              match hTA : typeArgs with
              | [innerNode] =>
                  have : sizeOf innerNode < sizeOf argsNode := by
                    have h1 : sizeOf innerNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  pure (.data (← extractType fp innerNode true))
              | _ => fail fp "E_SYNTAX" "Data<...> requires exactly 1 type argument: 'Data<T>'." sp
            else if isIdentRaw "List" fnIdent then
              let ⟨typeArgs, hArgs⟩ ← splitCommaList fp true argsNode "List"
              match hTA : typeArgs with
              | [elemNode] =>
                  have : sizeOf elemNode < sizeOf argsNode := by
                    have h1 : sizeOf elemNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  pure (.list (← extractType fp elemNode allowMutable) true)
              | _ => fail fp "E_SYNTAX" "List<...> requires exactly 1 type argument: 'List<T>'." sp
            else if isIdentRaw "Refined" fnIdent then
              let ⟨typeArgs, hArgs⟩ ← splitCommaList fp true argsNode "Refined"
              match hTA : typeArgs with
              | [baseNode, ensNode] =>
                  have : sizeOf baseNode < sizeOf argsNode := by
                    have h1 : sizeOf baseNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  let baseTy ← extractType fp baseNode allowMutable
                  let ensPred? ← expectOptTypeQueryIdent fp ensNode "Refined<T, typeof ens>"
                  pure (.refined baseTy ensPred? none)
              | [baseNode, ensNode, reqNode] =>
                  have : sizeOf baseNode < sizeOf argsNode := by
                    have h1 : sizeOf baseNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  let baseTy ← extractType fp baseNode allowMutable
                  let ensPred? ← expectOptTypeQueryIdent fp ensNode "Refined<T, typeof ens | undefined, typeof req>"
                  let reqPred ← expectTypeQueryIdent fp reqNode "Refined<T, typeof ens | undefined, typeof req>"
                  pure (.refined baseTy ensPred? (some reqPred))
              | _ =>
                  fail fp "E_SYNTAX"
                    "Refined<...> requires 2 or 3 arguments: 'Refined<T, typeof ens>' or 'Refined<T, typeof ens | undefined, typeof req>'." sp
            else if isIdentRaw "Eff" fnIdent then
              let ⟨typeArgs, hArgs⟩ ← splitCommaList fp true argsNode "Eff"
              match hTA : typeArgs with
              | [capNode, retNode] =>
                  have : sizeOf capNode < sizeOf argsNode := by
                    have h1 : sizeOf capNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  have : sizeOf retNode < sizeOf argsNode := by
                    have h1 : sizeOf retNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  pure (.eff (← extractType fp capNode false) (← extractType fp retNode false))
              | _ =>
                  fail fp "E_SYNTAX" "Eff<...> requires exactly 2 type arguments: 'Eff<CapRow, RetTy>'." sp
            else if isIdentRaw "Capability" fnIdent then
              let ⟨typeArgs, hArgs⟩ ← splitCommaList fp true argsNode "Capability"
              match hTA : typeArgs with
              | [nameNode, argNode, resNode] =>
                  have : sizeOf nameNode < sizeOf argsNode := by
                    have h1 : sizeOf nameNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  have : sizeOf argNode < sizeOf argsNode := by
                    have h1 : sizeOf argNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  have : sizeOf resNode < sizeOf argsNode := by
                    have h1 : sizeOf resNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  pure (.capability (← extractType fp nameNode false)
                    (← extractType fp argNode false) (← extractType fp resNode false))
              | _ =>
                  fail fp "E_SYNTAX"
                    "Capability<...> requires exactly 3 type arguments: 'Capability<\"Name\", ArgTy, ResTy>'." sp
            else if isIdentRaw "Resource" fnIdent then
              let ⟨typeArgs, hArgs⟩ ← splitCommaList fp true argsNode "Resource"
              match hTA : typeArgs with
              | [nameNode, argNode, handleNode] =>
                  have : sizeOf nameNode < sizeOf argsNode := by
                    have h1 : sizeOf nameNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  have : sizeOf argNode < sizeOf argsNode := by
                    have h1 : sizeOf argNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  have : sizeOf handleNode < sizeOf argsNode := by
                    have h1 : sizeOf handleNode < sizeOf typeArgs := by rw [hTA]; simp; omega
                    omega
                  pure (.resource (← extractType fp nameNode false)
                    (← extractType fp argNode false) (← extractType fp handleNode false))
              | _ =>
                  fail fp "E_SYNTAX"
                    "Resource<...> requires exactly 3 type arguments: 'Resource<\"Name\", ArgTy, HandleTy>'." sp
            else
              fail fp "E_SYNTAX"
                "Generic type references are only supported for 'Data<T>', 'List<T>', 'Infer<typeof ...>', 'InferShape<typeof ...>', 'Refined<T, typeof ens | undefined, typeof req?>', 'Eff<Cap, A>', 'Capability<Cap, Arg, Res>', and 'Resource<Res, Arg, Handle>'." sp
        | "TypeOperator", [opTok, innerNode] => do
            guardSyntax (isTok "ReadonlyKeyword" "readonly" opTok)
              fp "Only 'readonly T[]' type operator is supported." sp
            match hInner : innerNode with
            | .branch "ArrayType" _ [elemNode, lb, rb] =>
                guardSyntax (isTok "OpenBracketToken" "[" lb && isTok "CloseBracketToken" "]" rb)
                  fp "Malformed 'readonly T[]' array type." sp
                have : sizeOf elemNode < sizeOf innerNode := by rw [hInner]; simp; omega
                pure (.list (← extractType fp elemNode allowMutable) false)
            | other =>
                fail fp "E_SYNTAX"
                  s!"'readonly' type operator is only supported on array types 'readonly T[]', got '{other.kind}'." other.span
        | "ArrayType", [elemNode, lb, rb] => do
            guardSyntax (isTok "OpenBracketToken" "[" lb && isTok "CloseBracketToken" "]" rb)
              fp "Malformed array type." sp
            if allowMutable then
              pure (.list (← extractType fp elemNode true) false)
            else
              fail fp "E_MUTABLE_ARRAY"
                "Mutable array type 'T[]' is forbidden; use 'List<T>', 'readonly T[]', or wrap with 'Data<...>'." sp
        | "FunctionType", [lp, paramsNode, rp, arrow, retNode] => do
            guardSyntax (isTok "OpenParenToken" "(" lp && isTok "CloseParenToken" ")" rp &&
              isTok "EqualsGreaterThanToken" "=>" arrow)
              fp "Malformed function type." sp
            let ⟨pNodes, hp⟩ ← splitCommaList fp true paramsNode "FunctionType"
            have : sizeOf pNodes < sizeOf (TsCstNode.branch "FunctionType" sp [lp, paramsNode, rp, arrow, retNode]) := by
              simp; omega
            let params ← extractFnTypeParams fp false pNodes
            let ret ← extractType fp retNode false
            pure (.fnType params ret)
        | "LiteralType", [litNode] => do
            pure (.strLit (← expectStringLit fp litNode "Literal type"))
        | "TypeLiteral", [l, membersNode, r] => do
            guardSyntax (isTok "OpenBraceToken" "{" l && isTok "CloseBraceToken" "}" r)
              fp "Malformed record type literal." sp
            let ⟨members, _⟩ ← expectSyntaxList fp membersNode "TypeLiteral"
            pure (.record (← extractTypeFields fp allowMutable members))
        | "UnionType", [unionListNode] => do
            let ⟨ucs, _⟩ ← expectSyntaxList fp unionListNode "UnionType"
            let ⟨body, _⟩ : { b : List TsCstNode // sizeOf b ≤ sizeOf ucs } :=
              match ucs with
              | bar :: rest => if isTok "BarToken" "|" bar then ⟨rest, by simp⟩ else ⟨bar :: rest, Nat.le_refl _⟩
              | [] => ⟨[], Nat.le_refl _⟩
            let ⟨members, _⟩ ← parseBarItems fp body
            pure (.union (← extractTypeList fp allowMutable members))
        | _, _ => fail fp "E_SYNTAX" s!"Unsupported type syntax ({k})." sp
    | other =>
        fail fp "E_SYNTAX" s!"Unsupported type syntax ({other.kind})." other.span
  termination_by sizeOf n

  private def extractFnTypeParams (fp : String) (allowMutable : Bool) :
      (ns : List TsCstNode) → ExtractM (List (String × RawType))
    | [] => pure []
    | p :: rest => do
        let param ← match p with
          | .branch "Parameter" psp [identNode, col, tyNode] => do
              guardSyntax (isTok "ColonToken" ":" col)
                fp "Function type parameters must be required 'name: Type' pairs." psp
              let pName ← expectIdent fp identNode "Function type parameter"
              guardSyntax (pName != "this") fp "Function type 'this' parameters are not allowed." psp
              pure (pName, ← extractType fp tyNode allowMutable)
          | other =>
              fail fp "E_SYNTAX"
                "Function type parameters must be required 'name: Type' pairs." other.span
        pure (param :: (← extractFnTypeParams fp allowMutable rest))
  termination_by ns => sizeOf ns

  private def extractTypeList (fp : String) (allowMutable : Bool) :
      (ns : List TsCstNode) → ExtractM (List RawType)
    | [] => pure []
    | t :: rest => do pure ((← extractType fp t allowMutable) :: (← extractTypeList fp allowMutable rest))
  termination_by ns => sizeOf ns

  private def extractTypeFields (fp : String) (allowMutable : Bool) :
      (ns : List TsCstNode) → ExtractM (List (String × RawType))
    | [] => pure []
    | m :: rest => do
        let field ← match m with
          | .branch "PropertySignature" msp [keyNode, col, tyNode] => do
              guardSyntax (allowMutable && isTok "ColonToken" ":" col)
                fp "Record types only allow required 'readonly key: Type' property signatures (or wrap with 'Data<...>')." msp
              pure (← expectPropKey fp keyNode "Record type property", ← extractType fp tyNode allowMutable)
          | .branch "PropertySignature" msp [a, b, c, d] => do
              if isTok "ColonToken" ":" b then
                guardSyntax (allowMutable && (isTok "SemicolonToken" ";" d || isTok "CommaToken" "," d))
                  fp "Record types only allow required 'readonly key: Type' property signatures (or wrap with 'Data<...>')." msp
                pure (← expectPropKey fp a "Record type property", ← extractType fp c allowMutable)
              else
                guardSyntax (isReadonlyModList a && isTok "ColonToken" ":" c)
                  fp "Record types only allow required 'readonly key: Type' property signatures." msp
                pure (← expectPropKey fp b "Record type property", ← extractType fp d allowMutable)
          | .branch "PropertySignature" msp [mods, keyNode, col, tyNode, term] => do
              guardSyntax (isReadonlyModList mods && isTok "ColonToken" ":" col &&
                (isTok "SemicolonToken" ";" term || isTok "CommaToken" "," term))
                fp "Record types only allow required 'readonly key: Type' property signatures." msp
              pure (← expectPropKey fp keyNode "Record type property", ← extractType fp tyNode allowMutable)
          | other =>
              fail fp "E_SYNTAX"
                "Record types only allow required 'readonly key: Type' property signatures." other.span
        pure (field :: (← extractTypeFields fp allowMutable rest))
  termination_by ns => sizeOf ns
end

/-! ### 2. Shape Extraction (`TsCstNode → RawShape`) -/

private def matchShapeMember? : TsCstNode → Option String
  | .branch "PropertyAccessExpression" _ [obj, dot, .leaf "Identifier" _ name none false] =>
      if isIdentRaw "Shape" obj && isTok "DotToken" "." dot && !name.isEmpty && !name.contains '\\' then
        some name
      else none
  | _ => none

mutual
  private def extractShape (fp : String) (n : TsCstNode) : ExtractM RawShape :=
    match n with
    | .leaf "Identifier" sp raw none false => do
        pure (.ref (← expectIdent fp (.leaf "Identifier" sp raw none false) "Shape reference"))
    | .branch k sp cs =>
        match k, cs with
        | "ParenthesizedExpression", [l, inner, r] => do
            guardSyntax (isTok "OpenParenToken" "(" l && isTok "CloseParenToken" ")" r)
              fp "Malformed parenthesized Shape expression." sp
            extractShape fp inner
        | "PropertyAccessExpression", _ =>
            match matchShapeMember? (.branch k sp cs) with
            | some "str"  => pure (.prim "string")
            | some "big"  => pure (.prim "bigint")
            | some "bool" => pure (.prim "boolean")
            | some other  => fail fp "E_SYNTAX" s!"Unsupported Shape primitive 'Shape.{other}'." sp
            | none => fail fp "E_SYNTAX" "Expected a static Shape descriptor (Shape.str/big/bool/enum/opt/secret/record/union)." sp
        | "CallExpression", [callee, lp, argsNode, rp] => do
            guardSyntax (isTok "OpenParenToken" "(" lp && isTok "CloseParenToken" ")" rp)
              fp "Expected a static Shape descriptor (Shape.str/big/bool/enum/opt/secret/record/union)." sp
            let some method := matchShapeMember? callee
              | fail fp "E_SYNTAX" "Expected a static Shape descriptor (Shape.str/big/bool/enum/opt/secret/record/union)." sp
            if method == "safeParse" then
              fail fp "E_SHAPE_OUTER_ONLY"
                "'Shape.safeParse(...)' is only allowed in outer JS/TS, never inside '*.sound.ts'." sp
            else
            let ⟨args, ha⟩ ← splitCommaList fp true argsNode s!"Shape.{method}"
            if method == "enumUnion" then
              if args.length < 2 then
                fail fp "E_UNSUPPORTED_UNION"
                  "Shape.enumUnion(...) requires at least 2 enum or literal Shape arguments." sp
              else
                have : sizeOf args < sizeOf (TsCstNode.branch "CallExpression" sp [callee, lp, argsNode, rp]) := by
                  simp; omega
                pure (.enumUnion (← extractShapeList fp args))
            else
            match hArgs : args with
            | [a] =>
                have hlt : sizeOf a < sizeOf args := by rw [hArgs]; simp; omega
                match method with
                | "literal" =>
                    let lit ← expectStringLit fp (unwrapParens a).1 "Shape.literal"
                    pure (.strLit lit)
                | "flags" =>
                    pure (.flags (← extractShape fp a))
                | "enum"   =>
                    let ⟨a', _⟩ := unwrapParens a
                    match a' with
                    | .branch "ArrayLiteralExpression" asp [lb, elsNode, rb] => do
                        guardSyntax (isTok "OpenBracketToken" "[" lb && isTok "CloseBracketToken" "]" rb)
                          fp "Shape.enum(...) requires an array literal of string literals." asp
                        let ⟨els, _⟩ ← splitCommaList fp true elsNode "Shape.enum"
                        let lits ← els.mapM fun el => expectStringLit fp (unwrapParens el).1 "Shape.enum literal"
                        pure (.strEnum lits)
                    | other => fail fp "E_SYNTAX" "Shape.enum(...) requires an array literal of string literals." other.span
                | "opt"    => pure (.opt (← extractShape fp a))
                | "list"   => pure (.list (← extractShape fp a))
                | "secret" => pure (.secret (← expectIdent fp (unwrapParens a).1 "Shape.secret"))
                | "record" =>
                    let ⟨a', ha'⟩ := unwrapParens a
                    match hA' : a' with
                    | .branch "ObjectLiteralExpression" _ [lb, propsNode, rb] => do
                        guardSyntax (isTok "OpenBraceToken" "{" lb && isTok "CloseBraceToken" "}" rb)
                          fp "Shape.record(...) requires an object literal." sp
                        let ⟨props, hp⟩ ← splitCommaList fp true propsNode "Shape.record"
                        have : sizeOf props < sizeOf argsNode := by
                          have h1 : sizeOf propsNode < sizeOf a' := by rw [hA']; simp; omega
                          omega
                        pure (.record (← extractShapeFields fp "Shape.record" props))
                    | other => fail fp "E_SYNTAX" "Shape.record(...) requires an object literal." other.span
                | "capRecord" =>
                    let ⟨a', ha'⟩ := unwrapParens a
                    match hA' : a' with
                    | .branch "ObjectLiteralExpression" _ [lb, propsNode, rb] => do
                        guardSyntax (isTok "OpenBraceToken" "{" lb && isTok "CloseBraceToken" "}" rb)
                          fp "Shape.capRecord(...) requires an object literal." sp
                        let ⟨props, hp⟩ ← splitCommaList fp true propsNode "Shape.capRecord"
                        have : sizeOf props < sizeOf argsNode := by
                          have h1 : sizeOf propsNode < sizeOf a' := by rw [hA']; simp; omega
                          omega
                        pure (.capRecord (← extractShapeFields fp "Shape.capRecord" props))
                    | other => fail fp "E_SYNTAX" "Shape.capRecord(...) requires an object literal." other.span
                | _ => fail fp "E_SYNTAX" s!"Unsupported Shape builder 'Shape.{method}(...)'." sp
            | [arg1, arg2] =>
                have hlt1 : sizeOf arg1 < sizeOf args := by rw [hArgs]; simp; omega
                have hlt2 : sizeOf arg2 < sizeOf args := by rw [hArgs]; simp; omega
                match method with
                | "union" =>
                    let disc ← expectStringLit fp (unwrapParens arg1).1 "Shape.union discriminant"
                    let ⟨v', hv'⟩ := unwrapParens arg2
                    match hV' : v' with
                    | .branch "ObjectLiteralExpression" _ [lb, propsNode, rb] => do
                        guardSyntax (isTok "OpenBraceToken" "{" lb && isTok "CloseBraceToken" "}" rb)
                          fp "Shape.union(...) requires an object literal of variant shapes." sp
                        let ⟨props, hp⟩ ← splitCommaList fp true propsNode "Shape.union"
                        have : sizeOf props < sizeOf argsNode := by
                          have h1 : sizeOf propsNode < sizeOf v' := by rw [hV']; simp; omega
                          omega
                        pure (.union disc (← extractShapeFields fp "Shape.union" props))
                    | other => fail fp "E_SYNTAX" "Shape.union(...) requires an object literal of variant shapes." other.span
                | "refined" =>
                    let innerShape ← extractShape fp arg1
                    let predIdent ← expectIdent fp (unwrapParens arg2).1 "Shape.refined predicate"
                    pure (.refined innerShape predIdent)
                | "cap" =>
                    let capName ← expectStringLit fp (unwrapParens arg1).1 "Shape.cap name"
                    let resShape ← extractShape fp arg2
                    pure (.cap capName resShape)
                | "res" =>
                    let resName ← expectStringLit fp (unwrapParens arg1).1 "Shape.res name"
                    let handleShape ← extractShape fp arg2
                    pure (.res resName handleShape)
                | _ => fail fp "E_SYNTAX" s!"Unsupported Shape builder 'Shape.{method}(...)'." sp
            | _ => fail fp "E_SYNTAX" s!"Unsupported Shape builder 'Shape.{method}(...)'." sp
        | _, _ =>
            fail fp "E_SYNTAX" "Expected a static Shape descriptor (Shape.str/big/bool/enum/opt/secret/record/union)." sp
    | other =>
        fail fp "E_SYNTAX" "Expected a static Shape descriptor (Shape.str/big/bool/enum/opt/secret/record/union)." other.span
  termination_by sizeOf n

  private def extractShapeList (fp : String) :
      (ns : List TsCstNode) → ExtractM (List RawShape)
    | [] => pure []
    | a :: rest => do pure ((← extractShape fp a) :: (← extractShapeList fp rest))
  termination_by ns => sizeOf ns

  private def extractShapeFields (fp ctx : String) :
      (ns : List TsCstNode) → ExtractM (List (String × RawShape))
    | [] => pure []
    | prop :: rest => do
        let field ← match prop with
          | .branch "PropertyAssignment" psp [keyNode, col, valNode] => do
              guardSyntax (isTok "ColonToken" ":" col)
                fp s!"{ctx}(...) only allows plain 'key: shape' fields." psp
              pure (← expectPropKey fp keyNode ctx, ← extractShape fp valNode)
          | other =>
              fail fp "E_SYNTAX" s!"{ctx}(...) only allows plain 'key: shape' fields." other.span
        pure (field :: (← extractShapeFields fp ctx rest))
  termination_by ns => sizeOf ns
end

/-! ### 3. Expression Extraction (`TsCstNode → RawExpr`) -/

private def binOpOfToken : TsCstNode → Option String
  | .leaf k _ r none false =>
      match k, r with
      | "AmpersandAmpersandToken", "&&"       => some "&&"
      | "BarBarToken", "||"                   => some "||"
      | "PlusToken", "+"                      => some "+"
      | "MinusToken", "-"                     => some "-"
      | "AsteriskToken", "*"                  => some "*"
      | "LessThanToken", "<"                  => some "<"
      | "LessThanEqualsToken", "<="           => some "<="
      | "GreaterThanToken", ">"               => some ">"
      | "GreaterThanEqualsToken", ">="        => some ">="
      | "EqualsEqualsEqualsToken", "==="      => some "==="
      | "ExclamationEqualsEqualsToken", "!==" => some "!=="
      | _, _ => none
  | _ => none

private def expectSwitchCaseLit (fp : String) (n : TsCstNode) : ExtractM String :=
  match (unwrapParens n).1 with
  | .leaf "StringLiteral" _ _ (some cooked) false => pure cooked
  | .leaf "NoSubstitutionTemplateLiteral" _ _ (some cooked) false => pure cooked
  | other =>
      fail fp "E_SWITCH_CASE_LIT"
        s!"Switch 'case' label must be a string literal, got '{other.kind}'." other.span

private def extractParam (fp : String) (requireType : Bool) (label : String) (p : TsCstNode) :
    ExtractM (String × Option RawType) :=
  let badParamMsg := s!"{label}: parameters must be plain required non-'this' identifiers (no '?', '...', defaults, or modifiers)."
  match p with
  | .branch "Parameter" sp [identNode] => do
      let name ← expectIdent fp identNode s!"{label} parameter"
      guardSyntax (name != "this") fp s!"{label}: TypeScript 'this' parameters are not allowed." sp
      guardSyntax (!requireType) fp s!"{label}: parameter '{name}' requires an explicit type annotation." sp
      pure (name, none)
  | .branch "Parameter" sp [identNode, col, tyNode] => do
      guardSyntax (isTok "ColonToken" ":" col) fp badParamMsg sp
      let name ← expectIdent fp identNode s!"{label} parameter"
      guardSyntax (name != "this") fp s!"{label}: TypeScript 'this' parameters are not allowed." sp
      pure (name, some (← extractType fp tyNode))
  | other => fail fp "E_SYNTAX" badParamMsg other.span

private def isLengthCmpOp (op : String) : Bool :=
  op == "===" || op == "!==" || op == "<" || op == "<=" || op == ">" || op == ">="

private def parseNonNegNatLit? (n : TsCstNode) : Option Int :=
  match (unwrapParens n).1 with
  | .leaf "NumericLiteral" _ raw none false =>
      let body := raw.toList
      if body.isEmpty || body.head? == some '_' || body.getLast? == some '_' ||
          hasAdjacentUnderscore body || !body.all (fun c => isAsciiDigit c || c == '_') then
        none
      else
        let digits := body.filter isAsciiDigit
        if digits.isEmpty || (digits.length > 1 && digits.head? == some '0') then none
        else some (Int.ofNat (digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0))
  | _ => none

private def matchLengthProp? (n : TsCstNode) : Option { t : TsCstNode // sizeOf t < sizeOf n } :=
  let ⟨u, hu⟩ := unwrapParens n
  match u, hu with
  | .branch "PropertyAccessExpression" sp [target, dot, propNode], hu =>
      if isTok "DotToken" "." dot && isIdentRaw "length" propNode then
        some ⟨target, by
          have h1 : sizeOf target < sizeOf (TsCstNode.branch "PropertyAccessExpression" sp [target, dot, propNode]) := by
            simp; omega
          omega⟩
      else none
  | _, _ => none

private def isUnlabeledBreak : TsCstNode → Bool
  | .branch "BreakStatement" _ cs =>
      match stripOptSemi cs with
      | [kw] => isTok "BreakKeyword" "break" kw
      | _    => false
  | _ => false

private def isTerminatingControlStmt : TsCstNode → Bool
  | .branch "SwitchStatement" _ _ => true
  | .branch "IfStatement" _ _     => true
  | .branch "Block" _ [_, .branch "SyntaxList" _ stmts, _] =>
      match stmts.getLast? with
      | some last => last.kind == "SwitchStatement" || last.kind == "IfStatement"
      | none      => false
  | _ => false

private def stripTrailingSwitchBreak : List TsCstNode → List TsCstNode
  | [] => []
  | [x] => [x]
  | [prev, last] =>
      if isTerminatingControlStmt prev && isUnlabeledBreak last then [prev]
      else [prev, last]
  | x :: y :: rest => x :: stripTrailingSwitchBreak (y :: rest)

private theorem sizeOf_stripTrailingSwitchBreak_le :
    ∀ (cs : List TsCstNode), sizeOf (stripTrailingSwitchBreak cs) ≤ sizeOf cs
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _
  | [prev, last] => by
      simp only [stripTrailingSwitchBreak]
      split <;> simp <;> omega
  | x :: y :: z :: rest => by
      have ih := sizeOf_stripTrailingSwitchBreak_le (y :: z :: rest)
      simp only [stripTrailingSwitchBreak, List.cons.sizeOf_spec] at ih ⊢
      omega

mutual
  private def extractExpr (fp : String) (n : TsCstNode) : ExtractM RawExpr :=
    match n with
    | .leaf k sp raw cooked? ill => do
        guardSyntax (!ill) fp s!"Ill-formed token ({k})." sp
        match k, cooked? with
        | "StringLiteral", some s | "NoSubstitutionTemplateLiteral", some s =>
            pure (.strLit s (toSpan sp))
        | "BigIntLiteral", none =>
            pure (.bigLit (← parseDecimalBigInt fp raw sp) (toSpan sp))
        | "TrueKeyword", none => do
            guardSyntax (raw == "true") fp "Malformed boolean literal." sp
            pure (.boolLit true (toSpan sp))
        | "FalseKeyword", none => do
            guardSyntax (raw == "false") fp "Malformed boolean literal." sp
            pure (.boolLit false (toSpan sp))
        | "Identifier", none => do
            let name ← expectIdent fp (.leaf k sp raw none false) "Expression"
            pure (if name == "undefined" then .undefLit (toSpan sp) else .var name (toSpan sp))
        | _, _ => fail fp "E_SYNTAX" s!"Unsupported expression ({k})." sp
    | .branch k sp cs =>
        match k, cs with
        | "ParenthesizedExpression", [l, inner, r] => do
            guardSyntax (isTok "OpenParenToken" "(" l && isTok "CloseParenToken" ")" r)
              fp "Malformed parenthesized expression." sp
            extractExpr fp inner
        | "YieldExpression", _ =>
            fail fp "E_EFF_UNSUPPORTED_STMT"
              "'yield' / 'yield*' is only allowed at statement level inside 'Eff.do(function* () { ... })' (as 'const x = yield* e;', 'yield* e;', or 'return yield* e;')." sp
        | "PrefixUnaryExpression", [opNode, operand] =>
            if isTok "ExclamationToken" "!" opNode then do
              pure (.un "!" (← extractExpr fp operand) (toSpan sp))
            else if isTok "MinusToken" "-" opNode then do
              pure (.un "-" (← extractExpr fp operand) (toSpan sp))
            else fail fp "E_SYNTAX" s!"Unsupported unary operator ({opNode.kind})." sp
        | "BinaryExpression", [lhs, opNode, rhs] =>
            match binOpOfToken opNode with
            | some op =>
                if isLengthCmpOp op then
                  match matchLengthProp? lhs, parseNonNegNatLit? rhs with
                  | some ⟨target, hT⟩, some k => do
                      have : sizeOf target < sizeOf lhs := hT
                      pure (.bin op (.listLen (← extractExpr fp target) (toSpan lhs.span))
                        (.bigLit k (toSpan rhs.span)) (toSpan sp))
                  | _, _ =>
                      match parseNonNegNatLit? lhs, matchLengthProp? rhs with
                      | some k, some ⟨target, hT⟩ => do
                          have : sizeOf target < sizeOf rhs := hT
                          pure (.bin op (.bigLit k (toSpan lhs.span))
                            (.listLen (← extractExpr fp target) (toSpan rhs.span)) (toSpan sp))
                      | _, _ => do pure (.bin op (← extractExpr fp lhs) (← extractExpr fp rhs) (toSpan sp))
                else do
                  pure (.bin op (← extractExpr fp lhs) (← extractExpr fp rhs) (toSpan sp))
            | none => fail fp "E_SYNTAX" s!"Unsupported binary operator ({opNode.kind})." sp
        | "ObjectLiteralExpression", [lb, propsNode, rb] => do
            guardSyntax (isTok "OpenBraceToken" "{" lb && isTok "CloseBraceToken" "}" rb)
              fp "Malformed object literal." sp
            let ⟨props, hProps⟩ ← splitCommaList fp true propsNode "ObjectLiteralExpression"
            match hP : props with
            | (.branch "SpreadAssignment" psp [dots, baseNode]) :: tail => do
                guardSyntax (isTok "DotDotDotToken" "..." dots) fp "Malformed object spread." psp
                if let some extraSp := tail.find? (fun p => p.kind == "SpreadAssignment") then
                  fail fp "E_SPREAD_UNSUPPORTED"
                    "Multiple object spreads in one object literal are not supported; use a single leading '{ ...rec, ... }'." extraSp.span
                else
                  have hBase : sizeOf baseNode < sizeOf (TsCstNode.branch "ObjectLiteralExpression" sp [lb, propsNode, rb]) := by
                    have h1 : sizeOf baseNode < sizeOf (TsCstNode.branch "SpreadAssignment" psp [dots, baseNode]) := by simp; omega
                    have h2 : sizeOf (TsCstNode.branch "SpreadAssignment" psp [dots, baseNode]) < sizeOf props := by rw [hP]; simp; omega
                    simp; omega
                  have hTail : sizeOf tail < sizeOf (TsCstNode.branch "ObjectLiteralExpression" sp [lb, propsNode, rb]) := by
                    have h2 : sizeOf tail < sizeOf props := by rw [hP]; simp; omega
                    simp; omega
                  pure (.objSpread (← extractExpr fp baseNode) (← extractObjFields fp tail) (toSpan sp))
            | (.branch "SpreadAssignment" psp _) :: _ =>
                fail fp "E_SYNTAX" "Malformed object spread." psp
            | _ =>
                if let some lateSp := props.find? (fun p => p.kind == "SpreadAssignment") then
                  fail fp "E_SPREAD_UNSUPPORTED"
                    "Object spread must appear first as '{ ...rec, field: value }'; trailing spreads are not supported." lateSp.span
                else
                  pure (.obj (← extractObjFields fp props) (toSpan sp))
        | "ArrayLiteralExpression", [lb, elsNode, rb] => do
            guardSyntax (isTok "OpenBracketToken" "[" lb && isTok "CloseBracketToken" "]" rb)
              fp "Malformed array literal." sp
            let ⟨els, _⟩ ← splitCommaList fp true elsNode "ArrayLiteralExpression"
            pure (.arrLit (← extractExprList fp els) (toSpan sp))
        | "PropertyAccessExpression", [target, dot, propNode] => do
            guardSyntax (isTok "DotToken" "." dot) fp "Optional chaining '?.' is not supported." sp
            let field ← expectIdent fp propNode "Property access"
            pure (.prop (← extractExpr fp target) field (toSpan sp))
        | "ElementAccessExpression", [target, lb, keyNode, rb] => do
            guardSyntax (isTok "OpenBracketToken" "[" lb && isTok "CloseBracketToken" "]" rb)
              fp "Optional or malformed element access is not supported." sp
            let field ← expectStringLit fp (unwrapParens keyNode).1
              "Dynamic element access is not supported; only static string-literal property access 'obj[\"key\"]'"
            pure (.prop (← extractExpr fp target) field (toSpan sp))
        | "ConditionalExpression", [cond, q, thn, col, els] => do
            guardSyntax (isTok "QuestionToken" "?" q && isTok "ColonToken" ":" col)
              fp "Malformed conditional expression." sp
            pure (.ite (← extractExpr fp cond) (← extractExpr fp thn) (← extractExpr fp els) (toSpan sp))
        | "CallExpression", [calleeRaw, lp, argsNode, rp] => do
            guardSyntax (isTok "OpenParenToken" "(" lp && isTok "CloseParenToken" ")" rp)
              fp "Optional or generic calls are not supported in v0.1." sp
            let ⟨argsNodes, ha⟩ ← splitCommaList fp true argsNode "CallExpression"
            let ⟨callee, hCallee⟩ := unwrapParens calleeRaw
            match hC : callee with
            | .branch "PropertyAccessExpression" _ [objNode, dot, methNode] => do
                guardSyntax (isTok "DotToken" "." dot) fp "Optional chaining '?.' is not supported." sp
                have hObj : sizeOf objNode < sizeOf calleeRaw := by
                  have h1 : sizeOf objNode < sizeOf callee := by rw [hC]; simp; omega
                  omega
                let meth ← expectIdent fp methNode "Method name"
                if isIdentRaw "Eff" objNode then
                  match meth, hA : argsNodes with
                  | "pure", [argNode] =>
                      have : sizeOf argNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf argNode < sizeOf argsNode := by omega
                      pure (.effPure (← extractExpr fp argNode) (toSpan sp))
                  | "fail", [argNode] =>
                      have : sizeOf argNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf argNode < sizeOf argsNode := by omega
                      pure (.effFail (← extractExpr fp argNode) (toSpan sp))
                  | "par", [e1Node, e2Node] =>
                      have : sizeOf e1Node < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf e2Node < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf e1Node < sizeOf argsNode := by omega
                      have : sizeOf e2Node < sizeOf argsNode := by omega
                      pure (.effPar (← extractExpr fp e1Node) (← extractExpr fp e2Node) (toSpan sp))
                  | "bind", [mNode, cbNode] =>
                      have : sizeOf mNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf cbNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf mNode < sizeOf argsNode := by omega
                      have : sizeOf cbNode < sizeOf argsNode := by omega
                      let mExpr ← extractExpr fp mNode
                      let ⟨cbUnw, hCbU⟩ := unwrapParens cbNode
                      have : sizeOf cbUnw < sizeOf argsNode := by omega
                      let (arrowParams, _, body) ← extractArrow fp "Eff.bind" cbUnw
                      match arrowParams with
                      | [(pName, pTy?)] => pure (.effBind mExpr pName pTy? body (toSpan sp))
                      | _ => fail fp "E_EFF_UNSUPPORTED_STMT" "Eff.bind callback must take exactly 1 parameter." sp
                  | "bracket", [resNode, argNode, cbNode] =>
                      have : sizeOf resNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf argNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf cbNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf resNode < sizeOf argsNode := by omega
                      have : sizeOf argNode < sizeOf argsNode := by omega
                      have : sizeOf cbNode < sizeOf argsNode := by omega
                      let resExpr ← extractExpr fp resNode
                      let argExpr ← extractExpr fp argNode
                      let ⟨cbUnw, hCbU⟩ := unwrapParens cbNode
                      have : sizeOf cbUnw < sizeOf argsNode := by omega
                      let (arrowParams, _, body) ← extractArrow fp "Eff.bracket" cbUnw
                      match arrowParams with
                      | [(hName, hTy?)] => pure (.effBracket resExpr argExpr hName hTy? body (toSpan sp))
                      | _ => fail fp "E_EFF_UNSUPPORTED_STMT" "Eff.bracket callback must take exactly 1 handle parameter." sp
                  | "forEach", [xsNode, cbNode] =>
                      have : sizeOf xsNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf cbNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf xsNode < sizeOf argsNode := by omega
                      have : sizeOf cbNode < sizeOf argsNode := by omega
                      let xsExpr ← extractExpr fp xsNode
                      let ⟨cbUnw, hCbU⟩ := unwrapParens cbNode
                      have : sizeOf cbUnw < sizeOf argsNode := by omega
                      let (arrowParams, _, body) ← extractArrow fp "Eff.forEach" cbUnw
                      match arrowParams with
                      | [(itemName, itemTy?)] => pure (.effForEach xsExpr itemName itemTy? body (toSpan sp))
                      | _ => fail fp "E_EFF_UNSUPPORTED_STMT" "Eff.forEach callback must take exactly 1 parameter." sp
                  | "do", [genNode] =>
                      have : sizeOf genNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      let ⟨genUnw, hGenU⟩ := unwrapParens genNode
                      match hG : genUnw with
                      | .branch "FunctionExpression" fsp [fnKw, star, flp, fparams, frp, blockNode] =>
                          if isTok "FunctionKeyword" "function" fnKw && isTok "AsteriskToken" "*" star &&
                              isTok "OpenParenToken" "(" flp && isTok "CloseParenToken" ")" frp then
                            let ⟨ps, _⟩ ← splitCommaList fp true fparams "Eff.do"
                            if !ps.isEmpty then
                              fail fp "E_EFF_UNSUPPORTED_STMT" "Eff.do generator function must take 0 parameters: 'function* () { ... }'." fsp
                            else
                              have : sizeOf blockNode < sizeOf genUnw := by rw [hG]; simp; omega
                              have : sizeOf blockNode < sizeOf argsNode := by omega
                              pure (.effDo (← extractBlock fp true blockNode) (toSpan sp))
                          else
                            fail fp "E_EFF_UNSUPPORTED_STMT" "Eff.do(...) requires a 0-arg generator 'function* () { ... }'." fsp
                      | other =>
                          fail fp "E_EFF_UNSUPPORTED_STMT"
                            s!"Eff.do(...) requires a 0-arg generator 'function* () \{ ... }', got '{other.kind}'." other.span
                  | "run", _ | "runTraced", _ | "capability", _ | "resource", _ =>
                      pure (.effForbidden meth (toSpan sp))
                  | _, _ =>
                      fail fp "E_EFF_UNSUPPORTED_STMT" s!"Unsupported or malformed 'Eff.{meth}(...)' call." sp
                else if isIdentRaw "Shape" objNode && meth == "safeParse" then
                  fail fp "E_SHAPE_OUTER_ONLY"
                    "'Shape.safeParse(...)' is only allowed in outer JS/TS, never inside '*.sound.ts'." sp
                else if meth == "map" then
                  match hA : argsNodes with
                  | [cbNode] =>
                      have : sizeOf cbNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      let ⟨cbUnw, hCbU⟩ := unwrapParens cbNode
                      have : sizeOf cbUnw < sizeOf argsNode := by omega
                      let targetExpr ← extractExpr fp objNode
                      let (arrowParams, retTy?, body) ← extractArrow fp ".map" cbUnw
                      match arrowParams with
                      | [(pName, pTy?)] => pure (.listMap targetExpr pName pTy? retTy? body (toSpan sp))
                      | _ => fail fp "E_SYNTAX" ".map callback must take exactly 1 parameter." sp
                  | _ => fail fp "E_SYNTAX" ".map(...) requires exactly 1 arrow callback argument." sp
                else if meth == "filter" then
                  match hA : argsNodes with
                  | [cbNode] =>
                      have : sizeOf cbNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      let ⟨cbUnw, hCbU⟩ := unwrapParens cbNode
                      have : sizeOf cbUnw < sizeOf argsNode := by omega
                      let targetExpr ← extractExpr fp objNode
                      let (arrowParams, retTy?, body) ← extractArrow fp ".filter" cbUnw
                      match arrowParams with
                      | [(pName, pTy?)] => pure (.listFilter targetExpr pName pTy? retTy? body (toSpan sp))
                      | _ => fail fp "E_SYNTAX" ".filter callback must take exactly 1 parameter." sp
                  | _ => fail fp "E_SYNTAX" ".filter(...) requires exactly 1 arrow callback argument." sp
                else if meth == "some" then
                  match hA : argsNodes with
                  | [cbNode] =>
                      have : sizeOf cbNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      let ⟨cbUnw, hCbU⟩ := unwrapParens cbNode
                      have : sizeOf cbUnw < sizeOf argsNode := by omega
                      let targetExpr ← extractExpr fp objNode
                      let (arrowParams, retTy?, body) ← extractArrow fp ".some" cbUnw
                      match arrowParams with
                      | [(pName, pTy?)] => pure (.listSome targetExpr pName pTy? retTy? body (toSpan sp))
                      | _ => fail fp "E_SYNTAX" ".some callback must take exactly 1 parameter." sp
                  | _ => fail fp "E_SYNTAX" ".some(...) requires exactly 1 arrow callback argument." sp
                else if meth == "every" then
                  match hA : argsNodes with
                  | [cbNode] =>
                      have : sizeOf cbNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      let ⟨cbUnw, hCbU⟩ := unwrapParens cbNode
                      have : sizeOf cbUnw < sizeOf argsNode := by omega
                      let targetExpr ← extractExpr fp objNode
                      let (arrowParams, retTy?, body) ← extractArrow fp ".every" cbUnw
                      match arrowParams with
                      | [(pName, pTy?)] => pure (.listEvery targetExpr pName pTy? retTy? body (toSpan sp))
                      | _ => fail fp "E_SYNTAX" ".every callback must take exactly 1 parameter." sp
                  | _ => fail fp "E_SYNTAX" ".every(...) requires exactly 1 arrow callback argument." sp
                else if meth == "includes" then
                  match hA : argsNodes with
                  | [argNode] =>
                      have : sizeOf argNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf argNode < sizeOf argsNode := by omega
                      pure (.listIncludes (← extractExpr fp objNode) (← extractExpr fp argNode) (toSpan sp))
                  | _ => fail fp "E_SYNTAX" ".includes(...) requires exactly 1 search argument." sp
                else if meth == "reduce" then
                  match hA : argsNodes with
                  | [cbNode, initNode] =>
                      have : sizeOf cbNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf initNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      let ⟨cbUnw, hCbU⟩ := unwrapParens cbNode
                      have : sizeOf cbUnw < sizeOf argsNode := by omega
                      have : sizeOf initNode < sizeOf argsNode := by omega
                      let targetExpr ← extractExpr fp objNode
                      let (arrowParams, retTy?, body) ← extractArrow fp ".reduce" cbUnw
                      let initExpr ← extractExpr fp initNode
                      match arrowParams with
                      | [(accName, accTy?), (itemName, itemTy?)] =>
                          pure (.listReduce targetExpr accName accTy? itemName itemTy? retTy? body initExpr (toSpan sp))
                      | _ => fail fp "E_SYNTAX" ".reduce callback must take exactly 2 parameters '(acc, item) => ...'." sp
                  | _ =>
                      fail fp "E_SYNTAX"
                        ".reduce(...) requires an arrow callback and a mandatory initial value: 'xs.reduce((acc, item) => ..., init)'." sp
                else if meth == "startsWith" then
                  match hA : argsNodes with
                  | [prefNode] =>
                      have : sizeOf prefNode < sizeOf argsNodes := by rw [hA]; simp; omega
                      have : sizeOf prefNode < sizeOf argsNode := by omega
                      pure (.strStartsWith (← extractExpr fp objNode) (← extractExpr fp prefNode) (toSpan sp))
                  | _ => fail fp "E_SYNTAX" ".startsWith(...) requires exactly 1 prefix argument." sp
                else
                  let bName ← expectIdent fp objNode "Method receiver"
                  if meth == "wrap" then
                    match hA : argsNodes with
                    | [argNode] =>
                        have : sizeOf argNode < sizeOf argsNodes := by rw [hA]; simp; omega
                        have : sizeOf argNode < sizeOf argsNode := by omega
                        pure (.wrap bName (← extractExpr fp argNode) (toSpan sp))
                    | _ => fail fp "E_SYNTAX" s!"Method call '{bName}.{meth}(...)' is not supported in v0.1." sp
                  else if meth == "unwrap" then
                    match hA : argsNodes with
                    | [argNode] =>
                        have : sizeOf argNode < sizeOf argsNodes := by rw [hA]; simp; omega
                        have : sizeOf argNode < sizeOf argsNode := by omega
                        pure (.unwrap bName (← extractExpr fp argNode) (toSpan sp))
                    | _ => fail fp "E_SYNTAX" s!"Method call '{bName}.{meth}(...)' is not supported in v0.1." sp
                  else if meth == "trySeal" || meth == "seal" then
                    fail fp "E_SYNTAX" s!"Method call '{bName}.{meth}(...)' is not supported in v0.1." sp
                  else
                    pure (.methodCall bName meth (← extractExprList fp argsNodes) (toSpan sp))
            | .leaf "Identifier" _ _ none false => do
                let fnName ← expectIdent fp callee "Call target"
                if fnName == "BigInt" then
                  match hA : argsNodes with
                  | [argNode] =>
                      match matchLengthProp? argNode with
                      | some ⟨target, hT⟩ =>
                          have hArg : sizeOf argNode < sizeOf argsNodes := by rw [hA]; simp; omega
                          have : sizeOf target < sizeOf argsNode := by omega
                          pure (.listLen (← extractExpr fp target) (toSpan sp))
                      | none =>
                          fail fp "E_SYNTAX" "BigInt(...) is only supported as 'BigInt(xs.length)'." sp
                  | _ => fail fp "E_SYNTAX" "BigInt(...) is only supported as 'BigInt(xs.length)'." sp
                else
                  guardSyntax (fnName != "contract") fp
                    "contract(...) has been removed; use 'Refined<T, typeof ens, typeof req?>' instead." sp
                  pure (.call fnName (← extractExprList fp argsNodes) (toSpan sp))
            | _ => fail fp "E_SYNTAX" "Only direct calls to named functions, capabilities, or Brand/Opaque .wrap/.unwrap are supported." sp
        | "CallExpression", _ =>
            fail fp "E_SYNTAX" "Optional or generic calls are not supported in v0.1." sp
        | _, _ => fail fp "E_SYNTAX" s!"Unsupported expression ({k})." sp
  termination_by sizeOf n

  private def extractExprList (fp : String) : (ns : List TsCstNode) → ExtractM (List RawExpr)
    | [] => pure []
    | e :: rest => do pure ((← extractExpr fp e) :: (← extractExprList fp rest))
  termination_by ns => sizeOf ns

  private def extractObjFields (fp : String) :
      (ns : List TsCstNode) → ExtractM (List (String × RawExpr))
    | [] => pure []
    | prop :: rest => do
        let field ← match prop with
          | .branch "PropertyAssignment" psp [keyNode, col, valNode] => do
              guardSyntax (isTok "ColonToken" ":" col) fp "Malformed object property assignment." psp
              pure (← expectPropKey fp keyNode "Object property", ← extractExpr fp valNode)
          | .branch "ShorthandPropertyAssignment" psp [identNode] => do
              let name ← expectIdent fp identNode "Shorthand property"
              pure (name, .var name (toSpan psp))
          | other =>
              fail fp "E_SYNTAX"
                "Object spreads, getters, methods, and computed keys are not supported." other.span
        pure (field :: (← extractObjFields fp rest))
  termination_by ns => sizeOf ns

  private def extractBlock (fp : String) (inEffDo : Bool) (n : TsCstNode) : ExtractM (List RawStmt) :=
    match n with
    | .branch "Block" sp [lb, stmtsNode, rb] => do
        guardSyntax (isTok "OpenBraceToken" "{" lb && isTok "CloseBraceToken" "}" rb)
          fp "Malformed block statement." sp
        let ⟨stmts, _⟩ ← expectSyntaxList fp stmtsNode "Block"
        extractStmtList fp inEffDo stmts
    | other =>
        fail fp "E_SYNTAX" ("Expected block '{ ... }', got '" ++ other.kind ++ "'.") other.span
  termination_by sizeOf n

  private def extractStmtList (fp : String) (inEffDo : Bool) : (ns : List TsCstNode) → ExtractM (List RawStmt)
    | [] => pure []
    | st :: rest => do pure ((← extractStmt fp inEffDo st) :: (← extractStmtList fp inEffDo rest))
  termination_by ns => sizeOf ns

  private def extractSwitchClauses (fp : String) (inEffDo : Bool) (pending : List String) (pendingSp : TsSpan)
      (seenDefault : Bool) : (clauses : List TsCstNode) → ExtractM (List RawSwitchCase)
    | [] =>
        if !pending.isEmpty then
          fail fp "E_SWITCH_FALLTHROUGH"
            "Trailing empty 'case' clause in 'switch' statement is not allowed." pendingSp
        else
          pure []
    | clause :: rest => do
        match hC : clause with
        | .branch "CaseClause" csp [caseKw, exprNode, col, stmtsNode] => do
            guardSyntax (isTok "CaseKeyword" "case" caseKw && isTok "ColonToken" ":" col)
              fp "Malformed 'case' clause in 'switch' statement." csp
            if seenDefault then
              fail fp "E_SWITCH_SYNTAX"
                "'default:' clause must be the last clause in a 'switch' statement." csp
            let lit ← expectSwitchCaseLit fp exprNode
            let ⟨rawStmts, hS⟩ ← expectSyntaxList fp stmtsNode "CaseClause"
            let trimmed := stripTrailingSwitchBreak rawStmts
            have hTrim : sizeOf trimmed ≤ sizeOf rawStmts := sizeOf_stripTrailingSwitchBreak_le rawStmts
            match hTr : trimmed with
            | [] =>
                let nextSp := if pending.isEmpty then csp else pendingSp
                extractSwitchClauses fp inEffDo (lit :: pending) nextSp false rest
            | [.branch "Block" bsp [lb, bStmtsNode, rb]] =>
                guardSyntax (isTok "OpenBraceToken" "{" lb && isTok "CloseBraceToken" "}" rb)
                  fp "Malformed block statement." bsp
                let ⟨bStmts, hBS⟩ ← expectSyntaxList fp bStmtsNode "Block"
                let bTrim := stripTrailingSwitchBreak bStmts
                have hBTrim : sizeOf bTrim ≤ sizeOf bStmts := sizeOf_stripTrailingSwitchBreak_le bStmts
                have : sizeOf bTrim < sizeOf (clause :: rest) := by
                  have h1 : sizeOf bStmtsNode < sizeOf trimmed := by rw [hTr]; simp; omega
                  have h2 : sizeOf stmtsNode < sizeOf clause := by rw [hC]; simp; omega
                  have h3 : sizeOf clause < sizeOf (clause :: rest) := by simp; omega
                  omega
                let body ← extractStmtList fp inEffDo bTrim
                if body.isEmpty then
                  fail fp "E_SWITCH_FALLTHROUGH"
                    "Empty block in 'switch' case clause is not allowed (fallthrough is forbidden)." bsp
                let caseSp := if pending.isEmpty then csp else pendingSp
                let tail ← extractSwitchClauses fp inEffDo [] csp false rest
                pure ({ labels := (lit :: pending).reverse, stmts := body, span := toSpan caseSp } :: tail)
            | [.branch "Block" bsp _] =>
                fail fp "E_SYNTAX" "Malformed block statement." bsp
            | _ =>
                have : sizeOf trimmed < sizeOf (clause :: rest) := by
                  have h2 : sizeOf stmtsNode < sizeOf clause := by rw [hC]; simp; omega
                  simp; omega
                let body ← extractStmtList fp inEffDo trimmed
                let caseSp := if pending.isEmpty then csp else pendingSp
                let tail ← extractSwitchClauses fp inEffDo [] csp false rest
                pure ({ labels := (lit :: pending).reverse, stmts := body, span := toSpan caseSp } :: tail)
        | .branch "DefaultClause" dsp [defKw, col, stmtsNode] => do
            guardSyntax (isTok "DefaultKeyword" "default" defKw && isTok "ColonToken" ":" col)
              fp "Malformed 'default' clause in 'switch' statement." dsp
            if seenDefault then
              fail fp "E_SWITCH_SYNTAX"
                "Duplicate 'default:' clause in 'switch' statement." dsp
            if !pending.isEmpty then
              fail fp "E_SWITCH_FALLTHROUGH"
                "Switch 'case' clause cannot fall through into 'default:'." pendingSp
            let ⟨rawStmts, hS⟩ ← expectSyntaxList fp stmtsNode "DefaultClause"
            let trimmed := stripTrailingSwitchBreak rawStmts
            have hTrim : sizeOf trimmed ≤ sizeOf rawStmts := sizeOf_stripTrailingSwitchBreak_le rawStmts
            match hTr : trimmed with
            | [] =>
                fail fp "E_SWITCH_FALLTHROUGH"
                  "Empty 'default:' clause in 'switch' statement is not allowed." dsp
            | [.branch "Block" bsp [lb, bStmtsNode, rb]] =>
                guardSyntax (isTok "OpenBraceToken" "{" lb && isTok "CloseBraceToken" "}" rb)
                  fp "Malformed block statement." bsp
                let ⟨bStmts, hBS⟩ ← expectSyntaxList fp bStmtsNode "Block"
                let bTrim := stripTrailingSwitchBreak bStmts
                have hBTrim : sizeOf bTrim ≤ sizeOf bStmts := sizeOf_stripTrailingSwitchBreak_le bStmts
                have : sizeOf bTrim < sizeOf (clause :: rest) := by
                  have h1 : sizeOf bStmtsNode < sizeOf trimmed := by rw [hTr]; simp; omega
                  have h2 : sizeOf stmtsNode < sizeOf clause := by rw [hC]; simp; omega
                  have h3 : sizeOf clause < sizeOf (clause :: rest) := by simp; omega
                  omega
                let body ← extractStmtList fp inEffDo bTrim
                if body.isEmpty then
                  fail fp "E_SWITCH_FALLTHROUGH"
                    "Empty block in 'default:' clause is not allowed." bsp
                let tail ← extractSwitchClauses fp inEffDo [] dsp true rest
                pure ({ labels := [], stmts := body, span := toSpan dsp } :: tail)
            | [.branch "Block" bsp _] =>
                fail fp "E_SYNTAX" "Malformed block statement." bsp
            | _ =>
                have : sizeOf trimmed < sizeOf (clause :: rest) := by
                  have h2 : sizeOf stmtsNode < sizeOf clause := by rw [hC]; simp; omega
                  simp; omega
                let body ← extractStmtList fp inEffDo trimmed
                let tail ← extractSwitchClauses fp inEffDo [] dsp true rest
                pure ({ labels := [], stmts := body, span := toSpan dsp } :: tail)
        | other =>
            fail fp "E_SWITCH_SYNTAX"
              s!"Expected 'case' or 'default' clause in 'switch' statement, got '{other.kind}'." other.span
  termination_by clauses => sizeOf clauses

  private def extractStmt (fp : String) (inEffDo : Bool) (st : TsCstNode) : ExtractM RawStmt :=
    match st with
    | .branch k sp cs =>
        match k, cs with
        | "VariableStatement", cs =>
            have hStrip := sizeOf_stripOptSemi_le cs
            match hCs : stripOptSemi cs with
            | [.branch "VariableDeclarationList" _
                [kw, .branch "SyntaxList" _ [.branch "VariableDeclaration" _ dcs]]] => do
                if !isTok "ConstKeyword" "const" kw then
                  if inEffDo then
                    fail fp "E_EFF_UNSUPPORTED_STMT"
                      "Only 'const' bindings are allowed inside 'Eff.do' ('let'/'var' are forbidden)." sp
                  else
                    fail fp "E_SYNTAX" "Only single unmodified 'const' bindings are supported." sp
                else
                  let extractInit (nameNode : TsCstNode) (ty? : Option RawType) (initNode : TsCstNode)
                      (hLt : sizeOf initNode < 1 + sizeOf "VariableStatement" + sizeOf sp + sizeOf cs) : ExtractM RawStmt := do
                    let name ← expectIdent fp nameNode "const declaration"
                    let ⟨initUnw, hU⟩ := unwrapParens initNode
                    match hY : initUnw with
                    | .branch "YieldExpression" ysp [yKw, star, effNode] =>
                        if inEffDo && isTok "YieldKeyword" "yield" yKw && isTok "AsteriskToken" "*" star then
                          have : sizeOf effNode < 1 + sizeOf "VariableStatement" + sizeOf sp + sizeOf cs := by
                            have h1 : sizeOf effNode < sizeOf initUnw := by rw [hY]; simp; omega
                            omega
                          pure (.constYield name ty? (← extractExpr fp effNode) (toSpan sp))
                        else
                          fail fp "E_EFF_UNSUPPORTED_STMT"
                            "Only 'yield* effExpr' is allowed inside 'Eff.do' (bare 'yield' is forbidden)." ysp
                    | .branch "YieldExpression" ysp _ =>
                        fail fp "E_EFF_UNSUPPORTED_STMT"
                          "Only 'yield* effExpr' is allowed inside 'Eff.do' (bare 'yield' is forbidden)." ysp
                    | _ =>
                        pure (.constDecl name ty? (← extractExpr fp initNode) (toSpan sp))
                  match hD : dcs with
                  | [nameNode, eq, initNode] => do
                      guardSyntax (isTok "EqualsToken" "=" eq)
                        fp "'const' requires a plain identifier and initializer." sp
                      have hLt : sizeOf initNode < 1 + sizeOf "VariableStatement" + sizeOf sp + sizeOf cs := by
                        have h1 : sizeOf initNode < sizeOf dcs := by rw [hD]; simp; omega
                        have h2 : sizeOf dcs < sizeOf (stripOptSemi cs) := by rw [hCs]; simp; omega
                        omega
                      extractInit nameNode none initNode hLt
                  | [nameNode, col, tyNode, eq, initNode] => do
                      guardSyntax (isTok "ColonToken" ":" col && isTok "EqualsToken" "=" eq)
                        fp "'const' requires a plain identifier and initializer." sp
                      have hLt : sizeOf initNode < 1 + sizeOf "VariableStatement" + sizeOf sp + sizeOf cs := by
                        have h1 : sizeOf initNode < sizeOf dcs := by rw [hD]; simp; omega
                        have h2 : sizeOf dcs < sizeOf (stripOptSemi cs) := by rw [hCs]; simp; omega
                        omega
                      extractInit nameNode (some (← extractType fp tyNode)) initNode hLt
                  | _ => fail fp "E_SYNTAX" "'const' requires a plain identifier and initializer." sp
            | _ =>
                if inEffDo then
                  fail fp "E_EFF_UNSUPPORTED_STMT"
                    "Only single unmodified 'const' bindings are allowed inside 'Eff.do'." sp
                else
                  fail fp "E_SYNTAX" "Only single unmodified 'const' bindings are supported." sp
        | "ExpressionStatement", cs =>
            have hStrip := sizeOf_stripOptSemi_le cs
            match hCs : stripOptSemi cs with
            | [exprNode] => do
                let ⟨exprUnw, hU⟩ := unwrapParens exprNode
                match hY : exprUnw with
                | .branch "YieldExpression" ysp [yKw, star, effNode] =>
                    if inEffDo && isTok "YieldKeyword" "yield" yKw && isTok "AsteriskToken" "*" star then
                      have : sizeOf effNode < 1 + sizeOf "ExpressionStatement" + sizeOf sp + sizeOf cs := by
                        have h1 : sizeOf effNode < sizeOf exprUnw := by rw [hY]; simp; omega
                        have h2 : sizeOf exprNode < sizeOf (stripOptSemi cs) := by rw [hCs]; simp; omega
                        omega
                      pure (.yieldStmt (← extractExpr fp effNode) (toSpan sp))
                    else
                      fail fp "E_EFF_UNSUPPORTED_STMT"
                        "Only 'yield* effExpr;' is allowed as an expression statement inside 'Eff.do'." ysp
                | .branch "YieldExpression" ysp _ =>
                    fail fp "E_EFF_UNSUPPORTED_STMT"
                      "Bare 'yield' without '*' is forbidden inside 'Eff.do'; use 'yield* effExpr'." ysp
                | _ =>
                    if inEffDo then
                      fail fp "E_EFF_UNSUPPORTED_STMT"
                        "Only 'yield* effExpr;' expression statements are allowed inside 'Eff.do'." sp
                    else
                      fail fp "E_SYNTAX" "Unsupported statement (ExpressionStatement)." sp
            | _ =>
                if inEffDo then
                  fail fp "E_EFF_UNSUPPORTED_STMT" "Unsupported statement inside 'Eff.do'." sp
                else
                  fail fp "E_SYNTAX" "Unsupported statement (ExpressionStatement)." sp
        | "IfStatement", [ifKw, lp, condNode, rp, thnNode] => do
            guardSyntax (isTok "IfKeyword" "if" ifKw && isTok "OpenParenToken" "(" lp && isTok "CloseParenToken" ")" rp)
              fp "Malformed 'if' statement." sp
            pure (.ifStmt (← extractExpr fp condNode) (← extractBlock fp inEffDo thnNode) [] (toSpan sp))
        | "IfStatement", [ifKw, lp, condNode, rp, thnNode, elseKw, elsNode] => do
            guardSyntax (isTok "IfKeyword" "if" ifKw && isTok "OpenParenToken" "(" lp &&
              isTok "CloseParenToken" ")" rp && isTok "ElseKeyword" "else" elseKw)
              fp "Malformed 'if/else' statement." sp
            let cond ← extractExpr fp condNode
            let thn ← extractBlock fp inEffDo thnNode
            let els ←
              if elsNode.kind == "Block" then extractBlock fp inEffDo elsNode
              else if elsNode.kind == "IfStatement" then do pure [← extractStmt fp inEffDo elsNode]
              else fail fp "E_SYNTAX" "'else' body must be a block or 'else if'." elsNode.span
            pure (.ifStmt cond thn els (toSpan sp))
        | "SwitchStatement", [swKw, lp, scrutNode, rp, caseBlockNode] => do
            guardSyntax (isTok "SwitchKeyword" "switch" swKw &&
              isTok "OpenParenToken" "(" lp && isTok "CloseParenToken" ")" rp)
              fp "Malformed 'switch' statement." sp
            let scrut ← extractExpr fp scrutNode
            match hCB : caseBlockNode with
            | .branch "CaseBlock" _ [lb, clausesNode, rb] => do
                guardSyntax (isTok "OpenBraceToken" "{" lb && isTok "CloseBraceToken" "}" rb)
                  fp "Malformed 'switch' case block." caseBlockNode.span
                let ⟨clauseNodes, hClauses⟩ ← expectSyntaxList fp clausesNode "SwitchStatement"
                if clauseNodes.isEmpty then
                  fail fp "E_SWITCH_EMPTY" "Empty 'switch' statement is not allowed." sp
                else
                  have : sizeOf clauseNodes <
                      sizeOf (TsCstNode.branch "SwitchStatement" sp [swKw, lp, scrutNode, rp, caseBlockNode]) := by
                    have h1 : sizeOf clausesNode < sizeOf caseBlockNode := by rw [hCB]; simp; omega
                    simp; omega
                  let cases ← extractSwitchClauses fp inEffDo [] sp false clauseNodes
                  pure (.switchStmt scrut cases (toSpan sp))
            | _ => fail fp "E_SYNTAX" "Malformed 'switch' case block." caseBlockNode.span
        | "BreakStatement", _ =>
            fail fp "E_SWITCH_BREAK"
              "'break' statements are not supported in SoundTS; return directly from every 'switch' branch." sp
        | "ReturnStatement", cs =>
            have hStrip := sizeOf_stripOptSemi_le cs
            match hCs : stripOptSemi cs with
            | [retKw, exprNode] => do
                guardSyntax (isTok "ReturnKeyword" "return" retKw) fp "Malformed return statement." sp
                let ⟨exprUnw, hU⟩ := unwrapParens exprNode
                match hY : exprUnw with
                | .branch "YieldExpression" ysp [yKw, star, effNode] =>
                    if inEffDo && isTok "YieldKeyword" "yield" yKw && isTok "AsteriskToken" "*" star then
                      have : sizeOf effNode < 1 + sizeOf "ReturnStatement" + sizeOf sp + sizeOf cs := by
                        have h1 : sizeOf effNode < sizeOf exprUnw := by rw [hY]; simp; omega
                        have h2 : sizeOf exprNode < sizeOf (stripOptSemi cs) := by rw [hCs]; simp; omega
                        omega
                      pure (.retYield (← extractExpr fp effNode) (toSpan sp))
                    else
                      fail fp "E_EFF_UNSUPPORTED_STMT"
                        "Only 'return yield* effExpr;' is allowed inside 'Eff.do' (bare 'yield' is forbidden)." ysp
                | .branch "YieldExpression" ysp _ =>
                    fail fp "E_EFF_UNSUPPORTED_STMT"
                      "Bare 'yield' without '*' is forbidden inside 'Eff.do'; use 'return yield* effExpr;'." ysp
                | _ =>
                    have : sizeOf exprNode < 1 + sizeOf "ReturnStatement" + sizeOf sp + sizeOf cs := by
                      have h2 : sizeOf exprNode < sizeOf (stripOptSemi cs) := by rw [hCs]; simp; omega
                      omega
                    pure (.ret (← extractExpr fp exprNode) (toSpan sp))
            | [retKw] => do
                guardSyntax (isTok "ReturnKeyword" "return" retKw) fp "Malformed return statement." sp
                fail fp "E_SYNTAX" "Bare 'return;' is not allowed; return a value." sp
            | _ => fail fp "E_SYNTAX" "Malformed return statement." sp
        | "ForStatement", _ | "ForInStatement", _ | "ForOfStatement", _
        | "WhileStatement", _ | "DoStatement", _
        | "TryStatement", _ | "ThrowStatement", _ =>
            if inEffDo then
              fail fp "E_EFF_UNSUPPORTED_STMT" s!"Statement '{k}' is forbidden inside 'Eff.do'." sp
            else
              fail fp "E_SYNTAX" s!"Unsupported statement ({k})." sp
        | _, _ =>
            if inEffDo then
              fail fp "E_EFF_UNSUPPORTED_STMT" s!"Unsupported statement ({k}) inside 'Eff.do'." sp
            else
              fail fp "E_SYNTAX" s!"Unsupported statement ({k})." sp
    | other =>
        if inEffDo then
          fail fp "E_EFF_UNSUPPORTED_STMT" s!"Unsupported statement ({other.kind}) inside 'Eff.do'." other.span
        else
          fail fp "E_SYNTAX" s!"Unsupported statement ({other.kind})." other.span
  termination_by sizeOf st

  private def extractArrow (fp label : String) (n : TsCstNode) :
      ExtractM (List (String × Option RawType) × Option RawType × List RawStmt) :=
    match n with
    | .branch "ArrowFunction" sp [paramsNode, arrow, bodyNode] => do
        guardSyntax (isTok "EqualsGreaterThanToken" "=>" arrow) fp s!"{label}: malformed arrow function." sp
        let ⟨pNodes, _⟩ ← splitCommaList fp true paramsNode label
        let ps ← pNodes.mapM (extractParam fp false label)
        let body ← if bodyNode.kind == "Block" then extractBlock fp false bodyNode
          else do pure [.ret (← extractExpr fp bodyNode) (toSpan bodyNode.span)]
        pure (ps, none, body)
    | .branch "ArrowFunction" sp [lp, paramsNode, rp, arrow, bodyNode] => do
        guardSyntax (isTok "OpenParenToken" "(" lp && isTok "CloseParenToken" ")" rp &&
          isTok "EqualsGreaterThanToken" "=>" arrow) fp s!"{label}: malformed arrow function." sp
        let ⟨pNodes, _⟩ ← splitCommaList fp true paramsNode label
        let ps ← pNodes.mapM (extractParam fp false label)
        let body ← if bodyNode.kind == "Block" then extractBlock fp false bodyNode
          else do pure [.ret (← extractExpr fp bodyNode) (toSpan bodyNode.span)]
        pure (ps, none, body)
    | .branch "ArrowFunction" sp [lp, paramsNode, rp, col, retTyNode, arrow, bodyNode] => do
        guardSyntax (isTok "OpenParenToken" "(" lp && isTok "CloseParenToken" ")" rp &&
          isTok "ColonToken" ":" col && isTok "EqualsGreaterThanToken" "=>" arrow)
          fp s!"{label}: malformed arrow function." sp
        let ⟨pNodes, _⟩ ← splitCommaList fp true paramsNode label
        let ps ← pNodes.mapM (extractParam fp false label)
        let rTy ← extractType fp retTyNode
        let body ← if bodyNode.kind == "Block" then extractBlock fp false bodyNode
          else do pure [.ret (← extractExpr fp bodyNode) (toSpan bodyNode.span)]
        pure (ps, some rTy, body)
    | other =>
        fail fp "E_SYNTAX"
          s!"{label}: expected non-async, non-generic arrow function, got '{other.kind}'." other.span
  termination_by sizeOf n
end

/-! ### 5. Top-Level Imports & Declarations -/

private def extractImportSpecifier (fp : String) (clauseTypeOnly : Bool) (n : TsCstNode) :
    ExtractM (Bool × RawImportName) :=
  match n with
  | .branch "ImportSpecifier" _ [ident] => do
      let name ← expectIdent fp ident "Import specifier"
      pure (false, { imported := name, localName := name })
  | .branch "ImportSpecifier" sp [impNode, asKw, locNode] => do
      guardSyntax (isTok "AsKeyword" "as" asKw) fp "Malformed import specifier." sp
      pure (false, { imported := ← expectIdent fp impNode "Import specifier",
                     localName := ← expectIdent fp locNode "Import alias" })
  | .branch "ImportSpecifier" sp [typeKw, ident] => do
      guardSyntax (isTok "TypeKeyword" "type" typeKw) fp "Malformed import specifier." sp
      guardSyntax (!clauseTypeOnly) fp "Redundant 'type' modifier inside 'import type'." sp
      let name ← expectIdent fp ident "Type import specifier"
      pure (true, { imported := name, localName := name })
  | .branch "ImportSpecifier" sp [typeKw, impNode, asKw, locNode] => do
      guardSyntax (isTok "TypeKeyword" "type" typeKw && isTok "AsKeyword" "as" asKw)
        fp "Malformed import specifier." sp
      guardSyntax (!clauseTypeOnly) fp "Redundant 'type' modifier inside 'import type'." sp
      pure (true, { imported := ← expectIdent fp impNode "Type import specifier",
                    localName := ← expectIdent fp locNode "Type import alias" })
  | other => fail fp "E_SYNTAX" s!"Unsupported import specifier ({other.kind})." other.span

private def extractNamedImports (fp spec resolvedMod kind : String) (sp : TsSpan)
    (clauseTypeOnly : Bool) (specsNode : TsCstNode) : ExtractM (List RawImport) := do
  let ⟨specNodes, _⟩ ← splitCommaList fp true specsNode "NamedImports"
  guardSyntax (!specNodes.isEmpty) fp "Empty import specifier list 'import {}' is not allowed." sp
  let items ← specNodes.mapM (extractImportSpecifier fp clauseTypeOnly)
  if clauseTypeOnly then
    pure [{ specifier := spec, resolvedMod, kind, names := items.map (·.2),
            typeOnly := true, isNamespace := false, span := toSpan sp }]
  else
    let valueNames := (items.filter (fun p => !p.1)).map (·.2)
    let typeNames := (items.filter (fun p => p.1)).map (·.2)
    guardSyntax (!valueNames.isEmpty) fp
      "All-type named import 'import { type ... }' is forbidden (leaves runtime side-effect import in Node); use 'import type { ... }' instead."
      sp
    let valImp : RawImport := {
      specifier := spec, resolvedMod, kind, names := valueNames,
      typeOnly := false, isNamespace := false, span := toSpan sp
    }
    if typeNames.isEmpty then pure [valImp]
    else pure [valImp, {
      specifier := spec, resolvedMod, kind, names := typeNames,
      typeOnly := true, isNamespace := false, span := toSpan sp
    }]

private def extractImport (fp : String) (sp : TsSpan) (cs : List TsCstNode) :
    ExtractM (List RawImport) :=
  match stripOptSemi cs with
  | [impKw, .branch "ImportClause" _ clauseKids, fromKw, specNode] => do
      guardSyntax (isTok "ImportKeyword" "import" impKw && isTok "FromKeyword" "from" fromKw)
        fp "Malformed import declaration." sp
      let spec ← expectStringLit fp specNode "Import specifier"
      let (kind, resolvedMod) := resolveImportTarget fp spec
      let (clauseTypeOnly, binding) ← match clauseKids with
        | [b] => pure (false, b)
        | [typeKw, b] => do
            guardSyntax (isTok "TypeKeyword" "type" typeKw) fp "Malformed import clause." sp
            pure (true, b)
        | _ => fail fp "E_SYNTAX" "Only named imports (`import { ... }` / `import type { ... }`) are supported in v0.1." sp
      match binding with
      | .branch "NamespaceImport" _ [star, asKw, locNode] => do
          guardSyntax (isTok "AsteriskToken" "*" star && isTok "AsKeyword" "as" asKw)
            fp "Malformed namespace import." sp
          let _ ← expectIdent fp locNode "Namespace import"
          pure [{ specifier := spec, resolvedMod, kind, names := [],
                  typeOnly := clauseTypeOnly, isNamespace := true, span := toSpan sp }]
      | .branch "NamedImports" _ [lb, specsNode, rb] => do
          guardSyntax (isTok "OpenBraceToken" "{" lb && isTok "CloseBraceToken" "}" rb)
            fp "Malformed named import." sp
          extractNamedImports fp spec resolvedMod kind sp clauseTypeOnly specsNode
      | _ => fail fp "E_SYNTAX" "Only named imports (`import { ... }` / `import type { ... }`) are supported in v0.1." sp
  | _ =>
      fail fp "E_SYNTAX"
        "Unsupported import declaration (side-effect imports and import attributes 'with { ... }' are forbidden)." sp

private def isEffRawRet : RawType → Bool
  | .eff _ _    => true
  | .data inner => isEffRawRet inner
  | _           => false

private def zipBoundaryParamsAux :
    List RawShape → List (String × Option RawType) → List RawParam
  | [], ps => ps.map fun (pName, pTy?) => { name := pName, ty? := pTy?, shape? := none }
  | sh :: shs, (pName, pTy?) :: ps =>
      { name := pName, ty? := pTy?, shape? := some sh } :: zipBoundaryParamsAux shs ps
  | _ :: _, [] => []

private def zipBoundaryParams (fp : String) (sp : TsSpan) (allowTrailing : Bool)
    (shs : List RawShape) (ps : List (String × Option RawType)) : ExtractM (List RawParam) :=
  if shs.length == ps.length || (allowTrailing && shs.length ≤ ps.length) then
    pure (zipBoundaryParamsAux shs ps)
  else
    fail fp "E_SYNTAX" s!"boundary(...) has {shs.length} shape(s) but {ps.length} parameter(s)." sp

private def zipTypedArrowParams (fp : String) (sp : TsSpan) :
    List (String × RawType) → List (String × Option RawType) → ExtractM (List RawParam)
  | [], [] => pure []
  | (_, lhsTy) :: ls, (pName, rhsTy?) :: rs => do
      pure ({ name := pName, ty? := some lhsTy, rhsTy? := rhsTy?, shape? := none } ::
        (← zipTypedArrowParams fp sp ls rs))
  | ls, rs =>
      fail fp "E_SYNTAX"
        s!"Function type has {ls.length} parameter(s), but arrow initializer has {rs.length}." sp

private def zipTypedBoundaryParamsAux :
    List (String × RawType) → List RawShape → List (String × Option RawType) → List RawParam
  | (_, lhsTy) :: ls, sh :: shs, (pName, rhsTy?) :: rs =>
      { name := pName, ty? := some lhsTy, rhsTy? := rhsTy?, shape? := some sh } ::
        zipTypedBoundaryParamsAux ls shs rs
  | (_, lhsTy) :: ls, [], (pName, rhsTy?) :: rs =>
      { name := pName, ty? := some lhsTy, rhsTy? := rhsTy?, shape? := none } ::
        zipTypedBoundaryParamsAux ls [] rs
  | _, _, _ => []

private def zipTypedBoundaryParams (fp : String) (sp : TsSpan) (allowTrailing : Bool)
    (ls : List (String × RawType)) (shs : List RawShape) (rs : List (String × Option RawType)) :
    ExtractM (List RawParam) :=
  if ls.length == rs.length && (shs.length == ls.length || (allowTrailing && shs.length ≤ ls.length)) then
    pure (zipTypedBoundaryParamsAux ls shs rs)
  else
    fail fp "E_SYNTAX"
      s!"boundary(...) arity mismatch: type has {ls.length}, shapes has {shs.length}, arrow has {rs.length} parameter(s)." sp

private def isShapeExpr (n : TsCstNode) : Bool :=
  match (unwrapParens n).1 with
  | .branch "PropertyAccessExpression" _ _ => (matchShapeMember? (unwrapParens n).1).isSome
  | .branch "CallExpression" _ (callee :: _) =>
      match matchShapeMember? (unwrapParens callee).1 with
      | some "safeParse" => false
      | some _           => true
      | none             => false
  | _ => false

private def isReservedBuilderCall (n : TsCstNode) : Bool :=
  match (unwrapParens n).1 with
  | .branch "CallExpression" _ (callee :: _) =>
      let c := (unwrapParens callee).1
      isIdentRaw "Brand" c || isIdentRaw "Opaque" c || isIdentRaw "Secret" c ||
      isIdentRaw "boundary" c || isIdentRaw "contract" c || isIdentRaw "Sealed" c
  | _ => false

private def isBoundaryCall (n : TsCstNode) : Bool :=
  match (unwrapParens n).1 with
  | .branch "CallExpression" _ (callee :: _) => isIdentRaw "boundary" (unwrapParens callee).1
  | _ => false

private def extractBoundaryParts (fp : String) (sp : TsSpan) (initNode : TsCstNode) :
    ExtractM (List RawShape × List (String × Option RawType) × Option RawType × List RawStmt) :=
  match (unwrapParens initNode).1 with
  | .branch "CallExpression" _ [callee, lp, argsNode, rp] => do
      guardSyntax (isIdentRaw "boundary" (unwrapParens callee).1 &&
        isTok "OpenParenToken" "(" lp && isTok "CloseParenToken" ")" rp)
        fp "Malformed boundary(...) call (generics and '?.' are forbidden)." sp
      let ⟨args, _⟩ ← splitCommaList fp true argsNode "boundary"
      match args with
      | [shapesArg, fnArg] => do
          let shapes ← match (unwrapParens shapesArg).1 with
            | .branch "ArrayLiteralExpression" asp [lb, elsNode, rb] => do
                guardSyntax (isTok "OpenBracketToken" "[" lb && isTok "CloseBracketToken" "]" rb)
                  fp "boundary(...) first argument must be an array literal of Shapes." asp
                let ⟨els, _⟩ ← splitCommaList fp true elsNode "boundary shapes"
                els.mapM (extractShape fp)
            | other => fail fp "E_SYNTAX" "boundary(...) first argument must be an array literal of Shapes." other.span
          let fnNode := (unwrapParens fnArg).1
          guardSyntax (!isReservedBuilderCall fnNode)
            fp "Nested boundary(...) wrappers are not supported." fnNode.span
          let (arrowParams, retTy?, body) ← extractArrow fp "boundary" fnNode
          pure (shapes, arrowParams, retTy?, body)
      | _ => fail fp "E_SYNTAX" "boundary(...) requires exactly 2 arguments: ([shapes...], fn)." sp
  | _ => fail fp "E_SYNTAX" "Malformed boundary(...) call." sp

private def extractBuilderDecl (fp name : String) (exported : Bool) (sp : TsSpan)
    (initNode : TsCstNode) : ExtractM RawDecl :=
  let unwrapped := (unwrapParens initNode).1
  if isShapeExpr unwrapped then do
    pure (.shapeDecl exported name (← extractShape fp unwrapped) (toSpan sp))
  else match unwrapped with
  | .branch "ArrowFunction" _ _ => do
      let (arrowParams, retTy?, body) ← extractArrow fp s!"const {name}" (unwrapParens initNode).1
      let params ← arrowParams.mapM fun (pName, pTy?) => do
        match pTy? with
        | some ty => pure ({ name := pName, ty? := some ty, shape? := none : RawParam })
        | none =>
            fail fp "E_SYNTAX" s!"Arrow function '{name}': parameter '{pName}' requires an explicit type annotation." sp
      let some retTy := retTy?
        | fail fp "E_SYNTAX" s!"Arrow function '{name}' requires an explicit return type annotation." sp
      pure (.fnDecl exported false name params retTy body (toSpan sp) none none)
  | .branch "CallExpression" _ [callee, lp, argsNode, rp] => do
      guardSyntax (isTok "OpenParenToken" "(" lp && isTok "CloseParenToken" ")" rp)
        fp "Malformed Brand/Opaque/Secret/boundary declaration (generics and '?.' are forbidden)." sp
      if isIdentRaw "Brand" callee then
        let ⟨args, _⟩ ← splitCommaList fp true argsNode "Brand"
        match args with
        | [tagArg, shapeArg] => do
            pure (.brandDecl false exported name (← expectStringLit fp (unwrapParens tagArg).1 "Brand tag")
              (← extractShape fp shapeArg) (toSpan sp))
        | _ => fail fp "E_SYNTAX" "Brand(...) requires exactly 2 arguments: (tag, shape)." sp
      else if isIdentRaw "Opaque" callee then
        let ⟨args, _⟩ ← splitCommaList fp true argsNode "Opaque"
        match args with
        | [tagArg, shapeArg] => do
            pure (.brandDecl true exported name (← expectStringLit fp (unwrapParens tagArg).1 "Opaque tag")
              (← extractShape fp shapeArg) (toSpan sp))
        | _ => fail fp "E_SYNTAX" "Opaque(...) requires exactly 2 arguments: (tag, shape)." sp
      else if isIdentRaw "Secret" callee then
        let ⟨args, _⟩ ← splitCommaList fp true argsNode "Secret"
        match args with
        | [tagArg, shapeArg] => do
            pure (.secretDecl exported name (← expectStringLit fp (unwrapParens tagArg).1 "Secret tag")
              (← extractShape fp shapeArg) (toSpan sp))
        | _ => fail fp "E_SYNTAX" "Secret(...) requires exactly 2 arguments: (tag, shape)." sp
      else if isIdentRaw "boundary" callee then
        let (shapes, arrowParams, retTy?, body) ← extractBoundaryParts fp sp initNode
        let some retTy := retTy?
          | fail fp "E_SYNTAX" "boundary(...) arrow function requires an explicit return type annotation." sp
        pure (.fnDecl exported true name
          (← zipBoundaryParams fp sp (isEffRawRet retTy) shapes arrowParams)
          retTy body (toSpan sp) none none)
      else if isIdentRaw "contract" callee then
        fail fp "E_SYNTAX" "contract(...) has been removed; use 'Refined<T, typeof ens, typeof req?>' instead." sp
      else if isIdentRaw "Sealed" callee then
        fail fp "E_SYNTAX" "Legacy 'Sealed(...)' is not supported; use 'Brand(tag, shape)' or 'Opaque(tag, shape)'." sp
      else
        match (unwrapParens callee).1 with
        | .branch "PropertyAccessExpression" _ [objNode, dot, methNode] =>
            if isIdentRaw "Eff" objNode && isTok "DotToken" "." dot then
              let meth ← expectIdent fp methNode "Eff method"
              fail fp "E_EFF_UNSUPPORTED_STMT"
                s!"'Eff.{meth}(...)' is forbidden as an untyped top-level builder inside '*.sound.ts'." sp
            else if isIdentRaw "Shape" objNode && isTok "DotToken" "." dot then
              let meth ← expectIdent fp methNode "Shape method"
              if meth == "safeParse" then
                fail fp "E_SHAPE_OUTER_ONLY"
                  "'Shape.safeParse(...)' is only allowed in outer JS/TS, never inside '*.sound.ts'." sp
              else
                fail fp "E_SYNTAX" s!"Top-level const '{name}' requires an explicit type annotation." sp
            else
              fail fp "E_SYNTAX" s!"Top-level const '{name}' requires an explicit type annotation." sp
        | _ =>
            fail fp "E_SYNTAX" s!"Top-level const '{name}' requires an explicit type annotation." sp
  | _ =>
      if isReservedBuilderCall initNode then
        fail fp "E_SYNTAX" "Malformed Brand/Opaque/Secret/boundary declaration (generics and '?.' are forbidden)." sp
      else
        fail fp "E_SYNTAX" s!"Top-level const '{name}' requires an explicit type annotation." sp

private def extractTopFnFromLhs (fp name : String) (exported : Bool) (sp : TsSpan)
    (lhsParams : List (String × RawType)) (lhsRet : RawType)
    (fnRef? : Option (Option String × Option String)) (initNode : TsCstNode) : ExtractM RawDecl := do
  let unwrapped := (unwrapParens initNode).1
  if isBoundaryCall initNode then
    let (shapes, arrowParams, arrowRetTy?, body) ← extractBoundaryParts fp sp initNode
    let merged ← zipTypedBoundaryParams fp sp (isEffRawRet lhsRet) lhsParams shapes arrowParams
    pure (.fnDecl exported true name merged lhsRet body (toSpan sp) fnRef? arrowRetTy?)
  else if unwrapped.kind == "ArrowFunction" then
    let (arrowParams, arrowRetTy?, body) ← extractArrow fp s!"const {name}" unwrapped
    let merged ← zipTypedArrowParams fp sp lhsParams arrowParams
    pure (.fnDecl exported false name merged lhsRet body (toSpan sp) fnRef? arrowRetTy?)
  else
    fail fp "E_SYNTAX"
      s!"Function-typed top-level const '{name}' requires an arrow function or boundary(...) initializer." sp

private def extractTopConst (fp : String) (exported : Bool) (sp : TsSpan) (cs : List TsCstNode) :
    ExtractM RawDecl :=
  match cs with
  | [.branch "VariableDeclarationList" _
      [kw, .branch "SyntaxList" _ [.branch "VariableDeclaration" _ dcs]]] => do
      guardSyntax (isTok "ConstKeyword" "const" kw)
        fp "Top-level variables must be single 'const' declarations." sp
      match dcs with
      | [nameNode, eq, initNode] => do
          guardSyntax (isTok "EqualsToken" "=" eq)
            fp "Top-level 'const' requires a plain identifier and initializer." sp
          extractBuilderDecl fp (← expectIdent fp nameNode "Top-level const") exported sp initNode
      | [nameNode, col, tyNode, eq, initNode] => do
          guardSyntax (isTok "ColonToken" ":" col && isTok "EqualsToken" "=" eq)
            fp "Top-level 'const' requires a plain identifier and initializer." sp
          let name ← expectIdent fp nameNode "Top-level const"
          let lhsTy ← extractType fp tyNode
          match lhsTy with
          | .refined (.fnType lhsParams lhsRet) ensPred? reqPred? =>
              extractTopFnFromLhs fp name exported sp lhsParams lhsRet (some (ensPred?, reqPred?)) initNode
          | .fnType lhsParams lhsRet =>
              extractTopFnFromLhs fp name exported sp lhsParams lhsRet none initNode
          | _ => do
              guardSyntax (!isReservedBuilderCall initNode && !isShapeExpr initNode)
                fp "Brand/Opaque/Secret/Shape/boundary declarations cannot have a non-function type annotation on the variable." sp
              pure (.valDecl exported name lhsTy (← extractExpr fp initNode) (toSpan sp))
      | _ => fail fp "E_SYNTAX" "Top-level 'const' requires a plain identifier and initializer." sp
  | _ => fail fp "E_SYNTAX" "Top-level variables must be single 'const' declarations." sp

private def extractTopStmt (fp : String) (st : TsCstNode) :
    ExtractM (List RawImport × List RawDecl) :=
  match st with
  | .branch "ImportDeclaration" sp cs => do
      pure (← extractImport fp sp cs, [])
  | .branch "TypeAliasDeclaration" sp cs => do
      let (exported, rest) ← splitExportMod fp (stripOptSemi cs)
      match rest with
      | [typeKw, nameNode, eq, tyNode] => do
          guardSyntax (isTok "TypeKeyword" "type" typeKw && isTok "EqualsToken" "=" eq)
            fp "Generic or malformed type alias declarations are not supported in v0.1." sp
          pure ([], [.typeAlias exported (← expectIdent fp nameNode "Type alias")
            (← extractType fp tyNode) (toSpan sp)])
      | _ => fail fp "E_SYNTAX" "Generic or malformed type alias declarations are not supported in v0.1." sp
  | .branch "FunctionDeclaration" sp cs => do
      let (exported, rest) ← splitExportMod fp cs
      match rest with
      | [fnKw, nameNode, lp, paramsNode, rp, col, retTyNode, bodyNode] => do
          guardSyntax (isTok "FunctionKeyword" "function" fnKw && isTok "OpenParenToken" "(" lp &&
            isTok "CloseParenToken" ")" rp && isTok "ColonToken" ":" col)
            fp "Function declarations must be named, non-async, non-generic, non-generator, with explicit return type and block body." sp
          let name ← expectIdent fp nameNode "Function declaration"
          let ⟨pNodes, _⟩ ← splitCommaList fp true paramsNode "Function declaration"
          let params := (← pNodes.mapM (extractParam fp true "Function")).map fun (n, ty?) =>
            { name := n, ty? := ty?, shape? := none : RawParam }
          pure ([], [.fnDecl exported false name params (← extractType fp retTyNode)
            (← extractBlock fp false bodyNode) (toSpan sp) none none])
      | _ =>
          fail fp "E_SYNTAX"
            "Function declarations must be named, non-async, non-generic, non-generator, with explicit return type and block body." sp
  | .branch "VariableStatement" sp cs => do
      let (exported, rest) ← splitExportMod fp (stripOptSemi cs)
      pure ([], [← extractTopConst fp exported sp rest])
  | other => fail fp "E_SYNTAX" s!"Unsupported top-level declaration ({other.kind})." other.span

private def extractTopStmts (fp : String) :
    List TsCstNode → ExtractM (List RawImport × List RawDecl)
  | [] => pure ([], [])
  | st :: rest => do
      let (i1, d1) ← extractTopStmt fp st
      let (i2, d2) ← extractTopStmts fp rest
      pure (i1 ++ i2, d1 ++ d2)

def extractFile (f : TsFileSnapshot) : ExtractM RawFile := do
  guardSyntax (!f.illFormedSource) f.filePath "Source file contains lone UTF-16 surrogate." {}
  if !f.parseErrors.isEmpty then
    .error (f.parseErrors.map fun e => {
      filePath := f.filePath
      code := "E_SYNTAX"
      message := s!"TypeScript syntax error: {e.message}"
      span := toSpan e.span
    })
  match verifyLeavesSpellSource f with
  | .error msg => fail f.filePath "E_SYNTAX" msg {}
  | .ok () => pure ()
  match f.root? with
  | some (.branch "SourceFile" _ [stmtsNode, eofNode]) => do
      guardSyntax (isTok "EndOfFileToken" "" eofNode)
        f.filePath s!"Expected EndOfFileToken at end of SourceFile, got '{eofNode.kind}'." eofNode.span
      let ⟨stmts, _⟩ ← expectSyntaxList f.filePath stmtsNode "SourceFile"
      let (imports, decls) ← extractTopStmts f.filePath stmts
      pure { modName := normalizeModName f.filePath, filePath := f.filePath, imports, decls }
  | some other => fail f.filePath "E_SYNTAX" s!"Expected SourceFile CST root, got '{other.kind}'." other.span
  | none => fail f.filePath "E_SYNTAX" "Missing CST root in file snapshot." {}

def extractProject (proj : TsProjectSnapshot) : ExtractM RawProject := do
  pure { files := ← proj.files.mapM extractFile }

end SoundTs
