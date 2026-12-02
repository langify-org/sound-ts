// Ultra-thin TypeScript Compiler API bridge to Lean 4's `sound-ts-kernel`.
// ZERO SoundTS policy or AST classification logic lives here:
// it mechanically dumps every `ts.Node` via a single `ts.forEachChild` recursion
// plus exact `TypeChecker` facts into JSON for Lean's whitelist elaborator.

import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";

export interface SpanIR {
  readonly line: number;
  readonly col: number;
}

export interface RawTypeMeta {
  readonly typeText: string;
  readonly isArray: boolean;
  readonly hasArrayLike: boolean;
  readonly isString: boolean;
  readonly hasStringLike: boolean;
  readonly isNumber: boolean;
  readonly isPrimitiveEq: boolean;
  readonly isUndefinedOrNull: boolean;
  readonly hasTypeParam: boolean;
  readonly isFunction: boolean;
  readonly isEffect: boolean;
  readonly isFinite: boolean;
  readonly ownProps: readonly string[];
  readonly rangeBounds?: readonly [number, number];
  readonly brandBounds?: readonly [number, number];
  readonly soundTsSymbol: string;
}

export interface RawTsNode {
  readonly kind: string;
  readonly text: string;
  readonly line: number;
  readonly col: number;
  readonly flags: readonly string[];
  readonly op: string;
  readonly resolvedImport: string;
  readonly resolvedImportKind: string;
  readonly typeMeta?: RawTypeMeta;
  readonly children: readonly RawTsNode[];
}

export interface RawTsFile {
  readonly filePath: string;
  readonly sigFilePath: string;
  readonly isSoundFile: boolean;
  readonly isTargetFile: boolean;
  readonly waivers: readonly string[];
  readonly root: RawTsNode;
}

export interface DiagnosticIR {
  readonly filePath: string;
  readonly code: string;
  readonly message: string;
  readonly span: SpanIR;
}

export interface ExportedTypeSigIR {
  readonly name: string;
  readonly typeParamDecl: string;
  readonly typeParamArgs: string;
}

export interface GeneratedSigIR {
  readonly sourceFilePath: string;
  readonly sigFilePath: string;
  readonly content: string;
  readonly isTargetFile: boolean;
  readonly exportedTypes: readonly ExportedTypeSigIR[];
}

export interface ModuleAxiomsIR {
  readonly filePath: string;
  readonly platform: string;
  readonly testingAxioms: readonly string[];
  readonly externalAxioms: readonly string[];
  readonly mutantWaivers: readonly string[];
}

export interface CheckResponseIR {
  readonly ok: boolean;
  readonly diagnostics: readonly DiagnosticIR[];
  readonly sigFiles: readonly GeneratedSigIR[];
  readonly axioms: readonly ModuleAxiomsIR[];
}

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const defaultKernelPath = path.resolve(__dirname, "../../../formal/.lake/build/bin/sound-ts-kernel");
const runtimeNormPath = safeRealPath(path.resolve(__dirname, "./runtime.ts"));

const FINITE_CARDINALITY_LIMIT = 1024;
const FORBIDDEN_PROTO_PROPS = new Set([
  "constructor",
  "prototype",
  "__proto__",
  "call",
  "apply",
  "bind",
  "toString",
  "valueOf",
  "hasOwnProperty",
  "isPrototypeOf",
  "propertyIsEnumerable",
]);

function safeRealPath(p: string): string {
  try {
    return fs.realpathSync(p);
  } catch {
    return path.resolve(p);
  }
}

export function resolveKernelPath(): string {
  const candidate = process.env["SOUND_TS_KERNEL"] ?? defaultKernelPath;
  if (!fs.existsSync(candidate)) {
    throw new Error(`Lean kernel binary not found at ${candidate}. Run 'pnpm run build:kernel'.`);
  }
  return candidate;
}

export function invokeKernel<TRes>(request: unknown): TRes {
  const stdout = execFileSync(resolveKernelPath(), [], {
    input: JSON.stringify(request),
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
  });
  return JSON.parse(stdout) as TRes;
}

function isInternalPropName(name: string): boolean {
  return name.startsWith("__") || name.startsWith("__@");
}

function isBrandOrMarkerType(t: ts.Type): boolean {
  const symName = t.getSymbol()?.getName();
  if (symName === "SealedNominalMarker") return true;
  if (t.flags & ts.TypeFlags.Object) {
    const props = t.getProperties();
    if (
      props.length > 0 &&
      props.every((p) => p.name.includes("SEALED_BRAND") || p.name.includes("RANGE_META") || p.name === "__soundts_nominal")
    ) {
      return true;
    }
  }
  return false;
}

function isSingleArrayOrTuple(checker: ts.TypeChecker, type: ts.Type): boolean {
  if (checker.isArrayType(type) || checker.isTupleType(type) || type.getSymbol()?.getName() === "ReadonlyArray") {
    return true;
  }
  if (type.isIntersection()) return type.types.some((m) => isSingleArrayOrTuple(checker, m));
  return false;
}

function isAllArrayLike(checker: ts.TypeChecker, type: ts.Type): boolean {
  if (type.isUnion()) return type.types.length > 0 && type.types.every((m) => isAllArrayLike(checker, m));
  return isSingleArrayOrTuple(checker, type);
}

function hasAnyArrayLike(checker: ts.TypeChecker, type: ts.Type): boolean {
  if (type.isUnion()) return type.types.some((m) => hasAnyArrayLike(checker, m));
  return isSingleArrayOrTuple(checker, type);
}

function isStringType(type: ts.Type): boolean {
  if (type.flags & ts.TypeFlags.StringLike) return true;
  if (type.isIntersection()) return type.types.some(isStringType);
  if (type.isUnion()) return type.types.length > 0 && type.types.every(isStringType);
  return false;
}

function hasStringLikeType(type: ts.Type): boolean {
  if (type.flags & ts.TypeFlags.StringLike) return true;
  if (type.isIntersection()) return type.types.some(hasStringLikeType);
  if (type.isUnion()) return type.types.some(hasStringLikeType);
  return false;
}

function isNumberType(type: ts.Type): boolean {
  if (type.flags & ts.TypeFlags.NumberLike) return true;
  if (type.isIntersection()) return type.types.some(isNumberType);
  if (type.isUnion()) return type.types.length > 0 && type.types.every(isNumberType);
  return false;
}

function isUndefinedOrNullType(type: ts.Type): boolean {
  if (type.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Null)) return true;
  if (type.isUnion()) return type.types.length > 0 && type.types.every(isUndefinedOrNullType);
  return false;
}

function isPrimitiveEqType(type: ts.Type): boolean {
  if (
    type.flags &
    (ts.TypeFlags.BooleanLike |
      ts.TypeFlags.NumberLike |
      ts.TypeFlags.StringLike |
      ts.TypeFlags.BigIntLike |
      ts.TypeFlags.Undefined |
      ts.TypeFlags.Null |
      ts.TypeFlags.Void |
      ts.TypeFlags.Never)
  ) {
    return true;
  }
  if (type.isIntersection()) return type.types.some(isPrimitiveEqType);
  if (type.isUnion()) return type.types.length > 0 && type.types.every(isPrimitiveEqType);
  return false;
}

function containsTypeParam(type: ts.Type, seen = new Set<ts.Type>()): boolean {
  if (seen.has(type)) return false;
  seen.add(type);
  if (
    type.flags &
    (ts.TypeFlags.TypeParameter |
      ts.TypeFlags.Index |
      ts.TypeFlags.IndexedAccess |
      ts.TypeFlags.Conditional |
      ts.TypeFlags.Substitution)
  ) {
    return true;
  }
  if (type.isUnionOrIntersection()) return type.types.some((m) => containsTypeParam(m, seen));
  return false;
}

function readRangeMeta(checker: ts.TypeChecker, type: ts.Type): readonly [number, number] | undefined {
  for (const prop of type.getProperties()) {
    if (!prop.name.includes("RANGE_META")) continue;
    const pt = checker.getTypeOfSymbol(prop);
    if (checker.isTupleType(pt)) {
      const [lo, hi] = checker.getTypeArguments(pt as ts.TypeReference);
      if (lo?.isNumberLiteral() && hi?.isNumberLiteral()) return [lo.value, hi.value];
    }
  }
  return undefined;
}

function readBrandBounds(checker: ts.TypeChecker, type: ts.Type): readonly [number, number] | undefined {
  if (type.getSymbol()?.getName() !== "IntRangeBrand") return undefined;
  const minSym = type.getProperty("min");
  const maxSym = type.getProperty("max");
  if (!minSym || !maxSym) return undefined;
  const minT = checker.getTypeOfSymbol(minSym);
  const maxT = checker.getTypeOfSymbol(maxSym);
  if (minT.isNumberLiteral() && maxT.isNumberLiteral()) return [minT.value, maxT.value];
  return undefined;
}

function isEffectType(checker: ts.TypeChecker, type: ts.Type): boolean {
  if (type.getSymbol()?.getName() === "Effect") return true;
  return type.isUnion() && type.types.some((t) => isEffectType(checker, t));
}

function finiteCardinality(checker: ts.TypeChecker, type: ts.Type, depth = 0): number | undefined {
  if (depth > 8) return undefined;
  if (type.flags & ts.TypeFlags.Never) return 0;
  if (
    type.flags &
    (ts.TypeFlags.Undefined |
      ts.TypeFlags.Null |
      ts.TypeFlags.Void |
      ts.TypeFlags.BooleanLiteral |
      ts.TypeFlags.StringLiteral |
      ts.TypeFlags.NumberLiteral |
      ts.TypeFlags.BigIntLiteral)
  ) {
    return 1;
  }
  if (type.flags & ts.TypeFlags.Boolean) return 2;
  const range = readRangeMeta(checker, type);
  if (range !== undefined) {
    const size = range[1] - range[0] + 1;
    return size >= 1 && size <= FINITE_CARDINALITY_LIMIT ? size : undefined;
  }
  if (type.isUnion()) {
    let total = 0;
    for (const m of type.types) {
      const c = finiteCardinality(checker, m, depth + 1);
      if (c === undefined) return undefined;
      total += c;
      if (total > FINITE_CARDINALITY_LIMIT) return undefined;
    }
    return total;
  }
  if (type.isIntersection()) {
    const nonBrand = type.types.filter((m) => !isBrandOrMarkerType(m));
    if (nonBrand.length === 1) return finiteCardinality(checker, nonBrand[0]!, depth + 1);
    return undefined;
  }
  if (type.flags & ts.TypeFlags.Object) {
    if (type.getCallSignatures().length > 0 || type.getConstructSignatures().length > 0) return undefined;
    if (checker.isTupleType(type)) {
      const ref = type as ts.TypeReference;
      const target = ref.target as ts.TupleType;
      if (target.hasRestElement) return undefined;
      let prod = 1;
      for (const el of checker.getTypeArguments(ref)) {
        const c = finiteCardinality(checker, el, depth + 1);
        if (c === undefined) return undefined;
        prod *= c;
        if (prod > FINITE_CARDINALITY_LIMIT) return undefined;
      }
      return prod;
    }
    if (
      checker.getIndexInfoOfType(type, ts.IndexKind.String) ||
      checker.getIndexInfoOfType(type, ts.IndexKind.Number)
    ) {
      return undefined;
    }
    if (isSingleArrayOrTuple(checker, type)) return undefined;
    const props = type.getProperties().filter((p) => !isInternalPropName(p.name));
    if (props.length === 0) return undefined;
    let prod = 1;
    for (const p of props) {
      const c = finiteCardinality(checker, checker.getTypeOfSymbol(p), depth + 1);
      if (c === undefined) return undefined;
      prod *= c;
      if (prod > FINITE_CARDINALITY_LIMIT) return undefined;
    }
    return prod;
  }
  return undefined;
}

function extractOwnProps(checker: ts.TypeChecker, type: ts.Type): string[] {
  if (isSingleArrayOrTuple(checker, type) || isStringType(type) || isNumberType(type)) return [];
  if (type.getCallSignatures().length > 0 && type.getProperties().length === 0) return [];
  return type
    .getProperties()
    .map((p) => p.name)
    .filter((name) => !isInternalPropName(name) && !FORBIDDEN_PROTO_PROPS.has(name));
}

function resolveSoundTsSymbol(node: ts.Node, checker: ts.TypeChecker): string {
  if (!ts.isIdentifier(node)) return "";
  let sym = checker.getSymbolAtLocation(node);
  if (!sym) return "";
  if (sym.flags & ts.SymbolFlags.Alias) {
    sym = checker.getAliasedSymbol(sym);
  }
  for (const d of sym.getDeclarations() ?? []) {
    if (safeRealPath(d.getSourceFile().fileName) === runtimeNormPath) {
      return sym.getName();
    }
  }
  return "";
}

function collectFlags(node: ts.Node): string[] {
  const flags: string[] = [];
  if (ts.isTypeNode(node)) flags.push("isTypeNode");
  if (ts.canHaveModifiers(node)) {
    for (const m of ts.getModifiers(node) ?? []) {
      if (m.kind === ts.SyntaxKind.ExportKeyword) flags.push("export");
      if (m.kind === ts.SyntaxKind.ReadonlyKeyword) flags.push("readonly");
      if (m.kind === ts.SyntaxKind.AsyncKeyword) flags.push("async");
    }
  }
  if (ts.isVariableDeclarationList(node)) {
    if (node.flags & ts.NodeFlags.Const) flags.push("const");
    else if (node.flags & ts.NodeFlags.Let) flags.push("let");
    else flags.push("var");
  }
  if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.ReadonlyKeyword) flags.push("readonly");
  if ((ts.isImportClause(node) || ts.isImportSpecifier(node)) && node.isTypeOnly) flags.push("typeOnly");
  if (
    (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isYieldExpression(node)) &&
    node.asteriskToken
  ) {
    flags.push("asterisk");
  }
  if (
    (ts.isParameter(node) || ts.isPropertySignature(node) || ts.isNamedTupleMember(node)) &&
    node.questionToken
  ) {
    flags.push("optional");
  }
  if ((ts.isParameter(node) || ts.isBindingElement(node)) && node.initializer) flags.push("hasInitializer");
  if ((ts.isParameter(node) || ts.isBindingElement(node)) && node.dotDotDotToken) flags.push("rest");
  return flags;
}

const CANONICAL_KIND = new Map<number, string>();
for (const [name, val] of Object.entries(ts.SyntaxKind)) {
  if (
    typeof val === "number" &&
    !name.startsWith("First") &&
    !name.startsWith("Last") &&
    !CANONICAL_KIND.has(val)
  ) {
    CANONICAL_KIND.set(val, name);
  }
}

function kindName(k: ts.SyntaxKind): string {
  return CANONICAL_KIND.get(k) ?? ts.SyntaxKind[k] ?? "Unknown";
}

function extractOp(node: ts.Node): string {
  if (ts.isBinaryExpression(node)) return kindName(node.operatorToken.kind);
  if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) {
    return kindName(node.operator);
  }
  return "";
}

function computeTypeMeta(node: ts.Node, checker: ts.TypeChecker): RawTypeMeta | undefined {
  const wantsMeta =
    ts.isExpression(node) ||
    ts.isParameter(node) ||
    ts.isVariableDeclaration(node) ||
    ts.isFunctionDeclaration(node);
  if (!wantsMeta) return undefined;
  try {
    const t = checker.getTypeAtLocation(node);
    const rangeBounds = readRangeMeta(checker, t);
    const brandBounds = readBrandBounds(checker, t);
    return {
      typeText: checker.typeToString(t, undefined, ts.TypeFormatFlags.NoTruncation),
      isArray: isAllArrayLike(checker, t),
      hasArrayLike: hasAnyArrayLike(checker, t),
      isString: isStringType(t),
      hasStringLike: hasStringLikeType(t),
      isNumber: isNumberType(t),
      isPrimitiveEq: isPrimitiveEqType(t),
      isUndefinedOrNull: isUndefinedOrNullType(t),
      hasTypeParam: containsTypeParam(t),
      isFunction: t.getCallSignatures().length > 0,
      isEffect: isEffectType(checker, t),
      isFinite: finiteCardinality(checker, t) !== undefined,
      ownProps: extractOwnProps(checker, t),
      ...(rangeBounds ? { rangeBounds } : {}),
      ...(brandBounds ? { brandBounds } : {}),
      soundTsSymbol: resolveSoundTsSymbol(node, checker),
    };
  } catch {
    return undefined;
  }
}

function resolveImportInfo(
  node: ts.ImportDeclaration,
  filePath: string,
  program: ts.Program,
  compilerOptions: ts.CompilerOptions,
): readonly [string, string] {
  if (!ts.isStringLiteral(node.moduleSpecifier)) return ["", "other"];
  const spec = node.moduleSpecifier.text;
  let resolved = "";
  const modRes = ts.resolveModuleName(spec, filePath, compilerOptions, ts.sys);
  if (modRes.resolvedModule?.resolvedFileName) {
    resolved = path.resolve(modRes.resolvedModule.resolvedFileName);
  } else if (spec.startsWith(".")) {
    const cand = path.resolve(path.dirname(filePath), spec);
    if (program.getSourceFile(cand) || fs.existsSync(cand)) resolved = cand;
  }
  if (spec === "sound-ts" || (resolved !== "" && safeRealPath(resolved) === runtimeNormPath)) {
    return [resolved, "sound-ts"];
  }
  if (resolved.endsWith(".sound.ts")) return [resolved, "sound-file"];
  if (resolved.endsWith(".sig.ts")) return [resolved, "sig-file"];
  if (resolved.endsWith(".raw.ts")) return [resolved, "raw-file"];
  return [resolved, "other"];
}

function extractCompactText(node: ts.Node, sf: ts.SourceFile, isLeaf: boolean): string {
  if (isLeaf) return node.getText(sf);
  if (ts.isFunctionDeclaration(node)) {
    return node.body
      ? sf.text.slice(node.getStart(sf), node.body.getStart(sf)).trim()
      : node.getText(sf);
  }
  if (
    ts.isImportClause(node) ||
    ts.isTypeParameterDeclaration(node) ||
    ts.isPropertySignature(node)
  ) {
    return node.getText(sf);
  }
  const parent = node.parent;
  if (
    parent &&
    ts.isSourceFile(parent) &&
    (ts.isTypeAliasDeclaration(node) || ts.isInterfaceDeclaration(node) || ts.isVariableStatement(node))
  ) {
    return node.getText(sf);
  }
  // Keep predicate source text for top-level `Sealed.withSeal(name, pred)` `*.sig.ts` projection
  if (
    ts.isArrowFunction(node) &&
    parent &&
    ts.isCallExpression(parent) &&
    parent.parent &&
    ts.isVariableDeclaration(parent.parent) &&
    parent.parent.parent?.parent &&
    ts.isVariableStatement(parent.parent.parent.parent) &&
    ts.isSourceFile(parent.parent.parent.parent.parent)
  ) {
    return node.getText(sf);
  }
  return "";
}

function dumpNode(
  node: ts.Node,
  sf: ts.SourceFile,
  filePath: string,
  checker: ts.TypeChecker,
  program: ts.Program,
  compilerOptions: ts.CompilerOptions,
): RawTsNode {
  const pos = sf.getLineAndCharacterOfPosition(node.getStart(sf));
  const [resolvedImport, resolvedImportKind] = ts.isImportDeclaration(node)
    ? resolveImportInfo(node, filePath, program, compilerOptions)
    : ["", ""];
  const children: RawTsNode[] = [];
  ts.forEachChild(node, (child) => {
    children.push(dumpNode(child, sf, filePath, checker, program, compilerOptions));
  });
  const typeMeta = computeTypeMeta(node, checker);
  return {
    kind: kindName(node.kind),
    text: extractCompactText(node, sf, children.length === 0),
    line: pos.line + 1,
    col: pos.character + 1,
    flags: collectFlags(node),
    op: extractOp(node),
    resolvedImport,
    resolvedImportKind,
    ...(typeMeta ? { typeMeta } : {}),
    children,
  };
}

export function dumpFiles(
  filePaths: readonly string[],
  compilerOptions?: ts.CompilerOptions,
): { readonly files: readonly RawTsFile[]; readonly program: ts.Program } {
  const absPaths = filePaths.map((p) => path.resolve(p));
  const options: ts.CompilerOptions = compilerOptions ?? {
    target: ts.ScriptTarget.ES2024,
    module: ts.ModuleKind.NodeNext,
    moduleResolution: ts.ModuleResolutionKind.NodeNext,
    strict: true,
    noUncheckedIndexedAccess: true,
    exactOptionalPropertyTypes: true,
    allowImportingTsExtensions: true,
    erasableSyntaxOnly: true,
    noEmit: true,
    skipLibCheck: true,
  };
  const program = ts.createProgram(absPaths, options);
  const checker = program.getTypeChecker();
  const targetSet = new Set(absPaths);
  const files: RawTsFile[] = [];

  for (const sf of program.getSourceFiles()) {
    const resolvedPath = path.resolve(sf.fileName);
    if (sf.isDeclarationFile) continue;
    if (safeRealPath(resolvedPath) === runtimeNormPath) continue;
    if (resolvedPath.includes(`${path.sep}node_modules${path.sep}`)) continue;
    if (resolvedPath.endsWith(".sig.ts") || resolvedPath.endsWith(".raw.ts")) continue;
    const isSoundFile = resolvedPath.endsWith(".sound.ts");
    const isTargetFile = targetSet.has(resolvedPath);
    if (!isTargetFile && !isSoundFile) continue;
    const sigFilePath = isSoundFile ? `${resolvedPath.slice(0, -".sound.ts".length)}.sig.ts` : "";
    const waivers: string[] = [];
    for (const m of sf.getFullText().matchAll(/\/\/\s*sound-ts-waive:\s*(.+)/g)) {
      if (m[1]?.trim()) waivers.push(m[1].trim());
    }
    files.push({
      filePath: resolvedPath,
      sigFilePath,
      isSoundFile,
      isTargetFile,
      waivers,
      root: dumpNode(sf, sf, resolvedPath, checker, program, options),
    });
  }
  return { files, program };
}
