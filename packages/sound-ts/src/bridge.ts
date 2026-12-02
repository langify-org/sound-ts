// Ultra-thin TypeScript Compiler API bridge to Lean 4's `sound-ts-kernel`.
// ZERO SoundTS policy or AST classification logic lives here:
// it mechanically dumps every `ts.Node` via a single `ts.forEachChild` recursion
// plus minimal `TypeChecker` summaries into JSON for Lean's whitelist elaborator.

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
  readonly isString: boolean;
  readonly isNumber: boolean;
  readonly isEffect: boolean;
  readonly isFinite: boolean;
  readonly rangeBounds?: readonly [number, number];
  readonly brandBounds?: readonly [number, number];
}

export interface RawTsNode {
  readonly kind: string;
  readonly text: string;
  readonly line: number;
  readonly col: number;
  readonly flags: readonly string[];
  readonly op: string;
  readonly resolvedImport: string;
  readonly typeMeta?: RawTypeMeta;
  readonly children: readonly RawTsNode[];
}

export interface RawTsFile {
  readonly filePath: string;
  readonly sigFilePath: string;
  readonly isSoundFile: boolean;
  readonly waivers: readonly string[];
  readonly root: RawTsNode;
}

export interface DiagnosticIR {
  readonly filePath: string;
  readonly code: string;
  readonly message: string;
  readonly span: SpanIR;
}

export interface GeneratedSigIR {
  readonly sourceFilePath: string;
  readonly sigFilePath: string;
  readonly content: string;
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

function isArrayOrReadonlyArray(checker: ts.TypeChecker, type: ts.Type): boolean {
  return checker.isArrayType(type) || type.getSymbol()?.getName() === "ReadonlyArray" || checker.isTupleType(type);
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

function isFiniteType(checker: ts.TypeChecker, type: ts.Type, depth = 0): boolean {
  if (depth > 8) return false;
  if (
    type.flags &
    (ts.TypeFlags.Boolean | ts.TypeFlags.BooleanLiteral | ts.TypeFlags.Undefined |
      ts.TypeFlags.Null | ts.TypeFlags.Void | ts.TypeFlags.StringLiteral |
      ts.TypeFlags.NumberLiteral | ts.TypeFlags.BigIntLiteral)
  ) {
    return true;
  }
  if (readRangeMeta(checker, type) !== undefined) return true;
  if (type.isUnion()) return type.types.every((t) => isFiniteType(checker, t, depth + 1));
  if (type.flags & ts.TypeFlags.Object) {
    if (isArrayOrReadonlyArray(checker, type)) return false;
    const props = type.getProperties().filter((p) => !p.name.startsWith("__"));
    return props.every((p) => isFiniteType(checker, checker.getTypeOfSymbol(p), depth + 1));
  }
  return false;
}

function collectFlags(node: ts.Node): string[] {
  const flags: string[] = [];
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
    const meta: RawTypeMeta = {
      typeText: checker.typeToString(t),
      isArray: isArrayOrReadonlyArray(checker, t),
      isString: Boolean(t.flags & ts.TypeFlags.StringLike),
      isNumber: Boolean(t.flags & ts.TypeFlags.NumberLike),
      isEffect: isEffectType(checker, t),
      isFinite: isFiniteType(checker, t),
      ...(rangeBounds ? { rangeBounds } : {}),
      ...(brandBounds ? { brandBounds } : {}),
    };
    return meta;
  } catch {
    return undefined;
  }
}

function dumpNode(
  node: ts.Node,
  sf: ts.SourceFile,
  filePath: string,
  checker: ts.TypeChecker,
  program: ts.Program,
): RawTsNode {
  const pos = sf.getLineAndCharacterOfPosition(node.getStart(sf));
  let resolvedImport = "";
  if (ts.isImportDeclaration(node) && ts.isStringLiteral(node.moduleSpecifier)) {
    const spec = node.moduleSpecifier.text;
    if (spec.startsWith(".")) {
      const cand = path.resolve(path.dirname(filePath), spec);
      if (program.getSourceFile(cand)) resolvedImport = cand;
    }
  }
  const children: RawTsNode[] = [];
  ts.forEachChild(node, (child) => {
    children.push(dumpNode(child, sf, filePath, checker, program));
  });
  const typeMeta = computeTypeMeta(node, checker);
  return {
    kind: kindName(node.kind),
    text: node.getText(sf),
    line: pos.line + 1,
    col: pos.character + 1,
    flags: collectFlags(node),
    op: extractOp(node),
    resolvedImport,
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
    if (!targetSet.has(resolvedPath) || sf.isDeclarationFile) continue;
    const isSoundFile = resolvedPath.endsWith(".sound.ts");
    const sigFilePath = isSoundFile ? `${resolvedPath.slice(0, -".sound.ts".length)}.sig.ts` : "";
    const waivers: string[] = [];
    for (const m of sf.getFullText().matchAll(/\/\/\s*sound-ts-waive:\s*(.+)/g)) {
      if (m[1]?.trim()) waivers.push(m[1].trim());
    }
    files.push({
      filePath: resolvedPath,
      sigFilePath,
      isSoundFile,
      waivers,
      root: dumpNode(sf, sf, resolvedPath, checker, program),
    });
  }
  return { files, program };
}
