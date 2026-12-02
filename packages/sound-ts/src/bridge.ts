// Ultra-thin TypeScript Compiler API bridge to Lean 4's `sound-ts-kernel`.
// Contains ZERO semantic policy decisions: only extracts raw AST/type facts as JSON IR
// and invokes the certified Lean binary over stdin/stdout.

import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";

export interface SpanIR {
  readonly line: number;
  readonly col: number;
}

export type IntervalExprIR =
  | { readonly var: { readonly name: string } }
  | { readonly intLit: { readonly value: number } }
  | { readonly add: { readonly lhs: IntervalExprIR; readonly rhs: IntervalExprIR } }
  | { readonly sub: { readonly lhs: IntervalExprIR; readonly rhs: IntervalExprIR } }
  | { readonly mul: { readonly lhs: IntervalExprIR; readonly rhs: IntervalExprIR } }
  | { readonly neg: { readonly arg: IntervalExprIR } }
  | { readonly seal: { readonly lo: number; readonly hi: number; readonly arg: IntervalExprIR } }
  | { readonly letE: { readonly name: string; readonly bound: IntervalExprIR; readonly body: IntervalExprIR } }
  | { readonly unsupported: { readonly reason: string } };

export interface IntervalVarIR {
  readonly name: string;
  readonly lo: number;
  readonly hi: number;
}

export interface IntRangeCheckIR {
  readonly fnName: string;
  readonly env: readonly IntervalVarIR[];
  readonly expr: IntervalExprIR;
  readonly span: SpanIR;
}

export interface SyntaxFactIR {
  readonly kind: string;
  readonly detail: string;
  readonly span: SpanIR;
}

export interface CallFactIR {
  readonly calleeKind: string;
  readonly calleeName: string;
  readonly callerFn: string;
  readonly span: SpanIR;
}

export interface ImportIR {
  readonly specifier: string;
  readonly resolvedFile: string;
  readonly isTypeOnly: boolean;
  readonly clauseText: string;
  readonly span: SpanIR;
}

export interface SymbolRefIR {
  readonly name: string;
  readonly isSameModule: boolean;
  readonly isExported: boolean;
  readonly span: SpanIR;
}

export interface SealedDeclIR {
  readonly kind: string;
  readonly name: string;
  readonly sealIdent: string;
  readonly sealExported: boolean;
  readonly sealEscaped: boolean;
  readonly sealCallers: readonly string[];
  readonly predicateRefs: readonly SymbolRefIR[];
  readonly sigText: string;
  readonly span: SpanIR;
}

export interface IntRangeDeclIR {
  readonly name: string;
  readonly lo: number;
  readonly hi: number;
  readonly sigText: string;
  readonly span: SpanIR;
}

export interface ExternalDeclIR {
  readonly externalName: string;
  readonly localName: string;
  readonly typeText: string;
  readonly isExported: boolean;
  readonly span: SpanIR;
}

export interface LawDeclIR {
  readonly name: string;
  readonly isFiniteDomain: boolean;
  readonly refs: readonly SymbolRefIR[];
  readonly sigText: string;
  readonly span: SpanIR;
}

export interface DefineRuleDeclIR {
  readonly name: string;
  readonly astNodeCount: number;
  readonly refs: readonly SymbolRefIR[];
  readonly sigText: string;
  readonly span: SpanIR;
}

export interface ExportDeclIR {
  readonly kind: string;
  readonly name: string;
  readonly sigText: string;
  readonly span: SpanIR;
}

export interface CallEdgeIR {
  readonly caller: string;
  readonly callee: string;
  readonly span: SpanIR;
}

export interface ModuleIR {
  readonly filePath: string;
  readonly sigFilePath: string;
  readonly isSoundFile: boolean;
  readonly imports: readonly ImportIR[];
  readonly syntaxFacts: readonly SyntaxFactIR[];
  readonly callFacts: readonly CallFactIR[];
  readonly sealedDecls: readonly SealedDeclIR[];
  readonly intRangeDecls: readonly IntRangeDeclIR[];
  readonly intRangeChecks: readonly IntRangeCheckIR[];
  readonly externalDecls: readonly ExternalDeclIR[];
  readonly lawDecls: readonly LawDeclIR[];
  readonly defineRules: readonly DefineRuleDeclIR[];
  readonly exportedDecls: readonly ExportDeclIR[];
  readonly callEdges: readonly CallEdgeIR[];
  readonly waivers: readonly string[];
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
    throw new Error(
      `Lean kernel binary not found at ${candidate}. Run 'pnpm run build:kernel' first.`,
    );
  }
  return candidate;
}

export function invokeKernel<TRes>(request: unknown): TRes {
  const kernelBin = resolveKernelPath();
  const stdout = execFileSync(kernelBin, [], {
    input: JSON.stringify(request),
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
  });
  return JSON.parse(stdout) as TRes;
}

function getSpan(sf: ts.SourceFile, node: ts.Node): SpanIR {
  const pos = sf.getLineAndCharacterOfPosition(node.getStart(sf));
  return { line: pos.line + 1, col: pos.character + 1 };
}

function isExportedNode(node: ts.Node): boolean {
  if (!ts.canHaveModifiers(node)) return false;
  return (ts.getModifiers(node) ?? []).some((m) => m.kind === ts.SyntaxKind.ExportKeyword);
}

function parseIntLiteral(expr: ts.Expression): number | undefined {
  if (ts.isNumericLiteral(expr)) {
    const raw = expr.text.replaceAll("_", "");
    if (!/^\d+$/.test(raw)) return undefined;
    const big = BigInt(raw);
    if (big > 9007199254740991n) return 9007199254740992;
    return Number(big);
  }
  if (
    ts.isPrefixUnaryExpression(expr) &&
    expr.operator === ts.SyntaxKind.MinusToken &&
    ts.isNumericLiteral(expr.operand)
  ) {
    const raw = expr.operand.text.replaceAll("_", "");
    if (!/^\d+$/.test(raw)) return undefined;
    const big = -BigInt(raw);
    if (big < -9007199254740991n) return -9007199254740992;
    return Number(big);
  }
  return undefined;
}

function extractRangeBoundsFromType(
  checker: ts.TypeChecker,
  type: ts.Type,
): { readonly lo: number; readonly hi: number } | undefined {
  for (const prop of type.getProperties()) {
    if (!prop.name.includes("RANGE_META")) continue;
    const propType = checker.getTypeOfSymbol(prop);
    if (checker.isTupleType(propType)) {
      const args = checker.getTypeArguments(propType as ts.TypeReference);
      const loT = args[0];
      const hiT = args[1];
      if (loT?.isNumberLiteral() && hiT?.isNumberLiteral()) {
        return { lo: loT.value, hi: hiT.value };
      }
    }
  }
  return undefined;
}

function extractRangeBoundsFromBrandType(
  checker: ts.TypeChecker,
  brandType: ts.Type,
): { readonly lo: number; readonly hi: number } | undefined {
  const minSym = brandType.getProperty("min");
  const maxSym = brandType.getProperty("max");
  if (!minSym || !maxSym) return undefined;
  const minT = checker.getTypeOfSymbol(minSym);
  const maxT = checker.getTypeOfSymbol(maxSym);
  if (minT.isNumberLiteral() && maxT.isNumberLiteral()) {
    return { lo: minT.value, hi: maxT.value };
  }
  return undefined;
}

function dumpIntervalExpr(
  expr: ts.Expression,
  checker: ts.TypeChecker,
  localLets: readonly (readonly [string, ts.Expression])[],
): IntervalExprIR {
  const inner = dumpRawIntervalExpr(expr, checker);
  let wrapped = inner;
  for (let i = localLets.length - 1; i >= 0; i -= 1) {
    const entry = localLets[i];
    if (!entry) continue;
    const [name, init] = entry;
    wrapped = { letE: { name, bound: dumpRawIntervalExpr(init, checker), body: wrapped } };
  }
  return wrapped;
}

function dumpRawIntervalExpr(expr: ts.Expression, checker: ts.TypeChecker): IntervalExprIR {
  if (ts.isParenthesizedExpression(expr)) {
    return dumpRawIntervalExpr(expr.expression, checker);
  }
  const lit = parseIntLiteral(expr);
  if (lit !== undefined) {
    return { intLit: { value: lit } };
  }
  if (ts.isIdentifier(expr)) {
    return { var: { name: expr.text } };
  }
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.MinusToken) {
    return { neg: { arg: dumpRawIntervalExpr(expr.operand, checker) } };
  }
  if (ts.isBinaryExpression(expr)) {
    const lhs = dumpRawIntervalExpr(expr.left, checker);
    const rhs = dumpRawIntervalExpr(expr.right, checker);
    switch (expr.operatorToken.kind) {
      case ts.SyntaxKind.PlusToken:
        return { add: { lhs, rhs } };
      case ts.SyntaxKind.MinusToken:
        return { sub: { lhs, rhs } };
      case ts.SyntaxKind.AsteriskToken:
        return { mul: { lhs, rhs } };
      default:
        return { unsupported: { reason: `operator ${ts.tokenToString(expr.operatorToken.kind) ?? "unknown"}` } };
    }
  }
  if (
    ts.isCallExpression(expr) &&
    ts.isPropertyAccessExpression(expr.expression) &&
    expr.expression.name.text === "seal" &&
    expr.arguments.length === 1
  ) {
    const brandType = checker.getTypeAtLocation(expr.expression.expression);
    const bounds = extractRangeBoundsFromBrandType(checker, brandType);
    const arg0 = expr.arguments[0];
    if (bounds && arg0) {
      return { seal: { lo: bounds.lo, hi: bounds.hi, arg: dumpRawIntervalExpr(arg0, checker) } };
    }
  }
  return { unsupported: { reason: ts.SyntaxKind[expr.kind] } };
}

function isArrayOrReadonlyArray(checker: ts.TypeChecker, type: ts.Type): boolean {
  return checker.isArrayType(type) || type.getSymbol()?.getName() === "ReadonlyArray";
}

function isFiniteType(checker: ts.TypeChecker, type: ts.Type, depth = 0): boolean {
  if (depth > 8) return false;
  if (type.flags & (ts.TypeFlags.Boolean | ts.TypeFlags.BooleanLiteral | ts.TypeFlags.Unit | ts.TypeFlags.Undefined | ts.TypeFlags.Null | ts.TypeFlags.Void | ts.TypeFlags.StringLiteral | ts.TypeFlags.NumberLiteral | ts.TypeFlags.BigIntLiteral)) {
    return true;
  }
  if (extractRangeBoundsFromType(checker, type) !== undefined) {
    return true;
  }
  if (type.isUnion()) {
    return type.types.every((t) => isFiniteType(checker, t, depth + 1));
  }
  if (type.flags & ts.TypeFlags.Object) {
    if (isArrayOrReadonlyArray(checker, type)) {
      return false;
    }
    const props = type.getProperties().filter((p) => !p.name.startsWith("__"));
    return props.every((p) => isFiniteType(checker, checker.getTypeOfSymbol(p), depth + 1));
  }
  return false;
}

function countAstNodes(node: ts.Node): number {
  let count = 1;
  ts.forEachChild(node, (child) => {
    count += countAstNodes(child);
  });
  return count;
}

function collectSymbolRefs(
  sf: ts.SourceFile,
  node: ts.Node,
  checker: ts.TypeChecker,
  topLevelExports: ReadonlyMap<string, boolean>,
): SymbolRefIR[] {
  const refs: SymbolRefIR[] = [];
  const seen = new Set<string>();
  const boundLocals = new Set<string>();

  function collectParams(n: ts.Node): void {
    if (ts.isFunctionLike(n)) {
      for (const p of n.parameters) {
        if (ts.isIdentifier(p.name)) boundLocals.add(p.name.text);
      }
    }
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) {
      boundLocals.add(n.name.text);
    }
  }

  function visit(n: ts.Node): void {
    collectParams(n);
    if (ts.isIdentifier(n)) {
      const parent = n.parent;
      const isPropertyName =
        (ts.isPropertyAccessExpression(parent) && parent.name === n) ||
        (ts.isPropertyAssignment(parent) && parent.name === n) ||
        (ts.isPropertySignature(parent) && parent.name === n) ||
        (ts.isParameter(parent) && parent.name === n) ||
        (ts.isTypeParameterDeclaration(parent) && parent.name === n);
      if (!isPropertyName && !boundLocals.has(n.text)) {
        const expStatus = topLevelExports.get(n.text);
        if (expStatus !== undefined && !seen.has(n.text)) {
          seen.add(n.text);
          refs.push({
            name: n.text,
            isSameModule: true,
            isExported: expStatus,
            span: getSpan(sf, n),
          });
        }
      }
    }
    ts.forEachChild(n, visit);
  }
  visit(node);
  void checker;
  return refs;
}

function isEffectType(checker: ts.TypeChecker, type: ts.Type): boolean {
  const name = type.getSymbol()?.getName();
  if (name === "Effect") return true;
  if (type.isUnion()) return type.types.some((t) => isEffectType(checker, t));
  return false;
}

function buildFunctionSignature(sf: ts.SourceFile, fn: ts.FunctionDeclaration): string {
  const text = fn.getText(sf);
  const bodyStart = fn.body ? fn.body.getStart(sf) - fn.getStart(sf) : text.length;
  const header = text.slice(0, bodyStart).trim();
  const normalized = header.startsWith("export function ")
    ? `export declare function ${header.slice("export function ".length)}`
    : header;
  return `${normalized};`;
}

export function extractModules(
  filePaths: readonly string[],
  compilerOptions?: ts.CompilerOptions,
): { readonly modules: readonly ModuleIR[]; readonly program: ts.Program } {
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
  const modules: ModuleIR[] = [];

  for (const sf of program.getSourceFiles()) {
    const resolvedPath = path.resolve(sf.fileName);
    if (!targetSet.has(resolvedPath) || sf.isDeclarationFile) continue;
    modules.push(extractSingleModule(sf, resolvedPath, checker, program));
  }
  return { modules, program };
}

function extractSingleModule(
  sf: ts.SourceFile,
  filePath: string,
  checker: ts.TypeChecker,
  program: ts.Program,
): ModuleIR {
  const isSoundFile = filePath.endsWith(".sound.ts");
  const sigFilePath = isSoundFile ? `${filePath.slice(0, -".sound.ts".length)}.sig.ts` : "";

  const imports: ImportIR[] = [];
  const syntaxFacts: SyntaxFactIR[] = [];
  const callFacts: CallFactIR[] = [];
  const sealedDecls: SealedDeclIR[] = [];
  const intRangeDecls: IntRangeDeclIR[] = [];
  const intRangeChecks: IntRangeCheckIR[] = [];
  const externalDecls: ExternalDeclIR[] = [];
  const lawDecls: LawDeclIR[] = [];
  const defineRules: DefineRuleDeclIR[] = [];
  const exportedDecls: ExportDeclIR[] = [];
  const callEdges: CallEdgeIR[] = [];
  const waivers: string[] = [];

  // Extract waiver comments (`// sound-ts-waive: ...`)
  const fullText = sf.getFullText();
  for (const match of fullText.matchAll(/\/\/\s*sound-ts-waive:\s*(.+)/g)) {
    const reason = match[1]?.trim();
    if (reason) waivers.push(reason);
  }

  // Pass 1: map all top-level declarations (name -> exported?) and local function names
  const topLevelExports = new Map<string, boolean>();
  const topLevelFnNames = new Set<string>();
  const privateSealMap = new Map<string, { declIdx: number; escaped: boolean; exported: boolean; callers: Set<string> }>();

  for (const stmt of sf.statements) {
    const exp = isExportedNode(stmt);
    if (ts.isFunctionDeclaration(stmt) && stmt.name) {
      topLevelExports.set(stmt.name.text, exp);
      topLevelFnNames.add(stmt.name.text);
    } else if (ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt)) {
      topLevelExports.set(stmt.name.text, exp);
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name)) {
          topLevelExports.set(decl.name.text, exp);
          if (decl.initializer && (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))) {
            topLevelFnNames.add(decl.name.text);
          }
        } else if (ts.isObjectBindingPattern(decl.name)) {
          for (const el of decl.name.elements) {
            if (ts.isIdentifier(el.name)) {
              topLevelExports.set(el.name.text, exp);
            }
          }
        }
      }
    } else if (ts.isExportDeclaration(stmt) && stmt.exportClause && ts.isNamedExports(stmt.exportClause)) {
      for (const spec of stmt.exportClause.elements) {
        const local = spec.propertyName?.text ?? spec.name.text;
        topLevelExports.set(local, true);
      }
    }
  }

  // Pass 2: top-level declarations & special SoundTS constructs
  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier) && stmt.importClause) {
      const spec = stmt.moduleSpecifier.text;
      let resolvedFile = "";
      if (spec.startsWith(".")) {
        const cand = path.resolve(path.dirname(filePath), spec);
        if (program.getSourceFile(cand)) resolvedFile = cand;
      }
      const clauseRaw = stmt.importClause.getText(sf);
      const isTypeOnly = stmt.importClause.isTypeOnly;
      const clauseText = isTypeOnly && clauseRaw.startsWith("type ")
        ? clauseRaw.slice("type ".length)
        : clauseRaw;
      imports.push({ specifier: spec, resolvedFile, isTypeOnly, clauseText, span: getSpan(sf, stmt) });
      continue;
    }

    if (ts.isFunctionDeclaration(stmt)) {
      if (!stmt.body) {
        syntaxFacts.push({ kind: "overload", detail: stmt.name?.text ?? "", span: getSpan(sf, stmt) });
      } else if (isExportedNode(stmt) && stmt.name) {
        exportedDecls.push({
          kind: "function",
          name: stmt.name.text,
          sigText: buildFunctionSignature(sf, stmt),
          span: getSpan(sf, stmt),
        });
      }
      continue;
    }

    if (ts.isTypeAliasDeclaration(stmt) && isExportedNode(stmt)) {
      exportedDecls.push({ kind: "type", name: stmt.name.text, sigText: stmt.getText(sf), span: getSpan(sf, stmt) });
      continue;
    }

    if (ts.isInterfaceDeclaration(stmt) && isExportedNode(stmt)) {
      exportedDecls.push({ kind: "type", name: stmt.name.text, sigText: stmt.getText(sf), span: getSpan(sf, stmt) });
      continue;
    }

    if (ts.isVariableStatement(stmt)) {
      const stmtExp = isExportedNode(stmt);
      for (const decl of stmt.declarationList.declarations) {
        const init = decl.initializer;
        if (!init || !ts.isCallExpression(init)) {
          if (stmtExp && ts.isIdentifier(decl.name)) {
            const t = checker.typeToString(checker.getTypeAtLocation(decl));
            exportedDecls.push({
              kind: "const",
              name: decl.name.text,
              sigText: `export declare const ${decl.name.text}: ${t};`,
              span: getSpan(sf, decl),
            });
          }
          continue;
        }
        const calleeText = init.expression.getText(sf);

        // `Sealed(name, pred)`
        if (calleeText === "Sealed" && ts.isIdentifier(decl.name) && init.arguments.length >= 2) {
          const nameArg = init.arguments[0];
          const predArg = init.arguments[1];
          const brandName = nameArg && ts.isStringLiteral(nameArg) ? nameArg.text : decl.name.text;
          const refs = predArg ? collectSymbolRefs(sf, predArg, checker, topLevelExports) : [];
          sealedDecls.push({
            kind: "tryOnly",
            name: brandName,
            sealIdent: "",
            sealExported: false,
            sealEscaped: false,
            sealCallers: [],
            predicateRefs: refs,
            sigText: stmtExp ? stmt.getText(sf) : "",
            span: getSpan(sf, decl),
          });
          continue;
        }

        // `Sealed.withSeal(name, pred)`
        if (calleeText === "Sealed.withSeal" && init.arguments.length >= 2) {
          const nameArg = init.arguments[0];
          const predArg = init.arguments[1];
          const brandName = nameArg && ts.isStringLiteral(nameArg) ? nameArg.text : "Sealed";
          let brandIdent = brandName;
          let sealIdent = "seal";
          if (ts.isObjectBindingPattern(decl.name)) {
            for (const el of decl.name.elements) {
              const prop = el.propertyName?.getText(sf) ?? el.name.getText(sf);
              if (prop === "brand" && ts.isIdentifier(el.name)) brandIdent = el.name.text;
              if (prop === "seal" && ts.isIdentifier(el.name)) sealIdent = el.name.text;
            }
          }
          const refs = predArg ? collectSymbolRefs(sf, predArg, checker, topLevelExports) : [];
          const predText = predArg ? predArg.getText(sf) : "() => false";
          const idx = sealedDecls.length;
          sealedDecls.push({
            kind: "withSeal",
            name: brandName,
            sealIdent,
            sealExported: topLevelExports.get(sealIdent) === true,
            sealEscaped: false,
            sealCallers: [],
            predicateRefs: refs,
            sigText: `export const ${brandIdent} = Sealed(${JSON.stringify(brandName)}, ${predText});`,
            span: getSpan(sf, decl),
          });
          privateSealMap.set(sealIdent, {
            declIdx: idx,
            escaped: false,
            exported: topLevelExports.get(sealIdent) === true,
            callers: new Set(),
          });
          continue;
        }

        // `Sealed.opaque<T>()(name)`
        if (
          ts.isCallExpression(init.expression) &&
          init.expression.expression.getText(sf).startsWith("Sealed.opaque") &&
          ts.isIdentifier(decl.name)
        ) {
          const nameArg = init.arguments[0];
          const brandName = nameArg && ts.isStringLiteral(nameArg) ? nameArg.text : decl.name.text;
          const sealIdent = decl.name.text;
          const idx = sealedDecls.length;
          sealedDecls.push({
            kind: "opaque",
            name: brandName,
            sealIdent,
            sealExported: topLevelExports.get(sealIdent) === true,
            sealEscaped: false,
            sealCallers: [],
            predicateRefs: [],
            sigText: "",
            span: getSpan(sf, decl),
          });
          privateSealMap.set(sealIdent, {
            declIdx: idx,
            escaped: false,
            exported: topLevelExports.get(sealIdent) === true,
            callers: new Set(),
          });
          continue;
        }

        // `IntRange(name, lo, hi)`
        if (calleeText === "IntRange" && ts.isIdentifier(decl.name) && init.arguments.length >= 3) {
          const nameArg = init.arguments[0];
          const loArg = init.arguments[1];
          const hiArg = init.arguments[2];
          const rangeName = nameArg && ts.isStringLiteral(nameArg) ? nameArg.text : decl.name.text;
          const lo = loArg ? (parseIntLiteral(loArg) ?? 0) : 0;
          const hi = hiArg ? (parseIntLiteral(hiArg) ?? -1) : -1;
          intRangeDecls.push({
            name: rangeName,
            lo,
            hi,
            sigText: stmtExp ? stmt.getText(sf) : "",
            span: getSpan(sf, decl),
          });
          continue;
        }

        // `external({ name, fn, decode, onError })` (including non-exported!)
        if (calleeText === "external" && ts.isIdentifier(decl.name) && init.arguments.length >= 1) {
          const cfg = init.arguments[0];
          let extName = decl.name.text;
          if (cfg && ts.isObjectLiteralExpression(cfg)) {
            for (const prop of cfg.properties) {
              if (
                ts.isPropertyAssignment(prop) &&
                prop.name.getText(sf) === "name" &&
                ts.isStringLiteral(prop.initializer)
              ) {
                extName = prop.initializer.text;
              }
            }
          }
          const fnType = checker.typeToString(checker.getTypeAtLocation(decl));
          externalDecls.push({
            externalName: extName,
            localName: decl.name.text,
            typeText: fnType,
            isExported: stmtExp,
            span: getSpan(sf, decl),
          });
          if (stmtExp) {
            exportedDecls.push({
              kind: "const",
              name: decl.name.text,
              sigText: `export declare const ${decl.name.text}: ${fnType};`,
              span: getSpan(sf, decl),
            });
          }
          continue;
        }

        // `law(fn)`
        if (calleeText === "law" && ts.isIdentifier(decl.name) && init.arguments.length >= 1) {
          const fnArg = init.arguments[0];
          const refs = fnArg ? collectSymbolRefs(sf, fnArg, checker, topLevelExports) : [];
          let finite = false;
          if (fnArg && ts.isFunctionLike(fnArg)) {
            finite = fnArg.parameters.every((p) => isFiniteType(checker, checker.getTypeAtLocation(p)));
          }
          lawDecls.push({
            name: decl.name.text,
            isFiniteDomain: finite,
            refs,
            sigText: stmtExp ? stmt.getText(sf) : "",
            span: getSpan(sf, decl),
          });
          continue;
        }

        // `defineRule(fn)`
        if (calleeText === "defineRule" && ts.isIdentifier(decl.name) && init.arguments.length >= 1) {
          const fnArg = init.arguments[0];
          const refs = fnArg ? collectSymbolRefs(sf, fnArg, checker, topLevelExports) : [];
          defineRules.push({
            name: decl.name.text,
            astNodeCount: fnArg ? countAstNodes(fnArg) : 0,
            refs,
            sigText: stmtExp ? stmt.getText(sf) : "",
            span: getSpan(sf, decl),
          });
          continue;
        }

        if (stmtExp && ts.isIdentifier(decl.name)) {
          const t = checker.typeToString(checker.getTypeAtLocation(decl));
          exportedDecls.push({
            kind: "const",
            name: decl.name.text,
            sigText: `export declare const ${decl.name.text}: ${t};`,
            span: getSpan(sf, decl),
          });
        }
      }
    }
  }

  // Pass 3: AST walk collecting raw syntax facts, call facts, IntRange.seal sites, and call edges
  function walk(
    node: ts.Node,
    currentFn: string,
    fnIntervalEnv: readonly IntervalVarIR[],
    localLets: readonly (readonly [string, ts.Expression])[],
  ): void {
    const sp = getSpan(sf, node);

    // Syntax facts (Lean decides policy!)
    if (node.kind === ts.SyntaxKind.AnyKeyword) {
      syntaxFacts.push({ kind: "anyType", detail: "", span: sp });
    } else if (ts.isAsExpression(node)) {
      syntaxFacts.push({ kind: "asExpression", detail: node.getText(sf), span: sp });
    } else if (ts.isTypeAssertionExpression(node)) {
      syntaxFacts.push({ kind: "typeAssertion", detail: node.getText(sf), span: sp });
    } else if (ts.isNonNullExpression(node)) {
      syntaxFacts.push({ kind: "nonNull", detail: node.getText(sf), span: sp });
    } else if (ts.isTypePredicateNode(node)) {
      syntaxFacts.push({ kind: "typePredicate", detail: node.getText(sf), span: sp });
    } else if (ts.isThrowStatement(node)) {
      syntaxFacts.push({ kind: "throw", detail: "", span: sp });
    } else if (
      ts.isForStatement(node) ||
      ts.isForOfStatement(node) ||
      ts.isForInStatement(node) ||
      ts.isWhileStatement(node) ||
      ts.isDoStatement(node)
    ) {
      syntaxFacts.push({ kind: "loop", detail: ts.SyntaxKind[node.kind], span: sp });
    } else if (ts.isTryStatement(node)) {
      syntaxFacts.push({ kind: "tryFinally", detail: "", span: sp });
    } else if (ts.isGetAccessorDeclaration(node)) {
      syntaxFacts.push({ kind: "getter", detail: node.name.getText(sf), span: sp });
    } else if (ts.isSetAccessorDeclaration(node)) {
      syntaxFacts.push({ kind: "setter", detail: node.name.getText(sf), span: sp });
    } else if (ts.isTypeOfExpression(node)) {
      syntaxFacts.push({ kind: "typeof", detail: "", span: sp });
    } else if (ts.isEnumDeclaration(node)) {
      syntaxFacts.push({ kind: "enumDecl", detail: node.name.text, span: sp });
    } else if (ts.isModuleDeclaration(node)) {
      syntaxFacts.push({ kind: "namespaceDecl", detail: node.name.getText(sf), span: sp });
    } else if (ts.isClassDeclaration(node) || ts.isClassExpression(node)) {
      syntaxFacts.push({ kind: "classDecl", detail: "", span: sp });
    } else if (node.kind === ts.SyntaxKind.ThisKeyword) {
      syntaxFacts.push({ kind: "thisExpr", detail: "", span: sp });
    } else if (ts.isDeleteExpression(node)) {
      syntaxFacts.push({ kind: "deleteExpr", detail: "", span: sp });
    } else if (ts.isRegularExpressionLiteral(node)) {
      const flags = node.text.slice(node.text.lastIndexOf("/") + 1);
      if (flags.includes("g") || flags.includes("y")) {
        syntaxFacts.push({ kind: "statefulRegex", detail: node.text, span: sp });
      }
    } else if (ts.isMethodSignature(node)) {
      syntaxFacts.push({ kind: "methodSignature", detail: node.name.getText(sf), span: sp });
    } else if (ts.isPropertySignature(node)) {
      const hasRo = (ts.getModifiers(node) ?? []).some((m) => m.kind === ts.SyntaxKind.ReadonlyKeyword);
      if (!hasRo) {
        syntaxFacts.push({ kind: "nonReadonlyProp", detail: node.name.getText(sf), span: sp });
      }
    } else if (ts.isArrayTypeNode(node)) {
      const parent = node.parent;
      const isReadonlyArr =
        ts.isTypeOperatorNode(parent) && parent.operator === ts.SyntaxKind.ReadonlyKeyword;
      if (!isReadonlyArr) {
        syntaxFacts.push({ kind: "nonReadonlyArray", detail: node.getText(sf), span: sp });
      }
    } else if (ts.isTypeReferenceNode(node) && node.typeName.getText(sf) === "Array") {
      syntaxFacts.push({ kind: "nonReadonlyArray", detail: node.getText(sf), span: sp });
    } else if (ts.isVariableDeclarationList(node) && !(node.flags & ts.NodeFlags.Const)) {
      syntaxFacts.push({ kind: "reassignment", detail: "use `const` instead of `let`/`var`", span: sp });
    } else if (
      ts.isPrefixUnaryExpression(node) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      syntaxFacts.push({ kind: "reassignment", detail: node.getText(sf), span: sp });
    } else if (ts.isPostfixUnaryExpression(node)) {
      syntaxFacts.push({ kind: "reassignment", detail: node.getText(sf), span: sp });
    } else if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.kind;
      if (op === ts.SyntaxKind.InKeyword) {
        syntaxFacts.push({ kind: "inOperator", detail: "", span: sp });
      } else if (op >= ts.SyntaxKind.FirstAssignment && op <= ts.SyntaxKind.LastAssignment) {
        syntaxFacts.push({ kind: "reassignment", detail: node.getText(sf), span: sp });
      } else if (
        op === ts.SyntaxKind.SlashToken ||
        op === ts.SyntaxKind.PercentToken ||
        op === ts.SyntaxKind.AsteriskAsteriskToken ||
        op === ts.SyntaxKind.BarToken ||
        op === ts.SyntaxKind.AmpersandToken ||
        op === ts.SyntaxKind.CaretToken ||
        op === ts.SyntaxKind.LessThanLessThanToken ||
        op === ts.SyntaxKind.GreaterThanGreaterThanToken ||
        op === ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken
      ) {
        syntaxFacts.push({ kind: "rawMathOp", detail: ts.tokenToString(op) ?? "", span: sp });
      }
    } else if (ts.isElementAccessExpression(node)) {
      const objType = checker.getTypeAtLocation(node.expression);
      const isArr = isArrayOrReadonlyArray(checker, objType) || checker.isTupleType(objType);
      const idxType = checker.getTypeAtLocation(node.argumentExpression);
      if (!isArr && (idxType.flags & ts.TypeFlags.String)) {
        syntaxFacts.push({ kind: "dynamicIndex", detail: node.getText(sf), span: sp });
      }
    } else if (ts.isExpressionStatement(node)) {
      const exprType = checker.getTypeAtLocation(node.expression);
      if (isEffectType(checker, exprType)) {
        syntaxFacts.push({ kind: "unusedEffect", detail: node.getText(sf), span: sp });
      }
    }

    // Track private `seal` capability escape (returning or passing sealer as value)
    if (ts.isIdentifier(node)) {
      const sealInfo = privateSealMap.get(node.text);
      if (sealInfo) {
        const p = node.parent;
        const isDecl =
          (ts.isBindingElement(p) && p.name === node) ||
          (ts.isVariableDeclaration(p) && p.name === node);
        const isDirectCall =
          (ts.isCallExpression(p) && p.expression === node) ||
          (ts.isPropertyAccessExpression(p) && p.expression === node && p.name.text === "seal");
        const isTypeof = ts.isTypeQueryNode(p);
        if (!isDecl && !isDirectCall && !isTypeof) {
          sealInfo.escaped = true;
        }
      }
    }

    // Call facts & IntRange.seal checks & recursion edges
    if (ts.isCallExpression(node)) {
      const callee = node.expression;
      const calleeText = callee.getText(sf);

      if (calleeText === "runEffect") {
        callFacts.push({ calleeKind: "runEffect", calleeName: "runEffect", callerFn: currentFn, span: sp });
      } else if (ts.isIdentifier(callee)) {
        if (topLevelFnNames.has(callee.text) && currentFn !== "<top>") {
          callEdges.push({ caller: currentFn, callee: callee.text, span: sp });
        }
        const sealInfo = privateSealMap.get(callee.text);
        if (sealInfo) {
          sealInfo.callers.add(currentFn);
        }
        callFacts.push({ calleeKind: "globalApi", calleeName: callee.text, callerFn: currentFn, span: sp });
      } else if (ts.isPropertyAccessExpression(callee)) {
        const methodName = callee.name.text;
        const objType = checker.getTypeAtLocation(callee.expression);
        if (methodName === "seal") {
          const bounds = extractRangeBoundsFromBrandType(checker, objType);
          if (bounds !== undefined) {
            callFacts.push({
              calleeKind: "intRangeSeal",
              calleeName: calleeText,
              callerFn: currentFn,
              span: sp,
            });
            if (isSoundFile && node.arguments.length === 1) {
              const arg0 = node.arguments[0];
              if (arg0) {
                const sealedIr: IntervalExprIR = {
                  seal: {
                    lo: bounds.lo,
                    hi: bounds.hi,
                    arg: dumpIntervalExpr(arg0, checker, localLets),
                  },
                };
                intRangeChecks.push({
                  fnName: currentFn,
                  env: fnIntervalEnv,
                  expr: sealedIr,
                  span: sp,
                });
              }
            }
          }
        } else if (isArrayOrReadonlyArray(checker, objType)) {
          callFacts.push({ calleeKind: "arrayMethod", calleeName: methodName, callerFn: currentFn, span: sp });
        } else {
          callFacts.push({ calleeKind: "globalApi", calleeName: calleeText, callerFn: currentFn, span: sp });
        }
      }
    }

    // Track function context and IntRange-typed parameter env + sequential local `const` bindings
    if (ts.isFunctionDeclaration(node) && node.name && node.body) {
      for (const tp of node.typeParameters ?? []) walk(tp, node.name.text, fnIntervalEnv, localLets);
      const nextEnv: IntervalVarIR[] = [];
      for (const p of node.parameters) {
        walk(p, node.name.text, fnIntervalEnv, localLets);
        if (ts.isIdentifier(p.name)) {
          const bounds = extractRangeBoundsFromType(checker, checker.getTypeAtLocation(p));
          if (bounds) nextEnv.push({ name: p.name.text, lo: bounds.lo, hi: bounds.hi });
        }
      }
      if (node.type) walk(node.type, node.name.text, fnIntervalEnv, localLets);
      walkBlock(node.body, node.name.text, nextEnv, []);
      return;
    }

    if (ts.isBlock(node)) {
      walkBlock(node, currentFn, fnIntervalEnv, localLets);
      return;
    }

    ts.forEachChild(node, (child) => walk(child, currentFn, fnIntervalEnv, localLets));
  }

  function walkBlock(
    block: ts.Block,
    currentFn: string,
    fnIntervalEnv: readonly IntervalVarIR[],
    incomingLets: readonly (readonly [string, ts.Expression])[],
  ): void {
    const lets: (readonly [string, ts.Expression])[] = [...incomingLets];
    for (const st of block.statements) {
      walk(st, currentFn, fnIntervalEnv, lets);
      if (ts.isVariableStatement(st) && (st.declarationList.flags & ts.NodeFlags.Const)) {
        for (const decl of st.declarationList.declarations) {
          if (ts.isIdentifier(decl.name) && decl.initializer) {
            const t = checker.getTypeAtLocation(decl);
            if (t.flags & (ts.TypeFlags.Number | ts.TypeFlags.NumberLike)) {
              lets.push([decl.name.text, decl.initializer]);
            }
          }
        }
      }
    }
  }

  walk(sf, "<top>", [], []);

  // Finalize seal escape & caller lists back into `sealedDecls`
  const finalizedSealedDecls: SealedDeclIR[] = sealedDecls.map((decl, idx) => {
    const info = [...privateSealMap.values()].find((v) => v.declIdx === idx);
    if (!info) return decl;
    return {
      ...decl,
      sealExported: info.exported,
      sealEscaped: info.escaped,
      sealCallers: [...info.callers],
    };
  });

  return {
    filePath,
    sigFilePath,
    isSoundFile,
    imports,
    syntaxFacts,
    callFacts,
    sealedDecls: finalizedSealedDecls,
    intRangeDecls,
    intRangeChecks,
    externalDecls,
    lawDecls,
    defineRules,
    exportedDecls,
    callEdges,
    waivers,
  };
}
