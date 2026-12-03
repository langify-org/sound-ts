// Ultra-thin TypeScript Compiler API bridge to Lean 4's `sound-ts-kernel`.
// ZERO SoundTS policy logic lives here: it mechanically dumps every `ts.SourceFile` via ONE
// generic recursive `dumpNode` plus ONE `ts.Type` interner (`typeTable`) directly to Lean.

import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";

export interface SpanIR { readonly line: number; readonly col: number }
export interface DiagnosticIR { readonly filePath: string; readonly code: string; readonly message: string; readonly span: SpanIR }
export interface ExternalStampIR { readonly localName: string; readonly externalName: string }
export interface ModuleAxiomsIR {
  readonly filePath: string;
  readonly isTargetFile: boolean;
  readonly platform: string;
  readonly testingAxioms: readonly string[];
  readonly externalAxioms: readonly string[];
  readonly mutantWaivers: readonly string[];
  readonly externalStamps: readonly ExternalStampIR[];
}
export interface CheckResponseIR {
  readonly ok: boolean;
  readonly diagnostics: readonly DiagnosticIR[];
  readonly axioms: readonly ModuleAxiomsIR[];
}

export const DEFAULT_COMPILER_OPTIONS: ts.CompilerOptions = {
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

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const defaultKernelPath = path.resolve(__dirname, "../../../formal/.lake/build/bin/sound-ts-kernel");
export const runtimeNormPath = safeRealPath(path.resolve(__dirname, "./runtime.ts"));

const CANONICAL_KIND = new Map<number, string>();
for (const [name, val] of Object.entries(ts.SyntaxKind)) {
  if (typeof val === "number" && !name.startsWith("First") && !name.startsWith("Last") && !CANONICAL_KIND.has(val)) {
    CANONICAL_KIND.set(val, name);
  }
}
const kindName = (k: ts.SyntaxKind): string => CANONICAL_KIND.get(k) ?? ts.SyntaxKind[k] ?? "Unknown";

export function safeRealPath(p: string): string {
  try { return fs.realpathSync(p); } catch { return path.resolve(p); }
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

/** Shared `ts.Program` factory resolving `"sound-ts"` to `runtime.ts`, with optional in-memory
    virtual files (symlink-safe lookup) and `oldProgram` reuse across `dumpFiles` and `cli.ts`. */
export function createSoundTsProgram(
  rootNames: readonly string[],
  compilerOptions: ts.CompilerOptions,
  virtualFiles?: ReadonlyMap<string, string>,
  oldProgram?: ts.Program,
): ts.Program {
  const baseHost = ts.createCompilerHost(compilerOptions);
  const vGet = (f: string): string | undefined =>
    virtualFiles?.get(path.resolve(f)) ?? virtualFiles?.get(safeRealPath(f));
  const host: ts.CompilerHost = {
    ...baseHost,
    fileExists: (f) => vGet(f) !== undefined || baseHost.fileExists(f),
    readFile: (f) => vGet(f) ?? baseHost.readFile(f),
    getSourceFile: (f, lv, onErr, sc) => {
      const v = vGet(f);
      return v !== undefined ? ts.createSourceFile(f, v, lv) : baseHost.getSourceFile(f, lv, onErr, sc);
    },
    resolveModuleNameLiterals: (lits, containingFile, redirected, opts) =>
      lits.map((lit) =>
        lit.text === "sound-ts"
          ? { resolvedModule: { resolvedFileName: runtimeNormPath, extension: ts.Extension.Ts, isExternalLibraryImport: false } }
          : ts.resolveModuleName(lit.text, containingFile, opts, host, undefined, redirected),
      ),
  };
  return ts.createProgram(rootNames, compilerOptions, host, oldProgram);
}

// --- 1. Mechanical `ts.Type` Interner (`typeTable` — ZERO SoundTS policy!) ---

const TPARAM_FLAGS =
  ts.TypeFlags.TypeParameter | ts.TypeFlags.Index | ts.TypeFlags.IndexedAccess |
  ts.TypeFlags.Conditional | ts.TypeFlags.Substitution;
const OTHER_FLAGS = ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.ESSymbolLike | ts.TypeFlags.NonPrimitive;
const BAD_TUP_ELEM = ts.ElementFlags.Optional | ts.ElementFlags.Rest | ts.ElementFlags.Variadic;

function isDeclaredInRuntime(sym: ts.Symbol | undefined): boolean {
  return Boolean(sym && (sym.getDeclarations() ?? []).some((d) => safeRealPath(d.getSourceFile().fileName) === runtimeNormPath));
}

function isDefaultLibSymbol(program: ts.Program, sym: ts.Symbol | undefined): boolean {
  const decls = sym?.getDeclarations() ?? [];
  return decls.length > 0 && decls.every((d) => program.isSourceFileDefaultLibrary(d.getSourceFile()) && !ts.isMappedTypeNode(d));
}

function isMutableProp(p: ts.Symbol, ownerType: ts.Type): boolean {
  const ownerDecl = ownerType.getSymbol()?.getDeclarations()?.[0];
  if (ownerDecl && ts.isMappedTypeNode(ownerDecl) && ownerDecl.readonlyToken &&
      ownerDecl.readonlyToken.kind !== ts.SyntaxKind.MinusToken) return false;
  return (p.getDeclarations() ?? []).some((d) =>
    ts.isPropertyAssignment(d) || ts.isShorthandPropertyAssignment(d) ||
    (ts.isPropertySignature(d) && !(ts.getModifiers(d) ?? []).some((m) => m.kind === ts.SyntaxKind.ReadonlyKeyword)),
  );
}

export function resolveRuntimeSym(node: ts.Node, checker: ts.TypeChecker): string {
  const target = ts.isIdentifier(node) ? node : ts.isPropertyAccessExpression(node) ? node.name : undefined;
  let sym = target ? checker.getSymbolAtLocation(target) : undefined;
  if (sym && (sym.flags & ts.SymbolFlags.Alias)) sym = checker.getAliasedSymbol(sym);
  return isDeclaredInRuntime(sym) ? sym!.getName() : "";
}

function createTypeInterner(checker: ts.TypeChecker, program: ts.Program) {
  const typeTable: unknown[] = [];
  const ids = new Map<ts.Type, number>();

  function intern(t: ts.Type): number {
    const hit = ids.get(t);
    if (hit !== undefined) return hit;
    const id = typeTable.length;
    ids.set(t, id);
    typeTable.push("other");
    typeTable[id] = dumpRawType(t);
    return id;
  }

  function dumpRawType(t: ts.Type): unknown {
    const f = t.flags;
    if (f & ts.TypeFlags.Never) return { prim: { kind: "never" } };
    if (t.isNumberLiteral()) return { numLit: { text: String(t.value) } };
    if (f & ts.TypeFlags.NumberLike) return { prim: { kind: "number" } };
    if (t.isStringLiteral()) return { strLit: { text: t.value } };
    if (f & ts.TypeFlags.StringLike) return { prim: { kind: "string" } };
    if (f & ts.TypeFlags.BooleanLiteral) return { boolLit: { val: checker.typeToString(t) === "true" } };
    if (f & ts.TypeFlags.BooleanLike) return { prim: { kind: "boolean" } };
    if (f & ts.TypeFlags.BigIntLike) return { prim: { kind: "bigint" } };
    if (f & ts.TypeFlags.Undefined) return { prim: { kind: "undefined" } };
    if (f & ts.TypeFlags.Null) return { prim: { kind: "null" } };
    if (f & ts.TypeFlags.Void) return { prim: { kind: "void" } };
    if (f & OTHER_FLAGS) return { prim: { kind: "other" } };
    if (f & TPARAM_FLAGS) {
      const base = checker.getBaseConstraintOfType(t);
      return { tparam: { baseId: base ? intern(base) : null } };
    }
    if (t.isUnion()) return { union: { members: t.types.map(intern) } };
    if (t.isIntersection()) return { inter: { members: t.types.map(intern) } };
    if (!(f & ts.TypeFlags.Object)) return "other";
    if (checker.isTupleType(t)) {
      const target = (t as ts.TypeReference).target as ts.TupleType;
      const isFixed = !target.hasRestElement && target.elementFlags.every((ef) => (ef & BAD_TUP_ELEM) === 0);
      return {
        tuple: {
          isReadonly: Boolean(target.readonly), isFixed,
          elems: checker.getTypeArguments(t as ts.TypeReference).map(intern),
        },
      };
    }
    const sym = t.getSymbol();
    if (checker.isArrayType(t) || sym?.getName() === "ReadonlyArray") {
      const el = checker.getIndexTypeOfType(t, ts.IndexKind.Number);
      return { array: { isReadonly: sym?.getName() === "ReadonlyArray", elemId: intern(el ?? checker.getAnyType()) } };
    }
    const origin = isDeclaredInRuntime(sym) ? "runtime" : isDefaultLibSymbol(program, sym) ? "defaultLib" : "user";
    const symName = sym?.getName() ?? "";
    const typeArgs = ((t as ts.ObjectType).objectFlags & ts.ObjectFlags.Reference)
      ? checker.getTypeArguments(t as ts.TypeReference).map(intern)
      : [];
    if (origin === "defaultLib" || (origin === "runtime" && symName !== "" && symName !== "__type" && symName !== "__object")) {
      return { record: { origin, symName, typeArgs, props: [] } };
    }
    const sigs = t.getCallSignatures();
    if (sigs.length > 0) {
      return {
        fn: {
          sigs: sigs.map((s) => [s.getParameters().map((p) => intern(checker.getTypeOfSymbol(p))), intern(s.getReturnType())]),
        },
      };
    }
    const props = t.getProperties().map((p) => ({
      name: p.name, tyId: intern(checker.getTypeOfSymbol(p)), isMutable: isMutableProp(p, t),
      fromRuntime: isDeclaredInRuntime(p), fromDefaultLib: isDefaultLibSymbol(program, p),
    }));
    return { record: { origin, symName, typeArgs, props } };
  }

  function metaOf(node: ts.Node) {
    try {
      const t = checker.getTypeAtLocation(node);
      const ct = ts.isExpression(node) ? checker.getContextualType(node) : undefined;
      const callArgPairs: [number, number][] = [];
      if (ts.isCallExpression(node) && resolveRuntimeSym(node.expression, checker) === "") {
        const decl = checker.getResolvedSignature(node)?.declaration;
        if (decl && (ts.isFunctionLike(decl) || ts.isCallSignatureDeclaration(decl) || ts.isFunctionTypeNode(decl)) && decl.typeParameters?.length) {
          node.typeArguments?.forEach((ta, i) => {
            const c = decl.typeParameters?.[i]?.constraint;
            if (c) callArgPairs.push([intern(checker.getTypeFromTypeNode(ta)), intern(checker.getTypeFromTypeNode(c))]);
          });
          node.arguments.forEach((arg, i) => {
            const dp = decl.parameters[i];
            if (dp) callArgPairs.push([intern(checker.getTypeAtLocation(arg)), intern(checker.getTypeAtLocation(dp))]);
          });
        }
      }
      return {
        tyId: intern(t),
        ctxTyId: ct ? intern(ct) : null,
        typeText: checker.typeToString(t, undefined, ts.TypeFormatFlags.NoTruncation),
        soundTsSymbol: resolveRuntimeSym(node, checker),
        callArgPairs,
      };
    } catch {
      return undefined;
    }
  }

  return { typeTable, intern, metaOf };
}

// --- 2. Single Generic Mechanical AST Dumper (`dumpNode` — ZERO per-construct AST logic!) ---

function resolveImportInfo(
  node: ts.ImportDeclaration | ts.ExportDeclaration,
  filePath: string,
  program: ts.Program,
  compilerOptions: ts.CompilerOptions,
): readonly [string, string] {
  if (!node.moduleSpecifier || !ts.isStringLiteral(node.moduleSpecifier)) return ["", "other"];
  const spec = node.moduleSpecifier.text;
  if (spec === "sound-ts") return [runtimeNormPath, "sound-ts"];
  const modRes = ts.resolveModuleName(spec, filePath, compilerOptions, ts.sys);
  let resolved = modRes.resolvedModule?.resolvedFileName ? safeRealPath(modRes.resolvedModule.resolvedFileName) : "";
  if (!resolved && spec.startsWith(".")) {
    const cand = path.resolve(path.dirname(filePath), spec);
    if (program.getSourceFile(cand) || fs.existsSync(cand)) resolved = safeRealPath(cand);
  }
  if (resolved === runtimeNormPath) return [resolved, "sound-ts"];
  if (resolved.endsWith(".sound.ts")) return [resolved, "sound-file"];
  if (resolved.endsWith(".sig.ts")) return [resolved, "sig-file"];
  if (resolved.endsWith(".raw.ts")) return [resolved, "raw-file"];
  return [resolved, "other"];
}

function dumpSourceFileAst(
  sf: ts.SourceFile,
  filePath: string,
  checker: ts.TypeChecker,
  program: ts.Program,
  compilerOptions: ts.CompilerOptions,
  interner: ReturnType<typeof createTypeInterner>,
): unknown[] {
  const isChild = (p: ts.Node, v: unknown): v is ts.Node =>
    Boolean(v && typeof v === "object" && "kind" in v && "pos" in v && v !== p &&
      (v as ts.Node).pos >= p.pos && (v as ts.Node).end <= p.end);

  function dumpNode(n: ts.Node): Record<string, unknown> {
    const pos = sf.getLineAndCharacterOfPosition(n.getStart(sf));
    const o: Record<string, unknown> = { kind: kindName(n.kind), span: { line: pos.line + 1, col: pos.character + 1 } };
    if (ts.isIdentifier(n) || ts.isPrivateIdentifier(n) || ts.isStringLiteralLike(n) || ts.isNumericLiteral(n)) o["text"] = n.text;
    if (ts.isVariableDeclarationList(n)) {
      o["declKind"] = n.flags & ts.NodeFlags.Const ? "const" : n.flags & ts.NodeFlags.Let ? "let" : "var";
    }
    if (ts.isPrefixUnaryExpression(n) || ts.isTypeOperatorNode(n)) o["operator"] = kindName(n.operator);
    if (ts.isExpression(n) || ts.isVariableDeclaration(n) || ts.isParameter(n)) o["tm"] = interner.metaOf(n) ?? null;
    if (ts.isNumericLiteral(n)) o["srcText"] = n.getText(sf);
    if (ts.isTypeReferenceNode(n)) {
      const instPairs: [number, number][] = [];
      let sym = checker.getSymbolAtLocation(n.typeName);
      if (sym && (sym.flags & ts.SymbolFlags.Alias)) sym = checker.getAliasedSymbol(sym);
      const decl = sym?.declarations?.[0];
      if (decl && (ts.isTypeAliasDeclaration(decl) || ts.isInterfaceDeclaration(decl)) &&
          !isDeclaredInRuntime(sym) && decl.typeParameters && n.typeArguments) {
        n.typeArguments.forEach((ta, i) => {
          const c = decl.typeParameters?.[i]?.constraint;
          if (c) instPairs.push([interner.intern(checker.getTypeFromTypeNode(ta)), interner.intern(checker.getTypeFromTypeNode(c))]);
        });
      }
      o["instPairs"] = instPairs;
    }
    if (ts.isImportDeclaration(n) || (ts.isExportDeclaration(n) && n.moduleSpecifier)) {
      const [resolvedFile, resolvedKind] = resolveImportInfo(n, filePath, program, compilerOptions);
      o["resolvedFile"] = resolvedFile;
      o["resolvedKind"] = resolvedKind;
    }
    for (const [k, v] of Object.entries(n)) {
      if (k === "parent" || k === "original" || k === "jsDoc" || v === undefined) continue;
      if (Array.isArray(v) && v.every((x) => isChild(n, x))) o[k] = v.map(dumpNode);
      else if (isChild(n, v)) o[k] = dumpNode(v);
      else if (k === "isTypeOnly" && typeof v === "boolean") o[k] = v;
    }
    return o;
  }

  return sf.statements.map(dumpNode);
}

export function dumpFiles(
  filePaths: readonly string[],
  compilerOptions?: ts.CompilerOptions,
): { readonly files: readonly unknown[]; readonly typeTable: readonly unknown[]; readonly program: ts.Program } {
  const absPaths = filePaths.map((p) => safeRealPath(p));
  const options = compilerOptions ?? DEFAULT_COMPILER_OPTIONS;
  const program = createSoundTsProgram(absPaths, options);
  const checker = program.getTypeChecker();
  const interner = createTypeInterner(checker, program);
  const targetSet = new Set(absPaths);
  const files: unknown[] = [];

  for (const sf of program.getSourceFiles()) {
    const resolvedPath = safeRealPath(sf.fileName);
    if (sf.isDeclarationFile || resolvedPath === runtimeNormPath || resolvedPath.includes(`${path.sep}node_modules${path.sep}`)) continue;
    if (resolvedPath.endsWith(".sig.ts") || resolvedPath.endsWith(".raw.ts")) continue;
    const isSoundFile = resolvedPath.endsWith(".sound.ts"), isTargetFile = targetSet.has(resolvedPath);
    if (!isTargetFile && !isSoundFile) continue;
    const waivers = [...sf.getFullText().matchAll(/\/\/\s*sound-ts-waive:\s*(.+)/g)].map((m) => m[1]?.trim() ?? "").filter(Boolean);
    files.push({
      filePath: resolvedPath,
      isSoundFile,
      isTargetFile,
      waivers,
      items: dumpSourceFileAst(sf, resolvedPath, checker, program, options, interner),
    });
  }
  return { files, typeTable: interner.typeTable, program };
}
