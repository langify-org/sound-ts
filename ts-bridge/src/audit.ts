// Zero-Loophole Static Auditor & SHA-256 Spec Lock Verifier for the Conditional 100% Proof Gate
import * as crypto from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";
import * as url from "node:url";
import ts from "typescript";

const THIS_DIR = path.dirname(url.fileURLToPath(import.meta.url));
export const SOUND_RUNTIME_ABS = path.resolve(THIS_DIR, "runtime.ts");

export interface EquivalentMutantEntry {
  readonly file: string;
  readonly line: number;
  readonly kind: string;
  readonly original: string;
  readonly mutated: string;
  readonly reason: string;
}

export interface SoundTsThresholds {
  readonly minMutationScore?: number;
  readonly minPbtRunsPerProperty?: number;
  readonly requireSpecLock?: boolean;
  readonly require100ExportCoverage?: boolean;
  readonly requireWitnessCrossCheck?: boolean;
}

export interface SoundTsProjectConfig {
  readonly name: string;
  readonly core: readonly string[];
  readonly shell?: readonly string[];
  readonly specs: readonly string[];
  readonly trustedImports?: {
    readonly core?: readonly string[];
    readonly shell?: readonly string[];
  };
  readonly equivalentMutants?: readonly EquivalentMutantEntry[];
  readonly thresholds?: SoundTsThresholds;
  readonly lockfile?: string;
}

export type AuditDiagCode =
  | "LockfileMissing"
  | "SpecTampered"
  | "ForbiddenSuppression"
  | "ForbiddenAny"
  | "ForbiddenNonNullAssertion"
  | "ForbiddenUnsafeCast"
  | "ForbiddenDynamicEscape"
  | "ForbiddenDynamicImport"
  | "UntrustedImportInCore"
  | "UntrustedImportInShell"
  | "ForbiddenSuppressionInSpec"
  | "ForbiddenMockInSpec"
  | "ForbiddenSkippedSpec"
  | "TrivialTautologySpec"
  | "MissingExportCoverage";

export interface AuditDiagnostic {
  readonly code: AuditDiagCode;
  readonly file: string;
  readonly line: number;
  readonly col: number;
  readonly message: string;
}

export interface ProjectLockManifest {
  readonly version: 1;
  readonly specHashes: Readonly<Record<string, string>>;
  readonly trustedImportsHash: string;
  readonly equivalentMutantsHash: string;
  readonly thresholdsHash: string;
  readonly manifestHash: string;
}

function stableStringify(v: unknown): string {
  if (v === null || typeof v !== "object") {
    return JSON.stringify(v);
  }
  if (Array.isArray(v)) {
    return `[${v.map(stableStringify).join(",")}]`;
  }
  const obj = v as Record<string, unknown>;
  const keys = Object.keys(obj).sort();
  return `{${keys.map((k) => `${JSON.stringify(k)}:${stableStringify(obj[k])}`).join(",")}}`;
}

function sha256Text(text: string): string {
  return crypto.createHash("sha256").update(text, "utf8").digest("hex");
}

function toPosixRel(projectDir: string, relOrAbs: string): string {
  const abs = path.resolve(projectDir, relOrAbs);
  return path.relative(projectDir, abs).split(path.sep).join("/");
}

export function loadProjectConfig(projectDir: string): {
  configPath: string;
  config: SoundTsProjectConfig;
} {
  const absDir = path.resolve(projectDir);
  const configPath = path.join(absDir, "sound-ts.config.json");
  if (!fs.existsSync(configPath)) {
    throw new Error(`Missing sound-ts.config.json in ${absDir}`);
  }
  const config = JSON.parse(fs.readFileSync(configPath, "utf8")) as SoundTsProjectConfig;
  return { configPath, config };
}

export function getLockfilePath(projectDir: string, config: SoundTsProjectConfig): string {
  return path.resolve(projectDir, config.lockfile ?? "sound-ts.lock.json");
}

export function computeProjectLock(
  projectDir: string,
  config: SoundTsProjectConfig,
): ProjectLockManifest {
  const absDir = path.resolve(projectDir);
  const specHashes: Record<string, string> = {};
  for (const rel of [...config.specs].sort()) {
    const key = toPosixRel(absDir, rel);
    const absSpec = path.resolve(absDir, rel);
    if (!fs.existsSync(absSpec)) {
      throw new Error(`Configured spec file does not exist: ${absSpec}`);
    }
    specHashes[key] = sha256Text(fs.readFileSync(absSpec, "utf8"));
  }
  const trustedImportsHash = sha256Text(
    stableStringify({
      core: [...(config.trustedImports?.core ?? [])].sort(),
      shell: [...(config.trustedImports?.shell ?? [])].sort(),
    }),
  );
  const equivalentMutantsHash = sha256Text(stableStringify(config.equivalentMutants ?? []));
  const thresholdsHash = sha256Text(stableStringify(config.thresholds ?? {}));
  const manifestHash = sha256Text(
    stableStringify({ specHashes, trustedImportsHash, equivalentMutantsHash, thresholdsHash }),
  );
  return {
    version: 1,
    specHashes,
    trustedImportsHash,
    equivalentMutantsHash,
    thresholdsHash,
    manifestHash,
  };
}

export function writeProjectLock(projectDir: string, config: SoundTsProjectConfig): {
  lockPath: string;
  manifest: ProjectLockManifest;
} {
  const lockPath = getLockfilePath(projectDir, config);
  const manifest = computeProjectLock(projectDir, config);
  fs.writeFileSync(lockPath, `${JSON.stringify(manifest, null, 2)}\n`, "utf8");
  return { lockPath, manifest };
}

export function verifyProjectLock(
  projectDir: string,
  config: SoundTsProjectConfig,
): { ok: boolean; diagnostics: AuditDiagnostic[]; manifest: ProjectLockManifest } {
  const lockPath = getLockfilePath(projectDir, config);
  const current = computeProjectLock(projectDir, config);
  const diags: AuditDiagnostic[] = [];

  if (!fs.existsSync(lockPath)) {
    diags.push({
      code: "LockfileMissing",
      file: lockPath,
      line: 1,
      col: 1,
      message: `Spec lockfile missing (${path.basename(lockPath)}); run 'verify --update-lock' after human spec review`,
    });
    return { ok: false, diagnostics: diags, manifest: current };
  }

  let locked: ProjectLockManifest;
  try {
    locked = JSON.parse(fs.readFileSync(lockPath, "utf8")) as ProjectLockManifest;
  } catch (err) {
    diags.push({
      code: "SpecTampered",
      file: lockPath,
      line: 1,
      col: 1,
      message: `Corrupted lockfile JSON: ${err instanceof Error ? err.message : String(err)}`,
    });
    return { ok: false, diagnostics: diags, manifest: current };
  }

  const allSpecKeys = new Set([
    ...Object.keys(current.specHashes),
    ...Object.keys(locked.specHashes ?? {}),
  ]);
  for (const key of allSpecKeys) {
    const absSpec = path.resolve(projectDir, key);
    if (!(key in current.specHashes)) {
      diags.push({
        code: "SpecTampered",
        file: absSpec,
        line: 1,
        col: 1,
        message: `Locked spec file '${key}' was removed from config.specs`,
      });
    } else if (!(key in (locked.specHashes ?? {}))) {
      diags.push({
        code: "SpecTampered",
        file: absSpec,
        line: 1,
        col: 1,
        message: `Unapproved spec file '${key}' missing from lockfile`,
      });
    } else if (current.specHashes[key] !== locked.specHashes[key]) {
      diags.push({
        code: "SpecTampered",
        file: absSpec,
        line: 1,
        col: 1,
        message: `Spec file '${key}' SHA-256 digest does not match human-approved lockfile`,
      });
    }
  }

  if (current.trustedImportsHash !== locked.trustedImportsHash) {
    diags.push({
      code: "SpecTampered",
      file: path.resolve(projectDir, "sound-ts.config.json"),
      line: 1,
      col: 1,
      message: "trustedImports in sound-ts.config.json modified without human lock approval",
    });
  }
  if (current.equivalentMutantsHash !== locked.equivalentMutantsHash) {
    diags.push({
      code: "SpecTampered",
      file: path.resolve(projectDir, "sound-ts.config.json"),
      line: 1,
      col: 1,
      message: "equivalentMutants allowlist modified without human lock approval",
    });
  }
  if (current.thresholdsHash !== locked.thresholdsHash) {
    diags.push({
      code: "SpecTampered",
      file: path.resolve(projectDir, "sound-ts.config.json"),
      line: 1,
      col: 1,
      message: "thresholds modified without human lock approval",
    });
  }

  return { ok: diags.length === 0, diagnostics: diags, manifest: current };
}

function locOfPos(sf: ts.SourceFile, pos: number): { line: number; col: number } {
  const lc = sf.getLineAndCharacterOfPosition(pos);
  return { line: lc.line + 1, col: lc.character + 1 };
}

function scanSuppressionComments(
  sf: ts.SourceFile,
  sourceText: string,
  code: "ForbiddenSuppression" | "ForbiddenSuppressionInSpec",
  out: AuditDiagnostic[],
): void {
  const scanner = ts.createScanner(ts.ScriptTarget.ES2023, false, ts.LanguageVariant.Standard, sourceText);
  while (true) {
    const token = scanner.scan();
    if (token === ts.SyntaxKind.EndOfFileToken) break;
    if (
      token === ts.SyntaxKind.SingleLineCommentTrivia ||
      token === ts.SyntaxKind.MultiLineCommentTrivia
    ) {
      const comment = scanner.getTokenText();
      if (/@ts-ignore|@ts-expect-error|@ts-nocheck|eslint-disable/i.test(comment)) {
        const { line, col } = locOfPos(sf, scanner.getTokenStart());
        out.push({
          code,
          file: sf.fileName,
          line,
          col,
          message: `Forbidden type-check/lint suppression directive in comment: ${comment.trim().slice(0, 60)}`,
        });
      }
    }
  }
}

function resolveImportSpecifier(fromFile: string, spec: string): string | undefined {
  if (!spec.startsWith(".")) return undefined;
  const baseDir = path.dirname(fromFile);
  const candidates = [
    path.resolve(baseDir, spec),
    path.resolve(baseDir, `${spec}.ts`),
    path.resolve(baseDir, `${spec}.tsx`),
    path.resolve(baseDir, spec, "index.ts"),
  ];
  for (const c of candidates) {
    if (fs.existsSync(c) && fs.statSync(c).isFile()) return c;
  }
  return path.resolve(baseDir, spec);
}

function hasExportMod(node: ts.HasModifiers): boolean {
  return ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false;
}

function unwrapExpr(node: ts.Expression): ts.Expression {
  let cur = node;
  while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
  return cur;
}

export function collectExportedFunctions(sf: ts.SourceFile): string[] {
  const exported: string[] = [];
  const localCallable = new Set<string>();
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
      localCallable.add(stmt.name.text);
      if (hasExportMod(stmt)) exported.push(stmt.name.text);
    } else if (ts.isVariableStatement(stmt)) {
      const isExport = hasExportMod(stmt);
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name) || !decl.initializer) continue;
        const init = unwrapExpr(decl.initializer);
        if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) {
          localCallable.add(decl.name.text);
          if (isExport) exported.push(decl.name.text);
        }
      }
    } else if (ts.isExportDeclaration(stmt) && !stmt.moduleSpecifier && stmt.exportClause && ts.isNamedExports(stmt.exportClause)) {
      for (const el of stmt.exportClause.elements) {
        const localName = (el.propertyName ?? el.name).text;
        if (localCallable.has(localName)) exported.push(el.name.text);
      }
    }
  }
  return [...new Set(exported)];
}

const DYNAMIC_ESCAPE_IDENTS = new Set([
  "eval",
  "Proxy",
  "Reflect",
  "globalThis",
  "window",
  "process",
  "__proto__",
]);

export function auditImplFile(
  filePath: string,
  layer: "core" | "shell",
  projectDir: string,
  config: SoundTsProjectConfig,
): { diagnostics: AuditDiagnostic[]; exportedFunctions: string[] } {
  const absFile = path.resolve(filePath);
  const sourceText = fs.readFileSync(absFile, "utf8");
  const sf = ts.createSourceFile(absFile, sourceText, ts.ScriptTarget.ES2023, true);
  const diags: AuditDiagnostic[] = [];

  scanSuppressionComments(sf, sourceText, "ForbiddenSuppression", diags);

  const absDir = path.resolve(projectDir);
  const coreSet = new Set(config.core.map((p) => path.resolve(absDir, p)));
  const shellSet = new Set((config.shell ?? []).map((p) => path.resolve(absDir, p)));
  const trustedSet = new Set(
    layer === "core"
      ? (config.trustedImports?.core ?? [])
      : [...(config.trustedImports?.core ?? []), ...(config.trustedImports?.shell ?? [])],
  );

  function checkModuleSpecifier(specNode: ts.StringLiteral): void {
    const specText = specNode.text;
    const { line, col } = locOfPos(sf, specNode.getStart(sf));
    const resolved = resolveImportSpecifier(absFile, specText);
    if (resolved) {
      if (resolved === SOUND_RUNTIME_ABS || coreSet.has(resolved)) return;
      if (layer === "shell" && shellSet.has(resolved)) return;
      if (trustedSet.has(specText)) return;
      diags.push({
        code: layer === "core" ? "UntrustedImportInCore" : "UntrustedImportInShell",
        file: absFile,
        line,
        col,
        message: `Relative import '${specText}' escapes approved ${layer} trust boundary`,
      });
      return;
    }
    if (!trustedSet.has(specText)) {
      diags.push({
        code: layer === "core" ? "UntrustedImportInCore" : "UntrustedImportInShell",
        file: absFile,
        line,
        col,
        message: `External import '${specText}' is not allowlisted in trustedImports.${layer}`,
      });
    }
  }

  function visit(node: ts.Node): void {
    if (node.kind === ts.SyntaxKind.AnyKeyword) {
      const { line, col } = locOfPos(sf, node.getStart(sf));
      diags.push({
        code: "ForbiddenAny",
        file: absFile,
        line,
        col,
        message: "Explicit `any` type annotation is forbidden in SoundTs audited modules",
      });
    } else if (ts.isNonNullExpression(node)) {
      const { line, col } = locOfPos(sf, node.getStart(sf));
      diags.push({
        code: "ForbiddenNonNullAssertion",
        file: absFile,
        line,
        col,
        message: `Forbidden non-null assertion '${node.getText(sf)}'`,
      });
    } else if (ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) {
      const { line, col } = locOfPos(sf, node.getStart(sf));
      diags.push({
        code: "ForbiddenUnsafeCast",
        file: absFile,
        line,
        col,
        message: `Forbidden unsafe cast '${node.getText(sf).slice(0, 60)}'`,
      });
    } else if (ts.isDeleteExpression(node)) {
      const { line, col } = locOfPos(sf, node.getStart(sf));
      diags.push({
        code: "ForbiddenDynamicEscape",
        file: absFile,
        line,
        col,
        message: "Forbidden `delete` mutation expression",
      });
    } else if (ts.isNewExpression(node) && ts.isIdentifier(node.expression) && node.expression.text === "Function") {
      const { line, col } = locOfPos(sf, node.getStart(sf));
      diags.push({
        code: "ForbiddenDynamicEscape",
        file: absFile,
        line,
        col,
        message: "Forbidden `new Function(...)` dynamic code execution",
      });
    } else if (ts.isPropertyAccessExpression(node)) {
      const txt = `${node.expression.getText(sf)}.${node.name.text}`;
      if (txt === "Object.assign" || txt === "Object.setPrototypeOf" || node.name.text === "__proto__") {
        const { line, col } = locOfPos(sf, node.getStart(sf));
        diags.push({
          code: "ForbiddenDynamicEscape",
          file: absFile,
          line,
          col,
          message: `Forbidden dynamic reflection/mutation escape '${txt}'`,
        });
      }
    } else if (ts.isIdentifier(node) && DYNAMIC_ESCAPE_IDENTS.has(node.text)) {
      // Skip property declarations / non-value property names; flag expression identifiers
      const isPropName =
        (ts.isPropertyAccessExpression(node.parent) && node.parent.name === node && node.text !== "__proto__") ||
        (ts.isPropertyAssignment(node.parent) && node.parent.name === node) ||
        (ts.isPropertySignature(node.parent) && node.parent.name === node) ||
        (ts.isImportSpecifier(node.parent) && node.parent.name === node);
      if (!isPropName) {
        const { line, col } = locOfPos(sf, node.getStart(sf));
        diags.push({
          code: "ForbiddenDynamicEscape",
          file: absFile,
          line,
          col,
          message: `Forbidden ambient/dynamic escape identifier '${node.text}'`,
        });
      }
    } else if (ts.isCallExpression(node)) {
      if (node.expression.kind === ts.SyntaxKind.ImportKeyword) {
        const { line, col } = locOfPos(sf, node.getStart(sf));
        diags.push({
          code: "ForbiddenDynamicImport",
          file: absFile,
          line,
          col,
          message: "Forbidden dynamic `import(...)`",
        });
      } else if (ts.isIdentifier(node.expression) && node.expression.text === "require") {
        const { line, col } = locOfPos(sf, node.getStart(sf));
        diags.push({
          code: "ForbiddenDynamicImport",
          file: absFile,
          line,
          col,
          message: "Forbidden dynamic `require(...)`",
        });
      }
    } else if (ts.isImportDeclaration(node) && ts.isStringLiteral(node.moduleSpecifier)) {
      checkModuleSpecifier(node.moduleSpecifier);
    } else if (ts.isExportDeclaration(node) && node.moduleSpecifier && ts.isStringLiteral(node.moduleSpecifier)) {
      checkModuleSpecifier(node.moduleSpecifier);
    }

    ts.forEachChild(node, visit);
  }

  visit(sf);
  return {
    diagnostics: diags,
    exportedFunctions: collectExportedFunctions(sf),
  };
}

function isTrivialConstantTrue(expr: ts.Expression): boolean {
  const u = unwrapExpr(expr);
  if (u.kind === ts.SyntaxKind.TrueKeyword) return true;
  if (
    ts.isPrefixUnaryExpression(u) &&
    u.operator === ts.SyntaxKind.ExclamationToken &&
    unwrapExpr(u.operand).kind === ts.SyntaxKind.FalseKeyword
  ) {
    return true;
  }
  if (
    ts.isBinaryExpression(u) &&
    (u.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken ||
      u.operatorToken.kind === ts.SyntaxKind.EqualsEqualsToken)
  ) {
    const l = unwrapExpr(u.left);
    const r = unwrapExpr(u.right);
    if (
      (ts.isNumericLiteral(l) && ts.isNumericLiteral(r) && l.text === r.text) ||
      (ts.isStringLiteral(l) && ts.isStringLiteral(r) && l.text === r.text)
    ) {
      return true;
    }
  }
  return false;
}

function isTrivialCheckFunction(init: ts.Expression): boolean {
  const fn = unwrapExpr(init);
  if (!ts.isArrowFunction(fn) && !ts.isFunctionExpression(fn)) return false;
  if (!ts.isBlock(fn.body)) {
    return isTrivialConstantTrue(fn.body);
  }
  if (fn.body.statements.length === 1 && ts.isReturnStatement(fn.body.statements[0]!) && fn.body.statements[0]!.expression) {
    return isTrivialConstantTrue(fn.body.statements[0]!.expression);
  }
  return false;
}

export function auditSpecFile(filePath: string): AuditDiagnostic[] {
  const absFile = path.resolve(filePath);
  const sourceText = fs.readFileSync(absFile, "utf8");
  const sf = ts.createSourceFile(absFile, sourceText, ts.ScriptTarget.ES2023, true);
  const diags: AuditDiagnostic[] = [];

  scanSuppressionComments(sf, sourceText, "ForbiddenSuppressionInSpec", diags);

  function visit(node: ts.Node): void {
    if (ts.isPropertyAccessExpression(node)) {
      const full = `${node.expression.getText(sf)}.${node.name.text}`;
      if (
        full === "vi.mock" ||
        full === "jest.mock" ||
        full === "mock.module" ||
        full === "Object.defineProperty" ||
        full === "Reflect.set"
      ) {
        const { line, col } = locOfPos(sf, node.getStart(sf));
        diags.push({
          code: "ForbiddenMockInSpec",
          file: absFile,
          line,
          col,
          message: `Mocking or runtime patching ('${full}') is forbidden in SoundTs specs`,
        });
      }
      if (node.name.text === "skip" || node.name.text === "only" || node.name.text === "todo") {
        const { line, col } = locOfPos(sf, node.getStart(sf));
        diags.push({
          code: "ForbiddenSkippedSpec",
          file: absFile,
          line,
          col,
          message: `Test skipping/focusing ('.${node.name.text}') is forbidden in specs`,
        });
      }
    } else if (ts.isIdentifier(node) && node.text === "sinon") {
      const { line, col } = locOfPos(sf, node.getStart(sf));
      diags.push({
        code: "ForbiddenMockInSpec",
        file: absFile,
        line,
        col,
        message: "Mock library 'sinon' is forbidden in SoundTs specs",
      });
    } else if (ts.isPropertyAssignment(node) && ts.isIdentifier(node.name) && node.name.text === "check") {
      if (isTrivialCheckFunction(node.initializer)) {
        const { line, col } = locOfPos(sf, node.getStart(sf));
        diags.push({
          code: "TrivialTautologySpec",
          file: absFile,
          line,
          col,
          message: "Trivial constant-true `check` predicate weakens spec gate and is forbidden",
        });
      }
    }

    ts.forEachChild(node, visit);
  }

  visit(sf);
  return diags;
}
