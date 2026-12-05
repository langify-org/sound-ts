// Outer-Code Non-Boundary Import Enforcer (`--check-outer-imports`)
// Uses syntax-only `ts.createSourceFile` (no `ts.Program`, no `ts.TypeChecker`) and the Lean
// kernel's `ModuleManifest` metadata to ensure non-test outer JS/TS modules enter verified
// `*.sound.ts` modules ONLY via `[boundary]` exports, Shapes, Secrets, `[value]` constants,
// or erased `import type` declarations.

import * as fs from "node:fs";
import * as path from "node:path";
import ts from "typescript";
import type { Diagnostic, ModuleManifest } from "./cli.ts";

const OUTER_EXTENSIONS = new Set([".ts", ".tsx", ".mts", ".js", ".mjs"]);
const SKIP_DIRS = new Set(["node_modules", "dist", ".lake", ".git"]);
const TEST_FILE_RE = /(?:^|\.)(?:test|spec)\.[^.]+$/;

function toPosixPath(filePath: string): string {
  const posix = filePath.replaceAll("\\", "/");
  return posix === "" ? "" : path.posix.normalize(posix);
}

function isExemptOuterFile(absPath: string): boolean {
  const base = path.basename(absPath);
  if (
    base.endsWith(".sound.ts") ||
    base.endsWith(".sound.js") ||
    base.endsWith(".d.ts") ||
    base.endsWith(".d.mts")
  ) {
    return true;
  }
  return TEST_FILE_RE.test(base);
}

function isOuterSourceFile(absPath: string): boolean {
  if (isExemptOuterFile(absPath)) return false;
  const ext = path.extname(absPath);
  return OUTER_EXTENSIONS.has(ext);
}

function collectOuterFiles(rootDir: string): string[] {
  const out: string[] = [];
  const walk = (dir: string): void => {
    for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
      if (entry.isDirectory()) {
        if (SKIP_DIRS.has(entry.name) || entry.name.startsWith(".")) continue;
        walk(path.join(dir, entry.name));
      } else if (entry.isFile()) {
        const full = path.join(dir, entry.name);
        if (isOuterSourceFile(full)) {
          out.push(full);
        }
      }
    }
  };
  const resolved = path.resolve(rootDir);
  if (fs.existsSync(resolved) && fs.statSync(resolved).isDirectory()) {
    walk(resolved);
  }
  return out.sort();
}

function scriptKindFor(filePath: string): ts.ScriptKind {
  const ext = path.extname(filePath);
  if (ext === ".tsx") return ts.ScriptKind.TSX;
  if (ext === ".js" || ext === ".mjs") return ts.ScriptKind.JS;
  return ts.ScriptKind.TS;
}

function spanAt(sf: ts.SourceFile, pos: number): { readonly line: number; readonly col: number } {
  const { line, character } = sf.getLineAndCharacterOfPosition(pos);
  return { line: line + 1, col: character + 1 };
}

function looksLikeSoundSpecifier(specifier: string): boolean {
  return /(?:^|\/)[^/]+\.sound(?:\.(?:[cm]?ts|[cm]?js))?$/.test(specifier);
}

function hasRuntimeImportSpecifiers(clause: ts.ImportClause | undefined): boolean {
  if (!clause || clause.isTypeOnly) return false;
  if (clause.name) return true;
  const bindings = clause.namedBindings;
  if (!bindings) return false;
  if (ts.isNamespaceImport(bindings)) return true;
  if (ts.isNamedImports(bindings)) {
    return bindings.elements.some((el) => !el.isTypeOnly);
  }
  return false;
}

function hasRuntimeExportSpecifiers(stmt: ts.ExportDeclaration): boolean {
  if (stmt.isTypeOnly) return false;
  if (!stmt.exportClause || ts.isNamespaceExport(stmt.exportClause)) return true;
  if (ts.isNamedExports(stmt.exportClause)) {
    return stmt.exportClause.elements.some((el) => !el.isTypeOnly);
  }
  return false;
}

function resolveSoundModule(
  fromAbsFile: string,
  specifier: string,
  modulesByAbsPath: ReadonlyMap<string, ModuleManifest>,
): ModuleManifest | undefined {
  if (!specifier.startsWith("./") && !specifier.startsWith("../")) {
    return undefined;
  }
  const candidate = path.resolve(path.dirname(fromAbsFile), specifier);
  if (candidate.endsWith(".sound.ts")) {
    return modulesByAbsPath.get(candidate);
  }
  if (candidate.endsWith(".sound.js")) {
    const tsAlias = candidate.slice(0, -".sound.js".length) + ".sound.ts";
    return modulesByAbsPath.get(tsAlias);
  }
  return undefined;
}

function isAllowedOuterValueExport(mod: ModuleManifest, name: string): boolean {
  const kind = mod.exportKinds?.[name];
  if (kind === "boundary" || kind === "value") {
    return true;
  }
  if (mod.effects.some((e) => e.fnName === name && e.isBoundary)) {
    return true;
  }
  if ((mod.shapes ?? []).includes(name)) {
    return true;
  }
  if (mod.exportedSecrets !== undefined) {
    if (mod.exportedSecrets.includes(name)) {
      return true;
    }
  } else if (mod.secrets.includes(name)) {
    if (!mod.brands.some((b) => b.name === name) && kind !== "internal") {
      return true;
    }
  }
  return false;
}

function formatForbiddenReason(mod: ModuleManifest, name: string): string {
  const kind = mod.exportKinds?.[name];
  if (kind === "internal" || mod.effects.some((e) => e.fnName === name && !e.isBoundary)) {
    return `Outer code cannot value-import [internal] function '${name}' from '${mod.filePath}'; call a [boundary] export instead (or use 'import type').`;
  }
  if (mod.brands.some((b) => b.name === name)) {
    return `Outer code cannot value-import Brand/Opaque constructor '${name}' from '${mod.filePath}'; wrap/unwrap inside the owner module (or use 'import type').`;
  }
  return `Outer code cannot value-import non-boundary symbol '${name}' from '${mod.filePath}'; import only [boundary] exports, Shapes, Secrets, [value] constants, or types.`;
}

export function checkOuterImports(
  rootDir: string,
  modules: readonly ModuleManifest[],
  outerFiles?: readonly string[],
): readonly Diagnostic[] {
  const resolvedRoot = path.resolve(rootDir);
  const modulesByAbsPath = new Map<string, ModuleManifest>();
  for (const mod of modules) {
    const absModPath = path.resolve(resolvedRoot, mod.filePath);
    modulesByAbsPath.set(absModPath, mod);
  }

  const candidateFiles =
    outerFiles !== undefined
      ? outerFiles
          .map((f) => path.resolve(resolvedRoot, f))
          .filter((abs) => !isExemptOuterFile(abs))
          .sort()
      : collectOuterFiles(resolvedRoot);

  const diagnostics: Diagnostic[] = [];

  for (const absFile of candidateFiles) {
    const relPath = toPosixPath(path.relative(resolvedRoot, absFile));
    const source = fs.readFileSync(absFile, "utf8");
    const sf = ts.createSourceFile(
      relPath,
      source,
      ts.ScriptTarget.ESNext,
      true,
      scriptKindFor(absFile),
    );

    for (const stmt of sf.statements) {
      if (ts.isImportDeclaration(stmt)) {
        if (!ts.isStringLiteral(stmt.moduleSpecifier)) continue;
        const spec = stmt.moduleSpecifier.text;
        const targetMod = resolveSoundModule(absFile, spec, modulesByAbsPath);
        if (!targetMod) {
          if (looksLikeSoundSpecifier(spec) && hasRuntimeImportSpecifiers(stmt.importClause)) {
            diagnostics.push({
              filePath: relPath,
              code: "E_OUTER_UNRESOLVED_SOUND_IMPORT",
              message: `Outer code imports unresolved SoundTS module '${spec}'; include the target '*.sound.ts' file in the checked project or use a direct relative '.sound.ts'/'.sound.js' path.`,
              span: spanAt(sf, stmt.moduleSpecifier.getStart(sf)),
            });
          }
          continue;
        }

        const clause = stmt.importClause;
        if (!clause || clause.isTypeOnly) continue;

        if (clause.name) {
          diagnostics.push({
            filePath: relPath,
            code: "E_OUTER_NON_BOUNDARY_IMPORT",
            message: `Outer code cannot default-import from '${targetMod.filePath}'; use explicit named imports of [boundary] exports, Shapes, Secrets, [value] constants, or 'import type'.`,
            span: spanAt(sf, clause.name.getStart(sf)),
          });
        }

        const bindings = clause.namedBindings;
        if (bindings && ts.isNamespaceImport(bindings)) {
          diagnostics.push({
            filePath: relPath,
            code: "E_OUTER_NON_BOUNDARY_IMPORT",
            message: `Outer code cannot use namespace import '* as ${bindings.name.text}' from '${targetMod.filePath}'; use explicit named imports of [boundary] exports, Shapes, Secrets, [value] constants, or 'import type'.`,
            span: spanAt(sf, bindings.getStart(sf)),
          });
        } else if (bindings && ts.isNamedImports(bindings)) {
          for (const el of bindings.elements) {
            if (el.isTypeOnly) continue;
            const importedName = (el.propertyName ?? el.name).text;
            if (!isAllowedOuterValueExport(targetMod, importedName)) {
              diagnostics.push({
                filePath: relPath,
                code: "E_OUTER_NON_BOUNDARY_IMPORT",
                message: formatForbiddenReason(targetMod, importedName),
                span: spanAt(sf, el.getStart(sf)),
              });
            }
          }
        }
      } else if (ts.isExportDeclaration(stmt)) {
        if (stmt.isTypeOnly) continue;
        if (!stmt.moduleSpecifier || !ts.isStringLiteral(stmt.moduleSpecifier)) continue;
        const spec = stmt.moduleSpecifier.text;
        const targetMod = resolveSoundModule(absFile, spec, modulesByAbsPath);
        if (!targetMod) {
          if (looksLikeSoundSpecifier(spec) && hasRuntimeExportSpecifiers(stmt)) {
            diagnostics.push({
              filePath: relPath,
              code: "E_OUTER_UNRESOLVED_SOUND_IMPORT",
              message: `Outer code re-exports unresolved SoundTS module '${spec}'; include the target '*.sound.ts' file in the checked project or use a direct relative '.sound.ts'/'.sound.js' path.`,
              span: spanAt(sf, stmt.moduleSpecifier.getStart(sf)),
            });
          }
          continue;
        }

        if (!stmt.exportClause || ts.isNamespaceExport(stmt.exportClause)) {
          diagnostics.push({
            filePath: relPath,
            code: "E_OUTER_NON_BOUNDARY_IMPORT",
            message: `Outer code cannot wildcard re-export from '${targetMod.filePath}'; re-export only explicit [boundary] exports, Shapes, Secrets, [value] constants, or 'export type'.`,
            span: spanAt(sf, stmt.getStart(sf)),
          });
        } else if (ts.isNamedExports(stmt.exportClause)) {
          for (const el of stmt.exportClause.elements) {
            if (el.isTypeOnly) continue;
            const importedName = (el.propertyName ?? el.name).text;
            if (!isAllowedOuterValueExport(targetMod, importedName)) {
              diagnostics.push({
                filePath: relPath,
                code: "E_OUTER_NON_BOUNDARY_IMPORT",
                message: formatForbiddenReason(targetMod, importedName),
                span: spanAt(sf, el.getStart(sf)),
              });
            }
          }
        }
      }
    }

    // Fail closed on dynamic `import("...sound...")` and CommonJS `require("...sound...")`
    const walkDynamic = (node: ts.Node): void => {
      if (ts.isCallExpression(node) && node.arguments.length >= 1) {
        const arg0 = node.arguments[0]!;
        if (ts.isStringLiteralLike(arg0) && looksLikeSoundSpecifier(arg0.text)) {
          const isDynamicImport = node.expression.kind === ts.SyntaxKind.ImportKeyword;
          const isRequireCall = ts.isIdentifier(node.expression) && node.expression.text === "require";
          if (isDynamicImport || isRequireCall) {
            diagnostics.push({
              filePath: relPath,
              code: "E_OUTER_NON_BOUNDARY_IMPORT",
              message: `Outer code cannot dynamically load SoundTS module '${arg0.text}' via ${isDynamicImport ? "import()" : "require()"}; use static named imports of [boundary] exports, Shapes, Secrets, [value] constants, or 'import type'.`,
              span: spanAt(sf, node.getStart(sf)),
            });
          }
        }
      }
      ts.forEachChild(node, walkDynamic);
    };
    ts.forEachChild(sf, walkDynamic);
  }

  return diagnostics;
}
