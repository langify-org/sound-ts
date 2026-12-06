// Syntax-only TypeScript CST snapshotter.
// Uses only `ts.createSourceFile` (no type-checker, no program) to serialize a
// lossless, canonical Concrete Syntax Tree alongside the exact raw source text.

import * as fs from "node:fs";
import * as path from "node:path";
import ts from "typescript";
import { compareLex } from "./ledger-utils.ts";

export interface TsSpan {
  readonly line: number;
  readonly col: number;
}

export interface TsCstNode {
  readonly kind: string;
  readonly span: TsSpan;
  readonly raw?: string;
  readonly cooked?: string;
  readonly illFormed?: boolean;
  readonly children?: readonly TsCstNode[];
}

export interface TsParseError {
  readonly message: string;
  readonly span: TsSpan;
}

export interface TsFileSnapshot {
  readonly filePath: string;
  readonly source: string;
  readonly illFormedSource?: boolean;
  readonly parseErrors: readonly TsParseError[];
  readonly root?: TsCstNode;
}

export interface TsProjectSnapshot {
  readonly files: readonly TsFileSnapshot[];
}

const SYNTAX_KIND_NAMES = new Map<number, string>();
for (const [name, value] of Object.entries(ts.SyntaxKind)) {
  if (
    typeof value === "number" &&
    !name.startsWith("First") &&
    !name.startsWith("Last") &&
    name !== "Count" &&
    !SYNTAX_KIND_NAMES.has(value)
  ) {
    SYNTAX_KIND_NAMES.set(value, name);
  }
}

function syntaxKindName(kind: ts.SyntaxKind): string {
  return SYNTAX_KIND_NAMES.get(kind) ?? ts.SyntaxKind[kind] ?? String(kind);
}

export function spanAt(sf: ts.SourceFile, pos: number): TsSpan {
  const { line, character } = sf.getLineAndCharacterOfPosition(pos);
  return { line: line + 1, col: character + 1 };
}

function isJsDoc(node: ts.Node): boolean {
  return node.kind >= ts.SyntaxKind.FirstJSDocNode && node.kind <= ts.SyntaxKind.LastJSDocNode;
}

function isCookedStringKind(kind: ts.SyntaxKind): boolean {
  return kind === ts.SyntaxKind.StringLiteral || kind === ts.SyntaxKind.NoSubstitutionTemplateLiteral;
}

function isTextTokenKind(kind: ts.SyntaxKind): boolean {
  return (
    isCookedStringKind(kind) ||
    kind === ts.SyntaxKind.Identifier ||
    kind === ts.SyntaxKind.PrivateIdentifier
  );
}

function dumpCst(sf: ts.SourceFile, node: ts.Node): TsCstNode {
  const kind = syntaxKindName(node.kind);
  const span = spanAt(sf, node.getStart(sf));
  const children = node.getChildren(sf).filter((child) => !isJsDoc(child));

  if (children.length === 0) {
    const raw = node.kind === ts.SyntaxKind.EndOfFileToken ? "" : node.getText(sf);
    const text = isTextTokenKind(node.kind) ? (node as { readonly text?: string }).text : undefined;
    return {
      kind,
      span,
      raw,
      ...(isCookedStringKind(node.kind) && text !== undefined ? { cooked: text } : {}),
      ...(text !== undefined && !text.isWellFormed() ? { illFormed: true } : {}),
    };
  }

  return {
    kind,
    span,
    children: children.map((child) => dumpCst(sf, child)),
  };
}

export function toPosixPath(filePath: string): string {
  const posix = filePath.replaceAll("\\", "/");
  return posix === "" ? "" : path.posix.normalize(posix);
}

export const SKIP_DIRS: ReadonlySet<string> = new Set(["node_modules", "dist", ".lake", ".git"]);

export function walkFiles(
  targets: readonly string[],
  predicate: (absPath: string) => boolean,
): string[] {
  const out: string[] = [];
  const walkDir = (dir: string): void => {
    for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
      if (entry.isDirectory()) {
        if (SKIP_DIRS.has(entry.name) || entry.name.startsWith(".")) continue;
        walkDir(path.join(dir, entry.name));
      } else if (entry.isFile()) {
        const full = path.join(dir, entry.name);
        if (predicate(full)) out.push(full);
      }
    }
  };
  for (const t of targets) {
    const abs = path.resolve(t);
    const stat = fs.statSync(abs);
    if (stat.isDirectory()) {
      walkDir(abs);
    } else if (stat.isFile() && predicate(abs)) {
      out.push(abs);
    }
  }
  return out.sort();
}

export function snapshotSource(filePath: string, code: string): TsFileSnapshot {
  const normalizedPath = toPosixPath(filePath);
  const sf = ts.createSourceFile(normalizedPath, code, ts.ScriptTarget.ESNext, true, ts.ScriptKind.TS);
  const parseDiags =
    (sf as unknown as { readonly parseDiagnostics?: readonly ts.DiagnosticWithLocation[] })
      .parseDiagnostics ?? [];
  const parseErrors: readonly TsParseError[] = parseDiags.map((d) => ({
    message: ts.flattenDiagnosticMessageText(d.messageText, " "),
    span: spanAt(sf, d.start ?? 0),
  }));

  return {
    filePath: normalizedPath,
    source: code,
    ...(!code.isWellFormed() ? { illFormedSource: true } : {}),
    parseErrors,
    ...(parseErrors.length === 0 ? { root: dumpCst(sf, sf) } : {}),
  };
}

export function snapshotFiles(
  rootDir: string,
  absFiles: readonly string[],
): TsProjectSnapshot {
  const entries = absFiles
    .map((absFile) => ({ absFile, relPath: toPosixPath(path.relative(rootDir, absFile)) }))
    .sort((a, b) => compareLex(a.relPath, b.relPath));
  return {
    files: entries.map(({ absFile, relPath }) =>
      snapshotSource(relPath, fs.readFileSync(absFile, "utf8")),
    ),
  };
}
