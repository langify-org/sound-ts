// AST-based Semantic Mutation Testing Engine for SoundTs (Node 24 native TS execution)
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as url from "node:url";
import ts from "typescript";
import type { EquivalentMutantEntry } from "./audit.ts";
import { type RunnableSpec, type SpecFailure, runFunctionSpec } from "./spec.ts";

export interface MutantDescriptor {
  readonly id: number;
  readonly absFile: string;
  readonly relFile: string;
  readonly ownerName: string;
  readonly line: number;
  readonly col: number;
  readonly kind: string;
  readonly start: number;
  readonly end: number;
  readonly original: string;
  readonly mutated: string;
}

export interface SurvivorInfo {
  readonly id: number;
  readonly ownerName: string;
  readonly line: number;
  readonly col: number;
  readonly kind: string;
  readonly original: string;
  readonly mutated: string;
}

export interface MutationFileReport {
  readonly relFile: string;
  readonly absFile: string;
  readonly totalGenerated: number;
  readonly killed: number;
  readonly survived: number;
  readonly equivalentLocked: number;
  readonly compileErrors: number;
  readonly scorePercent: number;
  readonly survivors: readonly SurvivorInfo[];
}

function unwrapParens(node: ts.Expression): ts.Expression {
  let cur = node;
  while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
  return cur;
}

function isStringishExpr(expr: ts.Expression): boolean {
  const u = unwrapParens(expr);
  if (
    ts.isStringLiteral(u) ||
    ts.isNoSubstitutionTemplateLiteral(u) ||
    ts.isTemplateExpression(u)
  ) {
    return true;
  }
  if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    return isStringishExpr(u.left) || isStringishExpr(u.right);
  }
  return false;
}

function shouldSkipStringMutation(node: ts.StringLiteral): boolean {
  const p = node.parent;
  if (!p) return true;
  if (ts.isCaseClause(p) && p.expression === node) return true;
  if (ts.isPropertyAssignment(p) && p.initializer === node) {
    const key = ts.isIdentifier(p.name) ? p.name.text : p.name.getText();
    if (key === "tag" || key === "kind" || key === "_tag") return true;
  }
  if (
    ts.isBinaryExpression(p) &&
    (p.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken ||
      p.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
      p.operatorToken.kind === ts.SyntaxKind.EqualsEqualsToken ||
      p.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsToken)
  ) {
    return true;
  }
  // Only mutate non-empty strings inside return expressions, ternaries, or arrow expression bodies
  let ancestor: ts.Node | undefined = p;
  while (ancestor) {
    if (ts.isReturnStatement(ancestor) || ts.isConditionalExpression(ancestor)) return false;
    if (ts.isArrowFunction(ancestor) && !ts.isBlock(ancestor.body)) return false;
    if (ts.isBlock(ancestor) || ts.isCallExpression(ancestor)) break;
    ancestor = ancestor.parent;
  }
  return true;
}

export function generateMutantsForFile(
  absFilePath: string,
  projectDir?: string,
): MutantDescriptor[] {
  const absFile = path.resolve(absFilePath);
  const baseDir = projectDir ? path.resolve(projectDir) : path.dirname(absFile);
  const relFile = path.relative(baseDir, absFile).split(path.sep).join("/");
  const sourceText = fs.readFileSync(absFile, "utf8");
  const sf = ts.createSourceFile(absFile, sourceText, ts.ScriptTarget.ES2023, true);
  const mutants: MutantDescriptor[] = [];
  const seenSpans = new Set<string>();
  let nextId = 1;

  function pushMutant(
    ownerName: string,
    kind: string,
    start: number,
    end: number,
    mutated: string,
  ): void {
    const original = sourceText.slice(start, end);
    if (original === mutated) return;
    const dedupKey = `${start}:${end}:${mutated}`;
    if (seenSpans.has(dedupKey)) return;
    seenSpans.add(dedupKey);
    const lc = sf.getLineAndCharacterOfPosition(start);
    mutants.push({
      id: nextId++,
      absFile,
      relFile,
      ownerName,
      line: lc.line + 1,
      col: lc.character + 1,
      kind,
      start,
      end,
      original,
      mutated,
    });
  }

  function visitExecNode(node: ts.Node, ownerName: string): void {
    // Strictly never mutate type annotations or imports/exports
    if (
      ts.isTypeNode(node) ||
      ts.isTypeAliasDeclaration(node) ||
      ts.isInterfaceDeclaration(node) ||
      ts.isImportDeclaration(node) ||
      ts.isExportDeclaration(node) ||
      ts.isTypeParameterDeclaration(node)
    ) {
      return;
    }

    if (ts.isBinaryExpression(node)) {
      const k = node.operatorToken.kind;
      const opStart = node.operatorToken.getStart(sf);
      const opEnd = node.operatorToken.getEnd();

      if (k === ts.SyntaxKind.GreaterThanToken) {
        pushMutant(ownerName, "relop", opStart, opEnd, ">=");
        pushMutant(ownerName, "relop", opStart, opEnd, "<");
      } else if (k === ts.SyntaxKind.GreaterThanEqualsToken) {
        pushMutant(ownerName, "relop", opStart, opEnd, ">");
        pushMutant(ownerName, "relop", opStart, opEnd, "<=");
      } else if (k === ts.SyntaxKind.LessThanToken) {
        pushMutant(ownerName, "relop", opStart, opEnd, "<=");
        pushMutant(ownerName, "relop", opStart, opEnd, ">");
      } else if (k === ts.SyntaxKind.LessThanEqualsToken) {
        pushMutant(ownerName, "relop", opStart, opEnd, "<");
        pushMutant(ownerName, "relop", opStart, opEnd, ">=");
      } else if (k === ts.SyntaxKind.EqualsEqualsEqualsToken) {
        pushMutant(ownerName, "eqop", opStart, opEnd, "!==");
      } else if (k === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
        pushMutant(ownerName, "eqop", opStart, opEnd, "===");
      } else if (k === ts.SyntaxKind.AmpersandAmpersandToken) {
        pushMutant(ownerName, "logic", opStart, opEnd, "||");
      } else if (k === ts.SyntaxKind.BarBarToken) {
        pushMutant(ownerName, "logic", opStart, opEnd, "&&");
      } else if (k === ts.SyntaxKind.QuestionQuestionToken) {
        const rhsText = sourceText.slice(node.right.getStart(sf), node.right.getEnd());
        pushMutant(ownerName, "coalesce", node.getStart(sf), node.getEnd(), `(${rhsText})`);
      } else if (k === ts.SyntaxKind.PlusToken) {
        if (!isStringishExpr(node.left) && !isStringishExpr(node.right)) {
          pushMutant(ownerName, "arith", opStart, opEnd, "-");
        }
      } else if (k === ts.SyntaxKind.MinusToken) {
        pushMutant(ownerName, "arith", opStart, opEnd, "+");
      } else if (k === ts.SyntaxKind.AsteriskToken) {
        pushMutant(ownerName, "arith", opStart, opEnd, "+");
      }
    } else if (
      ts.isPrefixUnaryExpression(node) &&
      node.operator === ts.SyntaxKind.ExclamationToken
    ) {
      const innerText = sourceText.slice(node.operand.getStart(sf), node.operand.getEnd());
      pushMutant(ownerName, "negation", node.getStart(sf), node.getEnd(), `(${innerText})`);
    } else if (node.kind === ts.SyntaxKind.TrueKeyword) {
      pushMutant(ownerName, "bool", node.getStart(sf), node.getEnd(), "false");
    } else if (node.kind === ts.SyntaxKind.FalseKeyword) {
      pushMutant(ownerName, "bool", node.getStart(sf), node.getEnd(), "true");
    } else if (ts.isConditionalExpression(node)) {
      const tText = sourceText.slice(node.whenTrue.getStart(sf), node.whenTrue.getEnd());
      const fText = sourceText.slice(node.whenFalse.getStart(sf), node.whenFalse.getEnd());
      pushMutant(ownerName, "ternary", node.getStart(sf), node.getEnd(), `(${tText})`);
      pushMutant(ownerName, "ternary", node.getStart(sf), node.getEnd(), `(${fText})`);
    } else if (ts.isIfStatement(node)) {
      const cStart = node.expression.getStart(sf);
      const cEnd = node.expression.getEnd();
      pushMutant(ownerName, "if_cond", cStart, cEnd, "true");
      pushMutant(ownerName, "if_cond", cStart, cEnd, "false");
    } else if (ts.isCallExpression(node)) {
      if (ts.isIdentifier(node.expression)) {
        const name = node.expression.text;
        const cStart = node.expression.getStart(sf);
        const cEnd = node.expression.getEnd();
        if (name === "safeAdd") pushMutant(ownerName, "safe_arith", cStart, cEnd, "safeSub");
        else if (name === "safeSub") pushMutant(ownerName, "safe_arith", cStart, cEnd, "safeAdd");
        else if (name === "safeMul") pushMutant(ownerName, "safe_arith", cStart, cEnd, "safeAdd");
        else if (name === "safeDiv53") pushMutant(ownerName, "safe_arith", cStart, cEnd, "safeSub");
        else if (name === "safeDiv") pushMutant(ownerName, "safe_arith", cStart, cEnd, "safeSub");
      } else if (ts.isPropertyAccessExpression(node.expression)) {
        const method = node.expression.name.text;
        const recvText = sourceText.slice(
          node.expression.expression.getStart(sf),
          node.expression.expression.getEnd(),
        );
        if (method === "filter" && node.arguments.length === 1) {
          pushMutant(ownerName, "hof", node.getStart(sf), node.getEnd(), `${recvText}.filter(() => true)`);
        } else if (method === "reduce" && node.arguments.length === 2) {
          const initText = sourceText.slice(node.arguments[1]!.getStart(sf), node.arguments[1]!.getEnd());
          pushMutant(ownerName, "hof", node.getStart(sf), node.getEnd(), `(${initText})`);
        }
      }
    } else if (ts.isNumericLiteral(node)) {
      const clean = node.text.replaceAll("_", "");
      const n = Number(clean);
      if (Number.isInteger(n)) {
        pushMutant(ownerName, "numlit", node.getStart(sf), node.getEnd(), n === 0 ? "1" : "0");
        if (n > 1 && n < 1_000_000_000) {
          pushMutant(ownerName, "numlit", node.getStart(sf), node.getEnd(), String(n + 1));
        }
      }
    } else if (ts.isBigIntLiteral(node)) {
      const raw = node.text.endsWith("n") ? node.text.slice(0, -1) : node.text;
      const bn = BigInt(raw.replaceAll("_", ""));
      pushMutant(ownerName, "bigintlit", node.getStart(sf), node.getEnd(), bn === 0n ? "1n" : "0n");
      if (bn > 0n) {
        pushMutant(ownerName, "bigintlit", node.getStart(sf), node.getEnd(), `${(bn + 1n).toString()}n`);
      }
    } else if (ts.isStringLiteral(node) && node.text.length > 0 && !shouldSkipStringMutation(node)) {
      pushMutant(ownerName, "strlit", node.getStart(sf), node.getEnd(), '"__mutated__"');
    }

    ts.forEachChild(node, (child) => visitExecNode(child, ownerName));
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
      visitExecNode(stmt.body, stmt.name.text);
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name) || !decl.initializer) continue;
        const init = unwrapParens(decl.initializer);
        if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) {
          visitExecNode(init.body, decl.name.text);
        } else if (
          ts.isCallExpression(init) &&
          ts.isIdentifier(init.expression) &&
          init.expression.text === "defineSchema" &&
          init.arguments.length === 2
        ) {
          // Mutate schema predicate only (never schema name literal args[0])
          visitExecNode(init.arguments[1]!, decl.name.text);
        }
      }
    }
  }

  return mutants;
}

/** Rewrites relative `./` and `../` import/export specifiers to `file://` URLs so temp mutated copies import siblings cleanly. */
export function rewriteRelativeImportsToAbsolute(sourceText: string, absFilePath: string): string {
  const absFile = path.resolve(absFilePath);
  const baseDir = path.dirname(absFile);
  const sf = ts.createSourceFile(absFile, sourceText, ts.ScriptTarget.ES2023, true);
  const edits: { start: number; end: number; replacement: string }[] = [];

  for (const stmt of sf.statements) {
    if (
      (ts.isImportDeclaration(stmt) || ts.isExportDeclaration(stmt)) &&
      stmt.moduleSpecifier &&
      ts.isStringLiteral(stmt.moduleSpecifier)
    ) {
      const spec = stmt.moduleSpecifier.text;
      if (spec.startsWith(".")) {
        let resolved = path.resolve(baseDir, spec);
        if (!fs.existsSync(resolved) || !fs.statSync(resolved).isFile()) {
          for (const cand of [`${resolved}.ts`, `${resolved}.tsx`, path.join(resolved, "index.ts")]) {
            if (fs.existsSync(cand) && fs.statSync(cand).isFile()) {
              resolved = cand;
              break;
            }
          }
        }
        const href = url.pathToFileURL(resolved).href;
        edits.push({
          start: stmt.moduleSpecifier.getStart(sf),
          end: stmt.moduleSpecifier.getEnd(),
          replacement: JSON.stringify(href),
        });
      }
    }
  }

  edits.sort((a, b) => b.start - a.start);
  let out = sourceText;
  for (const e of edits) {
    out = out.slice(0, e.start) + e.replacement + out.slice(e.end);
  }
  return out;
}

function isEquivalentMutant(
  m: MutantDescriptor,
  allowlist: readonly EquivalentMutantEntry[],
): boolean {
  return allowlist.some(
    (entry) =>
      entry.file === m.relFile &&
      entry.line === m.line &&
      entry.kind === m.kind &&
      entry.original === m.original &&
      entry.mutated === m.mutated,
  );
}

export async function runMutationSuite(
  targetAbsFile: string,
  specsForFile: readonly RunnableSpec[],
  equivalentAllowlist: readonly EquivalentMutantEntry[],
  opts?: { projectDir?: string; fullPbtRuns?: number },
): Promise<MutationFileReport> {
  const absFile = path.resolve(targetAbsFile);
  const baseDir = opts?.projectDir ? path.resolve(opts.projectDir) : path.dirname(absFile);
  const relFile = path.relative(baseDir, absFile).split(path.sep).join("/");
  const sourceText = fs.readFileSync(absFile, "utf8");
  const mutants = generateMutantsForFile(absFile, baseDir);

  if (mutants.length === 0) {
    return {
      relFile,
      absFile,
      totalGenerated: 0,
      killed: 0,
      survived: 0,
      equivalentLocked: 0,
      compileErrors: 0,
      scorePercent: 100,
      survivors: [],
    };
  }

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "sound-ts-mut-"));
  let killed = 0;
  let survived = 0;
  let equivalentLocked = 0;
  let compileErrors = 0;
  const survivors: SurvivorInfo[] = [];

  try {
    for (const m of mutants) {
      if (isEquivalentMutant(m, equivalentAllowlist)) {
        equivalentLocked++;
        continue;
      }

      const mutatedSrc = sourceText.slice(0, m.start) + m.mutated + sourceText.slice(m.end);
      const rewritten = rewriteRelativeImportsToAbsolute(mutatedSrc, absFile);
      const mutFilePath = path.join(tmpDir, `mut_${m.id}.ts`);
      fs.writeFileSync(mutFilePath, rewritten, "utf8");

      let mutMod: Record<string, unknown>;
      try {
        mutMod = (await import(url.pathToFileURL(mutFilePath).href)) as Record<string, unknown>;
      } catch {
        compileErrors++;
        continue;
      }

      // Order specs so the spec directly targeting the mutated function runs first (fast kill)
      const directSpecs = specsForFile.filter((s) => s.targetExport === m.ownerName);
      const otherSpecs = specsForFile.filter((s) => s.targetExport !== m.ownerName);
      const orderedSpecs = [...directSpecs, ...otherSpecs];

      const tryKillWithLimit = (maxPbtRuns?: number): boolean => {
        for (const s of orderedSpecs) {
          const override = mutMod[s.targetExport];
          if (typeof override !== "function") {
            return true;
          }
          const res = runFunctionSpec(s, {
            fnOverride: override as (...args: readonly unknown[]) => unknown,
            maxPbtRuns,
            failFast: true,
          });
          if (!res.passed) {
            return true;
          }
        }
        return false;
      };

      let wasKilled = tryKillWithLimit(80);
      if (!wasKilled) {
        wasKilled = tryKillWithLimit(opts?.fullPbtRuns);
      }

      if (wasKilled) {
        killed++;
      } else {
        survived++;
        survivors.push({
          id: m.id,
          ownerName: m.ownerName,
          line: m.line,
          col: m.col,
          kind: m.kind,
          original: m.original,
          mutated: m.mutated,
        });
      }
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  const nonEquivTotal = killed + survived;
  const scorePercent =
    nonEquivTotal === 0 ? 100 : Math.round((killed / nonEquivTotal) * 10000) / 100;

  return {
    relFile,
    absFile,
    totalGenerated: mutants.length,
    killed,
    survived,
    equivalentLocked,
    compileErrors,
    scorePercent,
    survivors,
  };
}

export type { SpecFailure };
