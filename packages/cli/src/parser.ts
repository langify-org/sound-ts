// SoundTS v0.1 Syntax-Only TypeScript AST Dumper
//
// CRITICAL INVARIANT:
// Uses ONLY `ts.createSourceFile` on `*.sound.ts` files (zero `ts.Program`, zero `ts.TypeChecker`,
// zero outer-file scanning, zero policy logic). Any syntax outside v0.1 emits `{ kind: "bad" }`
// so the verified Lean 4 kernel (`sound-ts-kernel`) is the sole decision authority.

import * as fs from "node:fs";
import * as path from "node:path";
import ts from "typescript";

export interface Span {
  readonly line: number;
  readonly col: number;
}

export type RawType =
  | { readonly kind: "prim"; readonly name: string }
  | { readonly kind: "ref"; readonly name: string }
  | { readonly kind: "record"; readonly fields: readonly { readonly name: string; readonly ty: RawType }[] }
  | { readonly kind: "union"; readonly members: readonly RawType[] }
  | { readonly kind: "bad"; readonly reason: string };

export type RawShape =
  | { readonly kind: "prim"; readonly name: string }
  | { readonly kind: "opt"; readonly inner: RawShape }
  | { readonly kind: "brand"; readonly brandName: string }
  | { readonly kind: "secret"; readonly secretName: string }
  | { readonly kind: "record"; readonly fields: readonly { readonly name: string; readonly shape: RawShape }[] }
  | { readonly kind: "bad"; readonly reason: string };

export type RawExpr =
  | { readonly kind: "strLit"; readonly val: string; readonly span: Span }
  | { readonly kind: "bigLit"; readonly val: string; readonly span: Span }
  | { readonly kind: "boolLit"; readonly val: boolean; readonly span: Span }
  | { readonly kind: "undefLit"; readonly span: Span }
  | { readonly kind: "var"; readonly name: string; readonly span: Span }
  | { readonly kind: "bin"; readonly op: string; readonly lhs: RawExpr; readonly rhs: RawExpr; readonly span: Span }
  | { readonly kind: "un"; readonly op: string; readonly arg: RawExpr; readonly span: Span }
  | { readonly kind: "obj"; readonly fields: readonly { readonly name: string; readonly val: RawExpr }[]; readonly span: Span }
  | { readonly kind: "prop"; readonly target: RawExpr; readonly field: string; readonly span: Span }
  | { readonly kind: "ite"; readonly cond: RawExpr; readonly thn: RawExpr; readonly els: RawExpr; readonly span: Span }
  | { readonly kind: "call"; readonly fnName: string; readonly args: readonly RawExpr[]; readonly span: Span }
  | { readonly kind: "trySeal"; readonly brandName: string; readonly arg: RawExpr; readonly span: Span }
  | { readonly kind: "seal"; readonly brandName: string; readonly arg: RawExpr; readonly span: Span }
  | { readonly kind: "bad"; readonly reason: string; readonly span: Span };

export type RawStmt =
  | { readonly kind: "constDecl"; readonly name: string; readonly ty: RawType | null; readonly init: RawExpr; readonly span: Span }
  | { readonly kind: "ifStmt"; readonly cond: RawExpr; readonly thn: readonly RawStmt[]; readonly els: readonly RawStmt[]; readonly span: Span }
  | { readonly kind: "ret"; readonly expr: RawExpr; readonly span: Span }
  | { readonly kind: "bad"; readonly reason: string; readonly span: Span };

export interface RawParam {
  readonly name: string;
  readonly ty: RawType | null;
  readonly shape: RawShape | null;
}

export type RawDecl =
  | { readonly kind: "typeAlias"; readonly exported: boolean; readonly name: string; readonly ty: RawType; readonly span: Span }
  | {
      readonly kind: "brandDecl";
      readonly exported: boolean;
      readonly name: string;
      readonly tag: string;
      readonly shape: RawShape;
      readonly paramName: string;
      readonly paramTy: RawType | null;
      readonly predBody: readonly RawStmt[];
      readonly span: Span;
    }
  | {
      readonly kind: "secretDecl";
      readonly exported: boolean;
      readonly name: string;
      readonly tag: string;
      readonly shape: RawShape;
      readonly span: Span;
    }
  | {
      readonly kind: "fnDecl";
      readonly exported: boolean;
      readonly isBoundary: boolean;
      readonly name: string;
      readonly params: readonly RawParam[];
      readonly retTy: RawType;
      readonly body: readonly RawStmt[];
      readonly span: Span;
    }
  | { readonly kind: "valDecl"; readonly exported: boolean; readonly name: string; readonly ty: RawType; readonly init: RawExpr; readonly span: Span }
  | { readonly kind: "bad"; readonly reason: string; readonly span: Span };

export interface RawImport {
  readonly specifier: string;
  readonly resolvedMod: string;
  readonly kind: "sound-ts" | "sound-file" | "other";
  readonly names: readonly { readonly imported: string; readonly localName: string }[];
  readonly typeOnly: boolean;
  readonly isNamespace: boolean;
  readonly span: Span;
}

export interface RawFile {
  readonly modName: string;
  readonly filePath: string;
  readonly imports: readonly RawImport[];
  readonly decls: readonly RawDecl[];
}

export interface RawProject {
  readonly files: readonly RawFile[];
}

function getSpan(sf: ts.SourceFile, node: ts.Node): Span {
  const pos = sf.getLineAndCharacterOfPosition(node.getStart(sf));
  return { line: pos.line + 1, col: pos.character + 1 };
}

function hasExportModifier(node: ts.Node): boolean {
  if (!ts.canHaveModifiers(node)) return false;
  return (ts.getModifiers(node) ?? []).some((m) => m.kind === ts.SyntaxKind.ExportKeyword);
}

function hasDisallowedModifiers(node: ts.Node, allowed: readonly ts.SyntaxKind[]): boolean {
  if (!ts.canHaveModifiers(node)) return false;
  return (ts.getModifiers(node) ?? []).some((m) => !allowed.includes(m.kind));
}

function propKeyName(name: ts.PropertyName): string | null {
  if (ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNoSubstitutionTemplateLiteral(name)) {
    return name.text.isWellFormed() ? name.text : null;
  }
  return null;
}

function unwrapParens(expr: ts.Expression): ts.Expression {
  let cur = expr;
  while (ts.isParenthesizedExpression(cur)) cur = cur.expression;
  return cur;
}

function dumpType(node: ts.TypeNode): RawType {
  if (ts.isParenthesizedTypeNode(node)) return dumpType(node.type);
  switch (node.kind) {
    case ts.SyntaxKind.StringKeyword:
      return { kind: "prim", name: "string" };
    case ts.SyntaxKind.BigIntKeyword:
      return { kind: "prim", name: "bigint" };
    case ts.SyntaxKind.BooleanKeyword:
      return { kind: "prim", name: "boolean" };
    case ts.SyntaxKind.UndefinedKeyword:
      return { kind: "prim", name: "undefined" };
  }
  if (ts.isTypeReferenceNode(node)) {
    if (!ts.isIdentifier(node.typeName)) {
      return { kind: "bad", reason: "Qualified type references are not supported in v0.1." };
    }
    const name = node.typeName.text;
    if (name === "Infer" && node.typeArguments?.length === 1) {
      const arg = node.typeArguments[0]!;
      if (ts.isTypeQueryNode(arg) && ts.isIdentifier(arg.exprName)) {
        return { kind: "ref", name: arg.exprName.text };
      }
      return { kind: "bad", reason: "Infer<...> requires 'Infer<typeof BrandName>'." };
    }
    if (node.typeArguments && node.typeArguments.length > 0) {
      return { kind: "bad", reason: `Generic type '${name}<...>' is not supported in v0.1.` };
    }
    return { kind: "ref", name };
  }
  if (ts.isTypeLiteralNode(node)) {
    const fields: { name: string; ty: RawType }[] = [];
    for (const member of node.members) {
      if (!ts.isPropertySignature(member)) {
        return { kind: "bad", reason: "Record types only allow readonly property signatures." };
      }
      if (member.questionToken) {
        return { kind: "bad", reason: "Optional '?' property syntax is not supported; use 'T | undefined'." };
      }
      const isReadonly = (ts.getModifiers(member) ?? []).some((m) => m.kind === ts.SyntaxKind.ReadonlyKeyword);
      if (!isReadonly || hasDisallowedModifiers(member, [ts.SyntaxKind.ReadonlyKeyword])) {
        return { kind: "bad", reason: "Record properties must be declared 'readonly'." };
      }
      const key = propKeyName(member.name);
      if (key === null || !member.type) {
        return { kind: "bad", reason: "Record property requires a static key and explicit type." };
      }
      fields.push({ name: key, ty: dumpType(member.type) });
    }
    return { kind: "record", fields };
  }
  if (ts.isUnionTypeNode(node)) {
    return { kind: "union", members: node.types.map(dumpType) };
  }
  return { kind: "bad", reason: `Unsupported type syntax (${ts.SyntaxKind[node.kind]}).` };
}

function dumpShape(expr: ts.Expression): RawShape {
  const e = unwrapParens(expr);
  if (ts.isPropertyAccessExpression(e) && ts.isIdentifier(e.expression) && e.expression.text === "Shape") {
    if (e.name.text === "str") return { kind: "prim", name: "string" };
    if (e.name.text === "big") return { kind: "prim", name: "bigint" };
    if (e.name.text === "bool") return { kind: "prim", name: "boolean" };
    return { kind: "bad", reason: `Unsupported Shape primitive 'Shape.${e.name.text}'.` };
  }
  if (
    ts.isCallExpression(e) &&
    !e.typeArguments?.length &&
    ts.isPropertyAccessExpression(e.expression) &&
    ts.isIdentifier(e.expression.expression) &&
    e.expression.expression.text === "Shape"
  ) {
    const method = e.expression.name.text;
    if (method === "opt" && e.arguments.length === 1) {
      return { kind: "opt", inner: dumpShape(e.arguments[0]!) };
    }
    if (method === "brand" && e.arguments.length === 1) {
      const arg = unwrapParens(e.arguments[0]!);
      if (ts.isIdentifier(arg)) return { kind: "brand", brandName: arg.text };
      return { kind: "bad", reason: "Shape.brand(...) requires a brand identifier." };
    }
    if (method === "secret" && e.arguments.length === 1) {
      const arg = unwrapParens(e.arguments[0]!);
      if (ts.isIdentifier(arg)) return { kind: "secret", secretName: arg.text };
      return { kind: "bad", reason: "Shape.secret(...) requires a secret identifier." };
    }
    if (method === "record" && e.arguments.length === 1) {
      const arg = unwrapParens(e.arguments[0]!);
      if (!ts.isObjectLiteralExpression(arg)) {
        return { kind: "bad", reason: "Shape.record(...) requires an object literal." };
      }
      const fields: { name: string; shape: RawShape }[] = [];
      for (const prop of arg.properties) {
        if (!ts.isPropertyAssignment(prop)) {
          return { kind: "bad", reason: "Shape.record(...) only allows plain 'key: shape' fields." };
        }
        const key = propKeyName(prop.name);
        if (key === null) return { kind: "bad", reason: "Shape.record(...) requires static field keys." };
        fields.push({ name: key, shape: dumpShape(prop.initializer) });
      }
      return { kind: "record", fields };
    }
    return { kind: "bad", reason: `Unsupported Shape builder 'Shape.${method}(...)'.` };
  }
  return { kind: "bad", reason: "Expected a static Shape descriptor (Shape.str/big/bool/opt/brand/record)." };
}

const BIN_OPS = new Map<ts.SyntaxKind, string>([
  [ts.SyntaxKind.AmpersandAmpersandToken, "&&"],
  [ts.SyntaxKind.BarBarToken, "||"],
  [ts.SyntaxKind.PlusToken, "+"],
  [ts.SyntaxKind.MinusToken, "-"],
  [ts.SyntaxKind.AsteriskToken, "*"],
  [ts.SyntaxKind.LessThanToken, "<"],
  [ts.SyntaxKind.LessThanEqualsToken, "<="],
  [ts.SyntaxKind.GreaterThanToken, ">"],
  [ts.SyntaxKind.GreaterThanEqualsToken, ">="],
  [ts.SyntaxKind.EqualsEqualsEqualsToken, "==="],
  [ts.SyntaxKind.ExclamationEqualsEqualsToken, "!=="],
]);

function dumpExpr(sf: ts.SourceFile, node: ts.Expression): RawExpr {
  const e = unwrapParens(node);
  const span = getSpan(sf, e);
  if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) {
    if (!e.text.isWellFormed()) {
      return { kind: "bad", reason: "String literal contains lone UTF-16 surrogate.", span };
    }
    return { kind: "strLit", val: e.text, span };
  }
  if (ts.isBigIntLiteral(e)) {
    const raw = e.text.replaceAll("_", "").replace(/n$/, "");
    if (!/^\d+$/.test(raw)) {
      return { kind: "bad", reason: `Non-decimal bigint literal '${e.text}' is not supported in v0.1.`, span };
    }
    return { kind: "bigLit", val: raw, span };
  }
  if (e.kind === ts.SyntaxKind.TrueKeyword) return { kind: "boolLit", val: true, span };
  if (e.kind === ts.SyntaxKind.FalseKeyword) return { kind: "boolLit", val: false, span };
  if (ts.isIdentifier(e)) {
    return e.text === "undefined" ? { kind: "undefLit", span } : { kind: "var", name: e.text, span };
  }
  if (ts.isPrefixUnaryExpression(e)) {
    if (e.operator === ts.SyntaxKind.ExclamationToken) {
      return { kind: "un", op: "!", arg: dumpExpr(sf, e.operand), span };
    }
    if (e.operator === ts.SyntaxKind.MinusToken) {
      return { kind: "un", op: "-", arg: dumpExpr(sf, e.operand), span };
    }
    return { kind: "bad", reason: `Unsupported unary operator (${ts.SyntaxKind[e.operator]}).`, span };
  }
  if (ts.isBinaryExpression(e)) {
    const op = BIN_OPS.get(e.operatorToken.kind);
    if (!op) {
      return { kind: "bad", reason: `Unsupported binary operator '${e.operatorToken.getText(sf)}'.`, span };
    }
    return { kind: "bin", op, lhs: dumpExpr(sf, e.left), rhs: dumpExpr(sf, e.right), span };
  }
  if (ts.isObjectLiteralExpression(e)) {
    const fields: { name: string; val: RawExpr }[] = [];
    for (const prop of e.properties) {
      if (ts.isPropertyAssignment(prop)) {
        const key = propKeyName(prop.name);
        if (key === null) return { kind: "bad", reason: "Computed or numeric object keys are not supported.", span };
        fields.push({ name: key, val: dumpExpr(sf, prop.initializer) });
      } else if (ts.isShorthandPropertyAssignment(prop)) {
        const name = prop.name.text;
        fields.push({ name, val: { kind: "var", name, span: getSpan(sf, prop) } });
      } else {
        return { kind: "bad", reason: "Object spreads, getters, and methods are not supported.", span };
      }
    }
    return { kind: "obj", fields, span };
  }
  if (ts.isPropertyAccessExpression(e)) {
    if (e.questionDotToken) return { kind: "bad", reason: "Optional chaining '?.' is not supported.", span };
    return { kind: "prop", target: dumpExpr(sf, e.expression), field: e.name.text, span };
  }
  if (ts.isConditionalExpression(e)) {
    return {
      kind: "ite",
      cond: dumpExpr(sf, e.condition),
      thn: dumpExpr(sf, e.whenTrue),
      els: dumpExpr(sf, e.whenFalse),
      span,
    };
  }
  if (ts.isCallExpression(e)) {
    if (e.questionDotToken || e.typeArguments?.length) {
      return { kind: "bad", reason: "Optional or generic calls are not supported in v0.1.", span };
    }
    const callee = unwrapParens(e.expression);
    if (ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression)) {
      const m = callee.name.text;
      if ((m === "trySeal" || m === "seal") && e.arguments.length === 1) {
        return { kind: m, brandName: callee.expression.text, arg: dumpExpr(sf, e.arguments[0]!), span };
      }
      return { kind: "bad", reason: `Method calls ('${callee.getText(sf)}') are not supported in v0.1.`, span };
    }
    if (ts.isIdentifier(callee)) {
      return { kind: "call", fnName: callee.text, args: e.arguments.map((a) => dumpExpr(sf, a)), span };
    }
    return { kind: "bad", reason: "Only direct calls to named functions or Brand.trySeal/seal are supported.", span };
  }
  return { kind: "bad", reason: `Unsupported expression (${ts.SyntaxKind[e.kind]}).`, span };
}

function dumpBlockBody(sf: ts.SourceFile, body: ts.ConciseBody): readonly RawStmt[] {
  if (ts.isBlock(body)) return dumpStmts(sf, body.statements);
  return [{ kind: "ret", expr: dumpExpr(sf, body), span: getSpan(sf, body) }];
}

function dumpStmts(sf: ts.SourceFile, stmts: readonly ts.Statement[]): readonly RawStmt[] {
  const out: RawStmt[] = [];
  for (const st of stmts) {
    const span = getSpan(sf, st);
    if (ts.isVariableStatement(st)) {
      if ((st.declarationList.flags & ts.NodeFlags.Const) === 0 || st.declarationList.declarations.length !== 1) {
        out.push({ kind: "bad", reason: "Only single 'const' bindings are supported.", span });
        continue;
      }
      const d = st.declarationList.declarations[0]!;
      if (!ts.isIdentifier(d.name) || !d.initializer) {
        out.push({ kind: "bad", reason: "'const' requires a plain identifier and initializer.", span });
        continue;
      }
      out.push({
        kind: "constDecl",
        name: d.name.text,
        ty: d.type ? dumpType(d.type) : null,
        init: dumpExpr(sf, d.initializer),
        span,
      });
    } else if (ts.isIfStatement(st)) {
      const thn = ts.isBlock(st.thenStatement)
        ? dumpStmts(sf, st.thenStatement.statements)
        : [{ kind: "bad" as const, reason: "'if' body must be a block `{ ... }`.", span }];
      const els: readonly RawStmt[] =
        st.elseStatement === undefined
          ? []
          : ts.isBlock(st.elseStatement)
            ? dumpStmts(sf, st.elseStatement.statements)
            : ts.isIfStatement(st.elseStatement)
              ? dumpStmts(sf, [st.elseStatement])
              : [{ kind: "bad" as const, reason: "'else' body must be a block or 'else if'.", span }];
      out.push({ kind: "ifStmt", cond: dumpExpr(sf, st.expression), thn, els, span });
    } else if (ts.isReturnStatement(st)) {
      if (!st.expression) {
        out.push({ kind: "bad", reason: "Bare 'return;' is not allowed; return a value.", span });
      } else {
        out.push({ kind: "ret", expr: dumpExpr(sf, st.expression), span });
      }
    } else {
      out.push({ kind: "bad", reason: `Unsupported statement (${ts.SyntaxKind[st.kind]}).`, span });
    }
  }
  return out;
}

function checkArrowCommon(fn: ts.ArrowFunction, label: string): string | null {
  if (fn.typeParameters?.length || fn.asteriskToken) return `${label}: generic/generator arrows not supported.`;
  if (hasDisallowedModifiers(fn, [])) return `${label}: async/modified arrows not supported.`;
  for (const p of fn.parameters) {
    if (!ts.isIdentifier(p.name) || p.name.text === "this" || p.dotDotDotToken || p.questionToken || p.initializer) {
      return `${label}: parameters must be plain required non-'this' identifiers.`;
    }
  }
  return null;
}

function dumpConstDecl(sf: ts.SourceFile, st: ts.VariableStatement, exported: boolean, span: Span): RawDecl {
  if ((st.declarationList.flags & ts.NodeFlags.Const) === 0 || st.declarationList.declarations.length !== 1) {
    return { kind: "bad", reason: "Top-level variables must be single 'const' declarations.", span };
  }
  const d = st.declarationList.declarations[0]!;
  if (!ts.isIdentifier(d.name) || !d.initializer) {
    return { kind: "bad", reason: "Top-level 'const' requires a plain identifier and initializer.", span };
  }
  const init = unwrapParens(d.initializer);

  // Pattern 1: const Brand = Sealed("Tag", shape, (p[: T]): boolean => ...)
  if (ts.isCallExpression(init) && ts.isIdentifier(init.expression) && init.expression.text === "Sealed") {
    if (d.type || init.typeArguments?.length || init.arguments.length !== 3) {
      return { kind: "bad", reason: "Sealed(...) requires exactly 3 arguments: (tag, shape, pred).", span };
    }
    const tagArg = init.arguments[0]!;
    const shapeArg = init.arguments[1]!;
    const predArg = init.arguments[2]!;
    const tagExpr = unwrapParens(tagArg);
    const predExpr = unwrapParens(predArg);
    if (!ts.isStringLiteral(tagExpr) || !tagExpr.text.isWellFormed()) {
      return { kind: "bad", reason: "Sealed tag must be a well-formed string literal.", span };
    }
    if (!ts.isArrowFunction(predExpr) || predExpr.parameters.length !== 1) {
      return { kind: "bad", reason: "Sealed predicate must be a 1-parameter arrow function.", span };
    }
    const err = checkArrowCommon(predExpr, "Sealed predicate");
    if (err) return { kind: "bad", reason: err, span };
    if (predExpr.type && predExpr.type.kind !== ts.SyntaxKind.BooleanKeyword) {
      return { kind: "bad", reason: "Sealed predicate return type annotation must be 'boolean'.", span };
    }
    const param = predExpr.parameters[0]!;
    return {
      kind: "brandDecl",
      exported,
      name: d.name.text,
      tag: tagExpr.text,
      shape: dumpShape(shapeArg),
      paramName: (param.name as ts.Identifier).text,
      paramTy: param.type ? dumpType(param.type) : null,
      predBody: dumpBlockBody(sf, predExpr.body),
      span,
    };
  }

  // Pattern 1b: const Key = Secret("Tag", shape)
  if (ts.isCallExpression(init) && ts.isIdentifier(init.expression) && init.expression.text === "Secret") {
    if (d.type || init.typeArguments?.length || init.arguments.length !== 2) {
      return { kind: "bad", reason: "Secret(...) requires exactly 2 arguments: (tag, shape).", span };
    }
    const tagExpr = unwrapParens(init.arguments[0]!);
    const shapeArg = init.arguments[1]!;
    if (!ts.isStringLiteral(tagExpr) || !tagExpr.text.isWellFormed()) {
      return { kind: "bad", reason: "Secret tag must be a well-formed string literal.", span };
    }
    return {
      kind: "secretDecl",
      exported,
      name: d.name.text,
      tag: tagExpr.text,
      shape: dumpShape(shapeArg),
      span,
    };
  }

  // Pattern 2: export const fn = boundary([s1, s2], (a[: T1], b[: T2]): Ret => ...)
  if (ts.isCallExpression(init) && ts.isIdentifier(init.expression) && init.expression.text === "boundary") {
    if (d.type || init.typeArguments?.length || init.arguments.length !== 2) {
      return { kind: "bad", reason: "boundary(...) requires exactly 2 arguments: ([shapes...], fn).", span };
    }
    const shapesExpr = unwrapParens(init.arguments[0]!);
    const fnExpr = unwrapParens(init.arguments[1]!);
    if (!ts.isArrayLiteralExpression(shapesExpr)) {
      return { kind: "bad", reason: "boundary(...) first argument must be an array literal of Shapes.", span };
    }
    if (!ts.isArrowFunction(fnExpr)) {
      return { kind: "bad", reason: "boundary(...) second argument must be an arrow function.", span };
    }
    const err = checkArrowCommon(fnExpr, "boundary");
    if (err) return { kind: "bad", reason: err, span };
    if (!fnExpr.type) {
      return { kind: "bad", reason: "boundary(...) arrow function requires an explicit return type annotation.", span };
    }
    if (shapesExpr.elements.length !== fnExpr.parameters.length) {
      return {
        kind: "bad",
        reason: `boundary(...) has ${shapesExpr.elements.length} shape(s) but ${fnExpr.parameters.length} parameter(s).`,
        span,
      };
    }
    const params: RawParam[] = [];
    for (let i = 0; i < fnExpr.parameters.length; i++) {
      const shEl = shapesExpr.elements[i]!;
      if (ts.isSpreadElement(shEl) || ts.isOmittedExpression(shEl)) {
        return { kind: "bad", reason: "boundary(...) shape tuple cannot contain spreads or holes.", span };
      }
      const p = fnExpr.parameters[i]!;
      params.push({
        name: (p.name as ts.Identifier).text,
        ty: p.type ? dumpType(p.type) : null,
        shape: dumpShape(shEl),
      });
    }
    return {
      kind: "fnDecl",
      exported,
      isBoundary: true,
      name: d.name.text,
      params,
      retTy: dumpType(fnExpr.type),
      body: dumpBlockBody(sf, fnExpr.body),
      span,
    };
  }

  // Pattern 3: const x: T = expr;
  if (!d.type) {
    return { kind: "bad", reason: `Top-level const '${d.name.text}' requires an explicit type annotation.`, span };
  }
  return { kind: "valDecl", exported, name: d.name.text, ty: dumpType(d.type), init: dumpExpr(sf, d.initializer), span };
}

export function normalizeModName(rootDir: string, filePath: string): string {
  const rel = path.relative(rootDir, filePath).split(path.sep).join("/");
  return rel.replace(/\.sound\.ts$/, "").replace(/\.ts$/, "");
}

function resolveImportTarget(
  rootDir: string,
  fromFile: string,
  spec: string,
): { readonly kind: "sound-ts" | "sound-file" | "other"; readonly resolvedMod: string } {
  if (spec === "sound-ts") return { kind: "sound-ts", resolvedMod: "sound-ts" };
  if (spec.startsWith("./") || spec.startsWith("../")) {
    const resolved = path.resolve(path.dirname(fromFile), spec);
    if (spec.endsWith(".sound.ts") || resolved.endsWith(".sound.ts")) {
      return { kind: "sound-file", resolvedMod: normalizeModName(rootDir, resolved) };
    }
  }
  return { kind: "other", resolvedMod: spec };
}

export function parseSoundFile(rootDir: string, filePath: string, code: string): RawFile {
  const sf = ts.createSourceFile(filePath, code, ts.ScriptTarget.ESNext, true, ts.ScriptKind.TS);
  const modName = normalizeModName(rootDir, filePath);
  const parseDiags = (sf as unknown as { parseDiagnostics?: readonly ts.DiagnosticWithLocation[] }).parseDiagnostics ?? [];
  if (parseDiags.length > 0) {
    const d = parseDiags[0]!;
    const msg = ts.flattenDiagnosticMessageText(d.messageText, " ");
    const pos = d.start !== undefined ? sf.getLineAndCharacterOfPosition(d.start) : { line: 0, character: 0 };
    return {
      modName,
      filePath,
      imports: [],
      decls: [{ kind: "bad", reason: `TypeScript syntax error: ${msg}`, span: { line: pos.line + 1, col: pos.character + 1 } }],
    };
  }

  const imports: RawImport[] = [];
  const decls: RawDecl[] = [];

  for (const st of sf.statements) {
    const span = getSpan(sf, st);
    if (ts.isImportDeclaration(st)) {
      if (!ts.isStringLiteral(st.moduleSpecifier) || !st.importClause) {
        decls.push({ kind: "bad", reason: "Side-effect or non-literal imports are not supported.", span });
        continue;
      }
      if (st.importClause.name) {
        decls.push({ kind: "bad", reason: "Default imports are not supported in v0.1.", span });
        continue;
      }
      const spec = st.moduleSpecifier.text;
      const { kind, resolvedMod } = resolveImportTarget(rootDir, filePath, spec);
      const nb = st.importClause.namedBindings;
      if (!nb) {
        decls.push({ kind: "bad", reason: "Import requires named bindings.", span });
        continue;
      }
      if (ts.isNamespaceImport(nb)) {
        imports.push({ specifier: spec, resolvedMod, kind, names: [], typeOnly: st.importClause.isTypeOnly, isNamespace: true, span });
        continue;
      }
      const valueNames: { imported: string; localName: string }[] = [];
      const typeNames: { imported: string; localName: string }[] = [];
      for (const el of nb.elements) {
        const entry = { imported: (el.propertyName ?? el.name).text, localName: el.name.text };
        if (st.importClause.isTypeOnly || el.isTypeOnly) typeNames.push(entry);
        else valueNames.push(entry);
      }
      if (valueNames.length > 0) {
        imports.push({ specifier: spec, resolvedMod, kind, names: valueNames, typeOnly: false, isNamespace: false, span });
      }
      if (typeNames.length > 0) {
        imports.push({ specifier: spec, resolvedMod, kind, names: typeNames, typeOnly: true, isNamespace: false, span });
      }
      continue;
    }

    const exported = hasExportModifier(st);
    if (hasDisallowedModifiers(st, [ts.SyntaxKind.ExportKeyword])) {
      decls.push({ kind: "bad", reason: "Only 'export' modifier is allowed on top-level declarations.", span });
      continue;
    }

    if (ts.isTypeAliasDeclaration(st)) {
      if (st.typeParameters?.length) {
        decls.push({ kind: "bad", reason: "Generic type aliases are not supported in v0.1.", span });
      } else {
        decls.push({ kind: "typeAlias", exported, name: st.name.text, ty: dumpType(st.type), span });
      }
    } else if (ts.isFunctionDeclaration(st)) {
      if (!st.name || !st.body || !st.type || st.typeParameters?.length || st.asteriskToken) {
        decls.push({ kind: "bad", reason: "Function declarations must be named, non-generic, non-generator, with explicit return type.", span });
        continue;
      }
      const params: RawParam[] = [];
      let badParam: string | null = null;
      for (const p of st.parameters) {
        if (!ts.isIdentifier(p.name) || p.name.text === "this" || !p.type || p.dotDotDotToken || p.questionToken || p.initializer) {
          badParam = "Function parameters must be plain typed non-'this' identifiers.";
          break;
        }
        params.push({ name: p.name.text, ty: dumpType(p.type), shape: null });
      }
      if (badParam) decls.push({ kind: "bad", reason: badParam, span });
      else decls.push({ kind: "fnDecl", exported, isBoundary: false, name: st.name.text, params, retTy: dumpType(st.type), body: dumpStmts(sf, st.body.statements), span });
    } else if (ts.isVariableStatement(st)) {
      decls.push(dumpConstDecl(sf, st, exported, span));
    } else {
      decls.push({ kind: "bad", reason: `Unsupported top-level declaration (${ts.SyntaxKind[st.kind]}).`, span });
    }
  }

  return { modName, filePath, imports, decls };
}

export function collectSoundFiles(targets: readonly string[]): string[] {
  const out: string[] = [];
  const walk = (p: string): void => {
    const abs = path.resolve(p);
    const stat = fs.statSync(abs);
    if (stat.isDirectory()) {
      for (const entry of fs.readdirSync(abs, { withFileTypes: true })) {
        if (entry.name === "node_modules" || entry.name === ".git" || entry.name.startsWith(".")) continue;
        walk(path.join(abs, entry.name));
      }
    } else if (abs.endsWith(".sound.ts")) {
      out.push(abs);
    }
  };
  for (const t of targets) walk(t);
  return out.sort();
}

export function parseProjectFromFiles(rootDir: string, absFiles: readonly string[]): RawProject {
  const soundFiles = absFiles.filter((f) => f.endsWith(".sound.ts")).sort();
  return {
    files: soundFiles.map((f) => parseSoundFile(rootDir, f, fs.readFileSync(f, "utf8"))),
  };
}
