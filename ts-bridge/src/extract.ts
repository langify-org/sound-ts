// TypeScript Compiler API AST & Type Extractor -> SoundTs JSON Program (v0.6)
// Supports single files, multi-file relative import DAG bundling, and resilient per-declaration scanning.
import * as fs from "node:fs";
import * as path from "node:path";
import ts from "typescript";
import type { SoundTy } from "./runtime.ts";

export interface SoundSourceSpan {
  file: string;
  line: number;
  col: number;
}

export interface SoundSchemaDecl {
  name: string;
  baseTy: SoundTy;
  param: string;
  pred: Record<string, unknown>;
  span?: SoundSourceSpan;
}

export interface SoundFfiDecl {
  name: string;
  params: [string, SoundTy][];
  okTy: SoundTy;
  errTy: SoundTy;
  span?: SoundSourceSpan;
}

export interface SoundFuncDecl {
  name: string;
  params: [string, SoundTy][];
  retTy: SoundTy;
  body: Record<string, unknown>;
  exported: boolean;
  layer: "core" | "shell";
  span?: SoundSourceSpan;
}

export interface SoundProgram {
  schemas: SoundSchemaDecl[];
  ffis: SoundFfiDecl[];
  funcs: SoundFuncDecl[];
}

export interface UnsupportedDecl {
  declKind: "schema" | "ffi" | "func" | "class" | "stmt";
  name: string;
  span: SoundSourceSpan;
  reason: string;
}

export interface ScanFileResult {
  file: string;
  program: SoundProgram;
  unsupported: UnsupportedDecl[];
  skippedTypeDecls: number;
  skippedConstDecls: number;
}

interface ExtractCtx {
  checker: ts.TypeChecker;
  schemaVarToName: Map<string, string>;
  ffiVarToName: Map<string, string>;
  payloadAliases: Map<string, string>;
  topLevelFuncs: Set<string>;
}

function unwrapParens(node: ts.Expression): ts.Expression {
  let cur = node;
  while (ts.isParenthesizedExpression(cur)) {
    cur = cur.expression;
  }
  return cur;
}

function getPropertyNameText(name: ts.PropertyName): string {
  if (ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name)) {
    return name.text;
  }
  return name.getText();
}

function getLayerFromJsDoc(node: ts.Node): "core" | "shell" {
  const tags = ts.getJSDocTags(node);
  for (const tag of tags) {
    if (tag.tagName.text === "layer") {
      const comment = typeof tag.comment === "string" ? tag.comment.trim() : "";
      if (comment.startsWith("shell")) return "shell";
    }
  }
  return "core";
}

function hasShellJsDocOnType(t: ts.Type): boolean {
  const decl = t.getCallSignatures()[0]?.declaration;
  if (decl) {
    if (getLayerFromJsDoc(decl) === "shell") return true;
    if (decl.parent && getLayerFromJsDoc(decl.parent) === "shell") return true;
  }
  return false;
}

function typeNodeToSoundTy(ctx: ExtractCtx, tn: ts.TypeNode | undefined): SoundTy | undefined {
  if (!tn) return undefined;
  if (ts.isParenthesizedTypeNode(tn)) {
    return typeNodeToSoundTy(ctx, tn.type);
  }
  switch (tn.kind) {
    case ts.SyntaxKind.BigIntKeyword:
      return { tag: "int" };
    case ts.SyntaxKind.NumberKeyword:
      return { tag: "safeInt" };
    case ts.SyntaxKind.StringKeyword:
      return { tag: "str" };
    case ts.SyntaxKind.BooleanKeyword:
      return { tag: "bool" };
    case ts.SyntaxKind.VoidKeyword:
    case ts.SyntaxKind.UndefinedKeyword:
    case ts.SyntaxKind.UnknownKeyword:
    case ts.SyntaxKind.AnyKeyword:
    case ts.SyntaxKind.NeverKeyword:
      return { tag: "unit" };
  }
  if (ts.isTypeOperatorNode(tn) && tn.operator === ts.SyntaxKind.ReadonlyKeyword) {
    return typeNodeToSoundTy(ctx, tn.type);
  }
  if (ts.isArrayTypeNode(tn)) {
    const elem = typeNodeToSoundTy(ctx, tn.elementType);
    return elem ? { tag: "list", elem } : undefined;
  }
  if (ts.isFunctionTypeNode(tn)) {
    const params: SoundTy[] = tn.parameters.map((p) => {
      const pt = p.type ? ctx.checker.getTypeFromTypeNode(p.type) : ctx.checker.getTypeAtLocation(p);
      return tsTypeToSoundTy(ctx, pt, p.type);
    });
    const retTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(tn.type), tn.type);
    const isShell = retTy.tag === "effect" || getLayerFromJsDoc(tn) === "shell" ||
      (tn.parent ? getLayerFromJsDoc(tn.parent) === "shell" : false) ||
      (tn.parent?.parent?.parent ? getLayerFromJsDoc(tn.parent.parent.parent) === "shell" : false);
    return { tag: "fn", isShell, params, retTy };
  }
  if (ts.isTypeLiteralNode(tn)) {
    const fields: [string, SoundTy][] = [];
    for (const member of tn.members) {
      if (ts.isPropertySignature(member) && member.type) {
        const key = getPropertyNameText(member.name);
        let fty = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(member.type), member.type);
        if (member.questionToken && fty.tag !== "option") {
          fty = { tag: "option", elem: fty };
        }
        fields.push([key, fty]);
      }
    }
    return { tag: "record", fields };
  }
  if (ts.isIntersectionTypeNode(tn)) {
    for (const member of tn.types) {
      if (ts.isTypeReferenceNode(member)) {
        const refName = ts.isIdentifier(member.typeName) ? member.typeName.text : member.typeName.getText();
        const args = member.typeArguments ?? [];
        if (refName === "Brand" && args.length >= 1) {
          const arg0 = args[0]!;
          if (ts.isLiteralTypeNode(arg0) && ts.isStringLiteral(arg0.literal)) {
            return { tag: "brand", name: arg0.literal.text };
          }
        }
      }
    }
  }
  if (ts.isUnionTypeNode(tn)) {
    const isNilNode = (m: ts.TypeNode): boolean =>
      m.kind === ts.SyntaxKind.UndefinedKeyword ||
      (ts.isLiteralTypeNode(m) && m.literal.kind === ts.SyntaxKind.NullKeyword);
    const hasNil = tn.types.some(isNilNode);
    if (hasNil) {
      const rest = tn.types.filter((m) => !isNilNode(m));
      if (rest.length === 1 && rest[0]) {
        const elem = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(rest[0]), rest[0]);
        if (elem.tag === "option") {
          throw new Error(`Nested Option/nullable collapse is unsound in SoundTs: ${tn.getText()}`);
        }
        return { tag: "option", elem };
      }
    }
  }
  if (ts.isTypeReferenceNode(tn)) {
    const name = ts.isIdentifier(tn.typeName) ? tn.typeName.text : tn.typeName.getText();
    const args = tn.typeArguments ?? [];
    if ((name === "Array" || name === "ReadonlyArray") && args.length === 1) {
      const elem = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[0]!), args[0]);
      return { tag: "list", elem };
    }
    if (name === "Option" && args.length === 1) {
      const elem = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[0]!), args[0]);
      return { tag: "option", elem };
    }
    if (name === "Result" && args.length === 2) {
      const okTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[0]!), args[0]);
      const errTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[1]!), args[1]);
      return { tag: "result", ok: okTy, err: errTy };
    }
    if (name === "Effect" && args.length === 2) {
      const okTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[0]!), args[0]);
      const errTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[1]!), args[1]);
      return { tag: "effect", ok: okTy, err: errTy };
    }
    if (name === "Brand" && args.length >= 1) {
      const arg0 = args[0]!;
      if (ts.isLiteralTypeNode(arg0) && ts.isStringLiteral(arg0.literal)) {
        return { tag: "brand", name: arg0.literal.text };
      }
    }
  }
  return undefined;
}

function getPropertyType(ctx: ExtractCtx, t: ts.Type, propName: string): ts.Type | undefined {
  const sym = t.getProperty(propName);
  if (!sym) return undefined;
  return ctx.checker.getTypeOfSymbolAtLocation(sym, sym.valueDeclaration ?? sym.declarations![0]!);
}

function tsTypeToSoundTy(ctx: ExtractCtx, t: ts.Type, tn?: ts.TypeNode): SoundTy {
  const fromNode = typeNodeToSoundTy(ctx, tn);
  if (fromNode) return fromNode;

  if (t.aliasSymbol) {
    const aliasName = t.aliasSymbol.name;
    const tArgs = t.aliasTypeArguments ?? [];
    if (aliasName === "Brand" && tArgs.length >= 1 && tArgs[0]!.isStringLiteral()) {
      return { tag: "brand", name: tArgs[0]!.value };
    }
    if (aliasName === "Option" && tArgs.length === 1) {
      return { tag: "option", elem: tsTypeToSoundTy(ctx, tArgs[0]!) };
    }
    if (aliasName === "Result" && tArgs.length === 2) {
      return {
        tag: "result",
        ok: tsTypeToSoundTy(ctx, tArgs[0]!),
        err: tsTypeToSoundTy(ctx, tArgs[1]!),
      };
    }
  }
  if (t.symbol?.name === "Effect") {
    const tArgs = ctx.checker.getTypeArguments(t as ts.TypeReference);
    if (tArgs.length === 2) {
      return {
        tag: "effect",
        ok: tsTypeToSoundTy(ctx, tArgs[0]!),
        err: tsTypeToSoundTy(ctx, tArgs[1]!),
      };
    }
  }

  // Primitive flags
  if (t.flags & (ts.TypeFlags.BigInt | ts.TypeFlags.BigIntLike)) return { tag: "int" };
  if (t.flags & (ts.TypeFlags.Number | ts.TypeFlags.NumberLike)) return { tag: "safeInt" };
  if (t.flags & (ts.TypeFlags.String | ts.TypeFlags.StringLike)) return { tag: "str" };
  if (t.flags & (ts.TypeFlags.Boolean | ts.TypeFlags.BooleanLike)) return { tag: "bool" };
  if (t.flags & (ts.TypeFlags.Void | ts.TypeFlags.Undefined | ts.TypeFlags.Unknown | ts.TypeFlags.Any | ts.TypeFlags.Never)) {
    return { tag: "unit" };
  }

  // Intersection (e.g., expanded Brand<Name, Base> or Effect `string & Brand<"K">`)
  if (t.isIntersection()) {
    for (const part of t.types) {
      const partName = part.aliasSymbol?.name ?? part.symbol?.name;
      if (partName === "Brand") {
        const tArgs = part.aliasTypeArguments ?? ctx.checker.getTypeArguments(part as ts.TypeReference);
        if (tArgs.length >= 1 && tArgs[0]!.isStringLiteral()) {
          return { tag: "brand", name: tArgs[0]!.value };
        }
      }
      for (const prop of part.getProperties()) {
        const pt = ctx.checker.getTypeOfSymbolAtLocation(
          prop,
          prop.valueDeclaration ?? prop.declarations![0]!,
        );
        const nonUndef = ctx.checker.getNonNullableType(pt);
        if (nonUndef.isStringLiteral()) {
          return { tag: "brand", name: nonUndef.value };
        }
        if (nonUndef.flags & ts.TypeFlags.Object) {
          for (const nestedProp of nonUndef.getProperties()) {
            const npt = ctx.checker.getTypeOfSymbolAtLocation(
              nestedProp,
              nestedProp.valueDeclaration ?? nestedProp.declarations![0]!,
            );
            const nestedNonUndef = ctx.checker.getNonNullableType(npt);
            if (nestedNonUndef.isStringLiteral()) {
              return { tag: "brand", name: nestedNonUndef.value };
            }
          }
        }
      }
    }
  }

  // Array / ReadonlyArray
  if (ctx.checker.isArrayType(t)) {
    const tArgs = ctx.checker.getTypeArguments(t as ts.TypeReference);
    const elem = tArgs[0] ? tsTypeToSoundTy(ctx, tArgs[0]) : ({ tag: "unit" } as const);
    return { tag: "list", elem };
  }

  // Union: Option (`T | undefined` or `T | null`, 1-level only), Result<T, E>, or tagged ADT
  if (t.isUnion()) {
    const isNilFlag = (m: ts.Type): boolean => (m.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Null)) !== 0;
    const hasNil = t.types.some(isNilFlag);
    if (hasNil) {
      const nonNil = t.types.filter((m) => !isNilFlag(m));
      if (nonNil.length > 0 && nonNil.every((m) => (m.flags & ts.TypeFlags.BooleanLiteral) !== 0)) {
        return { tag: "option", elem: { tag: "bool" } };
      }
      if (nonNil.length === 1 && nonNil[0]) {
        const elem = tsTypeToSoundTy(ctx, nonNil[0]);
        if (elem.tag === "option") {
          throw new Error(`Nested Option/nullable collapse is unsound in SoundTs: ${ctx.checker.typeToString(t)}`);
        }
        return { tag: "option", elem };
      }
      if (nonNil.length > 1) {
        const elem = tsTypeToSoundTy(ctx, ctx.checker.getNonNullableType(t));
        if (elem.tag === "option") {
          throw new Error(`Nested Option/nullable collapse is unsound in SoundTs: ${ctx.checker.typeToString(t)}`);
        }
        return { tag: "option", elem };
      }
    }

    if (t.types.length === 2) {
      const mOk = t.types.find((m) => getPropertyType(ctx, m, "tag")?.isStringLiteral() &&
        (getPropertyType(ctx, m, "tag") as ts.StringLiteralType).value === "ok" &&
        getPropertyType(ctx, m, "value") !== undefined);
      const mErr = t.types.find((m) => getPropertyType(ctx, m, "tag")?.isStringLiteral() &&
        (getPropertyType(ctx, m, "tag") as ts.StringLiteralType).value === "err" &&
        getPropertyType(ctx, m, "error") !== undefined);
      if (mOk && mErr) {
        return {
          tag: "result",
          ok: tsTypeToSoundTy(ctx, getPropertyType(ctx, mOk, "value")!),
          err: tsTypeToSoundTy(ctx, getPropertyType(ctx, mErr, "error")!),
        };
      }
    }

    const variants: [string, SoundTy][] = [];
    let isAdt = true;
    for (const member of t.types) {
      const tagT = getPropertyType(ctx, member, "tag");
      const valT = getPropertyType(ctx, member, "value");
      if (tagT && tagT.isStringLiteral() && valT) {
        variants.push([tagT.value, tsTypeToSoundTy(ctx, valT)]);
      } else {
        isAdt = false;
        break;
      }
    }
    if (isAdt && variants.length > 0) {
      return { tag: "adt", variants };
    }
  }

  // Callable / Function Type -> `Ty.fn`
  const callSigs = t.getCallSignatures();
  if (callSigs.length > 0) {
    const sig = callSigs[0]!;
    const params: SoundTy[] = sig.parameters.map((p) => {
      const pt = ctx.checker.getTypeOfSymbolAtLocation(p, p.valueDeclaration ?? sig.declaration!);
      return tsTypeToSoundTy(ctx, pt);
    });
    const retTy = tsTypeToSoundTy(ctx, sig.getReturnType());
    const isShell = retTy.tag === "effect" || hasShellJsDocOnType(t);
    return { tag: "fn", isShell, params, retTy };
  }

  // Plain Object / Record
  if (t.flags & ts.TypeFlags.Object) {
    const fields: [string, SoundTy][] = [];
    for (const prop of t.getProperties()) {
      const pt = getPropertyType(ctx, t, prop.name);
      if (pt) {
        let fty = tsTypeToSoundTy(ctx, pt);
        if ((prop.flags & ts.SymbolFlags.Optional) !== 0 && fty.tag !== "option") {
          fty = { tag: "option", elem: fty };
        }
        fields.push([prop.name, fty]);
      }
    }
    return { tag: "record", fields };
  }

  throw new Error(`Unsupported TS type for SoundTs: ${ctx.checker.typeToString(t)}`);
}

function getLambdaParamAndBody(fn: ts.Expression): {
  params: string[];
  bodyExpr?: ts.Expression;
  bodyBlock?: ts.Block;
  fnNode: ts.ArrowFunction | ts.FunctionExpression;
} {
  const unwrapped = unwrapParens(fn);
  if (!ts.isArrowFunction(unwrapped) && !ts.isFunctionExpression(unwrapped)) {
    throw new Error(`Expected arrow/function expression, got: ${unwrapped.getText()}`);
  }
  const params = unwrapped.parameters.map((p) =>
    ts.isIdentifier(p.name) ? p.name.text : p.name.getText(),
  );
  if (ts.isBlock(unwrapped.body)) {
    return { params, bodyBlock: unwrapped.body, fnNode: unwrapped };
  }
  return { params, bodyExpr: unwrapped.body, fnNode: unwrapped };
}

function extractBodyOfCallback(ctx: ExtractCtx, fn: ts.Expression): {
  params: string[];
  expr: Record<string, unknown>;
} {
  const { params, bodyExpr, bodyBlock } = getLambdaParamAndBody(fn);
  if (bodyExpr) {
    return { params, expr: extractExpr(ctx, bodyExpr) };
  }
  return { params, expr: extractStatements(ctx, bodyBlock!.statements) };
}

function isNullOrUndefinedExpr(e: ts.Expression): boolean {
  const u = unwrapParens(e);
  return (ts.isIdentifier(u) && u.text === "undefined") || u.kind === ts.SyntaxKind.NullKeyword;
}

function detectNilCheck(
  ctx: ExtractCtx,
  condExpr: ts.Expression,
): { varName: string; trueMeansSome: boolean } | undefined {
  const u = unwrapParens(condExpr);
  if (!ts.isBinaryExpression(u)) return undefined;
  const k = u.operatorToken.kind;
  const isEq = k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken;
  const isNeq = k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken;
  if (!isEq && !isNeq) return undefined;

  let identNode: ts.Identifier | undefined;
  if (ts.isIdentifier(unwrapParens(u.left)) && isNullOrUndefinedExpr(u.right)) {
    identNode = unwrapParens(u.left) as ts.Identifier;
  } else if (ts.isIdentifier(unwrapParens(u.right)) && isNullOrUndefinedExpr(u.left)) {
    identNode = unwrapParens(u.right) as ts.Identifier;
  }
  if (!identNode) return undefined;

  const ty = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(identNode));
  if (ty.tag !== "option") return undefined;
  return { varName: identNode.text, trueMeansSome: isNeq };
}

function maybeWrapOption(
  expectedTy: SoundTy | undefined,
  actualExpr: Record<string, unknown>,
  actualTsTy: ts.Type,
): Record<string, unknown> {
  if (!expectedTy || expectedTy.tag !== "option") return actualExpr;
  if ((actualTsTy.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Null)) !== 0) {
    return { tag: "optNone", elemTy: expectedTy.elem };
  }
  if (
    actualTsTy.isUnion() &&
    actualTsTy.types.some((m) => (m.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Null)) !== 0)
  ) {
    return actualExpr;
  }
  if (actualExpr.tag === "optNone" || actualExpr.tag === "optSome" || actualExpr.tag === "matchOpt") {
    return actualExpr;
  }
  return { tag: "optSome", val: actualExpr };
}

function exprProducesInt(ctx: ExtractCtx, rawNode: ts.Expression, extracted: Record<string, unknown>): boolean {
  if (extracted.tag === "intLit") return true;
  if (extracted.tag === "unOp" && (extracted.op === "strLen" || extracted.op === "safeIntToInt" || extracted.op === "negInt")) {
    return true;
  }
  if (extracted.tag === "binOp" && (extracted.op === "add" || extracted.op === "sub" || extracted.op === "mul")) {
    return true;
  }
  const t = ctx.checker.getTypeAtLocation(rawNode);
  return (t.flags & (ts.TypeFlags.BigInt | ts.TypeFlags.BigIntLike)) !== 0;
}

function coerceToIntExpr(extracted: Record<string, unknown>): Record<string, unknown> {
  if (extracted.tag === "safeIntLit") {
    return { tag: "intLit", val: String(extracted.val) };
  }
  return { tag: "unOp", op: "safeIntToInt", arg: extracted };
}

function extractExpr(ctx: ExtractCtx, rawNode: ts.Expression): Record<string, unknown> {
  const node = unwrapParens(rawNode);

  if (ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) {
    const asTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node), node.type);
    return { tag: "unsafeCast", target: extractExpr(ctx, node.expression), asTy };
  }

  if (ts.isBigIntLiteral(node)) {
    const raw = node.text.endsWith("n") ? node.text.slice(0, -1) : node.text;
    return { tag: "intLit", val: raw.replaceAll("_", "") };
  }
  if (ts.isNumericLiteral(node)) {
    const clean = node.text.replaceAll("_", "");
    if (!/^\d+$/.test(clean)) {
      const n = Number(clean);
      if (!Number.isInteger(n)) {
        throw new Error(`Unsupported non-integer numeric literal for SoundTs: ${node.getText()}`);
      }
      return { tag: "safeIntLit", val: String(n) };
    }
    return { tag: "safeIntLit", val: clean };
  }
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) {
    return { tag: "strLit", val: node.text };
  }
  if (ts.isTemplateExpression(node)) {
    let acc: Record<string, unknown> = { tag: "strLit", val: node.head.text };
    for (const span of node.templateSpans) {
      const exprTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(span.expression));
      if (exprTy.tag !== "str" && exprTy.tag !== "brand") {
        throw new Error(`Unsupported non-string template interpolation (${exprTy.tag}): ${span.expression.getText()}`);
      }
      const part = exprTy.tag === "brand"
        ? { tag: "brandUnwrap", target: extractExpr(ctx, span.expression) }
        : extractExpr(ctx, span.expression);
      acc = { tag: "binOp", op: "strConcat", lhs: acc, rhs: part };
      if (span.literal.text.length > 0) {
        acc = { tag: "binOp", op: "strConcat", lhs: acc, rhs: { tag: "strLit", val: span.literal.text } };
      }
    }
    return acc;
  }
  if (node.kind === ts.SyntaxKind.TrueKeyword) {
    return { tag: "boolLit", val: true };
  }
  if (node.kind === ts.SyntaxKind.FalseKeyword) {
    return { tag: "boolLit", val: false };
  }
  if (node.kind === ts.SyntaxKind.NullKeyword) {
    const ctxTsTy = ctx.checker.getContextualType(node);
    if (ctxTsTy) {
      const st = tsTypeToSoundTy(ctx, ctxTsTy);
      if (st.tag === "option") {
        return { tag: "optNone", elemTy: st.elem };
      }
    }
    return { tag: "unitLit" };
  }
  if (ts.isIdentifier(node)) {
    if (node.text === "undefined") {
      const ctxTsTy = ctx.checker.getContextualType(node);
      if (ctxTsTy) {
        const st = tsTypeToSoundTy(ctx, ctxTsTy);
        if (st.tag === "option") {
          return { tag: "optNone", elemTy: st.elem };
        }
      }
      return { tag: "unitLit" };
    }
    return { tag: "var", name: node.text };
  }

  if (ts.isPrefixUnaryExpression(node)) {
    if (node.operator === ts.SyntaxKind.MinusToken) {
      const inner = unwrapParens(node.operand);
      if (ts.isBigIntLiteral(inner)) {
        const raw = inner.text.endsWith("n") ? inner.text.slice(0, -1) : inner.text;
        return { tag: "intLit", val: `-${raw.replaceAll("_", "")}` };
      }
      if (ts.isNumericLiteral(inner)) {
        return { tag: "safeIntLit", val: `-${inner.text.replaceAll("_", "")}` };
      }
      const arg = extractExpr(ctx, inner);
      const innerTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(inner));
      return { tag: "unOp", op: innerTy.tag === "int" ? "negInt" : "negSafeInt", arg };
    }
    if (node.operator === ts.SyntaxKind.ExclamationToken) {
      return { tag: "unOp", op: "notBool", arg: extractExpr(ctx, node.operand) };
    }
  }

  if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) {
    if (node.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) {
      throw new Error("Unsupported async arrow function (external Promise/async boundary)");
    }
    const sig = ctx.checker.getSignatureFromDeclaration(node);
    const params: [string, SoundTy][] = node.parameters.map((p, idx) => {
      const pName = ts.isIdentifier(p.name) ? p.name.text : p.name.getText();
      let pTsTy = ctx.checker.getTypeAtLocation(p);
      if ((pTsTy.flags & ts.TypeFlags.Any) && sig && sig.parameters[idx]) {
        pTsTy = ctx.checker.getTypeOfSymbolAtLocation(sig.parameters[idx]!, node);
      }
      return [pName, tsTypeToSoundTy(ctx, pTsTy, p.type)];
    });
    const retTsTy = sig ? ctx.checker.getReturnTypeOfSignature(sig) : undefined;
    const retTy = node.type
      ? tsTypeToSoundTy(ctx, retTsTy ?? ctx.checker.getTypeFromTypeNode(node.type), node.type)
      : tsTypeToSoundTy(ctx, retTsTy!);
    const isShell = retTy.tag === "effect" || getLayerFromJsDoc(node) === "shell";
    const body = ts.isBlock(node.body)
      ? extractStatements(ctx, node.body.statements)
      : extractExpr(ctx, node.body);
    return { tag: "lam", isShell, params, retTy, body };
  }

  if (ts.isBinaryExpression(node)) {
    if (node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      return { tag: "mutateHeap", key: node.left.getText(), val: extractExpr(ctx, node.right) };
    }
    const lhsRaw = extractExpr(ctx, node.left);
    const rhsRaw = extractExpr(ctx, node.right);
    const lTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node.left));
    const rTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node.right));

    switch (node.operatorToken.kind) {
      case ts.SyntaxKind.QuestionQuestionToken:
        return {
          tag: "matchOpt",
          scrut: lhsRaw,
          someVar: "__coalesceVal",
          someBr: { tag: "var", name: "__coalesceVal" },
          noneBr: rhsRaw,
        };
      case ts.SyntaxKind.PlusToken:
        if (lTy.tag === "str" || rTy.tag === "str") {
          return { tag: "binOp", op: "strConcat", lhs: lhsRaw, rhs: rhsRaw };
        }
        if (lTy.tag === "int" && rTy.tag === "int") {
          return { tag: "binOp", op: "add", lhs: lhsRaw, rhs: rhsRaw };
        }
        return { tag: "uncheckedSafeIntArith", op: "+", lhs: lhsRaw, rhs: rhsRaw };
      case ts.SyntaxKind.MinusToken:
        if (lTy.tag === "int" && rTy.tag === "int") {
          return { tag: "binOp", op: "sub", lhs: lhsRaw, rhs: rhsRaw };
        }
        return { tag: "uncheckedSafeIntArith", op: "-", lhs: lhsRaw, rhs: rhsRaw };
      case ts.SyntaxKind.AsteriskToken:
        if (lTy.tag === "int" && rTy.tag === "int") {
          return { tag: "binOp", op: "mul", lhs: lhsRaw, rhs: rhsRaw };
        }
        return { tag: "uncheckedSafeIntArith", op: "*", lhs: lhsRaw, rhs: rhsRaw };
      case ts.SyntaxKind.SlashToken:
        return { tag: "uncheckedSafeIntArith", op: "/", lhs: lhsRaw, rhs: rhsRaw };
      case ts.SyntaxKind.LessThanToken:
      case ts.SyntaxKind.GreaterThanToken:
      case ts.SyntaxKind.LessThanEqualsToken:
      case ts.SyntaxKind.GreaterThanEqualsToken: {
        const lhsIsInt = exprProducesInt(ctx, node.left, lhsRaw);
        const rhsIsInt = exprProducesInt(ctx, node.right, rhsRaw);
        const useInt = lhsIsInt || rhsIsInt;
        const lFinal = useInt && !lhsIsInt ? coerceToIntExpr(lhsRaw) : lhsRaw;
        const rFinal = useInt && !rhsIsInt ? coerceToIntExpr(rhsRaw) : rhsRaw;
        const ltOp = useInt ? "ltInt" : "ltSafeInt";
        const k = node.operatorToken.kind;
        if (k === ts.SyntaxKind.LessThanToken) {
          return { tag: "binOp", op: ltOp, lhs: lFinal, rhs: rFinal };
        }
        if (k === ts.SyntaxKind.GreaterThanToken) {
          return { tag: "binOp", op: ltOp, lhs: rFinal, rhs: lFinal };
        }
        if (k === ts.SyntaxKind.LessThanEqualsToken) {
          return { tag: "unOp", op: "notBool", arg: { tag: "binOp", op: ltOp, lhs: rFinal, rhs: lFinal } };
        }
        return { tag: "unOp", op: "notBool", arg: { tag: "binOp", op: ltOp, lhs: lFinal, rhs: rFinal } };
      }
      case ts.SyntaxKind.EqualsEqualsEqualsToken:
      case ts.SyntaxKind.EqualsEqualsToken: {
        if (lTy.tag === "option" && isNullOrUndefinedExpr(node.right)) {
          return {
            tag: "matchOpt",
            scrut: lhsRaw,
            someVar: "_nilCheckVal",
            someBr: { tag: "boolLit", val: false },
            noneBr: { tag: "boolLit", val: true },
          };
        }
        if (rTy.tag === "option" && isNullOrUndefinedExpr(node.left)) {
          return {
            tag: "matchOpt",
            scrut: rhsRaw,
            someVar: "_nilCheckVal",
            someBr: { tag: "boolLit", val: false },
            noneBr: { tag: "boolLit", val: true },
          };
        }
        if (lTy.tag === "str" || rTy.tag === "str") {
          return { tag: "binOp", op: "eqStr", lhs: lhsRaw, rhs: rhsRaw };
        }
        if (lTy.tag === "bool" || rTy.tag === "bool") {
          return { tag: "binOp", op: "eqBool", lhs: lhsRaw, rhs: rhsRaw };
        }
        const lhsIsInt = exprProducesInt(ctx, node.left, lhsRaw);
        const rhsIsInt = exprProducesInt(ctx, node.right, rhsRaw);
        const useInt = lhsIsInt || rhsIsInt;
        return {
          tag: "binOp",
          op: useInt ? "eqInt" : "eqSafeInt",
          lhs: useInt && !lhsIsInt ? coerceToIntExpr(lhsRaw) : lhsRaw,
          rhs: useInt && !rhsIsInt ? coerceToIntExpr(rhsRaw) : rhsRaw,
        };
      }
      case ts.SyntaxKind.ExclamationEqualsEqualsToken:
      case ts.SyntaxKind.ExclamationEqualsToken: {
        if (lTy.tag === "option" && isNullOrUndefinedExpr(node.right)) {
          return {
            tag: "matchOpt",
            scrut: lhsRaw,
            someVar: "_nilCheckVal",
            someBr: { tag: "boolLit", val: true },
            noneBr: { tag: "boolLit", val: false },
          };
        }
        if (rTy.tag === "option" && isNullOrUndefinedExpr(node.left)) {
          return {
            tag: "matchOpt",
            scrut: rhsRaw,
            someVar: "_nilCheckVal",
            someBr: { tag: "boolLit", val: true },
            noneBr: { tag: "boolLit", val: false },
          };
        }
        if (lTy.tag === "str" || rTy.tag === "str") {
          return { tag: "unOp", op: "notBool", arg: { tag: "binOp", op: "eqStr", lhs: lhsRaw, rhs: rhsRaw } };
        }
        if (lTy.tag === "bool" || rTy.tag === "bool") {
          return { tag: "unOp", op: "notBool", arg: { tag: "binOp", op: "eqBool", lhs: lhsRaw, rhs: rhsRaw } };
        }
        const lhsIsInt = exprProducesInt(ctx, node.left, lhsRaw);
        const rhsIsInt = exprProducesInt(ctx, node.right, rhsRaw);
        const useInt = lhsIsInt || rhsIsInt;
        return {
          tag: "unOp",
          op: "notBool",
          arg: {
            tag: "binOp",
            op: useInt ? "eqInt" : "eqSafeInt",
            lhs: useInt && !lhsIsInt ? coerceToIntExpr(lhsRaw) : lhsRaw,
            rhs: useInt && !rhsIsInt ? coerceToIntExpr(rhsRaw) : rhsRaw,
          },
        };
      }
      case ts.SyntaxKind.AmpersandAmpersandToken:
        return { tag: "binOp", op: "andBool", lhs: lhsRaw, rhs: rhsRaw };
      case ts.SyntaxKind.BarBarToken:
        return { tag: "binOp", op: "orBool", lhs: lhsRaw, rhs: rhsRaw };
    }
  }

  if (ts.isConditionalExpression(node)) {
    const nilCheck = detectNilCheck(ctx, node.condition);
    if (nilCheck) {
      const someNode = nilCheck.trueMeansSome ? node.whenTrue : node.whenFalse;
      const noneNode = nilCheck.trueMeansSome ? node.whenFalse : node.whenTrue;
      return {
        tag: "matchOpt",
        scrut: { tag: "var", name: nilCheck.varName },
        someVar: nilCheck.varName,
        someBr: extractExpr(ctx, someNode),
        noneBr: extractExpr(ctx, noneNode),
      };
    }
    return {
      tag: "ifElse",
      cond: extractExpr(ctx, node.condition),
      thenBr: extractExpr(ctx, node.whenTrue),
      elseBr: extractExpr(ctx, node.whenFalse),
    };
  }

  if (ts.isPropertyAccessExpression(node)) {
    const fullText = node.getText();
    const aliased = ctx.payloadAliases.get(fullText);
    if (aliased) {
      return { tag: "var", name: aliased };
    }
    if (fullText === "Math.random" || fullText === "Date.now" || fullText.startsWith("process.env")) {
      return { tag: "impureGlobal", key: fullText };
    }
    const targetTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node.expression));
    if (targetTy.tag === "str" && node.name.text === "length") {
      return { tag: "unOp", op: "strLen", arg: extractExpr(ctx, node.expression) };
    }
    return { tag: "fieldGet", target: extractExpr(ctx, node.expression), field: node.name.text };
  }

  if (ts.isArrayLiteralExpression(node)) {
    const ctxTy = ctx.checker.getContextualType(node) ?? ctx.checker.getTypeAtLocation(node);
    const soundTy = tsTypeToSoundTy(ctx, ctxTy);
    const elemTy: SoundTy = soundTy.tag === "list" ? soundTy.elem : { tag: "safeInt" };
    return {
      tag: "listLit",
      elemTy,
      elems: node.elements.map((el) =>
        maybeWrapOption(elemTy, extractExpr(ctx, el), ctx.checker.getTypeAtLocation(el)),
      ),
    };
  }

  if (ts.isObjectLiteralExpression(node)) {
    const objTy = ctx.checker.getContextualType(node) ?? ctx.checker.getTypeAtLocation(node);
    const soundTy = tsTypeToSoundTy(ctx, objTy);
    if (soundTy.tag === "result") {
      let ctorTag = "";
      let valExpr: Record<string, unknown> = { tag: "unitLit" };
      for (const prop of node.properties) {
        if (ts.isPropertyAssignment(prop)) {
          const k = getPropertyNameText(prop.name);
          if (k === "tag" && ts.isStringLiteral(prop.initializer)) ctorTag = prop.initializer.text;
          else if (k === "value" || k === "error") valExpr = extractExpr(ctx, prop.initializer);
        } else if (ts.isShorthandPropertyAssignment(prop)) {
          if (prop.name.text === "value" || prop.name.text === "error") {
            valExpr = { tag: "var", name: prop.name.text };
          }
        }
      }
      if (ctorTag === "ok") return { tag: "ok", val: valExpr, errTy: soundTy.err };
      if (ctorTag === "err") return { tag: "err", val: valExpr, okTy: soundTy.ok };
    }
    if (soundTy.tag === "adt") {
      let ctorTag = "";
      let payloadExpr: Record<string, unknown> = { tag: "unitLit" };
      for (const prop of node.properties) {
        if (ts.isPropertyAssignment(prop)) {
          const k = getPropertyNameText(prop.name);
          if (k === "tag" && ts.isStringLiteral(prop.initializer)) {
            ctorTag = prop.initializer.text;
          } else if (k === "value") {
            payloadExpr = extractExpr(ctx, prop.initializer);
          }
        } else if (ts.isShorthandPropertyAssignment(prop) && prop.name.text === "value") {
          payloadExpr = { tag: "var", name: "value" };
        }
      }
      return { tag: "adtCtor", ctorTag, payload: payloadExpr, adtTy: soundTy };
    }
    const expectedFieldMap = soundTy.tag === "record" ? new Map(soundTy.fields) : undefined;
    const fields: [string, Record<string, unknown>][] = [];
    for (const prop of node.properties) {
      if (ts.isPropertyAssignment(prop)) {
        const k = getPropertyNameText(prop.name);
        const valExpr = extractExpr(ctx, prop.initializer);
        fields.push([k, maybeWrapOption(expectedFieldMap?.get(k), valExpr, ctx.checker.getTypeAtLocation(prop.initializer))]);
      } else if (ts.isShorthandPropertyAssignment(prop)) {
        const valExpr: Record<string, unknown> = { tag: "var", name: prop.name.text };
        fields.push([prop.name.text, maybeWrapOption(expectedFieldMap?.get(prop.name.text), valExpr, ctx.checker.getTypeAtLocation(prop.name))]);
      } else {
        throw new Error(`Unsupported object property syntax: ${prop.getText()}`);
      }
    }
    return { tag: "recordLit", fields };
  }

  if (ts.isCallExpression(node)) {
    const callee = unwrapParens(node.expression);
    const calleeText = callee.getText();

    if (calleeText === "Math.random" || calleeText === "Date.now") {
      return { tag: "impureGlobal", key: calleeText };
    }

    if (ts.isPropertyAccessExpression(callee)) {
      const method = callee.name.text;
      const targetTsTy = ctx.checker.getTypeAtLocation(callee.expression);
      if (ctx.checker.isArrayType(targetTsTy)) {
        const xsExpr = extractExpr(ctx, callee.expression);
        if (method === "map" && node.arguments.length === 1) {
          const cb = extractBodyOfCallback(ctx, node.arguments[0]!);
          return { tag: "listMap", xs: xsExpr, elemVar: cb.params[0] ?? "_", body: cb.expr };
        }
        if (method === "filter" && node.arguments.length === 1) {
          const cb = extractBodyOfCallback(ctx, node.arguments[0]!);
          return { tag: "listFilter", xs: xsExpr, elemVar: cb.params[0] ?? "_", pred: cb.expr };
        }
        if (method === "reduce" && node.arguments.length === 2) {
          const cb = extractBodyOfCallback(ctx, node.arguments[0]!);
          return {
            tag: "listReduce",
            xs: xsExpr,
            init: extractExpr(ctx, node.arguments[1]!),
            accVar: cb.params[0] ?? "acc",
            elemVar: cb.params[1] ?? "el",
            body: cb.expr,
          };
        }
      }
      throw new Error(`Unsupported method call '${calleeText}(...)' (external/DOM/stdlib method)`);
    }

    if (ts.isIdentifier(callee)) {
      const fn = callee.text;
      const args = node.arguments;
      if ((fn === "safeDiv" || fn === "safeDiv53") && args.length === 2) {
        return { tag: "binOp", op: "safeDiv53", lhs: extractExpr(ctx, args[0]!), rhs: extractExpr(ctx, args[1]!) };
      }
      if (fn === "safeDivBig" && args.length === 2) {
        return { tag: "binOp", op: "safeDiv", lhs: extractExpr(ctx, args[0]!), rhs: extractExpr(ctx, args[1]!) };
      }
      if (fn === "safeAdd" && args.length === 2) {
        return { tag: "binOp", op: "safeAdd", lhs: extractExpr(ctx, args[0]!), rhs: extractExpr(ctx, args[1]!) };
      }
      if (fn === "safeSub" && args.length === 2) {
        return { tag: "binOp", op: "safeSub", lhs: extractExpr(ctx, args[0]!), rhs: extractExpr(ctx, args[1]!) };
      }
      if (fn === "safeMul" && args.length === 2) {
        return { tag: "binOp", op: "safeMul", lhs: extractExpr(ctx, args[0]!), rhs: extractExpr(ctx, args[1]!) };
      }
      if (fn === "intToSafeInt" && args.length === 1) {
        return { tag: "intToSafeInt", arg: extractExpr(ctx, args[0]!) };
      }
      if (fn === "safeIntToInt" && args.length === 1) {
        return { tag: "unOp", op: "safeIntToInt", arg: extractExpr(ctx, args[0]!) };
      }
      if (fn === "none" && args.length === 0) {
        const ty = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node));
        const elemTy: SoundTy = ty.tag === "option" ? ty.elem : { tag: "unit" };
        return { tag: "optNone", elemTy };
      }
      if (fn === "some" && args.length === 1) {
        return { tag: "optSome", val: extractExpr(ctx, args[0]!) };
      }
      if (fn === "matchOption" && args.length === 3) {
        const someCb = extractBodyOfCallback(ctx, args[1]!);
        const noneCb = extractBodyOfCallback(ctx, args[2]!);
        return {
          tag: "matchOpt",
          scrut: extractExpr(ctx, args[0]!),
          someVar: someCb.params[0] ?? "_optVal",
          someBr: someCb.expr,
          noneBr: noneCb.expr,
        };
      }
      if (fn === "ok" && args.length === 1) {
        const resTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node));
        const errTy: SoundTy = resTy.tag === "result" ? resTy.err : { tag: "str" };
        return { tag: "ok", val: extractExpr(ctx, args[0]!), errTy };
      }
      if (fn === "err" && args.length === 1) {
        const resTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node));
        const okTy: SoundTy = resTy.tag === "result" ? resTy.ok : { tag: "safeInt" };
        return { tag: "err", val: extractExpr(ctx, args[0]!), okTy };
      }
      if (fn === "matchResult" && args.length === 3) {
        const okCb = extractBodyOfCallback(ctx, args[1]!);
        const errCb = extractBodyOfCallback(ctx, args[2]!);
        return {
          tag: "matchResult",
          scrut: extractExpr(ctx, args[0]!),
          okVar: okCb.params[0] ?? "okVal",
          okBr: okCb.expr,
          errVar: errCb.params[0] ?? "errVal",
          errBr: errCb.expr,
        };
      }
      if (fn === "schemaDecode" && args.length === 2) {
        const sIdent = unwrapParens(args[0]!).getText();
        const schemaName = ctx.schemaVarToName.get(sIdent) ?? sIdent;
        return { tag: "schemaDecode", schemaName, raw: extractExpr(ctx, args[1]!) };
      }
      if (fn === "brandUnwrap" && args.length === 1) {
        return { tag: "brandUnwrap", target: extractExpr(ctx, args[0]!) };
      }
      if (fn === "forgeBrand" && args.length === 2) {
        const firstArg = unwrapParens(args[0]!);
        const schemaName = ts.isStringLiteral(firstArg)
          ? firstArg.text
          : (ctx.schemaVarToName.get(firstArg.getText()) ?? firstArg.getText());
        return { tag: "forgeBrand", schemaName, raw: extractExpr(ctx, args[1]!) };
      }
      if (fn === "matchAdt" && args.length === 2) {
        const scrut = extractExpr(ctx, args[0]!);
        const objLit = unwrapParens(args[1]!);
        if (!ts.isObjectLiteralExpression(objLit)) {
          throw new Error(`matchAdt expects object literal handlers`);
        }
        const cases: [string, string, Record<string, unknown>][] = [];
        for (const prop of objLit.properties) {
          if (ts.isPropertyAssignment(prop)) {
            const caseTag = getPropertyNameText(prop.name);
            const cb = extractBodyOfCallback(ctx, prop.initializer);
            cases.push([caseTag, cb.params[0] ?? "_v", cb.expr]);
          }
        }
        return { tag: "switch", scrut, cases };
      }
      if (fn === "effectSucceed" && args.length === 1) {
        const effTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node));
        const errTy: SoundTy = effTy.tag === "effect" ? effTy.err : { tag: "str" };
        return { tag: "effectSucceed", val: extractExpr(ctx, args[0]!), errTy };
      }
      if (fn === "effectFail" && args.length === 1) {
        const effTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node));
        const okTy: SoundTy = effTy.tag === "effect" ? effTy.ok : { tag: "safeInt" };
        return { tag: "effectFail", err: extractExpr(ctx, args[0]!), okTy };
      }
      if (fn === "effectBind" && args.length === 2) {
        const cb = extractBodyOfCallback(ctx, args[1]!);
        return {
          tag: "effectBind",
          eff: extractExpr(ctx, args[0]!),
          varName: cb.params[0] ?? "_",
          cont: cb.expr,
        };
      }
      if (fn === "effectCatch" && args.length === 2) {
        const cb = extractBodyOfCallback(ctx, args[1]!);
        return {
          tag: "effectCatch",
          eff: extractExpr(ctx, args[0]!),
          errVar: cb.params[0] ?? "_err",
          handler: cb.expr,
        };
      }
      if (fn === "ffiCall" && args.length >= 1) {
        const ffiIdent = unwrapParens(args[0]!).getText();
        const ffiName = ctx.ffiVarToName.get(ffiIdent) ?? ffiIdent;
        return {
          tag: "ffiCall",
          ffiName,
          args: args.slice(1).map((a) => extractExpr(ctx, a)),
        };
      }

      // Check ambient lib/npm global calls (like encodeURIComponent, btoa, parseInt)
      const sym = ctx.checker.getSymbolAtLocation(callee);
      const declFile = sym?.declarations?.[0]?.getSourceFile().fileName ?? "";
      if (declFile.includes("node_modules") || declFile.includes("typescript/lib/lib.")) {
        throw new Error(`Unsupported external/stdlib global call '${fn}' (${path.basename(declFile)})`);
      }

      const resolvedSig = ctx.checker.getResolvedSignature(node);
      const expectedParams: SoundTy[] = resolvedSig
        ? resolvedSig.parameters.map((p) => {
            const pt = ctx.checker.getTypeOfSymbolAtLocation(p, p.valueDeclaration ?? node);
            return tsTypeToSoundTy(ctx, pt);
          })
        : [];
      const extractedArgs = args.map((a, idx) =>
        maybeWrapOption(expectedParams[idx], extractExpr(ctx, a), ctx.checker.getTypeAtLocation(a)),
      );

      if (!ctx.topLevelFuncs.has(fn)) {
        const calleeTsTy = ctx.checker.getTypeAtLocation(callee);
        if (calleeTsTy.getCallSignatures().length > 0) {
          return {
            tag: "callClosure",
            callee: { tag: "var", name: fn },
            args: extractedArgs,
          };
        }
      }

      return {
        tag: "callFunc",
        fnName: fn,
        args: extractedArgs,
      };
    }

    return {
      tag: "callClosure",
      callee: extractExpr(ctx, callee),
      args: node.arguments.map((a) => extractExpr(ctx, a)),
    };
  }

  throw new Error(`Unsupported TS expression (${ts.SyntaxKind[node.kind]}): ${node.getText().slice(0, 80)}`);
}

function extractSwitchStmt(ctx: ExtractCtx, stmt: ts.SwitchStatement): Record<string, unknown> {
  const scrutRaw = unwrapParens(stmt.expression);
  let scrutNode = scrutRaw;
  let scrutText = "";
  if (ts.isPropertyAccessExpression(scrutRaw) && scrutRaw.name.text === "tag") {
    scrutNode = scrutRaw.expression;
    scrutText = scrutNode.getText();
  }
  const scrutExpr = extractExpr(ctx, scrutNode);

  const cases: [string, string, Record<string, unknown>][] = [];
  let defaultBr: Record<string, unknown> | undefined;

  for (const clause of stmt.caseBlock.clauses) {
    const clauseStmts =
      clause.statements.length === 1 && ts.isBlock(clause.statements[0]!)
        ? clause.statements[0]!.statements
        : clause.statements;

    if (ts.isDefaultClause(clause)) {
      defaultBr = extractStatements(ctx, clauseStmts);
      continue;
    }

    if (!ts.isStringLiteral(clause.expression)) {
      throw new Error(`switch case must be string literal tag, got: ${clause.expression.getText()}`);
    }
    const caseTag = clause.expression.text;
    let binder = `_${caseTag}_val`;
    let startIdx = 0;

    if (clauseStmts.length >= 1 && ts.isVariableStatement(clauseStmts[0]!)) {
      const decl = clauseStmts[0]!.declarationList.declarations[0];
      if (decl && ts.isIdentifier(decl.name) && decl.initializer) {
        const init = unwrapParens(decl.initializer);
        if (
          ts.isPropertyAccessExpression(init) &&
          init.name.text === "value" &&
          (scrutText === "" || init.expression.getText() === scrutText)
        ) {
          binder = decl.name.text;
          startIdx = 1;
        }
      }
    }

    const innerAliases = new Map(ctx.payloadAliases);
    if (scrutText !== "") {
      innerAliases.set(`${scrutText}.value`, binder);
    }
    const body = extractStatements({ ...ctx, payloadAliases: innerAliases }, clauseStmts.slice(startIdx));
    cases.push([caseTag, binder, body]);
  }

  if (defaultBr !== undefined) {
    return { tag: "switchWithDefault", scrut: scrutExpr, cases, defaultBr };
  }
  return { tag: "switch", scrut: scrutExpr, cases };
}

function extractStatements(ctx: ExtractCtx, stmts: readonly ts.Statement[]): Record<string, unknown> {
  if (stmts.length === 0) return { tag: "unitLit" };
  const [head, ...rest] = stmts;
  if (!head) return { tag: "unitLit" };

  if (ts.isBlock(head)) {
    return extractStatements(ctx, [...head.statements, ...rest]);
  }
  if (ts.isReturnStatement(head)) {
    return head.expression ? extractExpr(ctx, head.expression) : { tag: "unitLit" };
  }
  if (ts.isThrowStatement(head)) {
    const expr = head.expression;
    let msg = "throw";
    if (ts.isNewExpression(expr) && expr.arguments?.[0] && ts.isStringLiteral(expr.arguments[0])) {
      msg = expr.arguments[0].text;
    } else if (ts.isStringLiteral(expr)) {
      msg = expr.text;
    } else if (expr) {
      msg = expr.getText();
    }
    return { tag: "throwExpr", msg };
  }
  if (ts.isWhileStatement(head)) {
    const bodyStmts = ts.isBlock(head.statement) ? head.statement.statements : [head.statement];
    return {
      tag: "whileLoop",
      cond: extractExpr(ctx, head.expression),
      body: extractStatements(ctx, bodyStmts),
    };
  }
  if (ts.isIfStatement(head)) {
    const thenExpr = extractStatements(ctx, [head.thenStatement]);
    const elseExpr = head.elseStatement
      ? extractStatements(ctx, [head.elseStatement])
      : extractStatements(ctx, rest);
    const nilCheck = detectNilCheck(ctx, head.expression);
    if (nilCheck) {
      return {
        tag: "matchOpt",
        scrut: { tag: "var", name: nilCheck.varName },
        someVar: nilCheck.varName,
        someBr: nilCheck.trueMeansSome ? thenExpr : elseExpr,
        noneBr: nilCheck.trueMeansSome ? elseExpr : thenExpr,
      };
    }
    return { tag: "ifElse", cond: extractExpr(ctx, head.expression), thenBr: thenExpr, elseBr: elseExpr };
  }
  if (ts.isSwitchStatement(head)) {
    return extractSwitchStmt(ctx, head);
  }
  if (ts.isVariableStatement(head)) {
    const isLet = (head.declarationList.flags & ts.NodeFlags.Let) !== 0;
    const decl = head.declarationList.declarations[0];
    if (!decl || !ts.isIdentifier(decl.name) || !decl.initializer) {
      throw new Error(`Unsupported variable declaration: ${head.getText().slice(0, 60)}`);
    }
    const name = decl.name.text;
    const rawRhs = extractExpr(ctx, decl.initializer);
    if (isLet) {
      return { tag: "mutateHeap", key: name, val: rawRhs };
    }
    const ty = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(decl), decl.type);
    const rhs = maybeWrapOption(ty, rawRhs, ctx.checker.getTypeAtLocation(decl.initializer));
    const body = extractStatements(ctx, rest);
    return { tag: "letConst", name, ty, rhs, body };
  }
  if (ts.isExpressionStatement(head)) {
    return extractExpr(ctx, head.expression);
  }

  throw new Error(`Unsupported statement (${ts.SyntaxKind[head.kind]}): ${head.getText().slice(0, 60)}`);
}

function hasExportModifier(node: ts.HasModifiers): boolean {
  const mods = ts.getModifiers(node);
  return mods?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false;
}

function getSourceSpan(sf: ts.SourceFile, node: ts.Node): SoundSourceSpan {
  const pos = sf.getLineAndCharacterOfPosition(node.getStart(sf));
  return { file: sf.fileName, line: pos.line + 1, col: pos.character + 1 };
}

function isTopLevelArrowFnDecl(stmt: ts.VariableStatement): ts.VariableDeclaration | undefined {
  if (stmt.declarationList.declarations.length !== 1) return undefined;
  const decl = stmt.declarationList.declarations[0]!;
  if (!ts.isIdentifier(decl.name) || !decl.initializer) return undefined;
  const init = unwrapParens(decl.initializer);
  if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) {
    return decl;
  }
  return undefined;
}

function collectFileTopLevelFuncNames(sf: ts.SourceFile, out: Set<string>): void {
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
      out.add(stmt.name.text);
    } else if (ts.isVariableStatement(stmt)) {
      const decl = isTopLevelArrowFnDecl(stmt);
      if (decl && ts.isIdentifier(decl.name)) {
        out.add(decl.name.text);
      }
    }
  }
}

function extractDeclInto(
  ctx: ExtractCtx,
  sf: ts.SourceFile,
  stmt: ts.Statement,
  schemasOut: SoundSchemaDecl[],
  ffisOut: SoundFfiDecl[],
  funcsOut: SoundFuncDecl[],
): { kind: "extracted" | "type_or_import" | "const_val" } {
  if (
    ts.isImportDeclaration(stmt) ||
    ts.isTypeAliasDeclaration(stmt) ||
    ts.isInterfaceDeclaration(stmt) ||
    ts.isEmptyStatement(stmt) ||
    ts.isExportDeclaration(stmt)
  ) {
    return { kind: "type_or_import" };
  }

  if (ts.isClassDeclaration(stmt)) {
    throw new Error("Unsupported `class` declaration (OOP stateful class outside functional Core/Shell)");
  }

  if (ts.isVariableStatement(stmt)) {
    const arrowDecl = isTopLevelArrowFnDecl(stmt);
    if (arrowDecl && ts.isIdentifier(arrowDecl.name)) {
      const fnName = arrowDecl.name.text;
      const fnNode = unwrapParens(arrowDecl.initializer!) as ts.ArrowFunction | ts.FunctionExpression;
      if (fnNode.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) {
        throw new Error(`Unsupported async function '${fnName}'`);
      }
      const params: [string, SoundTy][] = fnNode.parameters.map((p) => {
        const pName = ts.isIdentifier(p.name) ? p.name.text : p.name.getText();
        const pTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(p), p.type);
        return [pName, pTy];
      });
      const sig = ctx.checker.getSignatureFromDeclaration(fnNode);
      const retTsTy = sig ? ctx.checker.getReturnTypeOfSignature(sig) : undefined;
      const retTy = fnNode.type
        ? tsTypeToSoundTy(ctx, retTsTy ?? ctx.checker.getTypeFromTypeNode(fnNode.type), fnNode.type)
        : tsTypeToSoundTy(ctx, retTsTy!);
      const body = ts.isBlock(fnNode.body)
        ? extractStatements(ctx, fnNode.body.statements)
        : extractExpr(ctx, fnNode.body);
      funcsOut.push({
        name: fnName,
        params,
        retTy,
        body,
        exported: hasExportModifier(stmt),
        layer: getLayerFromJsDoc(stmt) === "shell" ? "shell" : getLayerFromJsDoc(fnNode),
        span: getSourceSpan(sf, stmt),
      });
      return { kind: "extracted" };
    }

    let handled = false;
    for (const decl of stmt.declarationList.declarations) {
      if (!ts.isIdentifier(decl.name) || !decl.initializer) continue;
      const init = unwrapParens(decl.initializer);
      if (!ts.isCallExpression(init) || !ts.isIdentifier(init.expression)) continue;
      const calleeName = init.expression.text;

      if (calleeName === "defineSchema" && init.arguments.length === 2) {
        const schemaNameArg = unwrapParens(init.arguments[0]!);
        if (!ts.isStringLiteral(schemaNameArg)) continue;
        const schemaName = schemaNameArg.text;
        ctx.schemaVarToName.set(decl.name.text, schemaName);
        const { params, bodyExpr, bodyBlock, fnNode } = getLambdaParamAndBody(init.arguments[1]!);
        const pDecl = fnNode.parameters[0]!;
        const baseTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(pDecl), pDecl.type);
        const pred = bodyExpr
          ? extractExpr(ctx, bodyExpr)
          : extractStatements(ctx, bodyBlock!.statements);
        schemasOut.push({
          name: schemaName,
          baseTy,
          param: params[0] ?? "x",
          pred,
          span: getSourceSpan(sf, decl),
        });
        handled = true;
      } else if (calleeName === "defineFfi" && init.arguments.length === 2) {
        const ffiNameArg = unwrapParens(init.arguments[0]!);
        if (!ts.isStringLiteral(ffiNameArg)) continue;
        const ffiName = ffiNameArg.text;
        ctx.ffiVarToName.set(decl.name.text, ffiName);
        const { fnNode } = getLambdaParamAndBody(init.arguments[1]!);
        const ffiParams: [string, SoundTy][] = fnNode.parameters.map((p) => {
          const pName = ts.isIdentifier(p.name) ? p.name.text : p.name.getText();
          const pTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(p), p.type);
          return [pName, pTy];
        });
        const sig = ctx.checker.getSignatureFromDeclaration(fnNode);
        const retType = sig ? ctx.checker.getReturnTypeOfSignature(sig) : ctx.checker.getTypeAtLocation(fnNode);
        const soundRet = tsTypeToSoundTy(ctx, retType, fnNode.type);
        if (soundRet.tag !== "effect") {
          throw new Error(`defineFfi '${ffiName}' callback must return Effect<ok, err>`);
        }
        ffisOut.push({
          name: ffiName,
          params: ffiParams,
          okTy: soundRet.ok,
          errTy: soundRet.err,
          span: getSourceSpan(sf, decl),
        });
        handled = true;
      }
    }
    return { kind: handled ? "extracted" : "const_val" };
  }

  if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
    const fnName = stmt.name.text;
    if (stmt.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) {
      throw new Error(`Unsupported async function '${fnName}'`);
    }
    const params: [string, SoundTy][] = stmt.parameters.map((p) => {
      const pName = ts.isIdentifier(p.name) ? p.name.text : p.name.getText();
      const pTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(p), p.type);
      return [pName, pTy];
    });
    const sig = ctx.checker.getSignatureFromDeclaration(stmt);
    const retTsTy = sig ? ctx.checker.getReturnTypeOfSignature(sig) : undefined;
    const retTy = stmt.type
      ? tsTypeToSoundTy(ctx, retTsTy ?? ctx.checker.getTypeFromTypeNode(stmt.type), stmt.type)
      : tsTypeToSoundTy(ctx, retTsTy!);
    const body = extractStatements(ctx, stmt.body.statements);
    funcsOut.push({
      name: fnName,
      params,
      retTy,
      body,
      exported: hasExportModifier(stmt),
      layer: getLayerFromJsDoc(stmt),
      span: getSourceSpan(sf, stmt),
    });
    return { kind: "extracted" };
  }

  throw new Error(`Unsupported top-level declaration (${ts.SyntaxKind[stmt.kind]})`);
}

function extractSourceFile(checker: ts.TypeChecker, sf: ts.SourceFile): SoundProgram {
  const topLevelFuncs = new Set<string>();
  collectFileTopLevelFuncNames(sf, topLevelFuncs);

  const ctx: ExtractCtx = {
    checker,
    schemaVarToName: new Map(),
    ffiVarToName: new Map(),
    payloadAliases: new Map(),
    topLevelFuncs,
  };

  const schemas: SoundSchemaDecl[] = [];
  const ffis: SoundFfiDecl[] = [];
  const funcs: SoundFuncDecl[] = [];

  for (const stmt of sf.statements) {
    extractDeclInto(ctx, sf, stmt, schemas, ffis, funcs);
  }

  return {
    schemas: schemas.reverse(),
    ffis,
    funcs: funcs.reverse(),
  };
}

function loadCompilerOptions(tsconfigPath?: string): ts.CompilerOptions {
  let compilerOptions: ts.CompilerOptions = {
    target: ts.ScriptTarget.ES2023,
    module: ts.ModuleKind.NodeNext,
    moduleResolution: ts.ModuleResolutionKind.NodeNext,
    strict: true,
    noEmit: true,
    allowImportingTsExtensions: true,
    verbatimModuleSyntax: true,
    skipLibCheck: true,
  };
  if (tsconfigPath && fs.existsSync(tsconfigPath)) {
    const raw = ts.readConfigFile(tsconfigPath, ts.sys.readFile);
    if (!raw.error) {
      const parsed = ts.parseJsonConfigFileContent(raw.config, ts.sys, path.dirname(tsconfigPath));
      compilerOptions = parsed.options;
    }
  }
  return compilerOptions;
}

function resolveLocalTsImport(fromFile: string, specifier: string): string | undefined {
  if (!specifier.startsWith(".")) return undefined;
  const baseDir = path.dirname(fromFile);
  const candidates = [
    path.resolve(baseDir, specifier),
    path.resolve(baseDir, `${specifier}.ts`),
    path.resolve(baseDir, `${specifier}.tsx`),
    path.resolve(baseDir, specifier, "index.ts"),
  ];
  for (const c of candidates) {
    if (fs.existsSync(c) && fs.statSync(c).isFile() && !c.endsWith(".d.ts")) {
      return c;
    }
  }
  return undefined;
}

function collectTopologicalLocalImports(entryFilePath: string): string[] {
  const visiting = new Set<string>();
  const visited = new Set<string>();
  const order: string[] = [];

  function dfs(filePath: string): void {
    const abs = path.resolve(filePath);
    if (visited.has(abs)) return;
    if (visiting.has(abs)) {
      throw new Error(`Cyclic relative TS import detected involving: ${abs}`);
    }
    visiting.add(abs);
    const src = fs.readFileSync(abs, "utf8");
    const sf = ts.createSourceFile(abs, src, ts.ScriptTarget.ES2023, true);
    for (const stmt of sf.statements) {
      if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier)) {
        const spec = stmt.moduleSpecifier.text;
        const resolved = resolveLocalTsImport(abs, spec);
        if (resolved && path.basename(resolved) !== "runtime.ts") {
          dfs(resolved);
        }
      }
    }
    visiting.delete(abs);
    visited.add(abs);
    order.push(abs);
  }

  dfs(entryFilePath);
  return order;
}

export function extractBundledProgram(
  entryFilePath: string,
  tsconfigPath?: string,
): { program: SoundProgram; bundledFiles: string[] } {
  const bundledFiles = collectTopologicalLocalImports(entryFilePath);
  const program = ts.createProgram(bundledFiles, loadCompilerOptions(tsconfigPath));
  const checker = program.getTypeChecker();

  const topLevelFuncs = new Set<string>();
  for (const abs of bundledFiles) {
    const sf = program.getSourceFile(abs);
    if (!sf) throw new Error(`TypeScript failed to load source file: ${abs}`);
    const preEmit = ts.getPreEmitDiagnostics(program, sf);
    if (preEmit.length > 0) {
      const formatted = ts.formatDiagnosticsWithColorAndContext(preEmit, {
        getCurrentDirectory: () => process.cwd(),
        getCanonicalFileName: (f) => f,
        getNewLine: () => "\n",
      });
      throw new Error(`TypeScript diagnostics in ${abs}:\n${formatted}`);
    }
    collectFileTopLevelFuncNames(sf, topLevelFuncs);
  }

  const ctx: ExtractCtx = {
    checker,
    schemaVarToName: new Map(),
    ffiVarToName: new Map(),
    payloadAliases: new Map(),
    topLevelFuncs,
  };

  const schemas: SoundSchemaDecl[] = [];
  const ffis: SoundFfiDecl[] = [];
  const funcs: SoundFuncDecl[] = [];

  for (const abs of bundledFiles) {
    const sf = program.getSourceFile(abs)!;
    for (const stmt of sf.statements) {
      extractDeclInto(ctx, sf, stmt, schemas, ffis, funcs);
    }
  }

  return {
    program: {
      schemas: schemas.reverse(),
      ffis,
      funcs: funcs.reverse(),
    },
    bundledFiles,
  };
}

export function findNearestTsconfig(startDir: string): string | undefined {
  let cur = path.resolve(startDir);
  while (true) {
    const candidate = path.join(cur, "tsconfig.json");
    if (fs.existsSync(candidate) && fs.statSync(candidate).isFile()) {
      return candidate;
    }
    const parent = path.dirname(cur);
    if (parent === cur) return undefined;
    cur = parent;
  }
}

export function createScanTsProgram(filePaths: string[], startDir: string): {
  program: ts.Program;
  checker: ts.TypeChecker;
} {
  const absPaths = filePaths.map((p) => path.resolve(p));
  const nearestTsconfig = findNearestTsconfig(startDir);
  const opts = loadCompilerOptions(nearestTsconfig);
  opts.noEmit = true;
  opts.skipLibCheck = true;
  const program = ts.createProgram(absPaths, opts);
  return { program, checker: program.getTypeChecker() };
}

function collectTopologicalLocalImportsSafe(entryFilePath: string): {
  files: string[];
  cycleError?: string;
} {
  const visiting = new Set<string>();
  const visited = new Set<string>();
  const order: string[] = [];

  function dfs(filePath: string): void {
    const abs = path.resolve(filePath);
    if (visited.has(abs)) return;
    if (visiting.has(abs)) {
      throw new Error(`Cyclic relative TS import detected involving: ${path.basename(abs)}`);
    }
    visiting.add(abs);
    if (fs.existsSync(abs)) {
      const src = fs.readFileSync(abs, "utf8");
      const sf = ts.createSourceFile(abs, src, ts.ScriptTarget.ES2023, true);
      for (const stmt of sf.statements) {
        if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier)) {
          const resolved = resolveLocalTsImport(abs, stmt.moduleSpecifier.text);
          if (resolved && path.basename(resolved) !== "runtime.ts") {
            dfs(resolved);
          }
        }
      }
    }
    visiting.delete(abs);
    visited.add(abs);
    order.push(abs);
  }

  try {
    dfs(entryFilePath);
    return { files: order };
  } catch (err) {
    return {
      files: [path.resolve(entryFilePath)],
      cycleError: err instanceof Error ? err.message : String(err),
    };
  }
}

/**
 * Resilient per-declaration extractor for arbitrary external TypeScript projects (strictly read-only).
 * Safely bundles extractable local dependency modules so cross-file references verify accurately,
 * while attributing unsupported constructs strictly to the inspected target file.
 */
export function extractFileForScan(
  filePath: string,
  program: ts.Program,
  checker: ts.TypeChecker,
): ScanFileResult {
  const abs = path.resolve(filePath);
  const { files: topoFiles, cycleError } = collectTopologicalLocalImportsSafe(abs);
  const sfTarget = program.getSourceFile(abs);
  if (!sfTarget) {
    return {
      file: abs,
      program: { schemas: [], ffis: [], funcs: [] },
      unsupported: [{
        declKind: "stmt",
        name: path.basename(abs),
        span: { file: abs, line: 1, col: 1 },
        reason: "TypeScript compiler could not load source file",
      }],
      skippedTypeDecls: 0,
      skippedConstDecls: 0,
    };
  }

  const topLevelFuncs = new Set<string>();
  for (const dep of topoFiles) {
    const sf = program.getSourceFile(dep);
    if (sf) collectFileTopLevelFuncNames(sf, topLevelFuncs);
  }

  const ctx: ExtractCtx = {
    checker,
    schemaVarToName: new Map(),
    ffiVarToName: new Map(),
    payloadAliases: new Map(),
    topLevelFuncs,
  };

  const schemas: SoundSchemaDecl[] = [];
  const ffis: SoundFfiDecl[] = [];
  const funcs: SoundFuncDecl[] = [];
  const unsupported: UnsupportedDecl[] = [];
  let skippedTypeDecls = 0;
  let skippedConstDecls = 0;

  if (cycleError) {
    unsupported.push({
      declKind: "stmt",
      name: path.basename(abs),
      span: { file: abs, line: 1, col: 1 },
      reason: cycleError,
    });
  }

  for (const dep of topoFiles) {
    const isTarget = dep === abs;
    const sf = program.getSourceFile(dep);
    if (!sf) continue;
    for (const stmt of sf.statements) {
      try {
        const res = extractDeclInto(ctx, sf, stmt, schemas, ffis, funcs);
        if (isTarget) {
          if (res.kind === "type_or_import") skippedTypeDecls++;
          else if (res.kind === "const_val") skippedConstDecls++;
        }
      } catch (err) {
        if (isTarget) {
          let declKind: UnsupportedDecl["declKind"] = "stmt";
          let name = path.basename(abs);
          if (ts.isClassDeclaration(stmt)) {
            declKind = "class";
            name = stmt.name?.text ?? "<anonymous class>";
          } else if (ts.isFunctionDeclaration(stmt)) {
            declKind = "func";
            name = stmt.name?.text ?? "<anonymous function>";
          } else if (ts.isVariableStatement(stmt)) {
            const d = stmt.declarationList.declarations[0];
            declKind = "func";
            name = d && ts.isIdentifier(d.name) ? d.name.text : "<variable>";
          }
          unsupported.push({
            declKind,
            name,
            span: getSourceSpan(sf, stmt),
            reason: err instanceof Error ? err.message : String(err),
          });
        }
      }
    }
  }

  return {
    file: abs,
    program: {
      schemas: schemas.reverse(),
      ffis,
      funcs: funcs.reverse(),
    },
    unsupported,
    skippedTypeDecls,
    skippedConstDecls,
  };
}

export function extractPrograms(filePaths: string[], tsconfigPath?: string): Map<string, SoundProgram> {
  const absPaths = filePaths.map((p) => path.resolve(p));
  const program = ts.createProgram(absPaths, loadCompilerOptions(tsconfigPath));
  const checker = program.getTypeChecker();
  const out = new Map<string, SoundProgram>();
  for (const abs of absPaths) {
    const sf = program.getSourceFile(abs);
    if (!sf) throw new Error(`TypeScript failed to load source file: ${abs}`);
    const preEmit = ts.getPreEmitDiagnostics(program, sf);
    if (preEmit.length > 0) {
      const formatted = ts.formatDiagnosticsWithColorAndContext(preEmit, {
        getCurrentDirectory: () => process.cwd(),
        getCanonicalFileName: (f) => f,
        getNewLine: () => "\n",
      });
      throw new Error(`TypeScript diagnostics in ${abs}:\n${formatted}`);
    }
    out.set(abs, extractSourceFile(checker, sf));
  }
  return out;
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const targets = process.argv.slice(2);
  if (targets.length === 0) {
    console.error("Usage: node src/extract.ts <file.ts> [--bundle]");
    process.exit(1);
  }
  const tsconfig = path.resolve(path.dirname(new URL(import.meta.url).pathname), "../tsconfig.json");
  if (targets.includes("--bundle")) {
    const entry = targets.find((t) => !t.startsWith("--"))!;
    const bundled = extractBundledProgram(entry, tsconfig);
    console.log(JSON.stringify(bundled, null, 2));
  } else {
    const map = extractPrograms(targets, tsconfig);
    const first = map.get(path.resolve(targets[0]!));
    console.log(JSON.stringify(first, null, 2));
  }
}
