// TypeScript Compiler API AST & Type Extractor -> SoundTs JSON Program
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

interface ExtractCtx {
  checker: ts.TypeChecker;
  schemaVarToName: Map<string, string>;
  ffiVarToName: Map<string, string>;
  payloadAliases: Map<string, string>;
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

function typeNodeToSoundTy(ctx: ExtractCtx, tn: ts.TypeNode | undefined): SoundTy | undefined {
  if (!tn) return undefined;
  if (ts.isParenthesizedTypeNode(tn)) {
    return typeNodeToSoundTy(ctx, tn.type);
  }
  switch (tn.kind) {
    case ts.SyntaxKind.NumberKeyword:
      return { tag: "int" };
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
  if (ts.isTypeLiteralNode(tn)) {
    const fields: [string, SoundTy][] = [];
    for (const member of tn.members) {
      if (ts.isPropertySignature(member) && member.type) {
        const key = getPropertyNameText(member.name);
        const fty = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(member.type), member.type);
        fields.push([key, fty]);
      }
    }
    return { tag: "record", fields };
  }
  if (ts.isTypeReferenceNode(tn)) {
    const name = ts.isIdentifier(tn.typeName) ? tn.typeName.text : tn.typeName.getText();
    const args = tn.typeArguments ?? [];
    if ((name === "Array" || name === "ReadonlyArray") && args.length === 1) {
      const elem = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[0]), args[0]);
      return { tag: "list", elem };
    }
    if (name === "Result" && args.length === 2) {
      const okTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[0]), args[0]);
      const errTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[1]), args[1]);
      return { tag: "result", ok: okTy, err: errTy };
    }
    if (name === "Effect" && args.length === 2) {
      const okTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[0]), args[0]);
      const errTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeFromTypeNode(args[1]), args[1]);
      return { tag: "effect", ok: okTy, err: errTy };
    }
    if (name === "Brand" && args.length >= 1) {
      const arg0 = args[0];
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

  // Named alias checks first (Brand, Result, Effect)
  if (t.aliasSymbol) {
    const aliasName = t.aliasSymbol.name;
    const tArgs = t.aliasTypeArguments ?? [];
    if (aliasName === "Brand" && tArgs.length >= 1 && tArgs[0]!.isStringLiteral()) {
      return { tag: "brand", name: tArgs[0]!.value };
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
  if (t.flags & (ts.TypeFlags.Number | ts.TypeFlags.NumberLike)) return { tag: "int" };
  if (t.flags & (ts.TypeFlags.String | ts.TypeFlags.StringLike)) return { tag: "str" };
  if (t.flags & (ts.TypeFlags.Boolean | ts.TypeFlags.BooleanLike)) return { tag: "bool" };
  if (t.flags & (ts.TypeFlags.Void | ts.TypeFlags.Undefined | ts.TypeFlags.Unknown | ts.TypeFlags.Any | ts.TypeFlags.Never)) {
    return { tag: "unit" };
  }

  // Intersection (e.g., expanded Brand<Name, Base>)
  if (t.isIntersection()) {
    for (const part of t.types) {
      for (const prop of part.getProperties()) {
        const pt = ctx.checker.getTypeOfSymbolAtLocation(
          prop,
          prop.valueDeclaration ?? prop.declarations![0]!,
        );
        const nonUndef = ctx.checker.getNonNullableType(pt);
        if (nonUndef.isStringLiteral()) {
          return { tag: "brand", name: nonUndef.value };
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

  // Union: Result<T, E> or tagged ADT `{ tag: K; value: V }`
  if (t.isUnion()) {
    // Result expansion check: two members with tags "ok" ("value") and "err" ("error")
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

  // Plain Object / Record
  if (t.flags & ts.TypeFlags.Object) {
    const fields: [string, SoundTy][] = [];
    for (const prop of t.getProperties()) {
      const pt = getPropertyType(ctx, t, prop.name);
      if (pt) {
        fields.push([prop.name, tsTypeToSoundTy(ctx, pt)]);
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

function extractExpr(ctx: ExtractCtx, rawNode: ts.Expression): Record<string, unknown> {
  const node = unwrapParens(rawNode);

  if (ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) {
    const asTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node), node.type);
    return { tag: "unsafeCast", target: extractExpr(ctx, node.expression), asTy };
  }

  if (ts.isNumericLiteral(node)) {
    return { tag: "intLit", val: Number(node.text) };
  }
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) {
    return { tag: "strLit", val: node.text };
  }
  if (node.kind === ts.SyntaxKind.TrueKeyword) {
    return { tag: "boolLit", val: true };
  }
  if (node.kind === ts.SyntaxKind.FalseKeyword) {
    return { tag: "boolLit", val: false };
  }
  if (ts.isIdentifier(node)) {
    if (node.text === "undefined") return { tag: "unitLit" };
    return { tag: "var", name: node.text };
  }

  if (ts.isPrefixUnaryExpression(node)) {
    if (node.operator === ts.SyntaxKind.MinusToken) {
      const inner = unwrapParens(node.operand);
      if (ts.isNumericLiteral(inner)) {
        return { tag: "intLit", val: -Number(inner.text) };
      }
      return { tag: "unOp", op: "negInt", arg: extractExpr(ctx, inner) };
    }
    if (node.operator === ts.SyntaxKind.ExclamationToken) {
      return { tag: "unOp", op: "notBool", arg: extractExpr(ctx, node.operand) };
    }
  }

  if (ts.isBinaryExpression(node)) {
    if (node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      return { tag: "mutateHeap", key: node.left.getText(), val: extractExpr(ctx, node.right) };
    }
    const lhs = extractExpr(ctx, node.left);
    const rhs = extractExpr(ctx, node.right);
    const lTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node.left));
    switch (node.operatorToken.kind) {
      case ts.SyntaxKind.PlusToken:
        return { tag: "binOp", op: lTy.tag === "str" ? "strConcat" : "add", lhs, rhs };
      case ts.SyntaxKind.MinusToken:
        return { tag: "binOp", op: "sub", lhs, rhs };
      case ts.SyntaxKind.AsteriskToken:
        return { tag: "binOp", op: "mul", lhs, rhs };
      case ts.SyntaxKind.LessThanToken:
        return { tag: "binOp", op: "ltInt", lhs, rhs };
      case ts.SyntaxKind.GreaterThanToken:
        return { tag: "binOp", op: "ltInt", lhs: rhs, rhs: lhs };
      case ts.SyntaxKind.EqualsEqualsEqualsToken:
      case ts.SyntaxKind.EqualsEqualsToken: {
        const eqOp = lTy.tag === "str" ? "eqStr" : lTy.tag === "bool" ? "eqBool" : "eqInt";
        return { tag: "binOp", op: eqOp, lhs, rhs };
      }
      case ts.SyntaxKind.ExclamationEqualsEqualsToken:
      case ts.SyntaxKind.ExclamationEqualsToken: {
        const eqOp = lTy.tag === "str" ? "eqStr" : lTy.tag === "bool" ? "eqBool" : "eqInt";
        return { tag: "unOp", op: "notBool", arg: { tag: "binOp", op: eqOp, lhs, rhs } };
      }
      case ts.SyntaxKind.AmpersandAmpersandToken:
        return { tag: "binOp", op: "andBool", lhs, rhs };
      case ts.SyntaxKind.BarBarToken:
        return { tag: "binOp", op: "orBool", lhs, rhs };
    }
  }

  if (ts.isConditionalExpression(node)) {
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
    const elemTy: SoundTy = soundTy.tag === "list" ? soundTy.elem : { tag: "int" };
    return {
      tag: "listLit",
      elemTy,
      elems: node.elements.map((el) => extractExpr(ctx, el)),
    };
  }

  if (ts.isObjectLiteralExpression(node)) {
    const objTy = ctx.checker.getContextualType(node) ?? ctx.checker.getTypeAtLocation(node);
    const soundTy = tsTypeToSoundTy(ctx, objTy);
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
    const fields: [string, Record<string, unknown>][] = [];
    for (const prop of node.properties) {
      if (ts.isPropertyAssignment(prop)) {
        fields.push([getPropertyNameText(prop.name), extractExpr(ctx, prop.initializer)]);
      } else if (ts.isShorthandPropertyAssignment(prop)) {
        fields.push([prop.name.text, { tag: "var", name: prop.name.text }]);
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

    if (ts.isIdentifier(callee)) {
      const fn = callee.text;
      const args = node.arguments;
      if (fn === "safeDiv" && args.length === 2) {
        return { tag: "binOp", op: "safeDiv", lhs: extractExpr(ctx, args[0]!), rhs: extractExpr(ctx, args[1]!) };
      }
      if (fn === "ok" && args.length === 1) {
        const resTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node));
        const errTy: SoundTy = resTy.tag === "result" ? resTy.err : { tag: "str" };
        return { tag: "ok", val: extractExpr(ctx, args[0]!), errTy };
      }
      if (fn === "err" && args.length === 1) {
        const resTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(node));
        const okTy: SoundTy = resTy.tag === "result" ? resTy.ok : { tag: "int" };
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
        const okTy: SoundTy = effTy.tag === "effect" ? effTy.ok : { tag: "int" };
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

      return {
        tag: "callFunc",
        fnName: fn,
        args: args.map((a) => extractExpr(ctx, a)),
      };
    }
  }

  throw new Error(`Unsupported TS expression (${ts.SyntaxKind[node.kind]}): ${node.getText()}`);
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

    // Detect `const x = <scrut>.value;` leading destructuring statement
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
    return { tag: "ifElse", cond: extractExpr(ctx, head.expression), thenBr: thenExpr, elseBr: elseExpr };
  }
  if (ts.isSwitchStatement(head)) {
    return extractSwitchStmt(ctx, head);
  }
  if (ts.isVariableStatement(head)) {
    const isLet = (head.declarationList.flags & ts.NodeFlags.Let) !== 0;
    const decl = head.declarationList.declarations[0];
    if (!decl || !ts.isIdentifier(decl.name) || !decl.initializer) {
      throw new Error(`Unsupported variable declaration: ${head.getText()}`);
    }
    const name = decl.name.text;
    const rhs = extractExpr(ctx, decl.initializer);
    if (isLet) {
      return { tag: "mutateHeap", key: name, val: rhs };
    }
    const ty = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(decl), decl.type);
    const body = extractStatements(ctx, rest);
    return { tag: "letConst", name, ty, rhs, body };
  }
  if (ts.isExpressionStatement(head)) {
    if (rest.length === 0) return extractExpr(ctx, head.expression);
    return extractExpr(ctx, head.expression);
  }

  throw new Error(`Unsupported statement (${ts.SyntaxKind[head.kind]}): ${head.getText()}`);
}

function hasExportModifier(node: ts.HasModifiers): boolean {
  const mods = ts.getModifiers(node);
  return mods?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false;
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

function getSourceSpan(sf: ts.SourceFile, node: ts.Node): SoundSourceSpan {
  const pos = sf.getLineAndCharacterOfPosition(node.getStart(sf));
  return { file: sf.fileName, line: pos.line + 1, col: pos.character + 1 };
}

function extractSourceFile(checker: ts.TypeChecker, sf: ts.SourceFile): SoundProgram {
  const ctx: ExtractCtx = {
    checker,
    schemaVarToName: new Map(),
    ffiVarToName: new Map(),
    payloadAliases: new Map(),
  };

  const schemas: SoundSchemaDecl[] = [];
  const ffis: SoundFfiDecl[] = [];
  const funcs: SoundFuncDecl[] = [];

  for (const stmt of sf.statements) {
    if (ts.isVariableStatement(stmt)) {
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
          schemas.push({
            name: schemaName,
            baseTy,
            param: params[0] ?? "x",
            pred,
            span: getSourceSpan(sf, decl),
          });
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
          const sig = checker.getSignatureFromDeclaration(fnNode);
          const retType = sig ? checker.getReturnTypeOfSignature(sig) : checker.getTypeAtLocation(fnNode);
          const soundRet = tsTypeToSoundTy(ctx, retType, fnNode.type);
          if (soundRet.tag !== "effect") {
            throw new Error(`defineFfi '${ffiName}' callback must return Effect<ok, err>`);
          }
          ffis.push({
            name: ffiName,
            params: ffiParams,
            okTy: soundRet.ok,
            errTy: soundRet.err,
            span: getSourceSpan(sf, decl),
          });
        }
      }
      continue;
    }

    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
      const fnName = stmt.name.text;
      const params: [string, SoundTy][] = stmt.parameters.map((p) => {
        const pName = ts.isIdentifier(p.name) ? p.name.text : p.name.getText();
        const pTy = tsTypeToSoundTy(ctx, ctx.checker.getTypeAtLocation(p), p.type);
        return [pName, pTy];
      });
      const sig = checker.getSignatureFromDeclaration(stmt);
      const retTsTy = sig ? checker.getReturnTypeOfSignature(sig) : undefined;
      const retTy = stmt.type
        ? tsTypeToSoundTy(ctx, retTsTy ?? checker.getTypeFromTypeNode(stmt.type), stmt.type)
        : tsTypeToSoundTy(ctx, retTsTy!);
      const body = extractStatements(ctx, stmt.body.statements);
      funcs.push({
        name: fnName,
        params,
        retTy,
        body,
        exported: hasExportModifier(stmt),
        layer: getLayerFromJsDoc(stmt),
        span: getSourceSpan(sf, stmt),
      });
    }
  }

  // Reverse top-to-bottom declaration order into Lean's caller-before-callee DAG stack order.
  return {
    schemas: schemas.reverse(),
    ffis,
    funcs: funcs.reverse(),
  };
}

export function extractPrograms(filePaths: string[], tsconfigPath?: string): Map<string, SoundProgram> {
  const absPaths = filePaths.map((p) => path.resolve(p));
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
  const program = ts.createProgram(absPaths, compilerOptions);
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
    console.error("Usage: node src/extract.ts <file.ts>");
    process.exit(1);
  }
  const tsconfig = path.resolve(path.dirname(new URL(import.meta.url).pathname), "../tsconfig.json");
  const map = extractPrograms(targets, tsconfig);
  const first = map.get(path.resolve(targets[0]!));
  console.log(JSON.stringify(first, null, 2));
}
