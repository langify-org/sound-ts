// Layer 2 (Untrusted) `*.sig.ts` emitter + Layer 0 `verifySigGate` verification gate.
// Matches `formal/SoundTs/LayeredArchitecture.lean` (`SigGateAccepts` + `adversarial_layer2_blocked_by_gate`):
// `emitSigFile` sits outside the TCB, while `verifySigGate` + `verifySigEquivalenceInMemory`
// enforce certified `[T]/[E]/[W]` disclosure, `__External_*` stamps, and bidirectional type equivalence.

import ts from "typescript";
import {
  resolveRuntimeSym,
  runtimeNormPath,
  safeRealPath,
  type DiagnosticIR,
  type ModuleAxiomsIR,
} from "./bridge.ts";

export interface ExportedTypeSigIR {
  readonly name: string;
  readonly typeParamDecl: string;
  readonly typeParamArgs: string;
}

export interface GeneratedSigIR {
  readonly sourceFilePath: string;
  readonly sigFilePath: string;
  readonly content: string;
  readonly isTargetFile: boolean;
  readonly exportedTypes: readonly ExportedTypeSigIR[];
}

const AUTO_IMPORT_RUNTIME_TYPES: readonly string[] = [
  "External",
  "SealedValue",
  "IntRangeValue",
  "IntRangeBrand",
  "SealedBrand",
  "OpaqueBrand",
  "Effect",
  "Decoder",
  "Result",
  "ExitCase",
];

const sanitizeComment = (s: string): string => s.replace(/[\r\n]/g, " ");
const fmtList = (xs: readonly string[], empty: string): string =>
  xs.length === 0 ? empty : xs.map(sanitizeComment).join(", ");

const isRawSpecifier = (spec: string): boolean =>
  spec.endsWith(".raw.ts") || spec.endsWith(".raw.js") || spec.endsWith(".raw.mjs");

const isExported = (node: ts.HasModifiers): boolean =>
  (ts.getModifiers(node) ?? []).some((m) => m.kind === ts.SyntaxKind.ExportKeyword);

const usesIdent = (haystack: string, ident: string): boolean =>
  new RegExp(`(?<![A-Za-z0-9_$])${ident}(?![A-Za-z0-9_$])`).test(haystack);

export function rewriteSoundSpecifier(spec: string): string {
  if (spec.endsWith(".sound.ts")) return `${spec.slice(0, -".sound.ts".length)}.sig.ts`;
  if (spec.endsWith(".sound.js")) return `${spec.slice(0, -".sound.js".length)}.sig.js`;
  if (spec.endsWith(".sound.mjs")) return `${spec.slice(0, -".sound.mjs".length)}.sig.mjs`;
  return spec;
}

export function formatSigHeader(ax: ModuleAxiomsIR): readonly string[] {
  return [
    "// Auto-generated SoundTS Signature — DO NOT EDIT MANUALLY",
    `// [T] ${fmtList(ax.testingAxioms, "none (trySeal / types only)")}`,
    `// [E] ${fmtList(ax.externalAxioms, "none")}`,
    `// [W] ${fmtList(ax.mutantWaivers, "none")}`,
  ];
}

export function extractExportedTypes(sf: ts.SourceFile): ExportedTypeSigIR[] {
  const out: ExportedTypeSigIR[] = [];
  for (const st of sf.statements) {
    if (!ts.isTypeAliasDeclaration(st) || !isExported(st)) continue;
    const tps = st.typeParameters;
    out.push({
      name: st.name.text,
      typeParamDecl: tps?.length ? `<${tps.map((tp) => tp.getText(sf)).join(", ")}>` : "",
      typeParamArgs: tps?.length ? `<${tps.map((tp) => tp.name.text).join(", ")}>` : "",
    });
  }
  return out;
}

/** Layer 2 (Untrusted): generate `*.sig.ts` directly from TS AST + `ts.TypeChecker` + Lean axioms. */
export function emitSigFile(
  sf: ts.SourceFile,
  checker: ts.TypeChecker,
  ax: ModuleAxiomsIR,
): GeneratedSigIR {
  const sigFilePath = ax.filePath.endsWith(".sound.ts")
    ? `${ax.filePath.slice(0, -".sound.ts".length)}.sig.ts`
    : `${ax.filePath}.sig.ts`;
  const extStampMap = new Map(ax.externalStamps.map((s) => [s.localName, s.externalName]));
  const boundNames = new Set<string>();
  const importLines: string[] = [];
  const bodyLines: string[] = [];
  const exportedTypes = extractExportedTypes(sf);

  for (const st of sf.statements) {
    if (ts.isImportDeclaration(st) && ts.isStringLiteral(st.moduleSpecifier) && st.importClause) {
      const spec = st.moduleSpecifier.text;
      if (isRawSpecifier(spec)) continue;
      const clause = st.importClause;
      if (clause.name) boundNames.add(clause.name.text);
      if (clause.namedBindings) {
        if (ts.isNamespaceImport(clause.namedBindings)) {
          boundNames.add(clause.namedBindings.name.text);
        } else {
          for (const el of clause.namedBindings.elements) boundNames.add(el.name.text);
        }
      }
      importLines.push(`import ${clause.getText(sf)} from ${JSON.stringify(rewriteSoundSpecifier(spec))};`);
      continue;
    }

    if (ts.isTypeAliasDeclaration(st)) {
      boundNames.add(st.name.text);
      if (isExported(st)) bodyLines.push(st.getText(sf));
      continue;
    }

    if (ts.isFunctionDeclaration(st) && st.name) {
      boundNames.add(st.name.text);
      if (isExported(st)) {
        const tps = st.typeParameters?.length
          ? `<${st.typeParameters.map((tp) => tp.getText(sf)).join(", ")}>`
          : "";
        const ps = st.parameters.map((p) => p.getText(sf)).join(", ");
        const rt = st.type ? `: ${st.type.getText(sf)}` : "";
        bodyLines.push(`export declare function ${st.name.text}${tps}(${ps})${rt};`);
      }
      continue;
    }

    if (ts.isVariableStatement(st)) {
      const exported = isExported(st);
      for (const decl of st.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name)) continue;
        const nm = decl.name.text;
        boundNames.add(nm);
        const extName = extStampMap.get(nm);
        const typeStr = decl.type
          ? decl.type.getText(sf)
          : checker.typeToString(checker.getTypeAtLocation(decl), decl, ts.TypeFormatFlags.NoTruncation);
        if (extName !== undefined) {
          bodyLines.push(`export type __External_${nm} = External<${JSON.stringify(extName)}, ${typeStr}>;`);
          if (exported) bodyLines.push(`export declare const ${nm}: ${typeStr};`);
        } else if (exported) {
          const init = decl.initializer;
          const initSym = init && ts.isCallExpression(init) ? resolveRuntimeSym(init.expression, checker) : "";
          if (initSym === "Sealed" || initSym === "IntRange" || initSym === "law") {
            bodyLines.push(st.getText(sf));
          } else {
            bodyLines.push(`export declare const ${nm}: ${typeStr};`);
          }
        }
      }
    }
  }

  const bodyText = bodyLines.join("\n");
  const neededTypes = AUTO_IMPORT_RUNTIME_TYPES.filter((t) => !boundNames.has(t) && usesIdent(bodyText, t));
  if (neededTypes.length > 0) {
    importLines.push(`import type { ${neededTypes.join(", ")} } from "sound-ts";`);
  }

  const content = `${[...formatSigHeader(ax), ...importLines, ...bodyLines].join("\n")}\n`;
  return {
    sourceFilePath: ax.filePath,
    sigFilePath,
    content,
    isTargetFile: ax.isTargetFile,
    exportedTypes,
  };
}

/** Layer 0 Gate: validates untrusted Layer 2 `*.sig.ts` output against Lean-certified `ModuleAxiomsIR`
    and the trusted source AST before `verifySigEquivalenceInMemory` proves bidirectional type equivalence. */
export function verifySigGate(
  sf: ts.SourceFile,
  sig: GeneratedSigIR,
  ax: ModuleAxiomsIR,
): DiagnosticIR[] {
  const diags: DiagnosticIR[] = [];
  const fail = (code: string, message: string): void => {
    diags.push({ filePath: sig.sigFilePath, code, message, span: { line: 1, col: 1 } });
  };

  // 1. Exact certified [T]/[E]/[W] header lines
  const expectedHeader = formatSigHeader(ax);
  const actualLines = sig.content.split("\n");
  for (let i = 0; i < expectedHeader.length; i += 1) {
    if (actualLines[i] !== expectedHeader[i]) {
      fail(
        "SOUNDTS_SIG_GATE_HEADER_MISMATCH",
        `Signature header line ${i + 1} drifted from Lean-certified axioms (expected \`${expectedHeader[i]}\`).`,
      );
      break;
    }
  }

  // 2. AST inspection of generated signature
  const sigSf = ts.createSourceFile(sig.sigFilePath, sig.content, ts.ScriptTarget.ES2024, true);
  let externalImportedFromRuntime = false;
  let externalShadowed = false;
  const stampDecls = new Map<string, ts.TypeAliasDeclaration>();
  const sigExportedTypeNames = new Set<string>();

  for (const st of sigSf.statements) {
    if (ts.isImportDeclaration(st) && ts.isStringLiteral(st.moduleSpecifier)) {
      const spec = st.moduleSpecifier.text;
      if (isRawSpecifier(spec)) {
        fail("SOUNDTS_SIG_GATE_RAW_IMPORT", `Signature leaks forbidden raw import \`${spec}\`.`);
      }
      const isRuntimeSpec = spec === "sound-ts" || safeRealPath(spec) === runtimeNormPath;
      const nb = st.importClause?.namedBindings;
      if (nb && ts.isNamedImports(nb)) {
        for (const el of nb.elements) {
          if (el.name.text === "External") {
            const origName = el.propertyName ? el.propertyName.text : el.name.text;
            if (isRuntimeSpec && origName === "External") externalImportedFromRuntime = true;
            else externalShadowed = true;
          }
        }
      } else if (st.importClause?.name?.text === "External") {
        externalShadowed = true;
      }
    } else if (ts.isExportDeclaration(st)) {
      fail("SOUNDTS_SIG_GATE_FORBIDDEN_REEXPORT", "Signature must not contain `export ... from` re-exports.");
    } else if (ts.isTypeAliasDeclaration(st)) {
      if (st.name.text === "External") externalShadowed = true;
      if (isExported(st)) {
        if (st.name.text.startsWith("__External_")) {
          stampDecls.set(st.name.text, st);
        } else {
          sigExportedTypeNames.add(st.name.text);
        }
      }
    } else if (
      (ts.isInterfaceDeclaration(st) || ts.isClassDeclaration(st) || ts.isFunctionDeclaration(st)) &&
      st.name?.text === "External"
    ) {
      externalShadowed = true;
    } else if (ts.isVariableStatement(st)) {
      for (const d of st.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.name.text === "External") externalShadowed = true;
      }
    }
  }

  // 3. Certified __External_<localName> = External<"<externalName>", ...> stamps
  if (ax.externalStamps.length > 0 && (externalShadowed || !externalImportedFromRuntime)) {
    fail(
      "SOUNDTS_SIG_GATE_MISSING_EXTERNAL_STAMP",
      "Signature shadows or fails to import `External` from `sound-ts` for `__External_*` stamps.",
    );
  }
  for (const stamp of ax.externalStamps) {
    const aliasName = `__External_${stamp.localName}`;
    const decl = stampDecls.get(aliasName);
    const rhs = decl?.type;
    const tagArg =
      rhs && ts.isTypeReferenceNode(rhs) && ts.isIdentifier(rhs.typeName) && rhs.typeName.text === "External"
        ? rhs.typeArguments?.[0]
        : undefined;
    const tagOk =
      tagArg !== undefined &&
      ts.isLiteralTypeNode(tagArg) &&
      ts.isStringLiteral(tagArg.literal) &&
      tagArg.literal.text === stamp.externalName;
    if (!tagOk) {
      fail(
        "SOUNDTS_SIG_GATE_MISSING_EXTERNAL_STAMP",
        `Signature missing certified stamp \`export type ${aliasName} = External<${JSON.stringify(stamp.externalName)}, ...>\`.`,
      );
    }
  }

  // 4. Exported type-alias coverage (prevents Layer 2 from omitting exportedTypes to bypass tsc equivalence)
  const expectedTypes = extractExportedTypes(sf);
  const sigTypeByName = new Map(sig.exportedTypes.map((t) => [t.name, t]));
  const expectedNames = new Set(expectedTypes.map((t) => t.name));
  const typesMatch =
    expectedTypes.length === sig.exportedTypes.length &&
    expectedTypes.every((et) => {
      const got = sigTypeByName.get(et.name);
      return got !== undefined && got.typeParamDecl === et.typeParamDecl && got.typeParamArgs === et.typeParamArgs;
    }) &&
    sigExportedTypeNames.size === expectedNames.size &&
    [...sigExportedTypeNames].every((n) => expectedNames.has(n));
  if (!typesMatch) {
    fail(
      "SOUNDTS_SIG_GATE_EXPORTED_TYPES_MISMATCH",
      "Signature exported type alias list does not match source module's exported type aliases.",
    );
  }

  return diags;
}
