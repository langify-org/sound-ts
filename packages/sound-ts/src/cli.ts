#!/usr/bin/env node
// SoundTS CLI (`sound-ts check`, `sound-ts axioms`, `sound-ts grammar`)
// Thin frontend over Lean `sound-ts-kernel` + `tsc --strict` (including mutual `*.sound.ts` <-> `*.sig.ts`
// value AND exported-type equivalence verification).

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import {
  DEFAULT_COMPILER_OPTIONS,
  dumpFiles,
  invokeKernel,
  type CheckResponseIR,
  type DiagnosticIR,
  type GeneratedSigIR,
  type ModuleAxiomsIR,
} from "./bridge.ts";

export interface CheckRunResult {
  readonly ok: boolean;
  readonly kernelDiagnostics: readonly DiagnosticIR[];
  readonly tscDiagnostics: readonly string[];
  readonly sigFiles: readonly GeneratedSigIR[];
  readonly axioms: readonly ModuleAxiomsIR[];
}

export interface CheckOptions {
  readonly writeSig?: boolean;
  readonly checkSigDiff?: boolean;
  readonly verifySigTypes?: boolean;
  readonly compilerOptions?: ts.CompilerOptions;
}

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const runtimePath = path.resolve(__dirname, "./runtime.ts");

export function collectTsFiles(targets: readonly string[]): string[] {
  const out: string[] = [];
  function visit(p: string): void {
    const abs = path.resolve(p);
    const stat = fs.statSync(abs);
    if (stat.isDirectory()) {
      for (const entry of fs.readdirSync(abs)) {
        if (entry === "node_modules" || entry === ".lake" || entry === "dist") continue;
        visit(path.join(abs, entry));
      }
    } else if (
      abs.endsWith(".ts") &&
      !abs.endsWith(".sig.ts") &&
      !abs.endsWith(".raw.ts") &&
      !abs.endsWith(".d.ts")
    ) {
      out.push(abs);
    }
  }
  for (const t of targets) visit(t);
  return out.sort();
}

function formatTscDiagnostics(diags: readonly ts.Diagnostic[]): string[] {
  return diags.map((d) => {
    const msg = ts.flattenDiagnosticMessageText(d.messageText, "\n");
    if (d.file && d.start !== undefined) {
      const pos = d.file.getLineAndCharacterOfPosition(d.start);
      return `${d.file.fileName}:${pos.line + 1}:${pos.character + 1} TS${d.code}: ${msg}`;
    }
    return `TS${d.code}: ${msg}`;
  });
}

/** In-memory `tsc --strict` cross-check proving that every generated `*.sig.ts` has the
    EXACT same exported value surface AND exported type/interface definitions as its `*.sound.ts`
    (excluding `__External_*` stamps), using a proper `CompilerHost.resolveModuleNames` resolver. */
export function verifySigEquivalenceInMemory(
  sigFiles: readonly GeneratedSigIR[],
  compilerOptions: ts.CompilerOptions,
): string[] {
  if (sigFiles.length === 0) return [];
  const virtualFiles = new Map<string, string>();
  const rootNames: string[] = [];

  for (let i = 0; i < sigFiles.length; i += 1) {
    const sig = sigFiles[i]!;
    virtualFiles.set(path.resolve(sig.sigFilePath), sig.content);
    rootNames.push(path.resolve(sig.sigFilePath));

    const harnessPath = path.join(path.dirname(sig.sigFilePath), `__soundts_sig_equiv_${i}.ts`);
    const implRel = `./${path.basename(sig.sourceFilePath)}`;
    const sigRel = `./${path.basename(sig.sigFilePath)}`;
    const lines: string[] = [
      `import type * as Impl from ${JSON.stringify(implRel)};`,
      `import type * as Sig from ${JSON.stringify(sigRel)};`,
      `type CleanSig = Omit<typeof Sig, \`__External_\${string}\`>;`,
      `export const _valImplToSig = (x: typeof Impl): CleanSig => x;`,
      `export const _valSigToImpl = (x: CleanSig): typeof Impl => x;`,
    ];
    for (let tIdx = 0; tIdx < sig.exportedTypes.length; tIdx += 1) {
      const et = sig.exportedTypes[tIdx]!;
      const decl = et.typeParamDecl;
      const args = et.typeParamArgs;
      lines.push(
        `export const _ty_${tIdx} = ${decl}(a: Impl.${et.name}${args}, b: Sig.${et.name}${args}): readonly [Sig.${et.name}${args}, Impl.${et.name}${args}] => [a, b];`,
      );
    }
    virtualFiles.set(harnessPath, lines.join("\n"));
    rootNames.push(harnessPath);
  }

  const baseHost = ts.createCompilerHost(compilerOptions);
  const host: ts.CompilerHost = {
    ...baseHost,
    fileExists(fileName) {
      return virtualFiles.has(path.resolve(fileName)) || baseHost.fileExists(fileName);
    },
    readFile(fileName) {
      return virtualFiles.get(path.resolve(fileName)) ?? baseHost.readFile(fileName);
    },
    getSourceFile(fileName, languageVersion, onError, shouldCreate) {
      const v = virtualFiles.get(path.resolve(fileName));
      if (v !== undefined) return ts.createSourceFile(fileName, v, languageVersion);
      return baseHost.getSourceFile(fileName, languageVersion, onError, shouldCreate);
    },
    resolveModuleNameLiterals(moduleLiterals, containingFile, redirectedReference, options) {
      return moduleLiterals.map((lit) => {
        if (lit.text === "sound-ts") {
          return {
            resolvedModule: {
              resolvedFileName: runtimePath,
              extension: ts.Extension.Ts,
              isExternalLibraryImport: false,
            },
          };
        }
        return ts.resolveModuleName(lit.text, containingFile, options, host, undefined, redirectedReference);
      });
    },
  };

  const prog = ts.createProgram(rootNames, compilerOptions, host);
  return formatTscDiagnostics(ts.getPreEmitDiagnostics(prog));
}

export function runSoundTsCheck(
  targets: readonly string[],
  options: CheckOptions = {},
): CheckRunResult {
  const compilerOptions: ts.CompilerOptions = options.compilerOptions ?? DEFAULT_COMPILER_OPTIONS;
  const filesList = collectTsFiles(targets);
  const { files, program } = dumpFiles(filesList, compilerOptions);

  const rawResp = invokeKernel<{
    readonly check?: { readonly res: CheckResponseIR };
    readonly error?: { readonly message: string };
  }>({ check: { req: { files } } });

  if (rawResp.error) throw new Error(`Lean kernel error: ${rawResp.error.message}`);
  if (!rawResp.check) throw new Error("Unexpected response from Lean kernel");

  const res = rawResp.check.res;
  const kernelDiagnostics: DiagnosticIR[] = [...res.diagnostics];

  const tscDiags = formatTscDiagnostics(ts.getPreEmitDiagnostics(program));
  if (res.ok && tscDiags.length === 0 && (options.verifySigTypes ?? true)) {
    const equivDiags = verifySigEquivalenceInMemory(res.sigFiles, compilerOptions);
    tscDiags.push(...equivDiags);
  }

  const targetSigFiles = res.sigFiles.filter((s) => s.isTargetFile);
  if (res.ok && tscDiags.length === 0) {
    for (const sig of targetSigFiles) {
      if (options.writeSig) {
        fs.writeFileSync(sig.sigFilePath, sig.content, "utf8");
      } else if (options.checkSigDiff) {
        const existing = fs.existsSync(sig.sigFilePath)
          ? fs.readFileSync(sig.sigFilePath, "utf8")
          : "";
        if (existing !== sig.content) {
          kernelDiagnostics.push({
            filePath: sig.sigFilePath,
            code: "SOUNDTS_SIG_OUT_OF_DATE",
            message: `Signature file ${sig.sigFilePath} is out of date; run 'sound-ts check --write-sig'.`,
            span: { line: 1, col: 1 },
          });
        }
      }
    }
  }

  return {
    ok: kernelDiagnostics.length === 0 && tscDiags.length === 0,
    kernelDiagnostics,
    tscDiagnostics: tscDiags,
    sigFiles: targetSigFiles,
    axioms: res.axioms,
  };
}

export function getGrammarReport(): string {
  const resp = invokeKernel<{ readonly grammar?: { readonly res: { readonly report: string } } }>({
    grammar: {},
  });
  if (!resp.grammar) throw new Error("Unexpected grammar response from Lean kernel");
  return resp.grammar.res.report;
}

export function formatAxioms(mod: ModuleAxiomsIR, displayPath = mod.filePath): string {
  const tStr =
    mod.testingAxioms.length === 0 ? "none (trySeal / types only)" : mod.testingAxioms.join(", ");
  const eStr = mod.externalAxioms.length === 0 ? "none" : mod.externalAxioms.join(", ");
  const wStr = mod.mutantWaivers.length === 0 ? "none" : mod.mutantWaivers.join(", ");
  return [
    `Trusted assumptions (axioms) used by ${displayPath}:`,
    `  [P] ${mod.platform}`,
    `  [T] ScopedPBTMutation: ${tStr}`,
    `  [E] External: ${eStr}`,
    `  [W] Mutant waivers: ${wStr}`,
  ].join("\n");
}

function main(argv: readonly string[]): void {
  const cmd = argv[0];
  const rest = argv.slice(1);
  if (cmd === "check") {
    const writeSig = rest.includes("--write-sig");
    const checkSigDiff = rest.includes("--check-sig");
    const targets = rest.filter((a) => !a.startsWith("--"));
    const result = runSoundTsCheck(targets.length > 0 ? targets : ["."], { writeSig, checkSigDiff });
    for (const d of result.kernelDiagnostics) {
      console.error(`${d.filePath}:${d.span.line}:${d.span.col} [${d.code}] ${d.message}`);
    }
    for (const d of result.tscDiagnostics) console.error(d);
    if (!result.ok) process.exit(1);
    console.log(`sound-ts check passed (${result.sigFiles.length} *.sound.ts module(s)).`);
  } else if (cmd === "axioms") {
    const targets = rest.filter((a) => !a.startsWith("--"));
    const result = runSoundTsCheck(targets.length > 0 ? targets : ["."]);
    if (!result.ok) {
      for (const d of result.kernelDiagnostics) {
        console.error(`${d.filePath}:${d.span.line}:${d.span.col} [${d.code}] ${d.message}`);
      }
      for (const d of result.tscDiagnostics) console.error(d);
      process.exit(1);
    }
    for (const ax of result.axioms) {
      console.log(formatAxioms(ax, path.relative(process.cwd(), ax.filePath)));
    }
  } else if (cmd === "grammar") {
    console.log(getGrammarReport());
  } else {
    console.error("Usage: sound-ts <check [--write-sig|--check-sig] | axioms | grammar> [paths...]");
    process.exit(1);
  }
}

const isEntrypoint =
  process.argv[1] !== undefined &&
  path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url));
if (isEntrypoint) main(process.argv.slice(2));
