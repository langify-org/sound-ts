#!/usr/bin/env node
// SoundTS CLI (`sound-ts check`, `sound-ts axioms`, `sound-ts grammar`)
// Thin frontend over Lean `sound-ts-kernel` + `tsc --strict` (including mutual `*.sound.ts` <-> `*.sig.ts`
// value AND exported-type equivalence verification reusing the initial `ts.Program`).

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import {
  DEFAULT_COMPILER_OPTIONS,
  createSoundTsProgram,
  dumpFiles,
  invokeKernel,
  safeRealPath,
  type CheckResponseIR,
  type DiagnosticIR,
  type ModuleAxiomsIR,
} from "./bridge.ts";
import {
  emitSigFile,
  verifySigGate,
  type ExportedTypeSigIR,
  type GeneratedSigIR,
} from "./siggen.ts";

export type { ExportedTypeSigIR, GeneratedSigIR };
export { verifySigGate };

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

export function collectTsFiles(targets: readonly string[]): string[] {
  const out: string[] = [];
  function visit(p: string): void {
    const abs = path.resolve(p);
    if (fs.statSync(abs).isDirectory()) {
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
    EXACT same exported value surface AND exported type definitions as its `*.sound.ts`
    (excluding `__External_*` stamps), reusing `oldProgram` to avoid reparsing libs/sources. */
export function verifySigEquivalenceInMemory(
  sigFiles: readonly GeneratedSigIR[],
  compilerOptions: ts.CompilerOptions,
  oldProgram?: ts.Program,
): string[] {
  if (sigFiles.length === 0) return [];
  const virtualFiles = new Map<string, string>();
  const rootNames: string[] = [];

  for (let i = 0; i < sigFiles.length; i += 1) {
    const sig = sigFiles[i]!;
    const sigPath = safeRealPath(sig.sigFilePath);
    virtualFiles.set(sigPath, sig.content);
    rootNames.push(sigPath);

    const harnessPath = path.join(path.dirname(sigPath), `__soundts_sig_equiv_${i}.ts`);
    // R6: Bring the module's own imports + exported types into harness scope so constrained generic
    // type aliases (`export type Box<T extends Base> = ...`) resolve cleanly without colliding with Impl/Sig.
    const sigImports = sig.content.split("\n").filter((l) => l.startsWith("import "));
    const exportedTypeNames = sig.exportedTypes.map((et) => et.name);
    const localTypeImport = exportedTypeNames.length > 0
      ? [`import type { ${exportedTypeNames.join(", ")} } from ${JSON.stringify(`./${path.basename(sig.sigFilePath)}`)};`]
      : [];
    const lines: string[] = [
      ...sigImports,
      ...localTypeImport,
      `import type * as __SoundTsImpl from ${JSON.stringify(`./${path.basename(sig.sourceFilePath)}`)};`,
      `import type * as __SoundTsSig from ${JSON.stringify(`./${path.basename(sig.sigFilePath)}`)};`,
      `type __SoundTsCleanSig = Omit<typeof __SoundTsSig, \`__External_\${string}\`>;`,
      `export const _valImplToSig = (x: typeof __SoundTsImpl): __SoundTsCleanSig => x;`,
      `export const _valSigToImpl = (x: __SoundTsCleanSig): typeof __SoundTsImpl => x;`,
      ...sig.exportedTypes.map((et, tIdx) => {
        const ref = `${et.name}${et.typeParamArgs}`;
        const aTy = `__SoundTsImpl.${ref}`, bTy = `__SoundTsSig.${ref}`;
        return `export const _ty_${tIdx} = ${et.typeParamDecl}(a: ${aTy}, b: ${bTy}): readonly [${bTy}, ${aTy}] => [a, b];`;
      }),
    ];
    virtualFiles.set(harnessPath, lines.join("\n"));
    rootNames.push(harnessPath);
  }

  const prog = createSoundTsProgram(rootNames, compilerOptions, virtualFiles, oldProgram);
  return formatTscDiagnostics(ts.getPreEmitDiagnostics(prog));
}

export function runSoundTsCheck(
  targets: readonly string[],
  options: CheckOptions = {},
): CheckRunResult {
  const compilerOptions: ts.CompilerOptions = options.compilerOptions ?? DEFAULT_COMPILER_OPTIONS;
  const { files, typeTable, program } = dumpFiles(collectTsFiles(targets), compilerOptions);

  const rawResp = invokeKernel<{
    readonly check?: { readonly res: CheckResponseIR };
    readonly error?: { readonly message: string };
  }>({ check: { req: { files, typeTable } } });

  if (rawResp.error) throw new Error(`Lean kernel error: ${rawResp.error.message}`);
  if (!rawResp.check) throw new Error("Unexpected response from Lean kernel");

  const res = rawResp.check.res;
  const kernelDiagnostics: DiagnosticIR[] = [...res.diagnostics];
  const tscDiags = formatTscDiagnostics(ts.getPreEmitDiagnostics(program));

  const allSigFiles: GeneratedSigIR[] = [];
  if (res.ok && tscDiags.length === 0) {
    const checker = program.getTypeChecker();
    const sfByRealPath = new Map(program.getSourceFiles().map((s) => [safeRealPath(s.fileName), s]));
    for (const ax of res.axioms) {
      const sf = sfByRealPath.get(ax.filePath) ?? program.getSourceFile(ax.filePath);
      if (!sf) {
        kernelDiagnostics.push({
          filePath: ax.filePath,
          code: "SOUNDTS_SIG_GATE_MISSING_SOURCE",
          message: `Unable to locate SourceFile for ${ax.filePath} during signature generation.`,
          span: { line: 1, col: 1 },
        });
        continue;
      }
      const sig = emitSigFile(sf, checker, ax);
      kernelDiagnostics.push(...verifySigGate(sf, sig, ax));
      allSigFiles.push(sig);
    }
    if (kernelDiagnostics.length === 0 && (options.verifySigTypes ?? true)) {
      tscDiags.push(...verifySigEquivalenceInMemory(allSigFiles, compilerOptions, program));
    }
  }

  const targetSigFiles = allSigFiles.filter((s) => s.isTargetFile);
  const targetAxioms = res.axioms.filter((a) => a.isTargetFile);
  if (kernelDiagnostics.length === 0 && tscDiags.length === 0) {
    for (const sig of targetSigFiles) {
      if (options.writeSig) {
        fs.writeFileSync(sig.sigFilePath, sig.content, "utf8");
      } else if (options.checkSigDiff) {
        const existing = fs.existsSync(sig.sigFilePath) ? fs.readFileSync(sig.sigFilePath, "utf8") : "";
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
    axioms: targetAxioms,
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
  const fmt = (xs: readonly string[], empty: string) => (xs.length === 0 ? empty : xs.join(", "));
  return [
    `Trusted assumptions (axioms) used by ${displayPath}:`,
    `  [P] ${mod.platform}`,
    `  [T] ScopedPBTMutation: ${fmt(mod.testingAxioms, "none (trySeal / types only)")}`,
    `  [E] External: ${fmt(mod.externalAxioms, "none")}`,
    `  [W] Mutant waivers: ${fmt(mod.mutantWaivers, "none")}`,
  ].join("\n");
}

function printErrors(result: CheckRunResult): void {
  for (const d of result.kernelDiagnostics) {
    console.error(`${d.filePath}:${d.span.line}:${d.span.col} [${d.code}] ${d.message}`);
  }
  for (const d of result.tscDiagnostics) console.error(d);
}

function main(argv: readonly string[]): void {
  const [cmd, ...rest] = argv;
  const targets = rest.filter((a) => !a.startsWith("--"));
  const paths = targets.length > 0 ? targets : ["."];
  if (cmd === "check") {
    const result = runSoundTsCheck(paths, {
      writeSig: rest.includes("--write-sig"),
      checkSigDiff: rest.includes("--check-sig"),
    });
    printErrors(result);
    if (!result.ok) process.exit(1);
    console.log(`sound-ts check passed (${result.sigFiles.length} *.sound.ts module(s)).`);
  } else if (cmd === "axioms") {
    const result = runSoundTsCheck(paths);
    if (!result.ok) {
      printErrors(result);
      process.exit(1);
    }
    for (const ax of result.axioms) console.log(formatAxioms(ax, path.relative(process.cwd(), ax.filePath)));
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
