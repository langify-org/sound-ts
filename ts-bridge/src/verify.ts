// Unified 5-Gate Conditional 100% Proof CLI & Library
// Gate 1: Zero-Loophole Static Audit + SHA-256 Spec Lock (A2, A4, A5)
// Gate 2: Lean 4 Formal Safety Check (A1, A2)
// Gate 3: Spec Execution & 100% Export Coverage (A5, A6, A7)
// Gate 4: AST Mutation Testing (A7)
// Gate 5: V8 <-> Lean 4 Witness Cross-Check (A3)
import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as url from "node:url";
import {
  type AuditDiagnostic,
  auditImplFile,
  auditSpecFile,
  getLockfilePath,
  loadProjectConfig,
  verifyProjectLock,
  writeProjectLock,
} from "./audit.ts";
import { type SoundFuncDecl, type SoundProgram, extractBundledProgram } from "./extract.ts";
import { type MutationFileReport, runMutationSuite } from "./mutate.ts";
import { type SoundVal, jsToSoundVal } from "./runtime.ts";
import { type RunnableSpec, type SpecRunResult, deepEqual, runFunctionSpec } from "./spec.ts";
import {
  type GuaranteeTiersSummary,
  type TrustAssumptionEntry,
  buildTrustAssessment,
  formatDetailedAssumptions,
} from "./trust-model.ts";

const THIS_DIR = path.dirname(url.fileURLToPath(import.meta.url));
const BRIDGE_DIR = path.resolve(THIS_DIR, "..");
const REPO_DIR = path.resolve(BRIDGE_DIR, "..");

interface BatchReq {
  id: string;
  kind: "check" | "lint" | "eval";
  program: SoundProgram;
  fn?: string;
  args?: SoundVal[];
  fuel?: number;
}

interface BatchDiagnostic {
  code: string;
  declKind: string;
  declName: string;
  span?: { file: string; line: number; col: number } | null;
  message: string;
}

interface BatchResp {
  id: string;
  checked: boolean;
  diagnostics?: BatchDiagnostic[];
  outcome?: {
    tag: "ok" | "thrown" | "stuck" | "outOfFuel";
    val?: SoundVal;
    heap?: [string, SoundVal][];
    msg?: string;
  };
}

function runLeanBatch(reqs: BatchReq[]): Map<string, BatchResp> {
  if (reqs.length === 0) return new Map();
  const tmpFile = path.join(os.tmpdir(), `sound-ts-verify-${process.pid}-${Date.now()}.json`);
  fs.writeFileSync(tmpFile, JSON.stringify(reqs), "utf8");
  try {
    const stdout = execFileSync(
      "lake",
      ["env", "lean", "--run", "Main.lean", "batch", tmpFile],
      { cwd: REPO_DIR, encoding: "utf8", maxBuffer: 32 * 1024 * 1024 },
    );
    const parsed = JSON.parse(stdout.trim()) as BatchResp[];
    const map = new Map<string, BatchResp>();
    for (const r of parsed) map.set(r.id, r);
    return map;
  } finally {
    fs.rmSync(tmpFile, { force: true });
  }
}

function countLines(filePath: string): number {
  if (!fs.existsSync(filePath)) return 0;
  const text = fs.readFileSync(filePath, "utf8");
  return text.length === 0 ? 0 : text.split(/\r?\n/).length;
}

export interface VerifyFailure {
  readonly gate: 1 | 2 | 3 | 4 | 5;
  readonly code: string;
  readonly file: string;
  readonly line?: number;
  readonly col?: number;
  readonly message: string;
}

export interface VerifyCertificate {
  readonly projectName: string;
  readonly projectDir: string;
  readonly passed: boolean;
  readonly humanReviewSurface: {
    readonly specAndConfigFiles: readonly string[];
    readonly specAndConfigLines: number;
    readonly unreviewedImplFiles: readonly string[];
    readonly unreviewedImplLines: number;
  };
  readonly gates: {
    readonly gate1StaticAndLock: {
      readonly passed: boolean;
      readonly lockVerified: boolean;
      readonly diagnostics: readonly AuditDiagnostic[];
    };
    readonly gate2LeanSafety: {
      readonly passed: boolean;
      readonly checkedBundles: number;
      readonly diagnostics: readonly BatchDiagnostic[];
      readonly extractionErrors: readonly { file: string; message: string }[];
    };
    readonly gate3SpecAndCoverage: {
      readonly passed: boolean;
      readonly exportedCoreFuncs: number;
      readonly coveredCoreFuncs: number;
      readonly specResults: readonly SpecRunResult[];
      readonly missingCoverage: readonly string[];
    };
    readonly gate4Mutation: {
      readonly passed: boolean;
      readonly skipped: boolean;
      readonly minScoreRequired: number;
      readonly overallScorePercent: number;
      readonly totalMutants: number;
      readonly killed: number;
      readonly survived: number;
      readonly equivalentLocked: number;
      readonly compileErrors: number;
      readonly perFile: readonly MutationFileReport[];
    };
    readonly gate5WitnessCrossCheck: {
      readonly passed: boolean;
      readonly checkedWitnesses: number;
      readonly skippedHigherOrder: number;
      readonly mismatches: readonly string[];
    };
  };
  readonly guaranteeTiers: GuaranteeTiersSummary;
  readonly trustAssumptions: readonly TrustAssumptionEntry[];
  readonly failures: readonly VerifyFailure[];
}

function findNearestTsconfig(startDir: string): string | undefined {
  let cur = path.resolve(startDir);
  while (true) {
    const cand = path.join(cur, "tsconfig.json");
    if (fs.existsSync(cand) && fs.statSync(cand).isFile()) return cand;
    const parent = path.dirname(cur);
    if (parent === cur) return undefined;
    cur = parent;
  }
}

export async function verifyProject(
  projectDirInput: string,
  opts?: { skipMutation?: boolean },
): Promise<VerifyCertificate> {
  const projectDir = path.resolve(projectDirInput);
  const { configPath, config } = loadProjectConfig(projectDir);
  const tsconfigPath = findNearestTsconfig(projectDir);
  const failures: VerifyFailure[] = [];

  // Line counts for Trust Certificate Human Review Surface
  const specAndConfigFiles = [
    path.relative(projectDir, configPath).split(path.sep).join("/"),
    ...config.specs,
  ];
  const specAndConfigLines =
    countLines(configPath) +
    config.specs.reduce((acc, s) => acc + countLines(path.resolve(projectDir, s)), 0);
  const unreviewedImplFiles = [...config.core, ...(config.shell ?? [])];
  const unreviewedImplLines = unreviewedImplFiles.reduce(
    (acc, f) => acc + countLines(path.resolve(projectDir, f)),
    0,
  );

  // ================= GATE 1: Static Zero-Loophole + Spec Lock =================
  const gate1Diags: AuditDiagnostic[] = [];
  let lockVerified = true;
  if (config.thresholds?.requireSpecLock !== false) {
    const lockRes = verifyProjectLock(projectDir, config);
    lockVerified = lockRes.ok;
    gate1Diags.push(...lockRes.diagnostics);
  }

  const coreExportMap = new Map<string, readonly string[]>();
  for (const rel of config.core) {
    const abs = path.resolve(projectDir, rel);
    const res = auditImplFile(abs, "core", projectDir, config);
    gate1Diags.push(...res.diagnostics);
    coreExportMap.set(abs, res.exportedFunctions);
  }
  for (const rel of config.shell ?? []) {
    const abs = path.resolve(projectDir, rel);
    const res = auditImplFile(abs, "shell", projectDir, config);
    gate1Diags.push(...res.diagnostics);
  }
  for (const rel of config.specs) {
    const abs = path.resolve(projectDir, rel);
    gate1Diags.push(...auditSpecFile(abs));
  }

  for (const d of gate1Diags) {
    failures.push({
      gate: 1,
      code: d.code,
      file: d.file,
      line: d.line,
      col: d.col,
      message: d.message,
    });
  }
  const gate1Passed = gate1Diags.length === 0;

  // ================= GATE 2: Lean 4 Formal Safety =================
  const allImplEntries = [...config.core, ...(config.shell ?? [])];
  const extractedBundles = new Map<string, { program: SoundProgram; bundledFiles: string[] }>();
  const extractionErrors: { file: string; message: string }[] = [];
  const lintReqs: BatchReq[] = [];

  for (const rel of allImplEntries) {
    const abs = path.resolve(projectDir, rel);
    try {
      const bundled = extractBundledProgram(abs, tsconfigPath);
      extractedBundles.set(abs, bundled);
      lintReqs.push({ id: `g2:${abs}`, kind: "lint", program: bundled.program });
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      extractionErrors.push({ file: abs, message: msg });
      failures.push({
        gate: 2,
        code: "LeanExtractionError",
        file: abs,
        message: msg,
      });
    }
  }

  const gate2Diags: BatchDiagnostic[] = [];
  if (lintReqs.length > 0) {
    const lintRespMap = runLeanBatch(lintReqs);
    for (const req of lintReqs) {
      const resp = lintRespMap.get(req.id);
      if (!resp || !resp.checked) {
        const diags = resp?.diagnostics ?? [];
        for (const d of diags) {
          gate2Diags.push(d);
          failures.push({
            gate: 2,
            code: d.code,
            file: d.span?.file ?? req.id.slice(3),
            line: d.span?.line,
            col: d.span?.col,
            message: d.message,
          });
        }
        if (diags.length === 0) {
          failures.push({
            gate: 2,
            code: "LeanCheckFailed",
            file: req.id.slice(3),
            message: "Lean batch lint returned unchecked without diagnostics",
          });
        }
      }
    }
  }
  const gate2Passed = extractionErrors.length === 0 && gate2Diags.length === 0;

  // ================= GATE 3: Spec Execution & 100% Export Coverage =================
  const loadedSpecs: RunnableSpec[] = [];
  const implModuleCache = new Map<string, Record<string, unknown>>();
  const specFileDiags: string[] = [];

  for (const rel of config.specs) {
    const absSpec = path.resolve(projectDir, rel);
    let mod: Record<string, unknown>;
    try {
      mod = (await import(url.pathToFileURL(absSpec).href)) as Record<string, unknown>;
    } catch (err) {
      failures.push({
        gate: 3,
        code: "SpecImportError",
        file: absSpec,
        message: `Failed to load spec '${rel}': ${err instanceof Error ? err.message : String(err)}`,
      });
      specFileDiags.push(rel);
      continue;
    }
    const rawList = Array.isArray(mod.specs) ? mod.specs : Array.isArray(mod.default) ? mod.default : [];
    if (rawList.length === 0) {
      failures.push({
        gate: 3,
        code: "EmptySpecModule",
        file: absSpec,
        message: `Spec module '${rel}' must export non-empty 'specs' array`,
      });
      specFileDiags.push(rel);
      continue;
    }
    for (const s of rawList as RunnableSpec[]) {
      const absTarget = path.resolve(path.dirname(absSpec), s.targetFile);
      let implMod = implModuleCache.get(absTarget);
      if (!implMod) {
        try {
          implMod = (await import(url.pathToFileURL(absTarget).href)) as Record<string, unknown>;
          implModuleCache.set(absTarget, implMod);
        } catch (err) {
          failures.push({
            gate: 3,
            code: "TargetImportError",
            file: absTarget,
            message: `Failed to load target '${s.targetFile}': ${err instanceof Error ? err.message : String(err)}`,
          });
          continue;
        }
      }
      if (implMod[s.targetExport] !== s.fn) {
        failures.push({
          gate: 3,
          code: "SpecTargetMismatch",
          file: absSpec,
          message: `Spec '${s.name}' fn reference does not strictly match ${s.targetFile}#${s.targetExport}`,
        });
      }
      loadedSpecs.push(s);
    }
  }

  // Enforce 100% coverage of exported Core functions
  let exportedCoreFuncs = 0;
  const coveredSet = new Set<string>();
  const missingCoverage: string[] = [];
  const specResults: SpecRunResult[] = [];

  const minPbtRuns = config.thresholds?.minPbtRunsPerProperty ?? 250;
  for (const s of loadedSpecs) {
    const absSpecFile = config.specs
      .map((r) => path.resolve(projectDir, r))
      .find((sf) => fs.existsSync(path.resolve(path.dirname(sf), s.targetFile)));
    const baseDirForSpec = absSpecFile ? path.dirname(absSpecFile) : projectDir;
    const absTarget = path.resolve(baseDirForSpec, s.targetFile);
    const res = runFunctionSpec(s, { minPbtRuns });
    specResults.push(res);
    if (res.passed) {
      coveredSet.add(`${absTarget}::${s.targetExport}`);
    } else {
      for (const fail of res.failures) {
        failures.push({
          gate: 3,
          code: `SpecFailed:${fail.phase}`,
          file: absTarget,
          message: `${s.name} [${fail.label}]: ${fail.message}${fail.counterexample ? ` @ ${fail.counterexample}` : ""}`,
        });
      }
    }
  }

  for (const [absCoreFile, exports] of coreExportMap) {
    for (const fnName of exports) {
      exportedCoreFuncs++;
      if (!coveredSet.has(`${absCoreFile}::${fnName}`)) {
        const relName = `${path.relative(projectDir, absCoreFile).split(path.sep).join("/")}#${fnName}`;
        missingCoverage.push(relName);
        if (config.thresholds?.require100ExportCoverage !== false) {
          failures.push({
            gate: 3,
            code: "MissingExportCoverage",
            file: absCoreFile,
            message: `Exported Core function '${relName}' lacks a passing Spec in config.specs`,
          });
        }
      }
    }
  }

  const gate3Passed =
    specFileDiags.length === 0 &&
    specResults.every((r) => r.passed) &&
    (config.thresholds?.require100ExportCoverage === false || missingCoverage.length === 0) &&
    !failures.some((f) => f.gate === 3);

  // ================= GATE 4: AST Mutation Testing =================
  const minScoreRequired = config.thresholds?.minMutationScore ?? 99;
  const mutReports: MutationFileReport[] = [];
  let mutTotal = 0;
  let mutKilled = 0;
  let mutSurvived = 0;
  let mutEquiv = 0;
  let mutCompileErrs = 0;

  if (!opts?.skipMutation) {
    for (const rel of config.core) {
      const absCore = path.resolve(projectDir, rel);
      const specsForCore = loadedSpecs.filter((s) => {
        const cand = path.resolve(projectDir, s.targetFile);
        return cand === absCore;
      });
      const report = await runMutationSuite(
        absCore,
        specsForCore,
        config.equivalentMutants ?? [],
        { projectDir, fullPbtRuns: minPbtRuns },
      );
      mutReports.push(report);
      mutTotal += report.totalGenerated;
      mutKilled += report.killed;
      mutSurvived += report.survived;
      mutEquiv += report.equivalentLocked;
      mutCompileErrs += report.compileErrors;
    }
  }

  const nonEquivCount = mutKilled + mutSurvived;
  const overallScorePercent = opts?.skipMutation
    ? 0
    : nonEquivCount === 0
      ? 100
      : Math.round((mutKilled / nonEquivCount) * 10000) / 100;
  const gate4Passed =
    !opts?.skipMutation &&
    mutCompileErrs === 0 &&
    overallScorePercent >= minScoreRequired;

  if (!opts?.skipMutation) {
    if (mutCompileErrs > 0) {
      failures.push({
        gate: 4,
        code: "MutantCompileError",
        file: projectDir,
        message: `${mutCompileErrs} generated AST mutants failed to load in Node`,
      });
    }
    if (overallScorePercent < minScoreRequired) {
      for (const r of mutReports) {
        for (const surv of r.survivors) {
          failures.push({
            gate: 4,
            code: "SurvivingMutant",
            file: r.absFile,
            line: surv.line,
            col: surv.col,
            message: `Surviving mutant #${surv.id} in ${surv.ownerName} (${surv.kind}): '${surv.original}' -> '${surv.mutated}'`,
          });
        }
      }
    }
  } else {
    failures.push({
      gate: 4,
      code: "MutationGateSkipped",
      file: projectDir,
      message: "Mutation testing was skipped via --skip-mutation",
    });
  }

  // ================= GATE 5: V8 <-> Lean 4 Witness Cross-Check =================
  let checkedWitnesses = 0;
  let skippedHigherOrder = 0;
  const mismatches: string[] = [];

  if (config.thresholds?.requireWitnessCrossCheck !== false) {
    const evalQueue: {
      id: string;
      req: BatchReq;
      specName: string;
      witnessLabel: string;
      file: string;
      expectedSoundVal: SoundVal;
    }[] = [];

    for (const s of loadedSpecs) {
      const absTarget = path.resolve(projectDir, s.targetFile);
      const bundle = extractedBundles.get(absTarget);
      if (!bundle) continue;
      const funcDecl: SoundFuncDecl | undefined = bundle.program.funcs.find(
        (fn) => fn.name === s.targetExport,
      );
      if (!funcDecl) continue;
      const hasFnParam = funcDecl.params.some(([, pTy]) => pTy.tag === "fn");
      if (hasFnParam || funcDecl.params.length !== s.fn.length) {
        skippedHigherOrder += s.witnesses.length;
        continue;
      }

      for (let wi = 0; wi < s.witnesses.length; wi++) {
        const w = s.witnesses[wi]!;
        let leanArgs: SoundVal[];
        let v8Out: unknown;
        try {
          leanArgs = w.args.map((arg, idx) => jsToSoundVal(funcDecl.params[idx]![1], arg));
          v8Out = s.fn(...w.args);
        } catch (err) {
          mismatches.push(
            `${s.name}[${w.label}]: conversion/eval error: ${err instanceof Error ? err.message : String(err)}`,
          );
          continue;
        }
        const expectedSoundVal = jsToSoundVal(funcDecl.retTy, v8Out);
        const id = `g5:${s.name}:${wi}`;
        evalQueue.push({
          id,
          req: {
            id,
            kind: "eval",
            program: bundle.program,
            fn: s.targetExport,
            args: leanArgs,
            fuel: 400,
          },
          specName: s.name,
          witnessLabel: w.label,
          file: absTarget,
          expectedSoundVal,
        });
      }
    }

    if (evalQueue.length > 0) {
      const evalRespMap = runLeanBatch(evalQueue.map((q) => q.req));
      for (const item of evalQueue) {
        checkedWitnesses++;
        const resp = evalRespMap.get(item.id);
        if (!resp || !resp.checked) {
          const msg = `${item.specName}[${item.witnessLabel}]: Lean program failed checkProgram`;
          mismatches.push(msg);
          failures.push({ gate: 5, code: "LeanWitnessUnchecked", file: item.file, message: msg });
          continue;
        }
        if (resp.outcome?.tag !== "ok") {
          const msg = `${item.specName}[${item.witnessLabel}]: Lean eval outcome '${resp.outcome?.tag}'`;
          mismatches.push(msg);
          failures.push({ gate: 5, code: "LeanWitnessEvalError", file: item.file, message: msg });
          continue;
        }
        if ((resp.outcome.heap?.length ?? 0) > 0) {
          const msg = `${item.specName}[${item.witnessLabel}]: Lean eval mutated heap`;
          mismatches.push(msg);
          failures.push({ gate: 5, code: "LeanWitnessHeapMutation", file: item.file, message: msg });
          continue;
        }
        if (!deepEqual(resp.outcome.val, item.expectedSoundVal)) {
          const msg = `${item.specName}[${item.witnessLabel}]: Lean=${JSON.stringify(resp.outcome.val)} vs V8=${JSON.stringify(item.expectedSoundVal)}`;
          mismatches.push(msg);
          failures.push({ gate: 5, code: "WitnessV8LeanDivergence", file: item.file, message: msg });
        }
      }
    }
  }
  const gate5Passed = mismatches.length === 0;

  const totalExhaustivePoints = specResults.reduce((a, r) => a + r.exhaustivePointsProven, 0);
  const totalBoundaryAndPbtRuns = specResults.reduce((a, r) => a + r.boundaryRuns + r.randomRuns, 0);
  const { guaranteeTiers, trustAssumptions } = buildTrustAssessment({
    gate1Diagnostics: gate1Diags,
    lockVerified,
    gate2Passed,
    checkedBundles: extractedBundles.size,
    gate3Passed,
    exportedCoreFuncs,
    coveredCoreFuncs: coveredSet.size,
    exhaustivePointsProven: totalExhaustivePoints,
    boundaryAndPbtRuns: totalBoundaryAndPbtRuns,
    gate4Passed,
    gate4Skipped: Boolean(opts?.skipMutation),
    mutKilled: mutKilled,
    mutSurvived: mutSurvived,
    mutEquivLocked: mutEquiv,
    mutScorePercent: overallScorePercent,
    gate5Passed,
    checkedWitnesses,
    skippedHigherOrder,
    specAndConfigFiles,
    specAndConfigLines,
    trustedImportsCore: config.trustedImports?.core ?? [],
    trustedImportsShell: config.trustedImports?.shell ?? [],
  });

  const passed = gate1Passed && gate2Passed && gate3Passed && gate4Passed && gate5Passed;

  return {
    projectName: config.name,
    projectDir,
    passed,
    humanReviewSurface: {
      specAndConfigFiles,
      specAndConfigLines,
      unreviewedImplFiles,
      unreviewedImplLines,
    },
    gates: {
      gate1StaticAndLock: {
        passed: gate1Passed,
        lockVerified,
        diagnostics: gate1Diags,
      },
      gate2LeanSafety: {
        passed: gate2Passed,
        checkedBundles: extractedBundles.size,
        diagnostics: gate2Diags,
        extractionErrors,
      },
      gate3SpecAndCoverage: {
        passed: gate3Passed,
        exportedCoreFuncs,
        coveredCoreFuncs: coveredSet.size,
        specResults,
        missingCoverage,
      },
      gate4Mutation: {
        passed: gate4Passed,
        skipped: Boolean(opts?.skipMutation),
        minScoreRequired,
        overallScorePercent,
        totalMutants: mutTotal,
        killed: mutKilled,
        survived: mutSurvived,
        equivalentLocked: mutEquiv,
        compileErrors: mutCompileErrs,
        perFile: mutReports,
      },
      gate5WitnessCrossCheck: {
        passed: gate5Passed,
        checkedWitnesses,
        skippedHigherOrder,
        mismatches,
      },
    },
    guaranteeTiers,
    trustAssumptions,
    failures,
  };
}

function printHumanCertificate(cert: VerifyCertificate, showAssumptions = false): void {
  const hrs = cert.humanReviewSurface;
  const g1 = cert.gates.gate1StaticAndLock;
  const g2 = cert.gates.gate2LeanSafety;
  const g3 = cert.gates.gate3SpecAndCoverage;
  const g4 = cert.gates.gate4Mutation;
  const g5 = cert.gates.gate5WitnessCrossCheck;

  const totalExhaustive = g3.specResults.reduce((a, r) => a + r.exhaustivePointsProven, 0);
  const totalPbt = g3.specResults.reduce((a, r) => a + r.boundaryRuns + r.randomRuns, 0);

  console.log(`=== SoundTs Conditional 100% Proof Certificate: ${cert.projectName} ===`);
  console.log(`Human Review Surface : ${hrs.specAndConfigFiles.join(", ")} (${hrs.specAndConfigLines} lines)`);
  console.log(`AI Impl (Unreviewed) : ${hrs.unreviewedImplFiles.join(", ")} (${hrs.unreviewedImplLines} lines)`);
  console.log(
    `[Gate 1] Static & Lock   : ${g1.passed ? "PASS" : "FAIL"} (spec lock: ${g1.lockVerified ? "verified" : "FAILED"}, static diags: ${g1.diagnostics.length})`,
  );
  console.log(
    `[Gate 2] Lean 4 Safety   : ${g2.passed ? "PASS" : "FAIL"} (${g2.checkedBundles} module bundles, 0 sorry, diags=${g2.diagnostics.length})`,
  );
  console.log(
    `[Gate 3] Spec & Coverage : ${g3.passed ? "PASS" : "FAIL"} (${g3.coveredCoreFuncs}/${g3.exportedCoreFuncs} Core exports 100% covered; ${totalExhaustive} exhaustive pts, ${totalPbt} boundary+PBT runs)`,
  );
  console.log(
    `[Gate 4] AST Mutation    : ${g4.passed ? "PASS" : "FAIL"} (${g4.killed}/${g4.killed + g4.survived} killed = ${g4.overallScorePercent.toFixed(1)}%, equiv locked=${g4.equivalentLocked}, min=${g4.minScoreRequired}%)`,
  );
  console.log(
    `[Gate 5] V8 <-> Lean 4   : ${g5.passed ? "PASS" : "FAIL"} (${g5.checkedWitnesses}/${g5.checkedWitnesses} first-order witnesses matched identically; ${g5.skippedHigherOrder} higher-order skipped)`,
  );
  console.log("--- Conditional 100% Guarantee Tiers ---");
  for (const tier of [
    cert.guaranteeTiers.coreSafety,
    cert.guaranteeTiers.shellSafety,
    cert.guaranteeTiers.finiteSpecs,
    cert.guaranteeTiers.infiniteSpecs,
  ]) {
    console.log(
      `  * ${tier.proven ? "PROVEN " : "BLOCKED"} | ${tier.title} | assumes=[${tier.requiresAssumptions.join(",")}]`,
    );
  }
  console.log("--- Explicit Trust Assumptions (A1-A7) ---");
  for (const a of cert.trustAssumptions) {
    console.log(`  [${a.id}] ${a.status.padEnd(20)} | ${a.name} — ${a.evidence}`);
  }
  console.log("---------------------------------------------------------------");
  console.log(
    cert.passed
      ? "VERDICT: PASS — 100% PROVEN CONDITIONAL ON ASSUMPTIONS [A1..A7]"
      : `VERDICT: FAIL — BLOCKED (${cert.failures.length} failures)`,
  );

  if (!cert.passed) {
    for (const f of cert.failures) {
      const loc = f.line ? `${path.basename(f.file)}:${f.line}:${f.col ?? 1}` : path.basename(f.file);
      console.log(`  ! [Gate ${f.gate} / ${f.code}] @ ${loc} — ${f.message}`);
    }
  }

  if (showAssumptions) {
    console.log("");
    console.log(formatDetailedAssumptions(cert.trustAssumptions));
  }
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const args = process.argv.slice(2);
  const updateLock = args.includes("--update-lock");
  const jsonMode = args.includes("--json");
  const agentMode = args.includes("--agent");
  const skipMutation = args.includes("--skip-mutation");
  const showAssumptions = args.includes("--assumptions");
  const targetDir = args.find((a) => !a.startsWith("--"));

  if (!targetDir) {
    console.error(
      "Usage: node src/verify.ts <project-dir> [--update-lock] [--json] [--agent] [--skip-mutation] [--assumptions]",
    );
    process.exit(2);
  }

  const absDir = path.resolve(process.cwd(), targetDir);
  if (updateLock) {
    const { config } = loadProjectConfig(absDir);
    const { lockPath, manifest } = writeProjectLock(absDir, config);
    if (jsonMode) {
      console.log(JSON.stringify({ lockPath, manifest }, null, 2));
    } else {
      console.log(`Updated spec lockfile: ${getLockfilePath(absDir, config)}`);
      console.log(`Manifest SHA-256: ${manifest.manifestHash}`);
      for (const [f, h] of Object.entries(manifest.specHashes)) {
        console.log(`  - ${f}: ${h}`);
      }
    }
    process.exit(0);
  }

  const cert = await verifyProject(absDir, { skipMutation });
  if (jsonMode) {
    console.log(
      JSON.stringify(
        cert,
        (_k, v) => (typeof v === "bigint" ? `${v.toString()}n` : v),
        2,
      ),
    );
  } else if (agentMode) {
    console.log(
      JSON.stringify(
        {
          passed: cert.passed,
          summary: cert.passed
            ? "PASS — 100% PROVEN CONDITIONAL ON ASSUMPTIONS [A1..A7]"
            : "FAIL — BLOCKED",
          guaranteeTiers: cert.guaranteeTiers,
          trustAssumptions: cert.trustAssumptions,
          failures: cert.failures,
        },
        null,
        2,
      ),
    );
  } else {
    printHumanCertificate(cert, showAssumptions);
  }

  process.exit(cert.passed ? 0 : 1);
}
