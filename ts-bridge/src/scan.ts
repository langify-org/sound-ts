// Read-only SoundTs scanner for local apps and arbitrary external TypeScript projects.
// NEVER writes or modifies files inside the scanned target directory (only uses os.tmpdir()).
import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as url from "node:url";
import {
  type ScanFileResult,
  type SoundProgram,
  createScanTsProgram,
  extractFileForScan,
} from "./extract.ts";

const THIS_DIR = path.dirname(url.fileURLToPath(import.meta.url));
const BRIDGE_DIR = path.resolve(THIS_DIR, "..");
const REPO_DIR = path.resolve(BRIDGE_DIR, "..");

const IGNORED_DIRS = new Set([
  "node_modules",
  "dist",
  ".git",
  "build",
  "coverage",
  ".turbo",
  ".next",
]);

function collectTsFiles(target: string): string[] {
  const abs = path.resolve(target);
  if (!fs.existsSync(abs)) {
    throw new Error(`Target path does not exist: ${abs}`);
  }
  const st = fs.statSync(abs);
  if (st.isFile()) {
    return [abs];
  }
  const results: string[] = [];
  function walk(dir: string): void {
    const entries = fs.readdirSync(dir, { withFileTypes: true });
    for (const ent of entries) {
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) {
        if (!IGNORED_DIRS.has(ent.name)) walk(full);
      } else if (
        ent.isFile() &&
        ent.name.endsWith(".ts") &&
        !ent.name.endsWith(".d.ts") &&
        !ent.name.endsWith(".test.ts") &&
        !ent.name.endsWith(".spec.ts") &&
        full !== path.resolve(BRIDGE_DIR, "src/runtime.ts")
      ) {
        results.push(full);
      }
    }
  }
  walk(abs);
  return results.sort();
}

interface BatchDiagnostic {
  code: string;
  declKind: string;
  declName: string;
  span?: { file: string; line: number; col: number } | null;
  message: string;
}

interface BatchLintResp {
  id: string;
  checked: boolean;
  diagnostics: BatchDiagnostic[];
}

function runLeanLintBatch(
  items: { id: string; program: SoundProgram }[],
): Map<string, BatchLintResp> {
  if (items.length === 0) return new Map();
  const reqs = items.map((it) => ({
    id: it.id,
    kind: "lint",
    program: it.program,
  }));
  const tmpFile = path.join(os.tmpdir(), `sound-ts-scan-${process.pid}-${Date.now()}.json`);
  fs.writeFileSync(tmpFile, JSON.stringify(reqs), "utf8");
  try {
    const stdout = execFileSync(
      "lake",
      ["env", "lean", "--run", "Main.lean", "batch", tmpFile],
      { cwd: REPO_DIR, encoding: "utf8", maxBuffer: 32 * 1024 * 1024 },
    );
    const parsed = JSON.parse(stdout.trim()) as BatchLintResp[];
    const map = new Map<string, BatchLintResp>();
    for (const r of parsed) {
      map.set(r.id, r);
    }
    return map;
  } finally {
    fs.rmSync(tmpFile, { force: true });
  }
}

export interface ScanSummary {
  targetDir: string;
  filesScanned: number;
  filesClean: number;
  verifiedDeclsCount: number;
  violationDeclsCount: number;
  unsupportedCount: number;
  totalDiagnostics: number;
  perFile: {
    relPath: string;
    checked: boolean;
    targetDeclsCount: number;
    cleanDecls: string[];
    diagnostics: BatchDiagnostic[];
    unsupported: ScanFileResult["unsupported"];
  }[];
}

export function runReadOnlyScan(targetInput: string): ScanSummary {
  const targetDir = path.resolve(process.cwd(), targetInput);
  const tsFiles = collectTsFiles(targetDir);
  if (tsFiles.length === 0) {
    throw new Error(`No inspectable .ts files found under: ${targetDir}`);
  }
  const baseDir = fs.statSync(targetDir).isDirectory() ? targetDir : path.dirname(targetDir);
  const { program, checker } = createScanTsProgram(tsFiles, baseDir);

  const scanResults: ScanFileResult[] = tsFiles.map((f) => extractFileForScan(f, program, checker));
  const lintItems: { id: string; program: SoundProgram }[] = [];
  for (let i = 0; i < scanResults.length; i++) {
    const sr = scanResults[i]!;
    lintItems.push({ id: `f:${i}`, program: sr.program });
  }
  const respMap = runLeanLintBatch(lintItems);

  let filesClean = 0;
  let verifiedDeclsCount = 0;
  let violationDeclsCount = 0;
  let unsupportedCount = 0;
  let totalDiagnostics = 0;
  const perFile: ScanSummary["perFile"] = [];

  for (let i = 0; i < scanResults.length; i++) {
    const sr = scanResults[i]!;
    const resp = respMap.get(`f:${i}`)!;
    const relPath = fs.statSync(targetDir).isDirectory()
      ? path.relative(targetDir, sr.file)
      : path.basename(sr.file);

    const targetSchemas = sr.program.schemas.filter((s) => s.span?.file === sr.file);
    const targetFfis = sr.program.ffis.filter((d) => d.span?.file === sr.file);
    const targetFuncs = sr.program.funcs.filter((fn) => fn.span?.file === sr.file);
    const allTargetNames = [
      ...targetSchemas.map((s) => `schema:${s.name}`),
      ...targetFfis.map((d) => `ffi:${d.name}`),
      ...targetFuncs.map((fn) => `func:${fn.name}`),
    ];

    const targetDiags = resp.diagnostics.filter(
      (d) => !d.span || path.resolve(d.span.file) === sr.file,
    );
    const badDeclKeys = new Set(targetDiags.map((d) => `${d.declKind}:${d.declName}`));
    const cleanDecls = allTargetNames.filter((k) => !badDeclKeys.has(k));

    if (targetDiags.length === 0 && sr.unsupported.length === 0) {
      filesClean++;
    }
    verifiedDeclsCount += cleanDecls.length;
    violationDeclsCount += badDeclKeys.size;
    unsupportedCount += sr.unsupported.length;
    totalDiagnostics += targetDiags.length;

    perFile.push({
      relPath,
      checked: targetDiags.length === 0,
      targetDeclsCount: allTargetNames.length,
      cleanDecls,
      diagnostics: targetDiags,
      unsupported: sr.unsupported,
    });
  }

  return {
    targetDir,
    filesScanned: tsFiles.length,
    filesClean,
    verifiedDeclsCount,
    violationDeclsCount,
    unsupportedCount,
    totalDiagnostics,
    perFile,
  };
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const args = process.argv.slice(2);
  const strictMode = args.includes("--strict");
  const jsonMode = args.includes("--json");
  const targetArg = args.find((a) => !a.startsWith("--"));

  if (!targetArg) {
    console.error("Usage: node src/scan.ts <dir-or-file> [--strict] [--json]");
    process.exit(2);
  }

  const summary = runReadOnlyScan(targetArg);
  if (jsonMode) {
    console.log(JSON.stringify(summary, null, 2));
  } else {
    console.log(`=== SoundTs Read-Only Audit: ${summary.targetDir} ===`);
    for (const f of summary.perFile) {
      const status = f.checked && f.unsupported.length === 0
        ? "CLEAN"
        : f.checked
          ? "PARTIAL_VERIFIED"
          : "VIOLATIONS";
      console.log(
        `[${status}] ${f.relPath} (verified=${f.cleanDecls.length}/${f.targetDeclsCount}, diags=${f.diagnostics.length}, unsupported=${f.unsupported.length})`,
      );
      for (const c of f.cleanDecls) {
        console.log(`  + Verified Clean: ${c}`);
      }
      for (const d of f.diagnostics) {
        const loc = d.span ? `${path.basename(d.span.file)}:${d.span.line}:${d.span.col}` : f.relPath;
        console.log(`  ! [${d.code}] ${d.declKind} ${d.declName} @ ${loc} — ${d.message}`);
      }
      for (const u of f.unsupported) {
        console.log(`  ~ [Boundary/Unsupported] ${u.declKind} ${u.name} @ ${path.basename(u.span.file)}:${u.span.line}:${u.span.col} — ${u.reason}`);
      }
    }
    console.log("--- Scan Summary ---");
    console.log(`Files scanned       : ${summary.filesScanned}`);
    console.log(`Files 100% clean    : ${summary.filesClean}`);
    console.log(`Verified decls      : ${summary.verifiedDeclsCount}`);
    console.log(`Violating decls     : ${summary.violationDeclsCount} (${summary.totalDiagnostics} diagnostics)`);
    console.log(`Unsupported boundary: ${summary.unsupportedCount}`);
  }

  if (strictMode && summary.totalDiagnostics > 0) {
    process.exit(1);
  }
}
