#!/usr/bin/env node
// SoundTS CLI & Lean Kernel Bridge
// Snapshots `*.sound.ts` files syntactically via `snapshot.ts` and delegates 100% of CST extraction,
// typechecking, 2-bit policy enforcement, wrap-gate reporting, and eval to `sound-ts-kernel`.

import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { createRequire } from "node:module";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { Eff } from "sound-ts";
import {
  CLI_USAGE_TEXT,
  CLI_VERSION_JSON,
  CliCapsShape,
  CliCheckOutcomeShape,
  CliCommandShape,
  CliDiagnosticShape,
  FormatShape,
  IoAckShape,
  IoChannelShape,
  NonEmptyTargetsShape,
  TargetFilesShape,
  runCli,
  type CliCaps,
  type CliCheckOutcome,
  type CliCommand,
  type CliDiagnostic,
  type CliOutcomeKind,
  type ExitCode,
  type IoChannel,
  type IoMsg,
  type KernelReq,
  type NonEmptyTargets,
  type OutputFormat,
  type TargetFiles,
} from "./cli.sound.ts";
import {
  BASELINE_SCHEMA_VERSION,
  buildGradeBaseline,
  compareGradeBaseline,
  formatGradeBaseline,
  parseGradeBaseline,
  readGradeBaseline,
  stratumRank,
  verdictRank,
  writeGradeBaseline,
  type GradeBaseline,
} from "./baseline.ts";
import { checkOuterImports } from "./outer-imports.ts";
import {
  snapshotFiles,
  snapshotSource,
  type TsCstNode,
  type TsFileSnapshot,
  type TsParseError,
  type TsProjectSnapshot,
  type TsSpan,
} from "./snapshot.ts";

export {
  BASELINE_SCHEMA_VERSION,
  CLI_USAGE_TEXT,
  CLI_VERSION_JSON,
  CliCapsShape,
  CliCheckOutcomeShape,
  CliCommandShape,
  CliDiagnosticShape,
  FormatShape,
  IoAckShape,
  IoChannelShape,
  NonEmptyTargetsShape,
  TargetFilesShape,
  buildGradeBaseline,
  checkOuterImports,
  compareGradeBaseline,
  formatGradeBaseline,
  parseGradeBaseline,
  readGradeBaseline,
  runCli,
  stratumRank,
  verdictRank,
  writeGradeBaseline,
};
export type {
  CliCaps,
  CliCheckOutcome,
  CliCommand,
  CliDiagnostic,
  CliOutcomeKind,
  ExitCode,
  GradeBaseline,
  IoChannel,
  IoMsg,
  KernelReq,
  NonEmptyTargets,
  OutputFormat,
  TargetFiles,
  TsCstNode,
  TsFileSnapshot,
  TsParseError,
  TsProjectSnapshot,
  TsSpan,
};

export interface Diagnostic {
  readonly filePath: string;
  readonly code: string;
  readonly message: string;
  readonly span: { readonly line: number; readonly col: number };
}

export interface WrapGateManifest {
  readonly ownerMod: string;
  readonly tag: string;
  readonly envTys: readonly string[];
  readonly expr: string;
}

export interface BrandManifest {
  readonly name: string;
  readonly tag: string;
  readonly ownerMod: string;
  readonly mode: "transparent" | "opaque";
  readonly carrier: string;
}

export type OblVerdict = "PROVED" | "TESTED" | "VACUOUS" | "ABSTRACT_FAIL" | "REFUTED";
export type TrustStratum = "[P]" | "[S]" | "[T]" | "[E]";

export interface ContractManifest {
  readonly fnName: string;
  readonly sig: string;
  readonly hasReq: boolean;
  readonly hasEns: boolean;
  readonly reqExpr?: string;
  readonly ensExpr?: string;
}

export interface EffFnManifest {
  readonly fnName: string;
  readonly isBoundary: boolean;
  readonly params: readonly (readonly [string, string])[];
  readonly retTy: string;
  readonly allowedCaps: readonly string[];
  readonly allowedRes: readonly string[];
  readonly obsCaps: readonly string[];
  readonly obsRes: readonly string[];
  readonly secretCaps: readonly string[];
  readonly secretRes: readonly string[];
  readonly allPurePublic: boolean;
  readonly stratum: TrustStratum;
}

export interface OblReport {
  readonly kind: "ensures" | "callRequires" | "refinement";
  readonly fnName: string;
  readonly calleeMod?: string;
  readonly calleeName?: string;
  readonly verdict: OblVerdict;
  readonly stratum: TrustStratum;
  readonly frameCertified?: boolean;
  readonly trials: number;
  readonly valid: number;
  readonly span: { readonly line: number; readonly col: number };
  readonly counterexample?: string;
  readonly abstractDetail?: string;
}

export interface ClaimDep {
  readonly modName: string;
  readonly fnName: string;
  readonly stratum: TrustStratum;
}

export interface ClaimReport {
  readonly fnName: string;
  readonly isEffect: boolean;
  readonly localVerdict: OblVerdict;
  readonly localStratum: TrustStratum;
  readonly verdict: OblVerdict;
  readonly stratum: TrustStratum;
  readonly frameCertified?: boolean;
  readonly oblCount: number;
  readonly deps: readonly ClaimDep[];
}

export interface ClaimCounts {
  readonly proved: number;
  readonly tested: number;
  readonly vacuous: number;
  readonly refuted: number;
}

export type ExportKind = "boundary" | "internal" | "value";

export interface ModuleManifest {
  readonly modName: string;
  readonly filePath: string;
  readonly deps: readonly string[];
  readonly exports: readonly (readonly [string, string])[];
  readonly exportKinds: Readonly<Record<string, ExportKind>>;
  readonly shapes: readonly string[];
  readonly exportedSecrets?: readonly string[];
  readonly brands: readonly BrandManifest[];
  readonly secrets: readonly string[];
  readonly wrapGates: readonly WrapGateManifest[];
  readonly grade: OblVerdict;
  readonly stratum: TrustStratum;
  readonly claimCounts: ClaimCounts;
  readonly claims: readonly ClaimReport[];
  readonly contracts: readonly ContractManifest[];
  readonly effects: readonly EffFnManifest[];
  readonly obligations: readonly OblReport[];
}

export interface KernelVersionResult {
  readonly version: string;
  readonly schemaVersion: number;
}

export interface KernelCheckOptions {
  readonly kernelBin?: string;
  readonly dumpIr?: boolean;
}

export interface SpecResidual {
  readonly kind: "contract" | "effect" | "vacuous";
  readonly modName: string;
  readonly fnName: string;
  readonly detail: string;
  readonly defect?: "vacuous";
  readonly span?: { readonly line: number; readonly col: number };
}

export interface TestingResidual {
  readonly modName: string;
  readonly kind: "ensures" | "callRequires" | "refinement";
  readonly fnName: string;
  readonly calleeMod?: string;
  readonly calleeName?: string;
  readonly verdict: "TESTED" | "ABSTRACT_FAIL";
  readonly trials: number;
  readonly valid: number;
  readonly span: { readonly line: number; readonly col: number };
  readonly abstractDetail?: string;
}

export interface ExternalResidual {
  readonly kind: "capability" | "resource" | "outerBoundary";
  readonly name: string;
  readonly modules: readonly string[];
  readonly status: "external" | "unchecked" | "discharged" | "violated";
  readonly detail: string;
}

export interface ResidualCounts {
  readonly spec: number;
  readonly specVacuous: number;
  readonly testing: number;
  readonly external: number;
  readonly externalActive: number;
}

export interface ResidualChecklist {
  readonly counts: ResidualCounts;
  readonly spec: readonly SpecResidual[];
  readonly testing: readonly TestingResidual[];
  readonly external: readonly ExternalResidual[];
}

export type KernelCheckResult =
  | {
      readonly schemaVersion: number;
      readonly kernelVersion: string;
      readonly ok: true;
      readonly modules: readonly ModuleManifest[];
      readonly totalWrapGates: number;
      readonly manifest: string;
      readonly refuted: readonly OblReport[];
      readonly abstractFailures: readonly OblReport[];
      readonly residual: ResidualChecklist;
    }
  | {
      readonly schemaVersion?: number;
      readonly kernelVersion?: string;
      readonly ok: false;
      readonly diagnostics?: readonly Diagnostic[];
      readonly error?: string;
      readonly modules?: readonly ModuleManifest[];
      readonly totalWrapGates?: number;
      readonly manifest?: string;
      readonly refuted?: readonly OblReport[];
      readonly abstractFailures?: readonly OblReport[];
      readonly residual?: ResidualChecklist;
    };

export type KernelEvalResult =
  | { readonly ok: true; readonly value: unknown }
  | { readonly ok: false; readonly diagnostics?: readonly Diagnostic[]; readonly error?: string };

export type ScriptedEffResponse =
  | { readonly kind: "ok"; readonly value: unknown }
  | { readonly kind: "err"; readonly reason: string };

export type ScriptedEffHandler =
  | ScriptedEffResponse
  | {
      readonly cases: readonly { readonly arg: unknown; readonly response: ScriptedEffResponse }[];
      readonly default?: ScriptedEffResponse;
    };

export type KernelEffTraceEvent =
  | { readonly kind: "ext"; readonly name: string; readonly arg: unknown; readonly resp: unknown }
  | { readonly kind: "acquire"; readonly resource: string; readonly handle: unknown }
  | { readonly kind: "release"; readonly resource: string; readonly handle: unknown };

export type KernelRunEffResult =
  | {
      readonly ok: true;
      readonly outcome:
        | { readonly kind: "ok"; readonly value: unknown }
        | { readonly kind: "err"; readonly reason: string };
      readonly trace: readonly KernelEffTraceEvent[];
    }
  | { readonly ok: false; readonly diagnostics?: readonly Diagnostic[]; readonly error?: string };

// Tagged JS <-> JSON value codec matching `SoundTs/Cli/Oracle.lean` (for differential testing).
export function encodeJsValue(val: unknown): unknown {
  if (val === undefined) return { $soundts: "undefined" };
  if (typeof val === "bigint") return { $soundts: "bigint", v: val.toString() };
  if (val === null || typeof val !== "object") return val;
  if (Array.isArray(val)) return val.map(encodeJsValue);
  const out: Record<string, unknown> = {};
  for (const [k, v] of Object.entries(val as Record<string, unknown>)) {
    out[k] = encodeJsValue(v);
  }
  return out;
}

export function decodeKernelValue(val: unknown): unknown {
  if (val === null || typeof val !== "object") return val;
  if (Array.isArray(val)) return val.map(decodeKernelValue);
  const rec = val as Record<string, unknown>;
  const keys = Object.keys(rec);
  if (keys.length === 1 && rec["$soundts"] === "undefined") return undefined;
  if (keys.length === 2 && rec["$soundts"] === "bigint" && typeof rec["v"] === "string") {
    return BigInt(rec["v"]);
  }
  const out: Record<string, unknown> = {};
  for (const [k, v] of Object.entries(rec)) {
    out[k] = decodeKernelValue(v);
  }
  return out;
}

function readPackageVersion(pkgJsonPath: string): string | undefined {
  try {
    const parsed = JSON.parse(fs.readFileSync(pkgJsonPath, "utf8")) as {
      readonly version?: unknown;
    };
    return typeof parsed.version === "string" ? parsed.version : undefined;
  } catch {
    return undefined;
  }
}

export function findKernelBin(): string {
  const fromEnv = process.env["SOUND_TS_KERNEL"];
  if (fromEnv && fs.existsSync(fromEnv)) return fromEnv;

  const here = path.dirname(fileURLToPath(import.meta.url));
  const cliVersion = readPackageVersion(path.resolve(here, "../package.json"));
  const pkgName = `@sound-ts/kernel-${process.platform}-${process.arch}`;
  const binName = process.platform === "win32" ? "sound-ts-kernel.exe" : "sound-ts-kernel";

  const req = createRequire(import.meta.url);
  let kernelPkgJson: string | undefined;
  try {
    kernelPkgJson = req.resolve(`${pkgName}/package.json`);
  } catch {
    kernelPkgJson = undefined;
  }
  if (kernelPkgJson !== undefined) {
    const kernelPkgVersion = readPackageVersion(kernelPkgJson);
    if (
      cliVersion !== undefined &&
      kernelPkgVersion !== undefined &&
      kernelPkgVersion !== cliVersion
    ) {
      throw new Error(
        `Version mismatch between @sound-ts/cli (${cliVersion}) and ${pkgName} (${kernelPkgVersion}). Install matching versions or set SOUND_TS_KERNEL.`,
      );
    }
    const packagedBin = path.join(path.dirname(kernelPkgJson), "bin", binName);
    if (fs.existsSync(packagedBin)) return packagedBin;
  }

  const candidates = [
    path.resolve(here, "../../../.lake/build/bin", binName),
    path.resolve(process.cwd(), ".lake/build/bin", binName),
  ];
  for (const c of candidates) {
    if (fs.existsSync(c)) return c;
  }
  throw new Error(
    `sound-ts-kernel binary not found. Install optional package '${pkgName}', set SOUND_TS_KERNEL, or run \`lake build\`.`,
  );
}

function invokeKernel<T>(payload: unknown, kernelBin?: string): T {
  const bin = kernelBin ?? findKernelBin();
  const res = spawnSync(bin, [], {
    input: JSON.stringify(payload),
    encoding: "utf8",
    maxBuffer: 32 * 1024 * 1024,
  });
  if (res.error) throw res.error;
  if (res.status !== 0) {
    throw new Error(`sound-ts-kernel exited with ${res.status}: ${res.stderr}`);
  }
  return JSON.parse(res.stdout.trim()) as T;
}

export function runKernelVersion(kernelBin?: string): KernelVersionResult {
  return invokeKernel<KernelVersionResult>({ kind: "version" }, kernelBin);
}

export function runKernelCheck(
  project: TsProjectSnapshot,
  optionsOrBin?: string | KernelCheckOptions,
): KernelCheckResult {
  const kernelBin = typeof optionsOrBin === "string" ? optionsOrBin : optionsOrBin?.kernelBin;
  const dumpIr =
    typeof optionsOrBin === "object" && optionsOrBin !== null
      ? (optionsOrBin.dumpIr ?? false)
      : false;
  return invokeKernel<KernelCheckResult>(
    { kind: "check", project, ...(dumpIr ? { dumpIr: true } : {}) },
    kernelBin,
  );
}

export function runKernelEval(
  project: TsProjectSnapshot,
  rootMod: string,
  exportName: string,
  jsArgs: readonly unknown[] = [],
  kernelBin?: string,
): KernelEvalResult {
  const res = invokeKernel<KernelEvalResult>(
    { kind: "eval", project, rootMod, exportName, args: jsArgs.map(encodeJsValue) },
    kernelBin,
  );
  return res.ok ? { ok: true, value: decodeKernelValue(res.value) } : res;
}

function encodeScriptedResp(r: ScriptedEffResponse): unknown {
  return r.kind === "ok"
    ? { kind: "ok", value: encodeJsValue(r.value) }
    : { kind: "err", reason: r.reason };
}

function encodeScriptedHandlers(
  handlers: Readonly<Record<string, ScriptedEffHandler>>,
): Record<string, unknown> {
  const out: Record<string, unknown> = {};
  for (const [k, h] of Object.entries(handlers)) {
    if ("cases" in h) {
      out[k] = {
        cases: h.cases.map((c) => ({
          arg: encodeJsValue(c.arg),
          response: encodeScriptedResp(c.response),
        })),
        ...(h.default ? { default: encodeScriptedResp(h.default) } : {}),
      };
    } else {
      out[k] = encodeScriptedResp(h);
    }
  }
  return out;
}

function decodeEffTraceEvent(ev: KernelEffTraceEvent): KernelEffTraceEvent {
  switch (ev.kind) {
    case "ext":
      return {
        kind: "ext",
        name: ev.name,
        arg: decodeKernelValue(ev.arg),
        resp: decodeKernelValue(ev.resp),
      };
    case "acquire":
      return {
        kind: "acquire",
        resource: ev.resource,
        handle: decodeKernelValue(ev.handle),
      };
    case "release":
      return {
        kind: "release",
        resource: ev.resource,
        handle: decodeKernelValue(ev.handle),
      };
  }
}

export function runKernelEff(
  project: TsProjectSnapshot,
  rootMod: string,
  fnName: string,
  jsArgs: readonly unknown[] = [],
  extHandlers: Readonly<Record<string, ScriptedEffHandler>> = {},
  resHandlers: Readonly<Record<string, ScriptedEffHandler>> = {},
  kernelBin?: string,
): KernelRunEffResult {
  const res = invokeKernel<KernelRunEffResult>(
    {
      kind: "runEff",
      project,
      rootMod,
      fnName,
      args: jsArgs.map(encodeJsValue),
      extHandlers: encodeScriptedHandlers(extHandlers),
      resHandlers: encodeScriptedHandlers(resHandlers),
    },
    kernelBin,
  );
  if (!res.ok) return res;
  const outcome =
    res.outcome.kind === "ok"
      ? ({ kind: "ok", value: decodeKernelValue(res.outcome.value) } as const)
      : res.outcome;
  return {
    ok: true,
    outcome,
    trace: res.trace.map(decodeEffTraceEvent),
  };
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

export function snapshotProjectFromFiles(
  rootDir: string,
  absFiles: readonly string[],
): TsProjectSnapshot {
  return snapshotFiles(
    rootDir,
    absFiles.filter((f) => f.endsWith(".sound.ts")),
  );
}

export function snapshotSources(files: Readonly<Record<string, string>>): TsProjectSnapshot {
  const snapshots = Object.entries(files)
    .filter(([relPath]) => relPath.endsWith(".sound.ts"))
    .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
    .map(([relPath, code]) => snapshotSource(relPath, code));
  return { files: snapshots };
}

export function checkSources(
  files: Readonly<Record<string, string>>,
  optionsOrBin?: string | KernelCheckOptions,
): KernelCheckResult {
  return runKernelCheck(snapshotSources(files), optionsOrBin);
}

export const CLI_COMMANDS = {
  check: {
    summary: "Typecheck and formally verify SoundTS '*.sound.ts' modules",
    usage:
      "sound-ts check <dir-or-file...> [--format text|json | --json] [--dump-ir] [--check-outer-imports] [--baseline <path>] [--write-baseline <path>]",
  },
  help: {
    summary: "Show CLI usage information",
    usage: "sound-ts help",
  },
  version: {
    summary: "Show CLI and kernel schema version JSON",
    usage: "sound-ts --version",
  },
} as const;

export type CliCommandName = keyof typeof CLI_COMMANDS;

export const CLI_FORMATS = ["text", "json"] as const;

export const CLI_OPTIONS = {
  help: { type: "boolean", short: "h", default: false },
  version: { type: "boolean", short: "V", default: false },
  json: { type: "boolean", default: false },
  "dump-ir": { type: "boolean", default: false },
  "check-outer-imports": { type: "boolean", default: false },
  format: { type: "string", short: "f" },
  baseline: { type: "string" },
  "write-baseline": { type: "string" },
} as const;

function isOutputFormat(value: string): value is OutputFormat {
  return (CLI_FORMATS as readonly string[]).includes(value);
}

export function parseCliArgv(argv: readonly string[]): CliCommand {
  let parsed: ReturnType<
    typeof parseArgs<{
      readonly options: typeof CLI_OPTIONS;
      readonly allowPositionals: true;
      readonly strict: true;
    }>
  >;
  try {
    parsed = parseArgs({
      args: [...argv],
      options: CLI_OPTIONS,
      allowPositionals: true,
      strict: true,
    });
  } catch (err) {
    const message = err instanceof Error ? err.message : String(err);
    return { cmd: "usageError", message };
  }

  const { values, positionals } = parsed;
  if (values.help) {
    return { cmd: "help" };
  }
  if (values.version) {
    return { cmd: "version" };
  }

  if (positionals.length === 0) {
    if (
      values.json ||
      values["dump-ir"] ||
      values["check-outer-imports"] ||
      values.format !== undefined ||
      values.baseline !== undefined ||
      values["write-baseline"] !== undefined
    ) {
      return {
        cmd: "usageError",
        message: "Missing subcommand. Expected one of: check, help, version.",
      };
    }
    return { cmd: "help" };
  }

  const subcmd = positionals[0]!;
  if (!Object.hasOwn(CLI_COMMANDS, subcmd)) {
    return { cmd: "usageError", message: `Unknown subcommand '${subcmd}'.` };
  }

  const commandName = subcmd as CliCommandName;
  if (commandName === "help") {
    return { cmd: "help" };
  }
  if (commandName === "version") {
    return { cmd: "version" };
  }

  let format: OutputFormat = values.json ? "json" : "text";
  if (values.format !== undefined) {
    if (!isOutputFormat(values.format)) {
      return {
        cmd: "usageError",
        message: `Invalid --format '${values.format}'. Expected one of: ${CLI_FORMATS.join(", ")}.`,
      };
    }
    if (values.json && values.format !== "json") {
      return {
        cmd: "usageError",
        message: `Conflicting output flags: --json cannot be combined with --format ${values.format}.`,
      };
    }
    format = values.format;
  }

  if (values.baseline !== undefined && values.baseline.trim() === "") {
    return {
      cmd: "usageError",
      message: "Option --baseline requires a non-empty file path.",
    };
  }
  if (values["write-baseline"] !== undefined && values["write-baseline"].trim() === "") {
    return {
      cmd: "usageError",
      message: "Option --write-baseline requires a non-empty file path.",
    };
  }

  const targets = positionals.slice(1);
  if (targets.length === 0) {
    return {
      cmd: "usageError",
      message: "Provide at least one '*.sound.ts' file or directory.",
    };
  }

  return {
    cmd: "check",
    format,
    targets,
    dumpIr: values["dump-ir"],
    checkOuterImports: values["check-outer-imports"],
    baselinePath: values.baseline,
    writeBaselinePath: values["write-baseline"],
  };
}

function applyOuterImportsStatus(
  res: Extract<KernelCheckResult, { readonly ok: true }>,
  outerDiags: readonly Diagnostic[],
): Extract<KernelCheckResult, { readonly ok: true }> {
  const passed = outerDiags.length === 0;
  const newStatus: ExternalResidual["status"] = passed ? "discharged" : "violated";
  const newDetail = passed
    ? "Discharged by --check-outer-imports (0 outer non-boundary import violations)"
    : `Violated (${outerDiags.length} outer non-boundary import diagnostic(s))`;
  const external = res.residual.external.map((entry) =>
    entry.kind === "outerBoundary" && entry.name === "outer-boundary-imports"
      ? { ...entry, status: newStatus, detail: newDetail }
      : entry,
  );
  const externalActive = external.filter((e) => e.status !== "discharged").length;
  const residual: ResidualChecklist = {
    ...res.residual,
    counts: {
      ...res.residual.counts,
      externalActive,
    },
    external,
  };
  const manifest = res.manifest
    .replace(
      `//   [E] External & outer-caller obligations: ${res.residual.counts.externalActive} active / ${res.residual.counts.external} total`,
      `//   [E] External & outer-caller obligations: ${externalActive} active / ${res.residual.counts.external} total`,
    )
    .replace(
      /\/\/     - \[E outerBoundary:unchecked\] outer-boundary-imports: .*/,
      `//     - [E outerBoundary:${newStatus}] outer-boundary-imports: ${newDetail}`,
    );
  return { ...res, residual, manifest };
}

export async function main(argv: readonly string[]): Promise<number> {
  const command = parseCliArgv(argv);
  const liveCaps: CliCaps = {
    fs: Eff.capability("fs", TargetFilesShape, (target) => collectSoundFiles([target])),
    kernel: Eff.capability("kernel", CliCheckOutcomeShape, (req): CliCheckOutcome => {
      const files = [...new Set(req.fileGroups.flat())].sort();
      const resolvedRoot = path.resolve(req.rootTarget);
      const rootDir = fs.statSync(resolvedRoot).isDirectory()
        ? resolvedRoot
        : path.dirname(resolvedRoot);
      const res = runKernelCheck(snapshotProjectFromFiles(rootDir, files), {
        dumpIr: req.dumpIr,
      });
      if (res.ok) {
        let finalRes = res;
        const postDiags: Diagnostic[] = [];
        if (req.checkOuterImports) {
          const outerDiags = checkOuterImports(rootDir, res.modules);
          finalRes = applyOuterImportsStatus(finalRes, outerDiags);
          postDiags.push(...outerDiags);
        }
        if (req.baselinePath !== undefined) {
          const baseline = readGradeBaseline(req.baselinePath);
          postDiags.push(...compareGradeBaseline(baseline, finalRes.modules));
        }
        if (postDiags.length > 0) {
          const failedReport = { ...finalRes, ok: false as const, diagnostics: postDiags };
          const diagnostics: CliDiagnostic[] = postDiags.map((d) => ({
            filePath: d.filePath,
            lineCol: `${d.span.line}:${d.span.col}`,
            code: d.code,
            message: d.message,
          }));
          return {
            kind: "fail",
            error: undefined,
            diagnostics,
            jsonReport: JSON.stringify(failedReport, null, 2),
          };
        }
        if (req.writeBaselinePath !== undefined) {
          writeGradeBaseline(req.writeBaselinePath, finalRes.modules);
        }
        return {
          kind: "ok",
          manifest: finalRes.manifest,
          jsonReport: JSON.stringify(finalRes, null, 2),
        };
      }
      const diagnostics: CliDiagnostic[] = (res.diagnostics ?? []).map((d) => ({
        filePath: d.filePath,
        lineCol: `${d.span.line}:${d.span.col}`,
        code: d.code,
        message: d.message,
      }));
      return {
        kind: "fail",
        error: res.error,
        diagnostics,
        jsonReport: JSON.stringify(res, null, 2),
      };
    }),
    io: Eff.capability("io", IoAckShape, (msg) => {
      if (msg.channel === "stdout") {
        console.log(msg.text);
      } else {
        console.error(msg.text);
      }
      return "ok";
    }),
  };

  const outcome = await Eff.run(runCli(command, liveCaps));
  if (outcome.kind === "err") {
    console.error(`ERROR: ${outcome.reason}`);
    return 1;
  }
  return Number(outcome.value);
}

function canonicalPath(p: string): string {
  try {
    return fs.realpathSync(p);
  } catch {
    return path.resolve(p);
  }
}

const isEntrypoint =
  process.argv[1] !== undefined &&
  canonicalPath(process.argv[1]) === canonicalPath(fileURLToPath(import.meta.url));

if (isEntrypoint) {
  process.exitCode = await main(process.argv.slice(2));
}
