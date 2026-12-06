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
import { Eff, type EffRunResult, type EffTraceEvent } from "sound-ts";
import {
  CLI_USAGE_TEXT,
  CliCapsShape,
  CliCheckOutcomeShape,
  CliCommandShape,
  CliDiagnosticShape,
  FormatShape,
  IoAckShape,
  IoChannelShape,
  NonEmptyTargetsShape,
  TargetFilesShape,
  formatVersionJson,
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
import {
  SPEC_LOCK_SCHEMA_VERSION,
  buildSpecLock,
  canonicalJsonString,
  compareSpecLock,
  envResidualKey,
  formatSpecLock,
  kernelResidualKey,
  parseSpecLock,
  readSpecLock,
  sha256Canonical,
  writeSpecLock,
  type LockedModuleSpec,
  type LockedResidualSet,
  type SpecLock,
  type SpecLockEvaluation,
  type SpecLockStatus,
} from "./spec-lock.ts";
import { checkOuterImports } from "./outer-imports.ts";
import {
  snapshotFiles,
  snapshotSource,
  walkFiles,
  type TsCstNode,
  type TsFileSnapshot,
  type TsParseError,
  type TsProjectSnapshot,
  type TsSpan,
} from "./snapshot.ts";

export {
  BASELINE_SCHEMA_VERSION,
  CLI_USAGE_TEXT,
  CliCapsShape,
  CliCheckOutcomeShape,
  CliCommandShape,
  CliDiagnosticShape,
  FormatShape,
  IoAckShape,
  IoChannelShape,
  NonEmptyTargetsShape,
  SPEC_LOCK_SCHEMA_VERSION,
  TargetFilesShape,
  buildGradeBaseline,
  buildSpecLock,
  canonicalJsonString,
  checkOuterImports,
  compareGradeBaseline,
  compareSpecLock,
  envResidualKey,
  formatGradeBaseline,
  formatSpecLock,
  formatVersionJson,
  kernelResidualKey,
  parseGradeBaseline,
  parseSpecLock,
  readGradeBaseline,
  readSpecLock,
  runCli,
  sha256Canonical,
  stratumRank,
  verdictRank,
  writeGradeBaseline,
  writeSpecLock,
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
  LockedModuleSpec,
  LockedResidualSet,
  NonEmptyTargets,
  OutputFormat,
  SpecLock,
  SpecLockEvaluation,
  SpecLockStatus,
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

export type OblVerdict = "PROVED" | "TESTED" | "SPARSE" | "VACUOUS" | "ABSTRACT_FAIL" | "REFUTED";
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
  readonly sparse: number;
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

export interface SpecItem {
  readonly kind: "contract" | "effect";
  readonly modName: string;
  readonly fnName: string;
  readonly detail: string;
}

export interface SpecCounts {
  readonly total: number;
  readonly contracts: number;
  readonly effects: number;
}

export interface CanonicalBrandSpec {
  readonly localName: string;
  readonly tag: string;
  readonly owner: string;
  readonly mode: "transparent" | "opaque";
  readonly carrier: string;
}

export interface CanonicalCapSpec {
  readonly capName: string;
  readonly argTy: string;
  readonly resTy: string;
}

export interface CanonicalResSpec {
  readonly resName: string;
  readonly argTy: string;
  readonly handleTy: string;
}

export interface CanonicalContractSpec {
  readonly fnName: string;
  readonly sig: string;
  readonly hasReq: boolean;
  readonly hasEns: boolean;
  readonly reqIr: string;
  readonly ensIr: string;
  readonly paramRefsIr: readonly string[];
  readonly retRefIr: string;
}

export interface CanonicalEffSpec {
  readonly fnName: string;
  readonly isBoundary: boolean;
  readonly params: readonly string[];
  readonly paramRefsIr: readonly string[];
  readonly retTy: string;
  readonly retRefIr: string;
  readonly allowedCaps: readonly string[];
  readonly allowedRes: readonly string[];
  readonly capSpecs: readonly CanonicalCapSpec[];
  readonly resSpecs: readonly CanonicalResSpec[];
  readonly allPurePublic: boolean;
}

export interface CanonicalModSpec {
  readonly modName: string;
  readonly depNames: readonly string[];
  readonly exports: readonly (readonly [string, string])[];
  readonly exportedShapes: readonly string[];
  readonly exportedSecrets: readonly string[];
  readonly brands: readonly CanonicalBrandSpec[];
  readonly secrets: readonly string[];
  readonly wrapGateTags: readonly string[];
  readonly contracts: readonly CanonicalContractSpec[];
  readonly effects: readonly CanonicalEffSpec[];
  readonly specReferencedExports?: readonly (readonly [string, string])[];
}

export interface CanonicalProjectSpec {
  readonly brands: readonly CanonicalBrandSpec[];
  readonly modules: readonly CanonicalModSpec[];
}

export interface SpecSurface {
  readonly counts: SpecCounts;
  readonly items: readonly SpecItem[];
  readonly canonical: CanonicalProjectSpec;
}

export interface DefectResidual {
  readonly kind: "refuted" | "vacuous" | "abstractFail" | "sparse";
  readonly stratum: TrustStratum;
  readonly modName: string;
  readonly oblKind: "ensures" | "callRequires" | "refinement";
  readonly fnName: string;
  readonly calleeMod?: string;
  readonly calleeName?: string;
  readonly detail: string;
  readonly trials: number;
  readonly valid: number;
  readonly span: { readonly line: number; readonly col: number };
  readonly abstractDetail?: string;
}

export interface KernelResidual {
  readonly modName: string;
  readonly kind: "ensures" | "callRequires" | "refinement";
  readonly fnName: string;
  readonly calleeMod?: string;
  readonly calleeName?: string;
  readonly verdict: "TESTED";
  readonly trials: number;
  readonly valid: number;
  readonly span: { readonly line: number; readonly col: number };
}

export interface EnvResidual {
  readonly kind: "capability" | "resource" | "outerBoundary";
  readonly name: string;
  readonly modules: readonly string[];
  readonly status: "external" | "unchecked" | "checked" | "violated";
  readonly detail: string;
}

export interface ResidualCounts {
  readonly defects: number;
  readonly vacuous: number;
  readonly sparse: number;
  readonly kernel: number;
  readonly env: number;
  readonly envChecked: number;
}

export interface ResidualChecklist {
  readonly counts: ResidualCounts;
  readonly defects: readonly DefectResidual[];
  readonly kernel: readonly KernelResidual[];
  readonly env: readonly EnvResidual[];
}

export interface SpecLockReport {
  readonly ok: boolean;
  readonly status: SpecLockStatus;
  readonly reReviewNeeded: boolean;
  readonly theorem: "linkedProject_proved_fiber_refactor_no_rereview" | null;
  readonly projectSpecHash: string;
  readonly lockedProjectSpecHash: string;
  readonly summary: string;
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
      readonly spec: SpecSurface;
      readonly residual: ResidualChecklist;
      readonly specLock?: SpecLockReport;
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
      readonly spec?: SpecSurface;
      readonly residual?: ResidualChecklist;
      readonly specLock?: SpecLockReport;
    };

export type KernelEvalResult =
  | { readonly ok: true; readonly value: unknown }
  | { readonly ok: false; readonly diagnostics?: readonly Diagnostic[]; readonly error?: string };

export type ScriptedEffResponse = EffRunResult<unknown>;

export type ScriptedEffHandler =
  | ScriptedEffResponse
  | {
      readonly cases: readonly { readonly arg: unknown; readonly response: ScriptedEffResponse }[];
      readonly default?: ScriptedEffResponse;
    };

export type KernelEffTraceEvent = EffTraceEvent;

export type KernelRunEffResult =
  | {
      readonly ok: true;
      readonly outcome: EffRunResult<unknown>;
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

export const CLI_VERSION: string =
  readPackageVersion(
    path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../package.json"),
  ) ?? "0.0.0";

export const CLI_VERSION_JSON: string = formatVersionJson(CLI_VERSION);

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
  return walkFiles(targets, (abs) => abs.endsWith(".sound.ts"));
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
      "sound-ts check <dir-or-file...> [--format text|json | --json] [--dump-ir] [--check-outer-imports] [--baseline <path>] [--write-baseline <path>] [--lock-spec <path>] [--write-lock <path>]",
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
  "lock-spec": { type: "string" },
  "write-lock": { type: "string" },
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
    return { cmd: "version", version: CLI_VERSION };
  }

  if (positionals.length === 0) {
    if (
      values.json ||
      values["dump-ir"] ||
      values["check-outer-imports"] ||
      values.format !== undefined ||
      values.baseline !== undefined ||
      values["write-baseline"] !== undefined ||
      values["lock-spec"] !== undefined ||
      values["write-lock"] !== undefined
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
    return { cmd: "version", version: CLI_VERSION };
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
  if (values["lock-spec"] !== undefined && values["lock-spec"].trim() === "") {
    return {
      cmd: "usageError",
      message: "Option --lock-spec requires a non-empty file path.",
    };
  }
  if (values["write-lock"] !== undefined && values["write-lock"].trim() === "") {
    return {
      cmd: "usageError",
      message: "Option --write-lock requires a non-empty file path.",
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
    lockSpecPath: values["lock-spec"],
    writeLockPath: values["write-lock"],
  };
}

const RESIDUAL_SECTION_MARKER = "\n\n// Residual Checklist Γ";

function formatResidualChecklistText(rc: ResidualChecklist): string {
  const lines: string[] = [
    "// Residual Checklist Γ (obligations & trust boundaries outside [P]):",
    `//   defects (must be 0 in CI): ${rc.counts.defects} item(s) (${rc.counts.vacuous} proved VACUOUS [S], ${rc.counts.sparse} SPARSE [T])`,
  ];
  for (const d of rc.defects) {
    const loc = d.span.line > 0 ? ` at ${d.span.line}:${d.span.col}` : "";
    lines.push(`//     - [${d.stratum} ${d.kind}] ${d.modName}.${d.fnName}${loc}: ${d.detail}`);
  }
  lines.push(`//   [T] Kernel residuals (undischarged by frameTool): ${rc.counts.kernel} item(s)`);
  for (const t of rc.kernel) {
    const desc =
      (t.kind === "callRequires" || t.kind === "refinement") && t.calleeMod && t.calleeName
        ? `${t.kind} ${t.fnName} -> ${t.calleeMod}.${t.calleeName}`
        : `${t.kind} ${t.fnName}`;
    const loc = t.span.line > 0 ? ` at ${t.span.line}:${t.span.col}` : "";
    lines.push(`//     - [T ${t.verdict}] ${t.modName}.${desc}${loc} (valid=${t.valid}/${t.trials})`);
  }
  lines.push(
    `//   [E] External & outer-caller obligations: ${rc.counts.env} total (${rc.counts.envChecked} statically checked, unproved)`,
  );
  for (const e of rc.env) {
    const modPart = e.modules.length > 0 ? ` (modules: ${e.modules.join(", ")})` : "";
    lines.push(`//     - [E ${e.kind}:${e.status}] ${e.name}${modPart}: ${e.detail}`);
  }
  return lines.join("\n");
}

function applyOuterImportsStatus(
  res: Extract<KernelCheckResult, { readonly ok: true }>,
  outerDiags: readonly Diagnostic[],
): Extract<KernelCheckResult, { readonly ok: true }> {
  const passed = outerDiags.length === 0;
  const newStatus: EnvResidual["status"] = passed ? "checked" : "violated";
  const newDetail = passed
    ? "Checked by --check-outer-imports static TS AST scan (0 violations; unproved outer scan)"
    : `Violated (${outerDiags.length} outer non-boundary import diagnostic(s))`;
  const env = res.residual.env.map((entry) =>
    entry.kind === "outerBoundary" && entry.name === "outer-boundary-imports"
      ? { ...entry, status: newStatus, detail: newDetail }
      : entry,
  );
  const envChecked = env.filter((e) => e.status === "checked").length;
  const residual: ResidualChecklist = {
    ...res.residual,
    counts: {
      ...res.residual.counts,
      envChecked,
    },
    env,
  };
  const markerIdx = res.manifest.indexOf(RESIDUAL_SECTION_MARKER);
  const prefix = markerIdx >= 0 ? res.manifest.slice(0, markerIdx) : res.manifest;
  const manifest = `${prefix}\n\n${formatResidualChecklistText(residual)}`;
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
        let specLockReport: SpecLockReport | undefined;
        if (req.lockSpecPath !== undefined) {
          const lock = readSpecLock(req.lockSpecPath);
          const evalRes = compareSpecLock(
            lock,
            finalRes.spec.canonical,
            finalRes.residual,
            finalRes.modules,
          );
          specLockReport = {
            ok: evalRes.ok,
            status: evalRes.status,
            reReviewNeeded: evalRes.reReviewNeeded,
            theorem: evalRes.theorem,
            projectSpecHash: evalRes.projectSpecHash,
            lockedProjectSpecHash: evalRes.lockedProjectSpecHash,
            summary: evalRes.summary,
          };
          if (evalRes.ok) {
            finalRes = {
              ...finalRes,
              specLock: specLockReport,
              manifest: `${finalRes.manifest}\n\n// SpecLock: ${evalRes.summary}`,
            };
          } else {
            finalRes = { ...finalRes, specLock: specLockReport };
            postDiags.push(...evalRes.diagnostics);
          }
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
        if (req.writeLockPath !== undefined) {
          if (finalRes.residual.defects.length > 0) {
            const defectDiags: Diagnostic[] = finalRes.residual.defects.map((d) => ({
              filePath: finalRes.modules.find((m) => m.modName === d.modName)?.filePath ?? "",
              code: "E_FIBER_DRIFT",
              message: `Cannot --write-lock while residual defect [${d.stratum} ${d.kind}] remains in '${d.modName}.${d.fnName}': ${d.detail}`,
              span: d.span.line > 0 ? d.span : { line: 1, col: 1 },
            }));
            const failedReport = { ...finalRes, ok: false as const, diagnostics: defectDiags };
            return {
              kind: "fail",
              error: undefined,
              diagnostics: defectDiags.map((d) => ({
                filePath: d.filePath,
                lineCol: `${d.span.line}:${d.span.col}`,
                code: d.code,
                message: d.message,
              })),
              jsonReport: JSON.stringify(failedReport, null, 2),
            };
          }
          writeSpecLock(req.writeLockPath, finalRes.spec.canonical, finalRes.residual);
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
