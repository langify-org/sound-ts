#!/usr/bin/env node
// SoundTS v0.1 CLI & Lean Kernel Bridge
// Parses `*.sound.ts` files syntactically via `parser.ts` and delegates 100% of typechecking,
// policy enforcement, residual gate extraction, eval, and value validation to `sound-ts-kernel`.

import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { collectSoundFiles, parseProjectFromFiles, parseSoundFile, type RawProject } from "./parser.ts";

export interface Diagnostic {
  readonly filePath: string;
  readonly code: string;
  readonly message: string;
  readonly span: { readonly line: number; readonly col: number };
}

export interface GateManifest {
  readonly ownerMod: string;
  readonly tag: string;
  readonly kind: string;
  readonly envTys: readonly string[];
  readonly expr: string;
}

export interface BrandManifest {
  readonly name: string;
  readonly tag: string;
  readonly ownerMod: string;
  readonly carrier: string;
  readonly pred: string;
}

export interface ModuleManifest {
  readonly modName: string;
  readonly filePath: string;
  readonly deps: readonly string[];
  readonly exports: readonly (readonly [string, string])[];
  readonly brands: readonly BrandManifest[];
  readonly secrets: readonly string[];
  readonly localResidual: readonly GateManifest[];
  readonly transResidual: readonly GateManifest[];
}

export type KernelCheckResult =
  | {
      readonly ok: true;
      readonly modules: readonly ModuleManifest[];
      readonly totalResidual: number;
      readonly manifest: string;
    }
  | {
      readonly ok: false;
      readonly diagnostics?: readonly Diagnostic[];
      readonly error?: string;
    };

export type KernelEvalResult =
  | { readonly ok: true; readonly value: unknown }
  | { readonly ok: false; readonly diagnostics?: readonly Diagnostic[]; readonly error?: string };

export type KernelValidateResult =
  | { readonly ok: true; readonly valid: boolean; readonly stage: string }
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

export function findKernelBin(): string {
  const fromEnv = process.env["SOUND_TS_KERNEL"];
  if (fromEnv && fs.existsSync(fromEnv)) return fromEnv;
  const here = path.dirname(fileURLToPath(import.meta.url));
  const candidates = [
    path.resolve(here, "../../../.lake/build/bin/sound-ts-kernel"),
    path.resolve(process.cwd(), ".lake/build/bin/sound-ts-kernel"),
  ];
  for (const c of candidates) {
    if (fs.existsSync(c)) return c;
  }
  throw new Error(`sound-ts-kernel binary not found. Run \`lake build\` first.`);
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

export function runKernelCheck(project: RawProject, kernelBin?: string): KernelCheckResult {
  return invokeKernel<KernelCheckResult>({ kind: "check", project }, kernelBin);
}

export function runKernelEval(
  project: RawProject,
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

export function runKernelValidateBrand(
  project: RawProject,
  brandTag: string,
  jsValue: unknown,
  kernelBin?: string,
): KernelValidateResult {
  return invokeKernel<KernelValidateResult>(
    { kind: "validate", project, brandTag, value: encodeJsValue(jsValue) },
    kernelBin,
  );
}

export function runKernelValidateBoundary(
  project: RawProject,
  rootMod: string,
  exportName: string,
  jsArgs: readonly unknown[],
  kernelBin?: string,
): KernelValidateResult {
  return invokeKernel<KernelValidateResult>(
    { kind: "validateBoundary", project, rootMod, exportName, args: jsArgs.map(encodeJsValue) },
    kernelBin,
  );
}

export function parseSources(files: Readonly<Record<string, string>>): RawProject {
  const rootDir = "/virtual-sound-ts";
  const rawFiles = Object.entries(files)
    .filter(([relPath]) => relPath.endsWith(".sound.ts"))
    .sort(([a], [b]) => a.localeCompare(b))
    .map(([relPath, code]) => parseSoundFile(rootDir, path.posix.join(rootDir, relPath), code));
  return { files: rawFiles };
}

export function checkSources(
  files: Readonly<Record<string, string>>,
  kernelBin?: string,
): KernelCheckResult {
  return runKernelCheck(parseSources(files), kernelBin);
}

function main(argv: readonly string[]): number {
  const cmd = argv[0];
  if (!cmd || cmd === "-h" || cmd === "--help") {
    console.log("Usage: sound-ts check <dir-or-file...> [--json]");
    return 0;
  }
  if (cmd !== "check") {
    console.error(`Unknown subcommand '${cmd}'. Usage: sound-ts check <dir-or-file...> [--json]`);
    return 2;
  }
  const rest = argv.slice(1);
  const asJson = rest.includes("--json");
  const targets = rest.filter((a) => a !== "--json");
  if (targets.length === 0) {
    console.error("Error: provide at least one '*.sound.ts' file or directory.");
    return 2;
  }
  const firstTarget = path.resolve(targets[0]!);
  const rootDir = fs.statSync(firstTarget).isDirectory() ? firstTarget : path.dirname(firstTarget);
  const res = runKernelCheck(parseProjectFromFiles(rootDir, collectSoundFiles(targets)));
  if (asJson) {
    console.log(JSON.stringify(res, null, 2));
    return res.ok ? 0 : 1;
  }
  if (!res.ok) {
    if (res.error) console.error(`ERROR: ${res.error}`);
    for (const d of res.diagnostics ?? []) {
      const loc = d.filePath ? `${d.filePath}:${d.span.line}:${d.span.col}` : "<project>";
      console.error(`${loc} [${d.code}] ${d.message}`);
    }
    return 1;
  }
  console.log(res.manifest);
  return 0;
}

const isEntrypoint =
  process.argv[1] !== undefined &&
  path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url));

if (isEntrypoint) {
  process.exit(main(process.argv.slice(2)));
}
