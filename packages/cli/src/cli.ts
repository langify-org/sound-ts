#!/usr/bin/env node
// SoundTS CLI & Lean Kernel Bridge
// Snapshots `*.sound.ts` files syntactically via `snapshot.ts` and delegates 100% of CST extraction,
// typechecking, 2-bit policy enforcement, wrap-gate reporting, and eval to `sound-ts-kernel`.

import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import {
  snapshotFiles,
  snapshotSource,
  type TsCstNode,
  type TsFileSnapshot,
  type TsParseError,
  type TsProjectSnapshot,
  type TsSpan,
} from "./snapshot.ts";

export type { TsCstNode, TsFileSnapshot, TsParseError, TsProjectSnapshot, TsSpan };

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
  readonly reqExpr: string;
  readonly ensExpr: string;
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
  readonly trials: number;
  readonly valid: number;
  readonly counterexample?: string;
  readonly abstractDetail?: string;
}

export interface ModuleManifest {
  readonly modName: string;
  readonly filePath: string;
  readonly deps: readonly string[];
  readonly exports: readonly (readonly [string, string])[];
  readonly brands: readonly BrandManifest[];
  readonly secrets: readonly string[];
  readonly wrapGates: readonly WrapGateManifest[];
  readonly grade: OblVerdict;
  readonly stratum: TrustStratum;
  readonly contracts: readonly ContractManifest[];
  readonly effects: readonly EffFnManifest[];
  readonly obligations: readonly OblReport[];
}

export type KernelCheckResult =
  | {
      readonly ok: true;
      readonly modules: readonly ModuleManifest[];
      readonly totalWrapGates: number;
      readonly manifest: string;
      readonly refuted: readonly OblReport[];
      readonly abstractFailures: readonly OblReport[];
    }
  | {
      readonly ok: false;
      readonly diagnostics?: readonly Diagnostic[];
      readonly error?: string;
      readonly modules?: readonly ModuleManifest[];
      readonly totalWrapGates?: number;
      readonly manifest?: string;
      readonly refuted?: readonly OblReport[];
      readonly abstractFailures?: readonly OblReport[];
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

export function runKernelCheck(project: TsProjectSnapshot, kernelBin?: string): KernelCheckResult {
  return invokeKernel<KernelCheckResult>({ kind: "check", project }, kernelBin);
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
  kernelBin?: string,
): KernelCheckResult {
  return runKernelCheck(snapshotSources(files), kernelBin);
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
  const res = runKernelCheck(snapshotProjectFromFiles(rootDir, collectSoundFiles(targets)));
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
