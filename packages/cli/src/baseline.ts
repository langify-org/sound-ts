// CI Baseline Grade Ratchet (`--baseline` / `--write-baseline`)
// Tracks per-claim verification strata (`[P]`, `[S]`, `[T]`, `[E]`) in a deterministic sorted JSON
// ledger so CI catches silent proof regressions (`[P] -> [T]`, `[T] -> [E]`) or deleted claims
// while allowing monotonic improvements (`[T] -> [P]`) and newly added claims.

import * as fs from "node:fs";
import * as path from "node:path";
import type { Diagnostic, ModuleManifest, TrustStratum } from "./cli.ts";

export const BASELINE_SCHEMA_VERSION = 1 as const;

export interface GradeBaseline {
  readonly schemaVersion: 1;
  readonly claims: Readonly<Record<string, TrustStratum>>;
}

const STRATUM_RANK: Readonly<Record<TrustStratum, number>> = {
  "[P]": 3,
  "[S]": 2,
  "[T]": 1,
  "[E]": 0,
};

export function stratumRank(stratum: TrustStratum): number {
  return STRATUM_RANK[stratum];
}

function isTrustStratum(value: unknown): value is TrustStratum {
  return value === "[P]" || value === "[S]" || value === "[T]" || value === "[E]";
}

function compareLex(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0;
}

export function buildGradeBaseline(modules: readonly ModuleManifest[]): GradeBaseline {
  const entries: [string, TrustStratum][] = [];
  for (const mod of modules) {
    for (const claim of mod.claims ?? []) {
      entries.push([`${mod.modName}.${claim.fnName}`, claim.stratum]);
    }
  }
  entries.sort(([a], [b]) => compareLex(a, b));
  const claims: Record<string, TrustStratum> = {};
  for (const [key, stratum] of entries) {
    claims[key] = stratum;
  }
  return {
    schemaVersion: BASELINE_SCHEMA_VERSION,
    claims,
  };
}

export function formatGradeBaseline(baseline: GradeBaseline): string {
  const sortedClaims: Record<string, TrustStratum> = {};
  for (const key of Object.keys(baseline.claims).sort(compareLex)) {
    sortedClaims[key] = baseline.claims[key]!;
  }
  return (
    JSON.stringify(
      {
        schemaVersion: baseline.schemaVersion,
        claims: sortedClaims,
      },
      null,
      2,
    ) + "\n"
  );
}

export function parseGradeBaseline(rawJson: string, sourceLabel = "<baseline>"): GradeBaseline {
  let parsed: unknown;
  try {
    parsed = JSON.parse(rawJson);
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    throw new Error(`Invalid baseline JSON in '${sourceLabel}': ${msg}`);
  }
  if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
    throw new Error(`Invalid baseline '${sourceLabel}': expected a JSON object.`);
  }
  const obj = parsed as Record<string, unknown>;
  if (obj["schemaVersion"] !== BASELINE_SCHEMA_VERSION) {
    throw new Error(
      `Unsupported baseline schemaVersion in '${sourceLabel}': expected ${BASELINE_SCHEMA_VERSION}, got ${String(obj["schemaVersion"])}.`,
    );
  }
  const rawClaims = obj["claims"];
  if (typeof rawClaims !== "object" || rawClaims === null || Array.isArray(rawClaims)) {
    throw new Error(`Invalid baseline '${sourceLabel}': expected a 'claims' object.`);
  }
  const claims: Record<string, TrustStratum> = {};
  for (const key of Object.keys(rawClaims as Record<string, unknown>).sort(compareLex)) {
    const val = (rawClaims as Record<string, unknown>)[key];
    if (!isTrustStratum(val)) {
      throw new Error(
        `Invalid stratum for claim '${key}' in '${sourceLabel}': expected one of [P], [S], [T], [E], got ${String(val)}.`,
      );
    }
    claims[key] = val;
  }
  return {
    schemaVersion: BASELINE_SCHEMA_VERSION,
    claims,
  };
}

export function readGradeBaseline(filePath: string): GradeBaseline {
  const raw = fs.readFileSync(filePath, "utf8");
  return parseGradeBaseline(raw, filePath);
}

export function writeGradeBaseline(
  filePath: string,
  modules: readonly ModuleManifest[],
): GradeBaseline {
  const baseline = buildGradeBaseline(modules);
  const absPath = path.resolve(filePath);
  fs.mkdirSync(path.dirname(absPath), { recursive: true });
  fs.writeFileSync(absPath, formatGradeBaseline(baseline), "utf8");
  return baseline;
}

export function compareGradeBaseline(
  baseline: GradeBaseline,
  modules: readonly ModuleManifest[],
): readonly Diagnostic[] {
  const current = new Map<string, { readonly filePath: string; readonly stratum: TrustStratum }>();
  const modFilePath = new Map<string, string>();
  for (const mod of modules) {
    modFilePath.set(mod.modName, mod.filePath);
    for (const claim of mod.claims ?? []) {
      current.set(`${mod.modName}.${claim.fnName}`, {
        filePath: mod.filePath,
        stratum: claim.stratum,
      });
    }
  }

  const diagnostics: Diagnostic[] = [];
  for (const claimId of Object.keys(baseline.claims).sort(compareLex)) {
    const expected = baseline.claims[claimId]!;
    const actual = current.get(claimId);
    if (actual === undefined) {
      const dotIdx = claimId.lastIndexOf(".");
      const modName = dotIdx >= 0 ? claimId.slice(0, dotIdx) : "";
      diagnostics.push({
        filePath: modFilePath.get(modName) ?? "",
        code: "E_GRADE_REGRESSION",
        message: `Baseline claim '${claimId}' (expected ${expected}) is missing from the checked project.`,
        span: { line: 1, col: 1 },
      });
    } else if (STRATUM_RANK[actual.stratum] < STRATUM_RANK[expected]) {
      diagnostics.push({
        filePath: actual.filePath,
        code: "E_GRADE_REGRESSION",
        message: `Claim '${claimId}' regressed from ${expected} to ${actual.stratum}.`,
        span: { line: 1, col: 1 },
      });
    }
  }

  return diagnostics;
}
