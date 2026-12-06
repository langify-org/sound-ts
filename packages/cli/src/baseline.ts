// CI Baseline Grade Ratchet (`--baseline` / `--write-baseline`)
// Tracks per-claim verification strata (`[P]`, `[S]`, `[T]`, `[E]`) and verdicts
// (`PROVED`, `TESTED`, `SPARSE`, `VACUOUS`, `ABSTRACT_FAIL`, `REFUTED`) in a deterministic sorted JSON
// ledger so CI catches silent proof regressions (`PROVED [P] -> TESTED [T]`,
// `TESTED [T] -> SPARSE [T]`, `TESTED [T] -> VACUOUS [S]`, stratum downgrades, or deleted claims)
// while allowing monotonic improvements (`VACUOUS [S] -> SPARSE [T] -> TESTED [T] -> PROVED [P]`)
// and newly added claims.

import * as fs from "node:fs";
import * as path from "node:path";
import type { Diagnostic, ModuleManifest, OblVerdict, TrustStratum } from "./cli.ts";

export const BASELINE_SCHEMA_VERSION = 1 as const;

export interface GradeBaseline {
  readonly schemaVersion: 1;
  readonly claims: Readonly<Record<string, TrustStratum>>;
  readonly verdicts?: Readonly<Record<string, OblVerdict>>;
}

const STRATUM_RANK: Readonly<Record<TrustStratum, number>> = {
  "[P]": 3,
  "[S]": 2,
  "[T]": 1,
  "[E]": 0,
};

const VERDICT_RANK: Readonly<Record<OblVerdict, number>> = {
  PROVED: 5,
  TESTED: 4,
  SPARSE: 3,
  VACUOUS: 2,
  ABSTRACT_FAIL: 1,
  REFUTED: 0,
};

export function stratumRank(stratum: TrustStratum): number {
  return STRATUM_RANK[stratum];
}

export function verdictRank(verdict: OblVerdict): number {
  return VERDICT_RANK[verdict];
}

function isTrustStratum(value: unknown): value is TrustStratum {
  return value === "[P]" || value === "[S]" || value === "[T]" || value === "[E]";
}

function isOblVerdict(value: unknown): value is OblVerdict {
  return (
    value === "PROVED" ||
    value === "TESTED" ||
    value === "SPARSE" ||
    value === "VACUOUS" ||
    value === "ABSTRACT_FAIL" ||
    value === "REFUTED"
  );
}

function defaultVerdictForStratum(stratum: TrustStratum): OblVerdict {
  switch (stratum) {
    case "[P]":
      return "PROVED";
    case "[T]":
      return "TESTED";
    case "[S]":
    case "[E]":
      return "VACUOUS";
  }
}

function compareLex(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0;
}

export function buildGradeBaseline(modules: readonly ModuleManifest[]): GradeBaseline {
  const entries: [string, TrustStratum, OblVerdict][] = [];
  for (const mod of modules) {
    for (const claim of mod.claims ?? []) {
      entries.push([`${mod.modName}.${claim.fnName}`, claim.stratum, claim.verdict]);
    }
  }
  entries.sort(([a], [b]) => compareLex(a, b));
  const claims: Record<string, TrustStratum> = {};
  const verdicts: Record<string, OblVerdict> = {};
  for (const [key, stratum, verdict] of entries) {
    claims[key] = stratum;
    verdicts[key] = verdict;
  }
  return {
    schemaVersion: BASELINE_SCHEMA_VERSION,
    claims,
    verdicts,
  };
}

export function formatGradeBaseline(baseline: GradeBaseline): string {
  const sortedClaims: Record<string, TrustStratum> = {};
  for (const key of Object.keys(baseline.claims).sort(compareLex)) {
    sortedClaims[key] = baseline.claims[key]!;
  }
  const payload: {
    readonly schemaVersion: 1;
    readonly claims: Readonly<Record<string, TrustStratum>>;
    readonly verdicts?: Readonly<Record<string, OblVerdict>>;
  } =
    baseline.verdicts !== undefined
      ? {
          schemaVersion: baseline.schemaVersion,
          claims: sortedClaims,
          verdicts: Object.fromEntries(
            Object.keys(baseline.verdicts)
              .sort(compareLex)
              .map((k) => [k, baseline.verdicts![k]!]),
          ),
        }
      : {
          schemaVersion: baseline.schemaVersion,
          claims: sortedClaims,
        };
  return JSON.stringify(payload, null, 2) + "\n";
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
  const rawVerdicts = obj["verdicts"];
  if (rawVerdicts !== undefined) {
    if (typeof rawVerdicts !== "object" || rawVerdicts === null || Array.isArray(rawVerdicts)) {
      throw new Error(`Invalid baseline '${sourceLabel}': expected a 'verdicts' object.`);
    }
    const verdicts: Record<string, OblVerdict> = {};
    for (const key of Object.keys(rawVerdicts as Record<string, unknown>).sort(compareLex)) {
      const val = (rawVerdicts as Record<string, unknown>)[key];
      if (!isOblVerdict(val)) {
        throw new Error(
          `Invalid verdict for claim '${key}' in '${sourceLabel}': expected one of PROVED, TESTED, SPARSE, VACUOUS, ABSTRACT_FAIL, REFUTED, got ${String(val)}.`,
        );
      }
      verdicts[key] = val;
    }
    return {
      schemaVersion: BASELINE_SCHEMA_VERSION,
      claims,
      verdicts,
    };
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
  const current = new Map<
    string,
    { readonly filePath: string; readonly stratum: TrustStratum; readonly verdict: OblVerdict }
  >();
  const modFilePath = new Map<string, string>();
  for (const mod of modules) {
    modFilePath.set(mod.modName, mod.filePath);
    for (const claim of mod.claims ?? []) {
      current.set(`${mod.modName}.${claim.fnName}`, {
        filePath: mod.filePath,
        stratum: claim.stratum,
        verdict: claim.verdict,
      });
    }
  }

  const diagnostics: Diagnostic[] = [];
  for (const claimId of Object.keys(baseline.claims).sort(compareLex)) {
    const expectedStratum = baseline.claims[claimId]!;
    const expectedVerdict =
      baseline.verdicts?.[claimId] ?? defaultVerdictForStratum(expectedStratum);
    const actual = current.get(claimId);
    if (actual === undefined) {
      const dotIdx = claimId.lastIndexOf(".");
      const modName = dotIdx >= 0 ? claimId.slice(0, dotIdx) : "";
      diagnostics.push({
        filePath: modFilePath.get(modName) ?? "",
        code: "E_GRADE_REGRESSION",
        message: `Baseline claim '${claimId}' (expected ${expectedVerdict} ${expectedStratum}) is missing from the checked project.`,
        span: { line: 1, col: 1 },
      });
    } else {
      const actVR = VERDICT_RANK[actual.verdict];
      const expVR = VERDICT_RANK[expectedVerdict];
      if (actVR < expVR) {
        diagnostics.push({
          filePath: actual.filePath,
          code: "E_GRADE_REGRESSION",
          message: `Claim '${claimId}' regressed from ${expectedVerdict} ${expectedStratum} to ${actual.verdict} ${actual.stratum}.`,
          span: { line: 1, col: 1 },
        });
      } else if (actVR === expVR && STRATUM_RANK[actual.stratum] < STRATUM_RANK[expectedStratum]) {
        diagnostics.push({
          filePath: actual.filePath,
          code: "E_GRADE_REGRESSION",
          message: `Claim '${claimId}' regressed from ${expectedStratum} to ${actual.stratum}.`,
          span: { line: 1, col: 1 },
        });
      }
    }
  }

  return diagnostics;
}
