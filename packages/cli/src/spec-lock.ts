// SpecLock (`--lock-spec` / `--write-lock`) — Fiber-Preserving Refactor Gate
// Hashes each module's canonical elaborated `Spec` (exported signatures, Brand/Opaque/Secret
// carriers & wrap-gate tag sets, closed canonical de Bruijn IR of `_Req`/`_Ens`/`RefOf`
// formulas, and `Eff` capability/resource rows) emitted directly by Layer-2
// `SoundTs.Verify.FiberLock.extractProjectSpec`, together with approved residual sets
// `Γ.{kernel, env}`.
//
// Backed by `SoundTs.linkedProject_proved_fiber_refactor_no_rereview` (instantiating frozen
// `Residual.SpecGraph.fiber_refactor_no_rereview`): when `Spec_new == Spec_locked ∧
// Γ.defects == ∅ ∧ Γ_new ⊆ Γ_locked`, SoundTS certifies `re-review needed: no` without
// re-reading implementation bodies; otherwise it fails with `E_FIBER_DRIFT`
// (`re-review needed: yes`) and pinpoints every drifted spec item or new residual.

import * as crypto from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";
import type {
  CanonicalBrandSpec,
  CanonicalModSpec,
  CanonicalProjectSpec,
  Diagnostic,
  EnvResidual,
  KernelResidual,
  ModuleManifest,
  ResidualChecklist,
} from "./cli.ts";

export const SPEC_LOCK_SCHEMA_VERSION = 1 as const;

export interface LockedModuleSpec {
  readonly modName: string;
  readonly specHash: string;
  readonly spec: CanonicalModSpec;
}

export interface LockedResidualSet {
  readonly kernel: readonly string[];
  readonly env: readonly string[];
}

export interface SpecLock {
  readonly schemaVersion: 1;
  readonly projectSpecHash: string;
  readonly brands: readonly CanonicalBrandSpec[];
  readonly modules: Readonly<Record<string, LockedModuleSpec>>;
  readonly residual: LockedResidualSet;
}

export type SpecLockStatus = "proved" | "retested" | "drift";

export interface SpecLockEvaluation {
  readonly ok: boolean;
  readonly status: SpecLockStatus;
  readonly reReviewNeeded: boolean;
  readonly theorem: "linkedProject_proved_fiber_refactor_no_rereview" | null;
  readonly projectSpecHash: string;
  readonly lockedProjectSpecHash: string;
  readonly summary: string;
  readonly diagnostics: readonly Diagnostic[];
}

function compareLex(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0;
}

/** Deterministic JSON serialization sorting object keys recursively while preserving array order. */
export function canonicalJsonString(value: unknown): string {
  if (value === null || typeof value !== "object") {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    return "[" + value.map(canonicalJsonString).join(",") + "]";
  }
  const obj = value as Record<string, unknown>;
  const keys = Object.keys(obj).sort(compareLex);
  const parts = keys
    .filter((k) => obj[k] !== undefined)
    .map((k) => `${JSON.stringify(k)}:${canonicalJsonString(obj[k])}`);
  return "{" + parts.join(",") + "}";
}

export function sha256Canonical(value: unknown): string {
  const digest = crypto.createHash("sha256").update(canonicalJsonString(value), "utf8").digest("hex");
  return `sha256:${digest}`;
}

export function kernelResidualKey(r: KernelResidual): string {
  const callee =
    (r.kind === "callRequires" || r.kind === "refinement") && r.calleeMod && r.calleeName
      ? `->${r.calleeMod}.${r.calleeName}`
      : "";
  return `${r.modName}.${r.kind}:${r.fnName}${callee}`;
}

export function envResidualKey(e: EnvResidual): string {
  return `${e.kind}:${e.name}`;
}

function normalizeProjectSpecForHash(spec: CanonicalProjectSpec): CanonicalProjectSpec {
  return {
    brands: [...spec.brands].sort((a, b) => compareLex(a.tag, b.tag)),
    modules: [...spec.modules].sort((a, b) => compareLex(a.modName, b.modName)),
  };
}

export function buildSpecLock(
  canonicalSpec: CanonicalProjectSpec,
  residual: ResidualChecklist,
): SpecLock {
  const normalized = normalizeProjectSpecForHash(canonicalSpec);
  const projectSpecHash = sha256Canonical(normalized);
  const modules: Record<string, LockedModuleSpec> = {};
  for (const mod of normalized.modules) {
    modules[mod.modName] = {
      modName: mod.modName,
      specHash: sha256Canonical(mod),
      spec: mod,
    };
  }
  const kernelKeys = residual.kernel.map(kernelResidualKey).sort(compareLex);
  const envKeys = [...new Set(residual.env.map(envResidualKey))].sort(compareLex);
  return {
    schemaVersion: SPEC_LOCK_SCHEMA_VERSION,
    projectSpecHash,
    brands: normalized.brands,
    modules,
    residual: {
      kernel: kernelKeys,
      env: envKeys,
    },
  };
}

export function formatSpecLock(lock: SpecLock): string {
  const sortedModules: Record<string, LockedModuleSpec> = {};
  for (const key of Object.keys(lock.modules).sort(compareLex)) {
    sortedModules[key] = lock.modules[key]!;
  }
  const payload: SpecLock = {
    schemaVersion: lock.schemaVersion,
    projectSpecHash: lock.projectSpecHash,
    brands: [...lock.brands].sort((a, b) => compareLex(a.tag, b.tag)),
    modules: sortedModules,
    residual: {
      kernel: [...lock.residual.kernel].sort(compareLex),
      env: [...new Set(lock.residual.env)].sort(compareLex),
    },
  };
  return JSON.stringify(payload, null, 2) + "\n";
}

function isStringArray(v: unknown): v is readonly string[] {
  return Array.isArray(v) && v.every((x) => typeof x === "string");
}

export function parseSpecLock(rawJson: string, sourceLabel = "<spec-lock>"): SpecLock {
  let parsed: unknown;
  try {
    parsed = JSON.parse(rawJson);
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    throw new Error(`Invalid SpecLock JSON in '${sourceLabel}': ${msg}`);
  }
  if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
    throw new Error(`Invalid SpecLock '${sourceLabel}': expected a JSON object.`);
  }
  const obj = parsed as Record<string, unknown>;
  if (obj["schemaVersion"] !== SPEC_LOCK_SCHEMA_VERSION) {
    throw new Error(
      `Unsupported SpecLock schemaVersion in '${sourceLabel}': expected ${SPEC_LOCK_SCHEMA_VERSION}, got ${String(obj["schemaVersion"])}.`,
    );
  }
  if (typeof obj["projectSpecHash"] !== "string" || !obj["projectSpecHash"].startsWith("sha256:")) {
    throw new Error(`Invalid SpecLock '${sourceLabel}': expected 'projectSpecHash' starting with 'sha256:'.`);
  }
  if (!Array.isArray(obj["brands"])) {
    throw new Error(`Invalid SpecLock '${sourceLabel}': expected 'brands' array.`);
  }
  const rawModules = obj["modules"];
  if (typeof rawModules !== "object" || rawModules === null || Array.isArray(rawModules)) {
    throw new Error(`Invalid SpecLock '${sourceLabel}': expected 'modules' object.`);
  }
  const modules: Record<string, LockedModuleSpec> = {};
  for (const key of Object.keys(rawModules as Record<string, unknown>).sort(compareLex)) {
    const entry = (rawModules as Record<string, unknown>)[key];
    if (typeof entry !== "object" || entry === null || Array.isArray(entry)) {
      throw new Error(`Invalid SpecLock '${sourceLabel}': module entry '${key}' must be an object.`);
    }
    const eObj = entry as Record<string, unknown>;
    if (
      typeof eObj["modName"] !== "string" ||
      typeof eObj["specHash"] !== "string" ||
      !eObj["specHash"].startsWith("sha256:") ||
      typeof eObj["spec"] !== "object" ||
      eObj["spec"] === null
    ) {
      throw new Error(`Invalid SpecLock '${sourceLabel}': malformed module entry '${key}'.`);
    }
    modules[key] = entry as LockedModuleSpec;
  }
  const rawResidual = obj["residual"];
  if (typeof rawResidual !== "object" || rawResidual === null || Array.isArray(rawResidual)) {
    throw new Error(`Invalid SpecLock '${sourceLabel}': expected 'residual' object.`);
  }
  const resObj = rawResidual as Record<string, unknown>;
  if (!isStringArray(resObj["kernel"]) || !isStringArray(resObj["env"])) {
    throw new Error(`Invalid SpecLock '${sourceLabel}': expected string arrays 'residual.kernel' and 'residual.env'.`);
  }
  return {
    schemaVersion: SPEC_LOCK_SCHEMA_VERSION,
    projectSpecHash: obj["projectSpecHash"],
    brands: obj["brands"] as readonly CanonicalBrandSpec[],
    modules,
    residual: {
      kernel: [...resObj["kernel"]].sort(compareLex),
      env: [...new Set(resObj["env"])].sort(compareLex),
    },
  };
}

export function readSpecLock(filePath: string): SpecLock {
  const raw = fs.readFileSync(filePath, "utf8");
  return parseSpecLock(raw, filePath);
}

export function writeSpecLock(
  filePath: string,
  canonicalSpec: CanonicalProjectSpec,
  residual: ResidualChecklist,
): SpecLock {
  if (residual.defects.length > 0) {
    throw new Error(
      `Cannot write SpecLock to '${filePath}' while ${residual.defects.length} residual defect(s) remain (REFUTED / VACUOUS [S] / ABSTRACT_FAIL / SPARSE [T]).`,
    );
  }
  const lock = buildSpecLock(canonicalSpec, residual);
  const absPath = path.resolve(filePath);
  fs.mkdirSync(path.dirname(absPath), { recursive: true });
  fs.writeFileSync(absPath, formatSpecLock(lock), "utf8");
  return lock;
}

function describeModuleSpecDiff(locked: CanonicalModSpec, actual: CanonicalModSpec): string[] {
  const diffs: string[] = [];
  if (canonicalJsonString(locked.depNames) !== canonicalJsonString(actual.depNames)) {
    diffs.push(`deps changed ([${locked.depNames.join(", ")}] -> [${actual.depNames.join(", ")}])`);
  }
  if (canonicalJsonString(locked.exports) !== canonicalJsonString(actual.exports)) {
    diffs.push("exported signatures changed");
  }
  if (canonicalJsonString(locked.exportedShapes) !== canonicalJsonString(actual.exportedShapes)) {
    diffs.push("exported Shapes changed");
  }
  if (canonicalJsonString(locked.exportedSecrets) !== canonicalJsonString(actual.exportedSecrets)) {
    diffs.push("exported Secrets changed");
  }
  if (canonicalJsonString(locked.brands) !== canonicalJsonString(actual.brands)) {
    diffs.push("Brand/Opaque declarations or carriers changed");
  }
  if (canonicalJsonString(locked.secrets) !== canonicalJsonString(actual.secrets)) {
    diffs.push("non-interfering Secret tags changed");
  }
  if (canonicalJsonString(locked.wrapGateTags) !== canonicalJsonString(actual.wrapGateTags)) {
    diffs.push(
      `wrap-gate tag set changed ([${locked.wrapGateTags.join(", ")}] -> [${actual.wrapGateTags.join(", ")}])`,
    );
  }
  const lockedContracts = new Map(locked.contracts.map((c) => [c.fnName, c]));
  const actualContracts = new Map(actual.contracts.map((c) => [c.fnName, c]));
  for (const [fnName, lc] of lockedContracts) {
    const ac = actualContracts.get(fnName);
    if (ac === undefined) {
      diffs.push(`contract '${fnName}' was removed`);
    } else if (canonicalJsonString(lc) !== canonicalJsonString(ac)) {
      const sub: string[] = [];
      if (lc.sig !== ac.sig) sub.push("sig");
      if (lc.reqIr !== ac.reqIr) sub.push("requires IR");
      if (lc.ensIr !== ac.ensIr) sub.push("ensures IR");
      if (canonicalJsonString(lc.paramRefsIr) !== canonicalJsonString(ac.paramRefsIr)) {
        sub.push("param RefOf IR");
      }
      if (lc.retRefIr !== ac.retRefIr) sub.push("return RefOf IR");
      diffs.push(`contract '${fnName}' changed (${sub.length > 0 ? sub.join(", ") : "spec"})`);
    }
  }
  for (const fnName of actualContracts.keys()) {
    if (!lockedContracts.has(fnName)) {
      diffs.push(`contract '${fnName}' was added`);
    }
  }
  const lockedEffs = new Map(locked.effects.map((e) => [e.fnName, e]));
  const actualEffs = new Map(actual.effects.map((e) => [e.fnName, e]));
  for (const [fnName, le] of lockedEffs) {
    const ae = actualEffs.get(fnName);
    if (ae === undefined) {
      diffs.push(`effect '${fnName}' was removed`);
    } else if (canonicalJsonString(le) !== canonicalJsonString(ae)) {
      const sub: string[] = [];
      if (le.isBoundary !== ae.isBoundary) sub.push("boundary flag");
      if (canonicalJsonString(le.allowedCaps) !== canonicalJsonString(ae.allowedCaps)) {
        sub.push("allowedCaps");
      }
      if (canonicalJsonString(le.allowedRes) !== canonicalJsonString(ae.allowedRes)) {
        sub.push("allowedRes");
      }
      if (le.retTy !== ae.retTy || le.retRefIr !== ae.retRefIr) sub.push("return type/RefOf");
      if (
        canonicalJsonString(le.params) !== canonicalJsonString(ae.params) ||
        canonicalJsonString(le.paramRefsIr) !== canonicalJsonString(ae.paramRefsIr)
      ) {
        sub.push("params/RefOf");
      }
      if (
        canonicalJsonString(le.capSpecs) !== canonicalJsonString(ae.capSpecs) ||
        canonicalJsonString(le.resSpecs) !== canonicalJsonString(ae.resSpecs)
      ) {
        sub.push("cap/res specs");
      }
      if (le.allPurePublic !== ae.allPurePublic) sub.push("secret observability");
      diffs.push(`effect '${fnName}' changed (${sub.length > 0 ? sub.join(", ") : "spec"})`);
    }
  }
  for (const fnName of actualEffs.keys()) {
    if (!lockedEffs.has(fnName)) {
      diffs.push(`effect '${fnName}' was added`);
    }
  }
  const lockedRefs = new Map(locked.specReferencedExports ?? []);
  const actualRefs = new Map(actual.specReferencedExports ?? []);
  for (const [expName, lBody] of lockedRefs) {
    const aBody = actualRefs.get(expName);
    if (aBody === undefined) {
      diffs.push(`spec-referenced export '${expName}' is no longer in closure`);
    } else if (lBody !== aBody) {
      diffs.push(`spec-referenced export '${expName}' body changed (cross-module spec closure)`);
    }
  }
  for (const expName of actualRefs.keys()) {
    if (!lockedRefs.has(expName)) {
      diffs.push(`spec-referenced export '${expName}' entered cross-module spec closure`);
    }
  }
  return diffs.length > 0 ? diffs : ["canonical module Spec digest changed"];
}

function countMultiset(items: readonly string[]): Map<string, number> {
  const counts = new Map<string, number>();
  for (const item of items) {
    counts.set(item, (counts.get(item) ?? 0) + 1);
  }
  return counts;
}

export function compareSpecLock(
  lock: SpecLock,
  canonicalSpec: CanonicalProjectSpec,
  residual: ResidualChecklist,
  modules: readonly ModuleManifest[],
): SpecLockEvaluation {
  const normalized = normalizeProjectSpecForHash(canonicalSpec);
  const actualProjectHash = sha256Canonical(normalized);
  const modFilePath = new Map<string, string>();
  for (const m of modules) {
    modFilePath.set(m.modName, m.filePath);
  }

  const diagnostics: Diagnostic[] = [];

  // 1. Γ.defects must be empty (REFUTED / proved VACUOUS [S] / ABSTRACT_FAIL / SPARSE [T])
  for (const d of residual.defects) {
    diagnostics.push({
      filePath: modFilePath.get(d.modName) ?? "",
      code: "E_FIBER_DRIFT",
      message: `SpecLock rejected (re-review needed: yes): residual defect [${d.stratum} ${d.kind}] in '${d.modName}.${d.fnName}': ${d.detail}`,
      span: d.span.line > 0 ? d.span : { line: 1, col: 1 },
    });
  }

  // 2. Compare project-wide Brand/Opaque registry
  const lockedBrands = [...lock.brands].sort((a, b) => compareLex(a.tag, b.tag));
  if (canonicalJsonString(lockedBrands) !== canonicalJsonString(normalized.brands)) {
    diagnostics.push({
      filePath: "",
      code: "E_FIBER_DRIFT",
      message: `SpecLock rejected (re-review needed: yes): project Brand/Opaque registry drifted from locked Spec.`,
      span: { line: 1, col: 1 },
    });
  }

  // 3. Compare per-module canonical Spec fiber hashes
  const actualModMap = new Map<string, CanonicalModSpec>();
  for (const m of normalized.modules) {
    actualModMap.set(m.modName, m);
  }
  const lockedModNames = Object.keys(lock.modules).sort(compareLex);
  for (const modName of lockedModNames) {
    const lockedEntry = lock.modules[modName]!;
    const actualMod = actualModMap.get(modName);
    if (actualMod === undefined) {
      diagnostics.push({
        filePath: "",
        code: "E_FIBER_DRIFT",
        message: `SpecLock rejected (re-review needed: yes): locked module '${modName}' was removed.`,
        span: { line: 1, col: 1 },
      });
    } else {
      const actualHash = sha256Canonical(actualMod);
      if (actualHash !== lockedEntry.specHash) {
        const diffs = describeModuleSpecDiff(lockedEntry.spec, actualMod);
        diagnostics.push({
          filePath: modFilePath.get(modName) ?? "",
          code: "E_FIBER_DRIFT",
          message: `SpecLock rejected (re-review needed: yes): module '${modName}' Spec drifted (${diffs.join("; ")}).`,
          span: { line: 1, col: 1 },
        });
      }
    }
  }
  for (const mod of normalized.modules) {
    if (!Object.hasOwn(lock.modules, mod.modName)) {
      diagnostics.push({
        filePath: modFilePath.get(mod.modName) ?? "",
        code: "E_FIBER_DRIFT",
        message: `SpecLock rejected (re-review needed: yes): unlocked module '${mod.modName}' added outside locked Spec fiber.`,
        span: { line: 1, col: 1 },
      });
    }
  }

  // 4. Verify Γ_new.kernel ⊆ Γ_locked.kernel (multiset containment; [T] -> [P] shrinking is allowed!)
  const lockedKernelCounts = countMultiset(lock.residual.kernel);
  const actualKernelKeys = residual.kernel.map(kernelResidualKey);
  const actualKernelCounts = countMultiset(actualKernelKeys);
  for (const key of [...actualKernelCounts.keys()].sort(compareLex)) {
    const actCount = actualKernelCounts.get(key) ?? 0;
    const lockCount = lockedKernelCounts.get(key) ?? 0;
    if (actCount > lockCount) {
      const modName = key.split(".")[0] ?? "";
      diagnostics.push({
        filePath: modFilePath.get(modName) ?? "",
        code: "E_FIBER_DRIFT",
        message: `SpecLock rejected (re-review needed: yes): new [T] kernel residual '${key}' (count=${actCount}, locked=${lockCount}) outside approved Γ.kernel.`,
        span: { line: 1, col: 1 },
      });
    }
  }

  // 5. Verify Γ_new.env ⊆ Γ_locked.env (no unapproved external capabilities, resources, or outer obligations)
  const lockedEnvSet = new Set(lock.residual.env);
  for (const e of residual.env) {
    const key = envResidualKey(e);
    if (!lockedEnvSet.has(key)) {
      diagnostics.push({
        filePath: "",
        code: "E_FIBER_DRIFT",
        message: `SpecLock rejected (re-review needed: yes): new [E] environment obligation '${key}' outside approved Γ.env.`,
        span: { line: 1, col: 1 },
      });
    }
  }

  // Catch-all hash guard if canonical projectSpecHash differs for any remaining reason
  if (diagnostics.length === 0 && actualProjectHash !== lock.projectSpecHash) {
    diagnostics.push({
      filePath: "",
      code: "E_FIBER_DRIFT",
      message: `SpecLock rejected (re-review needed: yes): project Spec hash mismatch (${actualProjectHash} != ${lock.projectSpecHash}).`,
      span: { line: 1, col: 1 },
    });
  }

  const shortHash = actualProjectHash.slice(0, 19);

  if (diagnostics.length === 0) {
    if (residual.kernel.length === 0) {
      const theorem = "linkedProject_proved_fiber_refactor_no_rereview" as const;
      const summary = `re-review needed: no (for locked Spec [${shortHash}...]; 0 defects, 0 [T] kernel residuals, Γ_new.env ⊆ Γ_locked.env [${residual.env.length} [E] env] — backed by ${theorem}; unspecified behavior & Eff call counts remain outside Spec)`;
      return {
        ok: true,
        status: "proved",
        reReviewNeeded: false,
        theorem,
        projectSpecHash: actualProjectHash,
        lockedProjectSpecHash: lock.projectSpecHash,
        summary,
        diagnostics: [],
      };
    }
    const summary = `re-review needed: yes (Spec unchanged [${shortHash}...], 0 defects, Γ_new ⊆ Γ_locked, but ${residual.kernel.length} [T] kernel residual(s) were re-tested, not formally proved — review required for [T] bodies)`;
    return {
      ok: true,
      status: "retested",
      reReviewNeeded: true,
      theorem: null,
      projectSpecHash: actualProjectHash,
      lockedProjectSpecHash: lock.projectSpecHash,
      summary,
      diagnostics: [],
    };
  }

  const summary = `re-review needed: yes (${diagnostics.length} E_FIBER_DRIFT violation(s); actual=${shortHash}..., locked=${lock.projectSpecHash.slice(0, 19)}...)`;
  return {
    ok: false,
    status: "drift",
    reReviewNeeded: true,
    theorem: null,
    projectSpecHash: actualProjectHash,
    lockedProjectSpecHash: lock.projectSpecHash,
    summary,
    diagnostics,
  };
}
