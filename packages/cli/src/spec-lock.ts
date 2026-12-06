// SpecLock (`--lock-spec` / `--write-lock`) — Fiber-Preserving Refactor Gate
// Hashes each module's canonical elaborated `Spec` (exported signatures, Brand/Opaque/Secret
// carriers & wrap-gate tag sets, closed canonical de Bruijn IR of `_Req`/`_Ens`/`RefOf`
// formulas, and `Eff` capability/resource rows) emitted directly by Layer-2
// `SoundTs.Verify.FiberLock.extractProjectSpec`, together with approved residual sets
// `Γ.{kernel, env}`.
//
// Backed by:
// - `SoundTs.linkedProject_proved_fiber_refactor_no_rereview` (whole-project `[P]`), and
// - `SoundTs.linkedProject_proved_modules_fiber_refactor_no_rereview` (per-module selective `[P]`
//   in mixed `[P]`/`[T]` projects, eliminating project-wide `[T]` poisoning without laundering
//   any `[T]` module or transitive `[T]` caller).
// Both directly instantiate frozen `Residual.SpecGraph.fiber_refactor_no_rereview`.
// When any Spec fiber item or residual drifts, `E_FIBER_DRIFT` pinpoints exact human-readable
// Before -> After diffs rendered directly from Layer-2 canonical `CanonicalModSpec`.

import * as crypto from "node:crypto";
import * as fs from "node:fs";
import type {
  CanonicalBrandSpec,
  CanonicalCapSpec,
  CanonicalModSpec,
  CanonicalProjectSpec,
  CanonicalResSpec,
  Diagnostic,
  EnvResidual,
  KernelResidual,
  ModuleManifest,
  ResidualChecklist,
} from "./cli.ts";
import { compareLex, parseLedgerObject, writeLedgerFile } from "./ledger-utils.ts";
import {
  canonicalFnSigArity,
  formatStringListChange,
  prettyCanonicalRef,
  prettyCanonicalTerm,
  prettyCanonicalType,
  truncateDiffPair,
  truncateSpecDiff,
  type ProjectPrettyContext,
} from "./spec-pretty.ts";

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

export type ModuleSpecLockTheorem =
  | "linkedProject_proved_fiber_refactor_no_rereview"
  | "linkedProject_proved_modules_fiber_refactor_no_rereview";

export interface ModuleSpecLockResult {
  readonly modName: string;
  readonly status: SpecLockStatus;
  readonly reReviewNeeded: boolean;
  readonly theorem: ModuleSpecLockTheorem | null;
  readonly provedClaims: readonly string[];
  readonly retestedClaims: readonly string[];
  readonly kernelResidualCount: number;
  readonly diffs: readonly string[];
}

export interface SpecLockEvaluation {
  readonly ok: boolean;
  readonly status: SpecLockStatus;
  readonly reReviewNeeded: boolean;
  readonly theorem: "linkedProject_proved_fiber_refactor_no_rereview" | null;
  readonly projectSpecHash: string;
  readonly lockedProjectSpecHash: string;
  readonly summary: string;
  readonly provedModules: readonly string[];
  readonly retestedModules: readonly string[];
  readonly driftedModules: readonly string[];
  readonly modules: readonly ModuleSpecLockResult[];
  readonly diagnostics: readonly Diagnostic[];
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
  const obj = parseLedgerObject(rawJson, "SpecLock", SPEC_LOCK_SCHEMA_VERSION, sourceLabel);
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
  writeLedgerFile(filePath, formatSpecLock(lock));
  return lock;
}

// --- Human-Readable Before -> After Spec Diff Helpers ---

function buildPrettyContext(mods: Iterable<CanonicalModSpec>): ProjectPrettyContext {
  const modExports = new Map<string, readonly string[]>();
  const modDeps = new Map<string, readonly string[]>();
  for (const m of mods) {
    modExports.set(
      m.modName,
      m.exports.map(([name]) => name),
    );
    modDeps.set(m.modName, m.depNames);
  }
  return { modExports, modDeps };
}

function depExportsOf(
  mod: CanonicalModSpec,
  ctx: ProjectPrettyContext,
): readonly (readonly [string, readonly string[]])[] {
  return mod.depNames.map((d) => [d, ctx.modExports?.get(d) ?? []]);
}

function placeholderParams(arity: number): string[] {
  return Array.from({ length: arity }, (_, i) => `p${i}`);
}

function formatBrandDesc(b: CanonicalBrandSpec): string {
  return `${b.localName} (owner=${b.owner}, mode=${b.mode}, carrier=${prettyCanonicalType(b.carrier)})`;
}

function describeBrandListDiff(
  locked: readonly CanonicalBrandSpec[],
  actual: readonly CanonicalBrandSpec[],
): string[] {
  const lockedMap = new Map(locked.map((b) => [b.tag, b]));
  const actualMap = new Map(actual.map((b) => [b.tag, b]));
  const tags = [...new Set([...lockedMap.keys(), ...actualMap.keys()])].sort(compareLex);
  const lines: string[] = [];
  for (const tag of tags) {
    const lb = lockedMap.get(tag);
    const ab = actualMap.get(tag);
    if (lb !== undefined && ab === undefined) {
      lines.push(`- locked brand '${tag}': ${formatBrandDesc(lb)}`);
    } else if (lb === undefined && ab !== undefined) {
      lines.push(`+ actual brand '${tag}': ${formatBrandDesc(ab)}`);
    } else if (lb !== undefined && ab !== undefined && canonicalJsonString(lb) !== canonicalJsonString(ab)) {
      lines.push(`- locked brand '${tag}': ${formatBrandDesc(lb)}`);
      lines.push(`+ actual brand '${tag}': ${formatBrandDesc(ab)}`);
    }
  }
  return lines;
}

function formatCapSpec(s: CanonicalCapSpec): string {
  return `${s.capName}(${prettyCanonicalType(s.argTy)}) => ${prettyCanonicalType(s.resTy)}`;
}

function formatResSpec(s: CanonicalResSpec): string {
  return `${s.resName}(${prettyCanonicalType(s.argTy)}) => ${prettyCanonicalType(s.handleTy)}`;
}

function formatDiffBlock(header: string, lines: readonly string[]): string {
  if (lines.length === 0) return header;
  return `${header}:\n${lines.map((l) => `    ${l}`).join("\n")}`;
}

function describeModuleSpecDiff(
  locked: CanonicalModSpec,
  actual: CanonicalModSpec,
  lockedCtx: ProjectPrettyContext,
  actualCtx: ProjectPrettyContext,
): string[] {
  const diffs: string[] = [];
  const lockedDepExports = depExportsOf(locked, lockedCtx);
  const actualDepExports = depExportsOf(actual, actualCtx);

  if (canonicalJsonString(locked.depNames) !== canonicalJsonString(actual.depNames)) {
    diffs.push(`deps changed: ${formatStringListChange(locked.depNames, actual.depNames)}`);
  }

  if (canonicalJsonString(locked.exports) !== canonicalJsonString(actual.exports)) {
    const lMap = new Map(locked.exports);
    const aMap = new Map(actual.exports);
    const names = [...new Set([...lMap.keys(), ...aMap.keys()])].sort(compareLex);
    const lines: string[] = [];
    for (const name of names) {
      const ls = lMap.get(name);
      const as_ = aMap.get(name);
      if (ls !== undefined && as_ === undefined) {
        lines.push(`- locked export '${name}': ${truncateSpecDiff(prettyCanonicalType(ls))}`);
      } else if (ls === undefined && as_ !== undefined) {
        lines.push(`+ actual export '${name}': ${truncateSpecDiff(prettyCanonicalType(as_))}`);
      } else if (ls !== undefined && as_ !== undefined && ls !== as_) {
        const pair = truncateDiffPair(prettyCanonicalType(ls), prettyCanonicalType(as_));
        lines.push(`- locked export '${name}': ${pair.locked}`);
        lines.push(`+ actual export '${name}': ${pair.actual}`);
      }
    }
    diffs.push(formatDiffBlock("exported signatures changed", lines));
  }

  if (canonicalJsonString(locked.exportedShapes) !== canonicalJsonString(actual.exportedShapes)) {
    diffs.push(`exported Shapes changed: ${formatStringListChange(locked.exportedShapes, actual.exportedShapes)}`);
  }
  if (canonicalJsonString(locked.exportedSecrets) !== canonicalJsonString(actual.exportedSecrets)) {
    diffs.push(`exported Secrets changed: ${formatStringListChange(locked.exportedSecrets, actual.exportedSecrets)}`);
  }
  if (canonicalJsonString(locked.brands) !== canonicalJsonString(actual.brands)) {
    const lines = describeBrandListDiff(locked.brands, actual.brands);
    diffs.push(formatDiffBlock("Brand/Opaque declarations or carriers changed", lines));
  }
  if (canonicalJsonString(locked.secrets) !== canonicalJsonString(actual.secrets)) {
    diffs.push(`non-interfering Secret tags changed: ${formatStringListChange(locked.secrets, actual.secrets)}`);
  }
  if (canonicalJsonString(locked.wrapGateTags) !== canonicalJsonString(actual.wrapGateTags)) {
    diffs.push(`wrap-gate tag set changed: ${formatStringListChange(locked.wrapGateTags, actual.wrapGateTags)}`);
  }

  const lockedContracts = new Map(locked.contracts.map((c) => [c.fnName, c]));
  const actualContracts = new Map(actual.contracts.map((c) => [c.fnName, c]));
  for (const [fnName, lc] of lockedContracts) {
    const ac = actualContracts.get(fnName);
    if (ac === undefined) {
      diffs.push(`contract '${fnName}' was removed (- locked sig: ${truncateSpecDiff(prettyCanonicalType(lc.sig))})`);
    } else if (canonicalJsonString(lc) !== canonicalJsonString(ac)) {
      const sub: string[] = [];
      const lines: string[] = [];
      const lArity = canonicalFnSigArity(lc.sig);
      const aArity = canonicalFnSigArity(ac.sig);
      const lPNames = placeholderParams(lArity);
      const aPNames = placeholderParams(aArity);

      if (lc.sig !== ac.sig) {
        sub.push("sig");
        const pair = truncateDiffPair(prettyCanonicalType(lc.sig), prettyCanonicalType(ac.sig));
        lines.push(`- locked sig: ${pair.locked}`);
        lines.push(`+ actual sig: ${pair.actual}`);
      }
      if (lc.reqIr !== ac.reqIr) {
        sub.push("requires IR");
        const lReq = prettyCanonicalTerm(lc.reqIr, {
          bindNames: [...lPNames, ...locked.depNames],
          depExports: lockedDepExports,
          impBase: lArity,
        });
        const aReq = prettyCanonicalTerm(ac.reqIr, {
          bindNames: [...aPNames, ...actual.depNames],
          depExports: actualDepExports,
          impBase: aArity,
        });
        const pair = truncateDiffPair(lReq, aReq);
        lines.push(`- locked requires: ${pair.locked}`);
        lines.push(`+ actual requires: ${pair.actual}`);
      }
      if (lc.ensIr !== ac.ensIr) {
        sub.push("ensures IR");
        const lEns = prettyCanonicalTerm(lc.ensIr, {
          bindNames: ["res", ...lPNames, ...locked.depNames],
          depExports: lockedDepExports,
          impBase: 1 + lArity,
        });
        const aEns = prettyCanonicalTerm(ac.ensIr, {
          bindNames: ["res", ...aPNames, ...actual.depNames],
          depExports: actualDepExports,
          impBase: 1 + aArity,
        });
        const pair = truncateDiffPair(lEns, aEns);
        lines.push(`- locked ensures: ${pair.locked}`);
        lines.push(`+ actual ensures: ${pair.actual}`);
      }
      if (canonicalJsonString(lc.paramRefsIr) !== canonicalJsonString(ac.paramRefsIr)) {
        sub.push("param RefOf IR");
        const maxLen = Math.max(lc.paramRefsIr.length, ac.paramRefsIr.length);
        for (let i = 0; i < maxLen; i++) {
          const lr = lc.paramRefsIr[i];
          const ar = ac.paramRefsIr[i];
          if (lr !== ar) {
            const pair = truncateDiffPair(
              lr !== undefined ? prettyCanonicalRef(lr, lockedCtx) : "<none>",
              ar !== undefined ? prettyCanonicalRef(ar, actualCtx) : "<none>",
            );
            lines.push(`- locked param[${i}] RefOf: ${pair.locked}`);
            lines.push(`+ actual param[${i}] RefOf: ${pair.actual}`);
          }
        }
      }
      if (lc.retRefIr !== ac.retRefIr) {
        sub.push("return RefOf IR");
        const pair = truncateDiffPair(
          prettyCanonicalRef(lc.retRefIr, lockedCtx),
          prettyCanonicalRef(ac.retRefIr, actualCtx),
        );
        lines.push(`- locked return RefOf: ${pair.locked}`);
        lines.push(`+ actual return RefOf: ${pair.actual}`);
      }
      const header = `contract '${fnName}' changed (${sub.length > 0 ? sub.join(", ") : "spec"})`;
      diffs.push(formatDiffBlock(header, lines));
    }
  }
  for (const [fnName, ac] of actualContracts) {
    if (!lockedContracts.has(fnName)) {
      diffs.push(`contract '${fnName}' was added (+ actual sig: ${truncateSpecDiff(prettyCanonicalType(ac.sig))})`);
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
      const lines: string[] = [];

      if (le.isBoundary !== ae.isBoundary) {
        sub.push("boundary flag");
        lines.push(`- locked boundary: ${le.isBoundary}`);
        lines.push(`+ actual boundary: ${ae.isBoundary}`);
      }
      if (canonicalJsonString(le.allowedCaps) !== canonicalJsonString(ae.allowedCaps)) {
        sub.push("allowedCaps");
        lines.push(`allowedCaps: ${formatStringListChange(le.allowedCaps, ae.allowedCaps)}`);
      }
      if (canonicalJsonString(le.allowedRes) !== canonicalJsonString(ae.allowedRes)) {
        sub.push("allowedRes");
        lines.push(`allowedRes: ${formatStringListChange(le.allowedRes, ae.allowedRes)}`);
      }
      if (le.retTy !== ae.retTy || le.retRefIr !== ae.retRefIr) {
        sub.push("return type/RefOf");
        if (le.retTy !== ae.retTy) {
          const pair = truncateDiffPair(prettyCanonicalType(le.retTy), prettyCanonicalType(ae.retTy));
          lines.push(`- locked return type: ${pair.locked}`);
          lines.push(`+ actual return type: ${pair.actual}`);
        }
        if (le.retRefIr !== ae.retRefIr) {
          const pair = truncateDiffPair(
            prettyCanonicalRef(le.retRefIr, lockedCtx),
            prettyCanonicalRef(ae.retRefIr, actualCtx),
          );
          lines.push(`- locked return RefOf: ${pair.locked}`);
          lines.push(`+ actual return RefOf: ${pair.actual}`);
        }
      }
      if (
        canonicalJsonString(le.params) !== canonicalJsonString(ae.params) ||
        canonicalJsonString(le.paramRefsIr) !== canonicalJsonString(ae.paramRefsIr)
      ) {
        sub.push("params/RefOf");
        const maxLen = Math.max(
          le.params.length,
          ae.params.length,
          le.paramRefsIr.length,
          ae.paramRefsIr.length,
        );
        for (let i = 0; i < maxLen; i++) {
          const lt = le.params[i];
          const at = ae.params[i];
          if (lt !== at) {
            lines.push(`- locked param[${i}] type: ${lt !== undefined ? truncateSpecDiff(prettyCanonicalType(lt)) : "<none>"}`);
            lines.push(`+ actual param[${i}] type: ${at !== undefined ? truncateSpecDiff(prettyCanonicalType(at)) : "<none>"}`);
          }
          const lr = le.paramRefsIr[i];
          const ar = ae.paramRefsIr[i];
          if (lr !== ar) {
            lines.push(
              `- locked param[${i}] RefOf: ${lr !== undefined ? truncateSpecDiff(prettyCanonicalRef(lr, lockedCtx)) : "<none>"}`,
            );
            lines.push(
              `+ actual param[${i}] RefOf: ${ar !== undefined ? truncateSpecDiff(prettyCanonicalRef(ar, actualCtx)) : "<none>"}`,
            );
          }
        }
      }
      if (
        canonicalJsonString(le.capSpecs) !== canonicalJsonString(ae.capSpecs) ||
        canonicalJsonString(le.resSpecs) !== canonicalJsonString(ae.resSpecs)
      ) {
        sub.push("cap/res specs");
        const lCaps = new Map(le.capSpecs.map((s) => [s.capName, s]));
        const aCaps = new Map(ae.capSpecs.map((s) => [s.capName, s]));
        for (const name of [...new Set([...lCaps.keys(), ...aCaps.keys()])].sort(compareLex)) {
          const lc = lCaps.get(name);
          const ac = aCaps.get(name);
          if (lc !== undefined && ac === undefined) {
            lines.push(`- locked capSpec: ${formatCapSpec(lc)}`);
          } else if (lc === undefined && ac !== undefined) {
            lines.push(`+ actual capSpec: ${formatCapSpec(ac)}`);
          } else if (lc !== undefined && ac !== undefined && canonicalJsonString(lc) !== canonicalJsonString(ac)) {
            lines.push(`- locked capSpec: ${formatCapSpec(lc)}`);
            lines.push(`+ actual capSpec: ${formatCapSpec(ac)}`);
          }
        }
        const lRess = new Map(le.resSpecs.map((s) => [s.resName, s]));
        const aRess = new Map(ae.resSpecs.map((s) => [s.resName, s]));
        for (const name of [...new Set([...lRess.keys(), ...aRess.keys()])].sort(compareLex)) {
          const lr = lRess.get(name);
          const ar = aRess.get(name);
          if (lr !== undefined && ar === undefined) {
            lines.push(`- locked resSpec: ${formatResSpec(lr)}`);
          } else if (lr === undefined && ar !== undefined) {
            lines.push(`+ actual resSpec: ${formatResSpec(ar)}`);
          } else if (lr !== undefined && ar !== undefined && canonicalJsonString(lr) !== canonicalJsonString(ar)) {
            lines.push(`- locked resSpec: ${formatResSpec(lr)}`);
            lines.push(`+ actual resSpec: ${formatResSpec(ar)}`);
          }
        }
      }
      if (le.allPurePublic !== ae.allPurePublic) {
        sub.push("secret observability");
        lines.push(`- locked secret-noninterfering: ${le.allPurePublic}`);
        lines.push(`+ actual secret-noninterfering: ${ae.allPurePublic}`);
      }
      const header = `effect '${fnName}' changed (${sub.length > 0 ? sub.join(", ") : "spec"})`;
      diffs.push(formatDiffBlock(header, lines));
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
      const lPretty = prettyCanonicalTerm(lBody, {
        bindNames: locked.depNames,
        depExports: lockedDepExports,
        impBase: 0,
      });
      const aPretty = prettyCanonicalTerm(aBody, {
        bindNames: actual.depNames,
        depExports: actualDepExports,
        impBase: 0,
      });
      const pair = truncateDiffPair(lPretty, aPretty);
      diffs.push(
        formatDiffBlock(`spec-referenced export '${expName}' body changed (cross-module spec closure)`, [
          `- locked body: ${pair.locked}`,
          `+ actual body: ${pair.actual}`,
        ]),
      );
    }
  }
  for (const [expName, aBody] of actualRefs) {
    if (!lockedRefs.has(expName)) {
      const aPretty = prettyCanonicalTerm(aBody, {
        bindNames: actual.depNames,
        depExports: actualDepExports,
        impBase: 0,
      });
      diffs.push(
        formatDiffBlock(`spec-referenced export '${expName}' entered cross-module spec closure`, [
          `+ actual body: ${truncateSpecDiff(aPretty)}`,
        ]),
      );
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

function formatModuleDriftMessage(modName: string, diffs: readonly string[]): string {
  const hasMultiline = diffs.some((d) => d.includes("\n"));
  if (!hasMultiline && diffs.length === 1) {
    return `SpecLock rejected (re-review needed: yes): module '${modName}' Spec drifted (${diffs[0]}).`;
  }
  const body = diffs.map((d) => `  * ${d}`).join("\n");
  return `SpecLock rejected (re-review needed: yes): module '${modName}' Spec drifted:\n${body}`;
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
  const modManifestMap = new Map<string, ModuleManifest>();
  for (const m of modules) {
    modFilePath.set(m.modName, m.filePath);
    modManifestMap.set(m.modName, m);
  }

  const lockedCtx = buildPrettyContext(Object.values(lock.modules).map((m) => m.spec));
  const actualCtx = buildPrettyContext(normalized.modules);

  const diagnostics: Diagnostic[] = [];
  const moduleDiffMap = new Map<string, string[]>();
  const driftedModSet = new Set<string>();

  const recordModDiff = (modName: string, items: readonly string[]): void => {
    driftedModSet.add(modName);
    const existing = moduleDiffMap.get(modName) ?? [];
    existing.push(...items);
    moduleDiffMap.set(modName, existing);
  };

  // 1. Γ.defects must be empty (REFUTED / proved VACUOUS [S] / ABSTRACT_FAIL / SPARSE [T])
  for (const d of residual.defects) {
    recordModDiff(d.modName, [`residual defect [${d.stratum} ${d.kind}] in '${d.fnName}': ${d.detail}`]);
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
    const brandDiffLines = describeBrandListDiff(lockedBrands, normalized.brands);
    const msg =
      brandDiffLines.length > 0
        ? `SpecLock rejected (re-review needed: yes): project Brand/Opaque registry drifted from locked Spec:\n${brandDiffLines.map((l) => `  ${l}`).join("\n")}`
        : `SpecLock rejected (re-review needed: yes): project Brand/Opaque registry drifted from locked Spec.`;
    diagnostics.push({
      filePath: "",
      code: "E_FIBER_DRIFT",
      message: msg,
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
      recordModDiff(modName, ["locked module was removed"]);
      diagnostics.push({
        filePath: "",
        code: "E_FIBER_DRIFT",
        message: `SpecLock rejected (re-review needed: yes): locked module '${modName}' was removed.`,
        span: { line: 1, col: 1 },
      });
    } else {
      const actualHash = sha256Canonical(actualMod);
      if (actualHash !== lockedEntry.specHash) {
        const diffs = describeModuleSpecDiff(lockedEntry.spec, actualMod, lockedCtx, actualCtx);
        recordModDiff(modName, diffs);
        diagnostics.push({
          filePath: modFilePath.get(modName) ?? "",
          code: "E_FIBER_DRIFT",
          message: formatModuleDriftMessage(modName, diffs),
          span: { line: 1, col: 1 },
        });
      }
    }
  }
  for (const mod of normalized.modules) {
    if (!Object.hasOwn(lock.modules, mod.modName)) {
      recordModDiff(mod.modName, ["unlocked module added outside locked Spec fiber"]);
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
      if (modName.length > 0) {
        recordModDiff(modName, [`new [T] kernel residual '${key}' (count=${actCount}, locked=${lockCount})`]);
      }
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

  // Count local [T] kernel residuals per module
  const localKernelCounts = new Map<string, number>();
  for (const k of residual.kernel) {
    localKernelCounts.set(k.modName, (localKernelCounts.get(k.modName) ?? 0) + 1);
  }

  const allModNames = [...new Set([...lockedModNames, ...normalized.modules.map((m) => m.modName)])].sort(
    compareLex,
  );
  const shortHash = actualProjectHash.slice(0, 19);

  if (diagnostics.length === 0) {
    if (residual.kernel.length === 0) {
      const theorem = "linkedProject_proved_fiber_refactor_no_rereview" as const;
      const modResults: ModuleSpecLockResult[] = normalized.modules.map((m) => {
        const mm = modManifestMap.get(m.modName);
        const provedClaims = mm ? mm.claims.map((c) => c.fnName) : [];
        return {
          modName: m.modName,
          status: "proved",
          reReviewNeeded: false,
          theorem,
          provedClaims,
          retestedClaims: [],
          kernelResidualCount: 0,
          diffs: [],
        };
      });
      const summary = `re-review needed: no (for locked Spec [${shortHash}...]; 0 defects, 0 [T] kernel residuals, Γ_new.env ⊆ Γ_locked.env [${residual.env.length} [E] env] — backed by ${theorem}; unspecified behavior & Eff call counts remain outside Spec)`;
      return {
        ok: true,
        status: "proved",
        reReviewNeeded: false,
        theorem,
        projectSpecHash: actualProjectHash,
        lockedProjectSpecHash: lock.projectSpecHash,
        summary,
        provedModules: modResults.map((r) => r.modName),
        retestedModules: [],
        driftedModules: [],
        modules: modResults,
        diagnostics: [],
      };
    }

    // Mixed [P] + [T] or all-[T] project with Spec unchanged & Γ_new ⊆ Γ_locked:
    // Top-level stays strictly honest (`status: "retested"`, `reReviewNeeded: true`, `theorem: null`),
    // while each module whose local obligations are 100% frame-proved AND whose claims have zero
    // transitive [T] dependencies receives per-module theorem-backed `reReviewNeeded: false` via
    // `SoundTs.linkedProject_proved_modules_fiber_refactor_no_rereview`!
    const modTheorem = "linkedProject_proved_modules_fiber_refactor_no_rereview" as const;
    const modResults: ModuleSpecLockResult[] = normalized.modules.map((m) => {
      const mm = modManifestMap.get(m.modName);
      const kernelCount = localKernelCounts.get(m.modName) ?? 0;
      const provedClaims: string[] = [];
      const retestedClaims: string[] = [];
      if (mm !== undefined) {
        for (const c of mm.claims) {
          if (c.verdict === "PROVED" && c.stratum === "[P]" && c.frameCertified === true) {
            provedClaims.push(c.fnName);
          } else {
            retestedClaims.push(c.fnName);
          }
        }
      }
      const allOblsFrameProved =
        mm !== undefined &&
        mm.obligations.every(
          (o) => o.verdict === "PROVED" && o.stratum === "[P]" && o.frameCertified === true,
        );
      const isProvedMod = kernelCount === 0 && allOblsFrameProved && retestedClaims.length === 0;
      return {
        modName: m.modName,
        status: isProvedMod ? "proved" : "retested",
        reReviewNeeded: !isProvedMod,
        theorem: isProvedMod ? modTheorem : null,
        provedClaims,
        retestedClaims,
        kernelResidualCount: kernelCount,
        diffs: [],
      };
    });

    const provedModules = modResults.filter((r) => r.status === "proved").map((r) => r.modName);
    const retestedModules = modResults.filter((r) => r.status === "retested").map((r) => r.modName);

    let summary: string;
    if (provedModules.length > 0) {
      const retestedDetail = modResults
        .filter((r) => r.status === "retested")
        .map((r) =>
          r.retestedClaims.length > 0 ? `${r.modName} (${r.retestedClaims.join(", ")})` : r.modName,
        )
        .join(", ");
      summary =
        `re-review needed: partial (Spec unchanged [${shortHash}...], 0 defects, Γ_new ⊆ Γ_locked; re-tested, not formally proved project-wide)\n` +
        `//   [P] no re-review needed (${provedModules.length} module(s)): ${provedModules.join(", ")} — backed by ${modTheorem}\n` +
        `//   [T] re-review required (${retestedModules.length} module(s), ${residual.kernel.length} residual(s)): ${retestedDetail}`;
    } else {
      summary = `re-review needed: yes (Spec unchanged [${shortHash}...], 0 defects, Γ_new ⊆ Γ_locked, but ${residual.kernel.length} [T] kernel residual(s) were re-tested, not formally proved — review required for [T] bodies)`;
    }

    return {
      ok: true,
      status: "retested",
      reReviewNeeded: true,
      theorem: null,
      projectSpecHash: actualProjectHash,
      lockedProjectSpecHash: lock.projectSpecHash,
      summary,
      provedModules,
      retestedModules,
      driftedModules: [],
      modules: modResults,
      diagnostics: [],
    };
  }

  // Drift case: project-wide `extractProjectSpec p₂ = spec` failed, so NO module claims a theorem!
  const driftModResults: ModuleSpecLockResult[] = allModNames.map((modName) => {
    const mm = modManifestMap.get(modName);
    const kernelCount = localKernelCounts.get(modName) ?? 0;
    const provedClaims: string[] = [];
    const retestedClaims: string[] = [];
    if (mm !== undefined) {
      for (const c of mm.claims) {
        if (c.verdict === "PROVED" && c.stratum === "[P]" && c.frameCertified === true) {
          provedClaims.push(c.fnName);
        } else {
          retestedClaims.push(c.fnName);
        }
      }
    }
    const isDrifted = driftedModSet.has(modName);
    return {
      modName,
      status: isDrifted ? "drift" : "retested",
      reReviewNeeded: true,
      theorem: null,
      provedClaims,
      retestedClaims,
      kernelResidualCount: kernelCount,
      diffs: moduleDiffMap.get(modName) ?? [],
    };
  });
  const driftedModules = driftModResults.filter((r) => r.status === "drift").map((r) => r.modName);

  const summary = `re-review needed: yes (${diagnostics.length} E_FIBER_DRIFT violation(s); actual=${shortHash}..., locked=${lock.projectSpecHash.slice(0, 19)}...)`;
  return {
    ok: false,
    status: "drift",
    reReviewNeeded: true,
    theorem: null,
    projectSpecHash: actualProjectHash,
    lockedProjectSpecHash: lock.projectSpecHash,
    summary,
    provedModules: [],
    retestedModules: driftModResults.filter((r) => r.status === "retested").map((r) => r.modName),
    driftedModules,
    modules: driftModResults,
    diagnostics,
  };
}
