import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import {
  BASELINE_SCHEMA_VERSION,
  buildGradeBaseline,
  checkSources,
  compareGradeBaseline,
  formatGradeBaseline,
  parseGradeBaseline,
  stratumRank,
  verdictRank,
  type GradeBaseline,
  type KernelCheckResult,
  type ModuleManifest,
  type OblVerdict,
} from "@sound-ts/cli";

const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(TESTS_DIR, "..");
const CLI_DIST_ENTRY = path.resolve(REPO_ROOT, "packages/cli/dist/cli.js");

function makeTempDir(prefix: string): string {
  return fs.mkdtempSync(path.join(os.tmpdir(), prefix));
}

function makeFakeModule(
  modName: string,
  claims: ReadonlyArray<{
    readonly fnName: string;
    readonly stratum: "[P]" | "[S]" | "[T]" | "[E]";
    readonly verdict?: OblVerdict;
  }>,
): ModuleManifest {
  const resolveVerdict = (c: {
    readonly stratum: "[P]" | "[S]" | "[T]" | "[E]";
    readonly verdict?: OblVerdict;
  }): OblVerdict =>
    c.verdict ?? (c.stratum === "[P]" ? "PROVED" : c.stratum === "[T]" ? "TESTED" : "VACUOUS");
  return {
    modName,
    filePath: `${modName}.sound.ts`,
    deps: [],
    exports: [],
    exportKinds: {},
    shapes: [],
    brands: [],
    secrets: [],
    wrapGates: [],
    grade: "PROVED",
    stratum: "[P]",
    claimCounts: {
      proved: claims.filter((c) => resolveVerdict(c) === "PROVED").length,
      tested: claims.filter((c) => resolveVerdict(c) === "TESTED").length,
      sparse: claims.filter((c) => resolveVerdict(c) === "SPARSE").length,
      vacuous: claims.filter((c) => resolveVerdict(c) === "VACUOUS").length,
      refuted: 0,
    },
    claims: claims.map((c) => {
      const v = resolveVerdict(c);
      return {
        fnName: c.fnName,
        isEffect: false,
        localVerdict: v,
        localStratum: c.stratum,
        verdict: v,
        stratum: c.stratum,
        oblCount: 1,
        deps: [],
      };
    }),
    contracts: [],
    effects: [],
    obligations: [],
  };
}

describe("Wave 3a: Per-Claim Grading Ledger (#12a) & CI Baseline Grade Ratchet", () => {
  it("1. Non-contamination proof: [P] claim is NOT poisoned by unrelated [T] sibling, while caller of [T] inherits [T] (zero laundering)", () => {
    const scopeSrc = `
import type { List, Refined } from "sound-ts";

export type ScopeName = "read" | "write" | "admin";

const isScopeGrantableToEns = (
  granted: ScopeName,
  requested: ScopeName,
  res: boolean,
): boolean => (requested === granted ? res === true : true);

export const isScopeGrantableTo: Refined<
  (granted: ScopeName, requested: ScopeName) => boolean,
  typeof isScopeGrantableToEns
> = (granted, requested) => granted === "admin" || granted === requested;

const scopesCoverEns = (
  granted: List<ScopeName>,
  requested: ScopeName,
  res: boolean,
): boolean => (res ? granted.length > 0 : true);

export const scopesCover: Refined<
  (granted: List<ScopeName>, requested: ScopeName) => boolean,
  typeof scopesCoverEns
> = (granted, requested) =>
  granted.reduce((acc: boolean, g: ScopeName) => acc || g === requested || g === "admin", false);
`;

    const mcpSrc = `
import type { Refined } from "sound-ts";
import { isScopeGrantableTo, type ScopeName } from "./scope.sound.ts";

const checkPolicyEns = (
  granted: ScopeName,
  requested: ScopeName,
  res: boolean,
): boolean => (requested === granted ? res === true : true);

export const checkPolicy: Refined<
  (granted: ScopeName, requested: ScopeName) => boolean,
  typeof checkPolicyEns
> = (granted, requested) => isScopeGrantableTo(granted, requested);
`;

    const callerSrc = `
import type { Refined } from "sound-ts";
import { scopesCover, type ScopeName } from "./scope.sound.ts";

const useCoverEns = (
  _requested: ScopeName,
  res: boolean,
): boolean => res === true || res === false;

export const useCover: Refined<
  (requested: ScopeName) => boolean,
  typeof useCoverEns
> = (requested) => scopesCover([requested], requested);
`;

    const res = checkSources({
      "scope.sound.ts": scopeSrc,
      "mcp.sound.ts": mcpSrc,
      "caller.sound.ts": callerSrc,
    });
    assert.equal(res.ok, true, JSON.stringify(res));

    const byName = new Map(res.modules.map((m) => [m.modName, m]));

    // scope module: conservative whole-module grade stays TESTED [T], per-claim ledger separates [P] & [T]
    const scopeMod = byName.get("scope")!;
    assert.equal(scopeMod.grade, "TESTED");
    assert.equal(scopeMod.stratum, "[T]");
    assert.deepEqual(scopeMod.claimCounts, { proved: 1, tested: 1, sparse: 0, vacuous: 0, refuted: 0 });
    assert.deepEqual(
      scopeMod.claims.map((c) => c.fnName),
      ["isScopeGrantableTo", "scopesCover"],
    );

    const grantableClaim = scopeMod.claims.find((c) => c.fnName === "isScopeGrantableTo")!;
    assert.equal(grantableClaim.verdict, "PROVED");
    assert.equal(grantableClaim.stratum, "[P]");
    assert.equal(grantableClaim.localVerdict, "PROVED");
    assert.equal(grantableClaim.localStratum, "[P]");
    assert.equal(grantableClaim.frameCertified, true);
    assert.equal(grantableClaim.isEffect, false);
    assert.equal(grantableClaim.oblCount, 1);
    assert.deepEqual(grantableClaim.deps, []);

    const coverClaim = scopeMod.claims.find((c) => c.fnName === "scopesCover")!;
    assert.equal(coverClaim.verdict, "TESTED");
    assert.equal(coverClaim.stratum, "[T]");
    assert.equal(coverClaim.localVerdict, "TESTED");
    assert.equal(coverClaim.localStratum, "[T]");
    assert.equal(coverClaim.frameCertified, false);
    assert.equal(coverClaim.oblCount, 1);
    assert.deepEqual(coverClaim.deps, []);

    // mcp module: imports ONLY isScopeGrantableTo -> checkPolicy claim stays PROVED [P]!
    const mcpMod = byName.get("mcp")!;
    // Conservative whole-module grade remains TESTED [T] (backed by verifiedProject_transitive_contracts_gradedCert)
    assert.equal(mcpMod.grade, "TESTED");
    assert.equal(mcpMod.stratum, "[T]");
    assert.deepEqual(mcpMod.claimCounts, { proved: 1, tested: 0, sparse: 0, vacuous: 0, refuted: 0 });
    const policyClaim = mcpMod.claims.find((c) => c.fnName === "checkPolicy")!;
    assert.equal(policyClaim.verdict, "PROVED");
    assert.equal(policyClaim.stratum, "[P]");
    assert.equal(policyClaim.localVerdict, "PROVED");
    assert.equal(policyClaim.localStratum, "[P]");
    assert.equal(policyClaim.frameCertified, true);
    assert.deepEqual(policyClaim.deps, [
      { modName: "scope", fnName: "isScopeGrantableTo", stratum: "[P]" },
    ]);

    // caller module: calls scopesCover -> EVEN THOUGH local ensures is PROVED [P], claim inherits TESTED [T]!
    const callerMod = byName.get("caller")!;
    assert.equal(callerMod.grade, "TESTED");
    assert.equal(callerMod.stratum, "[T]");
    assert.deepEqual(callerMod.claimCounts, { proved: 0, tested: 1, sparse: 0, vacuous: 0, refuted: 0 });
    const useCoverClaim = callerMod.claims.find((c) => c.fnName === "useCover")!;
    assert.equal(useCoverClaim.localVerdict, "PROVED");
    assert.equal(useCoverClaim.localStratum, "[P]");
    assert.equal(useCoverClaim.verdict, "TESTED");
    assert.equal(useCoverClaim.stratum, "[T]");
    assert.equal(useCoverClaim.frameCertified, false);
    assert.deepEqual(useCoverClaim.deps, [
      { modName: "scope", fnName: "scopesCover", stratum: "[T]" },
    ]);

    // Text manifest renders mixed summary header + crisp claims section with honest given/independent notes
    assert.match(
      res.manifest,
      /module scope \(scope\.sound\.ts\) \[grade=TESTED \[T\]; claims: 1 \[P\], 1 \[T\]\]/,
    );
    assert.match(
      res.manifest,
      /- \[PROVED \[P\]\] isScopeGrantableTo \(local \[P\]; independent of module \[T\]\)/,
    );
    assert.match(res.manifest, /- \[TESTED \[T\]\] scopesCover/);
    assert.match(
      res.manifest,
      /module mcp \(mcp\.sound\.ts\) \[grade=TESTED \[T\]; claims: 1 \[P\]\]/,
    );
    assert.match(
      res.manifest,
      /- \[PROVED \[P\]\] checkPolicy \(given: scope\.isScopeGrantableTo \[P\]; local \[P\]; independent of module \[T\]\)/,
    );
    assert.match(res.manifest, /- \[TESTED \[T\]\] useCover \(given: scope\.scopesCover \[T\]\)/);
  });

  it("2. Transitive non-laundering across private helpers, aliased imports, and Eff functions", () => {
    const libSrc = `
import type { Refined } from "sound-ts";

const linEns = (x: bigint, res: bigint): boolean => res === x + x;
export const doubleLin: Refined<(x: bigint) => bigint, typeof linEns> = (x) => x + x;

const sqEns = (x: bigint, res: bigint): boolean => res >= 0n;
export const squareNonlin: Refined<(x: bigint) => bigint, typeof sqEns> = (x) => x * x;
`;

    const appSrc = `
import { Eff, Shape, boundary, type Capability, type Data, type Refined } from "sound-ts";
import { doubleLin as fastDouble, squareNonlin as slowSq } from "./lib.sound.ts";

function privateRelay(x: bigint): bigint {
  return slowSq(x);
}

const viaHelperEns = (_x: bigint, res: bigint): boolean => res === res;
export const usesPrivateRelay: Refined<(x: bigint) => bigint, typeof viaHelperEns> = (x) =>
  privateRelay(x);

const cleanEns = (x: bigint, res: bigint): boolean => res === x + x;
export const usesCleanAlias: Refined<(x: bigint) => bigint, typeof cleanEns> = (x) =>
  fastDouble(x);

export type LogCaps = Data<{ log: Capability<"log", bigint, string> }>;
export const LogCapsShape = Shape.capRecord({ log: Shape.cap("log", Shape.str) });

export const effClean = boundary(
  [Shape.big, LogCapsShape],
  (x: bigint, caps: LogCaps): Eff<"log", bigint> =>
    Eff.do(function* () {
      const y = fastDouble(x);
      yield* caps.log(y);
      return y;
    }),
);

export const effTainted = boundary(
  [Shape.big, LogCapsShape],
  (x: bigint, caps: LogCaps): Eff<"log", bigint> =>
    Eff.do(function* () {
      const y = privateRelay(x);
      yield* caps.log(y);
      return y;
    }),
);
`;

    const res = checkSources({ "lib.sound.ts": libSrc, "app.sound.ts": appSrc });
    assert.equal(res.ok, true, JSON.stringify(res));

    const appMod = res.modules.find((m) => m.modName === "app")!;
    assert.deepEqual(appMod.claimCounts, { proved: 2, tested: 2, sparse: 0, vacuous: 0, refuted: 0 });
    assert.deepEqual(
      appMod.claims.map((c) => c.fnName),
      ["usesPrivateRelay", "usesCleanAlias", "effClean", "effTainted"],
    );

    const viaRelay = appMod.claims.find((c) => c.fnName === "usesPrivateRelay")!;
    assert.equal(viaRelay.localStratum, "[P]");
    assert.equal(viaRelay.verdict, "TESTED");
    assert.equal(viaRelay.stratum, "[T]");
    assert.deepEqual(viaRelay.deps, [{ modName: "lib", fnName: "squareNonlin", stratum: "[T]" }]);

    const cleanAlias = appMod.claims.find((c) => c.fnName === "usesCleanAlias")!;
    assert.equal(cleanAlias.verdict, "PROVED");
    assert.equal(cleanAlias.stratum, "[P]");
    assert.deepEqual(cleanAlias.deps, [{ modName: "lib", fnName: "doubleLin", stratum: "[P]" }]);

    const effClean = appMod.claims.find((c) => c.fnName === "effClean")!;
    assert.equal(effClean.isEffect, true);
    assert.equal(effClean.verdict, "PROVED");
    assert.equal(effClean.stratum, "[P]");
    assert.deepEqual(effClean.deps, [{ modName: "lib", fnName: "doubleLin", stratum: "[P]" }]);

    const effTainted = appMod.claims.find((c) => c.fnName === "effTainted")!;
    assert.equal(effTainted.isEffect, true);
    assert.equal(effTainted.localStratum, "[P]");
    assert.equal(effTainted.verdict, "TESTED");
    assert.equal(effTainted.stratum, "[T]");
    assert.deepEqual(effTainted.deps, [{ modName: "lib", fnName: "squareNonlin", stratum: "[T]" }]);
  });

  it("3. Unit tests for buildGradeBaseline, compareGradeBaseline, formatGradeBaseline, and parseGradeBaseline", () => {
    assert.equal(stratumRank("[P]"), 3);
    assert.equal(stratumRank("[S]"), 2);
    assert.equal(stratumRank("[T]"), 1);
    assert.equal(stratumRank("[E]"), 0);
    assert.equal(verdictRank("PROVED"), 5);
    assert.equal(verdictRank("TESTED"), 4);
    assert.equal(verdictRank("SPARSE"), 3);
    assert.equal(verdictRank("VACUOUS"), 2);
    assert.equal(verdictRank("ABSTRACT_FAIL"), 1);
    assert.equal(verdictRank("REFUTED"), 0);

    const mods: readonly ModuleManifest[] = [
      makeFakeModule("zmod", [
        { fnName: "zeta", stratum: "[T]" },
        { fnName: "alpha", stratum: "[P]" },
      ]),
      makeFakeModule("amod", [
        { fnName: "beta", stratum: "[E]" },
        { fnName: "gamma", stratum: "[S]" },
      ]),
    ];

    const baseline = buildGradeBaseline(mods);
    assert.equal(baseline.schemaVersion, BASELINE_SCHEMA_VERSION);
    // Keys MUST be sorted lexicographically
    assert.deepEqual(Object.keys(baseline.claims), [
      "amod.beta",
      "amod.gamma",
      "zmod.alpha",
      "zmod.zeta",
    ]);
    assert.deepEqual(baseline.claims, {
      "amod.beta": "[E]",
      "amod.gamma": "[S]",
      "zmod.alpha": "[P]",
      "zmod.zeta": "[T]",
    });
    assert.deepEqual(baseline.verdicts, {
      "amod.beta": "VACUOUS",
      "amod.gamma": "VACUOUS",
      "zmod.alpha": "PROVED",
      "zmod.zeta": "TESTED",
    });

    // Roundtrip formatting + parsing preserves exact sorted JSON
    const formatted = formatGradeBaseline(baseline);
    assert.deepEqual(parseGradeBaseline(formatted), baseline);

    // Equal (verdict, stratum) -> PASS
    assert.deepEqual(compareGradeBaseline(baseline, mods), []);

    // Improvements (VACUOUS [E]/[S] -> TESTED [T] -> PROVED [P]) + newly added claims -> PASS
    const improvedMods: readonly ModuleManifest[] = [
      makeFakeModule("zmod", [
        { fnName: "zeta", stratum: "[P]" },
        { fnName: "alpha", stratum: "[P]" },
        { fnName: "brandNew", stratum: "[T]" },
      ]),
      makeFakeModule("amod", [
        { fnName: "beta", stratum: "[T]" },
        { fnName: "gamma", stratum: "[T]" }, // VACUOUS [S] -> TESTED [T] is an improvement!
      ]),
    ];
    assert.deepEqual(compareGradeBaseline(baseline, improvedMods), []);

    // Regressions (PROVED [P] -> TESTED [T], TESTED [T] -> SPARSE [T], TESTED [T] -> VACUOUS [S], VACUOUS [S] -> VACUOUS [E], deleted claim) -> E_GRADE_REGRESSION
    const sparseReg = compareGradeBaseline(baseline, [
      makeFakeModule("zmod", [
        { fnName: "zeta", stratum: "[T]", verdict: "SPARSE" },
        { fnName: "alpha", stratum: "[P]" },
      ]),
      makeFakeModule("amod", [
        { fnName: "beta", stratum: "[E]" },
        { fnName: "gamma", stratum: "[S]" },
      ]),
    ]);
    assert.equal(sparseReg.length, 1, JSON.stringify(sparseReg));
    assert.equal(sparseReg[0]?.code, "E_GRADE_REGRESSION");
    assert.match(sparseReg[0]?.message ?? "", /TESTED \[T\] to SPARSE \[T\]/);

    const regressedMods: readonly ModuleManifest[] = [
      makeFakeModule("zmod", [
        { fnName: "zeta", stratum: "[S]", verdict: "VACUOUS" }, // TESTED [T] -> VACUOUS [S] MUST regress!
        { fnName: "alpha", stratum: "[T]" }, // PROVED [P] -> TESTED [T]
      ]),
      makeFakeModule("amod", [
        { fnName: "gamma", stratum: "[E]" }, // VACUOUS [S] -> VACUOUS [E]
        // amod.beta deleted!
      ]),
    ];
    const diags = compareGradeBaseline(baseline, regressedMods);
    assert.equal(diags.length, 4, JSON.stringify(diags));
    assert.ok(diags.every((d) => d.code === "E_GRADE_REGRESSION"));
    assert.ok(diags.some((d) => d.message.includes("'amod.beta'") && d.message.includes("missing")));
    assert.ok(diags.some((d) => d.message.includes("'amod.gamma'") && d.message.includes("[S] to [E]")));
    assert.ok(
      diags.some((d) => d.message.includes("'zmod.alpha'") && d.message.includes("PROVED [P] to TESTED [T]")),
    );
    assert.ok(
      diags.some((d) => d.message.includes("'zmod.zeta'") && d.message.includes("TESTED [T] to VACUOUS [S]")),
    );

    // Backward-compatible legacy v1 baseline (no `verdicts` field) MUST ALSO catch TESTED [T] -> VACUOUS [S]!
    const legacyBaseline = parseGradeBaseline(
      JSON.stringify({ schemaVersion: 1, claims: { "zmod.zeta": "[T]" } }),
    );
    const legacyDiags = compareGradeBaseline(legacyBaseline, [
      makeFakeModule("zmod", [{ fnName: "zeta", stratum: "[S]", verdict: "VACUOUS" }]),
    ]);
    assert.equal(legacyDiags.length, 1, JSON.stringify(legacyDiags));
    assert.equal(legacyDiags[0]?.code, "E_GRADE_REGRESSION");
    assert.match(legacyDiags[0]?.message ?? "", /TESTED \[T\] to VACUOUS \[S\]/);

    // Invalid baseline JSON / schemaVersion rejected cleanly
    assert.throws(() => parseGradeBaseline("{not json"), /Invalid baseline JSON/);
    assert.throws(
      () => parseGradeBaseline(JSON.stringify({ schemaVersion: 99, claims: {} })),
      /Unsupported baseline schemaVersion/,
    );
    assert.throws(
      () => parseGradeBaseline(JSON.stringify({ schemaVersion: 1, claims: { "a.f": "[X]" } })),
      /Invalid stratum/,
    );
  });

  it("4. Real CLI subprocess ratchet: --write-baseline, pass on equal/improvement/addition, fail (exit 1, E_GRADE_REGRESSION) on [P]->[T], [T]->[E], and deleted claim", () => {
    const tmp = makeTempDir("soundts-baseline-cli-");
    try {
      const modFile = path.join(tmp, "math.sound.ts");
      const baselineFile = path.join(tmp, "ci/grade-baseline.json");

      const initialSrc = `
import type { Refined } from "sound-ts";

const linearEns = (x: bigint, res: bigint): boolean => res >= 0n;
const nonNegReq = (x: bigint): boolean => x >= 0n;
export const linearFn: Refined<(x: bigint) => bigint, typeof linearEns, typeof nonNegReq> = (x) =>
  x + x;

const nonlinEns = (x: bigint, res: bigint): boolean => res >= 0n;
export const nonlinFn: Refined<(x: bigint) => bigint, typeof nonlinEns> = (x) => x * x;
`;
      fs.writeFileSync(modFile, initialSrc, "utf8");

      // 4a. --write-baseline writes deterministic sorted JSON (schemaVersion: 1)
      const writeRun = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--write-baseline", baselineFile],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(writeRun.status, 0, `STDOUT:\n${writeRun.stdout}\nSTDERR:\n${writeRun.stderr}`);
      assert.equal(fs.existsSync(baselineFile), true);

      const rawBaseline = fs.readFileSync(baselineFile, "utf8");
      const parsedBaseline = JSON.parse(rawBaseline) as GradeBaseline;
      assert.equal(parsedBaseline.schemaVersion, 1);
      assert.deepEqual(Object.keys(parsedBaseline.claims), ["math.linearFn", "math.nonlinFn"]);
      assert.deepEqual(parsedBaseline.claims, {
        "math.linearFn": "[P]",
        "math.nonlinFn": "[T]",
      });

      // 4b. --baseline passes when claims remain identical
      const sameRun = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--baseline", baselineFile],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(sameRun.status, 0, sameRun.stderr);

      // 4c. --baseline passes when [T] improves to [P] AND a new claim is added
      const improvedSrc = `
import type { Refined } from "sound-ts";

const linearEns = (x: bigint, res: bigint): boolean => res >= 0n;
const nonNegReq = (x: bigint): boolean => x >= 0n;
export const linearFn: Refined<(x: bigint) => bigint, typeof linearEns, typeof nonNegReq> = (x) =>
  x + x;

const nonlinEns = (x: bigint, res: bigint): boolean => res >= 0n;
export const nonlinFn: Refined<(x: bigint) => bigint, typeof nonlinEns, typeof nonNegReq> = (x) =>
  x + x;

const addedEns = (x: bigint, res: bigint): boolean => res === x + 1n;
export const addedFn: Refined<(x: bigint) => bigint, typeof addedEns> = (x) => x + 1n;
`;
      fs.writeFileSync(modFile, improvedSrc, "utf8");
      const improvedRun = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--baseline", baselineFile],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(improvedRun.status, 0, improvedRun.stderr);

      // 4d. --baseline FAILS (exit 1, E_GRADE_REGRESSION) when [P] regresses to [T] (x + x -> x * x)
      const regressedPtoTSrc = `
import type { Refined } from "sound-ts";

const linearEns = (x: bigint, res: bigint): boolean => res >= 0n;
const nonNegReq = (x: bigint): boolean => x >= 0n;
export const linearFn: Refined<(x: bigint) => bigint, typeof linearEns, typeof nonNegReq> = (x) =>
  x * x;

const nonlinEns = (x: bigint, res: bigint): boolean => res >= 0n;
export const nonlinFn: Refined<(x: bigint) => bigint, typeof nonlinEns> = (x) => x * x;
`;
      fs.writeFileSync(modFile, regressedPtoTSrc, "utf8");

      const failTextRun = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--baseline", baselineFile],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(failTextRun.status, 1, `expected exit 1, got ${failTextRun.status}`);
      assert.match(failTextRun.stderr, /\[E_GRADE_REGRESSION\]/);
      assert.match(failTextRun.stderr, /math\.linearFn.*PROVED \[P\] to TESTED \[T\]/);

      const failJsonRun = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--baseline", baselineFile, "--json"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(failJsonRun.status, 1, `expected exit 1, got ${failJsonRun.status}`);
      const failJson = JSON.parse(failJsonRun.stdout) as {
        readonly ok: boolean;
        readonly diagnostics?: readonly { readonly code: string; readonly message: string }[];
      };
      assert.equal(failJson.ok, false);
      assert.equal(failJson.diagnostics?.length, 1);
      assert.equal(failJson.diagnostics?.[0]?.code, "E_GRADE_REGRESSION");
      assert.match(failJson.diagnostics?.[0]?.message ?? "", /math\.linearFn.*PROVED \[P\] to TESTED \[T\]/);

      // 4e. --baseline FAILS (exit 1, E_GRADE_REGRESSION) when TESTED [T] regresses to VACUOUS [S] (spec defect!)
      const regressedTtoVacSrc = `
import type { Refined } from "sound-ts";

const linearEns = (x: bigint, res: bigint): boolean => res >= 0n;
const nonNegReq = (x: bigint): boolean => x >= 0n;
export const linearFn: Refined<(x: bigint) => bigint, typeof linearEns, typeof nonNegReq> = (x) =>
  x + x;

const impossibleReq = (x: bigint): boolean => x > 10n && x < 5n;
const nonlinEns = (x: bigint, res: bigint): boolean => res >= 0n;
export const nonlinFn: Refined<(x: bigint) => bigint, typeof nonlinEns, typeof impossibleReq> = (x) =>
  x * x;
`;
      fs.writeFileSync(modFile, regressedTtoVacSrc, "utf8");
      const failTtoVacRun = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--baseline", baselineFile, "--json"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(failTtoVacRun.status, 1, `expected exit 1, got ${failTtoVacRun.status}`);
      const failTtoVacJson = JSON.parse(failTtoVacRun.stdout) as {
        readonly ok: boolean;
        readonly diagnostics?: readonly { readonly code: string; readonly message: string }[];
      };
      assert.equal(failTtoVacJson.ok, false);
      assert.ok(
        failTtoVacJson.diagnostics?.some(
          (d) => d.code === "E_GRADE_REGRESSION" && /math\.nonlinFn.*TESTED \[T\] to VACUOUS \[S\]/.test(d.message),
        ),
        JSON.stringify(failTtoVacJson),
      );

      // 4f. --baseline FAILS (exit 1, E_GRADE_REGRESSION) when a baselined claim is deleted
      const deletedClaimSrc = `
import type { Refined } from "sound-ts";

const linearEns = (x: bigint, res: bigint): boolean => res >= 0n;
const nonNegReq = (x: bigint): boolean => x >= 0n;
export const linearFn: Refined<(x: bigint) => bigint, typeof linearEns, typeof nonNegReq> = (x) =>
  x + x;
`;
      fs.writeFileSync(modFile, deletedClaimSrc, "utf8");
      const unwrittenPath = path.join(tmp, "should-not-write.json");
      const failDeletedRun = spawnSync(
        process.execPath,
        [
          CLI_DIST_ENTRY,
          "check",
          tmp,
          "--baseline",
          baselineFile,
          "--write-baseline",
          unwrittenPath,
        ],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(failDeletedRun.status, 1, `expected exit 1, got ${failDeletedRun.status}`);
      assert.match(failDeletedRun.stderr, /\[E_GRADE_REGRESSION\]/);
      assert.match(failDeletedRun.stderr, /math\.nonlinFn.*missing/);
      // Must NOT overwrite/create --write-baseline target when --baseline fails!
      assert.equal(fs.existsSync(unwrittenPath), false);
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("5. Selective Symbolic Contract Cut (Step B3): [P] downstream discharges without assuming sibling [T] contracts, and [T] postconditions CANNOT be assumed to launder [P]", () => {
    const aSrc = `
import type { List, Refined } from "sound-ts";

const nonNegReq = (x: bigint): boolean => x >= 0n;
const goodEns = (x: bigint, res: bigint): boolean => res === x + 1n;
export const goodHelper: Refined<
  (x: bigint) => bigint,
  typeof goodEns,
  typeof nonNegReq
> = (x) => x + 1n;

const slowEns = (_x: bigint, res: bigint): boolean => res >= 0n;
export const slowHelper: Refined<
  (x: bigint) => bigint,
  typeof slowEns
> = (x) => x * x;

const listEns = (_xs: List<bigint>, res: bigint): boolean => res >= 0n;
export const listHelper: Refined<
  (xs: List<bigint>) => bigint,
  typeof listEns
> = (xs) => xs.reduce((acc: bigint, _v: bigint) => acc + 1n, 0n);

const vacReq = (x: bigint): boolean => x > 10n && x < 5n;
const vacEns = (_x: bigint, res: bigint): boolean => res === 42n;
export const vacHelper: Refined<
  (x: bigint) => bigint,
  typeof vacEns,
  typeof vacReq
> = (x) => x;
`;

    const bSrc = `
import type { List, Refined } from "sound-ts";
import { goodHelper, listHelper, slowHelper, vacHelper } from "./a.sound.ts";

const nonNegReq = (x: bigint): boolean => x >= 0n;
const useGoodEns = (x: bigint, res: bigint): boolean => res === x + 2n;
export const useGood: Refined<
  (x: bigint) => bigint,
  typeof useGoodEns,
  typeof nonNegReq
> = (x) => goodHelper(x) + 1n;

// Attempts to rely on slowHelper's unproved [T] postcondition (res >= 0n) for ensures:
const launderEns = (_x: bigint, res: bigint): boolean => res >= 0n;
export const tryLaunderEns: Refined<
  (x: bigint) => bigint,
  typeof launderEns
> = (x) => slowHelper(x);

// Attempts to rely on slowHelper's unproved [T] postcondition (res >= 0n) to satisfy goodHelper's requires:
const launderCallEns = (_x: bigint, res: bigint): boolean => res >= 1n;
export const tryLaunderCallReq: Refined<
  (x: bigint) => bigint,
  typeof launderCallEns
> = (x) => goodHelper(slowHelper(x));

// Calls listHelper ([T]) on an opaque list parameter:
const launderListEns = (_xs: List<bigint>, res: bigint): boolean => res >= 0n;
export const tryLaunderList: Refined<
  (xs: List<bigint>) => bigint,
  typeof launderListEns
> = (xs) => listHelper(xs);

// Even a tautological ensures calling a [T] helper must remain [T] via downward non-laundering:
const tautEns = (_x: bigint, res: bigint): boolean => res === res;
export const tryLaunderTautology: Refined<
  (x: bigint) => bigint,
  typeof tautEns
> = (x) => slowHelper(x);

// Calls vacuous [E] helper: MUST NOT launder [E] into [P] or [T]!
const useVacReq = (x: bigint): boolean => x > 10n && x < 5n;
const useVacEns = (_x: bigint, res: bigint): boolean => res === 42n;
export const tryLaunderVac: Refined<
  (x: bigint) => bigint,
  typeof useVacEns,
  typeof useVacReq
> = (x) => vacHelper(x);
`;

    const res = checkSources({
      "a.sound.ts": aSrc,
      "b.sound.ts": bSrc,
    });
    assert.equal(res.ok, true, JSON.stringify(res));

    const aMod = res.modules.find((m) => m.modName === "a")!;
    assert.equal(aMod.grade, "VACUOUS");
    assert.equal(aMod.stratum, "[T]");
    assert.deepEqual(aMod.claimCounts, { proved: 1, tested: 2, sparse: 0, vacuous: 1, refuted: 0 });
    const goodClaim = aMod.claims.find((c) => c.fnName === "goodHelper")!;
    assert.equal(goodClaim.verdict, "PROVED");
    assert.equal(goodClaim.stratum, "[P]");
    assert.equal(goodClaim.frameCertified, true);
    const slowClaim = aMod.claims.find((c) => c.fnName === "slowHelper")!;
    assert.equal(slowClaim.verdict, "TESTED");
    assert.equal(slowClaim.stratum, "[T]");
    assert.equal(slowClaim.frameCertified, false);
    const listClaim = aMod.claims.find((c) => c.fnName === "listHelper")!;
    assert.equal(listClaim.verdict, "TESTED");
    assert.equal(listClaim.stratum, "[T]");
    assert.equal(listClaim.frameCertified, false);
    const vacClaim = aMod.claims.find((c) => c.fnName === "vacHelper")!;
    assert.equal(vacClaim.verdict, "VACUOUS");
    assert.equal(vacClaim.stratum, "[S]");
    assert.equal(vacClaim.frameCertified, false);

    const bMod = res.modules.find((m) => m.modName === "b")!;
    assert.equal(bMod.grade, "VACUOUS");
    assert.equal(bMod.stratum, "[T]");
    assert.deepEqual(bMod.claimCounts, { proved: 1, tested: 4, sparse: 0, vacuous: 1, refuted: 0 });

    // useGood discharges BOTH callRequires and ensures at PROVED [P] with frameCertified=true
    // under the selective [P]-only table, even though module `a` has [T] and [E] siblings!
    const useGoodClaim = bMod.claims.find((c) => c.fnName === "useGood")!;
    assert.equal(useGoodClaim.verdict, "PROVED");
    assert.equal(useGoodClaim.stratum, "[P]");
    assert.equal(useGoodClaim.localVerdict, "PROVED");
    assert.equal(useGoodClaim.localStratum, "[P]");
    assert.equal(useGoodClaim.frameCertified, true);
    assert.deepEqual(useGoodClaim.deps, [{ modName: "a", fnName: "goodHelper", stratum: "[P]" }]);
    const useGoodObls = bMod.obligations.filter((o) => o.fnName === "useGood");
    assert.equal(useGoodObls.length, 2);
    assert.ok(
      useGoodObls.every((o) => o.verdict === "PROVED" && o.stratum === "[P]" && o.frameCertified === true),
      JSON.stringify(useGoodObls),
    );

    // tryLaunderEns: slowHelper is UNCUT in the selective [P]-only table -> Stage-2 conditional A-G
    // reports TESTED [T] & frameCertified=false on BOTH the obligation AND the claim (zero [P] leakage)!
    const launderEnsClaim = bMod.claims.find((c) => c.fnName === "tryLaunderEns")!;
    assert.equal(launderEnsClaim.localVerdict, "TESTED");
    assert.equal(launderEnsClaim.localStratum, "[T]");
    assert.equal(launderEnsClaim.verdict, "TESTED");
    assert.equal(launderEnsClaim.stratum, "[T]");
    assert.equal(launderEnsClaim.frameCertified, false);
    const launderEnsObls = bMod.obligations.filter((o) => o.fnName === "tryLaunderEns");
    assert.equal(launderEnsObls.length, 1);
    assert.equal(launderEnsObls[0]?.verdict, "TESTED");
    assert.equal(launderEnsObls[0]?.stratum, "[T]");
    assert.equal(launderEnsObls[0]?.frameCertified, false);

    // tryLaunderCallReq: slowHelper is UNCUT in selective table -> NEITHER callRequires NOR ensures
    // may read as PROVED [P]; both report TESTED [T] & frameCertified=false, and claim stays TESTED [T]!
    const launderCallClaim = bMod.claims.find((c) => c.fnName === "tryLaunderCallReq")!;
    assert.equal(launderCallClaim.localVerdict, "TESTED");
    assert.equal(launderCallClaim.localStratum, "[T]");
    assert.equal(launderCallClaim.verdict, "TESTED");
    assert.equal(launderCallClaim.stratum, "[T]");
    assert.equal(launderCallClaim.frameCertified, false);
    const launderCallObls = bMod.obligations.filter((o) => o.fnName === "tryLaunderCallReq");
    assert.equal(launderCallObls.length, 2);
    assert.ok(
      launderCallObls.every((o) => o.verdict === "TESTED" && o.stratum === "[T]" && o.frameCertified === false),
      JSON.stringify(launderCallObls),
    );

    // tryLaunderList: listHelper is UNCUT -> stays TESTED [T] & frameCertified=false!
    const launderListClaim = bMod.claims.find((c) => c.fnName === "tryLaunderList")!;
    assert.equal(launderListClaim.localVerdict, "TESTED");
    assert.equal(launderListClaim.localStratum, "[T]");
    assert.equal(launderListClaim.verdict, "TESTED");
    assert.equal(launderListClaim.stratum, "[T]");
    assert.equal(launderListClaim.frameCertified, false);

    // tryLaunderTautology: even tautological local [P] cannot launder [T] callee into [P] claim!
    const launderTautClaim = bMod.claims.find((c) => c.fnName === "tryLaunderTautology")!;
    assert.equal(launderTautClaim.localVerdict, "PROVED");
    assert.equal(launderTautClaim.localStratum, "[P]");
    assert.equal(launderTautClaim.verdict, "TESTED");
    assert.equal(launderTautClaim.stratum, "[T]");
    assert.equal(launderTautClaim.frameCertified, false);

    // tryLaunderVac: vacuous [S] callee is NEVER cut and NEVER laundered!
    const launderVacClaim = bMod.claims.find((c) => c.fnName === "tryLaunderVac")!;
    assert.equal(launderVacClaim.verdict, "VACUOUS");
    assert.equal(launderVacClaim.stratum, "[S]");
    assert.equal(launderVacClaim.frameCertified, false);

    // Weak [T] postcondition rejection: if `b` claims a stronger property than `slowHelper`'s [T] ensures,
    // Abstract Mode catches CONTRACT_ABSTRACT_FAIL and CANNOT launder to [P]!
    const weakCheck = checkSources({
      "a.sound.ts": `
import type { Refined } from "sound-ts";
const slowWeakEns = (_x: bigint, res: bigint): boolean => res >= 0n;
export const slowPlusTen: Refined<(x: bigint) => bigint, typeof slowWeakEns> = (x) => x * x + 10n;
`,
      "b.sound.ts": `
import type { Refined } from "sound-ts";
import { slowPlusTen } from "./a.sound.ts";
const strongEns = (_x: bigint, res: bigint): boolean => res >= 10n;
export const reliesOnWeakBody: Refined<(x: bigint) => bigint, typeof strongEns> = (x) => slowPlusTen(x);
`,
    });
    assert.equal(weakCheck.ok, false, JSON.stringify(weakCheck));
    assert.ok(weakCheck.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));
  });

  it("6. Stratified Residual Checklist Γ ([S]/[T]/[E]): emits contracts/effects/VACUOUS in [S], unproved obligations in [T], caps/resources + 4 outer rules in [E] with live --check-outer-imports status", () => {
    const tmp = makeTempDir("soundts-residual-gamma-");
    try {
      const modSrc = `
import {
  Eff,
  Shape,
  boundary,
  type Capability,
  type Refined,
  type Resource,
} from "sound-ts";

const posEns = (x: bigint, res: bigint): boolean => res > x;
export const incProved: Refined<(x: bigint) => bigint, typeof posEns> = (x) => x + 1n;

const sqEns = (_x: bigint, res: bigint): boolean => res >= 0n;
export const sqTested: Refined<(x: bigint) => bigint, typeof sqEns> = (x) => x * x;

const impReq = (x: bigint): boolean => x > 10n && x < 5n;
const impEns = (_x: bigint, res: bigint): boolean => res === 42n;
export const vacSpec: Refined<(x: bigint) => bigint, typeof impEns, typeof impReq> = (x) => x;

export const runFlow = boundary(
  [Shape.str, Shape.cap("auditLog", Shape.str), Shape.res("dbTx", Shape.str)],
  (
    msg: string,
    auditLog: Capability<"auditLog", string, string>,
    dbTx: Resource<"dbTx", string, string>,
  ): Eff<"auditLog" | "dbTx", string> =>
    Eff.do(function* () {
      return yield* Eff.bracket(dbTx, msg, (h) => auditLog(h));
    }),
);
`;
      fs.writeFileSync(path.join(tmp, "flow.sound.ts"), modSrc, "utf8");
      // Outer file importing ONLY [boundary] export -> clean under --check-outer-imports
      fs.writeFileSync(
        path.join(tmp, "main.ts"),
        `import { runFlow } from "./flow.sound.ts";\nexport const entry = runFlow;\n`,
        "utf8",
      );

      // 6a. Without --check-outer-imports: outer-boundary-imports is "unchecked"
      const withoutOuter = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--json"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(withoutOuter.status, 0, withoutOuter.stderr);
      const report1 = JSON.parse(withoutOuter.stdout) as Extract<KernelCheckResult, { readonly ok: true }>;
      assert.equal(report1.ok, true);
      // Semantic Surface Spec [S]: 3 exported contracts + 1 exported effect = 4 items (cleanly separated from Γ!)
      assert.equal(report1.spec.counts.total, 4, JSON.stringify(report1.spec.items));
      assert.equal(report1.spec.counts.contracts, 3);
      assert.equal(report1.spec.counts.effects, 1);
      assert.ok(report1.spec.items.some((s) => s.kind === "contract" && s.fnName === "incProved"));
      assert.ok(report1.spec.items.some((s) => s.kind === "effect" && s.fnName === "runFlow"));
      // Γ.defects: 1 machine-proved VACUOUS [S] defect (vacSpec)
      assert.equal(report1.residual.counts.defects, 1, JSON.stringify(report1.residual.defects));
      assert.equal(report1.residual.counts.vacuous, 1);
      assert.equal(report1.residual.counts.sparse, 0);
      assert.ok(
        report1.residual.defects.some((d) => d.kind === "vacuous" && d.stratum === "[S]" && d.fnName === "vacSpec"),
        JSON.stringify(report1.residual.defects),
      );
      // Γ.kernel [T]: ONLY sqTested remains residual (incProved discharged at [P] by runFrameProject, vacSpec is [S] defect)
      assert.equal(report1.residual.counts.kernel, 1, JSON.stringify(report1.residual.kernel));
      assert.equal(report1.residual.kernel[0]?.fnName, "sqTested");
      assert.equal(report1.residual.kernel[0]?.verdict, "TESTED");
      // Γ.env [E]: 1 capability ("auditLog") + 1 resource ("dbTx") + 4 outer-caller boundary rules = 6 total, 0 statically checked
      assert.equal(report1.residual.counts.env, 6, JSON.stringify(report1.residual.env));
      assert.equal(report1.residual.counts.envChecked, 0);
      assert.ok(report1.residual.env.some((e) => e.kind === "capability" && e.name === "auditLog"));
      assert.ok(report1.residual.env.some((e) => e.kind === "resource" && e.name === "dbTx"));
      const outerEntry1 = report1.residual.env.find((e) => e.name === "outer-boundary-imports")!;
      assert.equal(outerEntry1.status, "unchecked");
      assert.match(report1.manifest, /Semantic Surface Spec \[S\]/);
      assert.match(report1.manifest, /Residual Checklist Γ/);
      assert.match(report1.manifest, /\[E outerBoundary:unchecked\] outer-boundary-imports:/);

      // 6b. With --check-outer-imports: outer-boundary-imports becomes "checked" (unproved static TS AST scan; env stays 6, envChecked becomes 1)
      const withOuter = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--check-outer-imports", "--json"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(withOuter.status, 0, withOuter.stderr);
      const report2 = JSON.parse(withOuter.stdout) as Extract<KernelCheckResult, { readonly ok: true }>;
      assert.equal(report2.ok, true);
      assert.equal(report2.residual.counts.env, 6);
      assert.equal(report2.residual.counts.envChecked, 1);
      const outerEntry2 = report2.residual.env.find((e) => e.name === "outer-boundary-imports")!;
      assert.equal(outerEntry2.status, "checked");
      assert.match(report2.manifest, /\[E outerBoundary:checked\] outer-boundary-imports:/);

      // 6c. Violating outer import marks outer-boundary-imports as "violated" and exits 1
      fs.writeFileSync(
        path.join(tmp, "bad.ts"),
        `import { incProved } from "./flow.sound.ts";\nexport const bad = incProved(1n);\n`,
        "utf8",
      );
      const badOuter = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--check-outer-imports", "--json"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(badOuter.status, 1, badOuter.stdout);
      const report3 = JSON.parse(badOuter.stdout) as KernelCheckResult;
      assert.equal(report3.ok, false);
      const outerEntry3 = report3.residual?.env.find((e) => e.name === "outer-boundary-imports");
      assert.equal(outerEntry3?.status, "violated");
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });
});
