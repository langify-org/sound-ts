// Explicit Trust Assumption Model (A1-A8) & Conditional 100% Guarantee Tiers
// Mirrors `SoundTs/TrustModel.lean` and `SoundTs/TrustModelAudit.lean` 1-to-1 so users and developers
// always know:
// 1) what assumptions (A1-A8) are required for each guarantee tier,
// 2) how SoundTs currently verifies or empirically supports each assumption,
// 3) what fails if violated (each strictly proven via Lean counterexamples Theorems 26-33),
// 4) how future versions can shrink or eliminate each assumption.
import type { AuditDiagnostic } from "./audit.ts";

export type TrustAssumptionId = "A1" | "A2" | "A3" | "A4" | "A5" | "A6" | "A7" | "A8";

export type GuaranteeTierId =
  | "core_safety"
  | "shell_safety"
  | "finite_spec"
  | "infinite_spec";

export type AssumptionCategory =
  | "kernel_and_crypto"
  | "empirical_evidence"
  | "human_contract";

export type AssumptionStatus =
  | "VERIFIED_GATE"
  | "EMPIRICALLY_BACKED"
  | "HUMAN_RESPONSIBILITY"
  | "FAILED";

export interface TrustAssumptionEntry {
  readonly id: TrustAssumptionId;
  readonly name: string;
  readonly leanSymbol: string;
  readonly category: AssumptionCategory;
  readonly requiredFor: readonly GuaranteeTierId[];
  readonly whatIsTrusted: string;
  readonly howWeTrustIt: string;
  readonly ifViolated: string;
  readonly eliminationPath: string;
  readonly status: AssumptionStatus;
  readonly evidence: string;
}

export interface GuaranteeTierSummary {
  readonly tier: GuaranteeTierId;
  readonly title: string;
  readonly statement: string;
  readonly leanTheorem: string;
  readonly requiresAssumptions: readonly TrustAssumptionId[];
  readonly proven: boolean;
  readonly metrics: string;
}

export interface GuaranteeTiersSummary {
  readonly coreSafety: GuaranteeTierSummary;
  readonly shellSafety: GuaranteeTierSummary;
  readonly finiteSpecs: GuaranteeTierSummary;
  readonly infiniteSpecs: GuaranteeTierSummary;
}

export interface TrustAssessmentInput {
  readonly gate1Diagnostics: readonly AuditDiagnostic[];
  readonly lockVerified: boolean;
  readonly gate2Passed: boolean;
  readonly checkedBundles: number;
  readonly gate3Passed: boolean;
  readonly exportedCoreFuncs: number;
  readonly coveredCoreFuncs: number;
  readonly exhaustivePointsProven: number;
  readonly boundaryAndPbtRuns: number;
  readonly gate4Passed: boolean;
  readonly gate4Skipped: boolean;
  readonly mutKilled: number;
  readonly mutSurvived: number;
  readonly mutEquivLocked: number;
  readonly mutScorePercent: number;
  readonly gate5Passed: boolean;
  readonly checkedWitnesses: number;
  readonly skippedHigherOrder: number;
  readonly specAndConfigFiles: readonly string[];
  readonly specAndConfigLines: number;
  readonly trustedImportsCore: readonly string[];
  readonly trustedImportsShell: readonly string[];
}

const SPEC_OR_LOCK_CODES = new Set<string>([
  "LockfileMissing",
  "SpecTampered",
  "ForbiddenSuppressionInSpec",
  "ForbiddenMockInSpec",
  "ForbiddenSkippedSpec",
  "TrivialTautologySpec",
]);

const IMPORT_BOUNDARY_CODES = new Set<string>([
  "UntrustedImportInCore",
  "UntrustedImportInShell",
]);

export function buildTrustAssessment(input: TrustAssessmentInput): {
  guaranteeTiers: GuaranteeTiersSummary;
  trustAssumptions: readonly TrustAssumptionEntry[];
} {
  const implStaticDiags = input.gate1Diagnostics.filter(
    (d) => !SPEC_OR_LOCK_CODES.has(d.code) && !IMPORT_BOUNDARY_CODES.has(d.code),
  );
  const importBoundaryDiags = input.gate1Diagnostics.filter((d) =>
    IMPORT_BOUNDARY_CODES.has(d.code),
  );
  const specOrLockDiags = input.gate1Diagnostics.filter((d) =>
    SPEC_OR_LOCK_CODES.has(d.code),
  );

  const a1Ok = input.gate2Passed;
  const a2Ok = implStaticDiags.length === 0 && input.gate2Passed;
  const a3Ok = input.gate5Passed;
  const a4BoundaryClean = importBoundaryDiags.length === 0 && input.gate2Passed;
  const a5Ok = input.lockVerified && specOrLockDiags.length === 0;
  const a7Ok = !input.gate4Skipped && input.gate3Passed && input.gate4Passed;

  const coreSafetyProven =
    a1Ok && a2Ok && a3Ok && importBoundaryDiags.length === 0;
  const shellSafetyProven = coreSafetyProven && a4BoundaryClean;
  const finiteSpecsProven =
    coreSafetyProven && a5Ok && input.gate3Passed;
  const infiniteSpecsProven =
    finiteSpecsProven && !input.gate4Skipped && input.gate4Passed;

  const guaranteeTiers: GuaranteeTiersSummary = {
    coreSafety: {
      tier: "core_safety",
      title: "Core Type Safety, Termination & Purity (100% Conditional)",
      statement:
        "No runtime stuck states, uncaught exceptions, infinite loops, 53-bit integer overflow, or heap mutations.",
      leanTheorem: "SoundTs.conditional_100_core_safety (Theorem 20)",
      requiresAssumptions: ["A1", "A2", "A3", "A8"],
      proven: coreSafetyProven,
      metrics: `${input.checkedBundles} bundles checked with 0 Lean diagnostics, ${input.checkedWitnesses} V8<->Lean witness parity checks`,
    },
    shellSafety: {
      tier: "shell_safety",
      title: "Shell Effect / FFI Boundary Safety (100% Conditional)",
      statement:
        "Effectful Shell code terminates cleanly and preserves Effect<Ok, Err> types across declared FFI ports.",
      leanTheorem: "SoundTs.conditional_100_shell_safety (Theorem 23)",
      requiresAssumptions: ["A1", "A2", "A3", "A4", "A8"],
      proven: shellSafetyProven,
      metrics: `${input.trustedImportsCore.length} trusted Core imports, ${input.trustedImportsShell.length} trusted Shell imports`,
    },
    finiteSpecs: {
      tier: "finite_spec",
      title: "Finite-Domain Functional Correctness (100% Conditional — No A7 Needed)",
      statement:
        "Exhaustively enumerated finite domains & ADT variants satisfy their specs across 100% of domain points.",
      leanTheorem: "SoundTs.conditional_100_finite_spec (Theorem 21 + Theorem 24)",
      requiresAssumptions: ["A1", "A2", "A3", "A5", "A6", "A8"],
      proven: finiteSpecsProven,
      metrics: `${input.coveredCoreFuncs}/${input.exportedCoreFuncs} exports covered, ${input.exhaustivePointsProven} exhaustive domain points proven`,
    },
    infiniteSpecs: {
      tier: "infinite_spec",
      title: "Infinite-Domain Functional Correctness (100% Conditional)",
      statement:
        "Infinite integer/string/collection specs generalize universally from boundary PBT + 100% mutation killing under A7.",
      leanTheorem: "SoundTs.conditional_100_infinite_spec (Theorem 22 + Theorem 24)",
      requiresAssumptions: ["A1", "A2", "A3", "A5", "A6", "A7", "A8"],
      proven: infiniteSpecsProven,
      metrics: `${input.boundaryAndPbtRuns} boundary+PBT runs, ${input.mutKilled}/${input.mutKilled + input.mutSurvived} AST mutants killed (${input.mutScorePercent.toFixed(1)}%, equiv locked=${input.mutEquivLocked})`,
    },
  };

  const trustAssumptions: TrustAssumptionEntry[] = [
    {
      id: "A1",
      name: "Lean 4 Kernel & Standard Axioms",
      leanSymbol: "Lean Kernel + [propext, Classical.choice, Quot.sound]",
      category: "kernel_and_crypto",
      requiredFor: ["core_safety", "shell_safety", "finite_spec", "infinite_spec"],
      whatIsTrusted:
        "Lean 4.29.1 kernel type-checker soundness and the 3 standard constructive/classical axioms (propext, Classical.choice, Quot.sound), with 0 sorry/admit/custom axioms.",
      howWeTrustIt:
        "Verified via `lake build`, 48 executable self-tests in Main.lean, grep for sorry/admit/axiom, `#print axioms` on all 33 theorem groups, and TrustModel consistency Theorem 25.",
      ifViolated:
        "All Lean formal guarantees would fail (fundamental kernel bug).",
      eliminationPath:
        "Irreducible proof-checker base (smallest practical TCB; comparable to Coq/seL4).",
      status: a1Ok ? "VERIFIED_GATE" : "FAILED",
      evidence: a1Ok
        ? `Gate 2 passed (${input.checkedBundles} module bundles accepted by Lean diagnoseProgram)`
        : "Gate 2 Lean formal safety checker failed",
    },
    {
      id: "A2",
      name: "TS Extractor & Static-Audit Faithfulness",
      leanSymbol: "SoundTs.A2_ExtractorFaithful / A2_ShellExtractorFaithful",
      category: "empirical_evidence",
      requiredFor: ["core_safety", "shell_safety", "finite_spec", "infinite_spec"],
      whatIsTrusted:
        "ts-bridge/src/extract.ts (tsc 5.9 AST/type extraction) + ts-bridge/src/audit.ts faithfully lower Core & Shell TS source into Lean AST/Ty without missing syntax escapes.",
      howWeTrustIt:
        "Backed by 13 E2E extraction tests, 28 concrete + 60 random V8<->Lean differential checks, Gate 1 zero-loophole AST audit (@ts-ignore/any/!/as/eval blocked), and Gate 5 parity.",
      ifViolated:
        "An extractor bug lets unsafe V8 behavior bypass Lean checks (proven necessary by Theorem 26: `necessity_of_A2_extractor`).",
      eliminationPath:
        "Replace TS->Lean extraction with a Lean-native ts_mini parser + verified JS emitter (CompCert style).",
      status: a2Ok ? "EMPIRICALLY_BACKED" : "FAILED",
      evidence: a2Ok
        ? `0 impl static escapes; ${input.checkedBundles} bundles extracted cleanly via tsc`
        : `${implStaticDiags.length} impl static violation(s) or extraction failure`,
    },
    {
      id: "A3",
      name: "Lean <-> V8 Equivalence & Injective Encoding",
      leanSymbol: "SoundTs.A3_RuntimeEquiv (incl. EncodeInjectiveOn)",
      category: "empirical_evidence",
      requiredFor: ["core_safety", "shell_safety", "finite_spec", "infinite_spec"],
      whatIsTrusted:
        "Node.js V8 execution + ts-bridge/src/runtime.ts matches Lean `evalFuel` semantics, AND `EncodeInjectiveOn` holds on return types (1-level `Option`, 53-bit `SafeInt`, BigInt, ADTs) so V8 results lift unambiguously to Lean (Theorem 24).",
      howWeTrustIt:
        "Checked on every run by Gate 5 across all first-order Core witnesses, `extract.ts` rejects nested nullable flattening, plus diff-test.ts (28 concrete incl. 2^100 & MAX_SAFE_INT+1, 60 fuzz).",
      ifViolated:
        "A V8 semantic divergence throws at runtime (Theorem 27), or lossy nested Option encoding breaks V8->Lean deduction (Theorem 28).",
      eliminationPath:
        "Prove a verified JS bytecode/AST compiler theorem in Lean + run differential fuzzing per PR.",
      status: a3Ok ? "EMPIRICALLY_BACKED" : "FAILED",
      evidence: a3Ok
        ? `${input.checkedWitnesses}/${input.checkedWitnesses} first-order Core witnesses matched identically (${input.skippedHigherOrder} higher-order skipped)`
        : "Gate 5 V8<->Lean witness cross-check detected a divergence",
    },
    {
      id: "A4",
      name: "External FFI & Trusted Import Boundary Contract",
      leanSymbol: "SoundTs.A4_FfiContract",
      category: "human_contract",
      requiredFor: ["shell_safety"],
      whatIsTrusted:
        "Modules listed in `trustedImports` and runtime `defineFfi` handlers obey `FfiWellTyped` (terminate, preserve Effect<ok,err>, never corrupt Core invariants).",
      howWeTrustIt:
        "Gate 1 blocks any non-allowlisted import; Gate 2 isolates FFI calls strictly inside `@layer shell`; human approves `trustedImports` in SHA-locked config.",
      ifViolated:
        "A hostile FFI handler throws uncaught exceptions out of Shell code even when Lean checks pass (Theorem 29: `necessity_of_A4_ffi_contract`).",
      eliminationPath:
        "Shrink `trustedImports` toward zero; wrap every external I/O boundary in defensive frozen decoders.",
      status: a4BoundaryClean ? "HUMAN_RESPONSIBILITY" : "FAILED",
      evidence: a4BoundaryClean
        ? `Import boundary clean (trustedImports.core=[${input.trustedImportsCore.join(",")}], shell=[${input.trustedImportsShell.join(",")}])`
        : `${importBoundaryDiags.length} untrusted import(s) or layer violation(s)`,
    },
    {
      id: "A5",
      name: "SHA-256 Spec-Lock & Spec Hygiene Integrity",
      leanSymbol: "SoundTs.A5_SpecLockAssumptions (`gate_tamper_resistance`)",
      category: "kernel_and_crypto",
      requiredFor: ["finite_spec", "infinite_spec"],
      whatIsTrusted:
        "SHA-256 collision resistance and that AI agents cannot alter human-approved `*.spec.ts`, `trustedImports`, `equivalentMutants`, or `thresholds` without failing CI.",
      howWeTrustIt:
        "Gate 1 recomputes canonical SHA-256 over every spec & threshold against `sound-ts.lock.json`, rejects mocks/skips/`() => true`, and binds locked `specId` (Theorem 19/21).",
      ifViolated:
        "Weakened specs can collide or pass silently while violating approved requirements (Theorem 30: `necessity_of_A5_spec_lock`).",
      eliminationPath:
        "Pair `--update-lock` with mandatory CODEOWNERS / branch-protection human approval in CI.",
      status: a5Ok ? "VERIFIED_GATE" : "FAILED",
      evidence: a5Ok
        ? "SHA-256 lockfile matches 100% of specs, thresholds, and equivalent-mutant allowlist; 0 mocks/tautologies"
        : `Spec/Lock integrity failed (${specOrLockDiags.length} lock/spec audit error(s))`,
    },
    {
      id: "A6",
      name: "Human Specification Business Adequacy",
      leanSymbol: "SoundTs.A6_SpecAdequacy",
      category: "human_contract",
      requiredFor: ["finite_spec", "infinite_spec"],
      whatIsTrusted:
        "The human-reviewed specification (`*.spec.ts` witnesses, exhaustive domains, properties, relational laws) actually implies the intended business requirements.",
      howWeTrustIt:
        "Gate 1 hashes and freezes specs; Gate 3 enforces 100% exported Core function coverage and at least 1 witness per export; human reviews ONLY `specAndConfigFiles`.",
      ifViolated:
        "An omitted requirement lets wrong logic (`return 0`) pass all gates legally (Theorem 31: `necessity_of_A6_spec_adequacy`).",
      eliminationPath:
        "Irreducible semantic specification step — minimized by compressing human review to `*.spec.ts` + config.",
      status: "HUMAN_RESPONSIBILITY",
      evidence: `Human review required solely on ${input.specAndConfigFiles.join(", ")} (${input.specAndConfigLines} lines; ${input.coveredCoreFuncs}/${input.exportedCoreFuncs} Core exports covered)`,
    },
    {
      id: "A7",
      name: "Fault-Coupling Hypothesis for Infinite Domains",
      leanSymbol: "SoundTs.A7_FaultCouplingHypothesis",
      category: "empirical_evidence",
      requiredFor: ["infinite_spec"],
      whatIsTrusted:
        "For infinite domains (arbitrary SafeInt/BigInt/String/Array), passing boundary-biased PBT AND killing all single-order AST mutants precludes hidden point backdoors.",
      howWeTrustIt:
        "Gate 3 runs adversarial boundary vectors + seeded PBT with shrinking + deepFreeze + differential oracles; Gate 4 kills single-order AST mutants up to `minMutationScore`.",
      ifViolated:
        "A point backdoor (`x === 777777`) can pass finite PBT and kill mutants yet fail at that rare point (Theorem 32: `necessity_of_A7_fault_coupling`).",
      eliminationPath:
        "Eliminate A7 completely per function by proving the spec directly in Lean 4 (SMT/omega/grind) via Shallow Translation.",
      status: a7Ok ? "EMPIRICALLY_BACKED" : "FAILED",
      evidence: input.gate4Skipped
        ? "Mutation Gate skipped (--skip-mutation) — A7 unsupported!"
        : a7Ok
          ? `${input.boundaryAndPbtRuns} boundary+PBT runs passed; ${input.mutKilled}/${input.mutKilled + input.mutSurvived} AST mutants killed (${input.mutScorePercent.toFixed(1)}%, equiv locked=${input.mutEquivLocked})`
          : `${input.mutSurvived} surviving mutant(s) or Gate 3 PBT failure`,
    },
    {
      id: "A8",
      name: "Caller Input Well-Typedness & Runtime Boundary Validation",
      leanSymbol: "SoundTs.A8_CallerInputWellTyped (`ArgsHaveType`)",
      category: "human_contract",
      requiredFor: ["core_safety", "shell_safety", "finite_spec", "infinite_spec"],
      whatIsTrusted:
        "External unverified TS/JS callers invoking verified Core/Shell entrypoints pass runtime values obeying declared parameter types (valid integer `SafeInt` in ±(2^53-1), frozen data, and Schema-validated `Brand` instances via `schemaDecode`).",
      howWeTrustIt:
        "Core-to-Core calls are verified statically by Gate 2 (`ArgsHaveType`), while external TS boundaries enforce strict TypeScript types + `schemaDecode` / `inSafeIntRange` guards.",
      ifViolated:
        "Passing forged `Brand` values, `NaN`, or unvalidated external JSON via `as any` in unverified callers crashes Core at runtime (`evalFuncCall ... = .stuck`, proven necessary by Theorem 33: `necessity_of_A8_caller_well_typed`).",
      eliminationPath:
        "Auto-generate defensive runtime boundary decoders (`inSafeIntRange` + `deepFreeze` + `schemaDecode`) around every public Core export.",
      status: a4BoundaryClean ? "HUMAN_RESPONSIBILITY" : "FAILED",
      evidence:
        "Required at external unverified TS -> Core/Shell entrypoints (`strict: true` + `schemaDecode` / `inSafeIntRange` boundary checks); discovered and proven necessary by Lean audit Theorem 33",
    },
  ];

  return { guaranteeTiers, trustAssumptions };
}

export function formatDetailedAssumptions(
  assumptions: readonly TrustAssumptionEntry[],
): string {
  const lines: string[] = [
    "=== Detailed Explicit Trust Assumptions (A1-A8) ===",
    "",
  ];
  for (const a of assumptions) {
    lines.push(`[${a.id}] ${a.name}  <status=${a.status}>  <tiers=${a.requiredFor.join(", ")}>`);
    lines.push(`  Lean Symbol : ${a.leanSymbol}`);
    lines.push(`  Trusted     : ${a.whatIsTrusted}`);
    lines.push(`  Backed By   : ${a.howWeTrustIt}`);
    lines.push(`  Evidence    : ${a.evidence}`);
    lines.push(`  If Violated : ${a.ifViolated}`);
    lines.push(`  Eliminate   : ${a.eliminationPath}`);
    lines.push("");
  }
  return lines.join("\n");
}
