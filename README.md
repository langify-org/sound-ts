# sound-ts

**Audited Conditional 100% Formal Proof under Explicit Trust Assumptions (`A1`–`A8`)** for TypeScript (`v1.2`).

> Instead of claiming informal percentages such as "99.9% verified", `sound-ts` proves **100% mathematically verified Lean 4 theorems parameterized by exact trust assumptions (`A1`–`A8`)**, and **formally audits its own trust model inside Lean 4 (`SoundTs/TrustModelAudit.lean`: Consistency Theorem 25 + Necessity Counterexamples for every assumption, Theorems 26–33)**.

---

## Conditional 100% Guarantee Tiers (`SoundTs/TrustModel.lean`)

| Guarantee Tier | Lean 4 Theorem | What Is 100% Guaranteed | Required Trust Assumptions |
| --- | --- | --- | --- |
| **Core Safety, Termination & Purity** | `SoundTs.conditional_100_core_safety` (Theorem 20) | No `.stuck`, no uncaught `throw`, finite termination, heap non-mutation, 53-bit `SafeInt` bounds, valid Brand invariants | `A1`, `A2`, `A3`, `A8` |
| **Shell Effect & FFI Safety** | `SoundTs.conditional_100_shell_safety` (Theorem 23) | Shell `Effect<Ok, Err>` terminates safely across FFI boundaries on `ExternalTsWorld` and preserves error/value types | `A1`, `A2`, `A3`, `A4`, `A8` |
| **Finite-Domain Functional Spec** | `SoundTs.conditional_100_finite_spec` (Theorem 21 + 24) | Enumerated finite domains & ADTs satisfy locked specs on **100% of inputs (without `A7`)** | `A1`, `A2`, `A3`, `A5`, `A6`, `A8` |
| **Infinite-Domain Functional Spec** | `SoundTs.conditional_100_infinite_spec` (Theorem 22 + 24) | Infinite domains (`SafeInt`, `bigint`, `string`, `Array`) generalize from lifted V8 PBT + 100% non-equivalent mutation killing | `A1`, `A2`, `A3`, `A5`, `A6`, `A7`, `A8` |

Full specifications, 4 theoretical gaps caught by Lean self-auditing, and future elimination roadmaps: [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md).

---

## Explicit Trust Assumptions (`A1`–`A8`)

| ID | Assumption | Lean Formalism & Audit Theorem | How Checked / Mitigated Today |
| --- | --- | --- | --- |
| **A1** | Lean 4 Kernel & Standard Axioms | `[propext, Classical.choice, Quot.sound]`; Consistency **Thm 25** | `lake build` (0 warnings), 48 self-tests, 0 `sorry`/`admit`/custom axioms |
| **A2** | Extractor & Static-Audit Faithfulness | `A2_ExtractorFaithful`, `A2_ShellExtractorFaithful`; **Thm 26** | Gate 1 zero-loophole AST audit + Gate 2 `tsc` extraction + 101 diff checks |
| **A3** | Lean ↔ V8 Equivalence & `EncodeInjectiveOn` | `A3_RuntimeEquiv`, `A3_ShellRuntimeEquiv`; **Thms 24, 27, 28** | Gate 5 per-witness V8↔Lean parity; 1-level `Option` (forbids nested null collapse) |
| **A4** | External FFI & `trustedImports` Contract | `A4_FfiContract` (`FfiWellTyped`); **Thm 29** | Gate 1 import allowlist + Gate 2 Shell confinement + human config approval |
| **A5** | SHA-256 Spec-Lock & Spec Hygiene | `A5_SpecLockAssumptions`; **Thms 19, 30** | Gate 1 verifies SHA-256 over `*.spec.ts` / config and bans mocks/skips/`() => true` |
| **A6** | Human Spec Business Adequacy | `A6_SpecAdequacy`; **Thm 31** | Human reviews ONLY `*.spec.ts` + `sound-ts.config.json`; Gate 3 100% export coverage |
| **A7** | Fault-Coupling Hypothesis (Infinite Domains) | `A7_FaultCouplingHypothesis`; **Thm 32** | Gate 3 boundary sweeps + seeded PBT + oracles; Gate 4 single-order AST mutation |
| **A8** | Caller Input Well-Typedness | `A8_CallerInputWellTyped` (`ArgsHaveType`); **Thm 33** | Gate 2 Core↔Core typing + strict TS/`schemaDecode`/`inSafeIntRange` borders |

---

## Architecture & Module Map

### Lean 4 Formal Kernel, Diagnostics, Gate, Trust Model & Self-Audit

| File | Role |
| --- | --- |
| `SoundTs/Types.lean` | Structural `Ty` (`int`, `safeInt`, `str`, `bool`, `unit`, `list`, `option`, `record`, `adt`, `result`, `effect`, `fn isShell`, `brand`), 53-bit IEEE-754 bounds, structural subtyping `subTy` |
| `SoundTs/Syntax.lean` | `Layer` (`.core` / `.shell`), `SourceSpan`, `SafeInt` vs `bigint` separated AST |
| `SoundTs/Semantics.lean` | `Heap`, `ExtWorld`, `FfiImpl`, `.vClosure`, step-bounded evaluator `evalFuel` & monotonicity `evalFuel_mono` |
| `SoundTs/Checker.lean` | Layered data-type check `checkDataTy`, `joinSubTy`, `subTy`-aware `checkExpr`, `checkFuncs`, `checkPbtCoverage` |
| `SoundTs/Soundness.lean` | **Theorems 1–5, 9–11b, 13–15** (Core/Shell safety, termination, purity, Brand predicates, exhaustive `switch`, non-interference, Effect safety, Monad laws, subtyping, closure termination, 53-bit `SafeInt` bounds) |
| `SoundTs/MetaTheory.lean` | **Theorems 6–8** (PBT reproducibility, finite-domain completeness, export ↔ PBT coverage soundness, mutation kill soundness) |
| `SoundTs/Diagnostics.lean` | **Theorems 12a–12b** multi-error linter `diagnoseProgram` (`diagnoseProgram p = [] ↔ checkProgram p = true`) |
| `SoundTs/VerificationGate.lean` | **Theorems 16–19** (gate soundness, partitioned exhaustive completeness, mutation-suite distinction, spec-lock tamper resistance) |
| `SoundTs/TrustModel.lean` | **Theorems 20–24** explicit `AssumptionId` (`A1`–`A8`), `GuaranteeTier`, `ExternalTsWorld` (Core + Shell), `EncodeInjectiveOn`, V8→Lean lifting (`v8_test_lifts_to_lean`), Conditional 100% Theorems |
| `SoundTs/TrustModelAudit.lean` | **Theorems 25–33** formal consistency (inhabited `canonicalWorld`) & strict necessity counterexamples proving dropping any assumption (`A2`–`A8`) breaks its guarantee |
| `SoundTs/Examples.lean` | Verified examples and negative test programs |
| `SoundTs/JsonCodec.lean` | `Lean.Data.Json` codecs |
| `Main.lean` | 48 self-tests (`self-test`) + `check` / `lint` / `eval` / `batch` CLI |

### TypeScript Spec DSL, Static Auditor, Mutation Engine & CLI (`ts-bridge/`)

| File | Role |
| --- | --- |
| `ts-bridge/src/runtime.ts` | Safe runtime primitives (`Result`, `Option`, `Brand`, `defineSchema`, `Effect`, `defineFfi`, `safeAdd`/`safeSub`/`safeMul`/`safeDiv53`, `safeDivBig`, `intToSafeInt`, `jsToSoundVal`) |
| `ts-bridge/src/extract.ts` | TypeScript 5.9 Compiler API extractor (1-level `T \| null`, intersection `Brand`, topological local bundling, resilient scanner) |
| `ts-bridge/src/spec.ts` | Zero-dependency Spec DSL (witnesses, `ENUM_CAP` exhaustive finite domains, boundary-biased seeded PBT + shrinking, relational laws, differential oracles, `deepFreeze`) |
| `ts-bridge/src/audit.ts` | SHA-256 Spec Lock (`sound-ts.lock.json`), zero-loophole static auditor, spec hygiene auditor |
| `ts-bridge/src/mutate.ts` | AST semantic mutation engine (relop, logic, arith, `safeAdd` family, ternary/`if`, HOFs, numeric/BigInt/string literals) |
| `ts-bridge/src/trust-model.ts` | TS mirror of audited `A1`–`A8` Trust Assumptions, 4 Guarantee Tiers, and `--assumptions` formatter |
| `ts-bridge/src/verify.ts` | 5-Gate Conditional 100% Proof Certificate CLI (`verify`, `--assumptions`, `--update-lock`, `--json`, `--agent`) |
| `ts-bridge/src/scan.ts` | Read-only external TS project auditor |
| `ts-bridge/realistic-app/` | Multi-file app + human-reviewed specs & SHA-256 lock + PR violation candidate |
| `ts-bridge/src/diff-test.ts` | E2E `lint` + concrete V8 vs Lean checks + 60-case random fuzzing + `realistic-app` bundle tests |
| `ts-bridge/src/verify-test.ts` | Clean baseline (`[A1..A8]` tiers verified) + 10-Attack Adversarial AI-Cheat Benchmark |

---

## Commands

```bash
# Lean 4 build & 48 self-tests
lake build
lake env lean --run Main.lean self-test

# TypeScript strict typecheck + differential tests + 10-attack adversarial benchmark
corepack pnpm --dir ts-bridge run typecheck
corepack pnpm --dir ts-bridge test

# Conditional 100% Proof Certificate (+ full A1-A8 breakdown)
corepack pnpm --dir ts-bridge run verify realistic-app
corepack pnpm --dir ts-bridge run verify realistic-app --assumptions
corepack pnpm --dir ts-bridge run verify realistic-app --agent

# Update SHA-256 lock after human review of *.spec.ts / sound-ts.config.json
corepack pnpm --dir ts-bridge run verify realistic-app --update-lock

# Read-only external TS scanner
corepack pnpm --dir ts-bridge run scan realistic-app
corepack pnpm --dir ts-bridge run scan /path/to/external/ts/project/lib
```
