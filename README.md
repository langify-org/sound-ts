# sound-ts

**Conditional 100% Formal Proof under Explicit Trust Assumptions (`A1`–`A7`)** for TypeScript (`v1.1`).

> Instead of claiming informal percentages such as "99.9% verified", `sound-ts` proves **100% mathematically verified Lean 4 theorems explicitly parameterized by exact trust assumptions (`A1`–`A7`)** — making completely transparent *what* must be trusted, *how* each assumption is backed, *what breaks* if an assumption fails, and *how humans only need to review `*.spec.ts` + `sound-ts.config.json`*.

---

## Conditional 100% Guarantee Tiers (`SoundTs/TrustModel.lean`)

| Guarantee Tier | Lean 4 Theorem | What Is 100% Guaranteed | Required Trust Assumptions |
| --- | --- | --- | --- |
| **Core Safety, Termination & Purity** | `SoundTs.conditional_100_core_safety` (Theorem 20) | No runtime `.stuck`, no uncaught `throw`, finite termination, heap non-mutation, 53-bit `SafeInt` bounds, valid Brand invariants | `A1`, `A2`, `A3` |
| **Shell Effect & FFI Safety** | `SoundTs.conditional_100_shell_safety` (Theorem 23) | Shell `Effect<Ok, Err>` terminates safely across FFI boundaries and preserves error/value types | `A1`, `A2`, `A3`, `A4` |
| **Finite-Domain Functional Spec** | `SoundTs.conditional_100_finite_spec` (Theorem 21) | Exhaustively enumerated finite domains & ADTs satisfy specs on **100% of inputs (without `A7`)** | `A1`, `A2`, `A3`, `A5`, `A6` |
| **Infinite-Domain Functional Spec** | `SoundTs.conditional_100_infinite_spec` (Theorem 22) | Infinite domains (`SafeInt`, `bigint`, `string`, `Array`) generalize from boundary PBT + 100% non-equivalent mutation killing | `A1`, `A2`, `A3`, `A5`, `A6`, `A7` |

Full assumption specifications and future elimination roadmaps: [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md).

---

## Explicit Trust Assumptions (`A1`–`A7`)

| ID | Assumption | Lean Symbol | How Checked / Mitigated Today |
| --- | --- | --- | --- |
| **A1** | Lean 4 Kernel & Standard Axioms | `Lean Kernel` (`[propext, Classical.choice, Quot.sound]`) | `lake build` (0 warnings), 44 executable self-tests, 0 `sorry`/`admit`/custom axioms |
| **A2** | Extractor & Static-Audit Faithfulness | `SoundTs.A2_ExtractorFaithful` | Gate 1 zero-loophole AST audit (`@ts-ignore`/`any`/`!`/`as`/`eval` banned) + Gate 2 `tsc` extraction + 101 differential checks (`diff-test.ts`) |
| **A3** | Lean ↔ Node.js V8 Runtime Equivalence | `SoundTs.A3_RuntimeEquiv` | Gate 5 cross-checks every first-order Core witness in both Node.js V8 and Lean `evalFuel` |
| **A4** | External FFI & `trustedImports` Contract | `SoundTs.A4_FfiContract` (`FfiWellTyped`) | Gate 1 import allowlist + Gate 2 Core/Shell isolation + human approval of `trustedImports` |
| **A5** | SHA-256 Spec-Lock & Spec Hygiene | `SoundTs.A5_SpecLockAssumptions` | Gate 1 verifies SHA-256 over `*.spec.ts`, `trustedImports`, `equivalentMutants`, `thresholds` and bans mocks/skips/`() => true` |
| **A6** | Human Spec Business Adequacy | `SoundTs.A6_SpecAdequacy` | Human reviews ONLY `*.spec.ts` + `sound-ts.config.json`; Gate 3 enforces 100% export coverage |
| **A7** | Fault-Coupling Hypothesis (Infinite Domains) | `SoundTs.A7_FaultCouplingHypothesis` | Gate 3 boundary sweeps + seeded PBT + differential oracles; Gate 4 kills single-order AST mutants |

---

## Architecture & Module Map

### Lean 4 Formal Kernel, Diagnostics, Verification Gate & Trust Model

| File | Role |
| --- | --- |
| `SoundTs/Types.lean` | Structural `Ty` (`int`, `safeInt`, `str`, `bool`, `unit`, `list`, `option`, `record`, `adt`, `result`, `effect`, `fn isShell`, `brand`), 53-bit IEEE-754 bounds, structural subtyping `subTy` |
| `SoundTs/Syntax.lean` | `Layer` (`.core` / `.shell`), `SourceSpan`, `SafeInt` vs `bigint` separated AST |
| `SoundTs/Semantics.lean` | `Heap`, `ExtWorld`, `FfiImpl`, `.vClosure`, step-bounded evaluator `evalFuel` & monotonicity `evalFuel_mono` |
| `SoundTs/Checker.lean` | Layered data-type check `checkDataTy`, join calculation `joinSubTy`, `subTy`-aware `checkExpr`, `checkFuncs`, `checkPbtCoverage` |
| `SoundTs/Soundness.lean` | **Theorems 1–5, 9–11b, 13–15** (Core/Shell safety, termination, purity, Brand predicates, exhaustive `switch`, non-interference, Effect safety, Monad laws, subtyping, closure termination, 53-bit `SafeInt` bounds) |
| `SoundTs/MetaTheory.lean` | **Theorems 6–8** (PBT reproducibility, finite-domain completeness, export ↔ PBT coverage soundness, mutation kill soundness) |
| `SoundTs/Diagnostics.lean` | **Theorems 12a–12b** multi-error linter `diagnoseProgram` (`diagnoseProgram p = [] ↔ checkProgram p = true`) |
| `SoundTs/VerificationGate.lean` | **Theorems 16–19** (gate soundness, partitioned exhaustive completeness, mutation-suite distinction, spec-lock tamper resistance) |
| `SoundTs/TrustModel.lean` | **Theorems 20–23** explicit `AssumptionId` (`A1`–`A7`), `GuaranteeTier`, `ExternalTsWorld`, and Conditional 100% Theorems (`conditional_100_*`) |
| `SoundTs/Examples.lean` | Verified examples and negative test programs |
| `SoundTs/JsonCodec.lean` | `Lean.Data.Json` codecs for programs, diagnostics, arbitrary-precision ints, and batch execution |
| `Main.lean` | 44 self-tests (`self-test`) + `check` / `lint` / `eval` / `batch` CLI |

### TypeScript Spec DSL, Static Auditor, Mutation Engine & CLI (`ts-bridge/`)

| File | Role |
| --- | --- |
| `ts-bridge/src/runtime.ts` | Safe runtime primitives (`Result`, `Option`, `Brand`, `defineSchema`, `Effect`, `defineFfi`, `safeAdd`/`safeSub`/`safeMul`/`safeDiv53`, `safeDivBig`, `intToSafeInt`, `jsToSoundVal`) |
| `ts-bridge/src/extract.ts` | TypeScript 5.9 Compiler API extractor (1-level `T \| null`, intersection `Brand`, topological local bundling, resilient per-declaration scanner) |
| `ts-bridge/src/spec.ts` | Zero-dependency Spec DSL (witnesses, `ENUM_CAP` exhaustive finite domains, boundary-biased seeded PBT + shrinking, relational laws, differential oracles, `deepFreeze`) |
| `ts-bridge/src/audit.ts` | SHA-256 Spec Lock (`sound-ts.lock.json`), zero-loophole static auditor (`@ts-ignore`/`any`/`!`/`as`/dynamic escapes/import allowlist), spec hygiene auditor |
| `ts-bridge/src/mutate.ts` | AST semantic mutation engine (relop, logic, arith, `safeAdd` family, ternary/`if`, HOFs, numeric/BigInt/string literals) |
| `ts-bridge/src/trust-model.ts` | TS runtime mirror of `A1`–`A7` Trust Assumptions, 4 Guarantee Tiers, and `--assumptions` formatter |
| `ts-bridge/src/verify.ts` | 5-Gate Conditional 100% Proof Certificate CLI (`verify`, `--assumptions`, `--update-lock`, `--json`, `--agent`) |
| `ts-bridge/src/scan.ts` | Read-only external TS project auditor |
| `ts-bridge/realistic-app/` | Multi-file app (`domain.ts`, `pipeline.ts`, `sync-shell.ts`), human-reviewed specs (`domain.spec.ts`, `pipeline.spec.ts`, `sound-ts.config.json`, `sound-ts.lock.json`), and PR violation candidate (`buggy-pr-candidate.ts`) |
| `ts-bridge/src/diff-test.ts` | E2E `lint` + concrete V8 vs Lean checks + 60-case random fuzzing + `realistic-app` bundle tests |
| `ts-bridge/src/verify-test.ts` | Clean baseline + 10-Attack Adversarial AI-Cheat Benchmark (including hidden backdoor caught strictly by Gate 4 mutation testing with `coreSafety` vs `infiniteSpecs` tier distinction) |

---

## Commands

```bash
# Lean 4 build & 44 self-tests
lake build
lake env lean --run Main.lean self-test

# TypeScript strict typecheck + differential tests + 10-attack adversarial benchmark
corepack pnpm --dir ts-bridge run typecheck
corepack pnpm --dir ts-bridge test

# Conditional 100% Proof Certificate (+ full A1-A7 breakdown)
corepack pnpm --dir ts-bridge run verify realistic-app
corepack pnpm --dir ts-bridge run verify realistic-app --assumptions
corepack pnpm --dir ts-bridge run verify realistic-app --agent

# Update SHA-256 lock after human review of *.spec.ts / sound-ts.config.json
corepack pnpm --dir ts-bridge run verify realistic-app --update-lock

# Read-only external TS scanner
corepack pnpm --dir ts-bridge run scan realistic-app
corepack pnpm --dir ts-bridge run scan /path/to/external/ts/project/lib
```
