# SoundTs Trust Model — Conditional 100% Proof under Explicit Assumptions (`A1`–`A7`)

SoundTs does **not** claim an informal heuristic such as "99.9% proven." Instead, like formal verification systems such as CompCert and seL4, SoundTs states **100% formally verified Lean 4 theorems parameterized by explicit trust assumptions (`A1`–`A7`)**.

- Every theorem in [`SoundTs/TrustModel.lean`](../SoundTs/TrustModel.lean) guarantees **100% of its claim whenever its listed assumptions hold**.
- Nothing is hidden: both the CLI trust certificate and Lean theorems enumerate *what* is trusted, *how* it is verified or empirically backed, *what breaks* if an assumption fails, and *how future versions can shrink or remove each assumption*.

---

## 1. Guarantee Tiers & Required Assumptions

Different parts of a verified TypeScript codebase require **strictly different** sets of assumptions:

| Guarantee Tier | Lean 4 Theorem | What Is 100% Guaranteed | Required Assumptions |
| --- | --- | --- | --- |
| **Core Safety, Termination & Purity** | `SoundTs.conditional_100_core_safety` (Theorem 20) | No `.stuck`, no uncaught `throw`, finite termination, heap non-mutation, 53-bit `SafeInt` bounds, valid Brand invariants | `A1`, `A2`, `A3` |
| **Shell Effect & FFI Safety** | `SoundTs.conditional_100_shell_safety` (Theorem 23) | Shell `Effect<Ok, Err>` terminates safely across FFI boundaries and preserves error/value types | `A1`, `A2`, `A3`, `A4` |
| **Finite-Domain Functional Spec** | `SoundTs.conditional_100_finite_spec` (Theorem 21) | Partitioned/enumerated finite domains (ADTs, small integer intervals, enums) satisfy specs on **100% of inputs — no `A7` needed** | `A1`, `A2`, `A3`, `A5`, `A6` |
| **Infinite-Domain Functional Spec** | `SoundTs.conditional_100_infinite_spec` (Theorem 22) | Infinite domains (`SafeInt`, `bigint`, `string`, `Array`) generalize universally from boundary PBT + mutation killing | `A1`, `A2`, `A3`, `A5`, `A6`, `A7` |

Notice the crucial separation:
- **Core structural safety (`A1`–`A3`) does NOT depend on human specs (`A6`) or PBT/mutation heuristics (`A7`)**.
- **Exhaustive finite specs (`A1`–`A3`, `A5`, `A6`) prove 100% functional correctness WITHOUT needing `A7`**.
- **Only infinite-domain functional generalization relies on `A7`**, and Gate 3 (boundary-biased PBT + differential oracles) plus Gate 4 (AST Mutation Testing) aggressively stress `A7`.

---

## 2. Complete Specification of Trust Assumptions (`A1`–`A7`)

| ID | Name | Lean Representation | Verification / Mitigation | What Fails If Violated | Roadmap to Shrink / Eliminate |
| --- | --- | --- | --- | --- | --- |
| **A1** | Lean 4 Kernel & Standard Axioms | Lean 4.29.1 kernel + `[propext, Classical.choice, Quot.sound]` | Zero `sorry`, zero `admit`, zero custom `axiom`; verified via `lake build`, 44 self-tests, `#print axioms` | Mathematical proof soundness would break (kernel bug) | Irreducible formal proof checker base |
| **A2** | Extractor & Static-Audit Faithfulness | `SoundTs.A2_ExtractorFaithful` | `diff-test.ts` (13 E2E + 28 concrete + 60 fuzz), Gate 1 zero-loophole AST audit (`@ts-ignore`/`any`/`!`/`as`/`eval` blocked), Gate 5 parity | An unmodeled TS corner case could mislower TS -> Lean IR | Replace `tsc` extractor with Lean-native parser + verified JS emitter |
| **A3** | Lean ↔ Node.js V8 Runtime Equivalence | `SoundTs.A3_RuntimeEquiv` | Gate 5 cross-checks every first-order Core witness in both V8 and Lean `evalFuel`; `diff-test.ts` tests `2n**100n`, `-0`, `MAX_SAFE_INT+1`, Euclidean `div` | Valid Lean theorems might diverge at V8 runtime | Verified `ts_mini` -> JS compiler theorem in Lean 4 |
| **A4** | External FFI & Trusted Import Contract | `SoundTs.A4_FfiContract` (`FfiWellTyped`) | Gate 1 blocks unapproved imports; Gate 2 confines FFI calls to `@layer shell`; `trustedImports` SHA-256 locked | Unverified external library or FFI handler could throw or mutate shared state | Keep `trustedImports` empty/minimal; freeze decoded values at border |
| **A5** | SHA-256 Spec Lock & Host Integrity | `SoundTs.A5_SpecLockAssumptions` (`gate_tamper_resistance`) | Gate 1 recomputes SHA-256 over all `*.spec.ts`, `trustedImports`, `equivalentMutants`, and `thresholds`; rejects mocks/skips/`() => true` | AI agent could weaken specs silently without failing Gate 3/4 | Enforce human approval on `sound-ts.lock.json` via CI `CODEOWNERS` |
| **A6** | Human Spec Business Adequacy | `SoundTs.A6_SpecAdequacy` | Human reviews ONLY `*.spec.ts` + `sound-ts.config.json`; Gate 3 enforces 100% export coverage + >= 1 concrete witness per function | An unstated business edge case could go unchecked | Irreducible specification step; minimized by small Human Review Surface |
| **A7** | Fault-Coupling Hypothesis (Infinite Domains) | `SoundTs.A7_FaultCouplingHypothesis` | Gate 3 boundary sweeps + seeded PBT + differential oracles; Gate 4 single-order AST Mutation Testing (`scorePercent >= minMutationScore`) | A multi-site coupled bug escaping both PBT and single-order mutants could survive | Discharge per-function proofs directly in Lean 4 (`omega`/`decide`/SMT) to eliminate `A7` completely |

---

## 3. Practical Human Review Checklist

Because implementation files (`core` & `shell`) are gated by `verify`, human reviewers only need to audit two things before approving `--update-lock`:

1. **Specifications (`*.spec.ts`)**:
   - Do concrete `witnesses` pin exact critical edge inputs (`0`, `1`, threshold boundaries)?
   - Are finite enum / ADT functions covered by `exhaustive` cases?
   - Do infinite functions state real algebraic/conservation/oracle invariants (`A6`)?
2. **Boundary Configuration (`sound-ts.config.json`)**:
   - Is `trustedImports.core` empty (or minimally justified `A4`)?
   - Is every entry in `equivalentMutants` mathematically equivalent and genuinely unkillable?
   - Are `thresholds.minMutationScore` and `requireSpecLock` strict?
