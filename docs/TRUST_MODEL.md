# SoundTs Trust Model — Conditional 100% Proof under Audited Assumptions (`A1`–`A8`)

SoundTs does **not** claim an informal heuristic such as "99.9% proven." Instead, like formal verification systems such as CompCert and seL4, SoundTs states **100% formally verified Lean 4 theorems parameterized by explicit trust assumptions (`A1`–`A8`)**, and **formally audits the trust model itself inside Lean 4** ([`SoundTs/TrustModelAudit.lean`](../SoundTs/TrustModelAudit.lean)).

---

## 1. Guarantee Tiers & Required Assumptions (`SoundTs/TrustModel.lean`)

| Guarantee Tier | Lean 4 Theorem | What Is 100% Guaranteed | Required Assumptions |
| --- | --- | --- | --- |
| **Core Safety, Termination & Purity** | `SoundTs.conditional_100_core_safety` (Theorem 20) | No `.stuck`, no uncaught `throw`, finite termination, heap non-mutation, 53-bit `SafeInt` bounds, valid Brand invariants | `A1`, `A2`, `A3`, `A8` |
| **Shell Effect & FFI Safety** | `SoundTs.conditional_100_shell_safety` (Theorem 23) | Shell `Effect<Ok, Err>` terminates safely across FFI boundaries on `ExternalTsWorld` and preserves error/value types | `A1`, `A2`, `A3`, `A4`, `A8` |
| **Finite-Domain Functional Spec** | `SoundTs.conditional_100_finite_spec` (Theorem 21 + 24) | Partitioned/enumerated finite domains satisfy locked specs on **100% of inputs — no `A7` needed** | `A1`, `A2`, `A3`, `A5`, `A6`, `A8` |
| **Infinite-Domain Functional Spec** | `SoundTs.conditional_100_infinite_spec` (Theorem 22 + 24) | Infinite domains (`SafeInt`, `bigint`, `string`, `Array`) generalize universally from lifted V8 PBT + mutation killing | `A1`, `A2`, `A3`, `A5`, `A6`, `A7`, `A8` |

---

## 2. Four Real Gaps Caught & Fixed by Lean Self-Auditing (v1.1 → v1.2)

Auditing our initial v1.1 Trust Model directly inside Lean 4 uncovered **4 real gaps**, all now fixed in `SoundTs/TrustModel.lean` and proven necessary in `SoundTs/TrustModelAudit.lean`:

1. **Missing `A8` (Caller Input Well-Typedness)**: Core soundness assumed `ArgsHaveType`, meaning unverified external callers passing ill-typed values (`as any`, `NaN`, forged `Brand`) crash Core at runtime (proven in **Theorem 33**: `evalFuncCall ... = .stuck`). `A8` is now explicitly tracked in all 4 Guarantee Tiers and CLI reports.
2. **Shell Theorem Disconnected from `ExternalTsWorld`**: v1.1 Theorem 23 only reasoned over Lean's internal `evalFuel`. `ExternalTsWorld` now models Shell (`A2_ShellExtractorFaithful`, `A3_ShellRuntimeEquiv`) so Theorem 23 certifies real TS/V8 Shell execution as well.
3. **V8-Test → Lean Deductive Lifting Requires `EncodeInjectiveOn`**: Gate 3/4 execute tests on Node.js V8 rather than Lean. Proving `v8_test_lifts_to_lean` (**Theorem 24**) revealed that lifting V8 outputs back to Lean requires **output encoding injectivity (`EncodeInjectiveOn`)** — formally explaining why lossy JS nested `Option` collapse (`(T | undefined) | undefined`) breaks soundness (**Theorem 28**).
4. **Binding Locked Spec IDs + Proving Consistency & Strict Necessity**: Theorems 21/22 now bind `s ∈ r.specs` directly via `specPred s.specId` and rewrite using `gate_tamper_resistance`; and Theorems 25–33 prove the model is inhabited (non-vacuous) and that every single assumption is strictly necessary.

---

## 3. Complete Specification of Assumptions (`A1`–`A8`) & Formal Audit Proofs

| ID | Name | Lean Formalism | Verification / Mitigation (`Gate 1–5`) | Audited Counterexample (Strict Necessity) |
| --- | --- | --- | --- | --- |
| **A1** | Lean 4 Kernel & Standard Axioms | Lean 4.29.1 kernel + `[propext, Classical.choice, Quot.sound]` | Zero `sorry`/`admit`/custom `axiom`; 48 self-tests; `#print axioms` | Consistency Theorem 25 (`trust_model_consistent`) |
| **A2** | Extractor & Static-Audit Faithfulness | `A2_ExtractorFaithful` / `A2_ShellExtractorFaithful` | Gate 1 static audit + Gate 2 `tsc` extraction + 101 diff checks | Theorem 26 (`necessity_of_A2_extractor`) |
| **A3** | Lean ↔ V8 Equivalence & `EncodeInjectiveOn` | `A3_RuntimeEquiv` / `A3_ShellRuntimeEquiv` | Gate 5 per-witness V8↔Lean parity + 1-level Option enforcement | Theorems 27 & 28 (`necessity_of_A3_runtime_equiv`, `necessity_of_A3_encode_injective`) |
| **A4** | External FFI & `trustedImports` Contract | `A4_FfiContract` (`FfiWellTyped`) | Gate 1 import allowlist + Gate 2 Shell confinement + human approval | Theorem 29 (`necessity_of_A4_ffi_contract`) |
| **A5** | SHA-256 Spec Lock & Spec Hygiene | `A5_SpecLockAssumptions` | Gate 1 canonical SHA-256 verification + mock/skip/`() => true` ban | Theorem 30 (`necessity_of_A5_spec_lock`) |
| **A6** | Human Spec Business Adequacy | `A6_SpecAdequacy` | Human reviews ONLY `*.spec.ts` + config; Gate 3 enforces 100% export coverage | Theorem 31 (`necessity_of_A6_spec_adequacy`) |
| **A7** | Fault-Coupling Hypothesis (Infinite Domains) | `A7_FaultCouplingHypothesis` | Gate 3 boundary sweeps + seeded PBT; Gate 4 single-order AST mutation | Theorem 32 (`necessity_of_A7_fault_coupling`: `if x==777777` backdoor) |
| **A8** | Caller Input Well-Typedness | `A8_CallerInputWellTyped` (`ArgsHaveType`) | Gate 2 Core↔Core typing + strict TS/`schemaDecode`/`inSafeIntRange` borders | Theorem 33 (`necessity_of_A8_caller_well_typed`) |

---

## 4. Practical Human Review Checklist

Before approving `--update-lock`, human reviewers audit only `*.spec.ts` + `sound-ts.config.json`:
1. **`*.spec.ts` (`A6`)**: Concrete witnesses cover critical edge values; finite types have `exhaustive` cases; infinite functions state genuine invariants/oracles.
2. **`sound-ts.config.json` (`A4` & `A5`)**: `trustedImports` is empty or minimally justified; every `equivalentMutants` entry is mathematically equivalent; strict thresholds enabled.
3. **Caller Boundaries (`A8`)**: External TS callers decode untrusted data with `schemaDecode` / `inSafeIntRange` rather than unchecked casts.
