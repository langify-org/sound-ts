# SoundTS Trust Model & TCB

SoundTS separates **machine-checked proofs (`[P]`)**, **human specification surface & proved unsatisfiable spec defects (`[S]`)**, **empirical testing residuals & coverage starvation (`[T]`)**, and **external / outer-caller boundary obligations (`[E]`)**, and never launders weaker evidence into `[P]`.

## 1. Strata, `(Spec, Γ)` Separation, & `SpecLock`

| Stratum / Verdict | Meaning |
| :--- | :--- |
| **`PROVED [P]`** | Discharged inside the Lean 4 kernel over elaborated `Residual.Term` via Layer-2 $O(N)$ **`runFrameProject`** (proved equal to `frameTool`, composing with `projectWitnessTool` as `verifiedPipelineTool`): finite-domain enumeration, selective modular linear-arith / string-eq with non-vacuity witnesses, 2-bit abstract types (`Brand`/`Opaque`/`Secret`), algebraic-effect `UsesOnly` / `ValBalanced` / `ValPrefixSafe` / `effFn_secret_noninterference`, and `ρ`-independence (`callOblHolds_eff`, `frameTool_callObl_eff_sound`). |
| **`[S]` (`Spec` & proved `VACUOUS [S]`)** | Human-reviewed specification surface (`res.spec`: exported contracts, `Eff` rows, and Layer-2 `spec.canonical` from `Verify.FiberLock.extractProjectSpec`), plus **machine-proved `VACUOUS [S]`** unsatisfiable preconditions (`evalFrameObl_vacuous`). Never masked by `[T]` or laundered to `[P]`. |
| **`TESTED [T]` & `SPARSE [T]`** | Kernel residuals left undischarged by `runFrameProject` (e.g., nonlinear arithmetic, `List<T>` parameters), checked via deterministic Concrete + `[P]`-parametric Abstract PBT (`residual.kernel`). Coverage starvation (`< minValid` distinct samples) reports **`SPARSE [T]`** in `residual.defects`, ranked `PROVED > TESTED > SPARSE > VACUOUS > ABSTRACT_FAIL > REFUTED`. |
| **`[E]` (External & outer boundary)** | External `Eff` capabilities/resources and 4 outer-caller rules (§4) surfaced in `residual.env`. `--check-outer-imports` marks `outer-boundary-imports` as **`checked`** (unproved static TS AST scan, 0 violations) — never falsely labeled formally discharged. |
| **`REFUTED [P]`** | Falsified by a concrete witness re-verified by `Verify.Witness.projectWitnessTool` or `runFrameProject`. Exits 1 (`ok: false`). |

- **Per-claim ledger & zero laundering**: `SoundTs/Cli/Check.lean` calls Layer-2 `runFrameProject` directly and holds no Layer-3 `[P]` table (`agTbl` is isolated strictly to `[T]` fallback). `PROVED [P]` / `frameCertified: true` originates exclusively from `FrameOutcome.proved`, with zero trust in Frontend `fnDeps` for `[P]` soundness.
- **`SpecLock` (`--write-lock` / `--lock-spec`)**: hashes `spec.canonical` per module (SHA-256, transitively closed over cross-module spec-referenced exports via `specReferencedExports`) plus approved `Γ.{kernel, env}`, and renders human-readable Before → After diffs from Layer-2 canonical IR on `E_FIBER_DRIFT`. Backed by `SoundTs.linkedProject_proved_fiber_refactor_no_rereview` (instantiating frozen `Residual.SpecGraph.fiber_refactor_no_rereview`), SoundTS emits whole-project **`re-review needed: no (for locked Spec)`** (`status: "proved"`) **only** when `Spec_new == Spec_locked ∧ Γ.defects == ∅ ∧ Γ_new.kernel == [] ∧ Γ_new.env ⊆ Γ_locked.env`. When `[T]` residuals remain without drift, top-level stays honestly `status: "retested"`, `reReviewNeeded: true`, `theorem: null` (*re-tested, not formally proved*), while individual modules whose local obligations are 100% frame-proved (`frameCertified: true`) and whose claims have zero transitive `[T]` dependencies receive per-module `reReviewNeeded: false` backed by `SoundTs.linkedProject_proved_modules_fiber_refactor_no_rereview` (eliminating project-wide `[T]` poisoning without laundering `[T]` callers). Protect lockfiles via human approval (e.g., `CODEOWNERS`) so an AI cannot regenerate the lock in the same PR.
- **Honest scope**: Lean certifies the kernel residual slice (`ProjectObl`s) and `ProjectSpec` fiber; `[S]` intent prompts, `[E]` prompts, and `--lock-spec` JSON/SHA-256 diffing live in untrusted `SoundTs/Cli/Manifest.lean` and `packages/cli/src/spec-lock.ts`. Unspecified behavior (uncontracted exports, `Eff` call multiplicity) remains outside `Spec`.

## 2. Exact Trusted Computing Base (TCB)

Any bug in these components can invalidate `[P]` claims:

1. **Lean 4 kernel & standard axioms**: Axioms restricted to `{propext, Quot.sound, Classical.choice}` — machine-audited across **179/179** core declarations and **61/61** computability targets by `scripts/audit_model.lean` (zero `sorryAx`, `Lean.ofReduceBool`, `native_decide`, `partial def`, `unsafe`, or custom axioms).
2. **`Toolkit/`, `SoundTs/Model/`, & `SoundTs/Verify/`**: TS-agnostic toolkit (`Grade`, `Transport`, `Obligation`, `ValEff`, `SymExec`), formal semantics (`Model/Project`), pure metatheorems (`Model/Cert`), dischargers (`Verify/{Discharge,SymPrim,Frame}`), fiber-lock (`Verify/FiberLock`), and witness verifier, isolated by **9 `.olean` layer-boundary rule groups (25 closures)**.
3. **Unproved `SoundTs/Frontend/`**: Total, `partial`-free CST → IR → `LinkedProject` elaborator (`TypeRes`/`Typing`/`Narrow`/`ElabExpr` strictly Effect-free). **Not** proved equivalent to JS/TS in Lean; decides emitted `callObls` and `.wrap` refinement checks (`coerceRefTerm`). Guarded by `verifyLeavesSpellSource`, bit-for-bit `Lean ≡ V8` differential oracle tests, and seeded program/verdict/rejection fuzzing.
4. **`packages/sound-ts` runtime**: Module-private `WeakMap` vaults, single-realm load guard, `boundary(...)` validation/deep-freeze, and inbound capability/resource `Shape` quarantine.
5. **`snapshot.ts`, TS parser & V8 erasure parity**: Syntax-only `ts.createSourceFile` CST extraction and erasure-only TS execution (`target >= ES2022`, no generator/`bigint` downleveling, single deduplicated `"sound-ts"` instance per realm).
6. **Prebuilt `sound-ts-kernel` binary**: Version-matched `@sound-ts/kernel-<os>-<arch>` binary or local `lake build`.

## 3. Threat Model

- **In scope**: Buggy or untyped outer JS/TS callers (`as any`, malformed shapes, extra/symbol/`__proto__` keys, getters, cycles, subclassed arrays, lone UTF-16 surrogates, swapped/weakened capabilities or resources, post-call mutation) in an **intact JS realm**.
- **Out of scope**: Prototype poisoning (`Object.prototype` / `Array.prototype` / `String.prototype` / `Generator.prototype`), compromised V8/Node/OS/supply chain, side channels, and arbitrary mutable side effects inside unverified outer JS handlers.

## 4. Outer-Caller Obligations

1. **Enter only via `[boundary]` exports**: Never value-import `[internal]` functions or `Brand`/`Opaque` constructors from `*.sound.ts` (checked statically in CI via `--check-outer-imports`; `*.test.*`/`*.spec.*` exempt).
2. **Match per-slot `(name, resShape)` on `Eff` boundaries**: Pair trailing capability/resource parameters with `Shape.cap` / `Shape.res` / `Shape.capRecord` and construct live handlers with the exact same name and `resShape` (including `Shape.refined`).
3. **Keep `Secret.conceal` / `Secret.reveal` outer-only**: Never log raw secrets or pass them to untrusted capabilities.
4. **Never forge `Brand` / `Opaque` values**: Wrap/unwrap only inside the verified owner `*.sound.ts` module (`E_CAP_BRAND_RETURN` blocks `Brand`/`Opaque` returns from external capabilities/resources).
