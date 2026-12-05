# SoundTS Trust Model & TCB

SoundTS separates **machine-checked proofs (`[P]`)** from **empirical testing (`[T]`)** and **unverified/vacuous obligations (`[E]`)**, and never launders weaker evidence into `[P]`.

## 1. Verdict & Trust Stratum Semantics

| Verdict | Meaning |
| :--- | :--- |
| **`PROVED [P]`** | Formally verified inside the Lean 4 kernel (`SoundTs/Model` + `SoundTs/Verify`) over the elaborated `Residual.Term` IR: exhaustive finite-domain discharge, modular Assume–Guarantee linear-arithmetic / string-equality discharge (with machine-checked non-vacuity witness for `ensures`), 2-bit abstract-type policies (`Brand`/`Opaque`/`Secret`), and algebraic-effect capability/bracket/non-interference theorems. |
| **`TESTED [T]`** | Not discharged symbolically (e.g., nonlinear arithmetic or contracts with `List<T>` parameters). Checked via deterministic Concrete + `[P]`-parametric Abstract PBT over `Residual.denote`; **never** promoted to `[P]`. Module grades propagate transitively across runtime and `import type` refined dependencies via `Stratum.join`. |
| **`VACUOUS [E]`** | Precondition is unsatisfiable or too sparse to reach the distinct-sample threshold. Reported honestly as `[E]` rather than silently passing. |
| **`REFUTED [P]`** | Falsified by a concrete counterexample re-verified by the theorem-backed witness checker (`SoundTs/Verify/Witness.lean`). Fails verification (`ok: false`, exit 1). |

**Per-claim ledger (`claims` / `frameCertified` / `given:`):** Alongside the conservative whole-module grade (`module.grade` / `module.stratum`, backed by `verifiedProject_transitive_contracts_gradedCert`), SoundTS reports a per-claim grade for each exported contract or effect together with `frameCertified` and its transitive referenced dependencies (`given: [...]`). During verification, the Lean verifier builds a selective symbolic table (`buildSelectiveSymTableStep` / `buildSelectiveSymTable`) that symbolically cuts **only** previously certified `[P]` upstream exports and leaves all `[T]`/`[E]`/refuted exports uncut (requiring zero contract assumptions on untrusted exports). Consequently, every pure claim discharged at `PROVED [P]` (`frameCertified: true`) — even inside or downstream of a mixed `[T]`/`[E]` module — is machine-checked unconditionally on the real `VerifiedProject.eval` by **`arithSelective_contracts_hold`** & **`arithSelective_call_sound`** (and their incremental prefix counterparts `arithSelectivePrefix_contracts_hold` & `arithSelectivePrefix_call_sound`) with **zero trust** in the unproved Frontend's `fnDeps` graph for `[P]` soundness; exported `Eff` claims are certified unconditionally by `VerifiedProject.effFn_exec_sound` & `effFn_secret_noninterference`. The `given:` dependency list is computed from the Frontend's `fnDeps` + `callObls` scan for human auditability and conservative downward non-laundering (propagating `[T]`/`[E]` onto callers of untrusted helpers; fuel exhaustion fails closed to `[T]`).

## 2. Exact Trusted Computing Base (TCB)

Any bug in the following components can invalidate guarantees claimed at `[P]`:

1. **Lean 4 kernel & axioms**: Standard Lean 4 checker with axioms restricted to `{propext, Quot.sound, Classical.choice}` (machine-audited across 149/149 core declarations by `scripts/audit_model.lean`; zero `sorryAx`, `Lean.ofReduceBool`, `native_decide`, `partial def`, `unsafe`, or custom axioms).
2. **`SoundTs/Model/` & `SoundTs/Verify/`**: The formal semantics, 2-bit boundary policies, algebraic-effect model, finite-domain/linear-arithmetic dischargers, and witness verifier (strictly isolated via 8 `.olean` layer-boundary rule groups / 17 closures).
3. **Unproved `SoundTs/Frontend/`**: Total, `partial`-free TypeScript CST → IR → `VerifiedProject` elaborator. **Not** proved equivalent to TypeScript/JS in Lean; guarded by Lean leaf spell-check (`verifyLeavesSpellSource`) and bit-for-bit `Lean ≡ V8` differential oracle tests (`tests/differential.test.ts`, `tests/self-host-cli.test.ts`).
4. **`packages/sound-ts` runtime**: Module-private `WeakMap` vaults (`shapeVault`, `capShapeVault`, `secretVault`, `capVault`, `resVault`, `effVault`), single-realm load guard, `boundary(...)` validation/deep-freeze, and inbound capability/resource `Shape` quarantine.
5. **`snapshot.ts`, TS parser & V8 execution parity**: Syntax-only `ts.createSourceFile` CST extraction and erasure-only TypeScript execution on V8 — including direct Node.js `erasableSyntaxOnly` type-stripping and erasure-only `tsc` ESM/CJS emit (`target >= ES2022`). Callers **must not** transpile/downlevel `function*` generators or `bigint`, and must deduplicate `"sound-ts"` to one instance per JS realm.
6. **Prebuilt `sound-ts-kernel` binary**: Platform binary distributed via `@sound-ts/kernel-<os>-<arch>` (version-matched against `@sound-ts/cli`) or built from source with `lake build`.

## 3. Threat Model

- **In scope**: Buggy or untyped outer JS/TS callers — including `as any` casts, wrong primitive/record/union/list shapes, missing/extra/symbol/`__proto__` properties, getters, cyclic graphs, subclassed arrays, lone UTF-16 surrogates, swapped or weakened capabilities/resources, and post-call mutation of caller-owned objects — executing in an **intact JS realm**.
- **Out of scope**: Hostile prototype poisoning (`Object.prototype`, `Array.prototype`, `String.prototype`, `Generator.prototype` tampering), compromised V8 / Node.js / OS / supply chain, timing/memory side channels, and arbitrary mutable side effects inside unverified outer JS handlers.

## 4. Outer-Caller Obligations

To preserve end-to-end soundness across the JS/TS ↔ `*.sound.ts` seam, outer code must uphold four rules:

1. **Enter only via `[boundary]` exports**: Never value-import `[internal]` functions or `Brand`/`Opaque` constructors from `*.sound.ts` (import only `[boundary]` exports, `Shape`s, `Secret` handles, `[value]` constants, or `import type`). Enforce automatically in CI with `sound-ts check <dir> --check-outer-imports` (test files `*.test.*` / `*.spec.*` are exempt).
2. **Match per-slot `(name, resShape)` on `Eff` boundaries**: Every trailing capability/resource parameter on a `boundary(...)` `Eff` function must be paired with `Shape.cap`, `Shape.res`, or `Shape.capRecord`, and callers must construct live handlers via `Eff.capability` / `Eff.resource` using the exact same name and `resShape` (including `Shape.refined` predicates).
3. **Keep `Secret.conceal` / `Secret.reveal` outer-only**: Construct and unwrap secrets only at trusted outer edges; never log raw secrets or pass them to untrusted capabilities.
4. **Never forge `Brand` / `Opaque` values**: Wrap/unwrap only inside the verified owner `*.sound.ts` module. External capabilities and resources are statically forbidden from returning `Brand`/`Opaque` values (`E_CAP_BRAND_RETURN`); return plain carriers and wrap inside the owner module.
