# SoundTS

A minimal, Direct-Exec verified TypeScript subset (`*.sound.ts`) built directly on top of [`residual-verification`](https://github.com/langify-org/residual-verification).

`*.sound.ts` files are plain TypeScript modules that run directly on Node.js 26 without a build or transpile step (`erasableSyntaxOnly`), while a Lean 4 verification kernel (`sound-ts-kernel`) enforces three orthogonal pillars:
1. **2-bit abstract-type policy (`canIntro`, `canElim`)** directly over `Residual.BoundaryPolicy` (`Brand`, `Opaque`, `Secret` — `[P]`).
2. **Unified 0-byte erasable refinements & behavioral contracts (`Refined<T, _Ens, _Req?>`)** unifying value/record/Opaque Σ-type refinements (`Refined<bigint, typeof isNonNeg>`, `Refined<Infer<typeof Money>, typeof isMoney>`) and function Π-type post/pre-conditions (`Refined<(x: T) => R, typeof post, typeof pre?>`, including precondition-only `Refined<Fn, undefined, typeof pre>` and `boundary(...)` functions), paired with reusable single-source-of-truth `Shape` constants (`InferShape<typeof FooShape>` + once-at-boundary `Shape.refined(inner, pred)` validation), machine-checked `ModContractInfo.SoundFor` proofs, trusted exact `[P]` finite-domain (`Verify.Discharge`) and **modular Assume–Guarantee Symbolic Contract Cut (`Verify.Arith` + `Residual/Bridge/SymArith.lean`)** discharge (proving against upstream `_Ens` contracts without unfolding callee bodies — unifying `[P]` and `[T]` on one modular proposition and proving all **16/16** obligations in `examples/order-flow/` at `PROVED [P]` with zero external solvers), theorem-backed witness refutation (`Verify.Witness`), deterministic per-parameter-pool Concrete + Abstract PBT (`Cli.Pbt`), and graded `[P]`/`[T]` trust-stratum propagation (`Residual.Stratum.join`, never laundering `[T]` into `[P]`).
3. **Cold Algebraic Effects & Parametric Capability/Resource/Secret Conservation (`Eff<Cap, A>`, `Capability`, `Resource`, `Eff.do`, `Eff.bind`, `Eff.par`, `Eff.bracket`)** bridged directly to upstream `Residual/Bridge/ValueEffect.lean` (`[P]`): `Eff.do(function* () { yield* ... })` builds 100% cold descriptors (`WeakMap` vault, zero eager execution, safe reuse in `Eff.par(job, job)`), `Eff.bracket` guarantees balanced acquire/release cleanup even on failure, `Eff` capability rows statically enforce `UsesOnly` containment (`effFn_usesOnly`, `effFn_exec_sound`), Secret non-interference proves that public capabilities and observable traces (`fraud`/`stock`/`db`/`log`) are 100% independent of `Secret` values passed to secret-bearing capabilities like `gateway` (`effFn_secret_noninterference`), outer `Eff.capability(name, resShape, handler)` / `Eff.resource(name, handleShape, acquire, release)` quarantine and deep-freeze all inbound external values (turning invalid responses into clean `{ kind: "err" }` outcomes without calling `release` on bad handles), `boundary([DataShapes...], (data..., caps...): Eff<...>)` hardens effectful entrypoints (validating & deep-freezing leading data arguments and ensuring trailing capability/resource parameters come strictly from `Eff.capability`/`Eff.resource`), and return-type Σ-refinements `Eff<Cap, Refined<R, typeof inv>>` plus inner pure `CallObl`s discharge through the untouched `Verify/Arith` prover (while function-level `_Ens` lives on pure Functional Core functions).

| Construct | `(canIntro, canElim)` / Stratum | Semantics |
| :--- | :--- | :--- |
| **`Brand(tag, shape)`** | `(owner, all)` `[P]` | Owner wraps via `X.wrap(v)`; every module transparently reads the carrier; non-owners introduce zero wrap gates (`verifiedProject_non_owner_zero_wrap_gates`). Supports companion `Refined<Infer<typeof X>, typeof inv>` invariants checked at owner `.wrap`. |
| **`Opaque(tag, shape)`** | `(owner, owner)` `[P]` | Bi-sealed ADT: ONLY owner may `X.wrap(v)` and `X.unwrap(v)`. Even inside the owner, reading the carrier requires explicit `.unwrap(v)` (matching TS phantom types). Companion `Refined<Infer<typeof X>, typeof inv>` invariants are verified at `.wrap` and assumed downstream without breaking `[P]` non-owner non-interference or representation independence (`verifiedProject_opaque_non_owner_rep_independence`). |
| **`Secret(tag, shape)`** | `(none, none)` `[P]` | Unowned reader-free negative seal: neither introducible nor eliminable inside `*.sound.ts`; `conceal`/`reveal` exist only in outer JS/TS. Unconditional project-level and per-export non-interference across all modules (`verifiedProject_noninterference`, `verifiedProject_export_fn_noninterference`), even when `Brand` and `Opaque` coexist. |
| **`Refined<T, _Ens, _Req?>`** | 0-byte erasable type mark `[P]` / `[T]` / `[E]` | Completely stripped by Node 26 `erasableSyntaxOnly` (0 runtime bytes). Unifies value/record/Opaque refinements (Σ-types) and function post/pre-conditions (Π-types, including precondition-only `Refined<Fn, undefined, typeof pre>` and `boundary` functions). Emits `ensures`, `callRequires`, and `refinement` obligations (0 obligations on already-refined flows or `if (pred(x))` narrowing), checked by `Verify.Discharge` (`PROVED [P]` / `REFUTED [P]` / `VACUOUS [E]`), certified in-kernel `Verify.Arith` linear-arithmetic & string-equality discharge (`PROVED [P]` with machine-checked non-vacuity witness for `ensures`), per-parameter-pool Concrete PBT + `Verify.Witness`, and `[P]`-parametric Abstract Mode (`ABSTRACT_FAIL` / `TESTED [T]`). |
| **`Shape` Constants & `InferShape<typeof S>`** | Single-source-of-truth validation `[P]` | Named `Shape` constants (`Shape.enum`, `Shape.record`, `Shape.union`, `Shape.opt`, `Shape.refined`, `Shape.secret`) share one runtime descriptor across modules, `Brand`/`Opaque`, `boundary(...)`, and `InferShape<typeof S>` types (preserving `Shape.refined` predicates). Validates, deep-clones, and deep-freezes untrusted outer JS inputs once at `boundary(...)` entrypoints (`E_BOUNDARY_UNREFINED_SHAPE` blocks unrefined shapes paired with refined parameters). String-literal enums and tagged unions erase tightly to `RTy.sum` so finite state machines are exhaustively `PROVED [P]` via upstream `RTy.enumFinite?`. |
| **`Data<T>` & Exhaustive `switch`** | 0-byte erasable sugar `[P]` | `Data<T>` recursively marks plain records/unions `readonly` (eliminating per-field `readonly` noise while preserving `Brand`/`Opaque`/`Secret`/`Eff`/`Resource` phantom markers and functions). Exhaustive `switch` statements over discriminated union tags (`switch (r.kind)`), string-literal enums (`switch (state)` with stacked fallthrough-free labels `case "shipped": case "cancelled":`), and plain `string` (requiring `default:`) lower directly to tight `caseSum`/`ite` trees with zero redundant final checks and full path-sensitive narrowing. |
| **`Eff<Cap, A>`, `Capability`, `Resource`, `Eff.do`** | Cold algebraic effects `[P]` | Cold descriptor tree (`WeakMap` vault; `Eff.do(function* () { yield* ... })`, `Eff.pure`, `Eff.fail`, `Eff.bind`, `Eff.par`, `Eff.bracket`; outer-TS-only `Eff.capability(name, resShape, handler)`, `Eff.resource(name, handleShape, acquire, release)`, `Eff.run`, `Eff.runTraced`). Quarantines & deep-freezes inbound capability/resource values via `Shape` (and deep-freezes `Eff.run`/`Eff.runTraced` outputs), supports `boundary([DataShapes...], (data..., caps...): Eff<...>)` entrypoints rejecting forged raw JS functions, and statically enforces capability-row containment (`UsesOnly`, `E_UNDECLARED_CAP`), balanced bracket acquire/release (`ValBalanced ∧ ValPrefixSafe`), purity separation (`E_EFF_IN_PURE`, `E_EFF_IN_PRED`), and `[P]` Secret non-interference across observable traces (`effFn_secret_noninterference`). Function-level `_Ens` lives on pure functions (Functional Core), while `Eff` functions certify return-type Σ-refinements `Eff<Cap, Refined<R, inv>>` and inner pure `CallObl`s via `Verify.Arith`. |

## Architecture & Repository Layout

```text
sound-ts/
├── SoundTs/
│   ├── Model/             # Layer 1: Pure verification core (Init + Residual + SoundTs.Model only)
│   │   ├── Prim.lean      # TsBase / TsLit / TsOp / tsPrimSig
│   │   ├── Types.lean     # BaseTy (incl. strEnum & discriminated union) / DataTy / FnSig, BrandMode, 2-bit projectPol (isolated from Contract & Effect)
│   │   ├── Contract.lean  # PredRef, RefBaseTy / RefDataTy / RefParams (Residual.RefTy bridge), ExportContract, ModObl, LinkedModObl, CallObl, ModContractInfo (incl. specDepNames)
│   │   ├── Effect.lean    # TsVal / TsEff (Residual.Bridge.ValueEffect), EffSlot, EffFnDecl, computable evalEff/runScripted, [P] capability & bracket-conservation theorems
│   │   ├── Project.lean   # ModSurfaceMeta, CheckedMod (carrying hContracts & effFns), VerifiedProject
│   │   └── Cert.lean      # Computable VerifiedProject.eval/evalDepEnv/evalDepEnvEff, 2-bit NI/ADT theorems, linked/graded contract & [P] effFn_secret_noninterference certs
│   ├── Verify/            # Layer 2: Trusted exact dischargers & theorem-backed witness verifier (Init + Residual + Model + Verify only)
│   │   ├── Discharge.lean # Exact [P] finite-domain & syntactic discharger (`dischargeTool`, `dischargeEnsures`, `dischargeCall`)
│   │   ├── Arith.lean     # Modular Assume-Guarantee Symbolic Contract Cut linear-arithmetic & string-equality prover adapter over `Residual.Bridge.SymArith` (zero external solvers)
│   │   └── Witness.lean   # checkFixedWitness, checkProjectWitness, checkScopedWitness, checkCallWitness, projectWitnessTool
│   ├── Ts/                # SoundTS-agnostic TypeScript CST SDK (Lean.Data.Json only)
│   │   └── Cst.lean       # TsProjectSnapshot decoder + pure Lean verifyLeavesSpellSource
│   ├── Frontend/          # Pure, total CST -> Ir -> VerifiedProject pipeline (zero partial def / Verify / IO)
│   │   ├── Ir.lean        # Init-only pure syntax IR (zero Json/Ts/Model/Residual)
│   │   ├── Extract.lean   # Exhaustive CST -> Ir extractor (SoundTs.Ts.Cst + Ir only)
│   │   ├── TypeRes.lean   # Unified parameterized Type & Shape resolver (`ShapeInfo`, `InferShape`, `RefDataTy`)
│   │   ├── Narrow.lean    # Typing context, `LetChain`, indexed `RefTerm` + single `coerceRefTerm` funnel, narrowing
│   │   ├── ElabExpr.lean  # Bidirectional `RefTerm` expression & statement elaborator
│   │   └── Elaborate.lean # 2-pass Ir -> VerifiedProject driver with companion ordering & `ModContractInfo.SoundFor` proofs
│   └── Cli/               # Layer 3: Untrusted proposer, manifest renderer, Term-seam oracle, JSON kernel entrypoint
│       ├── Pbt.lean       # SplitMix64 PRNG, project-wide scraper, per-param valid pools, Concrete + Abstract PBT, DAG Stratum.join grading (incl. specDepNames)
│       ├── Manifest.lean  # Deterministic IR, contract verdict & algebraic-effect manifest renderer
│       ├── Oracle.lean    # Term-seam, Non-Interference & Effect (runScriptedValEff) differential oracle
│       └── Main.lean      # sound-ts-kernel CLI binary (`check`, `eval`, `runEff`)
├── scripts/
│   └── audit_model.lean   # Machine-checked .olean layer-boundary (8 rule groups / 16 closures), computability (41/41), and axiom (125/125) audit
├── packages/
│   ├── sound-ts/          # Single zero-dependency runtime file (`Shape`, `Refined`, `Brand`, `Opaque`, `Secret`, `boundary`, cold `Eff`/`Capability`/`Resource`)
│   └── cli/               # `@sound-ts/cli`: SoundTS-agnostic CST snapshotter (`snapshot.ts`) + CLI kernel bridge (`cli.ts` incl. `runKernelEff`)
├── examples/
│   └── order-flow/        # End-to-end Direct-Exec mini-app (`state`/`money`/`auth`/`checkout`/`service` ALL 16/16 PROVED [P], `demo.ts`)
└── tests/                 # Kernel soundness/CST integrity, refinements & contracts, unions/enums, algebraic effects, runtime hardening, order-flow, and V8 differential oracle tests
```

## Core Design Principles

1. **Direct-Exec Stateless Runtime ([index.ts](packages/sound-ts/src/index.ts))**: Single zero-dependency file, zero global tag registries, zero runtime contract wrappers. `Refined<T, _Ens, _Req?>` and `Data<T>` are pure 0-byte TypeScript type helpers stripped completely by Node 26 `erasableSyntaxOnly`. `Brand.wrap`, `Opaque.wrap`, `Opaque.unwrap`, and `Secret` have zero runtime cost. `boundary(argShapes, fn)` validates (including `Shape.refined` & `Shape.enum` once at entry), deep-clones, and deep-freezes all incoming arguments and its return value.
2. **Agnostic TS CST Snapshotter + Lean Leaf Spell-Check**: [snapshot.ts](packages/cli/src/snapshot.ts) uses only `ts.createSourceFile` (no `ts.Program`, no `ts.TypeChecker`, zero SoundTS logic) to emit a canonical CST alongside exact raw source text. In Lean, [Cst.lean](SoundTs/Ts/Cst.lean) (`verifyLeavesSpellSource`) checks that CST leaves spell the raw source modulo whitespace/comments, and [Extract.lean](SoundTs/Frontend/Extract.lean) exhaustively matches every CST child list into [Ir.lean](SoundTs/Frontend/Ir.lean).
3. **Unified 2-Bit Policy (`projectPol`) & Erasure-Invisible Refinements/Effects**: `RTy.box` carries no polarity flag; `Types.lean` imports neither `Contract.lean` nor `Effect.lean` (enforced by Audit Rule 1b), keeping refinements, contracts, and algebraic effects 100% orthogonal to 2-bit abstract types (`RefBaseTy.top_subtyping_orthogonal`). `Elaborate.lean` enforces cycle-free predicate ordering, emits Refinement Intro `CallObl`s only for newly required predicates (0 obligations when already guaranteed or narrowed via `if (pred(x))`), proves `ModContractInfo.SoundFor body` structurally without `sorry`, and elaborates `Eff.do`/`Eff.par`/`Eff.bracket` into `EffFnDecl` without touching `Verify/Arith.lean`.
4. **Exhaustive Finite-Domain + Modular Assume–Guarantee Symbolic Contract Cut `[P]` Discharge & Concrete/Abstract PBT**: [Pbt.lean](SoundTs/Cli/Pbt.lean) runs trusted `Verify.Discharge.{dischargeEnsures, dischargeCall}` first (exhaustively discharging finite domains like booleans, string-literal enums, and finite state-machine unions at `PROVED [P]`, or refuting at `[P]` / flagging vacuous `[E]`), then runs trusted in-kernel `Verify.Arith` using **Symbolic Contract Cut** (`buildModularSymTable` proves against upstream `_Ens` contracts without unfolding callee bodies, unifying `[P]` and `[T]` on one modular Assume–Guarantee proposition backed by upstream `Residual/Bridge/SymArith.lean` Farkas & string-equality certificates with machine-checked non-vacuity witnesses for `ensures` and zero external solvers — proving all **16/16** obligations in `examples/order-flow/` at `PROVED [P]`), and for nonlinear or unresolved obligations falls back to project-wide literal scraping, per-parameter valid pools, Concrete PBT backed by `Verify.Witness`, and `[P]`-parametric Abstract Mode mutating contracted callees within BOTH `retRef.validAt` and `ensures`, propagating module grades via `Residual.Stratum.join`.
5. **Machine-Checked Layer Boundaries & Axiom Audit ([audit_model.lean](scripts/audit_model.lean))**: Run automatically by `pnpm run test:formal`, inspecting `.olean` transitive closures (`trustLevel := 0`) across 8 one-way layer rule groups (16 closures), 41/41 computability checks, and `Lean.collectAxioms` across all 125 core Model + Verify declarations.
6. **Term-Seam, Effect & Non-Interference Differential Oracle ([differential.test.ts](tests/differential.test.ts))**: Verifies Node 26 `module.stripTypeScriptTypes(..., { mode: "strip" })`, imports the exact checked `*.sound.ts` files directly in V8, and cross-checks computable Lean `VerifiedProject.eval` and `EffFnDecl.runScripted` (`runScriptedValEff`) bit-for-bit against Node 26 V8 execution and `Eff.runTraced` across `Brand`, `Opaque`, `Secret`, `Refined`, `boundary`, `Shape.refined`, `Shape.enum`, discriminated unions, `Eff.do`/`Eff.par`/`Eff.bracket` resource cleanup, and Secret non-interference.

## Explicit `[P]` / `[T]` Trust Boundary (What Is NOT Proved in Lean)

- **Audit distinction**: In [audit_model.lean](scripts/audit_model.lean), the 16 `.olean` transitive-import checks are an architecture lint; **`Lean.collectAxioms`** is the soundness/axiom check (confirming zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms across all 125 Model + Verify declarations).
- **Non-laundering**: Empirically tested obligations (`TESTED [T]`) never launder into `[P]` (`verifiedProject_graded_no_launder`); any module depending on a `[T]` module (via runtime imports OR `import type` of refined types via `specDepNames`) inherits `[T]` via `Residual.Stratum.join`.
- **Host JS realm & loader integrity**: Assumes an intact JS realm (no prototype poisoning of built-in globals), that `"sound-ts"` resolves to this package's runtime, and that checked `*.sound.ts` files match the files executed by Node.js 26.
- **Outer caller discipline**: Unchecked outer JS/TS must enter verified modules through `[boundary]` exports (accepting structural `Shape`s + `Shape.refined` matching every refined data parameter—never `Brand`/`Opaque`—and, on `Eff` entrypoints, only capabilities/resources constructed via `Eff.capability(name, resShape, ...)` / `Eff.resource(name, handleShape, ...)`), and is trusted with `Secret.conceal` / `Secret.reveal` outside `*.sound.ts`.
- **Term & Value seams**: Fidelity of `snapshot.ts` + `Cst.lean` + `Extract.lean` + `Elaborate.lean` + V8 execution relative to `VerifiedProject.eval` / `Residual.denote`, and structural validation in [index.ts](packages/sound-ts/src/index.ts) (differential-tested in [differential.test.ts](tests/differential.test.ts) and host-hardening-tested in [entry-runtime.test.ts](tests/entry-runtime.test.ts)).

## Quick Start

```bash
# Build pure Lean verification model (`SoundTs.Model.Cert`), full kernel binary, and run 8-rule (16-closure) + 125-axiom audit
nix develop --command pnpm run test:formal

# Typecheck all 4 TS packages/examples and run kernel soundness, refinements/contracts, unions/enums, runtime hardening, order-flow, and differential tests
nix develop --command pnpm run test:ts

# Run everything (formal + TS)
nix develop --command pnpm run test

# Run the Direct-Exec order-flow example on Node 26
nix develop --command node examples/order-flow/demo.ts

# Check a directory of *.sound.ts modules via CLI
nix develop --command node packages/cli/src/cli.ts check examples/order-flow
```

## License

[MIT](LICENSE)
