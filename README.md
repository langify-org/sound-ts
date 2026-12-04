# SoundTS

A minimal, Direct-Exec verified TypeScript subset (`*.sound.ts`) built directly on top of [`residual-verification`](https://github.com/langify-org/residual-verification).

`*.sound.ts` files are plain TypeScript modules that run directly on Node.js 26 without a build or transpile step (`erasableSyntaxOnly`), while a Lean 4 verification kernel (`sound-ts-kernel`) enforces:
1. An orthogonal **2-bit abstract-type policy (`canIntro`, `canElim`)** directly over `Residual.BoundaryPolicy` (`[P]`).
2. **Assume–Guarantee behavioral contracts (`contract({ requires?, ensures? }, fn)`)** with path-conditioned `ModObl`s, machine-checked `ModContractInfo.SoundFor` proofs, trusted exact `[P]` discharge (`Verify.Discharge`), theorem-backed witness refutation (`Verify.Witness`), deterministic Concrete + Abstract PBT (`Cli.Pbt`), and graded `[P]`/`[T]` trust-stratum propagation (`Residual.Stratum.join`, never laundering `[T]` into `[P]`).

| Construct | `(canIntro, canElim)` / Stratum | Semantics |
| :--- | :--- | :--- |
| **`Brand(tag, shape)`** | `(owner, all)` `[P]` | Owner wraps via `X.wrap(v)`; every module transparently reads the carrier; non-owners introduce zero wrap gates (`verifiedProject_non_owner_zero_wrap_gates`). |
| **`Opaque(tag, shape)`** | `(owner, owner)` `[P]` | Bi-sealed ADT: ONLY owner may `X.wrap(v)` and `X.unwrap(v)`. Even inside the owner, reading the carrier requires explicit `.unwrap(v)` (matching TS phantom types). Enjoys non-interference on any non-owner DAG cone (`verifiedProject_opaque_noninterference_non_owner`) and bi-sealed ADT representation independence on every non-owner module (`verifiedProject_opaque_non_owner_rep_independence`). |
| **`Secret(tag, shape)`** | `(none, none)` `[P]` | Unowned reader-free negative seal: neither introducible nor eliminable inside `*.sound.ts`; `conceal`/`reveal` exist only in outer JS/TS. Unconditional project-level and per-export non-interference across all modules (`verifiedProject_noninterference`, `verifiedProject_export_fn_noninterference`), even when `Brand` and `Opaque` coexist. |
| **`contract(spec, fn)`** | Erasure-invisible `[P]` / `[T]` / `[E]` | Zero-cost runtime identity (`contract(spec, fn) === fn`). Emits `ensures` and unified `callRequires` obligations checked first by `Verify.Discharge` (exact syntactic & exhaustive finite-domain `PROVED [P]` / `REFUTED [P]` / `VACUOUS [E]`), then Concrete PBT + `Verify.Witness` (`REFUTED [P]` / `VACUOUS [E]`), and Abstract Assume–Guarantee callee mutation (`ABSTRACT_FAIL` catching undocumented impl dependencies, else `TESTED [T]`). |
| **`Shape.union(disc, variants)` & Discriminated Unions** | Tight `RTy.sum` erasure `[P]` | Non-recursive tagged unions (`Result<T, E>`, finite state machines like `draft \| paid \| shipped`, `Opaque` bi-sealed ADTs, `Secret`-bearing variants). Erases tightly to right-nested `RTy.sum` with zero dead `.unit` tail so finite state machines are automatically `PROVED [P]` via upstream `RTy.enumFinite?`, supports arbitrary-order narrowing (`if`/`else if`/`else`, `?:`, `&&`/`||`) + widening, and deep-freezes validated variants at `boundary(...)`. |

## Architecture & Repository Layout

```text
sound-ts/
├── SoundTs/
│   ├── Model/             # Layer 1: Pure verification core (Init + Residual + SoundTs.Model only)
│   │   ├── Prim.lean      # TsBase / TsLit / TsOp / tsPrimSig
│   │   ├── Types.lean     # BaseTy (incl. discriminated union & tight variantsToRTy) / DataTy / FnSig, BrandMode, 2-bit projectPol (isolated from Contract)
│   │   ├── Contract.lean  # ExportContract, ModObl (ensures-only), unified CallObl (callRequires), ModContractInfo, SoundFor, ensuresLinked
│   │   ├── Project.lean   # ModSurfaceMeta, CheckedMod (carrying hContracts : contracts.SoundFor body), VerifiedProject
│   │   └── Cert.lean      # Computable VerifiedProject.eval/evalDepEnv, 2-bit NI/ADT theorems, linked & graded contract certificates
│   ├── Verify/            # Layer 2: Trusted exact discharger & theorem-backed witness verifier (Init + Residual + Model + Verify only)
│   │   ├── Discharge.lean # Exact [P] finite-domain & syntactic discharger (`dischargeTool`, `dischargeEnsures`, `dischargeCall`)
│   │   └── Witness.lean   # checkFixedWitness, checkProjectWitness, checkScopedWitness, checkCallWitness, projectWitnessTool
│   ├── Ts/                # SoundTS-agnostic TypeScript CST SDK (Lean.Data.Json only)
│   │   └── Cst.lean       # TsProjectSnapshot decoder + pure Lean verifyLeavesSpellSource
│   ├── Frontend/          # Pure, total CST -> Ir -> VerifiedProject pipeline (zero partial def / Verify / IO)
│   │   ├── Ir.lean        # Init-only pure syntax IR (zero Json/Ts/Model/Residual)
│   │   ├── Extract.lean   # Exhaustive CST -> Ir extractor (SoundTs.Ts.Cst + Ir only)
│   │   └── Elaborate.lean # 2-pass bidirectional Ir -> VerifiedProject elaborator with PathFrame obligations & SoundFor proofs
│   └── Cli/               # Layer 3: Untrusted proposer, manifest renderer, Term-seam oracle, JSON kernel entrypoint
│       ├── Pbt.lean       # SplitMix64 PRNG, boundary scraper, Concrete + Abstract PBT, DAG Stratum.join grading
│       ├── Manifest.lean  # Deterministic IR & contract verdict manifest renderer
│       ├── Oracle.lean    # Term-seam & Non-Interference differential oracle
│       └── Main.lean      # sound-ts-kernel CLI binary
├── scripts/
│   └── audit_model.lean   # Machine-checked .olean layer-boundary (8 rule groups / 11 closures), computability (15/15), and axiom (73/73) audit
├── packages/
│   ├── sound-ts/          # Zero-dependency runtime (`Shape` incl. `Shape.union`, `Brand`, `Opaque`, `Secret`, `boundary`, `contract`)
│   └── cli/               # `@sound-ts/cli`: SoundTS-agnostic CST snapshotter (`snapshot.ts`) + CLI kernel bridge (`cli.ts`)
└── tests/                 # Kernel soundness/CST integrity, contracts, discriminated unions, runtime hardening, and V8 differential oracle tests
```

## Core Design Principles

1. **Direct-Exec Stateless Runtime ([index.ts](packages/sound-ts/src/index.ts))**: Zero runtime dependencies, zero global tag registries, zero predicate execution. `Brand.wrap`, `Opaque.wrap`, `Opaque.unwrap`, `Secret`, and `contract` (`contract(spec, fn) === fn`) have zero runtime cost while presenting nominal/opaque phantom types and `NoInfer`-inferred contract signatures to TypeScript. `boundary(argShapes, fn)` validates, deep-clones, and deep-freezes all incoming structural arguments (`str`, `big`, `bool`, `opt`, `record`, `union`, `secret`) and deep-clones + deep-freezes its return value.
2. **Agnostic TS CST Snapshotter + Lean Leaf Spell-Check**: [snapshot.ts](packages/cli/src/snapshot.ts) uses only `ts.createSourceFile` (no `ts.Program`, no `ts.TypeChecker`, zero SoundTS logic) to emit a canonical CST alongside exact raw source text. In Lean, [Cst.lean](SoundTs/Ts/Cst.lean) (`verifyLeavesSpellSource`) checks that CST leaves spell the raw source modulo whitespace/comments, and [Extract.lean](SoundTs/Frontend/Extract.lean) exhaustively matches every CST child list into [Ir.lean](SoundTs/Frontend/Ir.lean).
3. **Unified 2-Bit Policy (`projectPol`) & Erasure-Invisible Contracts**: `RTy.box` carries no polarity flag; `Types.lean` does not import `Contract.lean` (enforced by Audit Rule 1b), keeping contracts 100% orthogonal to 2-bit abstract types. `Elaborate.lean` proves `ModContractInfo.SoundFor body` structurally for every module without `sorry`.
4. **Exhaustive Finite-Domain `[P]` Discharge + Concrete/Abstract PBT**: [Pbt.lean](SoundTs/Cli/Pbt.lean) runs trusted `Verify.Discharge.{dischargeEnsures, dischargeCall}` first (exhaustively discharging finite domains like booleans and finite state-machine unions at `PROVED [P]`, or refuting at `[P]` / flagging vacuous `[E]`), then deterministic Concrete PBT backed by `Verify.Witness.{checkProjectWitness, checkCallWitness}` (`REFUTED [P]` or `VACUOUS [E]` when `< 16` distinct valid samples reach the path), then `[P]`-parametric Abstract Mode mutating upstream contracted callees within their `ensures` (`ABSTRACT_FAIL` catching undocumented impl dependencies, else `TESTED [T]`), propagating module grades via `Residual.Stratum.join`.
5. **Machine-Checked Layer Boundaries & Axiom Audit ([audit_model.lean](scripts/audit_model.lean))**: Run automatically by `pnpm run test:formal`, inspecting `.olean` transitive closures (`trustLevel := 0`) across 8 one-way layer rule groups (11 closures), 15/15 computability checks, and `Lean.collectAxioms` across all 73 core Model + Verify declarations.
6. **Term-Seam & Non-Interference Differential Oracle ([differential.test.ts](tests/differential.test.ts))**: Verifies Node 26 `module.stripTypeScriptTypes(..., { mode: "strip" })`, imports the exact checked `*.sound.ts` files directly in V8, and cross-checks computable Lean `VerifiedProject.eval` against V8 across `Brand`, `Opaque`, `Secret`, `boundary`, `contract`, discriminated unions (`Result`, `OrderState`, `AuthCtx`), and non-interference.

## Explicit `[P]` / `[T]` Trust Boundary (What Is NOT Proved in Lean)

- **Audit distinction**: In [audit_model.lean](scripts/audit_model.lean), the 11 `.olean` transitive-import checks are an architecture lint; **`Lean.collectAxioms`** is the soundness/axiom check (confirming zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms across all 73 Model + Verify declarations).
- **Non-laundering**: Empirically tested obligations (`TESTED [T]`) never launder into `[P]` (`verifiedProject_graded_no_launder`); any module depending on a `[T]` module inherits `[T]` via `Residual.Stratum.join`.
- **Host JS realm & loader integrity**: Assumes an intact JS realm (no prototype poisoning of built-in globals), that `"sound-ts"` resolves to this package's runtime, and that checked `*.sound.ts` files match the files executed by Node.js 26.
- **Outer caller discipline**: Unchecked outer JS/TS must enter verified modules through `[boundary]` exports (accepting structural `Shape`s only—never `Brand`/`Opaque`) and is trusted with `Secret.conceal` / `Secret.reveal` outside `*.sound.ts`.
- **Term & Value seams**: Fidelity of `snapshot.ts` + `Cst.lean` + `Extract.lean` + `Elaborate.lean` + V8 execution relative to `VerifiedProject.eval` / `Residual.denote`, and structural validation in [index.ts](packages/sound-ts/src/index.ts) (differential-tested in [differential.test.ts](tests/differential.test.ts) and host-hardening-tested in [entry-runtime.test.ts](tests/entry-runtime.test.ts)).

## Quick Start

```bash
# Build pure Lean verification model (`SoundTs.Model.Cert`), full kernel binary, and run 8-rule (11-closure) + 73-axiom audit
nix develop --command pnpm run test:formal

# Typecheck all 3 TS packages and run kernel soundness, contracts, unions, runtime hardening, and differential tests
nix develop --command pnpm run test:ts

# Run everything (formal + TS)
nix develop --command pnpm run test

# Check a directory of *.sound.ts modules via CLI
nix develop --command node packages/cli/src/cli.ts check path/to/sound/modules
```

## License

[MIT](LICENSE)
