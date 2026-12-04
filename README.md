# SoundTS

A minimal, Direct-Exec verified TypeScript subset (`*.sound.ts`) built directly on top of [`residual-verification`](../residual-verification).

`*.sound.ts` files are plain TypeScript modules that run directly on Node.js 26 without a build or transpile step (`erasableSyntaxOnly`), while a Lean 4 verification kernel (`sound-ts-kernel`) enforces an orthogonal **2-bit abstract-type policy (`canIntro`, `canElim`)** directly over `Residual.BoundaryPolicy`:

| Construct | `(canIntro, canElim)` | Semantics |
| :--- | :--- | :--- |
| **`Brand(tag, shape)`** | `(owner, all)` | Owner wraps via `X.wrap(v)`; every module transparently reads the carrier; non-owners introduce zero wrap gates (`verifiedProject_non_owner_zero_wrap_gates`). |
| **`Opaque(tag, shape)`** | `(owner, owner)` | Bi-sealed ADT: ONLY owner may `X.wrap(v)` and `X.unwrap(v)`. Even inside the owner, reading the carrier requires explicit `.unwrap(v)` (matching TS phantom types). Enjoys non-interference on any non-owner DAG cone (`verifiedProject_opaque_noninterference_non_owner`) and bi-sealed ADT representation independence on every non-owner module (`verifiedProject_opaque_non_owner_rep_independence`). |
| **`Secret(tag, shape)`** | `(none, none)` | Unowned reader-free negative seal: neither introducible nor eliminable inside `*.sound.ts`; `conceal`/`reveal` exist only in outer JS/TS. Unconditional project-level and per-export non-interference across all modules (`verifiedProject_noninterference`, `verifiedProject_export_fn_noninterference`), even when `Brand` and `Opaque` coexist. |

## Architecture & Repository Layout

```text
sound-ts/
├── SoundTs/
│   ├── Model/             # Pure verification core (Init + Residual + SoundTs.Model only)
│   │   ├── Prim.lean      # TsBase / TsLit / TsOp / tsPrimSig
│   │   ├── Types.lean     # BaseTy / DataTy / FnSig / ExportSig, BrandMode, BrandMeta, 2-bit projectPol
│   │   ├── Project.lean   # ModSurfaceMeta, CheckedMod, VerifiedProject, VerifiedProject.assemble
│   │   └── Cert.lean      # Computable VerifiedProject.eval, non-owner zero wrap gates, Secret & Opaque non-interference & ADT rep-independence
│   ├── Ts/                # 100% SoundTS-agnostic TypeScript CST SDK (Lean.Data.Json only)
│   │   └── Cst.lean       # TsProjectSnapshot decoder + pure Lean verifyLeavesSpellSource
│   ├── Frontend/          # Pure, total CST -> Ir -> VerifiedProject pipeline (zero partial def / IO)
│   │   ├── Ir.lean        # Init-only pure syntax IR (zero Json/Ts/Model/Residual)
│   │   ├── Extract.lean   # Exhaustive CST -> Ir extractor (SoundTs.Ts.Cst + Ir only)
│   │   └── Elaborate.lean # 2-pass bidirectional Ir -> VerifiedProject elaborator (Model.Project + Ir only)
│   └── Cli/               # Manifest renderer, Term-seam oracle, JSON kernel entrypoint
│       ├── Manifest.lean
│       ├── Oracle.lean
│       └── Main.lean
├── scripts/
│   └── audit_model.lean   # Machine-checked .olean layer-boundary, computability, and axiom audit
├── packages/
│   ├── sound-ts/          # Zero-dependency runtime (`Shape`, `Brand`, `Opaque`, `Secret`, `boundary`)
│   └── cli/               # `@sound-ts/cli`: SoundTS-agnostic CST snapshotter (`snapshot.ts`) + CLI kernel bridge (`cli.ts`)
└── tests/                 # Kernel soundness/CST integrity, runtime hardening, and Term-seam/NI differential tests
```

## Core Design Principles

1. **Direct-Exec Stateless Runtime ([index.ts](packages/sound-ts/src/index.ts))**: Zero runtime dependencies, zero global tag registries, zero predicate execution. `Brand.wrap`, `Opaque.wrap`, `Opaque.unwrap`, and `Secret` are completely erased at runtime while presenting nominal/opaque phantom types to TypeScript (`BrandValue`, `OpaqueValue`, `SecretValue`). `boundary(argShapes, fn)` validates, deep-clones, and deep-freezes all incoming structural arguments (`str`, `big`, `bool`, `opt`, `record`, `secret`) and deep-clones + deep-freezes its return value.
2. **Agnostic TS CST Snapshotter + Lean Leaf Spell-Check**: [snapshot.ts](packages/cli/src/snapshot.ts) uses only `ts.createSourceFile` (no `ts.Program`, no `ts.TypeChecker`, zero SoundTS logic) to emit a canonical CST alongside exact raw source text. In Lean, [Cst.lean](SoundTs/Ts/Cst.lean) (`verifyLeavesSpellSource`) checks that CST leaves spell the raw source modulo whitespace/comments, and [Extract.lean](SoundTs/Frontend/Extract.lean) exhaustively matches every CST child list into [Ir.lean](SoundTs/Frontend/Ir.lean).
3. **Unified 2-Bit Policy (`projectPol`)**: `RTy.box` carries no polarity flag; all three constructs (`Brand`, `Opaque`, `Secret`) compile to `projectPol` in [Types.lean](SoundTs/Model/Types.lean). Global uniqueness and disjointness across `Brand`, `Opaque`, and `Secret` tags is enforced during elaboration.
4. **Machine-Checked Layer Boundaries & Axiom Audit ([audit_model.lean](scripts/audit_model.lean))**: Run automatically by `pnpm run test:formal`, inspecting `.olean` transitive closures (`trustLevel := 0`) across 6 one-way layer rules plus `!Lean.isNoncomputable SoundTs.VerifiedProject.eval` and `Lean.collectAxioms` across all 14 core Model declarations.
5. **Term-Seam & Non-Interference Differential Oracle ([differential.test.ts](tests/differential.test.ts))**: Verifies Node 26 `module.stripTypeScriptTypes(..., { mode: "strip" })`, imports the exact checked `*.sound.ts` files directly in V8, and cross-checks computable Lean `VerifiedProject.eval` against V8 across `Brand`, `Opaque`, `Secret`, `boundary`, and non-interference.

## Machine-Checked Theorems (`SoundTs/Model/{Types,Cert}.lean`)

| Declaration | Statement | Axioms |
| :--- | :--- | :--- |
| `projectPol_intro_owner` | Only a brand's declaring owner satisfies `canIntro`. | none |
| `projectPol_elim_opaque_owner` | Only an `Opaque` brand's declaring owner satisfies `canElim`. | none |
| `projectPol_elim_unowned` | Every unowned (`Secret`) tag satisfies `canElim = false` in every module. | none |
| `VerifiedProject.eval` | Computable total DAG evaluator via `Residual.evalDAG_of_dagSig` (`isNoncomputable = false`). | `propext`, `Quot.sound` |
| `VerifiedProject.evalDAG_eq_eval` | `Residual.evalDAG` returns `some (p.eval root)`. | `propext`, `Quot.sound` |
| `VerifiedProject.findBrandMeta_of_mem` | Every declared brand resolves uniquely to itself via `findBrandMeta`. | `propext`, `Classical.choice`, `Quot.sound` |
| `verifiedProject_non_owner_zero_wrap_gates` | Any module owning no brands emits `[]` local wrap gates. | `propext` |
| `verifiedProject_noninterference` | Unconditional project-level non-interference: every module's `p.eval root` preserves `NegBoxRelSet p.isSecretTag`. | `propext`, `Quot.sound` |
| `verifiedProject_rel_eq_of_no_secret` | On any secret-free first-order type (`Brand`/`Opaque` allowed), `NegBoxRelSet p.isSecretTag` collapses to `v₁ = v₂`. | `propext` |
| `verifiedProject_export_fn_rel` | Generic `Rbox`-parametric export projection & multi-argument application lemma (`paramsTupleRTy`). | `propext`, `Quot.sound` |
| `verifiedProject_export_fn_noninterference` | Every exported function preserves `NegBoxRelSet p.isSecretTag`, and yields `out₁ = out₂` when secret-free. | `propext`, `Quot.sound` |
| `verifiedProject_opaque_noninterference_non_owner` | For any `Opaque` brand `b`, any DAG cone excluding `b.owner` satisfies `Rel ... (NegBoxRel b.tag)`. | `propext`, `Classical.choice`, `Quot.sound` |
| `verifiedProject_opaque_export_fn_noninterference` | Per-export non-interference for an `Opaque` brand `b` in any non-owner DAG cone. | `propext`, `Classical.choice`, `Quot.sound` |
| `verifiedProject_opaque_non_owner_rep_independence` | Every non-owner module respects `ADTBoxRel b.tag R_ADT` for arbitrary `R_ADT` (even when importing `b.owner`). | `propext`, `Classical.choice`, `Quot.sound` |

## Explicit `[P]` Trust Boundary (What Is NOT Proved in Lean)

- **Audit distinction**: In [audit_model.lean](scripts/audit_model.lean), the 6 `.olean` transitive-import checks are an architecture lint; **`Lean.collectAxioms`** is the soundness/axiom check (confirming zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms).
- **Host JS realm & loader integrity**: Assumes an intact JS realm (no prototype poisoning of built-in globals), that `"sound-ts"` resolves to this package's runtime, and that checked `*.sound.ts` files match the files executed by Node.js 26.
- **Outer caller discipline**: Unchecked outer JS/TS must enter verified modules through `[boundary]` exports (accepting structural `Shape`s only—never `Brand`/`Opaque`) and is trusted with `Secret.conceal` / `Secret.reveal` outside `*.sound.ts`.
- **Term & Value seams**: Fidelity of `snapshot.ts` + `Cst.lean` + `Extract.lean` + `Elaborate.lean` + V8 execution relative to `VerifiedProject.eval` / `Residual.denote`, and structural validation in [index.ts](packages/sound-ts/src/index.ts) (differential-tested in [differential.test.ts](tests/differential.test.ts) and host-hardening-tested in [entry-runtime.test.ts](tests/entry-runtime.test.ts)).

## Quick Start

```bash
# Build pure Lean verification model (`SoundTs.Model.Cert`), full kernel binary, and run 6-rule + axiom audit
nix develop --command pnpm run test:formal

# Typecheck all packages and run kernel soundness, runtime hardening, and differential tests
nix develop --command pnpm run test:ts

# Run everything (formal + TS)
nix develop --command pnpm run test

# Check a directory of *.sound.ts modules via CLI
nix develop --command node packages/cli/src/cli.ts check path/to/sound/modules
```
