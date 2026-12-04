# SoundTS v0.1

A minimal, Direct-Exec verified TypeScript subset (`*.sound.ts`) built directly on top of [`residual-verification`](../residual-verification).

`*.sound.ts` files are plain TypeScript modules that run directly on Node.js 26 without a build or transpile step (`erasableSyntaxOnly`), while a Lean 4 verification kernel (`sound-ts-kernel`) certifies:
1. **Positive Seals (`Sealed`)**: Multi-module invariant preservation with a deterministic manifest of any remaining unchecked `.seal` gates (`Γ`). When a module and its transitive dependencies use only `Brand.trySeal`, `transitive Γ = []` and its linked export satisfies all tracked brand invariants unconditionally within the formalized model.
2. **Reader-Free Negative Seals (`Secret`)**: Unconditional project-level non-interference (`verifiedProject_noninterference` / `verifiedProject_export_fn_noninterference`) within the formalized model for unowned secret tags (`ApiKey`, etc.) across all modules, regardless of DAG topology or `Γ`—even when Positive Seals coexist in the same return type. Inside `*.sound.ts`, secrets can be routed, stored in records, or checked for `undefined`, but cannot be inspected, compared, coerced, forged, or revealed; actual secret consumption (`Secret.reveal`) happens only in outer JS/TS effect code.

## Architecture & Repository Layout

```text
sound-ts/
├── SoundTs/
│   ├── Model/             # Pure verification model (imports ONLY Residual.* & SoundTs.Model.*; ZERO Json/IO/Frontend)
│   │   ├── Prim.lean      # TsBase / TsLit / TsOp / tsPrimSig
│   │   ├── Types.lean     # BaseTy / DataTy / FnSig / ExportSig & RTy erasure
│   │   ├── Project.lean   # BrandMeta, projectPol (ownership -> canIntro/canElim), CTerm, VerifiedProject
│   │   └── Cert.lean      # Positive-Seal Cert, checkDataRel_iff_rel, unconditional verifiedProject_noninterference
│   ├── Frontend/          # Untrusted JSON AST + 3-pass bidirectional elaborator -> VerifiedProject
│   │   ├── RawAst.lean
│   │   └── Elaborate.lean
│   └── Cli/               # Manifest renderer, Term/Value-seam differential oracles, CLI entrypoint
│       ├── Manifest.lean
│       ├── Oracle.lean
│       └── Main.lean
├── packages/
│   ├── sound-ts/          # Zero-dependency runtime (`Shape`, `Sealed`, `Secret`, `boundary`)
│   └── cli/               # Dev/CI checker (`@sound-ts/cli`: syntax-only `parser.ts` + Lean kernel bridge)
└── tests/                 # Kernel soundness, Model import-boundary, runtime hardening, and Dual-Seam differential tests
```

## Core Design Principles

1. **Direct-Exec Stateless Runtime ([index.ts](packages/sound-ts/src/index.ts))**: Zero runtime dependencies, zero `WeakSet` caches, zero global tag registries. Every `[boundary]` function validates, deep-clones, and deep-freezes all incoming arguments (re-checking nested brand predicates) and deep-clones + deep-freezes its return value. `Secret` is completely erased at runtime to its immutable primitive carrier (`string | bigint | boolean`) while presenting an opaque TypeScript phantom type (`SecretValue<Name, T>`, not assignable to `T`) with outer-only `conceal` / `reveal`.
2. **Unified Tag Polarity via Ownership (`projectPol`)**: `RTy.box` carries no polarity flag; polarity is purely `projectPol` in [Project.lean](SoundTs/Model/Project.lean):
   - **Owned tag** (`ownerOf tag = some owner`) ⇒ Positive Seal (`canIntro` owner-only, `canElim` everywhere).
   - **Unowned tag** (`ownerOf tag = none`) ⇒ Reader-Free Negative Seal (`canIntro = false`, `canElim = false` everywhere in `S`).
   Frontend elaboration enforces global uniqueness & disjointness of `Sealed` and `Secret` tags, so `VerifiedProject` needs zero separate `SecretMeta` table and `BaseTy` needs zero extra constructors.
3. **Invalid States Unrepresentable (`BaseTy` / `DataTy`)**: [Types.lean](SoundTs/Model/Types.lean) separates non-optional `BaseTy` from `DataTy := (opt : Bool, base : BaseTy)` and top-level `FnSig`. Nested `undefined`, optional brand carriers, non-primitive secret carriers, mutable top-level records, and functions inside data are unrepresentable or rejected.
4. **Decidable Predicate Hygiene & Bidirectional Elaboration**: Upstream `AllGates.decidable` decides `NoIntroGates` directly on brand predicates; proof-carrying `CTerm` smart constructors and bidirectional elaboration produce well-typed `Residual.Term`s with zero `partial def`, zero `sorry`, and zero custom axioms.
5. **Dual-Seam Differential Oracle ([differential.test.ts](tests/differential.test.ts))**: Imports the exact checked `*.sound.ts` files directly in Node.js v26 V8 (zero string rewriting) and tests:
   - **Term seam**: Lean `Residual.evalDAG` (`kind: "eval"`) vs Node.js v26 V8 execution, including empirical Positive+Negative non-interference (`k1 ≠ k2`).
   - **Value seam**: Lean `decodeDataVal` + `checkDataRel` (`kind: "validate"` / `"validateBoundary"`, proved equivalent to `Rel` by `checkDataRel_iff_rel`) vs V8 `trySeal` / `boundary`.

## Machine-Checked Theorems (`SoundTs/Model/{Project,Cert}.lean`)

| Theorem | Statement | Axioms |
| :--- | :--- | :--- |
| `projectPol_intro_owner` | Only a brand's declaring owner satisfies `canIntro`. | none |
| `projectPol_elim_unowned` | Every unowned (`Secret`) tag satisfies `canElim = false` in every module. | none |
| `verifiedProject_sound` | `p.residualObls root` is a sound `Residual.Cert` for `evalDAG` + `PosBoxRelFamily`. | `propext`, `Quot.sound` |
| `verifiedProject_zero_residual_unconditional` | When `p.residualObls root = []`, the linked export satisfies all tracked brand invariants unconditionally. | `propext`, `Quot.sound` |
| `verifiedProject_non_owner_zero_local_obls` | Any module owning no brands contributes `[]` to `localResidual`. | `propext`, `Quot.sound` |
| `VerifiedProject.decl_tracked` | Every compiled brand is owned by its declaring module and tracked by its exact predicate denotation (non-vacuity). | `propext`, `Classical.choice`, `Quot.sound` |
| `checkDataRel_iff_rel` | Executable `checkDataRel p.decls d v = true ↔ Rel ... (PosBoxRelFamily (trackedPreds ...)) d.toRTy v v`. | `propext`, `Quot.sound` |
| `verifiedProject_noninterference` | Unconditional project-level non-interference: every module's `evalDAG` result preserves `NegBoxRelSet p.isSecretTag` regardless of DAG topology or `Γ`. | `propext`, `Quot.sound` |
| `verifiedProject_export_fn_noninterference` | Every exported function of any arity `0..N` (projected directly from `evalDAG`) preserves `NegBoxRelSet p.isSecretTag` on its outputs, and maps secret-agreeing argument tuples to strictly equal outputs (`out₁ = out₂`) whenever its return type has no unowned (`Secret`) tags (Positive Seals allowed). | `propext`, `Quot.sound` |

## Explicit `[P]` Trust Boundary (What Is NOT Proved in Lean)

- **Host JS realm & loader integrity**: Assumes an intact JS realm (no prototype poisoning of built-in globals; hostile same-realm code requires SES `lockdown`), that `"sound-ts"` resolves to this package's runtime, and that the set of checked `*.sound.ts` files matches the files loaded at runtime. (Workspace symlinks run `.ts` directly on Node 26; publishing `sound-ts` / `@sound-ts/cli` to npm will require emitting `.js` + `.d.ts` because Node disables type stripping inside `node_modules/`.)
- **Outer caller discipline**: Unchecked outer JS/TS must enter verified modules through `[boundary]` exports (`[internal]` exports assume sound `*.sound.ts` callers and skip runtime re-validation) and is trusted with `Secret.conceal` / `Secret.reveal` outside `*.sound.ts`.
- **Term seam**: Fidelity of `parser.ts` + `Elaborate.lean` + V8 execution relative to `Residual.denote` (differential-tested via `eval`; V8 OOM, BigInt size limits, and physical timing/memory side channels are excluded).
- **Value seam**: Fidelity of `packages/sound-ts/src/index.ts` (`validateAndFreeze` / `cloneAndFreezeValue`) relative to Lean `decodeDataVal` + `checkDataRel` (differential-tested via `validate` and `validateBoundary`; host-only threats like Proxies, getters, symbols, cycles, and lone surrogates are tested directly on V8).
- **Wrap-gate path-insensitivity**: Residual `wrap` (`.seal`) obligations quantify universally over ambient environments (`∀[#0: ...]`) without recording enclosing branch conditions (`MultiOwnerGate.holds`). Prefer `Brand.trySeal` when `Γ = []` is desired.

## Quick Start

```bash
# Build pure Lean verification model (`SoundTs.Model.Cert`) and full kernel binary
nix develop --command pnpm run test:formal

# Typecheck all packages and run kernel soundness, runtime hardening, and dual-seam differential tests
nix develop --command pnpm run test:ts

# Run everything (formal + TS)
nix develop --command pnpm run test

# Check a directory of *.sound.ts modules via CLI
nix develop --command node packages/cli/src/cli.ts check path/to/sound/modules
```
