# SoundTS v0.1

A minimal, verified TypeScript subset (`*.sound.ts`) built directly on top of [`residual-verification`](../residual-verification).

SoundTS v0.1 certifies multi-module Positive-Seal invariants with a Lean 4 kernel (`sound-ts-kernel`) and renders a deterministic manifest of any remaining unchecked `.seal` gates (`Γ`). A module using only `Brand.trySeal` contributes `local Γ = []`; when its entire transitive dependency graph uses only `Brand.trySeal`, `transitive Γ = []` and its linked export satisfies all tracked brand invariants unconditionally within the formalized model.

## Core Design Principles

1. **Stateless Boundary (`boundary(argShapes, fn)`)**: The V8 runtime ([runtime.ts](packages/sound-ts/src/runtime.ts)) carries zero `WeakSet` caches and zero global tag registries. Every exported `[boundary]` function validates, deep-clones, and deep-freezes all incoming arguments (re-checking nested brand predicates) and deep-clones + deep-freezes its return value. Top-level `const` bindings are restricted to immutable primitives (or brands over primitives), so verified modules contain zero mutable shared state; unchecked outer JS/TS—even with `as any` or direct `Brand.seal(...)` calls—cannot forge past a `[boundary]` or poison subsequent `[boundary]` calls.
2. **Invalid States Unrepresentable (`BaseTy` / `DataTy`)**: [Types.lean](SoundTs/Types.lean) separates non-optional `BaseTy` (`string`, `bigint`, `boolean`, canonically key-sorted `record`, `brand`) from `DataTy := (opt : Bool, base : BaseTy)` and top-level `FnSig`. Nested `undefined`, optional brand carriers, and functions inside brands/data are unrepresentable by type; each brand's carrier `BaseTy` is derived directly from its `Shape` descriptor at elaboration time.
3. **First-Order Data Core**: Values are pure, total, first-order `DataTy` values; functions are top-level named declarations (elaborated into `Residual.ModuleDAG` export records). No closures, no mutation, no `number` precision traps, no `null`, no `any`/`as`.
4. **Decidable Predicate Hygiene & Bidirectional Elaboration**: Upstream `AllGates.decidable` decides `NoIntroGates` directly on brand predicates; proof-carrying `CTerm` smart constructors and bidirectional `checkExpr` / `synthExpr` produce well-typed `Residual.Term`s with zero `partial def`, zero `sorry`, and zero custom axioms.
5. **Dual-Seam Differential Oracle**: Both seams between Lean and V8 are tested head-to-head in [differential.test.ts](packages/sound-ts/test/differential.test.ts):
   - **Term seam**: Lean `Residual.evalDAG` (`kind: "eval"`) vs Node.js v26.14.0 V8 execution.
   - **Value seam**: Lean `decodeDataVal` + `checkDataRel` (`kind: "validate"` / `"validateBoundary"`, proved equivalent to `Rel` by `checkDataRel_iff_rel`) vs V8 `trySeal` / `boundary`.

## Machine-Checked Theorems (`SoundTs/Cert.lean`)

| Theorem | Statement | Axioms |
| :--- | :--- | :--- |
| `projectPol_intro_owner` | Only a brand's declaring owner satisfies `canIntro`. | none |
| `verifiedProject_sound` | `p.residualObls root` is a sound `Residual.Cert` for `evalDAG` + `PosBoxRelFamily`. | `propext`, `Quot.sound` |
| `verifiedProject_zero_residual_unconditional` | When `p.residualObls root = []`, the linked export satisfies all tracked brand invariants unconditionally. | `propext`, `Quot.sound` |
| `verifiedProject_non_owner_zero_local_obls` | Any module owning no brands contributes `[]` to `localResidual`. | `propext`, `Quot.sound` |
| `VerifiedProject.decl_tracked` | Every compiled brand is owned by its declaring module and tracked by its exact predicate denotation (non-vacuity). | `propext`, `Classical.choice`, `Quot.sound` |
| `checkDataRel_iff_rel` | Executable `checkDataRel p.decls d v = true ↔ Rel ... (PosBoxRelFamily (trackedPreds ...)) d.toRTy v v`. | `propext`, `Quot.sound` |

## Explicit `[P]` Trust Boundary (What Is NOT Proved in Lean)

- **Host JS realm & loader integrity**: Assumes an intact JS realm (no prototype poisoning of built-in globals; hostile same-realm code requires SES `lockdown`), that `"sound-ts"` resolves to this package's runtime, and that the set of checked `*.sound.ts` files matches the files loaded at runtime.
- **Outer caller discipline**: Unchecked outer JS/TS must enter verified modules through `[boundary]` exports (plain `[internal]` `export function` exports assume sound `*.sound.ts` callers and skip runtime re-validation; because verified modules hold zero mutable top-level records, calling an `[internal]` export cannot corrupt subsequent `[boundary]` calls).
- **Term seam**: Fidelity of `parser.ts` + `Elaborate.lean` + V8 execution relative to `Residual.denote` (differential-tested via `eval`; V8 OOM / BigInt size limits excluded).
- **Value seam**: Fidelity of `runtime.ts` (`validateAndFreeze` / `cloneAndFreezeValue`) relative to Lean `decodeDataVal` + `checkDataRel` (differential-tested via `validate` and `validateBoundary`; host-only threats like Proxies, getters, symbols, cycles, and lone surrogates are tested directly on V8).
- **Wrap-gate path-insensitivity**: Residual `wrap` (`.seal`) obligations quantify universally over ambient environments (`∀[#0: ...]`) without recording enclosing branch conditions (`MultiOwnerGate.holds`). Prefer `Brand.trySeal` when `Γ = []` is desired.

## Quick Start

```bash
# Build verified Lean kernel & sound-ts-kernel binary
nix develop --command lake build

# Typecheck & run kernel soundness, stateless runtime boundary, and dual-seam differential tests
nix develop --command pnpm -C packages/sound-ts run typecheck
nix develop --command pnpm -C packages/sound-ts run test

# Check a directory of *.sound.ts modules via CLI
nix develop --command node packages/sound-ts/src/cli.ts check path/to/sound/modules
```
