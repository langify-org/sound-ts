# SoundTS v0.1

A minimal, Direct-Exec verified TypeScript subset (`*.sound.ts`) built directly on top of [`residual-verification`](../residual-verification).

`*.sound.ts` files are plain TypeScript modules that run directly on Node.js 26 without a build or transpile step (`erasableSyntaxOnly`), while a Lean 4 verification kernel (`sound-ts-kernel`) certifies:
1. **Positive Seals (`Sealed`)**: Multi-module invariant preservation with a deterministic manifest of any remaining unchecked `.seal` gates (`Γ`). When a module and its transitive dependencies use only `Brand.trySeal`, `transitive Γ = []` and its linked export (`VerifiedProject.eval`) satisfies all tracked brand invariants unconditionally within the formalized model (`verifiedProject_sound`, `verifiedProject_export_fn_sound`).
2. **Reader-Free Negative Seals (`Secret`)**: Unconditional project-level non-interference (`verifiedProject_noninterference`, `verifiedProject_export_fn_noninterference`) within the formalized model for unowned secret tags (`ApiKey`, etc.) across all modules, regardless of DAG topology or `Γ`—even when Positive Seals coexist in the same return type. Inside `*.sound.ts`, secrets can be routed, stored in records, or checked for `undefined`, but cannot be inspected, compared, coerced, forged, or revealed; actual secret consumption (`Secret.reveal`) happens only in outer JS/TS effect code.

## Architecture & Repository Layout

```text
sound-ts/
├── SoundTs/
│   ├── Model/             # Pure verification core (Init + Residual + SoundTs.Model only)
│   │   ├── Prim.lean      # TsBase / TsLit / TsOp / tsPrimSig
│   │   ├── Types.lean     # BaseTy / DataTy / FnSig / ExportSig, ret-terminated paramsToRTy, paramsTupleRTy
│   │   ├── Project.lean   # BrandMeta, projectPol (ownership -> canIntro/canElim), CTerm, VerifiedProject
│   │   └── Cert.lean      # Computable VerifiedProject.eval, Positive-Seal Cert, checkDataRel_iff_rel, non-interference
│   ├── Ts/                # 100% SoundTS-agnostic TypeScript CST SDK (Lean.Data.Json only)
│   │   └── Cst.lean       # TsProjectSnapshot decoder + pure Lean verifyLeavesSpellSource
│   ├── Frontend/          # Pure, total CST -> SafeIr -> VerifiedProject pipeline (zero partial def / IO)
│   │   ├── SafeIr.lean    # Init-only pure syntax IR (zero Json/Ts/Model/Residual)
│   │   ├── Extract.lean   # Exhaustive CST -> SafeIr extractor (SoundTs.Ts.Cst + SafeIr only)
│   │   └── Elaborate.lean # 3-pass bidirectional SafeIr -> VerifiedProject elaborator (Model.Project + SafeIr only)
│   └── Cli/               # Manifest renderer, Term/Value-seam oracles, JSON kernel entrypoint
│       ├── Manifest.lean
│       ├── Oracle.lean
│       └── Main.lean
├── scripts/
│   └── audit_model.lean   # Machine-checked .olean layer-boundary, computability, and axiom audit
├── packages/
│   ├── sound-ts/          # Zero-dependency runtime (`Shape`, `Sealed`, `Secret`, `boundary`)
│   └── cli/               # `@sound-ts/cli`: SoundTS-agnostic CST snapshotter (`snapshot.ts`) + CLI kernel bridge (`cli.ts`)
└── tests/                 # Kernel soundness/CST integrity, runtime hardening, and Dual-Seam differential tests
```

## Core Design Principles

1. **Direct-Exec Stateless Runtime ([index.ts](packages/sound-ts/src/index.ts))**: Zero runtime dependencies, zero `WeakSet` caches, zero global tag registries. Every `[boundary]` function validates, deep-clones, and deep-freezes all incoming arguments (re-checking nested brand predicates) and deep-clones + deep-freezes its return value. `Secret` is erased at runtime to its immutable primitive carrier (`string | bigint | boolean`) while presenting an opaque TypeScript phantom type (`SecretValue<Name, T>`, not assignable to `T`) with outer-only `conceal` / `reveal`.
2. **Agnostic TS CST Snapshotter + Lean Leaf Spell-Check**: [snapshot.ts](packages/cli/src/snapshot.ts) uses only `ts.createSourceFile` (no `ts.Program`, no `ts.TypeChecker`, zero SoundTS logic) to emit a canonical CST alongside the exact raw source text. In Lean, [Cst.lean](SoundTs/Ts/Cst.lean) (`verifyLeavesSpellSource`) checks that the CST leaves spell the raw source modulo whitespace/comments, and [Extract.lean](SoundTs/Frontend/Extract.lean) exhaustively matches every CST child list into [SafeIr.lean](SoundTs/Frontend/SafeIr.lean)—closing TypeScript/Node 26 erasure hazards (`this` params, `declare const`, `await using`, `import {}`, `with { ... }`, `import { type X }`, lone surrogates) inside Lean itself.
3. **Unified Tag Polarity via Ownership (`projectPol`)**: `RTy.box` carries no polarity flag; polarity is purely `projectPol` in [Project.lean](SoundTs/Model/Project.lean):
   - **Owned tag** (`ownerOf tag = some owner`) ⇒ Positive Seal (`canIntro` owner-only, `canElim` everywhere).
   - **Unowned tag** (`ownerOf tag = none`) ⇒ Reader-Free Negative Seal (`canIntro = false`, `canElim = false` everywhere in `S`).
   Frontend elaboration enforces global uniqueness & disjointness of `Sealed` and `Secret` tags, so `VerifiedProject` needs zero separate `SecretMeta` table and `BaseTy` needs zero extra constructors.
4. **Machine-Checked Layer Boundaries & Axiom Audit ([audit_model.lean](scripts/audit_model.lean))**: Run automatically by `pnpm run test:formal`, inspecting `.olean` transitive closures (`trustLevel := 0`) across 6 one-way layer rules:
   1. `SoundTs.Model.Cert` ⊆ `Init.* ∪ Residual.* ∪ SoundTs.Model.*`
   2. `SoundTs.Ts.Cst` excludes `Residual.*`, `SoundTs.Model.*`, `SoundTs.Frontend.*`, `SoundTs.Cli.*`
   3. `SoundTs.Frontend.SafeIr` ⊆ `Init.* ∪ {SoundTs.Frontend.SafeIr}`
   4. `SoundTs.Frontend.Extract` excludes `Residual.*`, `SoundTs.Model.*`, `SoundTs.Frontend.Elaborate`, `SoundTs.Cli.*`
   5. `SoundTs.Frontend.Elaborate` excludes `Lean.*`, `Std.*`, `SoundTs.Ts.*`, `SoundTs.Frontend.Extract`, `SoundTs.Cli.*`
   6. `SoundTs.Cli.{Manifest,Oracle}` exclude `SoundTs.Frontend.*` and `SoundTs.Ts.*`
   Plus `!Lean.isNoncomputable SoundTs.VerifiedProject.eval` and `Lean.collectAxioms` across all 13 core Model declarations.
5. **Dual-Seam Differential Oracle ([differential.test.ts](tests/differential.test.ts))**: Verifies Node 26 `module.stripTypeScriptTypes(..., { mode: "strip" })`, imports the exact checked `*.sound.ts` files directly in V8 (zero string rewriting), and tests:
   - **Term seam**: Computable Lean `VerifiedProject.eval` (`kind: "eval"`) vs Node.js v26 V8 execution, including empirical Positive+Negative non-interference (`k1 ≠ k2`).
   - **Value seam**: Lean `decodeDataVal` + `checkDataRel` (`kind: "validate"` / `"validateBoundary"`, proved equivalent to `Rel` by `checkDataRel_iff_rel`) vs V8 `trySeal` / `boundary`.

## Machine-Checked Theorems (`SoundTs/Model/{Project,Cert}.lean`)

| Declaration | Statement | Axioms |
| :--- | :--- | :--- |
| `projectPol_intro_owner` | Only a brand's declaring owner satisfies `canIntro`. | none |
| `projectPol_elim_unowned` | Every unowned (`Secret`) tag satisfies `canElim = false` in every module. | none |
| `VerifiedProject.eval` | Computable total DAG evaluator via `Residual.evalDAG_of_dagSig` (`isNoncomputable = false`). | `propext`, `Quot.sound` |
| `VerifiedProject.evalDAG_eq_eval` | `Residual.evalDAG` returns `some (p.eval root)`. | `propext`, `Quot.sound` |
| `verifiedProject_sound` | `p.residualObls root` is a sound `Residual.Cert` for `p.eval root` + `PosBoxRelFamily`. | `propext`, `Quot.sound` |
| `verifiedProject_zero_residual_unconditional` | When `p.residualObls root = []`, `p.eval root` satisfies all tracked brand invariants unconditionally. | `propext`, `Quot.sound` |
| `verifiedProject_non_owner_zero_local_obls` | Any module owning no brands contributes `[]` to `localResidual`. | `propext`, `Quot.sound` |
| `VerifiedProject.decl_tracked` | Every compiled brand is owned by its declaring module and tracked by its exact predicate denotation (non-vacuity). | `propext`, `Classical.choice`, `Quot.sound` |
| `checkDataRel_iff_rel` | Executable `checkDataRel p.decls d v = true ↔ Rel ... (PosBoxRelFamily (trackedPreds ...)) d.toRTy v v`. | `propext`, `Quot.sound` |
| `verifiedProject_noninterference` | Unconditional project-level non-interference: every module's `p.eval root` preserves `NegBoxRelSet p.isSecretTag` regardless of DAG topology or `Γ`. | `propext`, `Quot.sound` |
| `verifiedProject_export_fn_rel` | Generic `Rbox`-parametric export projection & multi-argument application lemma (`paramsTupleRTy`) factoring both Positive and Negative per-export theorems. | `propext`, `Quot.sound` |
| `verifiedProject_export_fn_sound` | Discharging `p.residualObls root` guarantees every exported function of `root` preserves `PosBoxRelFamily` / `checkDataRel = true` from valid argument tuples to its return value. | `propext`, `Quot.sound` |
| `verifiedProject_export_fn_noninterference` | Every exported function of any arity `0..N` preserves `NegBoxRelSet p.isSecretTag` on its outputs, and maps secret-agreeing argument tuples to strictly equal outputs (`out₁ = out₂`) whenever its return type has no unowned (`Secret`) tags (Positive Seals allowed). | `propext`, `Quot.sound` |

## Explicit `[P]` Trust Boundary (What Is NOT Proved in Lean)

- **Audit distinction**: In [audit_model.lean](scripts/audit_model.lean), the 6 `.olean` transitive-import checks are an **architecture lint** (enforcing one-way layer hygiene); **`Lean.collectAxioms`** is the actual soundness/axiom check (confirming zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms in the 13 core Model declarations).
- **Host JS realm & loader integrity**: Assumes an intact JS realm (no prototype poisoning of built-in globals; hostile same-realm code requires SES `lockdown`), that `"sound-ts"` resolves to this package's runtime, and that the set of checked `*.sound.ts` files matches the files loaded at runtime. (Workspace symlinks run `.ts` directly on Node 26; publishing `sound-ts` / `@sound-ts/cli` to npm will require emitting `.js` + `.d.ts` because Node disables type stripping inside `node_modules/`.)
- **Outer caller discipline**: Unchecked outer JS/TS must enter verified modules through `[boundary]` exports (`[internal]` exports assume sound `*.sound.ts` callers and skip runtime re-validation) and is trusted with `Secret.conceal` / `Secret.reveal` outside `*.sound.ts`.
- **Term seam**: Fidelity of `snapshot.ts` + `Cst.lean` + `Extract.lean` + `Elaborate.lean` + V8 execution relative to `VerifiedProject.eval` / `Residual.denote` (differential-tested via `eval` and Node 26 `stripTypeScriptTypes`; V8 OOM, BigInt size limits, and physical timing/memory side channels are excluded).
- **Value seam**: Fidelity of `packages/sound-ts/src/index.ts` (`validateAndFreeze` / `cloneAndFreezeValue`) relative to Lean `decodeDataVal` + `checkDataRel` (differential-tested via `validate` and `validateBoundary`; host-only threats like Proxies, getters, symbols, cycles, and lone surrogates are tested directly on V8 in [entry-runtime.test.ts](tests/entry-runtime.test.ts)).
- **Wrap-gate path-insensitivity**: Residual `wrap` (`.seal`) obligations quantify universally over ambient environments (`∀[#0: ...]`) without recording enclosing branch conditions (`MultiOwnerGate.holds`). Prefer `Brand.trySeal` when `Γ = []` is desired.

## Quick Start

```bash
# Build pure Lean verification model (`SoundTs.Model.Cert`), full kernel binary, and run 6-rule + axiom audit
nix develop --command pnpm run test:formal

# Typecheck all packages and run kernel soundness, runtime hardening, and dual-seam differential tests
nix develop --command pnpm run test:ts

# Run everything (formal + TS)
nix develop --command pnpm run test

# Check a directory of *.sound.ts modules via CLI
nix develop --command node packages/cli/src/cli.ts check path/to/sound/modules
```
