# Contributing to SoundTS

Thank you for contributing to **SoundTS**. This guide covers local setup, verification commands, PR standards, and cutting a release. See [TRUST.md](TRUST.md) for the Trust Model and Trusted Computing Base (TCB).

## 1. Local Development Setup

`lakefile.toml` depends on the sibling Lean repository [`langify-org/residual-verification`](https://github.com/langify-org/residual-verification) at `../residual-verification`. Clone both repositories side by side:

```bash
git clone https://github.com/langify-org/residual-verification.git
git clone https://github.com/langify-org/sound-ts.git
cd sound-ts
```

### Option A: Nix devShell (Recommended)

`flake.nix` pins Lean 4, Node.js 26, and `pnpm`:

```bash
nix develop
pnpm install
```

### Option B: Non-Nix Setup

Install:

1. **Lean 4** via [`elan`](https://github.com/leanprover/elan) matching [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.35.0`).
2. **Node.js `>= 22.12.0`** (Node 24 LTS or Node 26 recommended for unflagged direct `.ts` execution and full test runs; Node 22.12+ supports compiled `dist/` ESM + `require(esm)`).
3. **`pnpm@12.9.0`** (`corepack enable` or `npm install -g pnpm@12.9.0`).

Then install JS dependencies and build both the Lean kernel and single-ESM `dist/` outputs:

```bash
pnpm install
pnpm run build:kernel
pnpm run build
```

## 2. Running Tests, Formal Audits & Checks

Prefix commands with `nix develop --command` if you are outside an active Nix shell.

```bash
# Full verification (Lean formal model + kernel + audit + TS builds + 4/4 typecheck + all tests)
pnpm run test

# Formal core, full kernel binary, and machine-checked audit (`scripts/audit_model.lean`)
# Checks .olean layer boundaries, computability, and zero sorryAx/Lean.ofReduceBool/custom axioms
pnpm run test:formal

# Single-ESM dist/ builds, 4/4 tsc --noEmit typechecks, and full Node test suite
pnpm run test:ts

# Self-verify @sound-ts/cli and examples/order-flow with outer-import boundary enforcement
node packages/cli/dist/cli.js check packages/cli/src --check-outer-imports
node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports
node examples/order-flow/demo.ts

# Record and enforce a CI per-claim grade baseline (blocks [P] -> [T]/[E] regressions)
node packages/cli/dist/cli.js check examples/order-flow --write-baseline .sound-ts-baseline.json
node packages/cli/dist/cli.js check examples/order-flow --baseline .sound-ts-baseline.json

# Record and enforce a CI SpecLock fiber gate (re-review needed: no on body refactors; E_FIBER_DRIFT on spec weakening)
node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports --write-lock .sound-ts-spec.lock.json
node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports --lock-spec .sound-ts-spec.lock.json

# Deep Lean ≡ V8 differential fuzzing (pure & effect programs)
SOUND_TS_FUZZ_PURE=200 SOUND_TS_FUZZ_EFF=100 node --test tests/fuzz-differential.test.ts

# End-to-end packaged kernel resolution smoke test (isolated node_modules/, no .lake/)
node --test tests/kernel-packaging.test.ts
```

## 3. Pull Request Checklist

- **Formal integrity**: `Toolkit/`, `SoundTs/Model/`, and `SoundTs/Verify/` must remain free of `sorry`, `partial def`, `unsafe`, `native_decide`, `Lean.ofReduceBool`, and custom axioms; `pnpm run test:formal` (`scripts/audit_model.lean`) must pass cleanly.
- **Erasable TypeScript**: All `*.sound.ts` code and tests must stay compatible with `erasableSyntaxOnly` and direct Node.js execution (`pnpm run test:ts` passing with 0 typecheck errors).
- **No build artifacts**: Do not commit `.lake/`, `dist/`, `dist-kernels/`, or `*.tgz` tarballs.

## 4. Cutting a Release

`@sound-ts/cli` enforces an exact version lock against `@sound-ts/kernel-<os>-<arch>` in `findKernelBin()`, and `scripts/package-kernel.mjs --verify` enforces that the compiled `sound-ts-kernel` binary reports the exact same version and `schemaVersion: 1`.

### Step 1: Bump Versions Atomically

Update all three version declarations to the exact same semver (e.g. `0.2.0`):

1. `SoundTs/Cli/Manifest.lean` (`soundTsKernelVersion`)
2. `packages/sound-ts/package.json` (`version`)
3. `packages/cli/package.json` (`version` — `@sound-ts/cli` derives `CLI_VERSION` / `--version` dynamically from this file; exact-version `optionalDependencies` for the 4 native-runner release targets `@sound-ts/kernel-{linux-x64,linux-arm64,darwin-arm64,win32-x64}` are injected automatically at release time by `scripts/package-kernel.mjs --inject-cli-optional-deps` so local `pnpm install --frozen-lockfile` never attempts to fetch unpublished kernel versions; `darwin-x64` remains supported for manual packaging via `scripts/package-kernel.mjs`)

### Step 2: Local Verification & Packaging Dry-Run

```bash
pnpm run test
node scripts/package-kernel.mjs \
  --binary .lake/build/bin/sound-ts-kernel \
  --target linux-x64 \
  --out-dir dist-kernels/linux-x64 \
  --verify
node --test tests/kernel-packaging.test.ts
```

### Step 3: Publish in Strict Dependency Order

Push an annotated tag matching the bumped version (`git tag -a v0.2.0 -m "v0.2.0" && git push origin v0.2.0`), or trigger `.github/workflows/release-kernels.yml` via `workflow_dispatch` (`publish: false` for a full multi-OS dry-run, `publish: true` to publish). The release pipeline publishes in strict order:

1. **`@sound-ts/kernel-*` platform packages first** (`linux-x64`, `linux-arm64`, `darwin-arm64`, `win32-x64`): built on native runners, audited by `scripts/audit_model.lean`, assembled and verified via `scripts/package-kernel.mjs --verify`, smoke-tested in an isolated temp directory with `npx sound-ts check examples/order-flow --check-outer-imports`, and published with `--access public --provenance`.
2. **`sound-ts`** runtime package second.
3. **`@sound-ts/cli`** last, after `scripts/package-kernel.mjs --inject-cli-optional-deps` writes the exact-version `@sound-ts/kernel-{linux-x64,linux-arm64,darwin-arm64,win32-x64}` `optionalDependencies` and every kernel package plus `sound-ts` are live on npm.
