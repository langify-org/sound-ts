# SoundTS

**Verified TypeScript (`*.sound.ts`) with zero build step, zero runtime overhead, and brutal honesty about what is proved vs. tested.**

- **Direct-Exec TypeScript on Node.js 26**: `*.sound.ts` runs directly via `erasableSyntaxOnly` with 0-byte `Refined<T, ...>`, `Data<T>`, and `List<T>` types — zero transpilation, zero global registries, zero runtime contract wrappers.
- **Fast Lean 4 verification kernel (`~50ms`, zero external solvers)**: classifies every obligation into **`PROVED [P]`**, **`TESTED [T]`**, **`SPARSE [T]`**, **`VACUOUS [S]`** (proved unsatisfiable), or **`REFUTED [P]`** — cleanly separating the human-reviewable **`Spec` (`[S]`)** from the stratified **Residual Checklist `Γ` (`defects`, `kernel [T]`, `env [E]`)**, and **never laundering `[T]` into `[P]`**.
- **Fiber-preserving CI gate (`--lock-spec`)**: hashes Layer-2 canonical de Bruijn `Spec` IR (including transitive cross-module spec-helper closure) plus approved `Γ.{kernel, env}`, certifying whole-project **`re-review needed: no (for locked Spec)`** when `Γ.kernel == []` (`linkedProject_proved_fiber_refactor_no_rereview`), per-module selective **`[P] no re-review needed`** in mixed `[P]`/`[T]` projects (`linkedProject_proved_modules_fiber_refactor_no_rereview`), and rejecting any silent spec weakening with human-readable Before → After **`E_FIBER_DRIFT`** diffs.
- **Explicit trust boundaries & TCB**: See [**TRUST.md**](TRUST.md) for the exact Trusted Computing Base, machine-audited Lean metrics, threat model, and outer-caller obligations.

## 10-Second Example

```ts
// Excerpt from examples/order-flow/{money,auth,service}.sound.ts — runs directly on Node 26
export const Money = Opaque("Money", Shape.record({ cents: Shape.big, currency: CurrencyShape }));
const isMoney = (m: Infer<typeof Money>): boolean => Money.unwrap(m).cents >= 0n;
export type Money = Refined<Infer<typeof Money>, typeof isMoney>;

export const debitMoney: Refined<
  (balance: Money, amount: Money) => Money, typeof debitMoneyEns, typeof canDebit
> = (balance, amount) => Money.wrap({
  cents: Money.unwrap(balance).cents - Money.unwrap(amount).cents,
  currency: Money.unwrap(balance).currency,
});

export const PaymentApiKey = Secret("PaymentApiKey", Shape.str); // unowned, non-interfering

export const OrderCapsShape = Shape.capRecord({
  fraud: Shape.cap("fraud", FraudResShape),
  stock: Shape.cap("stock", StockResShape),
  db: Shape.res("db", DbTxShape),
  gateway: Shape.cap("gateway", GatewayResShape),
  log: Shape.cap("log", LogResShape),
});

export const processOrder = boundary(
  [CheckoutInputShape, OrderCapsShape],
  (input: CheckoutInput, caps: OrderCaps): Eff<"fraud" | "stock" | "db" | "gateway" | "log", OrderServiceResult> =>
    Eff.do(function* () {
      const checks = yield* Eff.par(
        caps.fraud({ orderId: input.orderId, totalCents, currency: input.currency }),
        caps.stock({ orderId: input.orderId, currency: input.currency }),
      );
      // ... pure approvePayment(...) & transition("draft", "pay") ...
      return yield* Eff.bracket(caps.db, input.orderId, (tx) =>
        Eff.do(function* () {
          const gw = yield* caps.gateway({
            txId: tx.txId, orderId: input.orderId, amountCents: totalCents, currency: input.currency, apiKey: input.apiKey,
          });
          // ... log & return completed or Eff.fail("gateway-declined:" + gw.reason) ...
        }),
      );
    }),
);
```

Real CLI output (trimmed; all 5 modules and 16/16 obligations in [examples/order-flow/](examples/order-flow/) discharge at `PROVED [P]`):

```text
$ nix develop --command node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports
// SoundTS Verified Manifest (generated directly from Residual.Term IR)
module money (money.sound.ts) [grade=PROVED [P]]
  brand Money mode=opaque carrier={ readonly cents: bigint; readonly currency: "EUR" | "JPY" | "USD" }
  obligations:
    - [PROVED [P]] ensures debitMoney (valid=0/0)
    - [PROVED [P]] refinement mkMoney -> money.isMoney (valid=0/0)
    ...
module service (service.sound.ts) [grade=PROVED [P]]
  effect processOrder: [boundary] (...) => Eff<"fraud" | "stock" | "gateway" | "log" | "db", ...>
    [PROVED [P]: caps=[fraud, stock, gateway, log], res=[db], bracket-balanced, secret-noninterfering]
  obligations:
    - [PROVED [P]] callRequires processOrder -> money.addMoney (valid=0/0)

// Semantic Surface Spec [S] (review once for human intent): 8 item(s) (7 contract(s), 1 effect(s))
//   - [S contract] auth.refundPayment: (balance: Money, receipt: ApprovedPayment) => ... | ensures: ...
// Residual Checklist Γ (obligations & trust boundaries outside [P]):
//   defects (must be 0 in CI): 0 item(s) (0 proved VACUOUS [S], 0 SPARSE [T])
//   [T] Kernel residuals (undischarged by frameTool): 0 item(s)
//   [E] External & outer-caller obligations: 9 total (1 statically checked, unproved)
```

## What `[P]` Proves vs. Explicit Ceilings & Trust Boundaries

> Full 1-page Trust Model, TCB, and outer-caller rules live in [**TRUST.md**](TRUST.md).

| Proved in Lean (`[P]`) | Not Proved in Lean (Explicit Ceilings & TCB) |
| :--- | :--- |
| **2-bit abstract types (`Brand`, `Opaque`, `Secret`)**: owner-local `.wrap` gates, non-owner `Opaque` representation independence, project/export `Secret` non-interference, and `E_CAP_BRAND_RETURN` blocking `Brand`/`Opaque` returns from external capabilities. | **Prover ceilings (`[T]` / `[S]` / `[E]`)**: nonlinear arithmetic and `List<T>`-parameterized contracts fall back honestly to Concrete + Abstract PBT (`TESTED [T]`); PBT coverage starvation reports `SPARSE [T]`, while proved unsatisfiable preconditions report `VACUOUS [S]`. |
| **Finite-domain & selective modular linear contracts (`Refined`)**: exhaustive finite-domain discharge (`boolean`, string enums, FSM unions), selective modular linear-arith/string-eq discharge via Layer-2 `runFrameProject` / `frameTool` (with non-vacuity witnesses and `REFUTED [P]` counterexamples via `projectWitnessTool`), and `ρ`-independence transfer (`callOblHolds_eff`) into `Eff.do`. | **Unproved Frontend & V8 seam**: [SoundTs/Frontend/](SoundTs/Frontend/), [snapshot.ts](packages/cli/src/snapshot.ts), and V8 parity are NOT proved in Lean; they are guarded by Lean leaf spell-check (`verifyLeavesSpellSource`), bit-for-bit `Lean ≡ V8` differential oracle tests, and seeded program/verdict/rejection fuzzing. |
| **Cold algebraic effects (`Eff.do`, `Eff.par`, `Eff.bracket`, `Eff.forEach`)**: static capability containment (`UsesOnly`), balanced acquire/release (`ValBalanced ∧ ValPrefixSafe`), and observable-trace `Secret` non-interference (`effFn_secret_noninterference`). | **Outer JS realm & host runtime**: assumes an intact JS realm and single deduplicated `"sound-ts"` instance. `boundary(...)` quarantines & deep-freezes data and cap/res slots; `--check-outer-imports` runs an unproved static TS AST check (reported as `checked` in `residual.env`). |
| **No evidence laundering & `SpecLock` fiber gate**: per-claim grading + DAG `Stratum.join` never launder `[T]`/`[E]` into `[P]`. `--lock-spec` certifies whole-project `re-review needed: no` (`linkedProject_proved_fiber_refactor_no_rereview`) when `Γ.kernel == []`, per-module `[P]` selective locking (`linkedProject_proved_modules_fiber_refactor_no_rereview`) in mixed `[P]`/`[T]` projects while keeping `[T]` modules & callers `re-tested`, and emits readable Before → After diffs on `E_FIBER_DRIFT`. | **Self-verified CLI boundary**: [cli.sound.ts](packages/cli/src/cli.sound.ts) proves dispatch, exit codes (`0..2`), and `{fs, io, kernel}` containment at `[P]`; argv parsing, filesystem walk, CST snapshotting, and ledger I/O remain in outer TS ([cli.ts](packages/cli/src/cli.ts)). |

## Language Constructs

| Construct | Policy / Stratum | Summary |
| :--- | :--- | :--- |
| **`Brand(tag, shape)`** | `(owner, all)` `[P]` | Owner wraps via `.wrap(v)`; all modules transparently read the carrier. Supports companion `Refined<Infer<typeof X>, typeof inv>` verified at every `.wrap`. |
| **`Opaque(tag, shape)`** | `(owner, owner)` `[P]` | Bi-sealed ADT: only owner may `.wrap` / `.unwrap`. Companion invariants are verified at `.wrap` and assumed downstream without breaking non-owner opacity. |
| **`Secret(tag, shape)`** | `(none, none)` `[P]` | Unowned negative seal: `conceal`/`reveal` live only in outer JS/TS; unconditional non-interference across pure exports and observable `Eff` traces. |
| **`Refined<T, _Ens, _Req?>`** | 0-byte erasable `[P]`/`[S]`/`[T]` | Unifies value/record/Opaque Σ-refinements and function `_Ens`/`_Req` Π-contracts. Emits `ensures`, `callRequires`, and `refinement` obligations (0 obligations on already-refined or `if (pred(x))`-narrowed flows). |
| **`Shape` & `InferShape<typeof S>`** | Single-source-of-truth `[P]` | `str`, `big`, `bool`, `literal`, `enum`, `enumUnion`, `flags`, `opt`, `list`, `record`, `union`, `refined`, `secret`, `cap`, `res`, `capRecord`, plus outer-only `Shape.safeParse`. Validated & deep-frozen once at `boundary(...)`. |
| **`List<T>`, `Data<T>`, `switch`** | 0-byte erasable `[P]`/`[T]` | `List<T>` (`readonly T[]`) with `.map`, `.filter`, `.reduce`, `.some`, `.every`, primitive-only `.includes`, `BigInt(xs.length)`, `s.startsWith`. `Data<T>` deep-readonly sugar, plain-record `{ ...r, k: v }` spread, singleton-tagged union coercion, ternary synthesis, and exhaustive `switch`. |
| **`Eff<Cap, A>`, `Capability`, `Resource`** | Cold effect tree `[P]` | `Eff.do(function* () { yield* ... })` (incl. unit `if` join points), `Eff.pure`, `Eff.fail`, `Eff.bind`, `Eff.par`, `Eff.bracket`, `Eff.forEach`; outer-only `Eff.capability`, `Eff.resource`, `Eff.run`, `Eff.runTraced` with inbound `Shape` quarantine. |

## Repository Layout

```text
sound-ts/
├── Toolkit/             # Layer 0 (Rule 0): TS-agnostic toolkit (Grade, Transport, Obligation, ValEff, SymExec)
├── SoundTs/
│   ├── Model/           # Layer 1 (Rule 1): Prim, Types (Contract/Effect-free), Contract, Effect, Project (semantics), Cert (pure theorems)
│   ├── Verify/          # Layer 2 (Rule 2): Discharge, SymPrim, Frame (runFrameProject / frameTool / verifiedPipelineTool), FiberLock (SpecGraph), Witness
│   ├── Ts/              # Layer 3a (Rule 3): Agnostic TS CST decoder & verifyLeavesSpellSource
│   ├── Frontend/        # Layer 3b (Rules 4-6): Ir -> Extract -> pure Effect-free {TypeRes, Typing, Narrow, ElabExpr} + {EffCtx, ElabEff} -> Elaborate (unproved)
│   └── Cli/             # Layer 3c (Rules 7-8): Pbt, Check, Manifest, Oracle (Cert-free), Main (`sound-ts-kernel`)
├── scripts/             # audit_model.lean (machine-checked layer/computability/axiom audit) & package-kernel.mjs
├── packages/
│   ├── sound-ts/        # Single-file zero-dep runtime (`Shape`, `Brand`, `Opaque`, `Secret`, `boundary`, cold `Eff`)
│   └── cli/             # `@sound-ts/cli`: snapshotter, outer-import linter, baseline ratchet, SpecLock gate, ESLint preset, self-verified `cli.sound.ts`
├── examples/order-flow/ # End-to-end Direct-Exec mini-app (5 modules, 16/16 PROVED [P], `demo.ts`)
└── tests/               # Formal, contract, union, list, effect, runtime, CLI, baseline, SpecLock, differential oracle, and seeded fuzzer suites
```

## Quick Start

```bash
# Build Lean formal core + kernel binary and run full machine-checked audit
nix develop --command pnpm run test:formal

# Build TS packages, typecheck all workspaces, and run all test suites
nix develop --command pnpm run test:ts

# Run seeded Lean ≡ V8 differential + verdict + rejection fuzzer
nix develop --command pnpm run fuzz:differential

# Run everything (formal + TS)
nix develop --command pnpm run test

# Run and verify examples/order-flow (16/16 PROVED [P]) & self-verify @sound-ts/cli
nix develop --command node examples/order-flow/demo.ts
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports
nix develop --command node packages/cli/dist/cli.js check packages/cli/src --check-outer-imports

# CI Grade Baseline (blocks [P] -> [T]/[E] regressions while Spec evolves)
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --write-baseline .sound-ts-baseline.json
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --baseline .sound-ts-baseline.json

# CI SpecLock Fiber Gate (certifies `re-review needed: no (for locked Spec)`; catches silent spec weakening with E_FIBER_DRIFT)
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports --write-lock .sound-ts-spec.lock.json
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports --lock-spec .sound-ts-spec.lock.json
```

### ESLint / oxlint Integration

Import `@sound-ts/cli/eslint` to silence false-positive `no-unused-vars` on private `Refined` predicates (`*Ens`, `*Req`, `is*`) and AST-only `no-fallthrough` on `*.sound.ts` files:

```js
import { soundTsEslintConfig } from "@sound-ts/cli/eslint";
export default [/* ...your rules... */, soundTsEslintConfig];
```
