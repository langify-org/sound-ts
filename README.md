# SoundTS

**Verified TypeScript (`*.sound.ts`) with zero build step, zero runtime overhead, and brutal honesty about what is proved vs. tested.**

- **Plain TypeScript on Node.js 26**: `*.sound.ts` modules execute directly via `erasableSyntaxOnly` with 0-byte `Refined<T, ...>`, `Data<T>`, and `List<T>` types — zero transpilation and zero runtime contract wrappers.
- **Fast Lean 4 verification kernel (`~50ms`, zero external solvers)**: classifies every obligation into **`PROVED [P]`**, **`TESTED [T]`**, **`VACUOUS [E]`**, or **`REFUTED [P]`** — and **never launders `[T]` into `[P]`**.
- **Formally backed by [`residual-verification`](https://github.com/langify-org/residual-verification)** in Lean 4 (machine-audited: 129/129 core declarations clean of `sorryAx`, `Lean.ofReduceBool`, and custom axioms).
- **Explicit trust boundaries & TCB**: See [**TRUST.md**](TRUST.md) for the exact Trusted Computing Base, threat model, and outer-caller obligations.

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

Real CLI output (trimmed to omit verbose IR formulas; all 5 modules and all 16/16 obligations in [examples/order-flow/](examples/order-flow/) discharge at `PROVED [P]`):

```text
$ nix develop --command node packages/cli/src/cli.ts check examples/order-flow
// SoundTS Verified Manifest (generated directly from Residual.Term IR)
// [P] Intact JS realm + Term seam (parser/elaborator + V8 ≡ Residual.denote) + boundary validation + certified Witness refutation
// [T] Deterministic Concrete + Abstract PBT over Residual.denote with Verify.Witness refutation
// [E] External/unverified obligation (vacuous/sparse precondition below distinct-sample threshold)
module money (money.sound.ts) [grade=PROVED [P]]
  brand Money mode=opaque carrier={ readonly cents: bigint; readonly currency: "EUR" | "JPY" | "USD" }
  obligations:
    - [PROVED [P]] ensures debitMoney (valid=0/0)
    - [PROVED [P]] refinement mkMoney -> money.isMoney (valid=0/0)
    - [PROVED [P]] refinement addMoney -> money.isMoney (valid=0/0)
    - [PROVED [P]] refinement debitMoney -> money.isMoney (valid=0/0)
    - [PROVED [P]] refinement getCents -> money.isNonNeg (valid=0/0)
...
module state (state.sound.ts) [grade=PROVED [P]]
  obligations:
    - [PROVED [P]] ensures transition (valid=0/0)
...
module auth (auth.sound.ts) [grade=PROVED [P]]
  deps: money
  brand ApprovedPayment mode=transparent carrier={ readonly currency: "EUR" | "JPY" | "USD"; readonly orderId: string; readonly paidCents: bigint }
  secrets (non-interfering): PaymentApiKey
  obligations:
    - [PROVED [P]] ensures approvePayment (valid=0/0)
    - [PROVED [P]] ensures refundPayment (valid=0/0)
    - [PROVED [P]] callRequires approvePayment -> money.debitMoney (valid=0/0)
    - [PROVED [P]] refinement approvePayment -> auth.isApprovedPayment (valid=0/0)
    - [PROVED [P]] refinement refundPayment -> money.isNonNeg (valid=0/0)
    - [PROVED [P]] callRequires refundPayment -> money.addMoney (valid=0/0)
...
module checkout (checkout.sound.ts) [grade=PROVED [P]]
  deps: auth, money, state
  secrets (non-interfering): PaymentApiKey
  export runCheckout: [boundary] (...) => ...
  obligations:
    - [PROVED [P]] ensures runCheckout (valid=0/0)
    - [PROVED [P]] ensures advanceOrder (valid=0/0)
    - [PROVED [P]] callRequires runCheckout -> money.addMoney (valid=0/0)
  wrap gates: []

module service (service.sound.ts) [grade=PROVED [P]]
  deps: auth, checkout, money, state
  secrets (non-interfering): PaymentApiKey
  effect processOrder: [boundary] (input: ...) => Eff<"fraud" | "stock" | "gateway" | "log" | "db", ...> [PROVED [P]: caps=[fraud, stock, gateway, log], res=[db], bracket-balanced, secret-noninterfering]
  obligations:
    - [PROVED [P]] callRequires processOrder -> money.addMoney (valid=0/0)
  wrap gates: []
```

## What `[P]` Proves vs. Where Boundaries, Ceilings & Leaks Remain

> See [**TRUST.md**](TRUST.md) for the full 1-page Trust Model, TCB, threat model, and outer-caller obligations.

| Proved in Lean (`[P]`) | Explicit Boundaries, Ceilings & Remaining Leaks (NOT Proved in Lean) |
| :--- | :--- |
| **2-bit abstract types (`Brand`, `Opaque`, `Secret`)**: Wrap-gate localization (`verifiedProject_non_owner_zero_wrap_gates`), non-owner representation independence (`verifiedProject_opaque_non_owner_rep_independence`), unconditional project/export `Secret` non-interference (`verifiedProject_noninterference`, `verifiedProject_export_fn_noninterference`), and `E_CAP_BRAND_RETURN` blocking `Brand`/`Opaque` returns from unverified outer capabilities/resources. | **Prover ceilings (`[T]` / `[E]`)**: Nonlinear arithmetic and contracts whose parameters contain `List<T>` fall back honestly to deterministic Concrete + Abstract PBT (`TESTED [T]`); vacuous or unreachable preconditions are reported as `VACUOUS [E]` rather than silently passing. |
| **Finite-domain & modular linear contracts (`Refined<T, _Ens, _Req?>`)**: Exhaustive finite-domain discharge (`boolean`, string-literal enums, FSM unions) and modular linear-arithmetic / string-equality discharge via **Assume–Guarantee Symbolic Contract Cut** (zero external solvers, machine-checked non-vacuity witness for `ensures`, certified `REFUTED [P]` counterexamples via `Verify.Witness`). | **Unproved Frontend & Term seam**: [SoundTs/Frontend/](SoundTs/Frontend/) (translating TS CST → `Residual.Term`), [snapshot.ts](packages/cli/src/snapshot.ts), and V8 execution parity are NOT proved in Lean. They are guarded by Lean leaf spell-check (`verifyLeavesSpellSource`) and bit-for-bit `Lean ≡ V8` differential oracle tests ([differential.test.ts](tests/differential.test.ts), [self-host-cli.test.ts](tests/self-host-cli.test.ts)). |
| **Cold algebraic effects (`Eff.do`, `Eff.par`, `Eff.bracket`, `Eff.forEach`)**: Static capability containment (`UsesOnly`, `effFn_usesOnly`, `effFn_exec_sound`), balanced acquire/release cleanup (`ValBalanced ∧ ValPrefixSafe`), and `Secret` non-interference across observable traces (`effFn_secret_noninterference`). | **Outer JS/TS host realm & boundaries**: Threat model assumes an intact JS realm (outer callers may be buggy or cast `as any`, not hostile prototype poisoning) and a single deduplicated `"sound-ts"` instance. `boundary(...)` validates per-slot `(name, resShape)` via `Shape.cap`/`Shape.res`/`Shape.capRecord`, and `--check-outer-imports` enforces that non-test outer JS/TS only imports `[boundary]` exports, `Shape`s, `Secret`s, `[value]` constants, or `import type` (see [TRUST.md](TRUST.md)). |
| **No evidence laundering (`[P]` / `[T]` / `[E]` grading)**: `[T]` and `[E]` never launder into `[P]` (`verifiedProject_graded_no_launder`); module grades propagate across both runtime imports and `import type` refined specs (`specDepNames`) via `Residual.Stratum.join`. | **Self-verified CLI scope**: [packages/cli/src/cli.sound.ts](packages/cli/src/cli.sound.ts) verifies CLI command dispatch, diagnostic formatting, exit code range (`0..2`), and `{fs, io, kernel}` capability containment at `PROVED [P]`, while `parseArgs` argv parsing, filesystem walk, CST snapshotting, outer-import linting ([cli.ts](packages/cli/src/cli.ts), [snapshot.ts](packages/cli/src/snapshot.ts), [outer-imports.ts](packages/cli/src/outer-imports.ts)), and the Lean kernel itself remain in outer TS / Lean. |

---

## Language Constructs & Semantics

`*.sound.ts` files are plain TypeScript modules checked by a Lean 4 verification kernel (`sound-ts-kernel`) across three orthogonal pillars: 2-bit abstract-type policies, 0-byte erasable refinements/contracts, and cold algebraic effects.

| Construct | `(canIntro, canElim)` / Stratum | Semantics |
| :--- | :--- | :--- |
| **`Brand(tag, shape)`** | `(owner, all)` `[P]` | Owner wraps via `X.wrap(v)`; every module transparently reads the carrier; non-owners introduce zero wrap gates (`verifiedProject_non_owner_zero_wrap_gates`). Supports companion `Refined<Infer<typeof X>, typeof inv>` invariants checked at owner `.wrap`. |
| **`Opaque(tag, shape)`** | `(owner, owner)` `[P]` | Bi-sealed ADT: ONLY owner may `X.wrap(v)` and `X.unwrap(v)`. Even inside the owner, reading the carrier requires explicit `.unwrap(v)` (matching TS phantom types). Companion `Refined<Infer<typeof X>, typeof inv>` invariants are verified at `.wrap` and assumed downstream without breaking `[P]` non-owner non-interference or representation independence (`verifiedProject_opaque_non_owner_rep_independence`). |
| **`Secret(tag, shape)`** | `(none, none)` `[P]` | Unowned reader-free negative seal: neither introducible nor eliminable inside `*.sound.ts`; `conceal`/`reveal` exist only in outer JS/TS. Unconditional project-level and per-export non-interference across all modules (`verifiedProject_noninterference`, `verifiedProject_export_fn_noninterference`), even when `Brand` and `Opaque` coexist. |
| **`Refined<T, _Ens, _Req?>`** | 0-byte erasable type mark `[P]` / `[T]` / `[E]` | Stripped completely by Node 26 `erasableSyntaxOnly` (0 runtime bytes). Unifies value/record/Opaque refinements (Σ-types) and function post/pre-conditions (Π-types, including precondition-only `Refined<Fn, undefined, typeof pre>` and `boundary` functions). Emits `ensures`, `callRequires`, and `refinement` obligations (0 obligations on already-refined flows or `if (pred(x))` narrowing), checked by `Verify.Discharge` (`PROVED [P]` / `REFUTED [P]` / `VACUOUS [E]`), certified in-kernel `Verify.Arith` linear-arithmetic & string-equality discharge (`PROVED [P]` with machine-checked non-vacuity witness for `ensures`), per-parameter-pool Concrete PBT + `Verify.Witness`, and `[P]`-parametric Abstract Mode (`ABSTRACT_FAIL` / `TESTED [T]`). |
| **`Shape` Constants, `InferShape<typeof S>`, & `Shape.safeParse`** | Single-source-of-truth validation `[P]` | Named `Shape` constants (`Shape.str`, `Shape.big`, `Shape.bool`, `Shape.enum`, `Shape.opt`, `Shape.list`, `Shape.record`, `Shape.union`, `Shape.refined`, `Shape.secret`) share one runtime descriptor across modules, `Brand`/`Opaque`, `boundary(...)`, `InferShape<typeof S>` types, and outer-only `Shape.safeParse(shape, input)` (returning `{ ok: true, value }` deep-frozen or `{ ok: false, error }` with redacted value-free diagnostics). Validates, deep-clones, and deep-freezes untrusted outer JS inputs once at `boundary(...)` entrypoints (`E_BOUNDARY_UNREFINED_SHAPE` blocks unrefined shapes paired with refined parameters). String-literal enums and tagged unions erase tightly to `RTy.sum` so finite state machines are exhaustively `PROVED [P]` via upstream `RTy.enumFinite?`. |
| **`List<T>` & Sequence/String Primitives** | 0-byte erasable `readonly T[]` `[P]` / `[T]` | `List<T>` (and `readonly T[]` / `Data<{ items: T[] }>`) lowers to `RTy.list` with total structural combinators: `.map`, `.filter`, CPS-`foldl` `.reduce`, `BigInt(xs.length)` (and `xs.length > 0` / comparisons), `s.startsWith(prefix)`, `Shape.list(elem)` boundary quarantine (rejecting sparse/cyclic/subclass/extra-property arrays), and sequential fail-fast `Eff.forEach(items, fn)`. Pure scalar-parameter functions returning lists still discharge at `[P]`; contracts with `List<T>` parameters fall back honestly to Concrete + Abstract PBT (`TESTED [T]`). |
| **`Data<T>` & Exhaustive `switch`** | 0-byte erasable sugar `[P]` | `Data<T>` recursively marks plain records/unions/arrays `readonly` (eliminating per-field `readonly` noise while preserving `Brand`/`Opaque`/`Secret`/`Eff`/`Resource` phantom markers and functions). Exhaustive `switch` statements over discriminated union tags (`switch (r.kind)`), string-literal enums (`switch (state)` with stacked fallthrough-free labels `case "shipped": case "cancelled":`), and plain `string` (requiring `default:`) lower directly to tight `caseSum`/`ite` trees with zero redundant final checks and full path-sensitive narrowing. |
| **`Eff<Cap, A>`, `Capability`, `Resource`, `Eff.do`, `Eff.forEach`** | Cold algebraic effects `[P]` | Cold descriptor tree (`WeakMap` vault; `Eff.do(function* () { yield* ... })`, `Eff.pure`, `Eff.fail`, `Eff.bind`, `Eff.par`, `Eff.bracket`, `Eff.forEach`; outer-TS-only `Eff.capability(name, resShape, handler)`, `Eff.resource(name, handleShape, acquire, release)`, `Eff.run`, `Eff.runTraced`). Quarantines & deep-freezes inbound capability/resource values via `Shape` (turning invalid responses into clean `{ kind: "err" }` outcomes without calling `release` on bad handles) and deep-freezes `Eff.run`/`Eff.runTraced` outputs. Supports `boundary([DataShapes..., CapShapes...], (data..., caps...): Eff<...>)` with per-slot `(name, resShape)` enforcement via `Shape.cap`/`Shape.res`/`Shape.capRecord` (rejecting swapped caps, weaker `resShape`s, forged raw functions, and `Brand`/`Opaque` returns via `E_CAP_BRAND_RETURN`), and statically enforces capability-row containment (`UsesOnly`, `E_UNDECLARED_CAP`), balanced bracket acquire/release (`ValBalanced ∧ ValPrefixSafe`), purity separation (`E_EFF_IN_PURE`, `E_EFF_IN_PRED`), and `[P]` Secret non-interference across observable traces (`effFn_secret_noninterference`). Function-level `_Ens` lives on pure functions (Functional Core), while `Eff` functions certify return-type Σ-refinements `Eff<Cap, Refined<R, inv>>` and inner pure `CallObl`s via `Verify.Arith`. |

## Architecture & Repository Layout

```text
sound-ts/
├── SoundTs/
│   ├── Model/             # Layer 1: Pure verification core (Init + Residual + SoundTs.Model only)
│   │   ├── Prim.lean      # TsBase / TsLit / TsOp / tsPrimSig (incl. strStartsWith)
│   │   ├── Types.lean     # BaseTy (incl. strEnum, discriminated union, List<T>) / DataTy / FnSig, BrandMode, 2-bit projectPol (isolated from Contract & Effect)
│   │   ├── Contract.lean  # PredRef, RefBaseTy / RefDataTy / RefParams (Residual.RefTy bridge), ExportContract, ModObl, LinkedModObl, CallObl, ModContractInfo (incl. specDepNames)
│   │   ├── Effect.lean    # TsVal / TsEff (Residual.Bridge.ValueEffect), EffSlot, valEffForEach, EffFnDecl, computable evalEff/runScripted, [P] capability & bracket-conservation theorems
│   │   ├── Project.lean   # ModSurfaceMeta, CheckedMod (carrying hContracts & effFns), VerifiedProject
│   │   └── Cert.lean      # Computable VerifiedProject.eval/evalDepEnv/evalDepEnvEff, 2-bit NI/ADT theorems, linked/graded contract & [P] effFn_secret_noninterference certs
│   ├── Verify/            # Layer 2: Trusted exact dischargers & theorem-backed witness verifier (Init + Residual + Model + Verify only)
│   │   ├── Discharge.lean # Exact [P] finite-domain & syntactic discharger (`dischargeTool`, `dischargeEnsures`, `dischargeCall`)
│   │   ├── Arith.lean     # Modular Assume-Guarantee Symbolic Contract Cut linear-arithmetic & string-equality prover over `Residual.Bridge.SymArith` (zero external solvers)
│   │   └── Witness.lean   # checkFixedWitness, checkProjectWitness, checkScopedWitness, checkCallWitness, projectWitnessTool
│   ├── Ts/                # SoundTS-agnostic TypeScript CST SDK (Lean.Data.Json only)
│   │   └── Cst.lean       # TsProjectSnapshot decoder + pure Lean verifyLeavesSpellSource
│   ├── Frontend/          # Pure, total CST -> Ir -> VerifiedProject pipeline (9,005 LOC; zero partial def / Verify / IO; NOT proved in Lean)
│   │   ├── Ir.lean        # Init-only pure syntax IR (zero Json/Ts/Model/Residual)
│   │   ├── Extract.lean   # Exhaustive CST -> Ir extractor (SoundTs.Ts.Cst + Ir only)
│   │   ├── TypeRes.lean   # Unified parameterized Type & Shape resolver (`ShapeInfo`, `InferShape`, `RefDataTy`)
│   │   ├── Narrow.lean    # Typing context, `LetChain`, indexed `RefTerm` + single `coerceRefTerm` funnel, narrowing
│   │   ├── ElabExpr.lean  # Pure bidirectional `RefTerm` expression & statement elaborator (incl. List combinators)
│   │   ├── ElabEff.lean   # One-way algebraic effect elaborator (`Eff.do`, `Eff.par`, `Eff.bracket`, `Eff.forEach`, capabilities & resources)
│   │   └── Elaborate.lean # 2-pass Ir -> VerifiedProject driver with companion ordering & `ModContractInfo.SoundFor` proofs
│   └── Cli/               # Layer 3: Untrusted proposer, manifest renderer, Term-seam oracle, JSON kernel entrypoint
│       ├── Pbt.lean       # SplitMix64 PRNG, project-wide scraper, per-param valid pools, Concrete + Abstract PBT, DAG Stratum.join grading (incl. specDepNames)
│       ├── Manifest.lean  # Deterministic IR, contract verdict & algebraic-effect manifest renderer
│       ├── Oracle.lean    # Term-seam, Non-Interference & Effect (runScriptedValEff) differential oracle
│       └── Main.lean      # sound-ts-kernel CLI binary (`check`, `eval`, `runEff`)
├── scripts/
│   └── audit_model.lean   # Machine-checked .olean layer-boundary (8 rule groups / 17 closures), computability (43/43), and axiom (129/129) audit
├── packages/
│   ├── sound-ts/          # Single zero-dependency runtime file (`Shape` incl. `cap`/`res`/`capRecord`/`safeParse`, `Refined`, `Data`, `List`, `Brand`, `Opaque`, `Secret`, `boundary`, cold `Eff`/`Capability`/`Resource`)
│   └── cli/               # `@sound-ts/cli`: agnostic CST snapshotter (`snapshot.ts`), outer-import enforcer (`outer-imports.ts`), self-verified CLI core (`cli.sound.ts`, PROVED [P]), and outer Node/kernel bridge (`cli.ts`)
├── examples/
│   └── order-flow/        # End-to-end Direct-Exec mini-app (`state`/`money`/`auth`/`checkout`/`service` — all 16/16 PROVED [P], `demo.ts`)
├── TRUST.md               # 1-page Trust Model, TCB, threat model, and outer-caller obligations
└── tests/                 # 102 tests across 13 suites: kernel soundness/CST, refinements & contracts, unions/enums, lists (`lists.test.ts`), algebraic effects, runtime hardening, OSS packaging, outer-import enforcement (`outer-imports.test.ts`), order-flow, self-hosted CLI (`self-host-cli.test.ts`), and Lean≡V8 differential oracle
```

## Core Design Principles

1. **Direct-Exec Stateless Runtime ([index.ts](packages/sound-ts/src/index.ts))**: Single zero-dependency file, zero global tag registries, zero runtime contract wrappers. `Refined<T, _Ens, _Req?>`, `Data<T>`, and `List<T>` are pure 0-byte TypeScript type helpers stripped completely by Node 26 `erasableSyntaxOnly`. `Brand.wrap`, `Opaque.wrap`, `Opaque.unwrap`, and `Secret` have zero runtime cost. `boundary(argShapes, fn)` validates (including `Shape.refined`, `Shape.enum`, and `Shape.list` once at entry), deep-clones, and deep-freezes all incoming data arguments and its return value.
2. **Agnostic TS CST Snapshotter + Lean Leaf Spell-Check**: [snapshot.ts](packages/cli/src/snapshot.ts) uses only `ts.createSourceFile` (no `ts.Program`, no `ts.TypeChecker`, zero SoundTS logic) to emit a canonical CST alongside exact raw source text. In Lean, [Cst.lean](SoundTs/Ts/Cst.lean) (`verifyLeavesSpellSource`) checks that CST leaves spell the raw source modulo whitespace/comments, and [Extract.lean](SoundTs/Frontend/Extract.lean) exhaustively matches every CST child list into [Ir.lean](SoundTs/Frontend/Ir.lean).
3. **Unified 2-Bit Policy (`projectPol`) & Erasure-Invisible Refinements/Effects**: `RTy.box` carries no polarity flag; `Types.lean` imports neither `Contract.lean` nor `Effect.lean` (enforced by Audit Rule 1b), keeping refinements, contracts, and algebraic effects 100% orthogonal to 2-bit abstract types (`RefBaseTy.top_subtyping_orthogonal`). [Elaborate.lean](SoundTs/Frontend/Elaborate.lean) enforces cycle-free predicate ordering, emits Refinement Intro `CallObl`s only for newly required predicates (0 obligations when already guaranteed or narrowed via `if (pred(x))`), proves `ModContractInfo.SoundFor body` structurally without `sorry`, and elaborates `Eff.do`/`Eff.par`/`Eff.bracket`/`Eff.forEach` into `EffFnDecl` without touching `Verify/Arith.lean`.
4. **Exhaustive Finite-Domain + Modular Assume–Guarantee Symbolic Contract Cut `[P]` Discharge & Concrete/Abstract PBT**: [Pbt.lean](SoundTs/Cli/Pbt.lean) runs trusted `Verify.Discharge.{dischargeEnsures, dischargeCall}` first (exhaustively discharging finite domains at `PROVED [P]`, refuting at `[P]`, or flagging vacuous `[E]`), then runs trusted in-kernel `Verify.Arith` using **Symbolic Contract Cut** (`buildModularSymTable` proves against upstream `_Ens` contracts without unfolding callee bodies, unifying `[P]` and `[T]` on one modular Assume–Guarantee proposition backed by upstream `Residual/Bridge/SymArith.lean` with machine-checked non-vacuity witnesses for `ensures` and zero external solvers), and for nonlinear or `List<T>`-parameterized obligations falls back honestly to project-wide literal scraping, per-parameter valid pools, Concrete PBT backed by `Verify.Witness`, and `[P]`-parametric Abstract Mode mutating contracted callees within both `retRef.validAt` and `ensures`, propagating module grades via `Residual.Stratum.join`.
5. **Machine-Checked Layer Boundaries & Axiom Audit ([audit_model.lean](scripts/audit_model.lean))**: Run automatically by `pnpm run test:formal`. The 17 `.olean` transitive-import checks (`trustLevel := 0`, 8 rule groups) act as an architecture lint; **`Lean.collectAxioms`** is the soundness check confirming zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms across all 129 core Model + Verify declarations, alongside 43/43 computability checks.
6. **Term-Seam, Effect & Non-Interference Differential Oracle ([differential.test.ts](tests/differential.test.ts), [self-host-cli.test.ts](tests/self-host-cli.test.ts))**: Verifies Node 26 `module.stripTypeScriptTypes(..., { mode: "strip" })`, imports the exact checked `*.sound.ts` files directly in V8, and cross-checks computable Lean `VerifiedProject.eval` and `EffFnDecl.runScripted` (`runScriptedValEff`) bit-for-bit against Node 26 V8 execution and `Eff.runTraced` across `Brand`, `Opaque`, `Secret`, `Refined`, `List<T>`, `boundary`, `Shape.refined`, `Shape.enum`, discriminated unions, `Eff.do`/`Eff.par`/`Eff.bracket`/`Eff.forEach`, and Secret non-interference (plus host-hardening tests in [entry-runtime.test.ts](tests/entry-runtime.test.ts)).

## Quick Start

```bash
# Build pure Lean verification model (`SoundTs.Model.Cert`), full kernel binary, and run 8-rule (17-closure) + 43-computability + 129-axiom audit
nix develop --command pnpm run test:formal

# Typecheck all 4 TS packages/examples and run all 102 tests across 13 suites
nix develop --command pnpm run test:ts

# Run everything (formal + TS)
nix develop --command pnpm run test

# Run the Direct-Exec order-flow example on Node 26
nix develop --command node examples/order-flow/demo.ts

# Verify the order-flow example (5 modules, 16/16 PROVED [P]) + enforce outer-import boundaries
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports

# Self-verify SoundTS's own CLI core (module cli, PROVED [P]) + enforce outer-import boundaries
nix develop --command node packages/cli/dist/cli.js check packages/cli/src --check-outer-imports
```

## License

[MIT](LICENSE)
