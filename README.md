# SoundTS

**Verified TypeScript (`*.sound.ts`) with zero build step, zero runtime overhead, and brutal honesty about what is proved vs. tested.**

- **Plain TypeScript on Node.js 26**: `*.sound.ts` modules execute directly via `erasableSyntaxOnly` with 0-byte `Refined<T, ...>`, `Data<T>`, and `List<T>` types — zero transpilation and zero runtime contract wrappers.
- **Fast Lean 4 verification kernel (`~50ms`, zero external solvers)**: classifies every obligation into **`PROVED [P]`**, **`TESTED [T]`**, **`SPARSE [T]`**, **`VACUOUS [S]`** (proved unsatisfiable), or **`REFUTED [P]`** — cleanly separating the human-reviewable **`Spec` (`[S]`)** from the stratified **Residual Checklist `Γ` (`defects`, `kernel [T]`, `env [E]`)**, and **never laundering `[T]` into `[P]`**.
- **Formally backed by [`residual-verification`](https://github.com/langify-org/residual-verification)** in Lean 4 (machine-audited: 163/163 core declarations clean of `sorryAx`, `Lean.ofReduceBool`, and custom axioms, 54/54 computability checks clean).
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
// [P] Machine-checked in Lean 4 via Layer-2 runFrameProject / frameTool / projectWitnessTool (subject to TRUST.md TCB)
// [S] Human specification surface (Spec) & proved unsatisfiable preconditions (VACUOUS [S])
// [T] Empirical testing residuals not discharged at [P] (TESTED [T] / SPARSE [T] coverage starvation)
// [E] External IO/resource handlers & outer-caller boundary obligations (--check-outer-imports)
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

// Semantic Surface Spec [S] (review once for human intent): 6 item(s) (5 contract(s), 1 effect(s))
//   - [S contract] money.debitMoney: ...
//   - [S effect] service.processOrder: Eff<"fraud" | "stock" | "gateway" | "log" | "db", ...>
//
// Residual Checklist Γ (obligations & trust boundaries outside [P]):
//   defects (must be 0 in CI): 0 item(s) (0 proved VACUOUS [S], 0 SPARSE [T])
//   [T] Kernel residuals (undischarged by frameTool): 0 item(s)
//   [E] External & outer-caller obligations: 9 total (1 statically checked, unproved)
```

## What `[P]` Proves vs. Where Boundaries, Ceilings & Leaks Remain

> See [**TRUST.md**](TRUST.md) for the full 1-page Trust Model, TCB, threat model, and outer-caller obligations.

| Proved in Lean (`[P]`) | Explicit Boundaries, Ceilings & Remaining Leaks (NOT Proved in Lean) |
| :--- | :--- |
| **2-bit abstract types (`Brand`, `Opaque`, `Secret`)**: Wrap-gate localization (`linkedProject_non_owner_zero_wrap_gates`), non-owner representation independence (`linkedProject_opaque_non_owner_rep_independence`), unconditional project/export `Secret` non-interference (`linkedProject_noninterference`, `linkedProject_export_fn_noninterference`), and `E_CAP_BRAND_RETURN` blocking `Brand`/`Opaque` returns from unverified outer capabilities/resources. | **Prover ceilings (`[T]` / `[S]` / `[E]`)**: Nonlinear arithmetic and contracts whose parameters contain `List<T>` fall back honestly to deterministic Concrete + Abstract PBT (`TESTED [T]`); PBT coverage starvation reports `SPARSE [T]` (not falsely blamed on the spec), while machine-proved unsatisfiable preconditions report `VACUOUS [S]`. |
| **Finite-domain & modular linear contracts (`Refined<T, _Ens, _Req?>`)**: Exhaustive finite-domain discharge (`boolean`, string-literal enums, FSM unions) and per-claim selective linear-arithmetic / string-equality discharge via Layer-2 **`runFrameProject` / `frameTool` / `verifiedPipelineTool`** (`arithSelectivePrefix_contracts_hold`, zero external solvers, machine-checked non-vacuity witness for `ensures`, certified `REFUTED [P]` counterexamples via `projectWitnessTool`, and `ρ`-independence transfer `LinkedProject.callOblHolds_eff` / `frameTool_callObl_eff_sound` to `Eff.do`). | **Unproved Frontend & Term seam**: [SoundTs/Frontend/](SoundTs/Frontend/) (translating TS CST → `Residual.Term` and emitting `callObls` / `.wrap` refinement checks), [snapshot.ts](packages/cli/src/snapshot.ts), and V8 execution parity are NOT proved in Lean. They are guarded by Lean leaf spell-check (`verifyLeavesSpellSource`), bit-for-bit `Lean ≡ V8` differential oracle tests ([differential.test.ts](tests/differential.test.ts), [self-host-cli.test.ts](tests/self-host-cli.test.ts)), and seeded differential + templated verdict/rejection fuzzing ([fuzz-differential.test.ts](tests/fuzz-differential.test.ts)). |
| **Cold algebraic effects (`Eff.do`, `Eff.par`, `Eff.bracket`, `Eff.forEach`)**: Static capability containment (`UsesOnly`, `effFn_usesOnly`, `effFn_exec_sound`), balanced acquire/release cleanup (`ValBalanced ∧ ValPrefixSafe`), and `Secret` non-interference across observable traces (`effFn_secret_noninterference`). | **Outer JS/TS host realm & boundaries**: Threat model assumes an intact JS realm (outer callers may be buggy or cast `as any`, not hostile prototype poisoning) and a single deduplicated `"sound-ts"` instance. `boundary(...)` validates per-slot `(name, resShape)` via `Shape.cap`/`Shape.res`/`Shape.capRecord`, and `--check-outer-imports` runs an unproved static TS AST check that non-test outer JS/TS only imports `[boundary]` exports, `Shape`s, `Secret`s, `[value]` constants, or `import type` (reported as `checked` in `residual.env`, see [TRUST.md](TRUST.md)). |
| **No evidence laundering (`[P]` / `[S]` / `[T]` / `[E]` grading) & SpecLock fiber gate**: `[T]` and `[E]` never launder into `[P]` (`linkedProject_graded_no_launder`); per-claim grading (`claims` ledger + `claimCounts` + `frameCertified`) backed by Layer-2 `runFrameProject` / `frameTool` (`runFrameProject_proved_sound`, `verifiedPipelineTool_gradedCert`) prevents unrelated `[T]` siblings from poisoning `[P]` claims while propagating callee grades across runtime and `import type` refined specs (`specDepNames`) via `Residual.Stratum.join`, enforced in CI via `--baseline` / `--write-baseline`. **`SpecLock` (`--write-lock` / `--lock-spec`)** hashes Layer-2 `extractProjectSpec` canonical de Bruijn IR (`_Req`/`_Ens`/`RefOf`, signatures, `Brand`/`Opaque`/`Secret`, `Eff` rows, plus transitive cross-module `specReferencedExports` closure) + approved `Γ.{kernel, env}`, certifying **`re-review needed: no (for locked Spec)`** strictly for all-`[P]` (`Γ.kernel == []`, backed by `linkedProject_proved_fiber_refactor_no_rereview`), honestly reporting `re-tested (not proved)` when `[T]` remains, and failing with `E_FIBER_DRIFT` on any silent spec weakening or cross-module helper laundering. | **Self-verified CLI scope**: [packages/cli/src/cli.sound.ts](packages/cli/src/cli.sound.ts) verifies CLI command dispatch, diagnostic formatting, exit code range (`0..2`), and `{fs, io, kernel}` capability containment at `PROVED [P]`, while `parseArgs` argv parsing, filesystem walk, CST snapshotting, outer-import linting, baseline & SpecLock I/O ([cli.ts](packages/cli/src/cli.ts), [snapshot.ts](packages/cli/src/snapshot.ts), [outer-imports.ts](packages/cli/src/outer-imports.ts), [baseline.ts](packages/cli/src/baseline.ts), [spec-lock.ts](packages/cli/src/spec-lock.ts)), and the Lean kernel itself remain in outer TS / Lean. |

---

## Language Constructs & Semantics

`*.sound.ts` files are plain TypeScript modules checked by a Lean 4 verification kernel (`sound-ts-kernel`) across three orthogonal pillars: 2-bit abstract-type policies, 0-byte erasable refinements/contracts, and cold algebraic effects.

| Construct | `(canIntro, canElim)` / Stratum | Semantics |
| :--- | :--- | :--- |
| **`Brand(tag, shape)`** | `(owner, all)` `[P]` | Owner wraps via `X.wrap(v)`; every module transparently reads the carrier; non-owners introduce zero wrap gates (`linkedProject_non_owner_zero_wrap_gates`). Supports companion `Refined<Infer<typeof X>, typeof inv>` invariants checked at owner `.wrap`. |
| **`Opaque(tag, shape)`** | `(owner, owner)` `[P]` | Bi-sealed ADT: ONLY owner may `X.wrap(v)` and `X.unwrap(v)`. Even inside the owner, reading the carrier requires explicit `.unwrap(v)` (matching TS phantom types). Companion `Refined<Infer<typeof X>, typeof inv>` invariants are verified at `.wrap` and assumed downstream without breaking `[P]` non-owner non-interference or representation independence (`linkedProject_opaque_non_owner_rep_independence`). |
| **`Secret(tag, shape)`** | `(none, none)` `[P]` | Unowned reader-free negative seal: neither introducible nor eliminable inside `*.sound.ts`; `conceal`/`reveal` exist only in outer JS/TS. Unconditional project-level and per-export non-interference across all modules (`linkedProject_noninterference`, `linkedProject_export_fn_noninterference`), even when `Brand` and `Opaque` coexist. |
| **`Refined<T, _Ens, _Req?>`** | 0-byte erasable type mark `[P]` / `[S]` / `[T]` | Stripped completely by Node 26 `erasableSyntaxOnly` (0 runtime bytes). Unifies value/record/Opaque refinements (Σ-types) and function post/pre-conditions (Π-types, including precondition-only `Refined<Fn, undefined, typeof pre>` and `boundary` functions). Emits `ensures`, `callRequires`, and `refinement` obligations (0 obligations on already-refined flows or `if (pred(x))` narrowing), checked by Layer-2 `runFrameProject` / `frameTool` (`PROVED [P]` / `REFUTED [P]` / proved `VACUOUS [S]` via finite enumeration or `arithProveUnsatEnsuresWithTable`, with machine-checked non-vacuity witness for `ensures`), per-parameter-pool Concrete PBT + `projectWitnessTool` (`SPARSE [T]` if `< minValid` samples), and `[P]`-parametric Abstract Mode (`ABSTRACT_FAIL` / `TESTED [T]`). |
| **`Shape` Constants, `InferShape<typeof S>`, & `Shape.safeParse`** | Single-source-of-truth validation `[P]` | Named `Shape` constants (`Shape.str`, `Shape.big`, `Shape.bool`, `Shape.literal`, `Shape.enum`, `Shape.enumUnion`, `Shape.flags`, `Shape.opt`, `Shape.list`, `Shape.record`, `Shape.union`, `Shape.refined`, `Shape.secret`) share one runtime descriptor across modules, `Brand`/`Opaque`, `boundary(...)`, `InferShape<typeof S>` types, and outer-only `Shape.safeParse(shape, input)` (returning `{ ok: true, value }` deep-frozen or `{ ok: false, error }` with redacted value-free diagnostics). Validates, deep-clones, and deep-freezes untrusted outer JS inputs once at `boundary(...)` entrypoints (`E_BOUNDARY_UNREFINED_SHAPE` blocks unrefined shapes paired with refined parameters). Singleton string literals (`"app"` / `Shape.literal("app")`), composed `Shape.enumUnion(A, B, ...)`, finite authorization flag records `Shape.flags(EnumShape)`, and tagged unions erase tightly to `RTy.sum`/`RTy.prod` so finite state machines and MCP-style flag policies discharge exhaustively at `PROVED [P]` via upstream `RTy.enumFinite?`. |
| **`List<T>` & Sequence/String Primitives** | 0-byte erasable `readonly T[]` `[P]` / `[T]` | `List<T>` (and `readonly T[]` / `Data<{ items: T[] }>`) lowers to `RTy.list` with total structural combinators: `.map`, `.filter`, CPS-`foldl` `.reduce`, `.some`, `.every`, strictly primitive-only `.includes` (allowing `string`, `bigint`, `boolean`, string-literal enums, and transparent `Brand` over them; rejecting records/unions/lists/`Opaque`/`Secret`/optional elements to preserve `Lean ≡ V8` equality), `BigInt(xs.length)` (and `xs.length > 0` / comparisons), `s.startsWith(prefix)`, `Shape.list(elem)` boundary quarantine (rejecting sparse/cyclic/subclass/extra-property arrays), and sequential fail-fast `Eff.forEach(items, fn)`. Pure scalar-parameter functions returning lists still discharge at `[P]`; contracts with `List<T>` parameters fall back honestly to Concrete + Abstract PBT (`TESTED [T]`). |
| **`Data<T>`, Record Sugar & Exhaustive `switch`** | 0-byte erasable sugar `[P]` | `Data<T>` recursively marks plain records/unions/arrays `readonly` (eliminating per-field `readonly` noise while preserving `Brand`/`Opaque`/`Secret`/`Eff`/`Resource` phantom markers and functions). Supports standalone singleton-tagged records coercing seamlessly into discriminated union variants (zero `as` casts), plain-record-only `{ ...rec, field: val }` spread (rejecting `Brand`/`Opaque`/`Secret`/union/list/optional to preserve nominal sealing), path-narrowed ternary type synthesis, static string-literal bracket access (`flags["docs:read"]`), and exhaustive `switch` over union tags, string-literal enums (with stacked labels), and plain `string` (accepting an unreachable trailing `break;` after a terminating `switch`/`if` for `eslint`/`oxlint` `no-fallthrough` compatibility). |
| **`Eff<Cap, A>`, `Capability`, `Resource`, `Eff.do`, `Eff.forEach`** | Cold algebraic effects `[P]` | Cold descriptor tree (`WeakMap` vault; `Eff.do(function* () { yield* ... })` incl. unit-valued `if`/`if-else` join points with strict scope hygiene, `Eff.pure`, `Eff.fail`, `Eff.bind`, `Eff.par`, `Eff.bracket`, `Eff.forEach`; outer-TS-only `Eff.capability(name, resShape, handler)`, `Eff.resource(name, handleShape, acquire, release)`, `Eff.run`, `Eff.runTraced`). Quarantines & deep-freezes inbound capability/resource values via `Shape` (turning invalid responses into clean `{ kind: "err" }` outcomes without calling `release` on bad handles) and deep-freezes `Eff.run`/`Eff.runTraced` outputs. Supports `boundary([DataShapes..., CapShapes...], (data..., caps...): Eff<...>)` with per-slot `(name, resShape)` enforcement via `Shape.cap`/`Shape.res`/`Shape.capRecord` (rejecting swapped caps, weaker `resShape`s, forged raw functions, and `Brand`/`Opaque` returns via `E_CAP_BRAND_RETURN`), and statically enforces capability-row containment (`UsesOnly`, `E_UNDECLARED_CAP`), balanced bracket acquire/release (`ValBalanced ∧ ValPrefixSafe`), purity separation (`E_EFF_IN_PURE`, `E_EFF_IN_PRED`), and `[P]` Secret non-interference across observable traces (`effFn_secret_noninterference`). Function-level `_Ens` lives on pure functions (Functional Core), while `Eff` functions certify return-type Σ-refinements `Eff<Cap, Refined<R, inv>>` and inner pure `CallObl`s via `Verify.Frame`. |

## Architecture & Repository Layout

```text
sound-ts/
├── Toolkit/               # Layer 0: TS-agnostic reusable verification toolkit (Init + Residual + Toolkit only; ZERO SoundTs)
│   ├── Grade.lean         # GradedCert, checklistStratum, no-launder lemmas (Algebra-only)
│   ├── Transport.lean     # ρ-independence SemTy/Term transport & parametricity lemmas (Effect-free)
│   ├── Obligation.lean    # PathFrame, ScopedObl, finite-domain & path-guard discharger combinators
│   ├── ValEff.lean        # Value-carrying algebraic effect tree (ValEff, ValExec, ValBalanced, ValPrefixSafe, Secret NI)
│   └── SymExec.lean       # Linear-arithmetic & string-equality symbolic execution engine (SymVal, SymDAGTable, symEvalPath)
├── SoundTs/
│   ├── Model/             # Layer 1: Pure verification core (Init + Residual + Toolkit + SoundTs.Model only)
│   │   ├── Prim.lean      # TsBase / TsLit / TsOp / tsPrimSig (incl. strStartsWith)
│   │   ├── Types.lean     # BaseTy (incl. strEnum, discriminated union, List<T>) / DataTy / FnSig, BrandMode, 2-bit projectPol (isolated from Contract & Effect)
│   │   ├── Contract.lean  # PredRef, RefBaseTy / RefDataTy / RefParams (Residual.RefTy bridge), ExportContract, ModObl, CallObl, ModContractInfo (incl. specDepNames)
│   │   ├── Effect.lean    # TsVal / TsEff (Toolkit.ValEff), EffSlot, valEffForEach, EffFnDecl, computable evalEff/runScripted, [P] capability & bracket-conservation theorems
│   │   ├── Project.lean   # ModSurfaceMeta, TypedMod, LinkedProject, computable evalMod/evalDepEnv/evalEffMod/evalDepEnvEff, ProjectObl, localWrapGates
│   │   └── Cert.lean      # Pure metatheorems only: 2-bit NI/ADT theorems, linked/graded contract certs, CallObl-in-Eff ρ-transport (`callOblHolds_eff`), & [P] effFn_secret_noninterference
│   ├── Verify/            # Layer 2: Trusted exact dischargers & theorem-backed witness verifier (Init + Residual + Toolkit + Model + Verify only)
│   │   ├── Discharge.lean # Exact [P] finite-domain & syntactic discharger (`dischargeEnsures`, `dischargeCall`)
│   │   ├── SymPrim.lean   # `tsSymPrimSig`, `ProjectSymTable`, `RefParams` symbolic encoder, Selective Symbolic Contract Cut (`buildSelectiveSymTablePrefix`)
│   │   ├── Frame.lean     # Unified Layer-2 selective-frame prover & pipeline (`runFrameProject`, `frameTool`, `verifiedPipelineTool`, `arithProveUnsatEnsuresWithTable`, `frameTool_callObl_eff_sound`)
│   │   ├── FiberLock.lean # Canonical de Bruijn `ProjectSpec` extractor & `Residual.SpecGraph.fiber_refactor_no_rereview` instantiation (`projectSpecExtractor`, `linkedProject_proved_fiber_refactor_no_rereview`)
│   │   └── Witness.lean   # checkProjectWitness, checkScopedWitness, checkCallWitness, checkProjectOblWitness, projectWitnessTool
│   ├── Ts/                # SoundTS-agnostic TypeScript CST SDK (Lean.Data.Json only)
│   │   └── Cst.lean       # TsProjectSnapshot decoder + pure Lean verifyLeavesSpellSource
│   ├── Frontend/          # Pure, total CST -> Ir -> LinkedProject pipeline (zero partial def / Verify / IO; NOT proved in Lean)
│   │   ├── Ir.lean        # Init-only pure syntax IR (zero Json/Ts/Model/Residual)
│   │   ├── Extract.lean   # Exhaustive CST -> Ir extractor (SoundTs.Ts.Cst + Ir only)
│   │   ├── TypeRes.lean   # Pure (Effect-free) unified Type & Shape resolver (`ShapeInfo`, `InferShape`, `RefDataTy`, `literal`/`enumUnion`/`flags`)
│   │   ├── Typing.lean    # Pure (Effect-free) typing context `Ctx`, `LetChain`, indexed `RefTerm`, single `coerceRefTerm` funnel
│   │   ├── Narrow.lean    # Pure (Effect-free) union/enum/optional/predicate narrowing, `BranchAlgebra`, `CallbackScope`
│   │   ├── EffCtx.lean    # Effect-specific resolvers (`CapRow`, `Capability`, `Resource`, `Eff`), `EffVarCtx`, `EffTermRes`, `effBranchAlg`
│   │   ├── ElabExpr.lean  # Pure (Effect-free) bidirectional `RefTerm` expression & statement elaborator
│   │   ├── ElabEff.lean   # One-way algebraic effect elaborator (`Eff.do`, `Eff.par`, `Eff.bracket`, `Eff.forEach`, capabilities & resources)
│   │   └── Elaborate.lean # 2-pass Ir -> LinkedProject driver with companion ordering & `ModContractInfo.SoundPerExport` proofs
│   └── Cli/               # Layer 3: Untrusted proposer, manifest renderer, Term-seam oracle, JSON kernel entrypoint
│       ├── Pbt.lean       # SplitMix64 PRNG, project-wide scraper, typed boundary + random generators, counterexample pretty-printer
│       ├── Check.lean     # Direct caller of Layer-2 `runFrameProject` + `projectWitnessTool`, Stage-2 `[T]` fallback, Concrete + Abstract PBT, per-claim & module DAG Stratum.join grading
│       ├── Manifest.lean  # Deterministic IR, per-claim ledger, separate Spec [S] & Residual Checklist Γ renderer
│       ├── Oracle.lean    # Term-seam, Non-Interference & Effect (`runScriptedValEff`) differential oracle (imports `Model.Project` only, never `Model.Cert`)
│       └── Main.lean      # sound-ts-kernel CLI binary (`version`, `check`, `eval`, `runEff`)
├── scripts/
│   ├── audit_model.lean   # Machine-checked .olean layer-boundary (9 rule groups / 25 closures), computability (60/60), and axiom (175/175) audit
│   └── package-kernel.mjs # Zero-dep ESM packager & `--verify` handshake checker for `@sound-ts/kernel-<os>-<arch>` binaries
├── packages/
│   ├── sound-ts/          # Single zero-dependency runtime file (`Shape` incl. `literal`/`enumUnion`/`flags`/`cap`/`res`/`capRecord`/`safeParse`, `Refined`, `Data`, `List`, `Brand`, `Opaque`, `Secret`, `boundary`, cold `Eff`/`Capability`/`Resource`)
│   └── cli/               # `@sound-ts/cli`: CST snapshotter (`snapshot.ts`), outer-import enforcer (`outer-imports.ts`), grade-baseline ratchet (`baseline.ts`), SpecLock fiber gate (`spec-lock.ts`), ESLint/oxlint preset (`@sound-ts/cli/eslint`), self-verified CLI core (`cli.sound.ts`, PROVED [P]), and outer Node/kernel bridge (`cli.ts`)
├── examples/
│   └── order-flow/        # End-to-end Direct-Exec mini-app (`state`/`money`/`auth`/`checkout`/`service` — all 16/16 PROVED [P], `demo.ts`)
├── TRUST.md               # 1-page Trust Model, TCB, threat model, and outer-caller obligations
├── CONTRIBUTING.md        # Contributor setup, formal audit rules, fuzzing, and version-locked release guide
└── tests/                 # 132 tests across 18 suites: kernel soundness/CST, refinements & contracts, unions/enums, lists, algebraic effects, runtime hardening, OSS packaging, kernel binary packaging (`kernel-packaging.test.ts`), outer-import enforcement, per-claim grading & baseline ratchet (`claims-baseline.test.ts`), SpecLock fiber gate & multi-module CallObl audit (`spec-lock.test.ts`), Wave 4 ergonomics & ESLint preset (`wave4-ergonomics.test.ts`), order-flow, self-hosted CLI, Lean≡V8 differential oracle, and seeded differential + verdict/rejection fuzzer (`fuzz-differential.test.ts`)
```

## Core Design Principles

1. **Direct-Exec Stateless Runtime ([index.ts](packages/sound-ts/src/index.ts))**: Single zero-dependency file, zero global tag registries, zero runtime contract wrappers. `Refined<T, _Ens, _Req?>`, `Data<T>`, and `List<T>` are pure 0-byte TypeScript type helpers stripped completely by Node 26 `erasableSyntaxOnly`. `Brand.wrap`, `Opaque.wrap`, `Opaque.unwrap`, and `Secret` have zero runtime cost. `boundary(argShapes, fn)` validates (including `Shape.refined`, `Shape.enum`, and `Shape.list` once at entry), deep-clones, and deep-freezes all incoming data arguments and its return value.
2. **Agnostic TS CST Snapshotter + Lean Leaf Spell-Check**: [snapshot.ts](packages/cli/src/snapshot.ts) uses only `ts.createSourceFile` (no `ts.Program`, no `ts.TypeChecker`, zero SoundTS logic) to emit a canonical CST alongside exact raw source text. In Lean, [Cst.lean](SoundTs/Ts/Cst.lean) (`verifyLeavesSpellSource`) checks that CST leaves spell the raw source modulo whitespace/comments, and [Extract.lean](SoundTs/Frontend/Extract.lean) exhaustively matches every CST child list into [Ir.lean](SoundTs/Frontend/Ir.lean).
3. **Unified 2-Bit Policy (`projectPol`) & Erasure-Invisible Refinements/Effects**: `RTy.box` carries no polarity flag; `Types.lean` imports neither `Contract.lean` nor `Effect.lean` (enforced by Audit Rule 1b), and `TypeRes`/`Typing`/`Narrow`/`ElabExpr` never import `Effect.lean`, keeping refinements, contracts, and algebraic effects 100% orthogonal to 2-bit abstract types (`RefBaseTy.top_subtyping_orthogonal`). [Elaborate.lean](SoundTs/Frontend/Elaborate.lean) enforces cycle-free predicate ordering, emits Refinement Intro `CallObl`s only for newly required predicates (0 obligations when already guaranteed or narrowed via `if (pred(x))`), proves `ModContractInfo.SoundPerExport body` structurally without `sorry`, and elaborates `Eff.do`/`Eff.par`/`Eff.bracket`/`Eff.forEach` into `EffFnDecl` without touching `Verify/Frame.lean`.
4. **Exhaustive Finite-Domain + Per-Claim Selective Assume–Guarantee Symbolic Contract Cut `[P]` Discharge & Concrete/Abstract PBT**: [Check.lean](SoundTs/Cli/Check.lean) invokes Layer 2's $O(N)$ **`runFrameProject`** directly (proved equal to `frameTool` by `runFrameProject_getElem?_eq_evalFrameObl` / `runFrameProject_proved_sound`, combining `Verify.Discharge.{dischargeEnsures, dischargeCall}` and **Per-Claim Selective Symbolic Contract Cut** `buildSelectiveSymTablePrefix` / `arithSelectivePrefix_contracts_hold` / `arithProveUnsatEnsuresWithTable` with machine-checked non-vacuity witnesses for `ensures` and zero external solvers), and for `.residual` obligations (nonlinear or `List<T>`-parameterized) falls back honestly to Layer-3 Stage-2 `[T]` promotion, project-wide literal scraping, Concrete PBT backed by `projectWitnessTool` (`SPARSE [T]` when `< minValid` distinct samples), and `[P]`-parametric Abstract Mode, propagating per-claim and module grades via `Residual.Stratum.join`.
5. **Machine-Checked Layer Boundaries & Axiom Audit ([audit_model.lean](scripts/audit_model.lean))**: Run automatically by `pnpm run test:formal`. The 25 `.olean` transitive-import checks (`trustLevel := 0`, 9 rule groups) act as an architecture lint; **`Lean.collectAxioms`** is the soundness check confirming zero `sorryAx`, `Lean.ofReduceBool`, or custom axioms across all 175 core Model + Verify declarations, alongside 60/60 computability checks.
6. **Term-Seam, Effect, Non-Interference Differential Oracle & Fuzzer ([differential.test.ts](tests/differential.test.ts), [fuzz-differential.test.ts](tests/fuzz-differential.test.ts), [self-host-cli.test.ts](tests/self-host-cli.test.ts))**: Verifies Node 26 `module.stripTypeScriptTypes(..., { mode: "strip" })`, imports the exact checked `*.sound.ts` files directly in V8, and cross-checks computable Lean `LinkedProject.eval` and `EffFnDecl.runScripted` (`runScriptedValEff`) bit-for-bit against Node 26 V8 execution and `Eff.runTraced` across `Brand`, `Opaque`, `Secret`, `Refined`, `List<T>`, `boundary`, `Shape.refined`, `Shape.enum`, `Shape.enumUnion`, `Shape.flags`, discriminated unions, `Eff.do`/`Eff.par`/`Eff.bracket`/`Eff.forEach`, and Secret non-interference (plus seeded random program differential fuzzing and host-hardening tests in [entry-runtime.test.ts](tests/entry-runtime.test.ts)).

## Quick Start

```bash
# Build pure Lean verification model (`SoundTs.Model.Cert`), full kernel binary, and run 9-rule (25-closure) + 60-computability + 175-axiom audit
nix develop --command pnpm run test:formal

# Typecheck all 4 TS packages/examples and run all 132 tests across 18 suites
nix develop --command pnpm run test:ts

# Run seeded program-level Lean ≡ V8 differential fuzzer (tune via SOUND_TS_FUZZ_SEED / SOUND_TS_FUZZ_PURE / SOUND_TS_FUZZ_EFF)
nix develop --command pnpm run fuzz:differential

# Run everything (formal + TS)
nix develop --command pnpm run test

# Run the Direct-Exec order-flow example on Node 26
nix develop --command node examples/order-flow/demo.ts

# Verify the order-flow example (5 modules, 16/16 PROVED [P]) + enforce outer-import boundaries
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports

# Write / enforce a CI per-claim grade baseline (blocks [P] -> [T]/[E] regressions)
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --write-baseline .sound-ts-baseline.json
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --baseline .sound-ts-baseline.json

# Write / enforce a CI SpecLock fiber gate (certifies `re-review needed: no` on body refactors; blocks silent spec weakening with E_FIBER_DRIFT)
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports --write-lock .sound-ts-spec.lock.json
nix develop --command node packages/cli/dist/cli.js check examples/order-flow --check-outer-imports --lock-spec .sound-ts-spec.lock.json

# Self-verify SoundTS's own CLI core (module cli, PROVED [P]) + enforce outer-import boundaries
nix develop --command node packages/cli/dist/cli.js check packages/cli/src --check-outer-imports
```

### ESLint / oxlint Integration

Import the official flat-config entry from `@sound-ts/cli/eslint` to silence false-positive `no-unused-vars` on private `Refined` predicates (`*Ens`, `*Req`, `is*`) and AST-only `no-fallthrough` on `*.sound.ts` files (where exhaustiveness and fallthrough are enforced strictly by the SoundTS kernel):

```ts
// eslint.config.mjs
import { soundTsEslintConfig } from "@sound-ts/cli/eslint";
export default [/* ...your configs... */, soundTsEslintConfig];
// oxlint users can also import `SOUND_TS_OXLINT_OVERRIDE` from "@sound-ts/cli/eslint".
```

## License

[MIT](LICENSE)
