// Phase 2: SpecLock (`--lock-spec` / `--write-lock`) & Multi-Module CallObl Audit Tests
// Verifies end-to-end fiber-preserving refactors (`re-review needed: no`, backed by
// `SoundTs.linkedProject_proved_fiber_refactor_no_rereview`), catches every silent spec-weakening
// attack (`E_FIBER_DRIFT`, `re-review needed: yes`), and tests cross-module `CallObl` emission
// across all pure & `Eff` control-flow constructs.

import * as assert from "node:assert/strict";
import * as fs from "node:fs";
import * as path from "node:path";
import { describe, it } from "node:test";
import {
  SPEC_LOCK_SCHEMA_VERSION,
  buildSpecLock,
  checkSources,
  compareSpecLock,
  formatSpecLock,
  parseSpecLock,
  prettyCanonicalRef,
  prettyCanonicalTerm,
  prettyCanonicalType,
  type KernelCheckResult,
} from "@sound-ts/cli";
import {
  REPO_ROOT,
  makeTempDir,
  runCliSubprocess,
  withTempProject as withTempDirProject,
} from "./helpers.ts";

const ORDER_FLOW_DIR = path.join(REPO_ROOT, "examples/order-flow");

function withTempProject(
  files: Readonly<Record<string, string>>,
  fn: (dir: string) => void,
): void {
  withTempDirProject("sound-ts-speclock-", files, fn);
}

const BASE_MONEY_TS = `
import { Opaque, Shape, type Infer, type InferShape, type Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;

export const Money = Opaque("Money", Shape.big);
const isMoney = (m: Infer<typeof Money>): boolean =>
  Money.unwrap(m) >= 0n && Money.unwrap(m) <= 1000000n;
export type Money = Refined<Infer<typeof Money>, typeof isMoney>;

export function mkMoney(cents: NonNeg): Money {
  return cents <= 1000000n ? Money.wrap(cents) : Money.wrap(1000000n);
}

export function getCents(m: Money): NonNeg {
  return Money.unwrap(m);
}

export function isWithinCap(n: bigint): boolean {
  return n <= 1000000n;
}

const addReq = (a: Money, b: Money): boolean =>
  Money.unwrap(a) + Money.unwrap(b) <= 1000000n;

const addEns = (a: Money, b: Money, res: Money): boolean =>
  Money.unwrap(res) === Money.unwrap(a) + Money.unwrap(b);

export const addMoney: Refined<(a: Money, b: Money) => Money, typeof addEns, typeof addReq> = (
  a,
  b,
) => Money.wrap(Money.unwrap(a) + Money.unwrap(b));
`;

const BASE_SERVICE_TS = `
import { Eff, Shape, boundary, type Capability, type Refined } from "sound-ts";
import {
  addMoney,
  getCents,
  isWithinCap,
  mkMoney,
  type Money,
  type NonNeg,
} from "./money.sound.ts";

const isPositive = (n: bigint): boolean => n > 0n && n <= 1000n;
export type Pos = Refined<bigint, typeof isPositive>;

const feeFloor = (n: bigint): boolean => n >= 1n;

const chargeReq = (base: Money, fee: Pos): boolean => getCents(base) + fee <= 1000000n;

const chargeEns = (base: Money, fee: Pos, total: Money): boolean =>
  feeFloor(getCents(total)) &&
  isWithinCap(getCents(total)) &&
  getCents(total) === getCents(base) + fee;

export const chargeTotal: Refined<
  (base: Money, fee: Pos) => Money,
  typeof chargeEns,
  typeof chargeReq
> = (base, fee) => addMoney(base, mkMoney(fee));

export const ChargeAckShape = Shape.refined(Shape.big, isPositive);

export const submitCharge = boundary(
  [Shape.refined(Shape.big, isPositive), Shape.cap("pay", ChargeAckShape)],
  (fee: Pos, pay: Capability<"pay", bigint, Pos>): Eff<"pay", Pos> =>
    Eff.do(function* () {
      const m = chargeTotal(mkMoney(0n), fee);
      const ack = yield* pay(getCents(m));
      return ack;
    }),
);
`;

describe("Phase 2: SpecLock (--lock-spec / --write-lock) & Multi-Module CallObl Audit", () => {
  it("1. Fiber-preserving body refactor (helpers, local vars, alpha-renamed preds, Eff body rewrite) passes --lock-spec with re-review needed: no", () => {
    withTempProject(
      {
        "money.sound.ts": BASE_MONEY_TS,
        "service.sound.ts": BASE_SERVICE_TS,
      },
      (dir) => {
        const lockPath = path.join(dir, "spec.lock.json");
        const writeRes = runCliSubprocess(["check", dir, "--write-lock", lockPath]);
        assert.equal(writeRes.status, 0, writeRes.stderr);
        assert.ok(fs.existsSync(lockPath));

        const lock = parseSpecLock(fs.readFileSync(lockPath, "utf8"), lockPath);
        assert.equal(lock.schemaVersion, SPEC_LOCK_SCHEMA_VERSION);
        assert.deepEqual(lock.residual.kernel, []);
        assert.ok(lock.residual.env.includes("capability:pay"));
        assert.equal(formatSpecLock(lock), fs.readFileSync(lockPath, "utf8"));

        // Refactor internal implementation bodies, extract private helpers, and alpha-rename
        // predicate parameter names while preserving the exact elaborated Spec fiber!
        const refactoredMoney = `
import { Opaque, Shape, type Infer, type InferShape, type Refined } from "sound-ts";

export const isNonNeg = (value: bigint): boolean => value >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;

export const Money = Opaque("Money", Shape.big);
const isMoney = (amount: Infer<typeof Money>): boolean =>
  Money.unwrap(amount) >= 0n && Money.unwrap(amount) <= 1000000n;
export type Money = Refined<Infer<typeof Money>, typeof isMoney>;

function internalSum(x: bigint, y: bigint): bigint {
  const first = x;
  const second = y;
  return first + second;
}

export function mkMoney(cents: NonNeg): Money {
  const capped = cents <= 1000000n ? cents : 1000000n;
  return Money.wrap(capped);
}

export function getCents(m: Money): NonNeg {
  const raw = Money.unwrap(m);
  return raw;
}

export function isWithinCap(value: bigint): boolean {
  return value <= 1000000n;
}

const addReq = (lhs: Money, rhs: Money): boolean =>
  Money.unwrap(lhs) + Money.unwrap(rhs) <= 1000000n;

const addEns = (lhs: Money, rhs: Money, out: Money): boolean =>
  Money.unwrap(out) === Money.unwrap(lhs) + Money.unwrap(rhs);

export const addMoney: Refined<(a: Money, b: Money) => Money, typeof addEns, typeof addReq> = (
  a,
  b,
) => {
  const total = internalSum(Money.unwrap(a), Money.unwrap(b));
  return Money.wrap(total);
};
`;
        const refactoredService = `
import { Eff, Shape, boundary, type Capability, type Refined } from "sound-ts";
import {
  addMoney,
  getCents,
  isWithinCap,
  mkMoney,
  type Money,
  type NonNeg,
} from "./money.sound.ts";

const isPositive = (k: bigint): boolean => k > 0n && k <= 1000n;
export type Pos = Refined<bigint, typeof isPositive>;

// New private helper placed ABOVE chargeReq/chargeEns to verify dead-let pruning keeps Spec unchanged!
function wrapFee(fee: Pos): Money {
  return mkMoney(fee);
}

const feeFloor = (v: bigint): boolean => v >= 1n;

const chargeReq = (b: Money, f: Pos): boolean => getCents(b) + f <= 1000000n;

const chargeEns = (b: Money, f: Pos, t: Money): boolean =>
  feeFloor(getCents(t)) && isWithinCap(getCents(t)) && getCents(t) === getCents(b) + f;

export const chargeTotal: Refined<
  (base: Money, fee: Pos) => Money,
  typeof chargeEns,
  typeof chargeReq
> = (base, fee) => {
  const feeMoney = wrapFee(fee);
  return addMoney(base, feeMoney);
};

export const ChargeAckShape = Shape.refined(Shape.big, isPositive);

export const submitCharge = boundary(
  [Shape.refined(Shape.big, isPositive), Shape.cap("pay", ChargeAckShape)],
  (fee: Pos, pay: Capability<"pay", bigint, Pos>): Eff<"pay", Pos> =>
    Eff.do(function* () {
      const zero = mkMoney(0n);
      const total = chargeTotal(zero, fee);
      const cents = getCents(total);
      const ack = yield* pay(cents);
      return ack;
    }),
);
`;
        fs.writeFileSync(path.join(dir, "money.sound.ts"), refactoredMoney, "utf8");
        fs.writeFileSync(path.join(dir, "service.sound.ts"), refactoredService, "utf8");

        const textRes = runCliSubprocess(["check", dir, "--lock-spec", lockPath]);
        assert.equal(textRes.status, 0, textRes.stderr);
        assert.match(textRes.stdout, /SpecLock: re-review needed: no \(for locked Spec/);
        assert.match(textRes.stdout, /linkedProject_proved_fiber_refactor_no_rereview/);
        assert.match(textRes.stdout, /unspecified behavior & Eff call counts remain outside Spec/);

        const jsonRes = runCliSubprocess(["check", dir, "--json", "--lock-spec", lockPath]);
        assert.equal(jsonRes.status, 0, jsonRes.stderr);
        const parsed = JSON.parse(jsonRes.stdout) as KernelCheckResult;
        assert.equal(parsed.ok, true);
        if (parsed.ok) {
          assert.ok(parsed.specLock);
          assert.equal(parsed.specLock.ok, true);
          assert.equal(parsed.specLock.status, "proved");
          assert.equal(parsed.specLock.reReviewNeeded, false);
          assert.equal(parsed.specLock.theorem, "linkedProject_proved_fiber_refactor_no_rereview");
          assert.equal(parsed.specLock.projectSpecHash, lock.projectSpecHash);
        }
      },
    );
  });

  it("2. Catches EVERY silent spec-weakening attack with E_FIBER_DRIFT (re-review needed: yes)", () => {
    withTempProject(
      {
        "money.sound.ts": BASE_MONEY_TS,
        "service.sound.ts": BASE_SERVICE_TS,
      },
      (dir) => {
        const lockPath = path.join(dir, "spec.lock.json");
        const init = runCliSubprocess(["check", dir, "--write-lock", lockPath]);
        assert.equal(init.status, 0, init.stderr);

        const assertDrift = (
          label: string,
          fileRel: string,
          mutated: string,
          expectedPattern: RegExp,
        ) => {
          const full = path.join(dir, fileRel);
          const original = fs.readFileSync(full, "utf8");
          try {
            fs.writeFileSync(full, mutated, "utf8");
            const res = runCliSubprocess(["check", dir, "--json", "--lock-spec", lockPath]);
            assert.equal(res.status, 1, `${label}: expected exit 1, got ${res.status}`);
            const parsed = JSON.parse(res.stdout) as KernelCheckResult;
            assert.equal(parsed.ok, false, `${label}: expected ok=false`);
            if (!parsed.ok) {
              assert.ok(parsed.specLock, `${label}: missing specLock report`);
              assert.equal(parsed.specLock.reReviewNeeded, true, `${label}: reReviewNeeded must be true`);
              assert.ok(
                parsed.diagnostics?.some(
                  (d) => d.code === "E_FIBER_DRIFT" && expectedPattern.test(d.message),
                ),
                `${label}: expected E_FIBER_DRIFT matching ${expectedPattern}, got ${JSON.stringify(parsed.diagnostics)}`,
              );
            }
          } finally {
            fs.writeFileSync(full, original, "utf8");
          }
        };

        // Attack A: Silently weaken _Ens to `() => true` (still PROVED [P] under --baseline!)
        assertDrift(
          "Attack A (weaken _Ens to true)",
          "money.sound.ts",
          BASE_MONEY_TS.replace(
            "Money.unwrap(res) === Money.unwrap(a) + Money.unwrap(b)",
            "true",
          ),
          /contract 'addMoney' changed \(ensures IR\)/,
        );

        // Attack B: Helper-laundering inside _Ens (leave chargeEns text untouched, weaken feeFloor!)
        assertDrift(
          "Attack B (helper-launder inside _Ens)",
          "service.sound.ts",
          BASE_SERVICE_TS.replace("const feeFloor = (n: bigint): boolean => n >= 1n;", "const feeFloor = (_n: bigint): boolean => true;"),
          /contract 'chargeTotal' changed \(ensures IR\)/,
        );

        // Attack C: Silently weaken Opaque companion invariant `isMoney` (dropping upper bound, still PROVED [P]!)
        assertDrift(
          "Attack C (weaken Opaque companion invariant)",
          "money.sound.ts",
          BASE_MONEY_TS.replace(
            "Money.unwrap(m) >= 0n && Money.unwrap(m) <= 1000000n",
            "Money.unwrap(m) >= 0n",
          ),
          /RefOf IR/,
        );

        // Attack D: Silently drop return refinement on pure export `getCents: NonNeg -> bigint`
        assertDrift(
          "Attack D (drop pure return RefOf)",
          "money.sound.ts",
          BASE_MONEY_TS.replace("export function getCents(m: Money): NonNeg {", "export function getCents(m: Money): bigint {"),
          /contract 'getCents'/,
        );

        // Attack E: Silently drop return refinement on Eff export `Eff<"pay", Pos> -> Eff<"pay", bigint>`
        assertDrift(
          "Attack E (drop Eff return RefOf)",
          "service.sound.ts",
          BASE_SERVICE_TS.replace(
            '(fee: Pos, pay: Capability<"pay", bigint, Pos>): Eff<"pay", Pos> =>',
            '(fee: Pos, pay: Capability<"pay", bigint, Pos>): Eff<"pay", bigint> =>',
          ),
          /effect 'submitCharge' changed \(return type\/RefOf\)/,
        );

        // Attack F: Add an unapproved external capability to Eff row
        assertDrift(
          "Attack F (add Eff capability)",
          "service.sound.ts",
          BASE_SERVICE_TS.replace(
            `  [Shape.refined(Shape.big, isPositive), Shape.cap("pay", ChargeAckShape)],
  (fee: Pos, pay: Capability<"pay", bigint, Pos>): Eff<"pay", Pos> =>`,
            `  [Shape.refined(Shape.big, isPositive), Shape.cap("pay", ChargeAckShape), Shape.cap("audit", Shape.str)],
  (fee: Pos, pay: Capability<"pay", bigint, Pos>, _audit: Capability<"audit", string, string>): Eff<"pay" | "audit", Pos> =>`,
          ),
          /allowedCaps|capability:audit/,
        );

        // Attack G: Change Opaque mode to Brand (transparent)
        assertDrift(
          "Attack G (Opaque -> Brand mode change)",
          "money.sound.ts",
          BASE_MONEY_TS.replace(
            `import { Opaque, Shape, type Infer, type InferShape, type Refined } from "sound-ts";`,
            `import { Brand, Shape, type Infer, type InferShape, type Refined } from "sound-ts";`,
          )
            .replace(`export const Money = Opaque("Money", Shape.big);`, `export const Money = Brand("Money", Shape.big);`)
            .replaceAll("Money.unwrap(", "("),
          /Brand\/Opaque/,
        );

        // Attack H (Mythos cross-module helper laundering!): weaken upstream `money.isWithinCap`
        // (called inside `service.chargeEns`) to `return true;` — every module stays 100% PROVED [P]
        // (fooling `--baseline`), yet `--lock-spec` catches it via cross-module spec closure!
        assertDrift(
          "Attack H (cross-module helper laundering on money.isWithinCap)",
          "money.sound.ts",
          BASE_MONEY_TS.replace(
            "export function isWithinCap(n: bigint): boolean {\n  return n <= 1000000n;\n}",
            "export function isWithinCap(_n: bigint): boolean {\n  return true;\n}",
          ),
          /spec-referenced export 'isWithinCap' body changed \(cross-module spec closure\)/,
        );
      },
    );

    // Attack I: Transitive 3-module cross-module helper laundering (`base -> mid -> top._Ens`):
    // weakening `base.floorCheck` to `true` stays PROVED [P] on every module, yet MUST fail
    // --lock-spec with E_FIBER_DRIFT; refactoring an UNREFERENCED sibling `base.unusedHelper`
    // MUST still pass with `re-review needed: no (for locked Spec)`.
    const baseMod = `
export function floorCheck(n: bigint): boolean {
  return n >= 1n;
}
export function unusedHelper(n: bigint): bigint {
  return n + 1n;
}
`;
    const midMod = `
import { floorCheck } from "./base.sound.ts";
export function checkCharge(n: bigint): boolean {
  return floorCheck(n);
}
`;
    const topMod = `
import type { Refined } from "sound-ts";
import { checkCharge } from "./mid.sound.ts";
const posReq = (x: bigint): boolean => x >= 1n;
const topEns = (_x: bigint, r: bigint): boolean => checkCharge(r);
export const runTop: Refined<(x: bigint) => bigint, typeof topEns, typeof posReq> = (x) => x;
`;
    withTempProject(
      {
        "base.sound.ts": baseMod,
        "mid.sound.ts": midMod,
        "top.sound.ts": topMod,
      },
      (dir) => {
        const lockPath = path.join(dir, "transitive.lock.json");
        assert.equal(runCliSubprocess(["check", dir, "--write-lock", lockPath]).status, 0);

        // Benign refactor of UNREFERENCED sibling `unusedHelper` -> still re-review needed: no!
        fs.writeFileSync(
          path.join(dir, "base.sound.ts"),
          baseMod.replace("return n + 1n;", "const k = 1n; return n + k;"),
          "utf8",
        );
        const benign = runCliSubprocess(["check", dir, "--json", "--lock-spec", lockPath]);
        assert.equal(benign.status, 0, benign.stderr);
        const benignRep = JSON.parse(benign.stdout) as KernelCheckResult;
        assert.equal(benignRep.ok, true);
        if (benignRep.ok) {
          assert.equal(benignRep.specLock?.status, "proved");
          assert.equal(benignRep.specLock?.reReviewNeeded, false);
        }

        // Cross-module transitive laundering of `base.floorCheck` -> MUST fail E_FIBER_DRIFT!
        fs.writeFileSync(
          path.join(dir, "base.sound.ts"),
          baseMod.replace("return n >= 1n;", "return true;"),
          "utf8",
        );
        const launder = runCliSubprocess(["check", dir, "--json", "--lock-spec", lockPath]);
        assert.equal(launder.status, 1, launder.stdout);
        const launderRep = JSON.parse(launder.stdout) as KernelCheckResult;
        assert.equal(launderRep.ok, false);
        if (!launderRep.ok) {
          assert.equal(launderRep.specLock?.status, "drift");
          assert.equal(launderRep.specLock?.reReviewNeeded, true);
          assert.equal(launderRep.specLock?.theorem, null);
          assert.ok(
            launderRep.diagnostics?.some(
              (d) =>
                d.code === "E_FIBER_DRIFT" &&
                d.message.includes("spec-referenced export 'floorCheck' body changed"),
            ),
            JSON.stringify(launderRep.diagnostics),
          );
        }
      },
    );
  });

  it("3. Monotonic residual shrinking ([T] -> [P]) passes --lock-spec; introducing a new [T] residual or defect fails with E_FIBER_DRIFT", () => {
    const nonlinSrc = `
import type { Refined } from "sound-ts";

const sqEns = (x: bigint, r: bigint): boolean => r >= 0n;
const sqReq = (x: bigint): boolean => x >= 0n;

export const compute: Refined<(x: bigint) => bigint, typeof sqEns, typeof sqReq> = (x) => x * x;
`;
    const linSrc = `
import type { Refined } from "sound-ts";

const sqEns = (x: bigint, r: bigint): boolean => r >= 0n;
const sqReq = (x: bigint): boolean => x >= 0n;

export const compute: Refined<(x: bigint) => bigint, typeof sqEns, typeof sqReq> = (x) => x + x;
`;
    withTempProject({ "math.sound.ts": nonlinSrc }, (dir) => {
      const lockT = path.join(dir, "t.lock.json");
      const wT = runCliSubprocess(["check", dir, "--write-lock", lockT]);
      assert.equal(wT.status, 0, wT.stderr);
      const parsedLockT = parseSpecLock(fs.readFileSync(lockT, "utf8"), lockT);
      assert.deepEqual(parsedLockT.residual.kernel, ["math.ensures:compute"]);

      // Honest [T] lock check: when [T] residuals remain, SpecLock does NOT claim `re-review needed: no`
      // and NEVER cites a Lean fiber theorem (`status: "retested"`, `reReviewNeeded: true`, `theorem: null`)!
      const stayT = runCliSubprocess(["check", dir, "--json", "--lock-spec", lockT]);
      assert.equal(stayT.status, 0, stayT.stderr);
      const stayTRep = JSON.parse(stayT.stdout) as KernelCheckResult;
      assert.equal(stayTRep.ok, true);
      if (stayTRep.ok) {
        assert.equal(stayTRep.specLock?.status, "retested");
        assert.equal(stayTRep.specLock?.reReviewNeeded, true);
        assert.equal(stayTRep.specLock?.theorem, null);
        assert.match(stayTRep.manifest, /re-tested, not formally proved/);
      }

      // Improve [T] -> [P] while preserving exact Spec fiber: Γ_new = [] ⊆ Γ_locked → upgrades to theorem-backed PROVED!
      fs.writeFileSync(path.join(dir, "math.sound.ts"), linSrc, "utf8");
      const upgrade = runCliSubprocess(["check", dir, "--json", "--lock-spec", lockT]);
      assert.equal(upgrade.status, 0, upgrade.stderr);
      const upReport = JSON.parse(upgrade.stdout) as KernelCheckResult;
      assert.equal(upReport.ok, true);
      if (upReport.ok) {
        assert.equal(upReport.specLock?.status, "proved");
        assert.equal(upReport.specLock?.reReviewNeeded, false);
        assert.equal(upReport.specLock?.theorem, "linkedProject_proved_fiber_refactor_no_rereview");
      }

      // Lock the pure [P] version, then regress body back to nonlinear [T]: Γ_new ⊈ Γ_locked → E_FIBER_DRIFT!
      const lockP = path.join(dir, "p.lock.json");
      assert.equal(runCliSubprocess(["check", dir, "--write-lock", lockP]).status, 0);
      fs.writeFileSync(path.join(dir, "math.sound.ts"), nonlinSrc, "utf8");
      const reg = runCliSubprocess(["check", dir, "--json", "--lock-spec", lockP]);
      assert.equal(reg.status, 1);
      const regReport = JSON.parse(reg.stdout) as KernelCheckResult;
      assert.equal(regReport.ok, false);
      if (!regReport.ok) {
        assert.equal(regReport.specLock?.reReviewNeeded, true);
        assert.ok(
          regReport.diagnostics?.some(
            (d) => d.code === "E_FIBER_DRIFT" && d.message.includes("math.ensures:compute"),
          ),
          JSON.stringify(regReport.diagnostics),
        );
      }
    });

    // --write-lock refuses to lock a project with a VACUOUS [S] defect
    const vacSrc = `
import type { Refined } from "sound-ts";
const badReq = (x: bigint): boolean => x > 10n && x < 5n;
const ens = (_x: bigint, r: bigint): boolean => r >= 0n;
export const bad: Refined<(x: bigint) => bigint, typeof ens, typeof badReq> = (x) => x;
`;
    withTempProject({ "vac.sound.ts": vacSrc }, (dir) => {
      const lockPath = path.join(dir, "vac.lock.json");
      const res = runCliSubprocess(["check", dir, "--json", "--write-lock", lockPath]);
      assert.equal(res.status, 1);
      assert.equal(fs.existsSync(lockPath), false);
      const parsed = JSON.parse(res.stdout) as KernelCheckResult;
      assert.equal(parsed.ok, false);
      if (!parsed.ok) {
        assert.ok(parsed.diagnostics?.some((d) => d.code === "E_FIBER_DRIFT"));
      }
    });
  });

  it("4. examples/order-flow passes --write-lock + --lock-spec --check-outer-imports with re-review needed: no", () => {
    const tmpDir = makeTempDir("sound-ts-orderflow-lock-");
    try {
      const lockPath = path.join(tmpDir, "order-flow.lock.json");
      const w = runCliSubprocess([
        "check",
        ORDER_FLOW_DIR,
        "--check-outer-imports",
        "--write-lock",
        lockPath,
      ]);
      assert.equal(w.status, 0, w.stderr);

      const v = runCliSubprocess([
        "check",
        ORDER_FLOW_DIR,
        "--check-outer-imports",
        "--json",
        "--lock-spec",
        lockPath,
      ]);
      assert.equal(v.status, 0, v.stderr);
      const report = JSON.parse(v.stdout) as KernelCheckResult;
      assert.equal(report.ok, true);
      if (report.ok) {
        assert.equal(report.residual.counts.defects, 0);
        assert.equal(report.residual.counts.kernel, 0);
        assert.equal(report.specLock?.ok, true);
        assert.equal(report.specLock?.reReviewNeeded, false);
        assert.equal(report.specLock?.theorem, "linkedProject_proved_fiber_refactor_no_rereview");
        assert.match(report.manifest, /SpecLock: re-review needed: no/);
      }
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  it("5. Multi-module CallObl emission audit: never drops callRequires across ternary, switch, &&, spread, List, Eff.do unit-if, Eff.par, Eff.bracket, Eff.forEach", () => {
    const calleeMod = `
import type { Refined } from "sound-ts";

const needPos = (x: bigint): boolean => x > 0n;
const outPos = (_x: bigint, r: bigint): boolean => r > 0n;

export const requirePos: Refined<(x: bigint) => bigint, typeof outPos, typeof needPos> = (x) => x;
`;

    // A) Valid cross-module calls in every pure & Eff control-flow construct must verify cleanly!
    // Scalar-param functions discharge every callRequires at PROVED [P]; List-param functions
    // exercise List.map / Eff.forEach callbacks cleanly at TESTED [T].
    const validCaller = `
import { Eff, type Capability, type Data, type List, type Resource } from "sound-ts";
import { requirePos } from "./callee.sound.ts";

export type Mode = "a" | "b";
export type Pair = Data<{ x: bigint; y: bigint }>;

export function pureAuditScalarOk(m: Mode, flag: boolean, n: bigint, rec: Pair): bigint {
  const t = flag && n > 0n ? requirePos(n) : requirePos(1n);
  const spread: Pair = { ...rec, x: requirePos(2n) };
  switch (m) {
    case "a":
      return t + spread.x + requirePos(3n);
    case "b":
      return t + spread.x + requirePos(4n);
  }
}

export function pureAuditListOk(xs: List<bigint>): bigint {
  const mapped = xs.map((item) => (item > 0n ? requirePos(item) : 1n));
  return mapped.reduce((acc, item) => acc + item, 0n);
}

export function effAuditScalarOk(
  flag: boolean,
  n: bigint,
  ping: Capability<"ping", bigint, bigint>,
  tx: Resource<"tx", bigint, bigint>,
): Eff<"ping" | "tx", bigint> {
  return Eff.do(function* () {
    if (flag && n > 0n) {
      yield* ping(requirePos(n));
    }
    const parRes = yield* Eff.par(ping(requirePos(1n)), ping(requirePos(2n)));
    const brRes = yield* Eff.bracket(tx, requirePos(3n), (h) =>
      ping(h > 0n ? requirePos(h) : 1n),
    );
    return parRes.left + parRes.right + brRes;
  });
}

export function effAuditListOk(
  xs: List<bigint>,
  ping: Capability<"ping", bigint, bigint>,
): Eff<"ping", bigint> {
  return Eff.do(function* () {
    const feRes = yield* Eff.forEach(xs, (item) => ping(item > 0n ? requirePos(item) : 1n));
    return BigInt(feRes.length);
  });
}
`;
    const okRes = checkSources({
      "callee.sound.ts": calleeMod,
      "caller.sound.ts": validCaller,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    if (okRes.ok) {
      const callerMod = okRes.modules.find((m) => m.modName === "caller");
      assert.ok(callerMod);
      const callObls = callerMod.obligations.filter((o) => o.kind === "callRequires");
      assert.ok(callObls.length >= 12, `expected >= 12 callRequires obls, got ${callObls.length}`);
      const scalarObls = callObls.filter(
        (o) => o.fnName === "pureAuditScalarOk" || o.fnName === "effAuditScalarOk",
      );
      assert.ok(scalarObls.length >= 10, `expected >= 10 scalar callRequires obls, got ${scalarObls.length}`);
      assert.ok(
        scalarObls.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"),
        JSON.stringify(scalarObls),
      );
      const listObls = callObls.filter(
        (o) => o.fnName === "pureAuditListOk" || o.fnName === "effAuditListOk",
      );
      assert.equal(listObls.length, 2, JSON.stringify(listObls));
      assert.ok(
        listObls.every((o) => o.verdict === "TESTED" && o.stratum === "[T]"),
        JSON.stringify(listObls),
      );
      // Verify SpecLock unit helpers directly on checkSources result too
      const lock = buildSpecLock(okRes.spec.canonical, okRes.residual);
      const evalRes = compareSpecLock(lock, okRes.spec.canonical, okRes.residual, okRes.modules);
      assert.equal(evalRes.ok, true);
      // Caller module has 2 [T] List callObls -> honestly reported as `retested` (`reReviewNeeded: true`, `theorem: null`)!
      assert.equal(evalRes.status, "retested");
      assert.equal(evalRes.reReviewNeeded, true);
      assert.equal(evalRes.theorem, null);
    }

    // B) Mutating ANY single call site to pass `0n` MUST emit a REFUTED [P] callRequires obligation!
    const badSites: readonly (readonly [string, string])[] = [
      ["ternary arm", `export function f(flag: boolean): bigint { return flag ? requirePos(1n) : requirePos(0n); }`],
      ["switch arm", `export function f(m: "a" | "b"): bigint { switch (m) { case "a": return requirePos(1n); case "b": return requirePos(0n); } }`],
      ["&& condition", `export function f(flag: boolean): boolean { return flag && requirePos(0n) > 0n; }`],
      ["record spread override", `export function f(r: { readonly x: bigint }): { readonly x: bigint } { return { ...r, x: requirePos(0n) }; }`],
      ["List.map callback", `export function f(xs: readonly bigint[]): readonly bigint[] { return xs.map((x) => requirePos(x)); }`],
      ["Eff.do unit-if join point", `export function f(flag: boolean, p: Capability<"p", bigint, bigint>): Eff<"p", bigint> { return Eff.do(function* () { if (flag) { yield* p(requirePos(0n)); } return 1n; }); }`],
      ["Eff.par right branch", `export function f(p: Capability<"p", bigint, bigint>): Eff<"p", bigint> { return Eff.do(function* () { const r = yield* Eff.par(p(requirePos(1n)), p(requirePos(0n))); return r.left; }); }`],
      ["Eff.bracket body", `export function f(tx: Resource<"tx", bigint, bigint>, p: Capability<"p", bigint, bigint>): Eff<"tx" | "p", bigint> { return Eff.bracket(tx, 1n, (h) => p(requirePos(h))); }`],
      ["Eff.forEach callback", `export function f(xs: readonly bigint[], p: Capability<"p", bigint, bigint>): Eff<"p", readonly bigint[]> { return Eff.forEach(xs, (x) => p(requirePos(x))); }`],
    ];

    for (const [label, body] of badSites) {
      const callerCode = `
import { Eff, type Capability, type Resource } from "sound-ts";
import { requirePos } from "./callee.sound.ts";
${body}
`;
      const badRes = checkSources({
        "callee.sound.ts": calleeMod,
        "caller.sound.ts": callerCode,
      });
      assert.equal(badRes.ok, false, `${label}: expected REFUTED failure, got ok=true`);
      if (!badRes.ok) {
        assert.ok(
          badRes.refuted?.some((o) => o.kind === "callRequires" && o.calleeName === "requirePos"),
          `${label}: expected refuted callRequires->requirePos, got ${JSON.stringify(badRes)}`,
        );
      }
    }
  });

  it("6. Per-module selective [P] fiber locking (P1): eliminates project-wide [T] poisoning without laundering [T] callers", () => {
    const mixedMoney = `
import { Opaque, Shape, type Infer, type InferShape, type Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;

export const Money = Opaque("Money", Shape.big);
const isMoney = (m: Infer<typeof Money>): boolean =>
  Money.unwrap(m) >= 0n && Money.unwrap(m) <= 1000000n;
export type Money = Refined<Infer<typeof Money>, typeof isMoney>;

export function mkMoney(cents: NonNeg): Money {
  return cents <= 1000000n ? Money.wrap(cents) : Money.wrap(1000000n);
}

export function getCents(m: Money): NonNeg {
  return Money.unwrap(m);
}

const addReq = (a: Money, b: Money): boolean =>
  Money.unwrap(a) + Money.unwrap(b) <= 1000000n;
const addEns = (a: Money, b: Money, res: Money): boolean =>
  Money.unwrap(res) === Money.unwrap(a) + Money.unwrap(b);
export const addMoney: Refined<(a: Money, b: Money) => Money, typeof addEns, typeof addReq> = (
  a,
  b,
) => Money.wrap(Money.unwrap(a) + Money.unwrap(b));

// Nonlinear arithmetic intentionally lands at TESTED [T]
const surgeReq = (units: bigint): boolean => units >= 0n;
const surgeEns = (_units: bigint, fee: bigint): boolean => fee >= 0n;
export const computeSurgeFee: Refined<(units: bigint) => bigint, typeof surgeEns, typeof surgeReq> = (
  units,
) => units * units;
`;

    const pureTenant = `
import type { Refined } from "sound-ts";
import { addMoney, getCents, mkMoney, type Money, type NonNeg } from "./money.sound.ts";

const grantReq = (cur: Money, bonus: NonNeg): boolean => getCents(cur) + bonus <= 1000000n;
const grantEns = (cur: Money, bonus: NonNeg, out: Money): boolean =>
  getCents(out) === getCents(cur) + bonus;

export const grantCredits: Refined<
  (cur: Money, bonus: NonNeg) => Money,
  typeof grantEns,
  typeof grantReq
> = (cur, bonus) => addMoney(cur, mkMoney(bonus));
`;

    const pureLedger = `
import { Eff, Shape, boundary, type Capability } from "sound-ts";
import { NonNegShape, getCents, mkMoney, type NonNeg } from "./money.sound.ts";
import { grantCredits } from "./tenant.sound.ts";

export const commitGrant = boundary(
  [NonNegShape, Shape.cap("writeLedger", Shape.big)],
  (bonus: NonNeg, writeLedger: Capability<"writeLedger", bigint, bigint>): Eff<"writeLedger", bigint> =>
    Eff.do(function* () {
      const capped = bonus <= 1000000n ? bonus : 1000000n;
      const out = grantCredits(mkMoney(0n), capped);
      return yield* writeLedger(getCents(out));
    }),
);
`;

    // Downstream module that DOES call the [T] function `computeSurgeFee` -> MUST NOT be laundered to [P]!
    const surgeCaller = `
import type { Refined } from "sound-ts";
import { computeSurgeFee } from "./money.sound.ts";

const applyReq = (u: bigint): boolean => u >= 0n;
const applyEns = (_u: bigint, fee: bigint): boolean => fee >= 0n;
export const applySurge: Refined<(u: bigint) => bigint, typeof applyEns, typeof applyReq> = (u) =>
  computeSurgeFee(u);
`;

    withTempProject(
      {
        "money.sound.ts": mixedMoney,
        "tenant.sound.ts": pureTenant,
        "ledger.sound.ts": pureLedger,
        "surge.sound.ts": surgeCaller,
      },
      (dir) => {
        const lockPath = path.join(dir, "mixed.lock.json");
        const w = runCliSubprocess(["check", dir, "--write-lock", lockPath]);
        assert.equal(w.status, 0, w.stderr);

        // Refactor bodies of the two [P] modules (`tenant` and `ledger`) while preserving Spec!
        fs.writeFileSync(
          path.join(dir, "tenant.sound.ts"),
          pureTenant.replace(
            "= (cur, bonus) => addMoney(cur, mkMoney(bonus));",
            "= (cur, bonus) => { const b = mkMoney(bonus); return addMoney(cur, b); };",
          ),
          "utf8",
        );
        fs.writeFileSync(
          path.join(dir, "ledger.sound.ts"),
          pureLedger.replace(
            "const out = grantCredits(mkMoney(0n), capped);",
            "const zero = mkMoney(0n);\n      const out = grantCredits(zero, capped);",
          ),
          "utf8",
        );

        const textRes = runCliSubprocess(["check", dir, "--lock-spec", lockPath]);
        assert.equal(textRes.status, 0, textRes.stderr);
        assert.match(textRes.stdout, /SpecLock: re-review needed: partial/);
        assert.match(
          textRes.stdout,
          /\[P\] no re-review needed \(2 module\(s\)\): ledger, tenant — backed by linkedProject_proved_modules_fiber_refactor_no_rereview/,
        );
        assert.match(textRes.stdout, /\[T\] re-review required \(2 module\(s\)/);

        const jsonRes = runCliSubprocess(["check", dir, "--json", "--lock-spec", lockPath]);
        assert.equal(jsonRes.status, 0, jsonRes.stderr);
        const parsed = JSON.parse(jsonRes.stdout) as KernelCheckResult;
        assert.equal(parsed.ok, true);
        if (parsed.ok) {
          assert.ok(parsed.specLock);
          // Whole-project honesty preserved: top-level stays retested / reReviewNeeded: true / theorem: null
          assert.equal(parsed.specLock.ok, true);
          assert.equal(parsed.specLock.status, "retested");
          assert.equal(parsed.specLock.reReviewNeeded, true);
          assert.equal(parsed.specLock.theorem, null);
          // Per-module selective [P] locking: `ledger` and `tenant` are theorem-backed [P],
          // while `money` (local [T]) and `surge` (transitive [T] caller) stay retested!
          assert.deepEqual(parsed.specLock.provedModules, ["ledger", "tenant"]);
          assert.deepEqual(parsed.specLock.retestedModules, ["money", "surge"]);
          assert.deepEqual(parsed.specLock.driftedModules, []);

          const tenantLock = parsed.specLock.modules.find((m) => m.modName === "tenant");
          const ledgerLock = parsed.specLock.modules.find((m) => m.modName === "ledger");
          const moneyLock = parsed.specLock.modules.find((m) => m.modName === "money");
          const surgeLock = parsed.specLock.modules.find((m) => m.modName === "surge");
          assert.ok(tenantLock && ledgerLock && moneyLock && surgeLock);

          assert.equal(tenantLock.status, "proved");
          assert.equal(tenantLock.reReviewNeeded, false);
          assert.equal(tenantLock.theorem, "linkedProject_proved_modules_fiber_refactor_no_rereview");
          assert.deepEqual(tenantLock.retestedClaims, []);
          assert.equal(tenantLock.kernelResidualCount, 0);

          assert.equal(ledgerLock.status, "proved");
          assert.equal(ledgerLock.reReviewNeeded, false);
          assert.equal(ledgerLock.theorem, "linkedProject_proved_modules_fiber_refactor_no_rereview");
          assert.deepEqual(ledgerLock.retestedClaims, []);
          assert.equal(ledgerLock.kernelResidualCount, 0);

          assert.equal(moneyLock.status, "retested");
          assert.equal(moneyLock.reReviewNeeded, true);
          assert.equal(moneyLock.theorem, null);
          assert.ok(moneyLock.retestedClaims.includes("computeSurgeFee"));
          assert.ok(moneyLock.kernelResidualCount >= 1);

          assert.equal(surgeLock.status, "retested");
          assert.equal(surgeLock.reReviewNeeded, true);
          assert.equal(surgeLock.theorem, null);
          assert.ok(surgeLock.retestedClaims.includes("applySurge"));
        }

        // If ANY module drifts its Spec, NO module claims a theorem (`provedModules` MUST be empty!)
        fs.writeFileSync(
          path.join(dir, "tenant.sound.ts"),
          pureTenant.replace("getCents(out) === getCents(cur) + bonus", "true"),
          "utf8",
        );
        const driftRes = runCliSubprocess(["check", dir, "--json", "--lock-spec", lockPath]);
        assert.equal(driftRes.status, 1);
        const driftParsed = JSON.parse(driftRes.stdout) as KernelCheckResult;
        assert.equal(driftParsed.ok, false);
        if (!driftParsed.ok) {
          assert.equal(driftParsed.specLock?.status, "drift");
          assert.deepEqual(driftParsed.specLock?.provedModules, []);
          assert.ok(driftParsed.specLock?.driftedModules.includes("tenant"));
        }
      },
    );
  });

  it("7. Human-readable [S] contract formulas & Before -> After Spec diffs on E_FIBER_DRIFT (P2)", () => {
    // Unit-check TS canonical IR pretty-printers (including graceful fallback on unknown tokens)
    assert.equal(
      prettyCanonicalType('fn(boundary,[brand("Money",big),opt(str)],list(big))'),
      "[boundary] (Money, string | undefined) => List<bigint>",
    );
    assert.equal(
      prettyCanonicalTerm("ite(pred2(<=,big(0),#0),pred2(<=,#0,big(100)),false)", {
        bindNames: ["v"],
        impBase: 1,
      }),
      "((0n <= v) && (v <= 100n))",
    );
    assert.equal(
      prettyCanonicalRef('brand("Money",big[])[pred("money","isMoney",pred2(<=,big(0),unwrap("Money",#0)))]'),
      "Money refined by [money.isMoney: (0n <= unwrap(Money, v))]",
    );
    assert.equal(prettyCanonicalTerm("futureCtor(1,2)"), "futureCtor(1,2)");

    withTempProject(
      {
        "money.sound.ts": BASE_MONEY_TS,
        "service.sound.ts": BASE_SERVICE_TS,
      },
      (dir) => {
        const lockPath = path.join(dir, "spec.lock.json");
        const init = runCliSubprocess(["check", dir, "--write-lock", lockPath]);
        assert.equal(init.status, 0, init.stderr);

        // Readable [S] Semantic Surface Spec prints real parameter names, &&, and resolved cross-module helpers!
        assert.match(
          init.stdout,
          /\[S contract\] money\.addMoney: \(a: Money, b: Money\) => Money \| requires: \(\(unwrap\(Money, a\) \+ unwrap\(Money, b\)\) <= 1000000n\) \| ensures: \(unwrap\(Money, res\) === \(unwrap\(Money, a\) \+ unwrap\(Money, b\)\)\)/,
        );
        assert.match(
          init.stdout,
          /\[S contract\] service\.chargeTotal: \(base: Money, fee: bigint\) => Money \| requires: \(\(money\.getCents\(base\) \+ fee\) <= 1000000n\) \| ensures: .*money\.isWithinCap\(money\.getCents\(res\)\)/,
        );
        assert.match(
          init.stdout,
          /\[S effect\] service\.submitCharge: \[boundary\] \(fee: bigint\) => Eff<"pay", bigint>/,
        );

        const checkDiff = (
          label: string,
          fileRel: string,
          mutated: string,
          patterns: readonly RegExp[],
        ) => {
          const full = path.join(dir, fileRel);
          const original = fs.readFileSync(full, "utf8");
          try {
            fs.writeFileSync(full, mutated, "utf8");
            const res = runCliSubprocess(["check", dir, "--lock-spec", lockPath]);
            assert.equal(res.status, 1, `${label}: expected exit 1`);
            for (const pat of patterns) {
              assert.match(
                res.stderr,
                pat,
                `${label}: expected stderr to match ${pat}\n--- STDERR ---\n${res.stderr}`,
              );
            }
          } finally {
            fs.writeFileSync(full, original, "utf8");
          }
        };

        // 1. Contract ensures weakening -> exact Before -> After formula diff
        checkDiff(
          "ensures diff",
          "money.sound.ts",
          BASE_MONEY_TS.replace("Money.unwrap(res) === Money.unwrap(a) + Money.unwrap(b)", "true"),
          [
            /- locked ensures: \(unwrap\(Money, res\) === \(unwrap\(Money, p0\) \+ unwrap\(Money, p1\)\)\)/,
            /\+ actual ensures: true/,
          ],
        );

        // 2. Companion Opaque RefOf invariant weakening -> exact predicate diff
        checkDiff(
          "RefOf diff",
          "money.sound.ts",
          BASE_MONEY_TS.replace(
            "Money.unwrap(m) >= 0n && Money.unwrap(m) <= 1000000n",
            "Money.unwrap(m) >= 0n",
          ),
          [
            /- locked param\[0\] RefOf: Money refined by \[money\.isMoney: \(\(0n <= unwrap\(Money, v\)\) && \(unwrap\(Money, v\) <= 1000000n\)\)\]/,
            /\+ actual param\[0\] RefOf: Money refined by \[money\.isMoney: \(0n <= unwrap\(Money, v\)\)\]/,
          ],
        );

        // 3. Eff capability expansion -> exact +["audit"] delta & capSpec diff
        checkDiff(
          "Eff allowedCaps diff",
          "service.sound.ts",
          BASE_SERVICE_TS.replace(
            `  [Shape.refined(Shape.big, isPositive), Shape.cap("pay", ChargeAckShape)],
  (fee: Pos, pay: Capability<"pay", bigint, Pos>): Eff<"pay", Pos> =>`,
            `  [Shape.refined(Shape.big, isPositive), Shape.cap("pay", ChargeAckShape), Shape.cap("audit", Shape.str)],
  (fee: Pos, pay: Capability<"pay", bigint, Pos>, _audit: Capability<"audit", string, string>): Eff<"pay" | "audit", Pos> =>`,
          ),
          [
            /allowedCaps: \["pay"\] -> \["pay", "audit"\] \(\+\["audit"\]\)/,
            /\+ actual capSpec: audit\(string\) => string/,
          ],
        );

        // 4. Opaque -> Brand mode change -> exact mode=opaque vs mode=transparent diff
        checkDiff(
          "Opaque -> Brand diff",
          "money.sound.ts",
          BASE_MONEY_TS.replace(
            `import { Opaque, Shape, type Infer, type InferShape, type Refined } from "sound-ts";`,
            `import { Brand, Shape, type Infer, type InferShape, type Refined } from "sound-ts";`,
          )
            .replace(`export const Money = Opaque("Money", Shape.big);`, `export const Money = Brand("Money", Shape.big);`)
            .replaceAll("Money.unwrap(", "("),
          [
            /- locked brand 'Money': Money \(owner=money, mode=opaque, carrier=bigint\)/,
            /\+ actual brand 'Money': Money \(owner=money, mode=transparent, carrier=bigint\)/,
          ],
        );

        // 5. Cross-module spec-referenced helper laundering -> exact locked vs actual helper body!
        checkDiff(
          "cross-module spec closure diff",
          "money.sound.ts",
          BASE_MONEY_TS.replace(
            "export function isWithinCap(n: bigint): boolean {\n  return n <= 1000000n;\n}",
            "export function isWithinCap(_n: bigint): boolean {\n  return true;\n}",
          ),
          [
            /- locked body: \(v0 => \(v0 <= 1000000n\)\)/,
            /\+ actual body: \(v0 => true\)/,
          ],
        );
      },
    );
  });
});
