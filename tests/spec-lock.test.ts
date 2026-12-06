// Phase 2: SpecLock (`--lock-spec` / `--write-lock`) & Multi-Module CallObl Audit Tests
// Verifies end-to-end fiber-preserving refactors (`re-review needed: no`, backed by
// `SoundTs.linkedProject_proved_fiber_refactor_no_rereview`), catches every silent spec-weakening
// attack (`E_FIBER_DRIFT`, `re-review needed: yes`), and tests cross-module `CallObl` emission
// across all pure & `Eff` control-flow constructs.

import * as assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import {
  SPEC_LOCK_SCHEMA_VERSION,
  buildSpecLock,
  checkSources,
  compareSpecLock,
  formatSpecLock,
  parseSpecLock,
  type KernelCheckResult,
} from "@sound-ts/cli";

const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const CLI_DIST = path.join(REPO_ROOT, "packages/cli/dist/cli.js");
const ORDER_FLOW_DIR = path.join(REPO_ROOT, "examples/order-flow");

function withTempProject(
  files: Readonly<Record<string, string>>,
  fn: (dir: string) => void,
): void {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "sound-ts-speclock-"));
  try {
    for (const [rel, content] of Object.entries(files)) {
      const full = path.join(dir, rel);
      fs.mkdirSync(path.dirname(full), { recursive: true });
      fs.writeFileSync(full, content, "utf8");
    }
    fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function runCliSubprocess(args: readonly string[]): {
  readonly status: number | null;
  readonly stdout: string;
  readonly stderr: string;
} {
  const res = spawnSync(process.execPath, [CLI_DIST, ...args], {
    encoding: "utf8",
    maxBuffer: 16 * 1024 * 1024,
  });
  return { status: res.status, stdout: res.stdout, stderr: res.stderr };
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
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "sound-ts-orderflow-lock-"));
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
});
