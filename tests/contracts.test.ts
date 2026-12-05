import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { after, describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import { checkSources } from "@sound-ts/cli";

const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
const CLI_ENTRY = path.resolve(TESTS_DIR, "../packages/cli/src/cli.ts");
const CLI_TMP_DIR = path.join(TESTS_DIR, `.tmp-contracts-cli-${process.pid}`);

const MATH_CLAMP_OK = `
import type { Refined } from "sound-ts";

const clampReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
const clampEns = (_x: bigint, lo: bigint, hi: bigint, res: bigint): boolean =>
  lo <= res && res <= hi;

export const clamp: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof clampEns,
  typeof clampReq
> = (x, lo, hi) => {
  if (x < lo) {
    return lo;
  }
  if (x > hi) {
    return hi;
  }
  return x;
};
`;

function assertRejectedCode(files: Readonly<Record<string, string>>, expectedCode: string): void {
  const res = checkSources(files);
  assert.equal(res.ok, false, `Expected rejection (${expectedCode}), got ok=true`);
  const codes = (res.diagnostics ?? []).map((d) => d.code);
  assert.ok(
    codes.includes(expectedCode),
    `Expected diagnostic '${expectedCode}', got: ${JSON.stringify(res.diagnostics ?? res.error)}`,
  );
}

describe("SoundTS Unified Refinements & Behavioral Contracts (Refined<T, _Ens, _Req?>, Concrete + Abstract PBT)", () => {
  after(() => {
    fs.rmSync(CLI_TMP_DIR, { recursive: true, force: true });
  });

  it("1. promoteAdmin: 2-bit Brand provenance [P] x Refined postcondition PROVED [P] via string-eq discharge", () => {
    const res = checkSources({
      "auth.sound.ts": `
import { Brand, Shape, type Infer, type Refined } from "sound-ts";

export type RawUser = {
  readonly role: string;
  readonly name: string;
};

export const AdminUser = Brand(
  "AdminUser",
  Shape.record({ role: Shape.str, name: Shape.str }),
);
export type AdminUser = Infer<typeof AdminUser>;

const promoteAdminEns = (_raw: RawUser, res: AdminUser | undefined): boolean =>
  res === undefined || (res.role === "admin" && res.name !== "");

export const promoteAdmin: Refined<
  (raw: RawUser) => AdminUser | undefined,
  typeof promoteAdminEns
> = (raw) => {
  if (raw.role === "admin" && raw.name !== "") {
    return AdminUser.wrap(raw);
  }
  return undefined;
};
`,
      "consumer.sound.ts": `
import type { AdminUser } from "./auth.sound.ts";

export function greetAdmin(u: AdminUser): string {
  return "Hello " + u.name;
}
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const authMod = res.modules.find((m) => m.modName === "auth")!;
    const consumerMod = res.modules.find((m) => m.modName === "consumer")!;

    assert.equal(authMod.grade, "PROVED");
    assert.equal(authMod.stratum, "[P]");
    assert.equal(authMod.wrapGates.length, 1);
    assert.equal(authMod.contracts.length, 1);
    assert.equal(authMod.contracts[0]?.fnName, "promoteAdmin");
    assert.equal(authMod.contracts[0]?.hasReq, false);
    assert.equal(authMod.contracts[0]?.hasEns, true);
    assert.equal(authMod.obligations.length, 1);
    assert.equal(authMod.obligations[0]?.kind, "ensures");
    assert.equal(authMod.obligations[0]?.verdict, "PROVED");
    assert.equal(authMod.obligations[0]?.stratum, "[P]");

    // Unrefined type-only consumer has zero runtime deps, zero specDeps, zero wrap gates, and stays PROVED [P]
    assert.deepEqual(consumerMod.wrapGates, []);
    assert.equal(consumerMod.grade, "PROVED");
    assert.equal(consumerMod.stratum, "[P]");
  });

  it("2. clamp + pickBounded: linear arithmetic ensures & callRequires PROVED [P] with block & annotated predicates", () => {
    const res = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "caller.sound.ts": `
import type { Refined } from "sound-ts";
import { clamp } from "./math.sound.ts";

const requireMaxReq = (v: bigint, hi: bigint): boolean => {
  return v <= hi;
};
const requireMaxEns = (v: bigint, _hi: bigint, res: bigint): boolean => res === v;

const requireMax: Refined<
  (v: bigint, hi: bigint) => bigint,
  typeof requireMaxEns,
  typeof requireMaxReq
> = (v: bigint, _hi: bigint): bigint => v;

const pickReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
const pickEns = (_x: bigint, lo: bigint, hi: bigint, res: bigint): boolean =>
  lo <= res && res <= hi;

export const pickBounded: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof pickEns,
  typeof pickReq
> = (x, lo, hi) => {
  const clamped = clamp(x, lo, hi);
  return requireMax(clamped, hi);
};
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const mathMod = res.modules.find((m) => m.modName === "math")!;
    const callerMod = res.modules.find((m) => m.modName === "caller")!;

    assert.equal(mathMod.grade, "PROVED");
    assert.equal(mathMod.stratum, "[P]");
    assert.equal(mathMod.obligations.length, 1);
    assert.equal(mathMod.obligations[0]?.verdict, "PROVED");
    assert.equal(mathMod.obligations[0]?.stratum, "[P]");

    assert.equal(callerMod.grade, "PROVED");
    assert.equal(callerMod.stratum, "[P]");
    // requireMax ensures + pickBounded ensures + callRequires(clamp) + callRequires(requireMax)
    assert.equal(callerMod.obligations.length, 4);
    for (const obl of callerMod.obligations) {
      assert.equal(obl.verdict, "PROVED", JSON.stringify(obl));
      assert.equal(obl.stratum, "[P]");
    }
    assert.ok(
      callerMod.obligations.some(
        (o) => o.kind === "callRequires" && o.calleeMod === "math" && o.calleeName === "clamp",
      ),
    );
    assert.ok(
      callerMod.obligations.some(
        (o) => o.kind === "callRequires" && o.calleeMod === "caller" && o.calleeName === "requireMax",
      ),
    );
    assert.match(res.manifest, /contract clamp: \[requires\] \[ensures\]/);
    assert.match(res.manifest, /\[PROVED \[P\]\]/);
    const fullIr = checkSources(
      {
        "math.sound.ts": MATH_CLAMP_OK,
        "caller.sound.ts": `
import type { Refined } from "sound-ts";
import { clamp } from "./math.sound.ts";

const maxReq = (a: bigint, b: bigint): boolean => a <= b;
const maxEns = (a: bigint, b: bigint, res: bigint): boolean => res === b;

export const requireMax: Refined<
  (a: bigint, b: bigint) => bigint,
  typeof maxEns,
  typeof maxReq
> = (_a, b) => b;

const pickEns = (_x: bigint, _a: bigint, _b: bigint, res: bigint): boolean => res >= 0n;

export const pickBounded: Refined<
  (x: bigint, a: bigint, b: bigint) => bigint,
  typeof pickEns
> = (x, a, b) => {
  if (a <= b && 0n <= a) {
    const c = clamp(x, a, b);
    const m = requireMax(a, b);
    return c <= m ? c : m;
  }
  return 0n;
};
`,
      },
      { dumpIr: true },
    );
    assert.equal(fullIr.ok, true);
    assert.match(fullIr.manifest, /contract clamp: requires\(/);
  });

  it("3. Buggy clamp: REFUTED by Verify.Witness with concrete counterexample and CONTRACT_REFUTED diagnostic", () => {
    const buggySource = `
import type { Refined } from "sound-ts";

const clampReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
const clampEns = (_x: bigint, lo: bigint, hi: bigint, res: bigint): boolean =>
  lo <= res && res <= hi;

export const clamp: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof clampEns,
  typeof clampReq
> = (x, lo, hi) => {
  if (x < lo) {
    return hi + 1n;
  }
  if (x > hi) {
    return hi;
  }
  return x;
};
`;
    const res = checkSources({ "math.sound.ts": buggySource });
    assert.equal(res.ok, false);
    assert.equal(res.refuted?.length, 1);
    assert.equal(res.refuted?.[0]?.kind, "ensures");
    assert.equal(res.refuted?.[0]?.fnName, "clamp");
    assert.equal(res.refuted?.[0]?.verdict, "REFUTED");
    assert.equal(res.refuted?.[0]?.stratum, "[P]");
    assert.ok(res.refuted?.[0]?.counterexample && res.refuted[0].counterexample.includes("x ="));
    assert.ok(res.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    assert.equal(res.modules?.[0]?.grade, "REFUTED");

    const wrongBranch = checkSources({
      "math.sound.ts": `
import type { Refined } from "sound-ts";

const clampReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
const clampEns = (x: bigint, lo: bigint, hi: bigint, res: bigint): boolean =>
  lo <= res && res <= hi && (x < lo ? res === lo : true);

export const clamp: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof clampEns,
  typeof clampReq
> = (x, lo, hi) => {
  if (x < lo) {
    return hi;
  }
  if (x > hi) {
    return hi;
  }
  return x;
};
`,
    });
    assert.equal(wrongBranch.ok, false);
    assert.equal(wrongBranch.refuted?.[0]?.verdict, "REFUTED");
    assert.ok(wrongBranch.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));

    // Verify CLI exits non-zero on CONTRACT_REFUTED
    fs.mkdirSync(CLI_TMP_DIR, { recursive: true });
    const buggyFile = path.join(CLI_TMP_DIR, "buggy.sound.ts");
    fs.writeFileSync(buggyFile, buggySource, "utf8");
    const cliRun = spawnSync(process.execPath, [CLI_ENTRY, "check", buggyFile], {
      encoding: "utf8",
    });
    assert.notEqual(cliRun.status, 0);
    assert.match(cliRun.stderr, /\[CONTRACT_REFUTED\]/);
  });

  it("4. Caller violating callee requires: REFUTED at callRequires gate with witness", () => {
    const res = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "bad_caller.sound.ts": `
import { clamp } from "./math.sound.ts";

export function swappedClamp(x: bigint, lo: bigint, hi: bigint): bigint {
  return clamp(x, hi, lo);
}
`,
    });

    assert.equal(res.ok, false);
    assert.ok(res.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    const callRef = res.refuted?.find(
      (o) => o.kind === "callRequires" && o.fnName === "swappedClamp" && o.calleeName === "clamp",
    );
    assert.ok(callRef, JSON.stringify(res));
    assert.equal(callRef.calleeMod, "math");
    assert.equal(callRef.verdict, "REFUTED");
    assert.equal(callRef.stratum, "[P]");
    assert.ok(callRef.counterexample && callRef.counterexample.includes("lo ="));

    const mathMod = res.modules?.find((m) => m.modName === "math")!;
    const badMod = res.modules?.find((m) => m.modName === "bad_caller")!;
    assert.equal(mathMod.grade, "PROVED");
    assert.equal(badMod.grade, "REFUTED");
  });

  it("5. Undocumented impl dependency: weak clamp ensures passes Concrete, caught by ABSTRACT_FAIL", () => {
    const res = checkSources({
      "math.sound.ts": `
import type { Refined } from "sound-ts";

const clampReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
// WEAK ensures: omits 'res <= hi'!
const clampWeakEns = (_x: bigint, lo: bigint, _hi: bigint, res: bigint): boolean => lo <= res;

export const clamp: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof clampWeakEns,
  typeof clampReq
> = (x, lo, hi) => {
  if (x < lo) {
    return lo;
  }
  if (x > hi) {
    return hi;
  }
  return x;
};
`,
      "caller.sound.ts": `
import type { Refined } from "sound-ts";
import { clamp } from "./math.sound.ts";

const reqMax = (v: bigint, hi: bigint): boolean => v <= hi;
const ensMax = (v: bigint, _hi: bigint, res: bigint): boolean => res === v;
const requireMax: Refined<
  (v: bigint, hi: bigint) => bigint,
  typeof ensMax,
  typeof reqMax
> = (v, _hi) => v;

const pickReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
const pickEns = (_x: bigint, lo: bigint, hi: bigint, res: bigint): boolean =>
  lo <= res && res <= hi;

export const pickBounded: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof pickEns,
  typeof pickReq
> = (x, lo, hi) => {
  const clamped = clamp(x, lo, hi);
  return requireMax(clamped, hi);
};
`,
    });

    assert.equal(res.ok, false);
    assert.deepEqual(res.refuted, []);
    assert.ok((res.abstractFailures?.length ?? 0) >= 1, JSON.stringify(res));
    assert.ok(res.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));

    const mathMod = res.modules?.find((m) => m.modName === "math")!;
    const callerMod = res.modules?.find((m) => m.modName === "caller")!;
    assert.equal(mathMod.grade, "PROVED");
    assert.equal(callerMod.grade, "ABSTRACT_FAIL");

    const absObl = callerMod.obligations.find((o) => o.verdict === "ABSTRACT_FAIL");
    assert.ok(absObl, JSON.stringify(callerMod.obligations));
    assert.ok(absObl.counterexample, "Expected counterexample on ABSTRACT_FAIL");
    assert.match(absObl.abstractDetail ?? "", /callee 'math\.clamp' returned/);
    assert.match(absObl.abstractDetail ?? "", /allowed by its ensures/);
  });

  it("6. Vacuous precondition: honestly reported VACUOUS [S] spec defect (never TESTED [T], never PROVED [P], propagates VACUOUS [S])", () => {
    const res = checkSources({
      "vac.sound.ts": `
import type { Refined } from "sound-ts";

const impReq = (x: bigint): boolean => x > 10n && x < 5n;
const impEns = (_x: bigint, res: bigint): boolean => res === 42n;

export const impossible: Refined<(x: bigint) => bigint, typeof impEns, typeof impReq> = (x) => x;
`,
      "down.sound.ts": `
import { impossible } from "./vac.sound.ts";

export function useImpossible(x: bigint): bigint {
  if (x > 10n && x < 5n) {
    return impossible(x);
  }
  return 0n;
}
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const vacMod = res.modules.find((m) => m.modName === "vac")!;
    const downMod = res.modules.find((m) => m.modName === "down")!;
    assert.equal(vacMod.grade, "VACUOUS");
    assert.equal(vacMod.stratum, "[S]");
    assert.notEqual(vacMod.grade, "TESTED");
    assert.notEqual(vacMod.grade, "PROVED");
    assert.equal(vacMod.obligations.length, 1);
    assert.equal(vacMod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(vacMod.obligations[0]?.stratum, "[S]");
    assert.equal(vacMod.obligations[0]?.valid, 0);
    assert.equal(downMod.grade, "VACUOUS");
    assert.equal(downMod.stratum, "[S]");
    assert.match(res.manifest, /\[VACUOUS \[S\]\].*WARNING: vacuous\/sparse precondition/);
    assert.equal(res.residual.counts.specVacuous, 1);
    assert.ok(
      res.residual.spec.some((s) => s.kind === "vacuous" && s.defect === "vacuous" && s.fnName === "impossible"),
      JSON.stringify(res.residual.spec),
    );
  });

  it("7. Evidence non-laundering: module depending on nonlinear [T] stays TESTED [T], linear & uncontracted PROVED [P]", () => {
    const res = checkSources({
      "nonlin.sound.ts": `
import type { Refined } from "sound-ts";

const mulPosReq = (a: bigint, b: bigint): boolean => a > 0n && b > 0n;
const mulPosEns = (_a: bigint, _b: bigint, res: bigint): boolean => res > 0n;

export const mulPos: Refined<(a: bigint, b: bigint) => bigint, typeof mulPosEns, typeof mulPosReq> = (
  a,
  b,
) => a * b;
`,
      "wrapper.sound.ts": `
import { mulPos } from "./nonlin.sound.ts";

export function squareTwo(x: bigint): bigint {
  if (x > 0n) {
    return mulPos(x, x);
  }
  return 1n;
}
`,
      "pure.sound.ts": `
import type { Refined } from "sound-ts";

export function addTwo(x: bigint, y: bigint): bigint {
  return x + y;
}

const trivEns = (_x: bigint, _res: bigint): boolean => true;
export const alwaysTrue: Refined<(x: bigint) => bigint, typeof trivEns> = (x) => x;
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    const nonlinMod = res.modules.find((m) => m.modName === "nonlin")!;
    const wrapperMod = res.modules.find((m) => m.modName === "wrapper")!;
    const pureMod = res.modules.find((m) => m.modName === "pure")!;

    assert.equal(nonlinMod.grade, "TESTED");
    assert.equal(nonlinMod.stratum, "[T]");

    // wrapper depends on [T] nonlin.mulPos -> MUST NOT be laundered into PROVED [P]!
    assert.equal(wrapperMod.grade, "TESTED");
    assert.equal(wrapperMod.stratum, "[T]");
    assert.notEqual(wrapperMod.grade, "PROVED");
    assert.notEqual(wrapperMod.stratum, "[P]");

    // Independent module with syntactic-true ensures & no [T] deps remains PROVED [P]
    assert.equal(pureMod.grade, "PROVED");
    assert.equal(pureMod.stratum, "[P]");
  });

  it("8. Rejects deleted contract(...), value-imported Refined, invalid Refined syntax, and arity/type mismatches", () => {
    // Legacy contract(...) call and import are cleanly rejected
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract({ ensures: (_x, r) => r >= 0n }, (x: bigint): bigint => x);
`,
      },
      "E_SYNTAX",
    );

    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const x: bigint = 1n;
`,
      },
      "E_UNKNOWN_RUNTIME_IMPORT",
    );

    // Value-importing Refined (which is 0-byte erased) is rejected
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { Refined } from "sound-ts";
const isPos = (x: bigint): boolean => x > 0n;
export type Pos = Refined<bigint, typeof isPos>;
`,
      },
      "E_UNKNOWN_RUNTIME_IMPORT",
    );

    // Refined requires typeof <ident> predicate argument
    assertRejectedCode(
      {
        "bad.sound.ts": `
import type { Refined } from "sound-ts";
export type Bad = Refined<bigint, boolean>;
`,
      },
      "E_SYNTAX",
    );

    // Value refinement does NOT allow 3rd (_Req) type argument
    assertRejectedCode(
      {
        "bad.sound.ts": `
import type { Refined } from "sound-ts";
const isPos = (x: bigint): boolean => x > 0n;
export type Bad = Refined<bigint, typeof isPos, typeof isPos>;
`,
      },
      "E_CONTRACT_TYPE_MISMATCH",
    );

    // requires arity mismatch
    assertRejectedCode(
      {
        "bad.sound.ts": `
import type { Refined } from "sound-ts";
const badReq = (x: bigint): boolean => x > 0n;
const okEns = (_x: bigint, _y: bigint, res: bigint): boolean => res >= 0n;
export const f: Refined<(x: bigint, y: bigint) => bigint, typeof okEns, typeof badReq> = (x, y) => x + y;
`,
      },
      "E_CONTRACT_ARITY",
    );

    // ensures arity mismatch (missing return param)
    assertRejectedCode(
      {
        "bad.sound.ts": `
import type { Refined } from "sound-ts";
const badEns = (x: bigint): boolean => x > 0n;
export const f: Refined<(x: bigint) => bigint, typeof badEns> = (x) => x;
`,
      },
      "E_CONTRACT_ARITY",
    );

    // Annotated requires param type mismatch
    assertRejectedCode(
      {
        "bad.sound.ts": `
import type { Refined } from "sound-ts";
const badReq = (x: string): boolean => x !== "";
const okEns = (_x: bigint, res: bigint): boolean => res >= 0n;
export const f: Refined<(x: bigint) => bigint, typeof okEns, typeof badReq> = (x) => x;
`,
      },
      "E_CONTRACT_TYPE_MISMATCH",
    );

    // Annotated ensures return param type mismatch
    assertRejectedCode(
      {
        "bad.sound.ts": `
import type { Refined } from "sound-ts";
const badEns = (_x: bigint, r: string): boolean => r !== "";
export const f: Refined<(x: bigint) => bigint, typeof badEns> = (x) => x;
`,
      },
      "E_CONTRACT_TYPE_MISMATCH",
    );
  });

  it("9. CallObl: cross-module Opaque.unwrap requires and imported-constant requires work natively", () => {
    const MONEY_OWNER = `
import { Opaque, Shape, type Infer, type Refined } from "sound-ts";

export const Money = Opaque("Money", Shape.record({ cents: Shape.big }));
export type Money = Infer<typeof Money>;

export function mkMoney(cents: bigint): Money {
  return Money.wrap({ cents });
}

export function hasFunds(bal: Money, amt: Money): boolean {
  return Money.unwrap(bal).cents >= Money.unwrap(amt).cents;
}

const withdrawReq = (bal: Money, amt: Money): boolean =>
  Money.unwrap(bal).cents >= Money.unwrap(amt).cents;
const withdrawEns = (bal: Money, amt: Money, res: Money): boolean =>
  Money.unwrap(res).cents === Money.unwrap(bal).cents - Money.unwrap(amt).cents;

export const withdraw: Refined<
  (bal: Money, amt: Money) => Money,
  typeof withdrawEns,
  typeof withdrawReq
> = (bal, amt) => Money.wrap({ cents: Money.unwrap(bal).cents - Money.unwrap(amt).cents });
`;

    // Guarded non-owner caller succeeds without needing Money.unwrap permissions
    const guarded = checkSources({
      "money.sound.ts": MONEY_OWNER,
      "wallet.sound.ts": `
import { hasFunds, mkMoney, withdraw, type Money } from "./money.sound.ts";

export function safeWithdraw(balCents: bigint, amtCents: bigint): Money | undefined {
  const bal = mkMoney(balCents);
  const amt = mkMoney(amtCents);
  if (hasFunds(bal, amt)) {
    return withdraw(bal, amt);
  }
  return undefined;
}
`,
    });
    assert.equal(guarded.ok, true, JSON.stringify(guarded));
    assert.deepEqual(guarded.refuted, []);
    const walletMod = guarded.modules.find((m) => m.modName === "wallet")!;
    assert.equal(walletMod.grade, "PROVED");
    assert.equal(walletMod.stratum, "[P]");
    assert.ok(
      walletMod.obligations.some(
        (o) =>
          o.kind === "callRequires" &&
          o.calleeMod === "money" &&
          o.calleeName === "withdraw" &&
          o.verdict === "PROVED" &&
          o.stratum === "[P]",
      ),
      JSON.stringify(walletMod.obligations),
    );

    // Unguarded non-owner caller is refuted via Verify.Witness.checkCallWitness at [P]
    const unguarded = checkSources({
      "money.sound.ts": MONEY_OWNER,
      "bad_wallet.sound.ts": `
import { mkMoney, withdraw, type Money } from "./money.sound.ts";

export function unsafeWithdraw(balCents: bigint, amtCents: bigint): Money {
  return withdraw(mkMoney(balCents), mkMoney(amtCents));
}
`,
    });
    assert.equal(unguarded.ok, false);
    assert.ok(unguarded.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    const moneyRef = unguarded.refuted?.find(
      (o) => o.kind === "callRequires" && o.calleeMod === "money" && o.calleeName === "withdraw",
    );
    assert.ok(moneyRef, JSON.stringify(unguarded));
    assert.equal(moneyRef.verdict, "REFUTED");
    assert.equal(moneyRef.stratum, "[P]");

    // Cross-module requires referencing an imported constant MAX
    const CFG_MOD = `export const MAX: bigint = 100n;`;
    const LIB_MOD = `
import type { Refined } from "sound-ts";
import { MAX } from "./cfg.sound.ts";

const boundedReq = (x: bigint): boolean => 0n <= x && x <= MAX;
const boundedEns = (x: bigint, res: bigint): boolean => res === x;

export const bounded: Refined<(x: bigint) => bigint, typeof boundedEns, typeof boundedReq> = (x) => x;
`;
    const constOk = checkSources({
      "cfg.sound.ts": CFG_MOD,
      "lib.sound.ts": LIB_MOD,
      "app.sound.ts": `
import { MAX } from "./cfg.sound.ts";
import { bounded } from "./lib.sound.ts";

export function useBounded(x: bigint): bigint {
  if (0n <= x && x <= MAX) {
    return bounded(x);
  }
  return 0n;
}
`,
    });
    assert.equal(constOk.ok, true, JSON.stringify(constOk));
    const appMod = constOk.modules.find((m) => m.modName === "app")!;
    assert.equal(appMod.grade, "PROVED");
    assert.equal(appMod.stratum, "[P]");
    assert.ok(
      appMod.obligations.some(
        (o) =>
          o.kind === "callRequires" &&
          o.calleeMod === "lib" &&
          o.calleeName === "bounded" &&
          o.verdict === "PROVED",
      ),
    );

    const constBad = checkSources({
      "cfg.sound.ts": CFG_MOD,
      "lib.sound.ts": LIB_MOD,
      "bad_app.sound.ts": `
import { bounded } from "./lib.sound.ts";

export function badBounded(x: bigint): bigint {
  return bounded(x);
}
`,
    });
    assert.equal(constBad.ok, false);
    assert.ok(constBad.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    const constRef = constBad.refuted?.find(
      (o) => o.kind === "callRequires" && o.calleeMod === "lib" && o.calleeName === "bounded",
    );
    assert.ok(constRef, JSON.stringify(constBad));
    assert.equal(constRef.stratum, "[P]");
  });

  it("10. Violating callee requires inside a postcondition predicate is caught as CONTRACT_REFUTED [P]", () => {
    const badEns = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "bad_ens.sound.ts": `
import type { Refined } from "sound-ts";
import { clamp } from "./math.sound.ts";

const sneakyEns = (x: bigint, res: bigint): boolean => res === clamp(x, 10n, 0n);
export const sneaky: Refined<(x: bigint) => bigint, typeof sneakyEns> = (x) => x;
`,
    });
    assert.equal(badEns.ok, false);
    assert.ok(badEns.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    const callRef = badEns.refuted?.find(
      (o) => o.kind === "callRequires" && o.calleeMod === "math" && o.calleeName === "clamp",
    );
    assert.ok(callRef, JSON.stringify(badEns));
    assert.equal(callRef.verdict, "REFUTED");
    assert.equal(callRef.stratum, "[P]");

    // Calls inside ensures guarded by the function's own requires pass cleanly
    const goodEns = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "good_ens.sound.ts": `
import type { Refined } from "sound-ts";
import { clamp } from "./math.sound.ts";

const mirrorReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
const mirrorEns = (x: bigint, lo: bigint, hi: bigint, res: bigint): boolean =>
  lo <= hi ? res === clamp(x, lo, hi) : true;

export const mirrorClamp: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof mirrorEns,
  typeof mirrorReq
> = (x, lo, hi) => clamp(x, lo, hi);
`,
    });
    assert.equal(goodEns.ok, true, JSON.stringify(goodEns));
    assert.deepEqual(goodEns.refuted, []);
  });

  it("11. Distinct-input vacuity check: linear singleton PROVED [P] via witness 42n, nonlinear singleton stays VACUOUS [S]", () => {
    const linRes = checkSources({
      "singleton.sound.ts": `
import type { Refined } from "sound-ts";

const is42 = (x: bigint): boolean => x === 42n;
const out42 = (_x: bigint, res: bigint): boolean => res === 42n;

export const only42: Refined<(x: bigint) => bigint, typeof out42, typeof is42> = (x) => x;
`,
    });
    assert.equal(linRes.ok, true, JSON.stringify(linRes));
    const linMod = linRes.modules.find((m) => m.modName === "singleton")!;
    assert.equal(linMod.grade, "PROVED");
    assert.equal(linMod.stratum, "[P]");
    assert.equal(linMod.obligations.length, 1);
    assert.equal(linMod.obligations[0]?.verdict, "PROVED");
    assert.equal(linMod.obligations[0]?.stratum, "[P]");

    // Nonlinear singleton cannot be discharged by linear arith -> PBT requires >= 16 distinct inputs -> VACUOUS [S]
    const nonlinRes = checkSources({
      "singleton_nl.sound.ts": `
import type { Refined } from "sound-ts";

const is42 = (x: bigint): boolean => x === 42n;
const sqPos = (_x: bigint, res: bigint): boolean => res > 0n;

export const only42Sq: Refined<(x: bigint) => bigint, typeof sqPos, typeof is42> = (x) => x * x;
`,
    });
    assert.equal(nonlinRes.ok, true, JSON.stringify(nonlinRes));
    const nlMod = nonlinRes.modules.find((m) => m.modName === "singleton_nl")!;
    assert.equal(nlMod.grade, "VACUOUS");
    assert.equal(nlMod.stratum, "[S]");
    assert.equal(nlMod.obligations.length, 1);
    assert.equal(nlMod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(nlMod.obligations[0]?.stratum, "[S]");
    assert.equal(nlMod.obligations[0]?.valid, 1);
  });

  it("12. Multi-arg scraped literal refutation and non-starved Abstract Mode branch coverage", () => {
    const multiLit = checkSources({
      "multi.sound.ts": `
import type { Refined } from "sound-ts";

const alwaysTrue = (_a: bigint, _b: bigint, _c: bigint, res: boolean): boolean => res === true;

export const needle: Refined<
  (a: bigint, b: bigint, c: bigint) => boolean,
  typeof alwaysTrue
> = (a, b, c) => {
  if (a === 5000n && b === 5000n && c === 5000n) {
    return false;
  }
  return true;
};
`,
    });
    assert.equal(multiLit.ok, false);
    assert.ok(multiLit.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    assert.equal(multiLit.refuted?.[0]?.verdict, "REFUTED");
    assert.equal(multiLit.refuted?.[0]?.stratum, "[P]");
    assert.match(multiLit.refuted?.[0]?.counterexample ?? "", /5000n/);

    // Branch guarded by x > 5n must not be starved by arg0 = 0n boundary combos in Abstract Mode
    const branchAbs = checkSources({
      "math.sound.ts": `
import type { Refined } from "sound-ts";

const clampReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
const clampWeakEns = (_x: bigint, lo: bigint, _hi: bigint, res: bigint): boolean => lo <= res;

export const clamp: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof clampWeakEns,
  typeof clampReq
> = (x, lo, hi) => {
  if (x < lo) {
    return lo;
  }
  if (x > hi) {
    return hi;
  }
  return x;
};
`,
      "branch_caller.sound.ts": `
import type { Refined } from "sound-ts";
import { clamp } from "./math.sound.ts";

const pickReq = (_x: bigint, lo: bigint, hi: bigint): boolean => lo <= hi;
const pickEns = (_x: bigint, lo: bigint, hi: bigint, res: bigint): boolean =>
  lo <= res && res <= hi;

export const guardedPick: Refined<
  (x: bigint, lo: bigint, hi: bigint) => bigint,
  typeof pickEns,
  typeof pickReq
> = (x, lo, hi) => {
  if (x > 5n) {
    return clamp(x, lo, hi);
  }
  return lo;
};
`,
    });
    assert.equal(branchAbs.ok, false);
    assert.ok(branchAbs.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));
    assert.ok((branchAbs.abstractFailures?.length ?? 0) >= 1);
  });

  it("13. Abstract Mode respects [P] brand parametricity: non-owner Brand pass-through stays TESTED [T] under Symbolic Contract Cut, swap caught by ABSTRACT_FAIL", () => {
    const TOK_OWNER = `
import { Brand, Shape, type Infer } from "sound-ts";

export const Token = Brand("Token", Shape.str);
export type Token = Infer<typeof Token>;
`;
    const PASS_MOD = `
import type { Refined } from "sound-ts";
import type { Token } from "./tok.sound.ts";

const twoNonEmpty = (a: Token, b: Token): boolean => a !== "" && b !== "";
const outNonEmpty = (_a: Token, _b: Token, res: Token): boolean => res !== "";

export const chooseToken: Refined<
  (a: Token, b: Token) => Token,
  typeof outNonEmpty,
  typeof twoNonEmpty
> = (a, _b) => a;
`;

    // Non-owner chooseToken cannot mint fresh Tokens: chooseToken(tok, tok) === tok is [P]-forced!
    const okRes = checkSources({
      "tok.sound.ts": TOK_OWNER,
      "pass.sound.ts": PASS_MOD,
      "caller.sound.ts": `
import type { Refined } from "sound-ts";
import type { Token } from "./tok.sound.ts";
import { chooseToken } from "./pass.sound.ts";

const tokNonEmpty = (tok: Token): boolean => tok !== "";
const sameTok = (tok: Token, res: Token): boolean => res === tok;

export const keepSame: Refined<(tok: Token) => Token, typeof sameTok, typeof tokNonEmpty> = (
  tok,
) => chooseToken(tok, tok);
`,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    assert.deepEqual(okRes.refuted, []);
    assert.deepEqual(okRes.abstractFailures, []);
    // Under Symbolic Contract Cut, chooseToken is cut to its ensures (`res !== ""`), so Verify.Arith
    // does not unfold its body; Concrete + Abstract PBT respects [P] brand parametricity -> TESTED [T]
    const callerMod = okRes.modules.find((m) => m.modName === "caller")!;
    assert.equal(callerMod.grade, "TESTED");
    assert.equal(callerMod.stratum, "[T]");

    // With two distinct Token inputs, non-owner chooseToken CAN return b instead of a -> ABSTRACT_FAIL
    const badRes = checkSources({
      "tok.sound.ts": TOK_OWNER,
      "pass.sound.ts": PASS_MOD,
      "bad_caller.sound.ts": `
import type { Refined } from "sound-ts";
import type { Token } from "./tok.sound.ts";
import { chooseToken } from "./pass.sound.ts";

const twoNonEmpty = (a: Token, b: Token): boolean => a !== "" && b !== "";
const isFirst = (a: Token, _b: Token, res: Token): boolean => res === a;

export const assumeFirst: Refined<
  (a: Token, b: Token) => Token,
  typeof isFirst,
  typeof twoNonEmpty
> = (a, b) => chooseToken(a, b);
`,
    });
    assert.equal(badRes.ok, false);
    assert.ok(badRes.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));
    assert.ok((badRes.abstractFailures?.length ?? 0) >= 1);
  });

  it("14. Finite-domain [P] discharge: boolean & boolean | undefined PROVED [P], contradictory VACUOUS [E], buggy REFUTED [P]", () => {
    const okFin = checkSources({
      "fin.sound.ts": `
import type { Refined } from "sound-ts";

const isTrue = (b: boolean): boolean => b === true;
const isFalseOut = (_b: boolean, res: boolean): boolean => res === false;

export const requireTrue: Refined<(b: boolean) => boolean, typeof isFalseOut, typeof isTrue> = (
  b,
) => !b;

const optBoolEns = (b: boolean | undefined, res: boolean): boolean =>
  b === undefined ? res === false : res === !b;

export const optBool: Refined<(b: boolean | undefined) => boolean, typeof optBoolEns> = (b) => {
  if (b === undefined) {
    return false;
  }
  return !b;
};
`,
    });
    assert.equal(okFin.ok, true, JSON.stringify(okFin));
    assert.deepEqual(okFin.refuted, []);
    const finMod = okFin.modules.find((m) => m.modName === "fin")!;
    assert.equal(finMod.grade, "PROVED");
    assert.equal(finMod.stratum, "[P]");
    assert.equal(finMod.obligations.length, 2);
    for (const obl of finMod.obligations) {
      assert.equal(obl.kind, "ensures");
      assert.equal(obl.verdict, "PROVED", JSON.stringify(obl));
      assert.equal(obl.stratum, "[P]");
    }

    const vacFin = checkSources({
      "vac_bool.sound.ts": `
import type { Refined } from "sound-ts";

const contra = (b: boolean): boolean => b && !b;
const outTrue = (_b: boolean, res: boolean): boolean => res === true;

export const contraBool: Refined<(b: boolean) => boolean, typeof outTrue, typeof contra> = (b) => b;
`,
    });
    assert.equal(vacFin.ok, true, JSON.stringify(vacFin));
    assert.deepEqual(vacFin.refuted, []);
    const vacMod = vacFin.modules.find((m) => m.modName === "vac_bool")!;
    assert.equal(vacMod.grade, "VACUOUS");
    assert.equal(vacMod.stratum, "[S]");
    assert.equal(vacMod.obligations.length, 1);
    assert.equal(vacMod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(vacMod.obligations[0]?.stratum, "[S]");
    assert.equal(vacMod.obligations[0]?.trials, 0);
    assert.equal(vacMod.obligations[0]?.valid, 0);

    const badFin = checkSources({
      "bad_bool.sound.ts": `
import type { Refined } from "sound-ts";

const negEns = (b: boolean, res: boolean): boolean => res === !b;
export const buggyBool: Refined<(b: boolean) => boolean, typeof negEns> = (b) => b;
`,
    });
    assert.equal(badFin.ok, false);
    assert.ok(badFin.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    assert.equal(badFin.refuted?.length, 1);
    assert.equal(badFin.refuted?.[0]?.kind, "ensures");
    assert.equal(badFin.refuted?.[0]?.fnName, "buggyBool");
    assert.equal(badFin.refuted?.[0]?.verdict, "REFUTED");
    assert.equal(badFin.refuted?.[0]?.stratum, "[P]");
    assert.equal(badFin.refuted?.[0]?.counterexample, "b = false");
  });

  it("15. Unified CallObl finite-domain [P]: same-module & cross-module callRequires PROVED [P] and REFUTED [P]", () => {
    const FLAGS_MOD = `
import type { Refined } from "sound-ts";

const isTrue = (b: boolean): boolean => b === true;
const outTrue = (_b: boolean, res: boolean): boolean => res === true;

export const onlyTrue: Refined<(b: boolean) => boolean, typeof outTrue, typeof isTrue> = (b) => b;
`;

    const okCalls = checkSources({
      "flags.sound.ts": FLAGS_MOD,
      "use_flags.sound.ts": `
import type { Refined } from "sound-ts";
import { onlyTrue } from "./flags.sound.ts";

const isFalse = (b: boolean): boolean => b === false;
const outTrue = (_b: boolean, res: boolean): boolean => res === true;

const localOnlyFalse: Refined<(b: boolean) => boolean, typeof outTrue, typeof isFalse> = (b) => !b;

export function dispatchFlag(b: boolean): boolean {
  if (b) {
    return onlyTrue(b);
  }
  return localOnlyFalse(b);
}
`,
    });
    assert.equal(okCalls.ok, true, JSON.stringify(okCalls));
    assert.deepEqual(okCalls.refuted, []);
    const flagsMod = okCalls.modules.find((m) => m.modName === "flags")!;
    const useMod = okCalls.modules.find((m) => m.modName === "use_flags")!;
    assert.equal(flagsMod.grade, "PROVED");
    assert.equal(flagsMod.stratum, "[P]");
    assert.equal(useMod.grade, "PROVED");
    assert.equal(useMod.stratum, "[P]");
    assert.equal(useMod.obligations.length, 3);
    assert.ok(
      useMod.obligations.some(
        (o) =>
          o.kind === "callRequires" &&
          o.fnName === "dispatchFlag" &&
          o.calleeMod === "flags" &&
          o.calleeName === "onlyTrue" &&
          o.verdict === "PROVED" &&
          o.stratum === "[P]",
      ),
      JSON.stringify(useMod.obligations),
    );
    assert.ok(
      useMod.obligations.some(
        (o) =>
          o.kind === "callRequires" &&
          o.fnName === "dispatchFlag" &&
          o.calleeMod === "use_flags" &&
          o.calleeName === "localOnlyFalse" &&
          o.verdict === "PROVED" &&
          o.stratum === "[P]",
      ),
      JSON.stringify(useMod.obligations),
    );

    const badCalls = checkSources({
      "flags.sound.ts": FLAGS_MOD,
      "bad_flags.sound.ts": `
import type { Refined } from "sound-ts";
import { onlyTrue } from "./flags.sound.ts";

const isFalse = (b: boolean): boolean => b === false;
const outTrue = (_b: boolean, res: boolean): boolean => res === true;
const localOnlyFalse: Refined<(b: boolean) => boolean, typeof outTrue, typeof isFalse> = (b) => !b;

export function badCross(b: boolean): boolean {
  return onlyTrue(b);
}

export function badLocal(b: boolean): boolean {
  return localOnlyFalse(b);
}
`,
    });
    assert.equal(badCalls.ok, false);
    assert.ok(badCalls.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    const crossRef = badCalls.refuted?.find(
      (o) =>
        o.kind === "callRequires" &&
        o.fnName === "badCross" &&
        o.calleeMod === "flags" &&
        o.calleeName === "onlyTrue",
    );
    assert.ok(crossRef, JSON.stringify(badCalls.refuted));
    assert.equal(crossRef.verdict, "REFUTED");
    assert.equal(crossRef.stratum, "[P]");
    assert.equal(crossRef.counterexample, "b = false");

    const localRef = badCalls.refuted?.find(
      (o) =>
        o.kind === "callRequires" &&
        o.fnName === "badLocal" &&
        o.calleeMod === "bad_flags" &&
        o.calleeName === "localOnlyFalse",
    );
    assert.ok(localRef, JSON.stringify(badCalls.refuted));
    assert.equal(localRef.verdict, "REFUTED");
    assert.equal(localRef.stratum, "[P]");
    assert.equal(localRef.counterexample, "b = true");
  });

  it("16. Point-branch callRequires: linear PROVED [P], nonlinear reports TESTED [T] (valid >= 1) while nonlinear singleton ensures stays VACUOUS [E]", () => {
    const res = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "point_branch.sound.ts": `
import { clamp } from "./math.sound.ts";

export function clampSpecial(x: bigint): bigint {
  if (x === 42n) {
    return clamp(x, 0n, 100n);
  }
  return x;
}
`,
      "nonlin_point.sound.ts": `
import type { Refined } from "sound-ts";

const prodPosReq = (a: bigint, b: bigint): boolean => a * b > 0n;
const prodPosEns = (_a: bigint, _b: bigint, res: bigint): boolean => res > 0n;
const needProdPos: Refined<(a: bigint, b: bigint) => bigint, typeof prodPosEns, typeof prodPosReq> = (
  a,
  b,
) => a * b;

export function callOn42(x: bigint): bigint {
  if (x === 42n) {
    return needProdPos(x, x);
  }
  return x;
}
`,
      "singleton_ens.sound.ts": `
import type { Refined } from "sound-ts";

const is42 = (x: bigint): boolean => x === 42n;
const sqPos = (_x: bigint, res: bigint): boolean => res > 0n;

export const only42Sq: Refined<(x: bigint) => bigint, typeof sqPos, typeof is42> = (x) => x * x;
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const pointMod = res.modules.find((m) => m.modName === "point_branch")!;
    assert.equal(pointMod.grade, "PROVED", JSON.stringify(pointMod));
    assert.equal(pointMod.stratum, "[P]");
    const callObl = pointMod.obligations.find(
      (o) => o.kind === "callRequires" && o.fnName === "clampSpecial" && o.calleeName === "clamp",
    );
    assert.ok(callObl, JSON.stringify(pointMod.obligations));
    assert.equal(callObl.verdict, "PROVED");
    assert.equal(callObl.stratum, "[P]");

    const nlPointMod = res.modules.find((m) => m.modName === "nonlin_point")!;
    assert.equal(nlPointMod.grade, "TESTED", JSON.stringify(nlPointMod));
    assert.equal(nlPointMod.stratum, "[T]");
    const nlCallObl = nlPointMod.obligations.find(
      (o) => o.kind === "callRequires" && o.fnName === "callOn42" && o.calleeName === "needProdPos",
    );
    assert.ok(nlCallObl, JSON.stringify(nlPointMod.obligations));
    assert.equal(nlCallObl.verdict, "TESTED");
    assert.equal(nlCallObl.stratum, "[T]");
    assert.equal(nlCallObl.valid, 1);

    const singleMod = res.modules.find((m) => m.modName === "singleton_ens")!;
    assert.equal(singleMod.grade, "VACUOUS");
    assert.equal(singleMod.stratum, "[S]");
    assert.equal(singleMod.obligations[0]?.kind, "ensures");
    assert.equal(singleMod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(singleMod.obligations[0]?.valid, 1);

    const badPoint = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "bad_point.sound.ts": `
import { clamp } from "./math.sound.ts";

export function badSpecial(x: bigint): bigint {
  if (x === 42n) {
    return clamp(x, 100n, 0n);
  }
  return x;
}
`,
    });
    assert.equal(badPoint.ok, false);
    const badCall = badPoint.refuted?.find(
      (o) => o.kind === "callRequires" && o.fnName === "badSpecial" && o.calleeName === "clamp",
    );
    assert.ok(badCall, JSON.stringify(badPoint));
    assert.equal(badCall.verdict, "REFUTED");
    assert.equal(badCall.stratum, "[P]");
    assert.equal(badCall.counterexample, "x = 42n");
  });

  it("17. Wave 2 Value Refinement: Refined<bigint, typeof isNonNeg> flow subtyping, if(pred(x)) 0-obligation narrowing, and REFUTED [P]", () => {
    // 17a. Already-refined parameter & predicate narrowing emit ZERO obligations -> PROVED [P]!
    const zeroObl = checkSources({
      "nonneg.sound.ts": `
import type { Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

export function passThrough(n: NonNeg): NonNeg {
  return n;
}

export function narrowPos(x: bigint): NonNeg | undefined {
  if (isNonNeg(x)) {
    return x;
  }
  return undefined;
}

export function narrowNeg(x: bigint): NonNeg {
  if (!isNonNeg(x)) {
    return 0n;
  }
  return x;
}

export function narrowTernary(x: bigint): NonNeg | undefined {
  return isNonNeg(x) ? x : undefined;
}
`,
    });
    assert.equal(zeroObl.ok, true, JSON.stringify(zeroObl));
    const mod = zeroObl.modules.find((m) => m.modName === "nonneg")!;
    // passThrough, narrowPos, narrowTernary emit 0 obligations; narrowNeg only checks literal `0n`!
    assert.ok(
      mod.obligations.every((o) => o.fnName === "narrowNeg"),
      `Expected 0 obligations on passThrough/narrowPos/narrowTernary, got: ${JSON.stringify(mod.obligations)}`,
    );

    // 17b. Arithmetic refinement Intro (`a + b` of two `NonNeg` -> `NonNeg`) PROVED `[P]`
    const arithOk = checkSources({
      "arith.sound.ts": `
import type { Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

export function addNonNeg(a: NonNeg, b: NonNeg): NonNeg {
  return a + b;
}
`,
    });
    assert.equal(arithOk.ok, true, JSON.stringify(arithOk));
    const arithMod = arithOk.modules.find((m) => m.modName === "arith")!;
    assert.equal(arithMod.grade, "PROVED");
    assert.equal(arithMod.stratum, "[P]");
    assert.ok(
      arithMod.obligations.some(
        (o) =>
          o.kind === "refinement" &&
          o.fnName === "addNonNeg" &&
          o.calleeName === "isNonNeg" &&
          o.verdict === "PROVED" &&
          o.stratum === "[P]",
      ),
      JSON.stringify(arithMod.obligations),
    );

    // 17c. Violating NonNeg on return (`a - b`!) or argument -> CONTRACT_REFUTED [P] (`kind = "refinement"`)
    const badSub = checkSources({
      "bad_sub.sound.ts": `
import type { Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

export function badSub(a: NonNeg, b: NonNeg): NonNeg {
  return a - b;
}
`,
    });
    assert.equal(badSub.ok, false);
    assert.ok(badSub.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    const refObl = badSub.refuted?.find(
      (o) => o.kind === "refinement" && o.fnName === "badSub" && o.calleeName === "isNonNeg",
    );
    assert.ok(refObl, JSON.stringify(badSub.refuted));
    assert.equal(refObl.verdict, "REFUTED");
    assert.equal(refObl.stratum, "[P]");
  });

  it("18. Wave 2 Σ×Π Record Refinement (Range) + import type specDeps grade propagation with 0 runtime deps", () => {
    const res = checkSources({
      "range.sound.ts": `
import type { Refined } from "sound-ts";

export const isRange = (r: { readonly min: bigint; readonly max: bigint }): boolean =>
  r.min <= r.max;
export type Range = Refined<{ readonly min: bigint; readonly max: bigint }, typeof isRange>;

const clampRangeEns = (_x: bigint, r: Range, res: bigint): boolean =>
  r.min <= res && res <= r.max;

export const clampRange: Refined<(x: bigint, r: Range) => bigint, typeof clampRangeEns> = (
  x,
  r,
) => {
  if (x < r.min) {
    return r.min;
  }
  if (x > r.max) {
    return r.max;
  }
  return x;
};
`,
      // Pure type-only consumer (`import type { Range }`): 0 runtime deps, YET inherits [T] via specDepNames!
      "consumer.sound.ts": `
import type { Range } from "./range.sound.ts";

export function rangeWidth(r: Range): bigint {
  return r.max - r.min;
}

export function widenRange(r: Range): Range {
  return { min: r.min - 1n, max: r.max + 1n };
}
`,
    });
    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const rangeMod = res.modules.find((m) => m.modName === "range")!;
    const consMod = res.modules.find((m) => m.modName === "consumer")!;
    assert.equal(rangeMod.grade, "PROVED");
    assert.equal(rangeMod.stratum, "[P]");

    assert.deepEqual(consMod.deps, []); // 0 runtime V8 deps!
    assert.equal(consMod.grade, "PROVED");
    assert.equal(consMod.stratum, "[P]");
    assert.ok(
      consMod.obligations.some(
        (o) =>
          o.kind === "refinement" &&
          o.fnName === "widenRange" &&
          o.calleeMod === "range" &&
          o.calleeName === "isRange" &&
          o.verdict === "PROVED",
      ),
      JSON.stringify(consMod.obligations),
    );

    // Pure type-only consumer (`import type { Range }`) with ZERO local obligations inherits [T]
    // from a nonlinear [T] module via specDepNames!
    const pureSpecConsumer = checkSources({
      "range.sound.ts": `
import type { Refined } from "sound-ts";
export const isRange = (r: { readonly min: bigint; readonly max: bigint }): boolean => r.min <= r.max;
export type Range = Refined<{ readonly min: bigint; readonly max: bigint }, typeof isRange>;
export function mkUnitRange(): Range {
  return { min: 0n, max: 1n };
}
export function mkSquaredRange(a: bigint): Range {
  return { min: 0n, max: a * a };
}
`,
      "reader.sound.ts": `
import type { Range } from "./range.sound.ts";
export function span(r: Range): bigint {
  return r.max - r.min;
}
`,
    });
    assert.equal(pureSpecConsumer.ok, true, JSON.stringify(pureSpecConsumer));
    const rangeMod2 = pureSpecConsumer.modules.find((m) => m.modName === "range")!;
    const unitObl = rangeMod2.obligations.find((o) => o.fnName === "mkUnitRange")!;
    assert.equal(unitObl.verdict, "PROVED");
    assert.equal(unitObl.stratum, "[P]");
    assert.equal(rangeMod2.grade, "TESTED");
    const readerMod = pureSpecConsumer.modules.find((m) => m.modName === "reader")!;
    assert.deepEqual(readerMod.deps, []);
    assert.deepEqual(readerMod.obligations, []);
    assert.equal(readerMod.grade, "TESTED");
    assert.equal(readerMod.stratum, "[T]");
  });

  it("19. Wave 2 Opaque Companion Invariant: checked at owner .wrap, assumed downstream while preserving [P] opacity, rejects late companion", () => {
    // 19a. Buggy owner .wrap violating companion invariant is CONTRACT_REFUTED [P]
    const buggyWrap = checkSources({
      "money.sound.ts": `
import { Opaque, Shape, type Infer, type Refined } from "sound-ts";

export const Money = Opaque("Money", Shape.record({ cents: Shape.big }));
const isMoney = (m: Infer<typeof Money>): boolean => Money.unwrap(m).cents >= 0n;
export type Money = Refined<Infer<typeof Money>, typeof isMoney>;

export function badWrap(x: bigint): Money {
  return Money.wrap({ cents: x });
}
`,
    });
    assert.equal(buggyWrap.ok, false);
    const wrapRef = buggyWrap.refuted?.find(
      (o) => o.kind === "refinement" && o.fnName === "badWrap" && o.calleeName === "isMoney",
    );
    assert.ok(wrapRef, JSON.stringify(buggyWrap.refuted));
    assert.equal(wrapRef.verdict, "REFUTED");
    assert.equal(wrapRef.stratum, "[P]");

    // 19b. Non-owner STILL cannot unwrap or read fields of refined Opaque Money ([P] opacity intact!)
    const GOOD_MONEY = `
import { Opaque, Shape, type Infer, type Refined } from "sound-ts";

export const Money = Opaque("Money", Shape.record({ cents: Shape.big }));
const isMoney = (m: Infer<typeof Money>): boolean => Money.unwrap(m).cents >= 0n;
export type Money = Refined<Infer<typeof Money>, typeof isMoney>;

export function getCents(m: Money): bigint {
  return Money.unwrap(m).cents;
}
`;
    assertRejectedCode(
      {
        "money.sound.ts": GOOD_MONEY,
        "sneaky.sound.ts": `
import { Money, type Money as M } from "./money.sound.ts";
export function peek(m: M): bigint {
  return Money.unwrap(m).cents;
}
`,
      },
      "E_UNAUTHORIZED_UNWRAP",
    );

    // 19c. Companion `Refined<Infer<typeof X>, typeof inv>` declared AFTER wrapping/returning X -> E_COMPANION_ORDER
    assertRejectedCode(
      {
        "late.sound.ts": `
import { Opaque, Shape, type Infer, type Refined } from "sound-ts";

export const Money = Opaque("Money", Shape.record({ cents: Shape.big }));

export function sneakWrap(x: bigint): Infer<typeof Money> {
  return Money.wrap({ cents: x });
}

const isMoney = (m: Infer<typeof Money>): boolean => Money.unwrap(m).cents >= 0n;
export type Money = Refined<Infer<typeof Money>, typeof isMoney>;
`,
      },
      "E_COMPANION_ORDER",
    );
  });

  it("20. Wave 2 Boundary Soundness: Shape.refined + Refined<fn, typeof post> = boundary(...), E_BOUNDARY_UNREFINED_SHAPE, E_BOUNDARY_REQUIRES", () => {
    // 20a. Valid boundary with Shape.refined + Refined postcondition directly (no *Core split!)
    const okBoundary = checkSources({
      "api.sound.ts": `
import { Shape, boundary, type Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

const incEns = (x: NonNeg, res: NonNeg): boolean => res === x + 1n && res > 0n;

export const incNonNeg: Refined<(x: NonNeg) => NonNeg, typeof incEns> = boundary(
  [Shape.refined(Shape.big, isNonNeg)],
  (x): NonNeg => x + 1n,
);
`,
    });
    assert.equal(okBoundary.ok, true, JSON.stringify(okBoundary));
    const apiMod = okBoundary.modules.find((m) => m.modName === "api")!;
    assert.equal(apiMod.grade, "PROVED");
    assert.equal(apiMod.stratum, "[P]");
    assert.ok(apiMod.exports.some(([n, s]) => n === "incNonNeg" && s.startsWith("[boundary]")));

    // 20b. Unrefined Shape.big paired with NonNeg param -> E_BOUNDARY_UNREFINED_SHAPE
    assertRejectedCode(
      {
        "bad_boundary.sound.ts": `
import { Shape, boundary, type Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

export const badEntry = boundary(
  [Shape.big],
  (x: NonNeg): bigint => x,
);
`,
      },
      "E_BOUNDARY_UNREFINED_SHAPE",
    );

    // 20c. Wrong predicate in Shape.refined paired with NonNeg param -> E_BOUNDARY_UNREFINED_SHAPE
    assertRejectedCode(
      {
        "wrong_pred.sound.ts": `
import { Shape, boundary, type Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export const isSmall = (n: bigint): boolean => n < 100n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

export const wrongEntry = boundary(
  [Shape.refined(Shape.big, isSmall)],
  (x: NonNeg): bigint => x,
);
`,
      },
      "E_BOUNDARY_UNREFINED_SHAPE",
    );

    // 20d. Precondition _Req on boundary(...) is rejected with E_BOUNDARY_REQUIRES
    assertRejectedCode(
      {
        "bad_req_boundary.sound.ts": `
import { Shape, boundary, type Refined } from "sound-ts";

const isPos = (x: bigint): boolean => x > 0n;
const ens = (_x: bigint, res: bigint): boolean => res > 0n;

export const badReqEntry: Refined<(x: bigint) => bigint, typeof ens, typeof isPos> = boundary(
  [Shape.big],
  (x): bigint => x,
);
`,
      },
      "E_BOUNDARY_REQUIRES",
    );
  });

  it("21. Wave 2 Cycle-Free Predicate Ordering: rejects circular predicates (E_REFINEMENT_CYCLE) and refined predicate params (E_REFINED_PRED_PARAM)", () => {
    // 21a. Forward/circular predicate reference -> E_REFINEMENT_CYCLE
    assertRejectedCode(
      {
        "cycle.sound.ts": `
import type { Refined } from "sound-ts";

export type Bad = Refined<bigint, typeof isBad>;
const isBad = (x: bigint): boolean => x >= 0n;
`,
      },
      "E_REFINEMENT_CYCLE",
    );

    // 21b. Self-referential predicate taking refined type -> E_REFINEMENT_CYCLE
    assertRejectedCode(
      {
        "self_cycle.sound.ts": `
import type { Refined } from "sound-ts";

const badPred = (x: Bad): boolean => x >= 0n;
export type Bad = Refined<bigint, typeof badPred>;
`,
      },
      "E_REFINEMENT_CYCLE",
    );

    // 21c. Predicate whose parameter is itself a refined type -> E_REFINED_PRED_PARAM
    assertRejectedCode(
      {
        "refined_param.sound.ts": `
import type { Refined } from "sound-ts";

const isNonNeg = (x: bigint): boolean => x >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

const isPosFromNonNeg = (x: NonNeg): boolean => x > 0n;
export type Pos = Refined<bigint, typeof isPosFromNonNeg>;
`,
      },
      "E_REFINED_PRED_PARAM",
    );
  });

  it("22. Wave 2 Per-Param-Pool Vacuity & Abstract Mode retRef Filtering: Impossible/Only42 VACUOUS [S] and callee retRef respected", () => {
    // 22a. Unsatisfiable and singleton value refinements stay VACUOUS [S]
    const vacRef = checkSources({
      "vac_ref.sound.ts": `
import type { Refined } from "sound-ts";

const isImpossible = (x: bigint): boolean => x > 10n && x < 5n;
export type Impossible = Refined<bigint, typeof isImpossible>;

const impEns = (_x: Impossible, res: bigint): boolean => res === 42n;
export const fromImpossible: Refined<(x: Impossible) => bigint, typeof impEns> = (x) => x;

const is42 = (x: bigint): boolean => x === 42n;
export type Only42 = Refined<bigint, typeof is42>;

const only42Ens = (_x: Only42, res: bigint): boolean => res === 42n;
export const fromOnly42: Refined<(x: Only42) => bigint, typeof only42Ens> = (x) => x;
`,
    });
    assert.equal(vacRef.ok, true, JSON.stringify(vacRef));
    const vacMod = vacRef.modules.find((m) => m.modName === "vac_ref")!;
    assert.equal(vacMod.grade, "VACUOUS");
    assert.equal(vacMod.stratum, "[S]");
    const impObl = vacMod.obligations.find((o) => o.fnName === "fromImpossible")!;
    const s42Obl = vacMod.obligations.find((o) => o.fnName === "fromOnly42")!;
    assert.equal(impObl.verdict, "VACUOUS");
    assert.equal(impObl.stratum, "[S]");
    assert.equal(impObl.valid, 0);
    // Linear singleton Only42 has concrete witness 42n and is universally proved -> PROVED [P]
    assert.equal(s42Obl.verdict, "PROVED");
    assert.equal(s42Obl.stratum, "[P]");

    // 22b. Abstract Mode filters callee return mutations by BOTH retRef.validAt AND ensures:
    // callee returns NonNeg with ensures `res <= x`, caller relies on `res >= 0n` (from NonNeg) -> PASSES [T]!
    const absRetRef = checkSources({
      "prod.sound.ts": `
import type { Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export type NonNeg = Refined<bigint, typeof isNonNeg>;

const halfEns = (x: NonNeg, res: NonNeg): boolean => res <= x;
export const clampToHalf: Refined<(x: NonNeg) => NonNeg, typeof halfEns> = (x) =>
  x > 10n ? 10n : x;
`,
      "cons.sound.ts": `
import type { Refined } from "sound-ts";
import { clampToHalf, type NonNeg } from "./prod.sound.ts";

const useHalfEns = (x: NonNeg, res: bigint): boolean => 0n <= res && res <= x;
export const useHalf: Refined<(x: NonNeg) => bigint, typeof useHalfEns> = (x) => clampToHalf(x);
`,
    });
    assert.equal(absRetRef.ok, true, JSON.stringify(absRetRef));
    assert.deepEqual(absRetRef.abstractFailures, []);
    assert.deepEqual(absRetRef.refuted, []);
  });

  it("23. Reusable named Shape constants, cross-module Shape imports, InferShape<typeof ...>, and Shape hygiene rejections", () => {
    // 23a. Shared named Shapes (enum, refined, record, opt, union, secret) + InferShape preserving refinements
    const okRes = checkSources({
      "defs.sound.ts": `
import { Secret, Shape, type Infer, type InferShape } from "sound-ts";

export const CurrencyShape = Shape.enum(["USD", "EUR", "JPY"]);
export type Currency = InferShape<typeof CurrencyShape>;

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;

const StrShape = Shape.str;
export const ApiKey = Secret("ApiKey", StrShape);
export type ApiKey = Infer<typeof ApiKey>;

const OkPayloadShape = Shape.record({ cents: NonNegShape, currency: CurrencyShape });
const ErrPayloadShape = Shape.record({ reason: Shape.str });
export const ChargeShape = Shape.union("kind", { ok: OkPayloadShape, err: ErrPayloadShape });
export type Charge = InferShape<typeof ChargeShape>;
`,
      "app.sound.ts": `
import { Brand, Shape, boundary, type Infer, type InferShape } from "sound-ts";
import {
  ApiKey,
  ChargeShape,
  CurrencyShape,
  NonNegShape,
  type Charge,
  type NonNeg,
} from "./defs.sound.ts";

export const SnapshotShape = Shape.record({
  cents: NonNegShape,
  currency: CurrencyShape,
  fallback: Shape.opt(CurrencyShape),
  apiKey: Shape.secret(ApiKey),
});
export type Snapshot = InferShape<typeof SnapshotShape>;

export const TaggedCurrency = Brand("TaggedCurrency", CurrencyShape);
export type TaggedCurrency = Infer<typeof TaggedCurrency>;

export const readCents = boundary([SnapshotShape], (snap: Snapshot): NonNeg => snap.cents);
export const inspectCharge = boundary([ChargeShape], (c: Charge): NonNeg =>
  c.kind === "ok" ? c.cents : 0n,
);
export const tagUsd = (): TaggedCurrency => TaggedCurrency.wrap("USD");
`,
      // Type-only import of NonNegShape works in InferShape<typeof ...> and propagates [T] via specDepNames
      "type_only_reader.sound.ts": `
import type { InferShape } from "sound-ts";
import type { NonNegShape } from "./defs.sound.ts";

export type LocalNonNeg = InferShape<typeof NonNegShape>;

export function addLocal(a: LocalNonNeg, b: LocalNonNeg): LocalNonNeg {
  return a + b;
}
`,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    assert.deepEqual(okRes.refuted, []);
    assert.deepEqual(okRes.abstractFailures, []);

    const appMod = okRes.modules.find((m) => m.modName === "app")!;
    // SnapshotShape & ChargeShape validate NonNegShape once at boundary -> zero refinement obligations in readCents
    assert.ok(appMod.obligations.every((o) => o.fnName !== "readCents"));
    assert.deepEqual(appMod.secrets, ["ApiKey"]);

    const readerMod = okRes.modules.find((m) => m.modName === "type_only_reader")!;
    assert.deepEqual(readerMod.deps, []);
    assert.equal(readerMod.grade, "PROVED");
    assert.equal(readerMod.stratum, "[P]");
    assert.ok(
      readerMod.obligations.some(
        (o) =>
          o.kind === "refinement" &&
          o.fnName === "addLocal" &&
          o.calleeName === "isNonNeg" &&
          o.verdict === "PROVED",
      ),
    );

    // 23b. InferShape<typeof NonNegShape> enforces refinement (bad subtraction is REFUTED [P])
    const badInferRef = checkSources({
      "bad_ref.sound.ts": `
import { Shape, type InferShape } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;

export function badSub(a: NonNeg, b: NonNeg): NonNeg {
  return a - b;
}
`,
    });
    assert.equal(badInferRef.ok, false);
    assert.ok(
      badInferRef.refuted?.some(
        (o) => o.kind === "refinement" && o.fnName === "badSub" && o.calleeName === "isNonNeg",
      ),
    );

    // 23c. Rejections: value-imported InferShape, cyclic/forward Shapes, type-only runtime Shape ref,
    // Shape used as runtime data value / callee, refined Secret Shape, top-level refined union variant, annotated Shape const
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { InferShape, Shape } from "sound-ts";
export const S = Shape.str;
export type T = InferShape<typeof S>;
`,
      },
      "E_UNKNOWN_RUNTIME_IMPORT",
    );

    assertRejectedCode(
      {
        "cyc.sound.ts": `
import { Shape } from "sound-ts";
export const AShape = Shape.record({ b: BShape });
export const BShape = Shape.record({ a: AShape });
`,
      },
      "E_SHAPE_CYCLE",
    );

    assertRejectedCode(
      {
        "self_cyc.sound.ts": `
import { Shape } from "sound-ts";
export const LoopShape = Shape.opt(LoopShape);
`,
      },
      "E_SHAPE_CYCLE",
    );

    assertRejectedCode(
      {
        "defs.sound.ts": `
import { Shape } from "sound-ts";
export const CurrencyShape = Shape.enum(["USD", "EUR", "JPY"]);
`,
        "bad_type_only.sound.ts": `
import { boundary } from "sound-ts";
import type { CurrencyShape } from "./defs.sound.ts";
export const f = boundary([CurrencyShape], (c): string => c);
`,
      },
      "E_UNKNOWN_SHAPE",
    );

    assertRejectedCode(
      {
        "as_val.sound.ts": `
import { Shape } from "sound-ts";
export const CurrencyShape = Shape.enum(["USD", "EUR", "JPY"]);
export function leak(): string {
  return CurrencyShape;
}
`,
      },
      "E_SHAPE_AS_VALUE",
    );

    assertRejectedCode(
      {
        "as_call.sound.ts": `
import { Shape } from "sound-ts";
export const CurrencyShape = Shape.enum(["USD", "EUR", "JPY"]);
export function bad(): string {
  return CurrencyShape();
}
`,
      },
      "E_NOT_CALLABLE",
    );

    assertRejectedCode(
      {
        "bad_sec.sound.ts": `
import { Secret, Shape } from "sound-ts";
const isNonEmpty = (s: string): boolean => s !== "";
const NonEmptyShape = Shape.refined(Shape.str, isNonEmpty);
export const K = Secret("K", NonEmptyShape);
`,
      },
      "E_INVALID_SECRET_CARRIER",
    );

    assertRejectedCode(
      {
        "bad_union_var.sound.ts": `
import { Shape } from "sound-ts";
const isPosRec = (r: { readonly x: bigint }): boolean => r.x > 0n;
const RefRec = Shape.refined(Shape.record({ x: Shape.big }), isPosRec);
export const U = Shape.union("kind", { a: RefRec, b: Shape.record({ y: Shape.str }) });
`,
      },
      "E_UNSUPPORTED_SHAPE",
    );

    assertRejectedCode(
      {
        "ann_shape.sound.ts": `
import { Shape } from "sound-ts";
export const BadShape: string = Shape.str;
`,
      },
      "E_SYNTAX",
    );
  });

  it("24. Precondition-only Refined<Fn, undefined, typeof pre>: enforces callRequires, emits 0 ensures, skips Abstract fuzzing, rejects invalid forms", () => {
    const LIB = `
import { Shape, type InferShape, type Refined } from "sound-ts";

export const isNonNeg = (n: bigint): boolean => n >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;

const geReq = (a: bigint, b: bigint): boolean => a >= b;

export const safeSub: Refined<(a: bigint, b: bigint) => NonNeg, undefined, typeof geReq> = (
  a,
  b,
) => a - b;
`;

    // 24a. Precondition-only callee assumes geReq in body (a - b : NonNeg), emits NO ensures,
    // enforces callRequires at caller, and Abstract Mode does NOT falsely fuzz it!
    const okRes = checkSources({
      "lib.sound.ts": LIB,
      "caller.sound.ts": `
import type { Refined } from "sound-ts";
import { safeSub, type NonNeg } from "./lib.sound.ts";

const diffEns = (x: bigint, y: bigint, res: NonNeg): boolean =>
  x >= y ? res === x - y : res === y - x;

export const absDiff: Refined<(x: bigint, y: bigint) => NonNeg, typeof diffEns> = (x, y) => {
  if (x >= y) {
    return safeSub(x, y);
  }
  return safeSub(y, x);
};
`,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    assert.deepEqual(okRes.refuted, []);
    assert.deepEqual(okRes.abstractFailures, []);

    const libMod = okRes.modules.find((m) => m.modName === "lib")!;
    assert.equal(libMod.contracts.length, 1);
    assert.equal(libMod.contracts[0]?.fnName, "safeSub");
    assert.equal(libMod.contracts[0]?.hasReq, true);
    assert.equal(libMod.contracts[0]?.hasEns, false);
    assert.ok(libMod.obligations.every((o) => o.kind !== "ensures"));
    assert.ok(
      libMod.obligations.some(
        (o) => o.kind === "refinement" && o.fnName === "safeSub" && o.calleeName === "isNonNeg",
      ),
    );

    const callerMod = okRes.modules.find((m) => m.modName === "caller")!;
    assert.equal(callerMod.grade, "PROVED");
    assert.equal(callerMod.stratum, "[P]");
    assert.ok(
      callerMod.obligations.some(
        (o) =>
          o.kind === "callRequires" &&
          o.fnName === "absDiff" &&
          o.calleeName === "safeSub" &&
          o.verdict === "PROVED",
      ),
    );

    // 24b. Unguarded call to precondition-only safeSub is CONTRACT_REFUTED [P]
    const badCall = checkSources({
      "lib.sound.ts": LIB,
      "bad_caller.sound.ts": `
import { safeSub, type NonNeg } from "./lib.sound.ts";

export function badDiff(x: bigint, y: bigint): NonNeg {
  return safeSub(x, y);
}
`,
    });
    assert.equal(badCall.ok, false);
    assert.ok(
      badCall.refuted?.some(
        (o) => o.kind === "callRequires" && o.fnName === "badDiff" && o.calleeName === "safeSub",
      ),
    );

    // 24c. Invalid undefined forms are rejected
    assertRejectedCode(
      {
        "bad_val.sound.ts": `
import type { Refined } from "sound-ts";
export type Bad = Refined<bigint, undefined>;
`,
      },
      "E_CONTRACT_TYPE_MISMATCH",
    );

    assertRejectedCode(
      {
        "bad_fn.sound.ts": `
import type { Refined } from "sound-ts";
export const f: Refined<(x: bigint) => bigint, undefined> = (x) => x;
`,
      },
      "E_CONTRACT_TYPE_MISMATCH",
    );

    assertRejectedCode(
      {
        "bad_val_req.sound.ts": `
import type { Refined } from "sound-ts";
const isPos = (x: bigint): boolean => x > 0n;
export type Bad = Refined<bigint, undefined, typeof isPos>;
`,
      },
      "E_CONTRACT_TYPE_MISMATCH",
    );

    assertRejectedCode(
      {
        "bad_boundary_req.sound.ts": `
import { Shape, boundary, type Refined } from "sound-ts";
const isPos = (x: bigint): boolean => x > 0n;
export const f: Refined<(x: bigint) => bigint, undefined, typeof isPos> = boundary(
  [Shape.big],
  (x): bigint => x,
);
`,
      },
      "E_BOUNDARY_REQUIRES",
    );
  });

  it("25. Verify.Arith certified linear-arith prover: Over10+Over10 PROVED [P], nonlinear mul TESTED [T], contradictory VACUOUS [E], buggy REFUTED [P]", () => {
    // 25a. Over10 + Over10 : Over20 (a > 10n && b > 10n => a + b > 20n) -> PROVED [P]
    const overRes = checkSources({
      "over.sound.ts": `
import type { Refined } from "sound-ts";

export const isOver10 = (n: bigint): boolean => n > 10n;
export const isOver20 = (n: bigint): boolean => n > 20n;
export type Over10 = Refined<bigint, typeof isOver10>;
export type Over20 = Refined<bigint, typeof isOver20>;

const sumEns = (a: Over10, b: Over10, res: Over20): boolean => res === a + b && res > 20n;

export const addOver10: Refined<(a: Over10, b: Over10) => Over20, typeof sumEns> = (a, b) => a + b;
`,
    });
    assert.equal(overRes.ok, true, JSON.stringify(overRes));
    assert.deepEqual(overRes.refuted, []);
    const overMod = overRes.modules.find((m) => m.modName === "over")!;
    assert.equal(overMod.grade, "PROVED");
    assert.equal(overMod.stratum, "[P]");
    assert.equal(overMod.obligations.length, 2);
    for (const obl of overMod.obligations) {
      assert.equal(obl.verdict, "PROVED", JSON.stringify(obl));
      assert.equal(obl.stratum, "[P]");
    }

    // 25b. Nonlinear multiplication (a > 0n && b > 0n => a * b > 0n) cleanly falls back to TESTED [T]
    const mulRes = checkSources({
      "nonlin.sound.ts": `
import type { Refined } from "sound-ts";

const posPairReq = (a: bigint, b: bigint): boolean => a > 0n && b > 0n;
const posProdEns = (_a: bigint, _b: bigint, res: bigint): boolean => res > 0n;

export const mulPositive: Refined<
  (a: bigint, b: bigint) => bigint,
  typeof posProdEns,
  typeof posPairReq
> = (a, b) => a * b;
`,
    });
    assert.equal(mulRes.ok, true, JSON.stringify(mulRes));
    assert.deepEqual(mulRes.refuted, []);
    const mulMod = mulRes.modules.find((m) => m.modName === "nonlin")!;
    assert.equal(mulMod.grade, "TESTED");
    assert.equal(mulMod.stratum, "[T]");
    assert.equal(mulMod.obligations.length, 1);
    assert.equal(mulMod.obligations[0]?.verdict, "TESTED");
    assert.equal(mulMod.obligations[0]?.stratum, "[T]");
    assert.ok((mulMod.obligations[0]?.valid ?? 0) >= 16);

    // 25c. Contradictory linear precondition (x > 10n && x < 5n) on ensures MUST stay VACUOUS [S] (NEVER PROVED [P])
    const contraRes = checkSources({
      "contra.sound.ts": `
import type { Refined } from "sound-ts";

const contraReq = (x: bigint): boolean => x > 10n && x < 5n;
const bogusEns = (_x: bigint, res: bigint): boolean => res === 999n;

export const neverRuns: Refined<(x: bigint) => bigint, typeof bogusEns, typeof contraReq> = (x) =>
  x + 1n;
`,
    });
    assert.equal(contraRes.ok, true, JSON.stringify(contraRes));
    assert.deepEqual(contraRes.refuted, []);
    const contraMod = contraRes.modules.find((m) => m.modName === "contra")!;
    assert.equal(contraMod.grade, "VACUOUS");
    assert.equal(contraMod.stratum, "[S]");
    assert.equal(contraMod.obligations.length, 1);
    assert.equal(contraMod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(contraMod.obligations[0]?.stratum, "[S]");
    assert.equal(contraMod.obligations[0]?.valid, 0);

    // 25d. Buggy linear arithmetic postcondition (off-by-one conservation law) -> CONTRACT_REFUTED [P]
    const buggyArith = checkSources({
      "offbyone.sound.ts": `
import type { Refined } from "sound-ts";

const debitReq = (bal: bigint, amt: bigint): boolean => amt >= 0n && bal >= amt;
const debitEns = (bal: bigint, amt: bigint, after: bigint): boolean => after + amt === bal;

export const buggyDebit: Refined<
  (bal: bigint, amt: bigint) => bigint,
  typeof debitEns,
  typeof debitReq
> = (bal, amt) => bal - amt - 1n;
`,
    });
    assert.equal(buggyArith.ok, false);
    assert.ok(buggyArith.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    assert.equal(buggyArith.refuted?.length, 1);
    assert.equal(buggyArith.refuted?.[0]?.verdict, "REFUTED");
    assert.equal(buggyArith.refuted?.[0]?.stratum, "[P]");
    assert.ok(
      buggyArith.refuted?.[0]?.counterexample &&
        buggyArith.refuted[0].counterexample.includes("bal ="),
    );
  });

  it("26. Symbolic Contract Cut Modularity: cuts upstream bodies so weak ensures hits CONTRACT_ABSTRACT_FAIL and nonlinear [T] callee discharges caller symbolically at TESTED [T] (trials=0, never laundering [P])", () => {
    // 26a. Upstream pricing.calcFee has weak ensures (res >= 0n) with body >= 10n:
    // under Symbolic Contract Cut, checkout.run (ensures: res >= 10n) is NOT falsely proved by
    // unfolding calcFee's body, and cleanly reports CONTRACT_ABSTRACT_FAIL!
    const weakCut = checkSources({
      "pricing.sound.ts": `
import type { Refined } from "sound-ts";

const feeEns = (_x: bigint, res: bigint): boolean => res >= 0n;

export const calcFee: Refined<(x: bigint) => bigint, typeof feeEns> = (x) =>
  x >= 0n ? x + 10n : 10n;
`,
      "checkout.sound.ts": `
import type { Refined } from "sound-ts";
import { calcFee } from "./pricing.sound.ts";

const runEns = (_x: bigint, res: bigint): boolean => res >= 10n;

export const run: Refined<(x: bigint) => bigint, typeof runEns> = (x) => calcFee(x);
`,
    });
    assert.equal(weakCut.ok, false, JSON.stringify(weakCut));
    assert.deepEqual(weakCut.refuted, []);
    assert.ok((weakCut.abstractFailures?.length ?? 0) >= 1, JSON.stringify(weakCut));
    assert.ok(weakCut.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));
    const pricingMod = weakCut.modules?.find((m) => m.modName === "pricing")!;
    const checkoutMod = weakCut.modules?.find((m) => m.modName === "checkout")!;
    assert.equal(pricingMod.grade, "PROVED");
    assert.equal(pricingMod.stratum, "[P]");
    assert.equal(checkoutMod.grade, "ABSTRACT_FAIL");

    // 26b. Upstream nl.sq has nonlinear body (x * x) with linear ensures (res >= 0n) -> TESTED [T].
    // Under Stage-2 conditional Symbolic Contract Cut, caller.addTen (`sq(x) + 10n`, ensures `res >= 10n`)
    // discharges symbolically (trials=0, valid=0) purely from nl.sq's linear ensures (without unfolding x * x!),
    // while honestly reporting TESTED [T] & frameCertified=false on the obligation, claim, and module (never [P])!
    const nlCut = checkSources({
      "nl.sound.ts": `
import type { Refined } from "sound-ts";

const sqEns = (_x: bigint, res: bigint): boolean => res >= 0n;

export const sq: Refined<(x: bigint) => bigint, typeof sqEns> = (x) => x * x;
`,
      "caller.sound.ts": `
import type { Refined } from "sound-ts";
import { sq } from "./nl.sound.ts";

const addTenEns = (_x: bigint, res: bigint): boolean => res >= 10n;

export const addTen: Refined<(x: bigint) => bigint, typeof addTenEns> = (x) => sq(x) + 10n;
`,
    });
    assert.equal(nlCut.ok, true, JSON.stringify(nlCut));
    assert.deepEqual(nlCut.refuted, []);
    assert.deepEqual(nlCut.abstractFailures, []);

    const nlMod = nlCut.modules.find((m) => m.modName === "nl")!;
    const callerMod = nlCut.modules.find((m) => m.modName === "caller")!;
    assert.equal(nlMod.grade, "TESTED");
    assert.equal(nlMod.stratum, "[T]");
    assert.equal(nlMod.obligations.length, 1);
    assert.equal(nlMod.obligations[0]?.verdict, "TESTED");
    assert.equal(nlMod.obligations[0]?.stratum, "[T]");

    // Discharged symbolically via Stage-2 conditional A-G (trials=0, valid=0) from nl.sq's linear ensures,
    // honestly labelled TESTED [T] (frameCertified=false) so NO obligation line ever launders [T] into [P]!
    assert.equal(callerMod.obligations.length, 1);
    assert.equal(callerMod.obligations[0]?.fnName, "addTen");
    assert.equal(callerMod.obligations[0]?.verdict, "TESTED");
    assert.equal(callerMod.obligations[0]?.stratum, "[T]");
    assert.equal(callerMod.obligations[0]?.frameCertified, false);
    assert.equal(callerMod.obligations[0]?.trials, 0);
    assert.equal(callerMod.obligations[0]?.valid, 0);
    assert.equal(callerMod.grade, "TESTED");
    assert.equal(callerMod.stratum, "[T]");
  });
});
