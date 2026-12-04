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
import { contract } from "sound-ts";

export const clamp = contract(
  {
    requires: (_x, lo, hi) => lo <= hi,
    ensures: (_x, lo, hi, res) => lo <= res && res <= hi,
  },
  (x: bigint, lo: bigint, hi: bigint): bigint => {
    if (x < lo) {
      return lo;
    }
    if (x > hi) {
      return hi;
    }
    return x;
  },
);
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

describe("SoundTS Milestone 1 Contracts (Concrete + Abstract PBT & Graded Evidence)", () => {
  after(() => {
    fs.rmSync(CLI_TMP_DIR, { recursive: true, force: true });
  });

  it("1. promoteAdmin: 2-bit Brand provenance [P] x contract({ ensures }) [T] passes with short-circuit narrowing", () => {
    const res = checkSources({
      "auth.sound.ts": `
import { Brand, Shape, contract, type Infer } from "sound-ts";

export type RawUser = {
  readonly role: string;
  readonly name: string;
};

export const AdminUser = Brand(
  "AdminUser",
  Shape.record({ role: Shape.str, name: Shape.str }),
);
export type AdminUser = Infer<typeof AdminUser>;

export const promoteAdmin = contract(
  {
    ensures: (_raw, res) => res === undefined || (res.role === "admin" && res.name !== ""),
  },
  (raw: RawUser): AdminUser | undefined => {
    if (raw.role === "admin" && raw.name !== "") {
      return AdminUser.wrap(raw);
    }
    return undefined;
  },
);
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

    assert.equal(authMod.grade, "TESTED");
    assert.equal(authMod.stratum, "[T]");
    assert.equal(authMod.wrapGates.length, 1);
    assert.equal(authMod.contracts.length, 1);
    assert.equal(authMod.contracts[0]?.fnName, "promoteAdmin");
    assert.equal(authMod.contracts[0]?.hasReq, false);
    assert.equal(authMod.contracts[0]?.hasEns, true);
    assert.equal(authMod.obligations.length, 1);
    assert.equal(authMod.obligations[0]?.kind, "ensures");
    assert.equal(authMod.obligations[0]?.verdict, "TESTED");
    assert.equal(authMod.obligations[0]?.stratum, "[T]");
    assert.ok((authMod.obligations[0]?.valid ?? 0) >= 16);

    // Type-only consumer has zero runtime deps, zero wrap gates, and stays PROVED [P]
    assert.deepEqual(consumerMod.wrapGates, []);
    assert.equal(consumerMod.grade, "PROVED");
    assert.equal(consumerMod.stratum, "[P]");
  });

  it("2. clamp + pickBounded: Concrete + Abstract PBT [T] passes with block & explicitly annotated contract clauses", () => {
    const res = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "caller.sound.ts": `
import { contract } from "sound-ts";
import { clamp } from "./math.sound.ts";

const requireMax = contract(
  {
    requires: (v: bigint, hi: bigint): boolean => {
      return v <= hi;
    },
    ensures: (v, _hi, res) => res === v,
  },
  (v: bigint, hi: bigint): bigint => v,
);

export const pickBounded = contract(
  {
    requires: (_x, lo, hi) => lo <= hi,
    ensures: (_x, lo, hi, res) => lo <= res && res <= hi,
  },
  (x: bigint, lo: bigint, hi: bigint): bigint => {
    const clamped = clamp(x, lo, hi);
    return requireMax(clamped, hi);
  },
);
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const mathMod = res.modules.find((m) => m.modName === "math")!;
    const callerMod = res.modules.find((m) => m.modName === "caller")!;

    assert.equal(mathMod.grade, "TESTED");
    assert.equal(mathMod.stratum, "[T]");
    assert.equal(mathMod.obligations.length, 1);
    assert.equal(mathMod.obligations[0]?.verdict, "TESTED");

    assert.equal(callerMod.grade, "TESTED");
    assert.equal(callerMod.stratum, "[T]");
    // requireMax ensures + pickBounded ensures + callRequires(clamp) + callRequires(requireMax)
    assert.equal(callerMod.obligations.length, 4);
    for (const obl of callerMod.obligations) {
      assert.equal(obl.verdict, "TESTED", JSON.stringify(obl));
      assert.equal(obl.stratum, "[T]");
      assert.ok(obl.valid >= 16);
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
    assert.match(res.manifest, /contract clamp: requires\(/);
    assert.match(res.manifest, /\[TESTED \[T\]\]/);
  });

  it("3. Buggy clamp: REFUTED by Verify.Witness with concrete counterexample and CONTRACT_REFUTED diagnostic", () => {
    const buggySource = `
import { contract } from "sound-ts";

export const clamp = contract(
  {
    requires: (_x, lo, hi) => lo <= hi,
    ensures: (_x, lo, hi, res) => lo <= res && res <= hi,
  },
  (x: bigint, lo: bigint, hi: bigint): bigint => {
    if (x < lo) {
      return hi + 1n;
    }
    if (x > hi) {
      return hi;
    }
    return x;
  },
);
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

    // Also check real bug `if (x < lo) return hi` with `ensures: x < lo -> res === lo` or returning `lo - 1n`
    const wrongBranch = checkSources({
      "math.sound.ts": `
import { contract } from "sound-ts";

export const clamp = contract(
  {
    requires: (_x, lo, hi) => lo <= hi,
    ensures: (x, lo, hi, res) => lo <= res && res <= hi && (x < lo ? res === lo : true),
  },
  (x: bigint, lo: bigint, hi: bigint): bigint => {
    if (x < lo) {
      return hi;
    }
    if (x > hi) {
      return hi;
    }
    return x;
  },
);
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

    // Upstream math itself remains clean (blaming caller, not callee)
    const mathMod = res.modules?.find((m) => m.modName === "math")!;
    const badMod = res.modules?.find((m) => m.modName === "bad_caller")!;
    assert.equal(mathMod.grade, "TESTED");
    assert.equal(badMod.grade, "REFUTED");
  });

  it("5. Undocumented impl dependency: weak clamp ensures passes Concrete, caught by ABSTRACT_FAIL", () => {
    const res = checkSources({
      "math.sound.ts": `
import { contract } from "sound-ts";

export const clamp = contract(
  {
    requires: (_x, lo, hi) => lo <= hi,
    // WEAK ensures: omits 'res <= hi'!
    ensures: (_x, lo, _hi, res) => lo <= res,
  },
  (x: bigint, lo: bigint, hi: bigint): bigint => {
    if (x < lo) {
      return lo;
    }
    if (x > hi) {
      return hi;
    }
    return x;
  },
);
`,
      "caller.sound.ts": `
import { contract } from "sound-ts";
import { clamp } from "./math.sound.ts";

const requireMax = contract(
  {
    requires: (v, hi) => v <= hi,
    ensures: (v, _hi, res) => res === v,
  },
  (v: bigint, hi: bigint): bigint => v,
);

export const pickBounded = contract(
  {
    requires: (_x, lo, hi) => lo <= hi,
    ensures: (_x, lo, hi, res) => lo <= res && res <= hi,
  },
  (x: bigint, lo: bigint, hi: bigint): bigint => {
    const clamped = clamp(x, lo, hi);
    return requireMax(clamped, hi);
  },
);
`,
    });

    assert.equal(res.ok, false);
    assert.deepEqual(res.refuted, []);
    assert.ok((res.abstractFailures?.length ?? 0) >= 1, JSON.stringify(res));
    assert.ok(res.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));

    const mathMod = res.modules?.find((m) => m.modName === "math")!;
    const callerMod = res.modules?.find((m) => m.modName === "caller")!;
    assert.equal(mathMod.grade, "TESTED");
    assert.equal(callerMod.grade, "ABSTRACT_FAIL");

    const absObl = callerMod.obligations.find((o) => o.verdict === "ABSTRACT_FAIL");
    assert.ok(absObl, JSON.stringify(callerMod.obligations));
    assert.ok(absObl.counterexample, "Expected counterexample on ABSTRACT_FAIL");
    assert.match(absObl.abstractDetail ?? "", /callee 'math\.clamp' returned/);
    assert.match(absObl.abstractDetail ?? "", /allowed by its ensures/);
  });

  it("6. Vacuous precondition: honestly reported VACUOUS [E] (never TESTED [T], never PROVED [P], propagates [E])", () => {
    const res = checkSources({
      "vac.sound.ts": `
import { contract } from "sound-ts";

export const impossible = contract(
  {
    requires: (x) => x > 10n && x < 5n,
    ensures: (_x, res) => res === 42n,
  },
  (x: bigint): bigint => x,
);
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
    assert.equal(vacMod.stratum, "[E]");
    assert.notEqual(vacMod.grade, "TESTED");
    assert.notEqual(vacMod.grade, "PROVED");
    assert.equal(vacMod.obligations.length, 1);
    assert.equal(vacMod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(vacMod.obligations[0]?.stratum, "[E]");
    assert.equal(vacMod.obligations[0]?.valid, 0);
    assert.equal(downMod.stratum, "[E]");
    assert.match(res.manifest, /\[VACUOUS \[E\]\].*WARNING: vacuous\/sparse precondition/);
  });

  it("7. Evidence non-laundering: module depending on [T] stays TESTED [T], independent uncontracted stays PROVED [P]", () => {
    const res = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "wrapper.sound.ts": `
import { clamp } from "./math.sound.ts";

export function clampToUnit(x: bigint): bigint {
  return clamp(x, 0n, 1n);
}
`,
      "pure.sound.ts": `
import { contract } from "sound-ts";

export function addTwo(x: bigint, y: bigint): bigint {
  return x + y;
}

export const alwaysTrue = contract(
  {
    ensures: (_x, _res) => true,
  },
  (x: bigint): bigint => x,
);
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    const mathMod = res.modules.find((m) => m.modName === "math")!;
    const wrapperMod = res.modules.find((m) => m.modName === "wrapper")!;
    const pureMod = res.modules.find((m) => m.modName === "pure")!;

    assert.equal(mathMod.grade, "TESTED");
    assert.equal(mathMod.stratum, "[T]");

    // wrapper depends on [T] math.clamp -> MUST NOT be laundered into PROVED [P]!
    assert.equal(wrapperMod.grade, "TESTED");
    assert.equal(wrapperMod.stratum, "[T]");
    // wrapper's own callRequires(clamp(x, 0n, 1n)) has 0n <= 1n; even if callRequires is TESTED or PROVED, dep is [T]
    assert.notEqual(wrapperMod.grade, "PROVED");
    assert.notEqual(wrapperMod.stratum, "[P]");

    // Independent module with no [T] obligations and no [T] deps remains PROVED [P]
    assert.equal(pureMod.grade, "PROVED");
    assert.equal(pureMod.stratum, "[P]");
  });

  it("8. Rejects invalid contract(...) shapes, nesting, expression misuse, and arity/type mismatches", () => {
    // Empty spec {}
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract({}, (x: bigint): bigint => x);
`,
      },
      "E_SYNTAX",
    );

    // Unknown spec key
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract({ invariant: (x) => x > 0n }, (x: bigint): bigint => x);
`,
      },
      "E_SYNTAX",
    );

    // Duplicate requires key
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract({ requires: (x) => x > 0n, requires: (x) => x < 10n }, (x: bigint): bigint => x);
`,
      },
      "E_SYNTAX",
    );

    // Non-object spec
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract(123n, (x: bigint): bigint => x);
`,
      },
      "E_SYNTAX",
    );

    // Nested contract(contract(...))
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract(
  { requires: (x) => x > 0n },
  contract({ ensures: (_x, r) => r > 0n }, (x: bigint): bigint => x),
);
`,
      },
      "E_SYNTAX",
    );

    // contract(...) inside expression body
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export function f(x: bigint): bigint {
  return contract({ requires: (y) => y > 0n }, (y: bigint): bigint => y);
}
`,
      },
      "E_SYNTAX",
    );

    // Missing param annotation on fn
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract({ requires: (x) => x > 0n }, (x): bigint => x);
`,
      },
      "E_SYNTAX",
    );

    // Type annotation on top-level const = contract(...)
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f: string = contract({ requires: (x) => x !== "" }, (x: string): string => x);
`,
      },
      "E_SYNTAX",
    );

    // requires arity mismatch
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract({ requires: (x) => x > 0n }, (x: bigint, y: bigint): bigint => x + y);
`,
      },
      "E_CONTRACT_ARITY",
    );

    // ensures arity mismatch (missing return param)
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract({ ensures: (x) => x > 0n }, (x: bigint): bigint => x);
`,
      },
      "E_CONTRACT_ARITY",
    );

    // Annotated requires param type mismatch
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract({ requires: (x: string) => x !== "" }, (x: bigint): bigint => x);
`,
      },
      "E_CONTRACT_TYPE_MISMATCH",
    );

    // Annotated ensures return param type mismatch
    assertRejectedCode(
      {
        "bad.sound.ts": `
import { contract } from "sound-ts";
export const f = contract({ ensures: (_x, r: string) => r !== "" }, (x: bigint): bigint => x);
`,
      },
      "E_CONTRACT_TYPE_MISMATCH",
    );
  });

  it("9. CallObl: cross-module Opaque.unwrap requires and imported-constant requires work natively", () => {
    const MONEY_OWNER = `
import { Opaque, Shape, contract, type Infer } from "sound-ts";

export const Money = Opaque("Money", Shape.record({ cents: Shape.big }));
export type Money = Infer<typeof Money>;

export function mkMoney(cents: bigint): Money {
  return Money.wrap({ cents });
}

export function hasFunds(bal: Money, amt: Money): boolean {
  return Money.unwrap(bal).cents >= Money.unwrap(amt).cents;
}

export const withdraw = contract(
  {
    requires: (bal, amt) => Money.unwrap(bal).cents >= Money.unwrap(amt).cents,
    ensures: (bal, amt, res) => Money.unwrap(res).cents === Money.unwrap(bal).cents - Money.unwrap(amt).cents,
  },
  (bal: Money, amt: Money): Money => Money.wrap({ cents: Money.unwrap(bal).cents - Money.unwrap(amt).cents }),
);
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
    assert.equal(walletMod.grade, "TESTED");
    assert.equal(walletMod.stratum, "[T]");
    assert.ok(
      walletMod.obligations.some(
        (o) =>
          o.kind === "callRequires" &&
          o.calleeMod === "money" &&
          o.calleeName === "withdraw" &&
          o.verdict === "TESTED",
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
import { contract } from "sound-ts";
import { MAX } from "./cfg.sound.ts";

export const bounded = contract(
  {
    requires: (x) => 0n <= x && x <= MAX,
    ensures: (x, res) => res === x,
  },
  (x: bigint): bigint => x,
);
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
    assert.equal(appMod.grade, "TESTED");
    assert.ok(
      appMod.obligations.some(
        (o) => o.kind === "callRequires" && o.calleeMod === "lib" && o.calleeName === "bounded",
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

  it("10. Violating callee requires inside an ensures clause is caught as CONTRACT_REFUTED [P]", () => {
    const badEns = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "bad_ens.sound.ts": `
import { contract } from "sound-ts";
import { clamp } from "./math.sound.ts";

export const sneaky = contract(
  {
    ensures: (x, res) => res === clamp(x, 10n, 0n),
  },
  (x: bigint): bigint => x,
);
`,
    });
    assert.equal(badEns.ok, false);
    assert.ok(badEns.diagnostics?.some((d) => d.code === "CONTRACT_REFUTED"));
    const callRef = badEns.refuted?.find(
      (o) => o.kind === "callRequires" && o.fnName === "sneaky" && o.calleeMod === "math" && o.calleeName === "clamp",
    );
    assert.ok(callRef, JSON.stringify(badEns));
    assert.equal(callRef.verdict, "REFUTED");
    assert.equal(callRef.stratum, "[P]");

    // Calls inside ensures guarded by the function's own requires pass cleanly
    const goodEns = checkSources({
      "math.sound.ts": MATH_CLAMP_OK,
      "good_ens.sound.ts": `
import { contract } from "sound-ts";
import { clamp } from "./math.sound.ts";

export const mirrorClamp = contract(
  {
    requires: (_x, lo, hi) => lo <= hi,
    ensures: (x, lo, hi, res) => res === clamp(x, lo, hi),
  },
  (x: bigint, lo: bigint, hi: bigint): bigint => clamp(x, lo, hi),
);
`,
    });
    assert.equal(goodEns.ok, true, JSON.stringify(goodEns));
    assert.deepEqual(goodEns.refuted, []);
  });

  it("11. Distinct-input vacuity check: singleton requires (x === 42n) stays VACUOUS [E], never TESTED", () => {
    const res = checkSources({
      "singleton.sound.ts": `
import { contract } from "sound-ts";

export const only42 = contract(
  {
    requires: (x) => x === 42n,
    ensures: (_x, res) => res === 42n,
  },
  (x: bigint): bigint => x,
);
`,
    });
    assert.equal(res.ok, true, JSON.stringify(res));
    const mod = res.modules.find((m) => m.modName === "singleton")!;
    assert.equal(mod.grade, "VACUOUS");
    assert.equal(mod.stratum, "[E]");
    assert.equal(mod.obligations.length, 1);
    assert.equal(mod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(mod.obligations[0]?.stratum, "[E]");
    assert.equal(mod.obligations[0]?.valid, 1);
  });

  it("12. Multi-arg scraped literal refutation and non-starved Abstract Mode branch coverage", () => {
    const multiLit = checkSources({
      "multi.sound.ts": `
import { contract } from "sound-ts";

export const needle = contract(
  {
    ensures: (_a, _b, _c, res) => res === true,
  },
  (a: bigint, b: bigint, c: bigint): boolean => {
    if (a === 5000n && b === 5000n && c === 5000n) {
      return false;
    }
    return true;
  },
);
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
import { contract } from "sound-ts";

export const clamp = contract(
  {
    requires: (_x, lo, hi) => lo <= hi,
    ensures: (_x, lo, _hi, res) => lo <= res,
  },
  (x: bigint, lo: bigint, hi: bigint): bigint => {
    if (x < lo) {
      return lo;
    }
    if (x > hi) {
      return hi;
    }
    return x;
  },
);
`,
      "branch_caller.sound.ts": `
import { contract } from "sound-ts";
import { clamp } from "./math.sound.ts";

export const guardedPick = contract(
  {
    requires: (_x, lo, hi) => lo <= hi,
    ensures: (_x, lo, hi, res) => lo <= res && res <= hi,
  },
  (x: bigint, lo: bigint, hi: bigint): bigint => {
    if (x > 5n) {
      return clamp(x, lo, hi);
    }
    return lo;
  },
);
`,
    });
    assert.equal(branchAbs.ok, false);
    assert.ok(branchAbs.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));
    assert.ok((branchAbs.abstractFailures?.length ?? 0) >= 1);
  });

  it("13. Abstract Mode respects [P] brand parametricity: non-owner Brand pass-through stays TESTED", () => {
    const TOK_OWNER = `
import { Brand, Shape, type Infer } from "sound-ts";

export const Token = Brand("Token", Shape.str);
export type Token = Infer<typeof Token>;
`;
    const PASS_MOD = `
import { contract } from "sound-ts";
import type { Token } from "./tok.sound.ts";

export const chooseToken = contract(
  {
    requires: (a, b) => a !== "" && b !== "",
    ensures: (_a, _b, res) => res !== "",
  },
  (a: Token, _b: Token): Token => a,
);
`;

    // Non-owner chooseToken cannot mint fresh Tokens: chooseToken(tok, tok) === tok is [P]-forced!
    const okRes = checkSources({
      "tok.sound.ts": TOK_OWNER,
      "pass.sound.ts": PASS_MOD,
      "caller.sound.ts": `
import { contract } from "sound-ts";
import type { Token } from "./tok.sound.ts";
import { chooseToken } from "./pass.sound.ts";

export const keepSame = contract(
  {
    requires: (tok) => tok !== "",
    ensures: (tok, res) => res === tok,
  },
  (tok: Token): Token => chooseToken(tok, tok),
);
`,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    assert.deepEqual(okRes.refuted, []);
    assert.deepEqual(okRes.abstractFailures, []);
    const callerMod = okRes.modules.find((m) => m.modName === "caller")!;
    assert.equal(callerMod.grade, "TESTED");
    assert.equal(callerMod.stratum, "[T]");

    // With two distinct Token inputs, non-owner chooseToken CAN return b instead of a -> ABSTRACT_FAIL
    const badRes = checkSources({
      "tok.sound.ts": TOK_OWNER,
      "pass.sound.ts": PASS_MOD,
      "bad_caller.sound.ts": `
import { contract } from "sound-ts";
import type { Token } from "./tok.sound.ts";
import { chooseToken } from "./pass.sound.ts";

export const assumeFirst = contract(
  {
    requires: (a, b) => a !== "" && b !== "",
    ensures: (a, _b, res) => res === a,
  },
  (a: Token, b: Token): Token => chooseToken(a, b),
);
`,
    });
    assert.equal(badRes.ok, false);
    assert.ok(badRes.diagnostics?.some((d) => d.code === "CONTRACT_ABSTRACT_FAIL"));
    assert.ok((badRes.abstractFailures?.length ?? 0) >= 1);
  });

  it("14. Finite-domain [P] discharge: boolean & boolean | undefined PROVED [P], contradictory VACUOUS [E], buggy REFUTED [P]", () => {
    // 14a. Valid boolean & boolean | undefined (RTy.sum) contracts -> PROVED [P] (fixes finite-domain VACUOUS bug)
    const okFin = checkSources({
      "fin.sound.ts": `
import { contract } from "sound-ts";

export const requireTrue = contract(
  {
    requires: (b) => b === true,
    ensures: (_b, res) => res === false,
  },
  (b: boolean): boolean => !b,
);

export const optBool = contract(
  {
    ensures: (b, res) => (b === undefined ? res === false : res === !b),
  },
  (b: boolean | undefined): boolean => {
    if (b === undefined) {
      return false;
    }
    return !b;
  },
);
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

    // 14b. Contradictory requires (b && !b) on finite domain -> instant VACUOUS [E], NEVER PROVED [P]
    const vacFin = checkSources({
      "vac_bool.sound.ts": `
import { contract } from "sound-ts";

export const contraBool = contract(
  {
    requires: (b) => b && !b,
    ensures: (_b, res) => res === true,
  },
  (b: boolean): boolean => b,
);
`,
    });
    assert.equal(vacFin.ok, true, JSON.stringify(vacFin));
    assert.deepEqual(vacFin.refuted, []);
    const vacMod = vacFin.modules.find((m) => m.modName === "vac_bool")!;
    assert.equal(vacMod.grade, "VACUOUS");
    assert.equal(vacMod.stratum, "[E]");
    assert.equal(vacMod.obligations.length, 1);
    assert.equal(vacMod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(vacMod.obligations[0]?.stratum, "[E]");
    assert.equal(vacMod.obligations[0]?.trials, 0);
    assert.equal(vacMod.obligations[0]?.valid, 0);

    // 14c. Buggy ensures on boolean -> CONTRACT_REFUTED [P] with concrete counterexample
    const badFin = checkSources({
      "bad_bool.sound.ts": `
import { contract } from "sound-ts";

export const buggyBool = contract(
  {
    ensures: (b, res) => res === !b,
  },
  (b: boolean): boolean => b,
);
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
import { contract } from "sound-ts";

export const onlyTrue = contract(
  {
    requires: (b) => b === true,
    ensures: (_b, res) => res === true,
  },
  (b: boolean): boolean => b,
);
`;

    // Guarded same-module + cross-module finite-domain calls -> PROVED [P]
    const okCalls = checkSources({
      "flags.sound.ts": FLAGS_MOD,
      "use_flags.sound.ts": `
import { contract } from "sound-ts";
import { onlyTrue } from "./flags.sound.ts";

const localOnlyFalse = contract(
  {
    requires: (b) => b === false,
    ensures: (_b, res) => res === true,
  },
  (b: boolean): boolean => !b,
);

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

    // Unguarded same-module + cross-module finite-domain calls -> CONTRACT_REFUTED [P] with exact witnesses
    const badCalls = checkSources({
      "flags.sound.ts": FLAGS_MOD,
      "bad_flags.sound.ts": `
import { contract } from "sound-ts";
import { onlyTrue } from "./flags.sound.ts";

const localOnlyFalse = contract(
  {
    requires: (b) => b === false,
    ensures: (_b, res) => res === true,
  },
  (b: boolean): boolean => !b,
);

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
      (o) => o.kind === "callRequires" && o.fnName === "badCross" && o.calleeMod === "flags" && o.calleeName === "onlyTrue",
    );
    assert.ok(crossRef, JSON.stringify(badCalls.refuted));
    assert.equal(crossRef.verdict, "REFUTED");
    assert.equal(crossRef.stratum, "[P]");
    assert.equal(crossRef.counterexample, "b = false");

    const localRef = badCalls.refuted?.find(
      (o) => o.kind === "callRequires" && o.fnName === "badLocal" && o.calleeMod === "bad_flags" && o.calleeName === "localOnlyFalse",
    );
    assert.ok(localRef, JSON.stringify(badCalls.refuted));
    assert.equal(localRef.verdict, "REFUTED");
    assert.equal(localRef.stratum, "[P]");
    assert.equal(localRef.counterexample, "b = true");
  });

  it("16. Point-branch callRequires reports TESTED [T] (valid >= 1), while singleton-requires ensures stays VACUOUS [E]", () => {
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
      "singleton_ens.sound.ts": `
import { contract } from "sound-ts";

export const only42 = contract(
  {
    requires: (x) => x === 42n,
    ensures: (_x, res) => res === 42n,
  },
  (x: bigint): bigint => x,
);
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const pointMod = res.modules.find((m) => m.modName === "point_branch")!;
    assert.equal(pointMod.grade, "TESTED", JSON.stringify(pointMod));
    assert.equal(pointMod.stratum, "[T]");
    const callObl = pointMod.obligations.find(
      (o) => o.kind === "callRequires" && o.fnName === "clampSpecial" && o.calleeName === "clamp",
    );
    assert.ok(callObl, JSON.stringify(pointMod.obligations));
    assert.equal(callObl.verdict, "TESTED");
    assert.equal(callObl.stratum, "[T]");
    assert.equal(callObl.valid, 1);

    const singleMod = res.modules.find((m) => m.modName === "singleton_ens")!;
    assert.equal(singleMod.grade, "VACUOUS");
    assert.equal(singleMod.stratum, "[E]");
    assert.equal(singleMod.obligations[0]?.kind, "ensures");
    assert.equal(singleMod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(singleMod.obligations[0]?.valid, 1);

    // A violating point-branch call is still REFUTED [P] with x = 42n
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
});
