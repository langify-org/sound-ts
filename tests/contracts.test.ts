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

  it("6. Vacuous precondition: honestly reported VACUOUS (never TESTED, never PROVED)", () => {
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
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const vacMod = res.modules.find((m) => m.modName === "vac")!;
    assert.equal(vacMod.grade, "VACUOUS");
    assert.notEqual(vacMod.grade, "TESTED");
    assert.notEqual(vacMod.grade, "PROVED");
    assert.equal(vacMod.obligations.length, 1);
    assert.equal(vacMod.obligations[0]?.verdict, "VACUOUS");
    assert.equal(vacMod.obligations[0]?.valid, 0);
    assert.match(res.manifest, /\[VACUOUS \[T\]\].*WARNING: vacuous\/sparse precondition/);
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
});
