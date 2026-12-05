import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { checkSources } from "@sound-ts/cli";
import { Eff, type EffTraceEvent } from "sound-ts";

describe("Algebraic Effects — Cold V8 Runtime (Eff.do / Eff.par / Eff.bracket / Eff.run / Eff.runTraced)", () => {
  it("keeps Eff.do 100% cold: factory is never invoked until Eff.run and runs freshly on Eff.par(job, job) and repeated runs", async () => {
    let factoryCalls = 0;
    let tickCalls = 0;
    const tick = Eff.capability("tick", (tag: string) => {
      tickCalls += 1;
      return `${tag}#${tickCalls}`;
    });

    const job = Eff.do(function* () {
      factoryCalls += 1;
      const a = yield* tick("step");
      return a + "!";
    });

    // Building Eff.do and Eff.par MUST NOT run the generator!
    const both = Eff.par(job, job);
    assert.equal(factoryCalls, 0);
    assert.equal(tickCalls, 0);

    const r1 = await Eff.runTraced(both);
    assert.equal(factoryCalls, 2);
    assert.equal(tickCalls, 2);
    assert.deepEqual(r1.outcome, {
      kind: "ok",
      value: { left: "step#1!", right: "step#2!" },
    });
    assert.deepEqual(r1.trace, [
      { kind: "ext", name: "tick", arg: "step", resp: "step#1" },
      { kind: "ext", name: "tick", arg: "step", resp: "step#2" },
    ]);

    // Running `both` a second time re-invokes factory freshly again
    const r2 = await Eff.run(both);
    assert.equal(factoryCalls, 4);
    assert.equal(tickCalls, 4);
    assert.deepEqual(r2, {
      kind: "ok",
      value: { left: "step#3!", right: "step#4!" },
    });
  });

  it("Eff.bracket guarantees release on Eff.fail and thrown errors, and skips release when acquire fails", async () => {
    const events: string[] = [];
    const db = Eff.resource(
      "db",
      async (id: string) => {
        if (id === "bad-acquire") {
          throw new Error("cannot-connect");
        }
        events.push(`acq:${id}`);
        return { conn: id };
      },
      async (h) => {
        events.push(`rel:${h.conn}`);
      },
    );
    const boom = Eff.capability("boom", (_x: string): string => {
      throw new Error("boom-thrown");
    });

    // 1. Eff.fail inside bracket -> release STILL runs
    const rFail = await Eff.runTraced(
      Eff.bracket(db, "tx1", (h) =>
        Eff.do(function* () {
          return yield* Eff.fail<string>("aborted:" + h.conn);
        }),
      ),
    );
    assert.deepEqual(rFail.outcome, { kind: "err", reason: "aborted:tx1" });
    assert.deepEqual(rFail.trace, [
      { kind: "acquire", resource: "db", handle: { conn: "tx1" } },
      { kind: "release", resource: "db", handle: { conn: "tx1" } },
    ]);

    // 2. Thrown error from capability inside bracket -> release STILL runs
    const rThrow = await Eff.runTraced(
      Eff.bracket(db, "tx2", (h) => boom(h.conn)),
    );
    assert.deepEqual(rThrow.outcome, { kind: "err", reason: "boom-thrown" });
    assert.deepEqual(rThrow.trace, [
      { kind: "acquire", resource: "db", handle: { conn: "tx2" } },
      { kind: "release", resource: "db", handle: { conn: "tx2" } },
    ]);

    // 3. Acquire throws -> NO release event
    const rAcqFail = await Eff.runTraced(
      Eff.bracket(db, "bad-acquire", (_h) => Eff.pure("never")),
    );
    assert.deepEqual(rAcqFail.outcome, { kind: "err", reason: "cannot-connect" });
    assert.deepEqual(rAcqFail.trace, []);
    assert.deepEqual(events, ["acq:tx1", "rel:tx1", "acq:tx2", "rel:tx2"]);
  });

  it("Eff.par waits for sibling bracket cleanup to settle even when the other branch fails immediately", async () => {
    let siblingReleased = false;
    const slowRes = Eff.resource(
      "slow",
      async (name: string) => name,
      async () => {
        await new Promise((resolve) => setTimeout(resolve, 25));
        siblingReleased = true;
      },
    );
    const slowStep = Eff.capability("slowStep", async (x: string) => {
      await new Promise((resolve) => setTimeout(resolve, 15));
      return x;
    });

    const prog = Eff.par(
      Eff.fail<string>("fast-failure"),
      Eff.bracket(slowRes, "h1", (h) => slowStep(h)),
    );
    const res = await Eff.run(prog);
    assert.deepEqual(res, { kind: "err", reason: "fast-failure" });
    // Sibling bracket release MUST have finished before Eff.run resolved!
    assert.equal(siblingReleased, true);
  });

  it("Eff.runTraced supports explicit concurrent mode alongside default deterministic sequential mode", async () => {
    const ping = Eff.capability("ping", (x: string) => `pong:${x}`);
    const prog = Eff.par(ping("a"), ping("b"));
    const seq = await Eff.runTraced(prog);
    const conc = await Eff.runTraced(prog, { mode: "concurrent" });
    assert.deepEqual(seq.outcome, { kind: "ok", value: { left: "pong:a", right: "pong:b" } });
    assert.deepEqual(conc.outcome, { kind: "ok", value: { left: "pong:a", right: "pong:b" } });
    assert.equal(seq.trace.length, 2);
    assert.equal(conc.trace.length, 2);
    const names = (t: readonly EffTraceEvent[]) =>
      t.map((e) => (e.kind === "ext" ? e.arg : "")).sort();
    assert.deepEqual(names(conc.trace), ["a", "b"]);
  });
});

describe("Algebraic Effects — Lean Kernel Soundness & Static Checking", () => {
  it("accepts Eff.do, Eff.bind, Eff.par, Eff.bracket, cold local Eff reuse, narrowing, switch, and Eff<never, A>", () => {
    const res = checkSources({
      "caps.sound.ts": `
import type { Capability, Data, Resource } from "sound-ts";

export type SharedCaps = Data<{
  fetch: Capability<"fetch", string, string | undefined>;
  log: Capability<"log", string, string>;
  conn: Resource<"conn", string, { readonly id: string }>;
}>;
`,
      "app.sound.ts": `
import { Eff, type Capability, type Data, type Resource } from "sound-ts";
import type { SharedCaps } from "./caps.sound.ts";

export const pureInEff = (x: bigint): Eff<never, bigint> => Eff.pure(x + 1n);

export const explicitCombinators = (
  key: string,
  fetch: Capability<"fetch", string, string>,
  conn: Resource<"conn", string, { readonly id: string }>,
): Eff<"fetch" | "conn", string> =>
  Eff.bracket(conn, key, (h) =>
    Eff.bind(fetch(h.id), (v) => Eff.pure(v + ":" + h.id)),
  );

export type Status = Data<{ kind: "ok"; val: string } | { kind: "empty" }>;

export const workflow = (
  key: string,
  caps: SharedCaps,
): Eff<"fetch" | "log" | "conn", Status> =>
  Eff.do(function* () {
    const job = Eff.do(function* () {
      const hit = yield* caps.fetch(key);
      if (hit === undefined) {
        return "miss";
      }
      return hit;
    });
    const pair = yield* Eff.par(job, job);
    const mode: string = pair.left === "miss" ? "empty" : "found";
    switch (mode) {
      case "empty":
        yield* caps.log("miss:" + key);
        return { kind: "empty" };
      default:
        return yield* Eff.bracket(caps.conn, key, (h) =>
          Eff.do(function* () {
            yield* caps.log(h.id + ":" + pair.left + ":" + pair.right);
            return { kind: "ok", val: pair.left };
          }),
        );
    }
  });
`,
    });

    assert.equal(res.ok, true, JSON.stringify(res));
    const appMod = res.modules.find((m) => m.modName === "app")!;
    assert.equal(appMod.effects.length, 3);
    const byFn = new Map(appMod.effects.map((e) => [e.fnName, e]));

    assert.deepEqual(byFn.get("pureInEff")!.allowedCaps, []);
    assert.deepEqual(byFn.get("pureInEff")!.allowedRes, []);
    assert.equal(byFn.get("pureInEff")!.allPurePublic, true);

    assert.deepEqual(byFn.get("explicitCombinators")!.allowedCaps, ["fetch"]);
    assert.deepEqual(byFn.get("explicitCombinators")!.allowedRes, ["conn"]);

    assert.deepEqual(byFn.get("workflow")!.allowedCaps, ["fetch", "log"]);
    assert.deepEqual(byFn.get("workflow")!.allowedRes, ["conn"]);
    assert.equal(byFn.get("workflow")!.stratum, "[P]");
  });

  it("verifies pure Refined CallObls emitted inside Eff.do via frozen Verify/Arith (both PROVED and REFUTED)", () => {
    const okRes = checkSources({
      "ok.sound.ts": `
import { Eff, type Capability, type Refined } from "sound-ts";

const isPos = (n: bigint): boolean => n > 0n;
type Pos = Refined<bigint, typeof isPos>;

const incPos = (n: Pos): bigint => n + 1n;

export const runOk = (
  x: bigint,
  log: Capability<"log", bigint, string>,
): Eff<"log", bigint> =>
  Eff.do(function* () {
    const v = yield* log(x);
    if (x > 0n) {
      return incPos(x);
    }
    return 0n;
  });
`,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    const okMod = okRes.modules[0]!;
    assert.equal(okMod.grade, "PROVED");
    assert.equal(okMod.stratum, "[P]");
    assert.ok(okMod.obligations.some((o) => o.fnName === "runOk" && o.verdict === "PROVED" && o.stratum === "[P]"));

    const badRes = checkSources({
      "bad.sound.ts": `
import { Eff, type Capability, type Refined } from "sound-ts";

const isPos = (n: bigint): boolean => n > 0n;
type Pos = Refined<bigint, typeof isPos>;

const incPos = (n: Pos): bigint => n + 1n;

export const runBad = (
  x: bigint,
  log: Capability<"log", bigint, string>,
): Eff<"log", bigint> =>
  Eff.do(function* () {
    yield* log(x);
    return incPos(x);
  });
`,
    });
    assert.equal(badRes.ok, false);
    assert.equal(badRes.refuted?.length, 1);
    assert.equal(badRes.refuted?.[0]?.fnName, "runBad");
    assert.equal(badRes.refuted?.[0]?.verdict, "REFUTED");
  });

  it("tracks Secret observability on capabilities & return types and rejects leaking Secret to public capabilities", () => {
    const okRes = checkSources({
      "sec.sound.ts": `
import { Eff, Secret, Shape, type Capability, type Data, type Infer } from "sound-ts";

export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;

export type SecCaps = Data<{
  gateway: Capability<"gateway", { readonly key: ApiKey; readonly msg: string }, string>;
  log: Capability<"log", string, string>;
}>;

export const publicOut = (
  key: ApiKey,
  caps: SecCaps,
): Eff<"gateway" | "log", string> =>
  Eff.do(function* () {
    const r = yield* caps.gateway({ key, msg: "go" });
    yield* caps.log(r);
    return r;
  });

export const secretOut = (
  key: ApiKey,
  caps: SecCaps,
): Eff<"log", ApiKey> =>
  Eff.do(function* () {
    yield* caps.log("opaque");
    return key;
  });
`,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    const secMod = okRes.modules[0]!;
    const pubFn = secMod.effects.find((e) => e.fnName === "publicOut")!;
    assert.deepEqual(pubFn.obsCaps, ["log"]);
    assert.deepEqual(pubFn.secretCaps, ["gateway"]);
    assert.equal(pubFn.allPurePublic, true);
    const secFn = secMod.effects.find((e) => e.fnName === "secretOut")!;
    assert.equal(secFn.allPurePublic, false);

    // Passing Secret directly to a public string capability MUST fail typechecking!
    const leakRes = checkSources({
      "leak.sound.ts": `
import { Eff, Secret, Shape, type Capability, type Infer } from "sound-ts";

export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;

export const badLeak = (
  key: ApiKey,
  log: Capability<"log", string, string>,
): Eff<"log", string> =>
  Eff.do(function* () {
    return yield* log(key);
  });
`,
    });
    assert.equal(leakRes.ok, false);
    assert.equal(leakRes.diagnostics?.[0]?.code, "E_TYPE_MISMATCH");
  });

  it("rejects undeclared capabilities & resources with E_UNDECLARED_CAP", () => {
    const capRes = checkSources({
      "undeclared_cap.sound.ts": `
import { Eff, type Capability } from "sound-ts";

export const f = (
  log: Capability<"log", string, string>,
  net: Capability<"net", string, string>,
): Eff<"log", string> =>
  Eff.do(function* () {
    yield* log("ok");
    return yield* net("sneaky");
  });
`,
    });
    assert.equal(capRes.ok, false);
    assert.equal(capRes.diagnostics?.[0]?.code, "E_UNDECLARED_CAP");

    const resRes = checkSources({
      "undeclared_res.sound.ts": `
import { Eff, type Resource } from "sound-ts";

export const f = (
  db: Resource<"db", string, string>,
): Eff<never, string> =>
  Eff.bracket(db, "k", (h) => Eff.pure(h));
`,
    });
    assert.equal(resRes.ok, false);
    assert.equal(resRes.diagnostics?.[0]?.code, "E_UNDECLARED_CAP");
  });

  it("rejects Eff/Capability/Resource and effectful calls inside pure functions with E_EFF_IN_PURE", () => {
    const cases: readonly (readonly [string, string])[] = [
      [
        "effPure in pure fn",
        `
import { Eff } from "sound-ts";
export const bad = (x: bigint): bigint => {
  const e = Eff.pure(x);
  return x;
};
`,
      ],
      [
        "Capability param in pure fn",
        `
import type { Capability } from "sound-ts";
export const bad = (log: Capability<"log", string, string>): string => "nope";
`,
      ],
      [
        "calling effectful fn from pure fn",
        `
import { Eff } from "sound-ts";
const effFn = (x: bigint): Eff<never, bigint> => Eff.pure(x);
export const pureCaller = (x: bigint): bigint => {
  const e = effFn(x);
  return x;
};
`,
      ],
    ];

    for (const [label, src] of cases) {
      const res = checkSources({ "bad.sound.ts": src });
      assert.equal(res.ok, false, `${label} should fail`);
      assert.equal(res.diagnostics?.[0]?.code, "E_EFF_IN_PURE", `${label}: ${JSON.stringify(res.diagnostics)}`);
    }
  });

  it("rejects Eff/Capability/Resource inside Refined predicates with E_EFF_IN_PRED", () => {
    const cases: readonly (readonly [string, string])[] = [
      [
        "Eff.pure inside predicate",
        `
import { Eff, type Refined } from "sound-ts";
const badPred = (x: bigint): boolean => {
  const e = Eff.pure(x);
  return x > 0n;
};
export type Pos = Refined<bigint, typeof badPred>;
`,
      ],
      [
        "predicate returning Eff",
        `
import { Eff, type Refined } from "sound-ts";
const badPred = (x: bigint): Eff<never, boolean> => Eff.pure(x > 0n);
export type Pos = Refined<bigint, typeof badPred>;
`,
      ],
      [
        "Refined wrapping Eff",
        `
import { Eff, type Refined } from "sound-ts";
const ok = (x: bigint): boolean => x > 0n;
export type BadEff = Refined<Eff<never, bigint>, typeof ok>;
`,
      ],
    ];

    for (const [label, src] of cases) {
      const res = checkSources({ "bad_pred.sound.ts": src });
      assert.equal(res.ok, false, `${label} should fail`);
      assert.equal(res.diagnostics?.[0]?.code, "E_EFF_IN_PRED", `${label}: ${JSON.stringify(res.diagnostics)}`);
    }
  });

  it("rejects forbidden statements & outer-only Eff builders/runners with E_EFF_UNSUPPORTED_STMT", () => {
    const cases: readonly (readonly [string, string])[] = [
      [
        "bare yield without *",
        `
import { Eff, type Capability } from "sound-ts";
export const f = (log: Capability<"log", string, string>): Eff<"log", string> =>
  Eff.do(function* () {
    yield log("no star");
    return "x";
  });
`,
      ],
      [
        "yield* in expression position",
        `
import { Eff, type Capability } from "sound-ts";
export const f = (get: Capability<"get", string, bigint>): Eff<"get", bigint> =>
  Eff.do(function* () {
    const x = (yield* get("a")) + 1n;
    return x;
  });
`,
      ],
      [
        "for loop inside Eff.do",
        `
import { Eff } from "sound-ts";
export const f = (): Eff<never, bigint> =>
  Eff.do(function* () {
    for (let i = 0; i < 3; i++) {}
    return 1n;
  });
`,
      ],
      [
        "while loop inside Eff.do",
        `
import { Eff } from "sound-ts";
export const f = (): Eff<never, bigint> =>
  Eff.do(function* () {
    while (false) {}
    return 1n;
  });
`,
      ],
      [
        "try/catch inside Eff.do",
        `
import { Eff } from "sound-ts";
export const f = (): Eff<never, bigint> =>
  Eff.do(function* () {
    try { return 1n; } catch { return 2n; }
  });
`,
      ],
      [
        "let inside Eff.do",
        `
import { Eff } from "sound-ts";
export const f = (): Eff<never, bigint> =>
  Eff.do(function* () {
    let x = 1n;
    return x;
  });
`,
      ],
      [
        "Eff.run inside *.sound.ts",
        `
import { Eff } from "sound-ts";
export const f = (): Eff<never, bigint> => Eff.run(Eff.pure(1n));
`,
      ],
      [
        "Eff.capability inside *.sound.ts",
        `
import { Eff } from "sound-ts";
export const f = (): Eff<never, bigint> => {
  const c = Eff.capability("x", (a: string) => a);
  return Eff.pure(1n);
};
`,
      ],
      [
        "Eff.resource inside *.sound.ts",
        `
import { Eff } from "sound-ts";
export const f = (): Eff<never, bigint> => {
  const r = Eff.resource("x", (a: string) => a, (_h: string) => {});
  return Eff.pure(1n);
};
`,
      ],
      [
        "boundary returning Eff",
        `
import { Eff, Shape, boundary } from "sound-ts";
export const f = boundary([Shape.big], (x): Eff<never, bigint> => Eff.pure(x));
`,
      ],
    ];

    for (const [label, src] of cases) {
      const res = checkSources({ "bad_stmt.sound.ts": src });
      assert.equal(res.ok, false, `${label} should fail`);
      assert.equal(
        res.diagnostics?.[0]?.code,
        "E_EFF_UNSUPPORTED_STMT",
        `${label}: ${JSON.stringify(res.diagnostics)}`,
      );
    }
  });

  it("gates Eff, Capability, and Resource strictly on imports from 'sound-ts'", () => {
    const missingEff = checkSources({
      "no_eff.sound.ts": `
export const f = (x: bigint): Eff<never, bigint> => Eff.pure(x);
`,
    });
    assert.equal(missingEff.ok, false);
    assert.equal(missingEff.diagnostics?.[0]?.code, "E_UNKNOWN_TYPE");

    const missingCap = checkSources({
      "no_cap.sound.ts": `
import { Eff } from "sound-ts";
export const f = (log: Capability<"log", string, string>): Eff<"log", string> => log("hi");
`,
    });
    assert.equal(missingCap.ok, false);
    assert.equal(missingCap.diagnostics?.[0]?.code, "E_UNKNOWN_TYPE");

    const missingRes = checkSources({
      "no_res.sound.ts": `
import { Eff } from "sound-ts";
export const f = (db: Resource<"db", string, string>): Eff<"db", string> =>
  Eff.bracket(db, "k", (h) => Eff.pure(h));
`,
    });
    assert.equal(missingRes.ok, false);
    assert.equal(missingRes.diagnostics?.[0]?.code, "E_UNKNOWN_TYPE");
  });
});
