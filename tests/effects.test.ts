import assert from "node:assert/strict";
import { describe, it } from "node:test";
import { checkSources } from "@sound-ts/cli";
import { Eff, Shape, boundary, type Capability, type EffTraceEvent, type Resource } from "sound-ts";

describe("Algebraic Effects — Cold V8 Runtime (Eff.do / Eff.par / Eff.bracket / Eff.run / Eff.runTraced)", () => {
  it("keeps Eff.do 100% cold: factory is never invoked until Eff.run and runs freshly on Eff.par(job, job) and repeated runs", async () => {
    let factoryCalls = 0;
    let tickCalls = 0;
    const tick = Eff.capability("tick", Shape.str, (tag: string) => {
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
      Shape.record({ conn: Shape.str }),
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
    const boom = Eff.capability("boom", Shape.str, (_x: string): string => {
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
      Shape.str,
      async (name: string) => name,
      async () => {
        await new Promise((resolve) => setTimeout(resolve, 25));
        siblingReleased = true;
      },
    );
    const slowStep = Eff.capability("slowStep", Shape.str, async (x: string) => {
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
    const ping = Eff.capability("ping", Shape.str, (x: string) => `pong:${x}`);
    const prog = Eff.par(ping("a"), ping("b"));
    const seq = await Eff.runTraced(prog);
    const conc = await Eff.runTraced(prog, { mode: "concurrent" });
    assert.deepEqual(seq.outcome, { kind: "ok", value: { left: "pong:a", right: "pong:b" } });
    assert.deepEqual(conc.outcome, { kind: "ok", value: { left: "pong:a", right: "pong:b" } });
    assert.equal(Object.isFrozen(seq.outcome), true);
    assert.equal(Object.isFrozen(seq.outcome.kind === "ok" ? seq.outcome.value : undefined), true);
    assert.equal(seq.trace.length, 2);
    assert.equal(conc.trace.length, 2);
    const names = (t: readonly EffTraceEvent[]) =>
      t.map((e) => (e.kind === "ext" ? e.arg : "")).sort();
    assert.deepEqual(names(conc.trace), ["a", "b"]);
  });

  it("quarantines invalid inbound capability responses (bad union tag, number vs bigint, extra field, failed Shape.refined) without entering continuation or trace", async () => {
    const NonNegShape = Shape.refined(Shape.big, (n) => n >= 0n);
    const RespShape = Shape.union("kind", {
      charged: Shape.record({ cents: NonNegShape }),
      declined: Shape.record({ reason: Shape.str }),
    });

    const badPayloads: readonly (readonly [string, unknown])[] = [
      ["bad union tag", { kind: "hacked", cents: 10n }],
      ["number instead of bigint", { kind: "charged", cents: 10 }],
      ["extra field", { kind: "charged", cents: 10n, extra: true }],
      ["failed Shape.refined predicate", { kind: "charged", cents: -5n }],
      ["lone surrogate string", { kind: "declined", reason: "\uD800" }],
      ["null payload", null],
    ];

    for (const [label, payload] of badPayloads) {
      let continuationEntered = false;
      const cap = Eff.capability("pay", RespShape, async (_req: string) => payload as never);
      const prog = Eff.do(function* () {
        const res = yield* cap("ord-1");
        continuationEntered = true;
        return res.kind;
      });
      const traced = await Eff.runTraced(prog);
      assert.equal(continuationEntered, false, `${label}: invalid payload must never enter continuation`);
      assert.equal(traced.outcome.kind, "err", `${label}: expected err outcome`);
      assert.match(traced.outcome.reason, /capability 'pay' returned invalid value/, label);
      assert.deepEqual(traced.trace, [], `${label}: invalid response must not emit ext trace event`);
    }

    // Constructor guards: forged non-Shape rejected at capability/resource creation time
    assert.throws(
      () => Eff.capability("bad", {} as unknown as typeof Shape.str, (x: string) => x),
      TypeError,
    );
    assert.throws(
      () => Eff.resource("bad", {} as unknown as typeof Shape.str, (x: string) => x, () => {}),
      TypeError,
    );
  });

  it("deep-clones & deep-freezes mutable objects returned by capabilities & resources and final Eff.run results", async () => {
    const sharedMutable = { nested: { score: 10n } };
    const fetchObj = Eff.capability(
      "fetchObj",
      Shape.record({ nested: Shape.record({ score: Shape.big }) }),
      (_k: string) => sharedMutable,
    );

    let seenInside: { readonly nested: { readonly score: bigint } } | undefined;
    const prog = Eff.do(function* () {
      const val = yield* fetchObj("k");
      assert.equal(Object.isFrozen(val), true);
      assert.equal(Object.isFrozen(val.nested), true);
      // Mutating outer handler's object after return MUST NOT affect frozen copy inside Eff!
      sharedMutable.nested.score = 9999n;
      seenInside = val;
      return { wrapped: { value: val.nested.score } };
    });

    const out = await Eff.run(prog);
    assert.equal(out.kind, "ok");
    assert.equal(seenInside?.nested.score, 10n);
    assert.deepEqual(out.value, { wrapped: { value: 10n } });
    assert.equal(Object.isFrozen(out.value), true);
    assert.equal(Object.isFrozen(out.value.wrapped), true);
  });

  it("quarantines invalid resource handles from acquire cleanly WITHOUT calling release", async () => {
    let releaseCalls = 0;
    let useEntered = false;
    const NonEmptyId = Shape.refined(Shape.str, (s) => s.length > 0);
    const HandleShape = Shape.record({ txId: NonEmptyId });

    const badRes = Eff.resource(
      "tx",
      HandleShape,
      async (mode: string) =>
        (mode === "empty" ? { txId: "" } : { txId: "ok", extra: 1 }) as unknown as {
          readonly txId: string;
        },
      async () => {
        releaseCalls += 1;
      },
    );

    for (const mode of ["empty", "extra"]) {
      const r = await Eff.runTraced(
        Eff.bracket(badRes, mode, (h) => {
          useEntered = true;
          return Eff.pure(h.txId);
        }),
      );
      assert.equal(r.outcome.kind, "err");
      assert.match(r.outcome.reason, /resource 'tx' acquired invalid handle/);
      assert.deepEqual(r.trace, []);
    }
    assert.equal(useEntered, false);
    assert.equal(releaseCalls, 0);

    // Valid mutable handle is deep-frozen for BOTH use and release
    const rawHandle = { txId: "tx-42" };
    let releasedTxId = "";
    const goodRes = Eff.resource(
      "tx",
      HandleShape,
      async (_arg: string) => rawHandle,
      async (h) => {
        assert.equal(Object.isFrozen(h), true);
        releasedTxId = h.txId;
      },
    );
    const okRun = await Eff.runTraced(
      Eff.bracket(goodRes, "go", (h) => {
        assert.equal(Object.isFrozen(h), true);
        rawHandle.txId = "mutated-outer";
        return Eff.pure(h.txId);
      }),
    );
    assert.deepEqual(okRun.outcome, { kind: "ok", value: "tx-42" });
    assert.equal(releasedTxId, "tx-42");
  });

  it("boundary([DataShapes..., CapShapes...], (data..., caps...): Eff<...>) validates data, per-slot (name, resShape) caps, and rejects swaps/weak shapes/raw functions/hazards", async () => {
    const NonNegShape = Shape.refined(Shape.big, (n) => n >= 0n);
    const DbHandleShape = Shape.record({ id: Shape.str });
    const logCap = Eff.capability("log", Shape.str, (s: string) => `logged:${s}`);
    const otherCap = Eff.capability("other", Shape.str, (s: string) => `other:${s}`);
    const dbRes = Eff.resource(
      "db",
      DbHandleShape,
      (k: string) => ({ id: k }),
      () => {},
    );

    type MyCaps = {
      readonly log: Capability<"log", string, string>;
      readonly db: Resource<"db", string, { readonly id: string }>;
    };

    const MyCapsShape = Shape.capRecord({
      log: Shape.cap("log", Shape.str),
      db: Shape.res("db", DbHandleShape),
    });

    const entry = boundary(
      [NonNegShape, MyCapsShape],
      (n, caps: MyCaps): Eff<"log" | "db", string> =>
        Eff.bracket(caps.db, "h1", (h) =>
          Eff.do(function* () {
            const msg = yield* caps.log(`${h.id}:${n}`);
            return msg;
          }),
        ),
    );

    const capsObj = { log: logCap, db: dbRes };
    const eff = entry(5n, capsObj);
    // Mutating caller's caps object after boundary call MUST NOT affect the frozen clone!
    (capsObj as { log: unknown }).log = () => Eff.pure("hijacked");
    const runOk = await Eff.run(eff);
    assert.deepEqual(runOk, { kind: "ok", value: "logged:h1:5" });

    // Rejects invalid data arg, wrong arity, raw function cap, forged resource, getter/symbol/empty/cyclic caps, non-Eff return
    assert.throws(() => entry(-1n, { log: logCap, db: dbRes }), TypeError);
    assert.throws(() => (entry as (...a: unknown[]) => unknown)(5n), TypeError);
    assert.throws(
      () => entry(5n, { log: ((s: string) => Eff.pure(s)) as MyCaps["log"], db: dbRes }),
      TypeError,
    );
    assert.throws(
      () => entry(5n, { log: logCap, db: {} as MyCaps["db"] }),
      TypeError,
    );
    // Per-slot hardening: name swap, wrong resShape, resource in cap slot, cap in res slot, missing/extra fields
    assert.throws(
      () => entry(5n, { log: otherCap as unknown as MyCaps["log"], db: dbRes }),
      /capability name mismatch/,
    );
    assert.throws(
      () =>
        entry(5n, {
          log: Eff.capability("log", Shape.big, () => 1n) as unknown as MyCaps["log"],
          db: dbRes,
        }),
      /response Shape does not match/,
    );
    assert.throws(
      () =>
        entry(5n, {
          log: dbRes as unknown as MyCaps["log"],
          db: dbRes,
        }),
      /expected Capability 'log'/,
    );
    assert.throws(
      () =>
        entry(5n, {
          log: logCap,
          db: logCap as unknown as MyCaps["db"],
        }),
      /expected Resource 'db'/,
    );
    assert.throws(
      () =>
        entry(5n, {
          log: logCap,
          db: Eff.resource("db", Shape.record({ wrong: Shape.str }), () => ({ wrong: "x" }), () => {}) as unknown as MyCaps["db"],
        }),
      /handle Shape does not match/,
    );
    assert.throws(
      () => entry(5n, { log: logCap } as unknown as MyCaps),
      /missing required capability\/resource field/,
    );
    assert.throws(
      () => entry(5n, { log: logCap, db: dbRes, extra: otherCap } as unknown as MyCaps),
      /unexpected extra field/,
    );
    const getterCaps = {
      get log() {
        return logCap;
      },
      db: dbRes,
    };
    assert.throws(() => entry(5n, getterCaps as MyCaps), TypeError);
    const symCaps = { log: logCap, db: dbRes, [Symbol("k")]: logCap };
    assert.throws(() => entry(5n, symCaps as MyCaps), TypeError);
    assert.throws(() => entry(5n, {} as MyCaps), TypeError);
    const cyclicCaps: Record<string, unknown> = { log: logCap };
    cyclicCaps["self"] = cyclicCaps;
    assert.throws(() => entry(5n, cyclicCaps as MyCaps), TypeError);

    // Non-Eff return from effectful boundary with trailing cap param MUST throw TypeError
    const forgedNonEff = boundary(
      [Shape.str, MyCapsShape],
      ((_s: string, _c: MyCaps) => "not-an-eff") as unknown as (
        s: string,
        c: MyCaps,
      ) => Eff<"log", string>,
    );
    assert.throws(() => forgedNonEff("hi", { log: logCap, db: dbRes }), TypeError);

    // Weak unrefined capability resShape rejected when Shape.refined expected!
    const isPos = (n: bigint): boolean => n > 0n;
    const PosShape = Shape.refined(Shape.big, isPos);
    const PosCapShape = Shape.cap("score", PosShape);
    const scoreEntry = boundary(
      [Shape.str, PosCapShape],
      (k, score: Capability<"score", string, bigint>): Eff<"score", bigint> => score(k),
    );
    const strongScore = Eff.capability("score", PosShape, () => 42n);
    const weakScore = Eff.capability("score", Shape.big, () => -99n);
    const differentPredScore = Eff.capability("score", Shape.refined(Shape.big, (n) => n >= 0n), () => 0n);
    assert.deepEqual(await Eff.run(scoreEntry("k", strongScore)), { kind: "ok", value: 42n });
    assert.throws(() => scoreEntry("k", weakScore), /response Shape does not match/);
    assert.throws(() => scoreEntry("k", differentPredScore), /response Shape does not match/);

    // Swapping two capabilities inside a capRecord via `as any` throws TypeError!
    const DualCapsShape = Shape.capRecord({
      fraud: Shape.cap("fraud", Shape.bool),
      log: Shape.cap("log", Shape.str),
    });
    const dualEntry = boundary(
      [Shape.str, DualCapsShape],
      (
        s,
        caps: {
          readonly fraud: Capability<"fraud", string, boolean>;
          readonly log: Capability<"log", string, string>;
        },
      ): Eff<"fraud" | "log", string> =>
        Eff.do(function* () {
          const ok = yield* caps.fraud(s);
          return yield* caps.log(ok ? "ok" : "no");
        }),
    );
    const fraudCap = Eff.capability("fraud", Shape.bool, () => true);
    assert.throws(
      () => dualEntry("ord-1", { fraud: logCap, log: fraudCap } as any),
      /capability name mismatch/,
    );

    // 0-cap Eff boundary works cleanly
    const pureEffEntry = boundary([NonNegShape], (n): Eff<never, bigint> => Eff.pure(n + 1n));
    assert.deepEqual(await Eff.run(pureEffEntry(4n)), { kind: "ok", value: 5n });
    assert.throws(() => pureEffEntry(-1n), TypeError);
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
import { Eff, Shape } from "sound-ts";
export const f = (): Eff<never, bigint> => {
  const r = Eff.resource("x", Shape.str, (a: string) => a, (_h: string) => {});
  return Eff.pure(1n);
};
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

  it("supports boundary([DataShapes..., CapShapes...], (data..., caps...): Eff<...>) with [boundary]/[internal] manifest, per-slot CapShape verification, E_BOUNDARY_UNREFINED_SHAPE, and rejects Brand/Opaque/cap shapes", () => {
    const okRes = checkSources({
      "svc.sound.ts": `
import { Eff, Shape, boundary, type Capability, type Data, type InferShape, type Refined } from "sound-ts";

const isNonNeg = (n: bigint): boolean => n >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;

export type Caps = Data<{
  log: Capability<"log", bigint, string>;
}>;

export const CapsShape = Shape.capRecord({
  log: Shape.cap("log", Shape.str),
});

export const entryEff = boundary(
  [NonNegShape, CapsShape],
  (n: NonNeg, caps: Caps): Eff<"log", bigint> =>
    Eff.do(function* () {
      yield* caps.log(n);
      return n + 1n;
    }),
);

export const internalEff = (n: NonNeg, caps: Caps): Eff<"log", bigint> =>
  Eff.do(function* () {
    yield* caps.log(n);
    return n;
  });

export const zeroCapBoundary = boundary(
  [NonNegShape],
  (n): Eff<never, bigint> => Eff.pure(n),
);
`,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    const mod = okRes.modules[0]!;
    const byFn = new Map(mod.effects.map((e) => [e.fnName, e]));
    assert.equal(byFn.get("entryEff")!.isBoundary, true);
    assert.equal(byFn.get("internalEff")!.isBoundary, false);
    assert.equal(byFn.get("zeroCapBoundary")!.isBoundary, true);
    assert.match(okRes.manifest, /effect entryEff: \[boundary\] \(n: bigint\) => Eff<"log", bigint>/);
    assert.match(okRes.manifest, /effect internalEff: \[internal\] \(n: bigint\) => Eff<"log", bigint>/);
    assert.match(okRes.manifest, /effect zeroCapBoundary: \[boundary\] \(n: bigint\) => Eff<never, bigint>/);

    // 1. Unrefined shape paired with refined data param -> E_BOUNDARY_UNREFINED_SHAPE
    const unrefRes = checkSources({
      "bad_unref.sound.ts": `
import { Eff, Shape, boundary, type Capability, type Refined } from "sound-ts";
const isNonNeg = (n: bigint): boolean => n >= 0n;
type NonNeg = Refined<bigint, typeof isNonNeg>;
export const f = boundary(
  [Shape.big, Shape.cap("log", Shape.str)],
  (n: NonNeg, log: Capability<"log", bigint, string>): Eff<"log", bigint> =>
    Eff.do(function* () { yield* log(n); return n; }),
);
`,
    });
    assert.equal(unrefRes.ok, false);
    assert.equal(unrefRes.diagnostics?.[0]?.code, "E_BOUNDARY_UNREFINED_SHAPE");

    // 2. Brand/Opaque data param in Eff boundary -> E_BOUNDARY_TYPE_MISMATCH
    const brandRes = checkSources({
      "bad_brand.sound.ts": `
import { Brand, Eff, Shape, boundary, type Capability, type Infer } from "sound-ts";
const Tok = Brand("Tok", Shape.str);
type Tok = Infer<typeof Tok>;
export const f = boundary(
  [Shape.str, Shape.cap("log", Shape.str)],
  (t: Tok, log: Capability<"log", string, string>): Eff<"log", string> => log(t),
);
`,
    });
    assert.equal(brandRes.ok, false);
    assert.equal(brandRes.diagnostics?.[0]?.code, "E_BOUNDARY_TYPE_MISMATCH");

    // 3. Passing a data Shape for a capability param -> E_BOUNDARY_TYPE_MISMATCH
    const capShapeRes = checkSources({
      "bad_cap_shape.sound.ts": `
import { Eff, Shape, boundary, type Capability } from "sound-ts";
export const f = boundary(
  [Shape.str, Shape.str],
  (s: string, log: Capability<"log", string, string>): Eff<"log", string> => log(s),
);
`,
    });
    assert.equal(capShapeRes.ok, false);
    assert.equal(capShapeRes.diagnostics?.[0]?.code, "E_BOUNDARY_TYPE_MISMATCH");

    // 4. Omitting CapShape on an Eff boundary function -> E_BOUNDARY_TYPE_MISMATCH
    const omitCapShape = checkSources({
      "omit_cap_shape.sound.ts": `
import { Eff, Shape, boundary, type Capability } from "sound-ts";
export const f = boundary(
  [Shape.str],
  (s: string, log: Capability<"log", string, string>): Eff<"log", string> => log(s),
);
`,
    });
    assert.equal(omitCapShape.ok, false);
    assert.equal(omitCapShape.diagnostics?.[0]?.code, "E_BOUNDARY_TYPE_MISMATCH");

    // 5. Data parameter after capability parameter -> E_BOUNDARY_TYPE_MISMATCH
    const orderRes = checkSources({
      "bad_order.sound.ts": `
import { Eff, Shape, boundary, type Capability } from "sound-ts";
export const f = boundary(
  [Shape.cap("log", Shape.str), Shape.str],
  (log: Capability<"log", string, string>, s: string): Eff<"log", string> => log(s),
);
`,
    });
    assert.equal(orderRes.ok, false);
    assert.equal(orderRes.diagnostics?.[0]?.code, "E_BOUNDARY_TYPE_MISMATCH");

    // 6. Mismatched capability name in Shape.cap -> E_BOUNDARY_TYPE_MISMATCH
    const badCapName = checkSources({
      "bad_cap_name.sound.ts": `
import { Eff, Shape, boundary, type Capability } from "sound-ts";
export const f = boundary(
  [Shape.str, Shape.cap("other", Shape.str)],
  (s: string, log: Capability<"log", string, string>): Eff<"log", string> => log(s),
);
`,
    });
    assert.equal(badCapName.ok, false);
    assert.equal(badCapName.diagnostics?.[0]?.code, "E_BOUNDARY_TYPE_MISMATCH");

    // 7. Resource vs Capability mismatch -> E_BOUNDARY_TYPE_MISMATCH
    const badResKind = checkSources({
      "bad_res_kind.sound.ts": `
import { Eff, Shape, boundary, type Resource } from "sound-ts";
export const f = boundary(
  [Shape.str, Shape.cap("db", Shape.str)],
  (s: string, db: Resource<"db", string, string>): Eff<"db", string> =>
    Eff.bracket(db, s, (h) => Eff.pure(h)),
);
`,
    });
    assert.equal(badResKind.ok, false);
    assert.equal(badResKind.diagnostics?.[0]?.code, "E_BOUNDARY_TYPE_MISMATCH");

    // 8. Unrefined resShape on Capability / handleShape on Resource -> E_BOUNDARY_UNREFINED_SHAPE
    const unrefCapRes = checkSources({
      "unref_cap_res.sound.ts": `
import { Eff, Shape, boundary, type Capability, type Refined } from "sound-ts";
const isNonNeg = (n: bigint): boolean => n >= 0n;
type NonNeg = Refined<bigint, typeof isNonNeg>;
export const f = boundary(
  [Shape.str, Shape.cap("get", Shape.big)],
  (s: string, get: Capability<"get", string, NonNeg>): Eff<"get", NonNeg> => get(s),
);
`,
    });
    assert.equal(unrefCapRes.ok, false);
    assert.equal(unrefCapRes.diagnostics?.[0]?.code, "E_BOUNDARY_UNREFINED_SHAPE");

    const unrefResHandle = checkSources({
      "unref_res_handle.sound.ts": `
import { Eff, Shape, boundary, type Refined, type Resource } from "sound-ts";
const isNonNeg = (n: bigint): boolean => n >= 0n;
type NonNeg = Refined<bigint, typeof isNonNeg>;
export const f = boundary(
  [Shape.str, Shape.res("db", Shape.big)],
  (s: string, db: Resource<"db", string, NonNeg>): Eff<"db", NonNeg> =>
    Eff.bracket(db, s, (h) => Eff.pure(h)),
);
`,
    });
    assert.equal(unrefResHandle.ok, false);
    assert.equal(unrefResHandle.diagnostics?.[0]?.code, "E_BOUNDARY_UNREFINED_SHAPE");

    // 9. Shape.capRecord missing/extra field -> E_BOUNDARY_TYPE_MISMATCH
    const badCapRecFields = checkSources({
      "bad_cap_rec.sound.ts": `
import { Eff, Shape, boundary, type Capability, type Data } from "sound-ts";
type Caps = Data<{
  a: Capability<"a", string, string>;
  b: Capability<"b", string, string>;
}>;
const BadShape = Shape.capRecord({ a: Shape.cap("a", Shape.str) });
export const f = boundary(
  [Shape.str, BadShape],
  (s: string, caps: Caps): Eff<"a", string> => caps.a(s),
);
`,
    });
    assert.equal(badCapRecFields.ok, false);
    assert.equal(badCapRecFields.diagnostics?.[0]?.code, "E_BOUNDARY_TYPE_MISMATCH");

    // 10. Reject using Shape.cap / Shape.res / Shape.capRecord inside Brand / Opaque / Secret / Shape.record / InferShape
    const capShapeInDataCases: readonly (readonly [string, string])[] = [
      [
        "Brand with Shape.cap",
        `import { Brand, Shape } from "sound-ts"; export const B = Brand("B", Shape.cap("x", Shape.str));`,
      ],
      [
        "Opaque with named CapShape",
        `import { Opaque, Shape } from "sound-ts"; const C = Shape.cap("x", Shape.str); export const O = Opaque("O", C);`,
      ],
      [
        "Secret with Shape.res",
        `import { Secret, Shape } from "sound-ts"; export const S = Secret("S", Shape.res("db", Shape.str));`,
      ],
      [
        "Shape.record containing Shape.cap",
        `import { Shape } from "sound-ts"; export const R = Shape.record({ x: Shape.cap("x", Shape.str) });`,
      ],
      [
        "Shape.record containing named CapRecordShape",
        `import { Shape } from "sound-ts"; const C = Shape.capRecord({ a: Shape.cap("a", Shape.str) }); export const R = Shape.record({ c: C });`,
      ],
      [
        "InferShape over CapShape",
        `import { Shape, type InferShape } from "sound-ts"; const C = Shape.cap("x", Shape.str); export type Bad = InferShape<typeof C>;`,
      ],
    ];
    for (const [label, src] of capShapeInDataCases) {
      const r = checkSources({ "bad_cap_in_data.sound.ts": src });
      assert.equal(r.ok, false, `${label} should fail`);
      assert.equal(
        r.diagnostics?.[0]?.code,
        "E_UNSUPPORTED_SHAPE",
        `${label}: ${JSON.stringify(r.diagnostics)}`,
      );
    }
  });

  it("closes #13 (Strict Option A): forbids Brand and Opaque in Capability returns & Resource handles with E_CAP_BRAND_RETURN while allowing Secret", () => {
    const forbiddenReturnCases: readonly (readonly [string, string])[] = [
      [
        "Capability returning direct Brand",
        `
import { Brand, Eff, Shape, type Capability, type Infer } from "sound-ts";
export const Approved = Brand("Approved", Shape.str);
export type Approved = Infer<typeof Approved>;
export const f = (forge: Capability<"forge", string, Approved>): Eff<"forge", Approved> =>
  forge("x");
`,
      ],
      [
        "Capability returning record containing Brand",
        `
import { Brand, Eff, Shape, type Capability, type Data, type Infer } from "sound-ts";
export const Approved = Brand("Approved", Shape.str);
export type Approved = Infer<typeof Approved>;
type Resp = Data<{ ok: boolean; id: Approved }>;
export const f = (forge: Capability<"forge", string, Resp>): Eff<"forge", Resp> =>
  forge("x");
`,
      ],
      [
        "Capability returning List<Opaque>",
        `
import { Eff, Opaque, Shape, type Capability, type Infer, type List } from "sound-ts";
export const UserId = Opaque("UserId", Shape.str);
export type UserId = Infer<typeof UserId>;
export const f = (listUsers: Capability<"listUsers", string, List<UserId>>): Eff<"listUsers", List<UserId>> =>
  listUsers("all");
`,
      ],
      [
        "Capability returning optional Brand",
        `
import { Brand, Eff, Shape, type Capability, type Infer } from "sound-ts";
export const Token = Brand("Token", Shape.str);
export type Token = Infer<typeof Token>;
export const f = (getTok: Capability<"getTok", string, Token | undefined>): Eff<"getTok", Token | undefined> =>
  getTok("k");
`,
      ],
      [
        "Capability returning union containing Opaque",
        `
import { Eff, Opaque, Shape, type Capability, type Data, type Infer } from "sound-ts";
export const Money = Opaque("Money", Shape.big);
export type Money = Infer<typeof Money>;
type Resp = Data<{ kind: "ok"; amount: Money } | { kind: "err"; msg: string }>;
export const f = (fetchAmt: Capability<"fetchAmt", string, Resp>): Eff<"fetchAmt", Resp> =>
  fetchAmt("k");
`,
      ],
      [
        "Resource returning Brand handle",
        `
import { Brand, Eff, Shape, type Infer, type Resource } from "sound-ts";
export const ConnToken = Brand("ConnToken", Shape.str);
export type ConnToken = Infer<typeof ConnToken>;
export const f = (db: Resource<"db", string, ConnToken>): Eff<"db", string> =>
  Eff.bracket(db, "main", (h) => Eff.pure(h));
`,
      ],
      [
        "Resource returning record containing Opaque handle",
        `
import { Eff, Opaque, Shape, type Data, type Infer, type Resource } from "sound-ts";
export const TxSecretId = Opaque("TxSecretId", Shape.str);
export type TxSecretId = Infer<typeof TxSecretId>;
type TxHandle = Data<{ txId: TxSecretId }>;
export const f = (db: Resource<"db", string, TxHandle>): Eff<"db", string> =>
  Eff.bracket(db, "main", (_h) => Eff.pure("ok"));
`,
      ],
    ];

    for (const [label, src] of forbiddenReturnCases) {
      const res = checkSources({ "cap_brand.sound.ts": src });
      assert.equal(res.ok, false, `${label} should fail`);
      assert.equal(
        res.diagnostics?.[0]?.code,
        "E_CAP_BRAND_RETURN",
        `${label}: ${JSON.stringify(res.diagnostics)}`,
      );
    }

    // Secret in capability args AND Secret in capability return (with Shape.secret) MUST still succeed,
    // and passing a Brand/Opaque OUT as a capability argument is also sound and allowed!
    const allowedRes = checkSources({
      "cap_ok.sound.ts": `
import { Brand, Eff, Secret, Shape, boundary, type Capability, type Data, type Infer } from "sound-ts";
export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;
export const OrderTag = Brand("OrderTag", Shape.str);
export type OrderTag = Infer<typeof OrderTag>;
type Caps = Data<{
  loadKey: Capability<"loadKey", string, ApiKey>;
  send: Capability<"send", { readonly tag: OrderTag; readonly key: ApiKey }, string>;
}>;
const CapsShape = Shape.capRecord({
  loadKey: Shape.cap("loadKey", Shape.secret(ApiKey)),
  send: Shape.cap("send", Shape.str),
});
export const run = boundary(
  [Shape.str, CapsShape],
  (id: string, caps: Caps): Eff<"loadKey" | "send", string> =>
    Eff.do(function* () {
      const key = yield* caps.loadKey(id);
      return yield* caps.send({ tag: OrderTag.wrap(id), key });
    }),
);
`,
    });
    assert.equal(allowedRes.ok, true, JSON.stringify(allowedRes));
  });

  it("proves return-type Σ-refinement Eff<Cap, Refined<R, typeof inv>> at PROVED [P] via frozen Verify/Arith and refutes buggy return at REFUTED [P]", () => {
    const okRes = checkSources({
      "eff_ret_ok.sound.ts": `
import { Eff, Shape, boundary, type Capability, type InferShape, type Refined } from "sound-ts";

const isPos = (n: bigint): boolean => n > 0n;
const isNonNeg = (n: bigint): boolean => n >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;
export type Pos = Refined<bigint, typeof isPos>;

export const bump = boundary(
  [NonNegShape, Shape.cap("log", Shape.str)],
  (x: NonNeg, log: Capability<"log", bigint, string>): Eff<"log", Pos> =>
    Eff.do(function* () {
      yield* log(x);
      return x + 1n;
    }),
);
`,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    const okMod = okRes.modules[0]!;
    assert.equal(okMod.grade, "PROVED");
    assert.equal(okMod.stratum, "[P]");
    assert.equal(okMod.obligations.length, 1);
    assert.equal(okMod.obligations[0]!.kind, "refinement");
    assert.equal(okMod.obligations[0]!.fnName, "bump");
    assert.equal(okMod.obligations[0]!.verdict, "PROVED");
    assert.equal(okMod.obligations[0]!.stratum, "[P]");

    const badRes = checkSources({
      "eff_ret_bad.sound.ts": `
import { Eff, Shape, boundary, type Capability, type InferShape, type Refined } from "sound-ts";

const isPos = (n: bigint): boolean => n > 0n;
const isNonNeg = (n: bigint): boolean => n >= 0n;
export const NonNegShape = Shape.refined(Shape.big, isNonNeg);
export type NonNeg = InferShape<typeof NonNegShape>;
export type Pos = Refined<bigint, typeof isPos>;

export const badBump = boundary(
  [NonNegShape, Shape.cap("log", Shape.str)],
  (x: NonNeg, log: Capability<"log", bigint, string>): Eff<"log", Pos> =>
    Eff.do(function* () {
      yield* log(x);
      return x;
    }),
);
`,
    });
    assert.equal(badRes.ok, false);
    assert.equal(badRes.refuted?.length, 1);
    assert.equal(badRes.refuted?.[0]?.fnName, "badBump");
    assert.equal(badRes.refuted?.[0]?.verdict, "REFUTED");
    assert.equal(badRes.refuted?.[0]?.stratum, "[P]");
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

  it("forwards type annotations on `const x: T = yield* ...` so Eff.fail inside non-string sub-effects typechecks cleanly", () => {
    const res = checkSources({
      "const_yield_ann.sound.ts": `
import { Eff, type Capability } from "sound-ts";
export function f(flag: boolean, log: Capability<"log", string, string>): Eff<"log", bigint> {
  return Eff.do(function* () {
    const n: bigint = yield* Eff.do(function* () {
      if (flag) {
        return yield* Eff.fail("boom");
      }
      return 42n;
    });
    yield* log("ok");
    return n;
  });
}
`,
    });
    assert.equal(res.ok, true, JSON.stringify(res));
    assert.equal(res.modules[0]?.effects[0]?.stratum, "[P]");
  });

  it("enforces local `const job: Eff<Row, T>` capability rows (direct & indirect) and supports InferShape<typeof EnumShape> in CapRow", () => {
    // 1. Direct local Eff<never, T> violation inside an Eff<"log", T> function MUST fail
    const directLeak = checkSources({
      "local_row_direct.sound.ts": `
import { Eff, type Capability } from "sound-ts";
export function f(log: Capability<"log", string, string>): Eff<"log", string> {
  const job: Eff<never, string> = log("leaked");
  return job;
}
`,
    });
    assert.equal(directLeak.ok, false, "expected local Eff<never, string> with log() to be rejected");
    assert.equal(directLeak.diagnostics?.[0]?.code, "E_UNDECLARED_CAP");

    // 2. Indirect violation through an unannotated effect variable MUST also fail
    const indirectLeak = checkSources({
      "local_row_indirect.sound.ts": `
import { Eff, type Capability } from "sound-ts";
export function f(log: Capability<"log", string, string>): Eff<"log", string> {
  const step = log("sneaky");
  const pureJob: Eff<never, string> = step;
  return pureJob;
}
`,
    });
    assert.equal(indirectLeak.ok, false, "expected indirect local Eff<never, string> laundering to be rejected");
    assert.equal(indirectLeak.diagnostics?.[0]?.code, "E_UNDECLARED_CAP");

    // 3. Valid narrowing + InferShape<typeof EnumShape> as CapRow MUST pass at [P]
    const validRow = checkSources({
      "local_row_ok.sound.ts": `
import { Eff, Shape, type Capability, type InferShape } from "sound-ts";
export const CapRowShape = Shape.enum(["log", "db"]);
export function f(
  log: Capability<"log", string, string>,
  db: Capability<"db", bigint, bigint>,
): Eff<InferShape<typeof CapRowShape>, bigint> {
  return Eff.do(function* () {
    const pureJob: Eff<never, bigint> = Eff.pure(1n);
    const logJob: Eff<"log", string> = log("hi");
    yield* logJob;
    const base = yield* pureJob;
    const res = yield* db(base);
    return res;
  });
}
`,
    });
    assert.equal(validRow.ok, true, JSON.stringify(validRow));
    assert.equal(validRow.modules[0]?.effects[0]?.stratum, "[P]");
  });
});
