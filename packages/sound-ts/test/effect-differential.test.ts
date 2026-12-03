import { describe, it } from "node:test";
import assert from "node:assert/strict";
import { invokeKernel } from "../src/bridge.ts";
import { Decode, Effect, external, inspectEffectTag, runEffect, runEffectWithSignal } from "../src/runtime.ts";

interface EffectOracleRes {
  readonly effectOracle: {
    readonly res: {
      readonly converged: boolean;
      readonly outcomeKind: string;
      readonly outcomeValue: string;
      readonly acquireCount: readonly (readonly [number, number])[];
      readonly releaseCount: readonly (readonly [number, number])[];
      readonly balanced: boolean;
      readonly traceLength: number;
    };
  };
}

function delayWithAbort(ms: number, signal: AbortSignal): Promise<void> {
  return new Promise((resolve, reject) => {
    if (signal.aborted) {
      reject(new Error("aborted"));
      return;
    }
    const timer = setTimeout(() => {
      signal.removeEventListener("abort", onAbort);
      resolve();
    }, ms);
    const onAbort = (): void => {
      clearTimeout(timer);
      reject(new Error("aborted"));
    };
    signal.addEventListener("abort", onAbort, { once: true });
  });
}

describe("V8 5-Primitive Effect Runtime & Lean Differential Oracle Tests", () => {
  it("constructs WeakMap-hidden 5-primitive Effect AST data mirroring Lean EffectProg (zero exposed .ast)", () => {
    const okEff = Effect.ok("hi");
    assert.equal("ast" in okEff, false, "Effect token must NOT expose .ast property");
    assert.equal(inspectEffectTag(okEff), "pure");
    assert.equal(inspectEffectTag(Effect.fold(Effect.ok("hi"), () => Effect.ok("ok"), () => Effect.err("e"))), "fold");
    assert.equal(inspectEffectTag(Effect.all([Effect.ok("a")])), "all");
    assert.equal(inspectEffectTag(Effect.race([Effect.ok("a")])), "race");
    assert.equal(
      inspectEffectTag(Effect.bracket(Effect.ok("r"), () => Effect.ok("u"), () => Effect.ok(undefined))),
      "bracket",
    );
  });

  it("defensively snapshots caller arrays and results in Effect.all, Effect.race, and Effect.pure", async () => {
    const allList = [Effect.ok(1)];
    const allEff = Effect.all(allList);
    allList.push(Effect.err("mutated" as never));
    assert.deepEqual(await runEffect(allEff), { ok: true, value: [1] });

    const raceList: [typeof allEff, ...typeof allEff[]] = [Effect.ok([1])];
    const raceEff = Effect.race(raceList);
    raceList.length = 0;
    assert.deepEqual(await runEffect(raceEff), { ok: true, value: [1] });

    const mutRes: { ok: boolean; value?: number; error?: string } = { ok: true, value: 42 };
    const pureEff = Effect.pure(mutRes as { readonly ok: true; readonly value: number });
    mutRes.ok = false;
    mutRes.error = "mutated";
    assert.deepEqual(await runEffect(pureEff), { ok: true, value: 42 });
  });

  it("bracket still runs release even if an outer-JS use callback throws synchronously", async () => {
    let released = false;
    let exitKind = "";
    await assert.rejects(
      runEffect(
        Effect.bracket(
          Effect.ok("handle"),
          () => {
            throw new Error("sync use boom");
          },
          (_r, exit) => {
            released = true;
            exitKind = exit.kind;
            return Effect.ok(undefined);
          },
        ),
      ),
      /sync use boom/,
    );
    assert.equal(released, true);
    assert.equal(exitKind, "err");
  });

  it("containment: external safely catches Object.create(null) throw and hostile Proxy getter", async () => {
    const nullThrowExt = external({
      name: "hostile.nullThrow",
      fn: () => {
        throw Object.create(null);
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const res1 = await runEffect(nullThrowExt());
    assert.equal(res1.ok, false);
    assert.ok(res1.error.length > 0);

    const proxyExt = external({
      name: "hostile.proxy",
      fn: () =>
        new Proxy(
          { safe: "ok" },
          {
            get() {
              throw new Error("getter explosion");
            },
          },
        ),
      decode: Decode.object({ safe: Decode.string }),
      onError: (e) => e.message,
    });
    const res2 = await runEffect(proxyExt());
    assert.equal(res2.ok, false);
    assert.equal(res2.error, "getter explosion");
  });

  it("differential: failed acquire runs release 0 times (matches Lean effectOracle)", async () => {
    const lean = invokeKernel<EffectOracleRes>({
      effectOracle: {
        req: {
          prog: {
            bracket: {
              rid: 42,
              acquire: { ext: { extId: "db.open", arg: "open" } },
              use: { pureOk: { val: "used" } },
              release: { pureOk: { val: "closed" } },
            },
          },
          world: [
            { extId: "db.open", normalLatency: 1, abortLatency: 1, throwsError: true, payload: "ECONNREFUSED", abortMessage: "aborted" },
          ],
          schedule: [0],
          maxSteps: 100,
        },
      },
    }).effectOracle.res;

    assert.equal(lean.converged, true);
    assert.equal(lean.outcomeKind, "err");
    assert.equal(lean.outcomeValue, "ECONNREFUSED");
    assert.deepEqual(lean.acquireCount, [[42, 0]]);
    assert.deepEqual(lean.releaseCount, [[42, 0]]);
    assert.equal(lean.balanced, true);

    let v8Acquires = 0;
    let v8Releases = 0;
    const dbOpen = external({
      name: "db.open",
      fn: async () => {
        throw new Error("ECONNREFUSED");
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const v8Res = await runEffect(
      Effect.bracket(
        Effect.fold(
          dbOpen(),
          (conn) => {
            v8Acquires += 1;
            return Effect.ok(conn);
          },
          (e) => Effect.err(e),
        ),
        () => Effect.ok("used"),
        () => {
          v8Releases += 1;
          return Effect.ok(undefined);
        },
      ),
    );

    assert.equal(v8Res.ok, false);
    assert.equal(v8Res.error, lean.outcomeValue);
    assert.equal(v8Acquires, 0);
    assert.equal(v8Releases, 0);
  });

  it("differential: race cancels bracket mid-use while release runs nested race without deadlock (matches Lean)", async () => {
    const scheduleCases: readonly (readonly [readonly number[], string])[] = [
      [[0], "fast_winner"],
      [[1], "slow"],
      [[0, 1, 2, 1], "fast_winner"],
    ];
    for (const [sched, expectedWinner] of scheduleCases) {
      const lean = invokeKernel<EffectOracleRes>({
        effectOracle: {
          req: {
            prog: {
              race: {
                head: { ext: { extId: "fast.op", arg: "go" } },
                tail: [
                  {
                    bracket: {
                      rid: 42,
                      acquire: { ext: { extId: "db.open", arg: "open" } },
                      use: { ext: { extId: "db.slowQuery", arg: "q" } },
                      release: {
                        race: {
                          head: { ext: { extId: "close.timeout", arg: "t" } },
                          tail: [{ ext: { extId: "close.slowConn", arg: "c" } }],
                        },
                      },
                    },
                  },
                ],
              },
            },
            world: [
              { extId: "fast.op", normalLatency: 3, abortLatency: 1, throwsError: false, payload: "fast_winner", abortMessage: "aborted" },
              { extId: "db.open", normalLatency: 1, abortLatency: 1, throwsError: false, payload: "conn", abortMessage: "aborted" },
              { extId: "db.slowQuery", normalLatency: 10, abortLatency: 1, throwsError: false, payload: "slow", abortMessage: "aborted" },
              { extId: "close.timeout", normalLatency: 1, abortLatency: 1, throwsError: false, payload: "timeout_done", abortMessage: "aborted" },
              { extId: "close.slowConn", normalLatency: 10, abortLatency: 1, throwsError: false, payload: "slow_close", abortMessage: "aborted" },
            ],
            schedule: sched,
            maxSteps: 200,
          },
        },
      }).effectOracle.res;

      assert.equal(lean.converged, true);
      assert.equal(lean.outcomeKind, "ok");
      assert.equal(lean.outcomeValue, expectedWinner);
      assert.equal(lean.balanced, true);
    }

    let v8Acquires = 0;
    let v8Releases = 0;
    let observedExitKind = "";
    let slowConnAborted = false;

    const fastOp = external({
      name: "fast.op",
      fn: async (sig) => {
        await delayWithAbort(25, sig);
        return "fast_winner";
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const dbOpen = external({
      name: "db.open",
      fn: async (sig) => {
        await delayWithAbort(5, sig);
        v8Acquires += 1;
        return "conn";
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const dbSlowQuery = external({
      name: "db.slowQuery",
      fn: async (sig) => {
        await delayWithAbort(200, sig);
        return "slow";
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const closeTimeout = external({
      name: "close.timeout",
      fn: async (sig) => {
        await delayWithAbort(10, sig);
        return "timeout_done";
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const closeSlowConn = external({
      name: "close.slowConn",
      fn: async (sig) => {
        try {
          await delayWithAbort(200, sig);
          return "slow_close";
        } catch (err) {
          if (sig.aborted) slowConnAborted = true;
          throw err;
        }
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });

    const v8Res = await runEffect(
      Effect.race([
        fastOp(),
        Effect.bracket(
          dbOpen(),
          () => dbSlowQuery(),
          (_r, exit) => {
            v8Releases += 1;
            observedExitKind = exit.kind;
            return Effect.fold(
              Effect.race([closeTimeout(), closeSlowConn()]),
              () => Effect.ok(undefined),
              (e) => Effect.err(e),
            );
          },
        ),
      ]),
    );

    assert.deepEqual(v8Res, { ok: true, value: "fast_winner" });
    assert.equal(v8Acquires, 1);
    assert.equal(v8Releases, 1);
    assert.equal(observedExitKind, "cancelled");
    assert.equal(slowConnAborted, true);
  });

  it("differential: bracket cancelled in use with release returning err surfaces release error (exact Effect.lean match)", async () => {
    const lean = invokeKernel<EffectOracleRes>({
      effectOracle: {
        req: {
          prog: {
            all: {
              effs: [
                {
                  bracket: {
                    rid: 7,
                    acquire: { pureOk: { val: "res" } },
                    use: { ext: { extId: "slow.use", arg: "u" } },
                    release: { pureErr: { err: "release_failed" } },
                  },
                },
                { ext: { extId: "fast.fail", arg: "f" } },
              ],
            },
          },
          world: [
            { extId: "slow.use", normalLatency: 10, abortLatency: 1, throwsError: false, payload: "ok", abortMessage: "aborted" },
            { extId: "fast.fail", normalLatency: 2, abortLatency: 1, throwsError: true, payload: "fast_err", abortMessage: "aborted" },
          ],
          schedule: [0, 1, 1, 0],
          maxSteps: 200,
        },
      },
    }).effectOracle.res;

    assert.equal(lean.converged, true);
    assert.equal(lean.outcomeKind, "err");
    // Child 0 (bracket) returns `release_failed`, and `all` returns first error by index (0 < 1)
    assert.equal(lean.outcomeValue, "release_failed");
    assert.equal(lean.balanced, true);

    const slowUse = external({
      name: "slow.use",
      fn: async (sig) => {
        await delayWithAbort(200, sig);
        return "ok";
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const fastFail = external({
      name: "fast.fail",
      fn: async (sig) => {
        await delayWithAbort(10, sig);
        throw new Error("fast_err");
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const v8Res = await runEffect(
      Effect.all([
        Effect.bracket(
          Effect.ok("res"),
          () => slowUse(),
          () => Effect.err("release_failed"),
        ),
        fastFail(),
      ]),
    );
    assert.deepEqual(v8Res, { ok: false, error: "release_failed" });
  });

  it("differential: bracket skips use on abort after acquire & returns cancelled when outer aborted during release", async () => {
    const ctrl = new AbortController();
    let useCalled = false;
    let releaseExit = "";
    const acquireAndAbort = external({
      name: "acq.abort",
      fn: async () => {
        ctrl.abort();
        return "res";
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const out1 = await runEffectWithSignal(
      Effect.bracket(
        acquireAndAbort(),
        () => {
          useCalled = true;
          return Effect.ok("used");
        },
        (_r, exit) => {
          releaseExit = exit.kind;
          return Effect.ok(undefined);
        },
      ),
      ctrl.signal,
    );
    assert.equal(out1.kind, "cancelled");
    assert.equal(useCalled, false);
    // R2 parity with Effect.lean:400-405: acquire actually returned "res" before abort took effect,
    // so bracket MUST skip `use` AND still run `release(res, { kind: "cancelled" })` (zero leak)!
    assert.equal(releaseExit, "cancelled");

    // R2: Effect.gen inside bracket acquire also releases acquired resource if signal aborts right at completion
    const ctrlGen = new AbortController();
    let genUseCalled = false;
    let genReleaseExit = "";
    const genAcq = Effect.gen(function* () {
      const h = yield* Effect.ok("gen_handle");
      ctrlGen.abort();
      return h;
    });
    const outGen = await runEffectWithSignal(
      Effect.bracket(
        genAcq,
        () => {
          genUseCalled = true;
          return Effect.ok("used");
        },
        (_r, exit) => {
          genReleaseExit = exit.kind;
          return Effect.ok(undefined);
        },
      ),
      ctrlGen.signal,
    );
    assert.equal(outGen.kind, "cancelled");
    assert.equal(genUseCalled, false);
    assert.equal(genReleaseExit, "cancelled");

    // Now test abort flipping AFTER acquire succeeded (during release): must return cancelled!
    const ctrl2 = new AbortController();
    let relCalled = false;
    const out2 = await runEffectWithSignal(
      Effect.bracket(
        Effect.ok("res"),
        () => Effect.ok("used"),
        () => {
          relCalled = true;
          ctrl2.abort();
          return Effect.ok(undefined);
        },
      ),
      ctrl2.signal,
    );
    assert.equal(relCalled, true);
    assert.equal(out2.kind, "cancelled");

    // Pre-aborted signal into Effect.gen must not execute generator body!
    let genRan = false;
    const preAborted = new AbortController();
    preAborted.abort();
    const out3 = await runEffectWithSignal(
      Effect.gen(function* () {
        genRan = true;
        return yield* Effect.ok("never");
      }),
      preAborted.signal,
    );
    assert.equal(genRan, false);
    assert.equal(out3.kind, "cancelled");
  });

  it("differential: all fails fast, cancels sibling, waits for sibling release, and returns deterministic first error", async () => {
    let siblingReleased = false;
    const fastFail = external({
      name: "job.fail",
      fn: async (sig) => {
        await delayWithAbort(10, sig);
        throw new Error("boom");
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const slowWork = external({
      name: "job.slow",
      fn: async (sig) => {
        await delayWithAbort(200, sig);
        return "done";
      },
      decode: Decode.string,
      onError: (e) => e.message,
    });
    const res = await runEffect(
      Effect.all([
        fastFail(),
        Effect.bracket(
          Effect.ok("handle"),
          () => slowWork(),
          () => {
            siblingReleased = true;
            return Effect.ok(undefined);
          },
        ),
      ]),
    );
    assert.deepEqual(res, { ok: false, error: "boom" });
    assert.equal(siblingReleased, true);
  });

  it("Effect.gen executes monadic sequence and short-circuits cleanly on Effect.err", async () => {
    const okEff = Effect.gen(function* () {
      const a = yield* Effect.ok(20);
      const b = yield* Effect.ok(22);
      return a + b;
    });
    assert.deepEqual(await runEffect(okEff), { ok: true, value: 42 });

    let reachedAfterErr = false;
    const errEff = Effect.gen(function* () {
      const a = yield* Effect.ok(1);
      const _b = yield* Effect.err("stop_here" as const);
      reachedAfterErr = true;
      return a;
    });
    assert.deepEqual(await runEffect(errEff), { ok: false, error: "stop_here" });
    assert.equal(reachedAfterErr, false);
  });

  it("R3: Effect.all and Effect.race cancel siblings and await sibling release even on outer-JS sync throw", async () => {
    const makeSlowBracket = (onRelease: () => void) =>
      Effect.bracket(
        Effect.ok("res"),
        () =>
          external({
            name: "r3.slow",
            fn: async (sig) => {
              await delayWithAbort(200, sig);
              return "slow";
            },
            decode: Decode.string,
            onError: (e) => e.message,
          })(),
        () => {
          onRelease();
          return Effect.ok(undefined);
        },
      );

    const syncBoom = Effect.fold(
      Effect.ok("x"),
      () => {
        throw new Error("sync boom in sibling");
      },
      () => Effect.ok("unreachable"),
    );

    let allSiblingReleased = false;
    await assert.rejects(
      runEffect(Effect.all([syncBoom, makeSlowBracket(() => { allSiblingReleased = true; })])),
      /sync boom in sibling/,
    );
    assert.equal(allSiblingReleased, true, "Effect.all must cancel & await sibling release before rejecting");

    let raceSiblingReleased = false;
    await assert.rejects(
      runEffect(Effect.race([syncBoom, makeSlowBracket(() => { raceSiblingReleased = true; })])),
      /sync boom in sibling/,
    );
    assert.equal(raceSiblingReleased, true, "Effect.race must cancel & await sibling release before rejecting");
  });
});
