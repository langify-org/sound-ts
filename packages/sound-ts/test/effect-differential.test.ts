import { describe, it } from "node:test";
import assert from "node:assert/strict";
import { invokeKernel } from "../src/bridge.ts";
import { Effect, external, runEffect } from "../src/runtime.ts";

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
  it("constructs transparent 5-primitive Effect AST data mirroring Lean EffectProg", () => {
    assert.equal(Effect.ok("hi").ast.tag, "pure");
    assert.equal(Effect.fold(Effect.ok("hi"), () => Effect.ok("ok"), () => Effect.err("e")).ast.tag, "fold");
    assert.equal(Effect.all([Effect.ok("a")]).ast.tag, "all");
    assert.equal(Effect.race([Effect.ok("a")]).ast.tag, "race");
    assert.equal(
      Effect.bracket(Effect.ok("r"), () => Effect.ok("u"), () => Effect.ok(undefined)).ast.tag,
      "bracket",
    );
  });

  it("containment: external safely catches Object.create(null) throw and hostile Proxy getter", async () => {
    const nullThrowExt = external({
      name: "hostile.nullThrow",
      fn: () => {
        throw Object.create(null);
      },
      decode: (v) => (typeof v === "string" ? v : undefined),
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
      decode: (v) => (typeof v === "object" && v !== null ? v : undefined),
      onError: (e) => e.message,
    });
    const res2 = await runEffect(proxyExt());
    assert.equal(res2.ok, false);
    assert.equal(res2.error, "getter explosion");
  });

  it("differential: failed acquire runs release 0 times (matches Lean effectOracle)", async () => {
    // 1. Query Lean's proved state machine oracle
    const lean = invokeKernel<EffectOracleRes>({
      effectOracle: {
        req: {
          prog: {
            kind: "bracket",
            rid: 42,
            acquire: { kind: "ext", extId: "db.open", arg: "open" },
            use: { kind: "pureOk", val: "used" },
            release: { kind: "pureOk", val: "closed" },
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

    // 2. Run identical scenario on V8 runtime
    let v8Acquires = 0;
    let v8Releases = 0;
    const dbOpen = external({
      name: "db.open",
      fn: async () => {
        throw new Error("ECONNREFUSED");
      },
      decode: (v) => (typeof v === "string" ? v : undefined),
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
    // 1. Lean proved oracle under multiple adversarial schedules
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
              kind: "race",
              head: { kind: "ext", extId: "fast.op", arg: "go" },
              tail: [
                {
                  kind: "bracket",
                  rid: 42,
                  acquire: { kind: "ext", extId: "db.open", arg: "open" },
                  use: { kind: "ext", extId: "db.slowQuery", arg: "q" },
                  release: {
                    kind: "race",
                    head: { kind: "ext", extId: "close.timeout", arg: "t" },
                    tail: [{ kind: "ext", extId: "close.slowConn", arg: "c" }],
                  },
                },
              ],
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

    // 2. Identical scenario on V8 runtime: verifies acquire=1, release=1, exitCase="cancelled",
    //    AND nested race inside release aborts `close.slowConn` cleanly before `race` returns!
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
      decode: (v) => (typeof v === "string" ? v : undefined),
      onError: (e) => e.message,
    });
    const dbOpen = external({
      name: "db.open",
      fn: async (sig) => {
        await delayWithAbort(5, sig);
        v8Acquires += 1;
        return "conn";
      },
      decode: (v) => (typeof v === "string" ? v : undefined),
      onError: (e) => e.message,
    });
    const dbSlowQuery = external({
      name: "db.slowQuery",
      fn: async (sig) => {
        await delayWithAbort(200, sig);
        return "slow";
      },
      decode: (v) => (typeof v === "string" ? v : undefined),
      onError: (e) => e.message,
    });
    const closeTimeout = external({
      name: "close.timeout",
      fn: async (sig) => {
        await delayWithAbort(10, sig);
        return "timeout_done";
      },
      decode: (v) => (typeof v === "string" ? v : undefined),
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
      decode: (v) => (typeof v === "string" ? v : undefined),
      onError: (e) => e.message,
    });

    const v8Res = await runEffect(
      Effect.race([
        fastOp(),
        Effect.bracket(
          dbOpen(),
          () => dbSlowQuery(),
          (_res, exit) => {
            observedExitKind = exit.kind;
            return Effect.fold(
              Effect.race([closeTimeout(), closeSlowConn()]),
              () => {
                v8Releases += 1;
                return Effect.ok(undefined);
              },
              (e) => {
                v8Releases += 1;
                return Effect.err(e);
              },
            );
          },
        ),
      ]),
    );

    assert.equal(v8Res.ok, true);
    assert.equal(v8Res.value, "fast_winner");
    assert.equal(v8Acquires, 1);
    assert.equal(v8Releases, 1);
    assert.equal(observedExitKind, "cancelled");
    assert.equal(slowConnAborted, true, "Nested race inside release must abort losing slowConn");
  });

  it("differential: Effect.all cancels peers on failure and returns deterministic first error (matches Lean)", async () => {
    const lean = invokeKernel<EffectOracleRes>({
      effectOracle: {
        req: {
          prog: {
            kind: "all",
            effs: [
              { kind: "ext", extId: "e1", arg: "1" },
              { kind: "ext", extId: "e2", arg: "2" },
            ],
          },
          world: [
            { extId: "e1", normalLatency: 1, abortLatency: 1, throwsError: true, payload: "err_first", abortMessage: "aborted" },
            { extId: "e2", normalLatency: 5, abortLatency: 1, throwsError: true, payload: "err_second", abortMessage: "aborted" },
          ],
          schedule: [0, 1],
          maxSteps: 100,
        },
      },
    }).effectOracle.res;

    assert.equal(lean.converged, true);
    assert.equal(lean.outcomeKind, "err");
    assert.equal(lean.outcomeValue, "err_first");

    let e2Aborted = false;
    const e1 = external({
      name: "e1",
      fn: async () => {
        throw new Error("err_first");
      },
      decode: (v) => (typeof v === "string" ? v : undefined),
      onError: (e) => e.message,
    });
    const e2 = external({
      name: "e2",
      fn: async (sig) => {
        try {
          await delayWithAbort(100, sig);
          return "ok";
        } catch (err) {
          if (sig.aborted) e2Aborted = true;
          throw err;
        }
      },
      decode: (v) => (typeof v === "string" ? v : undefined),
      onError: (e) => e.message,
    });

    const v8Res = await runEffect(Effect.all([e1(), e2()]));
    assert.equal(v8Res.ok, false);
    assert.equal(v8Res.error, lean.outcomeValue);
    assert.equal(e2Aborted, true);
  });
});
