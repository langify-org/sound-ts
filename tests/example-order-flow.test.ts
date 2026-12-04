import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import { collectSoundFiles, runKernelCheck, snapshotProjectFromFiles } from "@sound-ts/cli";

const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
const EXAMPLE_DIR = path.resolve(TESTS_DIR, "../examples/order-flow");
const DEMO_FILE = path.join(EXAMPLE_DIR, "demo.ts");

describe("Example Mini-App: examples/order-flow", () => {
  it("passes sound-ts check with [P] FSM proofs, [P] Secret/Opaque/Brand isolation, and [T] contracts", () => {
    const files = collectSoundFiles([EXAMPLE_DIR]);
    assert.equal(files.length, 4);

    const res = runKernelCheck(snapshotProjectFromFiles(EXAMPLE_DIR, files));
    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const byName = new Map(res.modules.map((m) => [m.modName, m]));

    const stateMod = byName.get("state")!;
    assert.equal(stateMod.grade, "PROVED");
    assert.equal(stateMod.stratum, "[P]");
    assert.ok(stateMod.obligations.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"));

    const moneyMod = byName.get("money")!;
    assert.equal(moneyMod.grade, "TESTED");
    assert.equal(moneyMod.stratum, "[T]");
    assert.ok(moneyMod.brands.some((b) => b.name === "Money" && b.mode === "opaque"));
    assert.ok(moneyMod.obligations.some((o) => o.kind === "refinement" && o.calleeName === "isMoney"));
    assert.ok(moneyMod.obligations.every((o) => o.verdict === "TESTED"));

    const authMod = byName.get("auth")!;
    assert.equal(authMod.grade, "TESTED");
    assert.equal(authMod.stratum, "[T]");
    assert.ok(authMod.brands.some((b) => b.name === "ApprovedPayment" && b.mode === "transparent"));
    assert.deepEqual(authMod.secrets, ["PaymentApiKey"]);
    assert.equal(authMod.wrapGates.length, 1);
    assert.ok(authMod.obligations.some((o) => o.kind === "refinement" && o.calleeName === "isApprovedPayment"));
    assert.ok(authMod.obligations.every((o) => o.verdict === "TESTED"));

    const checkoutMod = byName.get("checkout")!;
    assert.equal(checkoutMod.grade, "TESTED");
    assert.equal(checkoutMod.stratum, "[T]");
    assert.deepEqual(checkoutMod.secrets, ["PaymentApiKey"]);
    assert.equal(checkoutMod.wrapGates.length, 0);
    assert.ok(checkoutMod.obligations.every((o) => o.verdict === "TESTED"));
    // Zero redundant refinement checks inside checkout (validated once at boundary via Shape.refined!)
    assert.ok(checkoutMod.obligations.every((o) => o.kind !== "refinement"));
  });

  it("executes examples/order-flow/demo.ts directly on Node 26 with zero build step", () => {
    const run = spawnSync(process.execPath, [DEMO_FILE], {
      cwd: path.resolve(TESTS_DIR, ".."),
      encoding: "utf8",
    });
    assert.equal(run.status, 0, `demo.ts failed:\nSTDOUT:\n${run.stdout}\nSTDERR:\n${run.stderr}`);
    assert.match(run.stdout, /Happy checkout:/);
    assert.match(run.stdout, /Non-interfering audit summary: order=ord-1001 state=shipped currency=USD/);
    assert.match(run.stdout, /Boundary Shape\.refined \/ Shape\.enum TypeError checks & deep-freeze verified!/);
  });
});
