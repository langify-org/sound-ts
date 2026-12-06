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
  it("passes sound-ts check with 16/16 PROVED [P] across all 5 modules (FSM + linear arith + string eq + Secret/Opaque/Brand + Eff)", () => {
    const files = collectSoundFiles([EXAMPLE_DIR]);
    assert.equal(files.length, 5);

    const res = runKernelCheck(snapshotProjectFromFiles(EXAMPLE_DIR, files));
    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const byName = new Map(res.modules.map((m) => [m.modName, m]));

    const stateMod = byName.get("state")!;
    assert.equal(stateMod.grade, "PROVED");
    assert.equal(stateMod.stratum, "[P]");
    assert.equal(stateMod.obligations.length, 1);
    assert.ok(stateMod.obligations.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"));
    assert.deepEqual(stateMod.claimCounts, { proved: 1, tested: 0, sparse: 0, vacuous: 0, refuted: 0 });
    assert.deepEqual(
      stateMod.claims.map((c) => c.fnName),
      ["transition"],
    );

    const moneyMod = byName.get("money")!;
    assert.equal(moneyMod.grade, "PROVED");
    assert.equal(moneyMod.stratum, "[P]");
    assert.equal(moneyMod.obligations.length, 5);
    assert.ok(moneyMod.brands.some((b) => b.name === "Money" && b.mode === "opaque"));
    assert.ok(moneyMod.obligations.some((o) => o.kind === "refinement" && o.calleeName === "isMoney"));
    assert.ok(moneyMod.obligations.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"));
    assert.deepEqual(moneyMod.claimCounts, { proved: 4, tested: 0, sparse: 0, vacuous: 0, refuted: 0 });
    assert.deepEqual(
      moneyMod.claims.map((c) => c.fnName),
      ["mkMoney", "addMoney", "debitMoney", "getCents"],
    );

    const authMod = byName.get("auth")!;
    assert.equal(authMod.grade, "PROVED");
    assert.equal(authMod.stratum, "[P]");
    assert.equal(authMod.obligations.length, 6);
    assert.ok(authMod.brands.some((b) => b.name === "ApprovedPayment" && b.mode === "transparent"));
    assert.deepEqual(authMod.secrets, ["PaymentApiKey"]);
    assert.equal(authMod.wrapGates.length, 1);
    assert.ok(authMod.obligations.some((o) => o.kind === "refinement" && o.calleeName === "isApprovedPayment"));
    assert.ok(authMod.obligations.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"));
    assert.deepEqual(authMod.claimCounts, { proved: 2, tested: 0, sparse: 0, vacuous: 0, refuted: 0 });
    const approveClaim = authMod.claims.find((c) => c.fnName === "approvePayment")!;
    assert.equal(approveClaim.verdict, "PROVED");
    assert.equal(approveClaim.stratum, "[P]");
    assert.ok(approveClaim.deps.some((d) => d.modName === "money" && d.fnName === "debitMoney" && d.stratum === "[P]"));

    const checkoutMod = byName.get("checkout")!;
    assert.equal(checkoutMod.grade, "PROVED");
    assert.equal(checkoutMod.stratum, "[P]");
    assert.equal(checkoutMod.obligations.length, 3);
    assert.deepEqual(checkoutMod.secrets, ["PaymentApiKey"]);
    assert.equal(checkoutMod.wrapGates.length, 0);
    assert.ok(checkoutMod.obligations.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"));
    // Zero redundant refinement checks inside checkout (validated once at boundary via Shape.refined!)
    assert.ok(checkoutMod.obligations.every((o) => o.kind !== "refinement"));
    assert.deepEqual(checkoutMod.claimCounts, { proved: 2, tested: 0, sparse: 0, vacuous: 0, refuted: 0 });
    assert.deepEqual(
      checkoutMod.claims.map((c) => c.fnName),
      ["runCheckout", "advanceOrder"],
    );

    const serviceMod = byName.get("service")!;
    assert.equal(serviceMod.grade, "PROVED");
    assert.equal(serviceMod.stratum, "[P]");
    assert.equal(serviceMod.obligations.length, 1);
    assert.deepEqual(serviceMod.secrets, ["PaymentApiKey"]);
    assert.equal(serviceMod.wrapGates.length, 0);
    assert.ok(serviceMod.obligations.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"));
    assert.deepEqual(serviceMod.claimCounts, { proved: 1, tested: 0, sparse: 0, vacuous: 0, refuted: 0 });
    // Pure [P] project reaches genuinely empty Γ.defects and Γ.kernel (`Spec` lives separately in `res.spec`)!
    assert.deepEqual(res.residual.defects, []);
    assert.deepEqual(res.residual.kernel, []);
    assert.equal(res.residual.counts.defects, 0);
    assert.equal(res.residual.counts.kernel, 0);
    assert.ok(res.spec.counts.total >= 6, JSON.stringify(res.spec));
    const procClaim = serviceMod.claims.find((c) => c.fnName === "processOrder")!;
    assert.equal(procClaim.isEffect, true);
    assert.equal(procClaim.verdict, "PROVED");
    assert.equal(procClaim.stratum, "[P]");
    assert.ok(procClaim.deps.some((d) => d.modName === "auth" && d.fnName === "approvePayment" && d.stratum === "[P]"));
    assert.ok(procClaim.deps.some((d) => d.modName === "state" && d.fnName === "transition" && d.stratum === "[P]"));
    assert.equal(serviceMod.effects.length, 1);
    const proc = serviceMod.effects[0]!;
    assert.equal(proc.fnName, "processOrder");
    assert.equal(proc.isBoundary, true);
    assert.equal(proc.stratum, "[P]");
    assert.deepEqual(proc.allowedCaps, ["fraud", "stock", "gateway", "log"]);
    assert.deepEqual(proc.allowedRes, ["db"]);
    assert.deepEqual(proc.obsCaps, ["fraud", "stock", "log"]);
    assert.deepEqual(proc.obsRes, ["db"]);
    assert.deepEqual(proc.secretCaps, ["gateway"]);
    assert.deepEqual(proc.secretRes, []);
    assert.equal(proc.allPurePublic, true);
    assert.match(
      res.manifest,
      /effect processOrder: \[boundary\] \(.*\) => Eff<.*> \[PROVED \[P\]: caps=\[fraud, stock, gateway, log\], res=\[db\], bracket-balanced, secret-noninterfering\]/,
    );

    const allObls = res.modules.flatMap((m) => m.obligations);
    assert.equal(allObls.length, 16);
    assert.ok(allObls.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"));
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
    assert.match(run.stdout, /Effectful processOrder happy path:/);
    assert.match(run.stdout, /Effectful bracket cleanup on failure:/);
    assert.match(run.stdout, /Effectful Secret non-interference verified: observable trace events = 5/);
    assert.match(run.stdout, /Effectful boundary & inbound Shape quarantine verified:/);
  });
});
