import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import * as path from "node:path";
import { describe, it } from "node:test";
import { Eff } from "sound-ts";
import {
  CLI_COMMANDS,
  CLI_FORMATS,
  CLI_OPTIONS,
  CLI_USAGE_TEXT,
  CLI_VERSION,
  CLI_VERSION_JSON,
  CliCheckOutcomeShape,
  IoAckShape,
  TargetFilesShape,
  formatVersionJson,
  parseCliArgv,
  runCli,
  runKernelCheck,
  runKernelEff,
  runKernelEval,
  snapshotProjectFromFiles,
  type CliCaps,
  type CliCheckOutcome,
  type CliCommand,
  type CliDiagnostic,
  type KernelReq,
  type ScriptedEffHandler,
} from "@sound-ts/cli";
import {
  exitCodeFor,
  firstTarget,
  formatDiagnostic,
  formatDiagnostics,
  formatErrorLine,
} from "../packages/cli/src/cli.sound.ts";
import {
  CLI_SRC_DIR,
  CLI_SRC_ENTRY as CLI_ENTRY,
  REPO_ROOT,
  dispatchScripted as evalScriptedHandler,
  makeTempDir,
} from "./helpers.ts";

const CLI_SOUND_FILE = path.join(CLI_SRC_DIR, "cli.sound.ts");

function runCliSubprocess(args: readonly string[]) {
  return spawnSync(process.execPath, [CLI_ENTRY, ...args], {
    cwd: REPO_ROOT,
    encoding: "utf8",
  });
}

describe("Step 3b: Self-Hosted CLI (packages/cli/src/cli.sound.ts) + Declarative parseArgs", () => {
  it("verifies packages/cli/src/cli.sound.ts via sound-ts-kernel at PROVED [P] and strips cleanly on Node 26", () => {
    const source = fs.readFileSync(CLI_SOUND_FILE, "utf8");
    const stripped = stripTypeScriptTypes(source, { mode: "strip" });
    assert.ok(stripped.length > 0);

    const project = snapshotProjectFromFiles(CLI_SRC_DIR, [CLI_SOUND_FILE]);
    const res = runKernelCheck(project);
    assert.equal(res.ok, true, JSON.stringify(res));
    assert.deepEqual(res.refuted, []);
    assert.deepEqual(res.abstractFailures, []);

    const mod = res.modules.find((m) => m.modName === "cli");
    assert.ok(mod, "expected module 'cli' in kernel manifest");
    assert.equal(mod.filePath, "cli.sound.ts");
    assert.equal(mod.grade, "PROVED");
    assert.equal(mod.stratum, "[P]");
    assert.deepEqual(mod.wrapGates, []);

    const exitObls = mod.obligations.filter((o) => o.fnName === "exitCodeFor");
    assert.equal(exitObls.length, 5, JSON.stringify(exitObls));
    assert.ok(exitObls.some((o) => o.kind === "ensures"));
    assert.equal(
      exitObls.filter((o) => o.kind === "refinement" && o.calleeName === "isExitCode").length,
      4,
    );
    assert.ok(
      exitObls.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"),
      JSON.stringify(exitObls),
    );
    assert.ok(mod.obligations.every((o) => o.verdict === "PROVED" && o.stratum === "[P]"));
    assert.deepEqual(mod.claimCounts, { proved: 2, tested: 0, sparse: 0, vacuous: 0, refuted: 0 });
    assert.deepEqual(res.residual.defects, []);
    assert.deepEqual(res.residual.kernel, []);
    assert.deepEqual(
      mod.claims.map((c) => c.fnName),
      ["exitCodeFor", "runCli"],
    );
    assert.ok(mod.claims.every((c) => c.verdict === "PROVED" && c.stratum === "[P]"));
    const runCliClaim = mod.claims.find((c) => c.fnName === "runCli")!;
    assert.equal(runCliClaim.isEffect, true);
    assert.deepEqual(runCliClaim.deps, [{ modName: "cli", fnName: "exitCodeFor", stratum: "[P]" }]);

    const runCliEff = mod.effects.find((e) => e.fnName === "runCli");
    assert.ok(runCliEff, "expected effect manifest for 'runCli'");
    assert.equal(runCliEff.isBoundary, true);
    assert.equal(runCliEff.stratum, "[P]");
    assert.equal(runCliEff.allPurePublic, true);
    assert.deepEqual(runCliEff.allowedCaps, ["fs", "io", "kernel"]);
    assert.deepEqual(runCliEff.allowedRes, []);
    assert.deepEqual(runCliEff.obsCaps, ["fs", "io", "kernel"]);
    assert.deepEqual(runCliEff.secretCaps, []);
    assert.deepEqual(runCliEff.secretRes, []);
    assert.equal(runCliEff.allowedCaps.includes("fsWrite"), false);
    assert.equal(runCliEff.allowedCaps.includes("net"), false);
    assert.match(
      res.manifest,
      /effect runCli: \[boundary\] .* \[PROVED \[P\]: caps=\[fs, io, kernel\], res=\[\], bracket-balanced, secret-noninterfering\]/,
    );

    // Boundary runtime hardening on runCli: rejects empty targets, bad format, forged capability
    const dummyCaps: CliCaps = {
      fs: Eff.capability("fs", TargetFilesShape, () => []),
      kernel: Eff.capability("kernel", CliCheckOutcomeShape, () => ({
        kind: "ok",
        manifest: "",
        jsonReport: "{}",
      })),
      io: Eff.capability("io", IoAckShape, () => "ok"),
    };
    assert.throws(
      () =>
        runCli(
          {
            cmd: "check",
            format: "text",
            targets: [],
            dumpIr: false,
            checkOuterImports: false,
            baselinePath: undefined,
            writeBaselinePath: undefined,
            lockSpecPath: undefined,
            writeLockPath: undefined,
          },
          dummyCaps,
        ),
      TypeError,
    );
    assert.throws(
      () =>
        (runCli as (cmd: unknown, caps: unknown) => unknown)(
          {
            cmd: "check",
            format: "yaml",
            targets: ["a.sound.ts"],
            dumpIr: false,
            checkOuterImports: false,
            baselinePath: undefined,
            writeBaselinePath: undefined,
            lockSpecPath: undefined,
            writeLockPath: undefined,
          },
          dummyCaps,
        ),
      TypeError,
    );
    assert.throws(
      () =>
        runCli(
          { cmd: "help" },
          {
            ...dummyCaps,
            io: (() => Eff.pure("forged")) as CliCaps["io"],
          },
        ),
      TypeError,
    );
  });

  it("matches Lean runKernelEval and Node 26 V8 bit-for-bit on pure CLI helpers", () => {
    const project = snapshotProjectFromFiles(CLI_SRC_DIR, [CLI_SOUND_FILE]);
    const diagProj: CliDiagnostic = {
      filePath: "",
      lineCol: "1:1",
      code: "E_PROJECT",
      message: "no sound files",
    };
    const diagFile: CliDiagnostic = {
      filePath: "bad.sound.ts",
      lineCol: "12:4",
      code: "E_TYPE_MISMATCH",
      message: "expected bigint",
    };

    const cases: ReadonlyArray<{
      readonly fn: string;
      readonly args: readonly unknown[];
      readonly v8: unknown;
    }> = [
      { fn: "exitCodeFor", args: ["help"], v8: exitCodeFor("help") },
      { fn: "exitCodeFor", args: ["ok"], v8: exitCodeFor("ok") },
      { fn: "exitCodeFor", args: ["checkFail"], v8: exitCodeFor("checkFail") },
      { fn: "exitCodeFor", args: ["usageError"], v8: exitCodeFor("usageError") },
      { fn: "firstTarget", args: [["a.sound.ts", "b.sound.ts"]], v8: firstTarget(["a.sound.ts", "b.sound.ts"]) },
      { fn: "firstTarget", args: [["", "b.sound.ts"]], v8: firstTarget(["", "b.sound.ts"]) },
      { fn: "firstTarget", args: [[]], v8: firstTarget([]) },
      { fn: "formatErrorLine", args: ["bad flag"], v8: formatErrorLine("bad flag") },
      { fn: "formatErrorLine", args: ["ERROR: already prefixed"], v8: formatErrorLine("ERROR: already prefixed") },
      { fn: "formatVersionJson", args: [CLI_VERSION], v8: formatVersionJson(CLI_VERSION) },
      { fn: "formatVersionJson", args: ["1.2.3"], v8: formatVersionJson("1.2.3") },
      { fn: "formatDiagnostic", args: [diagProj], v8: formatDiagnostic(diagProj) },
      { fn: "formatDiagnostic", args: [diagFile], v8: formatDiagnostic(diagFile) },
      {
        fn: "formatDiagnostics",
        args: [[diagProj, diagFile]],
        v8: formatDiagnostics([diagProj, diagFile]),
      },
    ];

    for (const tc of cases) {
      const lean = runKernelEval(project, "cli", tc.fn, tc.args);
      if (!lean.ok) assert.fail(`${tc.fn}: ${JSON.stringify(lean)}`);
      assert.deepEqual(tc.v8, lean.value, `${tc.fn}: V8 vs Lean mismatch`);
    }
  });

  it("matches Lean runKernelEff and Node 26 V8 Eff.runTraced bit-for-bit across all runCli scenarios", async () => {
    const project = snapshotProjectFromFiles(CLI_SRC_DIR, [CLI_SOUND_FILE]);

    const runV8 = async (
      command: CliCommand,
      ext: Readonly<Record<string, ScriptedEffHandler>>,
    ) => {
      const caps: CliCaps = {
        fs: Eff.capability("fs", TargetFilesShape, (target: string) =>
          evalScriptedHandler(ext["fs"]!, target) as readonly string[],
        ),
        kernel: Eff.capability("kernel", CliCheckOutcomeShape, (req: KernelReq) =>
          evalScriptedHandler(ext["kernel"]!, req) as CliCheckOutcome,
        ),
        io: Eff.capability("io", IoAckShape, (msg) =>
          evalScriptedHandler(ext["io"]!, msg) as string,
        ),
      };
      return Eff.runTraced(runCli(command, caps));
    };

    const okIo: ScriptedEffHandler = { kind: "ok", value: "ok" };
    const defaultFs: ScriptedEffHandler = {
      cases: [
        { arg: "a.sound.ts", response: { kind: "ok", value: ["/abs/a.sound.ts"] } },
        {
          arg: "b.sound.ts",
          response: { kind: "ok", value: ["/abs/b1.sound.ts", "/abs/b2.sound.ts"] },
        },
        { arg: "missing.sound.ts", response: { kind: "err", reason: "ENOENT: missing.sound.ts" } },
      ],
      default: { kind: "err", reason: "unexpected-fs-target" },
    };

    const okOutcome: CliCheckOutcome = {
      kind: "ok",
      manifest: "module a [grade=PROVED [P]]",
      jsonReport: '{"ok":true}',
    };
    const failWithRawError: CliCheckOutcome = {
      kind: "fail",
      error: "verification failed",
      diagnostics: [
        { filePath: "", lineCol: "1:1", code: "E_PROJECT", message: "project failure" },
        { filePath: "bad.sound.ts", lineCol: "12:4", code: "E_TYPE_MISMATCH", message: "expected bigint" },
      ],
      jsonReport: '{"ok":false,"error":"verification failed"}',
    };
    const failWithPrefixedError: CliCheckOutcome = {
      kind: "fail",
      error: "ERROR: already formatted",
      diagnostics: [
        { filePath: "bad.sound.ts", lineCol: "3:1", code: "E_SYNTAX", message: "bad token" },
      ],
      jsonReport: '{"ok":false,"error":"ERROR: already formatted"}',
    };
    const failWithoutError: CliCheckOutcome = {
      kind: "fail",
      error: undefined,
      diagnostics: [
        { filePath: "bad.sound.ts", lineCol: "7:2", code: "CONTRACT_REFUTED", message: "refuted" },
      ],
      jsonReport: '{"ok":false}',
    };

    const expectedMultiReq: KernelReq = {
      rootTarget: "a.sound.ts",
      fileGroups: [["/abs/a.sound.ts"], ["/abs/b1.sound.ts", "/abs/b2.sound.ts"]],
      dumpIr: false,
      checkOuterImports: false,
      baselinePath: undefined,
      writeBaselinePath: undefined,
      lockSpecPath: undefined,
      writeLockPath: undefined,
    };

    const scenarios: ReadonlyArray<{
      readonly label: string;
      readonly command: CliCommand;
      readonly ext: Readonly<Record<string, ScriptedEffHandler>>;
      readonly expectOutcome:
        | { readonly kind: "ok"; readonly value: bigint }
        | { readonly kind: "err"; readonly reason: string };
      readonly checkTrace: (trace: readonly { readonly kind: string; readonly name?: string; readonly arg?: unknown }[]) => void;
    }> = [
      {
        label: "help -> 0n",
        command: { cmd: "help" },
        ext: { fs: defaultFs, kernel: { kind: "ok", value: okOutcome }, io: okIo },
        expectOutcome: { kind: "ok", value: 0n },
        checkTrace: (tr) => {
          assert.equal(tr.length, 1);
          assert.deepEqual(tr[0]?.arg, { channel: "stdout", text: CLI_USAGE_TEXT });
        },
      },
      {
        label: "version -> 0n",
        command: { cmd: "version", version: CLI_VERSION },
        ext: { fs: defaultFs, kernel: { kind: "ok", value: okOutcome }, io: okIo },
        expectOutcome: { kind: "ok", value: 0n },
        checkTrace: (tr) => {
          assert.equal(tr.length, 1);
          assert.deepEqual(tr[0]?.arg, { channel: "stdout", text: CLI_VERSION_JSON });
        },
      },
      {
        label: "usageError (unprefixed) -> 2n",
        command: { cmd: "usageError", message: "Unknown subcommand 'nope'." },
        ext: { fs: defaultFs, kernel: { kind: "ok", value: okOutcome }, io: okIo },
        expectOutcome: { kind: "ok", value: 2n },
        checkTrace: (tr) => {
          assert.equal(tr.length, 2);
          assert.deepEqual(tr[0]?.arg, { channel: "stderr", text: "ERROR: Unknown subcommand 'nope'." });
          assert.deepEqual(tr[1]?.arg, { channel: "stderr", text: CLI_USAGE_TEXT });
        },
      },
      {
        label: "usageError (already prefixed with ERROR:) -> 2n",
        command: { cmd: "usageError", message: "ERROR: bad flag" },
        ext: { fs: defaultFs, kernel: { kind: "ok", value: okOutcome }, io: okIo },
        expectOutcome: { kind: "ok", value: 2n },
        checkTrace: (tr) => {
          assert.equal(tr.length, 2);
          assert.deepEqual(tr[0]?.arg, { channel: "stderr", text: "ERROR: bad flag" });
          assert.deepEqual(tr[1]?.arg, { channel: "stderr", text: CLI_USAGE_TEXT });
        },
      },
      {
        label: "check text multi-target ok -> 0n (left-to-right fs via Eff.forEach)",
        command: {
          cmd: "check",
          format: "text",
          targets: ["a.sound.ts", "b.sound.ts"],
          dumpIr: false,
          checkOuterImports: false,
          baselinePath: undefined,
          writeBaselinePath: undefined,
          lockSpecPath: undefined,
          writeLockPath: undefined,
        },
        ext: {
          fs: defaultFs,
          kernel: {
            cases: [{ arg: expectedMultiReq, response: { kind: "ok", value: okOutcome } }],
            default: { kind: "err", reason: "unexpected-kernel-req" },
          },
          io: okIo,
        },
        expectOutcome: { kind: "ok", value: 0n },
        checkTrace: (tr) => {
          assert.deepEqual(
            tr.map((e) => e.name),
            ["fs", "fs", "kernel", "io"],
          );
          assert.equal(tr[0]?.arg, "a.sound.ts");
          assert.equal(tr[1]?.arg, "b.sound.ts");
          assert.deepEqual(tr[2]?.arg, expectedMultiReq);
          assert.deepEqual(tr[3]?.arg, { channel: "stdout", text: okOutcome.manifest });
        },
      },
      {
        label: "check text fail (unprefixed error + 2 diagnostics incl. empty filePath) -> 1n",
        command: {
          cmd: "check",
          format: "text",
          targets: ["a.sound.ts"],
          dumpIr: false,
          checkOuterImports: false,
          baselinePath: undefined,
          writeBaselinePath: undefined,
          lockSpecPath: undefined,
          writeLockPath: undefined,
        },
        ext: {
          fs: defaultFs,
          kernel: { kind: "ok", value: failWithRawError },
          io: okIo,
        },
        expectOutcome: { kind: "ok", value: 1n },
        checkTrace: (tr) => {
          assert.deepEqual(
            tr.map((e) => e.name),
            ["fs", "kernel", "io", "io", "io"],
          );
          assert.deepEqual(tr[2]?.arg, { channel: "stderr", text: "ERROR: verification failed" });
          assert.deepEqual(tr[3]?.arg, { channel: "stderr", text: "<project> [E_PROJECT] project failure" });
          assert.deepEqual(tr[4]?.arg, {
            channel: "stderr",
            text: "bad.sound.ts:12:4 [E_TYPE_MISMATCH] expected bigint",
          });
        },
      },
      {
        label: "check text fail (already prefixed ERROR: + 1 diagnostic) -> 1n",
        command: {
          cmd: "check",
          format: "text",
          targets: ["a.sound.ts"],
          dumpIr: false,
          checkOuterImports: false,
          baselinePath: undefined,
          writeBaselinePath: undefined,
          lockSpecPath: undefined,
          writeLockPath: undefined,
        },
        ext: {
          fs: defaultFs,
          kernel: { kind: "ok", value: failWithPrefixedError },
          io: okIo,
        },
        expectOutcome: { kind: "ok", value: 1n },
        checkTrace: (tr) => {
          assert.deepEqual(
            tr.map((e) => e.name),
            ["fs", "kernel", "io", "io"],
          );
          assert.deepEqual(tr[2]?.arg, { channel: "stderr", text: "ERROR: already formatted" });
          assert.deepEqual(tr[3]?.arg, {
            channel: "stderr",
            text: "bad.sound.ts:3:1 [E_SYNTAX] bad token",
          });
        },
      },
      {
        label: "check text fail (error === undefined + 1 diagnostic) -> 1n",
        command: {
          cmd: "check",
          format: "text",
          targets: ["a.sound.ts"],
          dumpIr: false,
          checkOuterImports: false,
          baselinePath: undefined,
          writeBaselinePath: undefined,
          lockSpecPath: undefined,
          writeLockPath: undefined,
        },
        ext: {
          fs: defaultFs,
          kernel: { kind: "ok", value: failWithoutError },
          io: okIo,
        },
        expectOutcome: { kind: "ok", value: 1n },
        checkTrace: (tr) => {
          assert.deepEqual(
            tr.map((e) => e.name),
            ["fs", "kernel", "io"],
          );
          assert.deepEqual(tr[2]?.arg, {
            channel: "stderr",
            text: "bad.sound.ts:7:2 [CONTRACT_REFUTED] refuted",
          });
        },
      },
      {
        label: "check json ok -> 0n (stdout jsonReport)",
        command: {
          cmd: "check",
          format: "json",
          targets: ["a.sound.ts"],
          dumpIr: false,
          checkOuterImports: false,
          baselinePath: undefined,
          writeBaselinePath: undefined,
          lockSpecPath: undefined,
          writeLockPath: undefined,
        },
        ext: { fs: defaultFs, kernel: { kind: "ok", value: okOutcome }, io: okIo },
        expectOutcome: { kind: "ok", value: 0n },
        checkTrace: (tr) => {
          assert.deepEqual(
            tr.map((e) => e.name),
            ["fs", "kernel", "io"],
          );
          assert.deepEqual(tr[2]?.arg, { channel: "stdout", text: okOutcome.jsonReport });
        },
      },
      {
        label: "check json fail -> 1n (stdout jsonReport)",
        command: {
          cmd: "check",
          format: "json",
          targets: ["a.sound.ts"],
          dumpIr: false,
          checkOuterImports: false,
          baselinePath: undefined,
          writeBaselinePath: undefined,
          lockSpecPath: undefined,
          writeLockPath: undefined,
        },
        ext: { fs: defaultFs, kernel: { kind: "ok", value: failWithRawError }, io: okIo },
        expectOutcome: { kind: "ok", value: 1n },
        checkTrace: (tr) => {
          assert.deepEqual(
            tr.map((e) => e.name),
            ["fs", "kernel", "io"],
          );
          assert.deepEqual(tr[2]?.arg, { channel: "stdout", text: failWithRawError.jsonReport });
        },
      },
      {
        label: "check fail-fast when first fs target fails (second target never called)",
        command: {
          cmd: "check",
          format: "text",
          targets: ["missing.sound.ts", "b.sound.ts"],
          dumpIr: false,
          checkOuterImports: false,
          baselinePath: undefined,
          writeBaselinePath: undefined,
          lockSpecPath: undefined,
          writeLockPath: undefined,
        },
        ext: { fs: defaultFs, kernel: { kind: "ok", value: okOutcome }, io: okIo },
        expectOutcome: { kind: "err", reason: "ENOENT: missing.sound.ts" },
        checkTrace: (tr) => {
          assert.deepEqual(tr, []);
        },
      },
      {
        label: "check fail-fast mid-list when second fs target fails (first recorded, third never called)",
        command: {
          cmd: "check",
          format: "text",
          targets: ["a.sound.ts", "missing.sound.ts", "b.sound.ts"],
          dumpIr: false,
          checkOuterImports: false,
          baselinePath: undefined,
          writeBaselinePath: undefined,
          lockSpecPath: undefined,
          writeLockPath: undefined,
        },
        ext: { fs: defaultFs, kernel: { kind: "ok", value: okOutcome }, io: okIo },
        expectOutcome: { kind: "err", reason: "ENOENT: missing.sound.ts" },
        checkTrace: (tr) => {
          assert.equal(tr.length, 1);
          assert.equal(tr[0]?.name, "fs");
          assert.equal(tr[0]?.arg, "a.sound.ts");
        },
      },
    ];

    for (const sc of scenarios) {
      const lean = runKernelEff(project, "cli", "runCli", [sc.command], sc.ext, {});
      if (!lean.ok) assert.fail(`${sc.label}: ${JSON.stringify(lean)}`);
      const v8 = await runV8(sc.command, sc.ext);

      assert.deepEqual(lean.outcome, sc.expectOutcome, `${sc.label}: Lean outcome mismatch`);
      assert.deepEqual(v8.outcome, lean.outcome, `${sc.label}: V8 vs Lean outcome mismatch`);
      assert.deepEqual(v8.trace, lean.trace, `${sc.label}: V8 vs Lean trace mismatch`);
      sc.checkTrace(lean.trace);
    }

    // Inbound capability response quarantine on V8: malformed kernel result becomes { kind: "err" }
    const badKernelCaps: CliCaps = {
      fs: Eff.capability("fs", TargetFilesShape, () => ["/abs/a.sound.ts"]),
      kernel: Eff.capability("kernel", CliCheckOutcomeShape, (() => ({
        kind: "ok",
        manifest: "missing jsonReport",
      })) as unknown as (req: KernelReq) => CliCheckOutcome),
      io: Eff.capability("io", IoAckShape, () => "ok"),
    };
    const quarantined = await Eff.runTraced(
      runCli(
        {
          cmd: "check",
          format: "text",
          targets: ["a.sound.ts"],
          dumpIr: false,
          checkOuterImports: false,
          baselinePath: undefined,
          writeBaselinePath: undefined,
          lockSpecPath: undefined,
          writeLockPath: undefined,
        },
        badKernelCaps,
      ),
    );
    assert.equal(quarantined.outcome.kind, "err");
    assert.match(quarantined.outcome.reason, /capability 'kernel' returned invalid value/);
    assert.deepEqual(
      quarantined.trace.map((e) => (e.kind === "ext" ? e.name : e.kind)),
      ["fs"],
    );
  });

  it("parses CLI arguments declaratively via node:util parseArgs (parseCliArgv)", () => {
    assert.ok(Object.hasOwn(CLI_COMMANDS, "check"));
    assert.ok(Object.hasOwn(CLI_COMMANDS, "help"));
    assert.deepEqual(CLI_FORMATS, ["text", "json"]);
    assert.equal(CLI_OPTIONS.help.short, "h");
    assert.equal(CLI_OPTIONS.format.short, "f");

    assert.deepEqual(parseCliArgv([]), { cmd: "help" });
    assert.deepEqual(parseCliArgv(["-h"]), { cmd: "help" });
    assert.deepEqual(parseCliArgv(["--help"]), { cmd: "help" });
    assert.deepEqual(parseCliArgv(["help"]), { cmd: "help" });
    assert.deepEqual(parseCliArgv(["check", "--help"]), { cmd: "help" });

    assert.deepEqual(parseCliArgv(["--version"]), { cmd: "version", version: CLI_VERSION });
    assert.deepEqual(parseCliArgv(["version"]), { cmd: "version", version: CLI_VERSION });

    assert.deepEqual(parseCliArgv(["check", "dir"]), {
      cmd: "check",
      format: "text",
      targets: ["dir"],
      dumpIr: false,
      checkOuterImports: false,
      baselinePath: undefined,
      writeBaselinePath: undefined,
      lockSpecPath: undefined,
      writeLockPath: undefined,
    });
    assert.deepEqual(parseCliArgv(["check", "dir", "--dump-ir"]), {
      cmd: "check",
      format: "text",
      targets: ["dir"],
      dumpIr: true,
      checkOuterImports: false,
      baselinePath: undefined,
      writeBaselinePath: undefined,
      lockSpecPath: undefined,
      writeLockPath: undefined,
    });
    assert.deepEqual(parseCliArgv(["check", "dir", "--check-outer-imports"]), {
      cmd: "check",
      format: "text",
      targets: ["dir"],
      dumpIr: false,
      checkOuterImports: true,
      baselinePath: undefined,
      writeBaselinePath: undefined,
      lockSpecPath: undefined,
      writeLockPath: undefined,
    });
    assert.deepEqual(parseCliArgv(["check", "dir", "--baseline", "ci/base.json", "--write-baseline", "ci/next.json"]), {
      cmd: "check",
      format: "text",
      targets: ["dir"],
      dumpIr: false,
      checkOuterImports: false,
      baselinePath: "ci/base.json",
      writeBaselinePath: "ci/next.json",
      lockSpecPath: undefined,
      writeLockPath: undefined,
    });
    assert.deepEqual(
      parseCliArgv(["check", "dir", "--lock-spec", "ci/spec.lock.json", "--write-lock", "ci/next.lock.json"]),
      {
        cmd: "check",
        format: "text",
        targets: ["dir"],
        dumpIr: false,
        checkOuterImports: false,
        baselinePath: undefined,
        writeBaselinePath: undefined,
        lockSpecPath: "ci/spec.lock.json",
        writeLockPath: "ci/next.lock.json",
      },
    );
    assert.deepEqual(parseCliArgv(["check", "a", "b", "--json"]), {
      cmd: "check",
      format: "json",
      targets: ["a", "b"],
      dumpIr: false,
      checkOuterImports: false,
      baselinePath: undefined,
      writeBaselinePath: undefined,
      lockSpecPath: undefined,
      writeLockPath: undefined,
    });
    assert.deepEqual(parseCliArgv(["check", "dir", "--format", "json"]), {
      cmd: "check",
      format: "json",
      targets: ["dir"],
      dumpIr: false,
      checkOuterImports: false,
      baselinePath: undefined,
      writeBaselinePath: undefined,
      lockSpecPath: undefined,
      writeLockPath: undefined,
    });
    assert.deepEqual(parseCliArgv(["check", "dir", "-f", "text"]), {
      cmd: "check",
      format: "text",
      targets: ["dir"],
      dumpIr: false,
      checkOuterImports: false,
      baselinePath: undefined,
      writeBaselinePath: undefined,
      lockSpecPath: undefined,
      writeLockPath: undefined,
    });
    assert.deepEqual(parseCliArgv(["check", "dir", "--json", "--format", "json"]), {
      cmd: "check",
      format: "json",
      targets: ["dir"],
      dumpIr: false,
      checkOuterImports: false,
      baselinePath: undefined,
      writeBaselinePath: undefined,
      lockSpecPath: undefined,
      writeLockPath: undefined,
    });

    const conflict = parseCliArgv(["check", "dir", "--json", "--format", "text"]);
    assert.equal(conflict.cmd, "usageError");
    assert.match(conflict.message, /Conflicting output flags/);

    const badFormat = parseCliArgv(["check", "dir", "--format", "yaml"]);
    assert.equal(badFormat.cmd, "usageError");
    assert.match(badFormat.message, /Invalid --format 'yaml'/);

    const unknownOpt = parseCliArgv(["check", "dir", "--bogus"]);
    assert.equal(unknownOpt.cmd, "usageError");
    assert.match(unknownOpt.message, /--bogus/);

    const missingOptArg = parseCliArgv(["check", "dir", "--format"]);
    assert.equal(missingOptArg.cmd, "usageError");

    const unknownCmd = parseCliArgv(["unknown"]);
    assert.equal(unknownCmd.cmd, "usageError");
    assert.match(unknownCmd.message, /Unknown subcommand 'unknown'/);

    const protoCmd = parseCliArgv(["toString"]);
    assert.equal(protoCmd.cmd, "usageError");
    assert.match(protoCmd.message, /Unknown subcommand 'toString'/);

    const noTargets = parseCliArgv(["check"]);
    assert.equal(noTargets.cmd, "usageError");
    assert.match(noTargets.message, /at least one/);

    const flagWithoutSubcmd = parseCliArgv(["--json"]);
    assert.equal(flagWithoutSubcmd.cmd, "usageError");
    assert.match(flagWithoutSubcmd.message, /Missing subcommand/);
  });

  it("executes real Node 26 CLI subprocesses end-to-end (self-check, order-flow, json/text, help, usage errors, failing fixture)", () => {
    // 1. Self-check!
    const selfCheck = runCliSubprocess(["check", "packages/cli/src/cli.sound.ts"]);
    assert.equal(
      selfCheck.status,
      0,
      `self-check failed:\nSTDOUT:\n${selfCheck.stdout}\nSTDERR:\n${selfCheck.stderr}`,
    );
    assert.match(selfCheck.stdout, /module cli \(cli\.sound\.ts\) \[grade=PROVED \[P\]\]/);
    assert.match(selfCheck.stdout, /effect runCli: \[boundary\]/);
    assert.match(selfCheck.stdout, /PROVED \[P\]/);

    // 2. examples/order-flow (text, --json, --format json)
    const orderText = runCliSubprocess(["check", "examples/order-flow"]);
    assert.equal(orderText.status, 0, orderText.stderr);
    assert.match(orderText.stdout, /PROVED \[P\]/);

    for (const jsonArgs of [
      ["check", "examples/order-flow", "--json"],
      ["check", "examples/order-flow", "--format", "json"],
      ["check", "examples/order-flow", "-f", "json"],
    ]) {
      const res = runCliSubprocess(jsonArgs);
      assert.equal(res.status, 0, `${jsonArgs.join(" ")}: ${res.stderr}`);
      const parsed = JSON.parse(res.stdout) as { readonly ok: boolean; readonly modules: readonly unknown[] };
      assert.equal(parsed.ok, true);
      assert.equal(parsed.modules.length, 5);
    }

    // 3. Help invocations -> exit 0
    for (const helpArgs of [[], ["--help"], ["-h"], ["help"]]) {
      const res = runCliSubprocess(helpArgs);
      assert.equal(res.status, 0, `${helpArgs.join(" ")}: ${res.stderr}`);
      assert.equal(res.stdout.trim(), CLI_USAGE_TEXT);
    }

    // 4. Usage errors -> exit 2
    for (const badArgs of [
      ["nope"],
      ["check"],
      ["check", "examples/order-flow", "--bogus"],
      ["check", "examples/order-flow", "--format", "yaml"],
      ["check", "examples/order-flow", "--json", "--format", "text"],
    ]) {
      const res = runCliSubprocess(badArgs);
      assert.equal(res.status, 2, `${badArgs.join(" ")}: expected exit 2, got ${res.status}`);
      assert.match(res.stderr, /ERROR:/);
      assert.ok(res.stderr.includes(CLI_USAGE_TEXT));
    }

    // 5. Failing temporary *.sound.ts fixture -> exit 1 with formatted diagnostic on stderr (and JSON on stdout)
    const tmpDir = makeTempDir("soundts-self-host-cli-");
    try {
      const badFile = path.join(tmpDir, "broken.sound.ts");
      fs.writeFileSync(
        badFile,
        `export function broken(x: bigint): string {\n  return x + 1n;\n}\n`,
        "utf8",
      );

      const failText = runCliSubprocess(["check", badFile]);
      assert.equal(failText.status, 1, `expected exit 1, got ${failText.status}`);
      assert.match(failText.stderr, /broken\.sound\.ts:2:\d+ \[E_TYPE_MISMATCH\]/);

      const failJson = runCliSubprocess(["check", badFile, "--format", "json"]);
      assert.equal(failJson.status, 1, `expected exit 1, got ${failJson.status}`);
      const parsedFail = JSON.parse(failJson.stdout) as {
        readonly ok: boolean;
        readonly diagnostics?: readonly { readonly code: string }[];
      };
      assert.equal(parsedFail.ok, false);
      assert.ok((parsedFail.diagnostics ?? []).some((d) => d.code === "E_TYPE_MISMATCH"));

      // Missing path fails cleanly via Eff capability error -> exit 1 with ERROR: on stderr
      const missingRes = runCliSubprocess(["check", path.join(tmpDir, "does-not-exist.sound.ts")]);
      assert.equal(missingRes.status, 1);
      assert.match(missingRes.stderr, /ERROR:/);
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }

    // 6. Multi-target CLI check -> exit 0
    const multiRes = runCliSubprocess([
      "check",
      "examples/order-flow/state.sound.ts",
      "examples/order-flow/money.sound.ts",
      "--format",
      "json",
    ]);
    assert.equal(multiRes.status, 0, multiRes.stderr);
    const multiParsed = JSON.parse(multiRes.stdout) as {
      readonly ok: boolean;
      readonly modules: readonly { readonly modName: string }[];
    };
    assert.equal(multiParsed.ok, true);
    assert.deepEqual(
      multiParsed.modules.map((m) => m.modName).sort(),
      ["money", "state"],
    );
  });
});
