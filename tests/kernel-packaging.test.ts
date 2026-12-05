import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { createRequire } from "node:module";
import * as os from "node:os";
import * as path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import { findKernelBin } from "@sound-ts/cli";

const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(TESTS_DIR, "..");
const PACKAGE_KERNEL_SCRIPT = path.join(REPO_ROOT, "scripts", "package-kernel.mjs");
const RUNTIME_PKG_DIR = path.join(REPO_ROOT, "packages", "sound-ts");
const CLI_PKG_DIR = path.join(REPO_ROOT, "packages", "cli");

const HOST_TARGET = `${process.platform}-${process.arch}`;
const HOST_BIN_NAME = process.platform === "win32" ? "sound-ts-kernel.exe" : "sound-ts-kernel";
const HOST_KERNEL_PKG = `@sound-ts/kernel-${HOST_TARGET}`;

interface KernelPkgJson {
  readonly name: string;
  readonly version: string;
  readonly license: string;
  readonly repository: { readonly type: string; readonly url: string };
  readonly os: readonly string[];
  readonly cpu: readonly string[];
  readonly bin: Readonly<Record<string, string>>;
  readonly files: readonly string[];
  readonly exports: Readonly<Record<string, string>>;
}

function resolveBuiltKernelBin(): string {
  const defaultLakeBin = path.join(REPO_ROOT, ".lake", "build", "bin", HOST_BIN_NAME);
  if (fs.existsSync(defaultLakeBin)) {
    return defaultLakeBin;
  }
  return findKernelBin();
}

function readCliVersion(): string {
  const raw = fs.readFileSync(path.join(CLI_PKG_DIR, "package.json"), "utf8");
  const parsed = JSON.parse(raw) as { readonly version: string };
  return parsed.version;
}

function copyDirRecursive(src: string, dst: string): void {
  fs.mkdirSync(dst, { recursive: true });
  for (const entry of fs.readdirSync(src, { withFileTypes: true })) {
    const srcPath = path.join(src, entry.name);
    const dstPath = path.join(dst, entry.name);
    if (entry.isDirectory()) {
      copyDirRecursive(srcPath, dstPath);
    } else {
      fs.copyFileSync(srcPath, dstPath);
    }
  }
}

function makeTempDir(prefix: string): string {
  return fs.mkdtempSync(path.join(os.tmpdir(), prefix));
}

function assertNoLakeInAncestors(dir: string): void {
  let cur = path.resolve(dir);
  while (true) {
    assert.equal(
      fs.existsSync(path.join(cur, ".lake")),
      false,
      `Expected no .lake directory in ancestor '${cur}' of isolated test dir`,
    );
    const parent = path.dirname(cur);
    if (parent === cur) break;
    cur = parent;
  }
}

function cleanKernelEnv(): NodeJS.ProcessEnv {
  const env: NodeJS.ProcessEnv = { ...process.env };
  delete env["SOUND_TS_KERNEL"];
  return env;
}

function setupIsolatedWorkspace(rootDir: string, packagedKernelDir: string): {
  readonly cliEntry: string;
  readonly binLink: string;
  readonly kernelPkgDst: string;
  readonly sampleFile: string;
} {
  const nm = path.join(rootDir, "node_modules");
  const soundTsDst = path.join(nm, "sound-ts");
  const cliDst = path.join(nm, "@sound-ts", "cli");
  const kernelPkgDst = path.join(nm, HOST_KERNEL_PKG);
  const binDir = path.join(nm, ".bin");

  // Copy real non-symlinked sound-ts runtime package
  fs.mkdirSync(soundTsDst, { recursive: true });
  fs.copyFileSync(
    path.join(RUNTIME_PKG_DIR, "package.json"),
    path.join(soundTsDst, "package.json"),
  );
  copyDirRecursive(path.join(RUNTIME_PKG_DIR, "dist"), path.join(soundTsDst, "dist"));

  // Copy real non-symlinked @sound-ts/cli package
  fs.mkdirSync(cliDst, { recursive: true });
  fs.copyFileSync(path.join(CLI_PKG_DIR, "package.json"), path.join(cliDst, "package.json"));
  copyDirRecursive(path.join(CLI_PKG_DIR, "dist"), path.join(cliDst, "dist"));
  const cliEntry = path.join(cliDst, "dist", "cli.js");
  if (process.platform !== "win32") {
    fs.chmodSync(cliEntry, 0o755);
  }

  // Copy typescript dependency so isolated node_modules has zero ambient lookups
  const req = createRequire(import.meta.url);
  const tsPkgJson = req.resolve("typescript/package.json");
  const tsSrcDir = path.dirname(tsPkgJson);
  const tsDstDir = path.join(nm, "typescript");
  fs.mkdirSync(path.join(tsDstDir, "lib"), { recursive: true });
  fs.copyFileSync(tsPkgJson, path.join(tsDstDir, "package.json"));
  fs.copyFileSync(
    path.join(tsSrcDir, "lib", "typescript.js"),
    path.join(tsDstDir, "lib", "typescript.js"),
  );

  // Copy packaged @sound-ts/kernel-<platform>-<arch> (ZERO symlinks for package dir)
  copyDirRecursive(packagedKernelDir, kernelPkgDst);
  if (process.platform !== "win32") {
    fs.chmodSync(path.join(kernelPkgDst, "bin", HOST_BIN_NAME), 0o755);
  }

  // Create node_modules/.bin/sound-ts symlink matching npm/pnpm layout
  fs.mkdirSync(binDir, { recursive: true });
  const binLink = path.join(binDir, "sound-ts");
  fs.symlinkSync("../@sound-ts/cli/dist/cli.js", binLink);

  // Write a valid verified *.sound.ts module + valid outer caller for --check-outer-imports
  const sampleFile = path.join(rootDir, "sample.sound.ts");
  fs.writeFileSync(
    sampleFile,
    [
      'import { Shape, boundary, type Refined } from "sound-ts";',
      "const isPos = (n: bigint): boolean => n > 0n;",
      "export const PosShape = Shape.refined(Shape.big, isPos);",
      "type Pos = Refined<bigint, typeof isPos>;",
      "const incEns = (n: Pos, res: bigint): boolean => res > n;",
      "export const incPos: Refined<(n: Pos) => bigint, typeof incEns> = boundary([PosShape], (n: Pos): bigint => n + 1n);",
    ].join("\n") + "\n",
    "utf8",
  );
  fs.writeFileSync(
    path.join(rootDir, "outer.ts"),
    'import { incPos } from "./sample.sound.ts";\nexport const run = (): bigint => incPos(41n);\n',
    "utf8",
  );

  return { cliEntry, binLink, kernelPkgDst, sampleFile };
}

describe("Step B2: Kernel Packaging Script & End-to-End Packaged Kernel Resolution", () => {
  it("packages sound-ts-kernel with --verify and resolves directly from isolated node_modules/@sound-ts/kernel-<os>-<arch>", () => {
    const tmp = makeTempDir("soundts-kernel-pkg-e2e-");
    try {
      const cliVersion = readCliVersion();
      const kernelBin = resolveBuiltKernelBin();
      const pkgOutDir = path.join(tmp, "pkg");

      // 1. Run scripts/package-kernel.mjs --verify
      const packRun = spawnSync(
        process.execPath,
        [
          PACKAGE_KERNEL_SCRIPT,
          "--binary",
          kernelBin,
          "--target",
          HOST_TARGET,
          "--out-dir",
          pkgOutDir,
          "--verify",
        ],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(
        packRun.status,
        0,
        `package-kernel.mjs failed:\nSTDOUT:\n${packRun.stdout}\nSTDERR:\n${packRun.stderr}`,
      );
      assert.match(
        packRun.stdout,
        new RegExp(`verified: version=${cliVersion.replace(/\./g, "\\.")}, schemaVersion=1`),
      );

      // 2. Validate generated package metadata & files
      const pkgJson = JSON.parse(
        fs.readFileSync(path.join(pkgOutDir, "package.json"), "utf8"),
      ) as KernelPkgJson;
      assert.equal(pkgJson.name, HOST_KERNEL_PKG);
      assert.equal(pkgJson.version, cliVersion);
      assert.equal(pkgJson.license, "MIT");
      assert.equal(pkgJson.repository.type, "git");
      assert.equal(pkgJson.repository.url, "https://github.com/langify-org/sound-ts.git");
      assert.deepEqual(pkgJson.os, [process.platform]);
      assert.deepEqual(pkgJson.cpu, [process.arch]);
      assert.equal(pkgJson.bin["sound-ts-kernel"], `bin/${HOST_BIN_NAME}`);
      assert.deepEqual(pkgJson.files, [`bin/${HOST_BIN_NAME}`, "README.md", "LICENSE"]);
      assert.equal(pkgJson.exports["./package.json"], "./package.json");
      assert.equal(pkgJson.exports[`./bin/${HOST_BIN_NAME}`], `./bin/${HOST_BIN_NAME}`);

      const packagedBin = path.join(pkgOutDir, "bin", HOST_BIN_NAME);
      assert.equal(fs.existsSync(packagedBin), true);
      assert.equal(fs.existsSync(path.join(pkgOutDir, "README.md")), true);
      assert.equal(fs.existsSync(path.join(pkgOutDir, "LICENSE")), true);
      if (process.platform !== "win32") {
        const mode = fs.statSync(packagedBin).mode;
        assert.notEqual(mode & 0o111, 0, "Packaged kernel binary must be executable");
      }

      // 3. Install into completely isolated non-symlinked node_modules/ with ZERO .lake/ nearby
      const isolatedDir = path.join(tmp, "isolated");
      fs.mkdirSync(isolatedDir, { recursive: true });
      assertNoLakeInAncestors(isolatedDir);

      const { cliEntry, binLink, kernelPkgDst, sampleFile } = setupIsolatedWorkspace(
        isolatedDir,
        pkgOutDir,
      );
      const env = cleanKernelEnv();

      // 4. Confirm findKernelBin() resolves strictly to node_modules/@sound-ts/kernel-<os>-<arch>/bin/<binName>
      const expectedBinReal = fs.realpathSync(path.join(kernelPkgDst, "bin", HOST_BIN_NAME));
      const resolveProbe = spawnSync(
        process.execPath,
        [
          "--input-type=module",
          "-e",
          'import fs from "node:fs"; import { findKernelBin } from "@sound-ts/cli"; console.log(fs.realpathSync(findKernelBin()));',
        ],
        { cwd: isolatedDir, env, encoding: "utf8" },
      );
      assert.equal(
        resolveProbe.status,
        0,
        `findKernelBin probe failed:\nSTDOUT:\n${resolveProbe.stdout}\nSTDERR:\n${resolveProbe.stderr}`,
      );
      assert.equal(resolveProbe.stdout.trim(), expectedBinReal);

      // 5. Run via direct dist/cli.js entrypoint with --check-outer-imports
      const directRun = spawnSync(
        process.execPath,
        [cliEntry, "check", sampleFile, "--check-outer-imports"],
        { cwd: isolatedDir, env, encoding: "utf8" },
      );
      assert.equal(
        directRun.status,
        0,
        `Direct dist/cli.js check failed:\nSTDOUT:\n${directRun.stdout}\nSTDERR:\n${directRun.stderr}`,
      );
      assert.match(directRun.stdout, /module sample \(sample\.sound\.ts\) \[grade=PROVED \[P\]\]/);

      // 6. Run via node_modules/.bin/sound-ts symlink with --check-outer-imports
      const binCmd = process.platform === "win32" ? process.execPath : binLink;
      const binArgs =
        process.platform === "win32"
          ? [binLink, "check", sampleFile, "--check-outer-imports"]
          : ["check", sampleFile, "--check-outer-imports"];
      const symlinkRun = spawnSync(binCmd, binArgs, { cwd: isolatedDir, env, encoding: "utf8" });
      assert.equal(
        symlinkRun.status,
        0,
        `.bin/sound-ts check failed:\nSTDOUT:\n${symlinkRun.stdout}\nSTDERR:\n${symlinkRun.stderr}`,
      );
      assert.match(symlinkRun.stdout, /module sample \(sample\.sound\.ts\) \[grade=PROVED \[P\]\]/);

      // 7. Also verify --json output carries matching schemaVersion & kernelVersion
      const jsonArgs = [...binArgs, "--json"];
      const jsonRun = spawnSync(binCmd, jsonArgs, { cwd: isolatedDir, env, encoding: "utf8" });
      assert.equal(jsonRun.status, 0, jsonRun.stderr);
      const report = JSON.parse(jsonRun.stdout) as {
        readonly ok: boolean;
        readonly schemaVersion: number;
        readonly kernelVersion: string;
        readonly modules: readonly { readonly grade: string; readonly stratum: string }[];
      };
      assert.equal(report.ok, true);
      assert.equal(report.schemaVersion, 1);
      assert.equal(report.kernelVersion, cliVersion);
      assert.equal(report.modules[0]?.grade, "PROVED");
      assert.equal(report.modules[0]?.stratum, "[P]");
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("rejects a mismatched --version 9.9.9 packaged kernel both during --verify and in isolated @sound-ts/cli resolution", () => {
    const tmp = makeTempDir("soundts-kernel-pkg-mismatch-");
    try {
      const kernelBin = resolveBuiltKernelBin();
      const verifyFailDir = path.join(tmp, "pkg-verify-fail");

      // 1. --verify catches version drift between compiled kernel binary and --version 9.9.9
      const badVerifyRun = spawnSync(
        process.execPath,
        [
          PACKAGE_KERNEL_SCRIPT,
          "--binary",
          kernelBin,
          "--target",
          HOST_TARGET,
          "--out-dir",
          verifyFailDir,
          "--version",
          "9.9.9",
          "--verify",
        ],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.notEqual(badVerifyRun.status, 0, "Expected --verify to reject mismatched --version 9.9.9");
      assert.match(badVerifyRun.stderr, /version mismatch/i);
      assert.match(badVerifyRun.stderr, /9\.9\.9/);

      // 2. Packaging with --version 9.9.9 (no --verify) succeeds, and @sound-ts/cli cleanly rejects it at runtime
      const mismatchPkgDir = path.join(tmp, "pkg-999");
      const pack999 = spawnSync(
        process.execPath,
        [
          PACKAGE_KERNEL_SCRIPT,
          "--binary",
          kernelBin,
          "--target",
          HOST_TARGET,
          "--out-dir",
          mismatchPkgDir,
          "--version",
          "9.9.9",
        ],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(pack999.status, 0, pack999.stderr);

      const isolatedDir = path.join(tmp, "isolated");
      fs.mkdirSync(isolatedDir, { recursive: true });
      assertNoLakeInAncestors(isolatedDir);

      const { cliEntry, binLink, sampleFile } = setupIsolatedWorkspace(isolatedDir, mismatchPkgDir);
      const env = cleanKernelEnv();

      const directMismatch = spawnSync(
        process.execPath,
        [cliEntry, "check", sampleFile, "--check-outer-imports"],
        { cwd: isolatedDir, env, encoding: "utf8" },
      );
      assert.equal(directMismatch.status, 1);
      assert.match(
        directMismatch.stderr,
        new RegExp(`Version mismatch between @sound-ts/cli \\(.*\\) and ${HOST_KERNEL_PKG} \\(9\\.9\\.9\\)`),
      );

      const binCmd = process.platform === "win32" ? process.execPath : binLink;
      const binArgs =
        process.platform === "win32" ? [binLink, "check", sampleFile] : ["check", sampleFile];
      const symlinkMismatch = spawnSync(binCmd, binArgs, {
        cwd: isolatedDir,
        env,
        encoding: "utf8",
      });
      assert.equal(symlinkMismatch.status, 1);
      assert.match(symlinkMismatch.stderr, /Version mismatch between @sound-ts\/cli/);
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("rejects invalid --target bogus-cpu and handles cross-target metadata cleanly", () => {
    const tmp = makeTempDir("soundts-kernel-pkg-errors-");
    try {
      const kernelBin = resolveBuiltKernelBin();

      // 1. Invalid target exits non-zero with a clear diagnostic listing supported targets
      const bogusRun = spawnSync(
        process.execPath,
        [
          PACKAGE_KERNEL_SCRIPT,
          "--binary",
          kernelBin,
          "--target",
          "bogus-cpu",
          "--out-dir",
          path.join(tmp, "bogus"),
        ],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.notEqual(bogusRun.status, 0, "Expected --target bogus-cpu to exit non-zero");
      assert.match(bogusRun.stderr, /Unsupported --target 'bogus-cpu'/);
      assert.match(bogusRun.stderr, /linux-x64/);
      assert.match(bogusRun.stderr, /win32-x64/);

      // 2. Nonexistent binary exits non-zero with a clear diagnostic
      const missingBinRun = spawnSync(
        process.execPath,
        [
          PACKAGE_KERNEL_SCRIPT,
          "--binary",
          path.join(tmp, "does-not-exist"),
          "--target",
          HOST_TARGET,
          "--out-dir",
          path.join(tmp, "missing"),
        ],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.notEqual(missingBinRun.status, 0);
      assert.match(missingBinRun.stderr, /Kernel binary not found/);

      // 3. Cross-target packaging derives win32 .exe metadata and skips host execution cleanly
      const foreignTarget = process.platform === "win32" ? "linux-x64" : "win32-x64";
      const expectedForeignBin =
        foreignTarget === "win32-x64" ? "sound-ts-kernel.exe" : "sound-ts-kernel";
      const expectedForeignOs = foreignTarget === "win32-x64" ? "win32" : "linux";
      const crossDir = path.join(tmp, "cross");

      const crossRun = spawnSync(
        process.execPath,
        [
          PACKAGE_KERNEL_SCRIPT,
          "--binary",
          kernelBin,
          "--target",
          foreignTarget,
          "--out-dir",
          crossDir,
          "--verify",
        ],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(crossRun.status, 0, crossRun.stderr);
      assert.match(crossRun.stdout, /verify skipped/);

      const crossPkg = JSON.parse(
        fs.readFileSync(path.join(crossDir, "package.json"), "utf8"),
      ) as KernelPkgJson;
      assert.equal(crossPkg.name, `@sound-ts/kernel-${foreignTarget}`);
      assert.deepEqual(crossPkg.os, [expectedForeignOs]);
      assert.deepEqual(crossPkg.cpu, ["x64"]);
      assert.equal(crossPkg.bin["sound-ts-kernel"], `bin/${expectedForeignBin}`);
      assert.equal(crossPkg.exports[`./bin/${expectedForeignBin}`], `./bin/${expectedForeignBin}`);
      assert.equal(fs.existsSync(path.join(crossDir, "bin", expectedForeignBin)), true);
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("verifies npm provenance metadata on JS packages and injects exact-version kernel optionalDependencies", () => {
    const cliVersion = readCliVersion();
    const rtPkg = JSON.parse(
      fs.readFileSync(path.join(RUNTIME_PKG_DIR, "package.json"), "utf8"),
    ) as {
      readonly version: string;
      readonly license?: string;
      readonly repository?: { readonly type?: string; readonly url?: string; readonly directory?: string };
      readonly publishConfig?: { readonly access?: string };
    };
    const cliPkg = JSON.parse(
      fs.readFileSync(path.join(CLI_PKG_DIR, "package.json"), "utf8"),
    ) as {
      readonly version: string;
      readonly license?: string;
      readonly repository?: { readonly type?: string; readonly url?: string; readonly directory?: string };
      readonly publishConfig?: { readonly access?: string };
      readonly optionalDependencies?: Record<string, string>;
    };

    assert.equal(rtPkg.version, cliVersion);
    assert.equal(rtPkg.license, "MIT");
    assert.equal(rtPkg.repository?.type, "git");
    assert.equal(rtPkg.repository?.url, "https://github.com/langify-org/sound-ts.git");
    assert.equal(rtPkg.repository?.directory, "packages/sound-ts");
    assert.equal(rtPkg.publishConfig?.access, "public");

    assert.equal(cliPkg.license, "MIT");
    assert.equal(cliPkg.repository?.type, "git");
    assert.equal(cliPkg.repository?.url, "https://github.com/langify-org/sound-ts.git");
    assert.equal(cliPkg.repository?.directory, "packages/cli");
    assert.equal(cliPkg.publishConfig?.access, "public");
    // Local dev manifest stays free of unpublished external kernel optionalDependencies
    assert.equal(cliPkg.optionalDependencies, undefined);

    const tmp = makeTempDir("sound-ts-cli-optdeps-");
    try {
      const tmpCliPkgPath = path.join(tmp, "package.json");
      fs.copyFileSync(path.join(CLI_PKG_DIR, "package.json"), tmpCliPkgPath);

      const injectRun = spawnSync(
        process.execPath,
        [PACKAGE_KERNEL_SCRIPT, "--inject-cli-optional-deps", tmpCliPkgPath],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(injectRun.status, 0, injectRun.stderr);
      assert.match(injectRun.stdout, /Injected 4 optionalDependencies/);

      const injected = JSON.parse(fs.readFileSync(tmpCliPkgPath, "utf8")) as {
        readonly optionalDependencies?: Record<string, string>;
      };
      assert.deepEqual(injected.optionalDependencies, {
        "@sound-ts/kernel-linux-x64": cliVersion,
        "@sound-ts/kernel-linux-arm64": cliVersion,
        "@sound-ts/kernel-darwin-arm64": cliVersion,
        "@sound-ts/kernel-win32-x64": cliVersion,
      });

      // Missing repository metadata must fail fast before provenance publish
      const brokenPkgPath = path.join(tmp, "broken-package.json");
      fs.writeFileSync(
        brokenPkgPath,
        JSON.stringify({ name: "@sound-ts/cli", version: cliVersion, license: "MIT" }),
        "utf8",
      );
      const failRun = spawnSync(
        process.execPath,
        [PACKAGE_KERNEL_SCRIPT, "--inject-cli-optional-deps", brokenPkgPath],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.notEqual(failRun.status, 0);
      assert.match(failRun.stderr, /Missing 'repository\.url'/);
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });
});
