#!/usr/bin/env node
// Zero-dependency ESM packager for `@sound-ts/kernel-<os>-<arch>` npm packages.
// Single source of truth for platform kernel package layout and metadata matching
// `packages/cli/src/cli.ts` (`findKernelBin()`).

import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

const SCRIPT_DIR = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(SCRIPT_DIR, "..");
const CLI_PKG_JSON_PATH = path.join(REPO_ROOT, "packages", "cli", "package.json");
const LICENSE_PATH = path.join(REPO_ROOT, "LICENSE");

export const EXPECTED_SCHEMA_VERSION = 1;

/** Targets built and published on native GitHub Actions runners by `.github/workflows/release-kernels.yml`. */
export const RELEASE_TARGETS = Object.freeze([
  "linux-x64",
  "linux-arm64",
  "darwin-arm64",
  "win32-x64",
]);

const ALL_TARGET_NAMES = ["linux-x64", "linux-arm64", "darwin-arm64", "darwin-x64", "win32-x64"];

export const SUPPORTED_TARGETS = Object.freeze(
  Object.fromEntries(
    ALL_TARGET_NAMES.map((target) => {
      const [os, cpu] = target.split("-");
      return [
        target,
        Object.freeze({
          target,
          pkgName: `@sound-ts/kernel-${target}`,
          os,
          cpu,
          binName: os === "win32" ? "sound-ts-kernel.exe" : "sound-ts-kernel",
        }),
      ];
    }),
  ),
);

const SEMVER_RE = /^\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?(?:\+[0-9A-Za-z.-]+)?$/;

const USAGE = [
  "Usage:",
  "  node scripts/package-kernel.mjs \\",
  "    --binary <path-to-sound-ts-kernel> \\",
  `    --target <${Object.keys(SUPPORTED_TARGETS).join("|")}> \\`,
  "    --out-dir <dir> \\",
  "    [--version <semver>] \\",
  "    [--verify]",
  "",
  "  node scripts/package-kernel.mjs \\",
  "    --inject-cli-optional-deps <path-to-cli-package.json> \\",
  "    [--version <semver>] \\",
  `    [--targets <csv of targets, default: ${RELEASE_TARGETS.join(",")}>]`,
].join("\n");

export function readDefaultCliVersion() {
  const raw = fs.readFileSync(CLI_PKG_JSON_PATH, "utf8");
  const parsed = JSON.parse(raw);
  if (typeof parsed.version !== "string" || !SEMVER_RE.test(parsed.version)) {
    throw new Error(`Invalid or missing version in ${CLI_PKG_JSON_PATH}`);
  }
  return parsed.version;
}

export function resolveTargetSpec(target) {
  if (!Object.hasOwn(SUPPORTED_TARGETS, target)) {
    const valid = Object.keys(SUPPORTED_TARGETS).join(", ");
    throw new Error(`Unsupported --target '${target}'. Expected one of: ${valid}.`);
  }
  return SUPPORTED_TARGETS[target];
}

export function buildKernelPackageJson(spec, version) {
  return {
    name: spec.pkgName,
    version,
    description: `Prebuilt Lean 4 sound-ts-kernel native binary for ${spec.target}`,
    license: "MIT",
    repository: {
      type: "git",
      url: "https://github.com/langify-org/sound-ts.git",
    },
    homepage: "https://github.com/langify-org/sound-ts#readme",
    bugs: {
      url: "https://github.com/langify-org/sound-ts/issues",
    },
    keywords: ["sound-ts", "typescript", "verification", "lean4", "kernel"],
    os: [spec.os],
    cpu: [spec.cpu],
    preferUnplugged: true,
    bin: {
      "sound-ts-kernel": `bin/${spec.binName}`,
    },
    files: [`bin/${spec.binName}`, "README.md", "LICENSE"],
    exports: {
      "./package.json": "./package.json",
      [`./bin/${spec.binName}`]: `./bin/${spec.binName}`,
    },
    publishConfig: {
      access: "public",
    },
  };
}

export function buildKernelReadme(spec, version) {
  return `# ${spec.pkgName}

Prebuilt Lean 4 \`sound-ts-kernel\` native binary for **${spec.target}** (v${version}).

This package is installed automatically as an optional platform dependency of [\`@sound-ts/cli\`](https://github.com/langify-org/sound-ts) and resolved by \`findKernelBin()\` at \`bin/${spec.binName}\`.

You normally do not need to install or invoke this package directly. Install \`sound-ts\` and \`@sound-ts/cli\` instead:

\`\`\`bash
pnpm add sound-ts
pnpm add -D @sound-ts/cli
\`\`\`

See [langify-org/sound-ts](https://github.com/langify-org/sound-ts) for documentation and [TRUST.md](https://github.com/langify-org/sound-ts/blob/main/TRUST.md) for the SoundTS Trust Model and TCB.

## License

MIT
`;
}

export function verifyKernelBinary(binPath, expectedVersion) {
  const res = spawnSync(binPath, [], {
    input: JSON.stringify({ kind: "version" }),
    encoding: "utf8",
    timeout: 30_000,
    maxBuffer: 4 * 1024 * 1024,
  });
  if (res.error) {
    throw new Error(`Failed to execute kernel binary '${binPath}': ${res.error.message}`);
  }
  if (res.status !== 0) {
    throw new Error(
      `Kernel binary '${binPath}' exited with status ${res.status}: ${(res.stderr || "").trim()}`,
    );
  }
  const stdout = (res.stdout || "").trim();
  let parsed;
  try {
    parsed = JSON.parse(stdout);
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    throw new Error(`Kernel binary returned invalid JSON '${stdout}': ${msg}`);
  }
  if (parsed === null || typeof parsed !== "object") {
    throw new Error(`Kernel binary returned non-object payload: '${stdout}'`);
  }
  if (parsed.version !== expectedVersion) {
    throw new Error(
      `Kernel binary version mismatch: binary reported '${String(parsed.version)}', expected '${expectedVersion}'.`,
    );
  }
  if (parsed.schemaVersion !== EXPECTED_SCHEMA_VERSION) {
    throw new Error(
      `Kernel binary schemaVersion mismatch: binary reported '${String(parsed.schemaVersion)}', expected ${EXPECTED_SCHEMA_VERSION}.`,
    );
  }
  return {
    version: parsed.version,
    schemaVersion: parsed.schemaVersion,
  };
}

export function packageKernel({ binary, target, outDir, version, verify = false }) {
  const spec = resolveTargetSpec(target);

  const resolvedVersion = version ?? readDefaultCliVersion();
  if (!SEMVER_RE.test(resolvedVersion)) {
    throw new Error(`Invalid --version '${resolvedVersion}'. Expected valid semver (e.g. 0.1.0).`);
  }

  const srcBin = path.resolve(binary);
  if (!fs.existsSync(srcBin)) {
    throw new Error(`Kernel binary not found at '${srcBin}'.`);
  }
  const srcStat = fs.statSync(srcBin);
  if (!srcStat.isFile() || srcStat.size === 0) {
    throw new Error(`Kernel binary '${srcBin}' must be a non-empty regular file.`);
  }
  if (!fs.existsSync(LICENSE_PATH)) {
    throw new Error(`Repository LICENSE file not found at '${LICENSE_PATH}'.`);
  }

  const resolvedOutDir = path.resolve(outDir);
  const destBinDir = path.join(resolvedOutDir, "bin");
  const destBin = path.join(destBinDir, spec.binName);

  fs.mkdirSync(destBinDir, { recursive: true });
  if (srcBin !== destBin) {
    fs.copyFileSync(srcBin, destBin);
  }
  if (process.platform !== "win32") {
    fs.chmodSync(destBin, 0o755);
  }

  const pkgJson = buildKernelPackageJson(spec, resolvedVersion);
  fs.writeFileSync(
    path.join(resolvedOutDir, "package.json"),
    `${JSON.stringify(pkgJson, null, 2)}\n`,
    "utf8",
  );
  fs.writeFileSync(
    path.join(resolvedOutDir, "README.md"),
    buildKernelReadme(spec, resolvedVersion),
    "utf8",
  );
  fs.copyFileSync(LICENSE_PATH, path.join(resolvedOutDir, "LICENSE"));

  const hostTarget = `${process.platform}-${process.arch}`;
  let verified = null;
  let verifySkippedReason = null;
  if (verify) {
    if (hostTarget === spec.target) {
      verified = verifyKernelBinary(destBin, resolvedVersion);
    } else {
      verifySkippedReason = `host ${hostTarget} does not match target ${spec.target}`;
    }
  }

  return {
    pkgName: spec.pkgName,
    version: resolvedVersion,
    target: spec.target,
    outDir: resolvedOutDir,
    binaryPath: destBin,
    verified,
    verifySkippedReason,
  };
}

export function buildCliOptionalDependencies(version, targets = RELEASE_TARGETS) {
  if (!SEMVER_RE.test(version)) {
    throw new Error(`Invalid version '${version}'. Expected valid semver (e.g. 0.1.0).`);
  }
  const optionalDeps = {};
  for (const target of targets) {
    const spec = resolveTargetSpec(target);
    optionalDeps[spec.pkgName] = version;
  }
  return optionalDeps;
}

function assertPublishMetadata(pkg, pkgPath) {
  if (typeof pkg.license !== "string" || pkg.license.length === 0) {
    throw new Error(`Missing 'license' field in '${pkgPath}' (required for OSS npm release).`);
  }
  const repoUrl =
    typeof pkg.repository === "string"
      ? pkg.repository
      : pkg.repository && typeof pkg.repository.url === "string"
        ? pkg.repository.url
        : "";
  if (!repoUrl) {
    throw new Error(
      `Missing 'repository.url' field in '${pkgPath}' (required for npm OIDC --provenance).`,
    );
  }
}

export function injectCliOptionalDeps({
  cliPkgJsonPath,
  version,
  targets = RELEASE_TARGETS,
  runtimePkgJsonPath,
}) {
  const resolvedPath = path.resolve(cliPkgJsonPath);
  const pkg = JSON.parse(fs.readFileSync(resolvedPath, "utf8"));
  const resolvedVersion = version ?? pkg.version;
  if (typeof resolvedVersion !== "string" || !SEMVER_RE.test(resolvedVersion)) {
    throw new Error(`Invalid or missing version in '${resolvedPath}'.`);
  }
  assertPublishMetadata(pkg, resolvedPath);
  if (runtimePkgJsonPath !== undefined) {
    const resolvedRtPath = path.resolve(runtimePkgJsonPath);
    const rtPkg = JSON.parse(fs.readFileSync(resolvedRtPath, "utf8"));
    assertPublishMetadata(rtPkg, resolvedRtPath);
    if (rtPkg.version !== resolvedVersion) {
      throw new Error(
        `Version mismatch between sound-ts (${String(rtPkg.version)}) and @sound-ts/cli (${resolvedVersion}).`,
      );
    }
  }
  const optionalDependencies = buildCliOptionalDependencies(resolvedVersion, targets);
  const updated = {
    ...pkg,
    optionalDependencies,
  };
  fs.writeFileSync(resolvedPath, `${JSON.stringify(updated, null, 2)}\n`, "utf8");
  return {
    cliPkgJsonPath: resolvedPath,
    version: resolvedVersion,
    optionalDependencies,
  };
}

function main(argv) {
  let parsed;
  try {
    parsed = parseArgs({
      args: [...argv],
      options: {
        binary: { type: "string" },
        target: { type: "string" },
        "out-dir": { type: "string" },
        version: { type: "string" },
        verify: { type: "boolean", default: false },
        "inject-cli-optional-deps": { type: "string" },
        "verify-runtime-pkg": { type: "string" },
        targets: { type: "string" },
        help: { type: "boolean", short: "h", default: false },
      },
      allowPositionals: false,
      strict: true,
    });
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    console.error(`Error: ${msg}\n\n${USAGE}`);
    return 2;
  }

  const { values } = parsed;
  if (values.help) {
    console.log(USAGE);
    return 0;
  }

  if (values["inject-cli-optional-deps"]) {
    try {
      const targetList = values.targets
        ? values.targets
            .split(",")
            .map((t) => t.trim())
            .filter(Boolean)
        : RELEASE_TARGETS;
      if (targetList.length === 0) {
        throw new Error("--targets must specify at least one target.");
      }
      const res = injectCliOptionalDeps({
        cliPkgJsonPath: values["inject-cli-optional-deps"],
        version: values.version,
        targets: targetList,
        runtimePkgJsonPath: values["verify-runtime-pkg"],
      });
      console.log(
        `Injected ${Object.keys(res.optionalDependencies).length} optionalDependencies (@${res.version}) into ${res.cliPkgJsonPath}`,
      );
      return 0;
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      console.error(`Error: ${msg}`);
      return 1;
    }
  }

  const missing = [];
  if (!values.binary) missing.push("--binary");
  if (!values.target) missing.push("--target");
  if (!values["out-dir"]) missing.push("--out-dir");
  if (missing.length > 0) {
    console.error(`Error: Missing required option(s): ${missing.join(", ")}.\n\n${USAGE}`);
    return 2;
  }

  try {
    const result = packageKernel({
      binary: values.binary,
      target: values.target,
      outDir: values["out-dir"],
      version: values.version,
      verify: values.verify,
    });
    const verifyNote = result.verified
      ? ` [verified: version=${result.verified.version}, schemaVersion=${result.verified.schemaVersion}]`
      : result.verifySkippedReason
        ? ` [verify skipped: ${result.verifySkippedReason}]`
        : "";
    console.log(
      `Packaged ${result.pkgName}@${result.version} (${result.target}) -> ${result.outDir}${verifyNote}`,
    );
    return 0;
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    console.error(`Error: ${msg}`);
    return 1;
  }
}

function canonicalPath(p) {
  try {
    return fs.realpathSync(p);
  } catch {
    return path.resolve(p);
  }
}

const isEntrypoint =
  process.argv[1] !== undefined &&
  canonicalPath(process.argv[1]) === canonicalPath(fileURLToPath(import.meta.url));

if (isEntrypoint) {
  process.exitCode = main(process.argv.slice(2));
}
