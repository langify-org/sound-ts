// Shared test utilities for SoundTS integration, differential, packaging, and fuzz test suites.
// Ensures all temporary test workspaces live in `os.tmpdir()` (zero repo pollution) and
// centralizes path constants, diagnostic assertions, directory copy, and scripted Eff dispatch.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { isDeepStrictEqual } from "node:util";
import { checkSources, type ScriptedEffHandler, type ScriptedEffResponse } from "@sound-ts/cli";

export const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
export const REPO_ROOT = path.resolve(TESTS_DIR, "..");
export const RUNTIME_PKG_DIR = path.resolve(REPO_ROOT, "packages/sound-ts");
export const CLI_PKG_DIR = path.resolve(REPO_ROOT, "packages/cli");
export const CLI_SRC_DIR = path.join(CLI_PKG_DIR, "src");
export const CLI_SRC_ENTRY = path.join(CLI_SRC_DIR, "cli.ts");
export const CLI_DIST_ENTRY = path.join(CLI_PKG_DIR, "dist/cli.js");
export const SOUND_TS_REALPATH = fs.realpathSync(RUNTIME_PKG_DIR);

export function makeTempDir(prefix: string): string {
  return fs.mkdtempSync(path.join(os.tmpdir(), prefix));
}

export function withTempProject(
  prefix: string,
  files: Readonly<Record<string, string>>,
  fn: (dir: string) => void,
): void {
  const dir = makeTempDir(prefix);
  try {
    for (const [rel, content] of Object.entries(files)) {
      const full = path.join(dir, rel);
      fs.mkdirSync(path.dirname(full), { recursive: true });
      fs.writeFileSync(full, content, "utf8");
    }
    fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

export function runCliSubprocess(args: readonly string[]): {
  readonly status: number | null;
  readonly stdout: string;
  readonly stderr: string;
} {
  const res = spawnSync(process.execPath, [CLI_DIST_ENTRY, ...args], {
    encoding: "utf8",
    maxBuffer: 16 * 1024 * 1024,
  });
  return { status: res.status, stdout: res.stdout, stderr: res.stderr };
}

/** Create an isolated temp directory in `os.tmpdir()` configured as an ESM package
 *  with `node_modules/sound-ts` symlinked to the local runtime package for direct V8 import. */
export function makeV8SoundTempDir(prefix: string): string {
  const dir = makeTempDir(prefix);
  fs.writeFileSync(path.join(dir, "package.json"), JSON.stringify({ type: "module" }), "utf8");
  const nmDir = path.join(dir, "node_modules");
  fs.mkdirSync(nmDir, { recursive: true });
  fs.symlinkSync(SOUND_TS_REALPATH, path.join(nmDir, "sound-ts"), "dir");
  return dir;
}

export function copyDirRecursive(src: string, dst: string): void {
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

export function assertRejectedCode(
  files: Readonly<Record<string, string>>,
  expectedCode: string,
): void {
  const res = checkSources(files);
  assert.equal(res.ok, false, `expected rejection ${expectedCode}, got ok: ${JSON.stringify(res)}`);
  assert.ok(
    (res.diagnostics ?? []).some((d) => d.code === expectedCode),
    `expected diagnostic code ${expectedCode}, got: ${JSON.stringify(res.diagnostics)}`,
  );
}

export function dispatchScripted(handler: ScriptedEffHandler, arg: unknown): unknown {
  let chosen: ScriptedEffResponse;
  if ("cases" in handler) {
    const hit = handler.cases.find((c) => isDeepStrictEqual(c.arg, arg));
    if (hit !== undefined) {
      chosen = hit.response;
    } else if (handler.default !== undefined) {
      chosen = handler.default;
    } else {
      throw new Error("No scripted handler matched argument");
    }
  } else {
    chosen = handler;
  }
  if (chosen.kind === "err") {
    throw new Error(chosen.reason);
  }
  return chosen.value;
}
