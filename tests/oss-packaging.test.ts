import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { createRequire } from "node:module";
import * as path from "node:path";
import { describe, it } from "node:test";
import { Secret, Shape, boundary } from "sound-ts";
import {
  checkSources,
  collectSoundFiles,
  findKernelBin,
  runKernelVersion,
} from "@sound-ts/cli";
import {
  CLI_DIST_ENTRY,
  CLI_PKG_DIR,
  CLI_SRC_ENTRY,
  REPO_ROOT,
  RUNTIME_PKG_DIR,
  copyDirRecursive,
  makeTempDir,
} from "./helpers.ts";

describe("Wave 1: OSS Packaging, .sound.js Alias, CLI Hardening, Redacted Diagnostics, safeParse & Obligation Spans", () => {
  it("1. Real non-symlinked node_modules/ install: single ESM dist supports ESM import + native CJS require sharing the exact WeakMap vaults + .bin symlink + platform kernel resolution", () => {
    const tmp = makeTempDir("soundts-oss-nm-");
    try {
      const nm = path.join(tmp, "node_modules");
      const soundTsDst = path.join(nm, "sound-ts");
      const cliDst = path.join(nm, "@sound-ts", "cli");
      const binDir = path.join(nm, ".bin");

      // Copy compiled single ESM packages (ZERO symlinks for package dirs)
      fs.mkdirSync(soundTsDst, { recursive: true });
      fs.copyFileSync(path.join(RUNTIME_PKG_DIR, "package.json"), path.join(soundTsDst, "package.json"));
      copyDirRecursive(path.join(RUNTIME_PKG_DIR, "dist"), path.join(soundTsDst, "dist"));

      fs.mkdirSync(cliDst, { recursive: true });
      fs.copyFileSync(path.join(CLI_PKG_DIR, "package.json"), path.join(cliDst, "package.json"));
      copyDirRecursive(path.join(CLI_PKG_DIR, "dist"), path.join(cliDst, "dist"));
      fs.chmodSync(path.join(cliDst, "dist/cli.js"), 0o755);

      // Copy typescript runtime so @sound-ts/cli resolves 'typescript' inside isolated node_modules/
      const req = createRequire(import.meta.url);
      const tsPkgJson = req.resolve("typescript/package.json");
      const tsSrcDir = path.dirname(tsPkgJson);
      const tsDstDir = path.join(nm, "typescript");
      fs.mkdirSync(path.join(tsDstDir, "lib"), { recursive: true });
      fs.copyFileSync(tsPkgJson, path.join(tsDstDir, "package.json"));
      fs.copyFileSync(
        path.join(tsSrcDir, "lib/typescript.js"),
        path.join(tsDstDir, "lib/typescript.js"),
      );

      // Install real platform kernel package @sound-ts/kernel-${platform}-${arch}
      const cliPkg = JSON.parse(
        fs.readFileSync(path.join(CLI_PKG_DIR, "package.json"), "utf8"),
      ) as { readonly version: string };
      const kernelPkgName = `@sound-ts/kernel-${process.platform}-${process.arch}`;
      const binName = process.platform === "win32" ? "sound-ts-kernel.exe" : "sound-ts-kernel";
      const kernelPkgDir = path.join(nm, kernelPkgName);
      fs.mkdirSync(path.join(kernelPkgDir, "bin"), { recursive: true });
      fs.copyFileSync(findKernelBin(), path.join(kernelPkgDir, "bin", binName));
      fs.chmodSync(path.join(kernelPkgDir, "bin", binName), 0o755);
      fs.writeFileSync(
        path.join(kernelPkgDir, "package.json"),
        JSON.stringify(
          {
            name: kernelPkgName,
            version: cliPkg.version,
            os: [process.platform],
            cpu: [process.arch],
            files: [`bin/${binName}`],
            exports: {
              "./package.json": "./package.json",
              [`./bin/${binName}`]: `./bin/${binName}`,
            },
          },
          null,
          2,
        ),
        "utf8",
      );

      // Create node_modules/.bin/sound-ts symlink (exact npm/pnpm bin layout)
      fs.mkdirSync(binDir, { recursive: true });
      const binLink = path.join(binDir, "sound-ts");
      fs.symlinkSync("../@sound-ts/cli/dist/cli.js", binLink);

      // 1a. Verify ESM import("sound-ts") + CJS require("sound-ts") share the exact same WeakMap vaults
      const dualScript = path.join(tmp, "verify-cjs-esm.mjs");
      fs.writeFileSync(
        dualScript,
        `
import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { Eff as EsmEff, Shape as EsmShape, boundary as esmBoundary } from "sound-ts";

const require = createRequire(import.meta.url);
const cjs = require("sound-ts");

// Single module instance across ESM & CJS (NO dual CJS/ESM build!)
assert.equal(cjs.Shape, EsmShape);
assert.equal(cjs.boundary, esmBoundary);
assert.equal(cjs.Eff, EsmEff);

// Global sentinel is a boolean flag ONLY (ZERO WeakMap vaults on globalThis!)
const flagSym = Symbol.for("sound-ts.runtime.loaded.v1");
assert.equal(globalThis[flagSym], true);
for (const sym of Object.getOwnPropertySymbols(globalThis)) {
  assert.equal(globalThis[sym] instanceof WeakMap, false);
}

// Create Shape + Secret + Capability in CJS, consume in ESM boundary / safeParse / Eff.run
const CjsApiKey = cjs.Secret("ApiKey", cjs.Shape.str);
const CjsPos = cjs.Shape.refined(cjs.Shape.big, (n) => n > 0n);
const CjsReqShape = cjs.Shape.record({
  qty: CjsPos,
  token: cjs.Shape.secret(CjsApiKey),
});

const esmFn = esmBoundary([CjsReqShape], (req) => ({ ok: true, qty: req.qty + 1n }));
const out = esmFn({ qty: 5n, token: CjsApiKey.conceal("sk_live_cross_realm") });
assert.deepEqual(out, { ok: true, qty: 6n });
assert.equal(Object.isFrozen(out), true);

assert.throws(
  () => esmFn({ qty: 0n, token: CjsApiKey.conceal("sk_live_cross_realm") }),
  /arg\\[0\\]\\.qty: failed refinement predicate/,
);

const parsed = EsmShape.safeParse(CjsReqShape, { qty: 3n, token: CjsApiKey.conceal("sk_ok") });
assert.equal(parsed.ok, true);
assert.equal(Object.isFrozen(parsed.value), true);

const cjsCap = cjs.Eff.capability("ping", cjs.Shape.str, (s) => "pong:" + s);
const esmEffBoundary = esmBoundary([cjs.Shape.str, cjs.Shape.cap("ping", cjs.Shape.str)], (s, cap) => cap(s));
const effRes = await EsmEff.run(esmEffBoundary("hi", cjsCap));
assert.deepEqual(effRes, { kind: "ok", value: "pong:hi" });
console.log("CJS_ESM_VAULT_SHARED_OK");
`,
        "utf8",
      );

      const cleanEnv: NodeJS.ProcessEnv = { ...process.env };
      delete cleanEnv["SOUND_TS_KERNEL"];

      const dualRun = spawnSync(process.execPath, [dualScript], {
        cwd: tmp,
        env: cleanEnv,
        encoding: "utf8",
      });
      assert.equal(
        dualRun.status,
        0,
        `CJS+ESM verification failed:\nSTDOUT:\n${dualRun.stdout}\nSTDERR:\n${dualRun.stderr}`,
      );
      assert.match(dualRun.stdout, /CJS_ESM_VAULT_SHARED_OK/);

      // 1b. Verify node_modules/.bin/sound-ts symlink runs main(...) & resolves @sound-ts/kernel-<platform>-<arch>
      const sampleFile = path.join(tmp, "sample.sound.ts");
      fs.writeFileSync(
        sampleFile,
        `import type { Refined } from "sound-ts";
const isPos = (n: bigint): boolean => n > 0n;
const ens = (n: bigint, res: bigint): boolean => res > n;
export const inc: Refined<(n: bigint) => bigint, typeof ens, typeof isPos> = (n) => n + 1n;
`,
        "utf8",
      );

      const verRun = spawnSync(binLink, ["--version"], {
        cwd: tmp,
        env: cleanEnv,
        encoding: "utf8",
      });
      assert.equal(verRun.status, 0, verRun.stderr);
      assert.deepEqual(JSON.parse(verRun.stdout.trim()), {
        version: cliPkg.version,
        schemaVersion: 1,
      });

      const checkRun = spawnSync(binLink, ["check", sampleFile], {
        cwd: tmp,
        env: cleanEnv,
        encoding: "utf8",
      });
      assert.equal(
        checkRun.status,
        0,
        `symlinked .bin/sound-ts failed:\nSTDOUT:\n${checkRun.stdout}\nSTDERR:\n${checkRun.stderr}`,
      );
      assert.match(checkRun.stdout, /module sample \(sample\.sound\.ts\) \[grade=PROVED \[P\]\]/);

      const checkJsonRun = spawnSync(binLink, ["check", sampleFile, "--json"], {
        cwd: tmp,
        env: cleanEnv,
        encoding: "utf8",
      });
      assert.equal(checkJsonRun.status, 0, checkJsonRun.stderr);
      const parsedJson = JSON.parse(checkJsonRun.stdout) as {
        readonly ok: boolean;
        readonly schemaVersion: number;
        readonly kernelVersion: string;
      };
      assert.equal(parsedJson.ok, true);
      assert.equal(parsedJson.schemaVersion, 1);
      assert.equal(parsedJson.kernelVersion, cliPkg.version);

      // 1c. Verify platform kernel version mismatch throws explicit error
      fs.writeFileSync(
        path.join(kernelPkgDir, "package.json"),
        JSON.stringify({ name: kernelPkgName, version: "9.9.9" }, null, 2),
        "utf8",
      );
      const mismatchRun = spawnSync(binLink, ["check", sampleFile], {
        cwd: tmp,
        env: cleanEnv,
        encoding: "utf8",
      });
      assert.equal(mismatchRun.status, 1);
      assert.match(mismatchRun.stderr, /Version mismatch between @sound-ts\/cli/);
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("2. Duplicate runtime load guard throws cleanly if a second distinct copy of dist/index.js loads in the same realm", () => {
    const tmp = makeTempDir("soundts-dup-guard-");
    try {
      const copyA = path.join(tmp, "copy-a.mjs");
      const copyB = path.join(tmp, "copy-b.mjs");
      fs.copyFileSync(path.join(RUNTIME_PKG_DIR, "dist/index.js"), copyA);
      fs.copyFileSync(path.join(RUNTIME_PKG_DIR, "dist/index.js"), copyB);

      const runner = path.join(tmp, "run.mjs");
      fs.writeFileSync(
        runner,
        `
import assert from "node:assert/strict";
const modA = await import("./copy-a.mjs");
assert.ok(modA.Shape);
await assert.rejects(
  async () => import("./copy-b.mjs"),
  /SoundTS runtime loaded twice in the same JS realm/,
);
console.log("DUP_GUARD_OK");
`,
        "utf8",
      );
      const run = spawnSync(process.execPath, [runner], { cwd: tmp, encoding: "utf8" });
      assert.equal(run.status, 0, `STDERR:\n${run.stderr}`);
      assert.match(run.stdout, /DUP_GUARD_OK/);
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("3. .sound.js cross-module import alias works for values, types, Brand/Opaque/Secret/Refined and strictly rejects non-.sound.{ts,js}", () => {
    const domainSrc = `
import { Brand, Opaque, Secret, Shape, type Infer, type Refined } from "sound-ts";

export const isPos = (n: bigint): boolean => n > 0n;
export const PosShape = Shape.refined(Shape.big, isPos);
export type Pos = Refined<bigint, typeof isPos>;

export const AccountTag = Brand("AccountTag", Shape.str);
export type AccountTag = Infer<typeof AccountTag>;

export const Balance = Opaque("Balance", Shape.big);
export function isBalancePos(b: Infer<typeof Balance>): boolean {
  return Balance.unwrap(b) > 0n;
}
export type Balance = Refined<Infer<typeof Balance>, typeof isBalancePos>;

export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;

export function makeAccount(s: string): AccountTag {
  return AccountTag.wrap(s);
}

export function makeBalance(n: Pos): Balance {
  return Balance.wrap(n);
}

export function addBalance(b: Balance, delta: Pos): Balance {
  return Balance.wrap(Balance.unwrap(b) + delta);
}
`;

    const appSrc = `
import { Shape, boundary } from "sound-ts";
import { AccountTag, ApiKey, PosShape, addBalance, makeAccount, makeBalance } from "../shared/domain.sound.js";
import type { Balance, Pos } from "../shared/domain.sound.js";

export const openAndTopUp = boundary(
  [Shape.str, PosShape, Shape.secret(ApiKey)],
  (name: string, initial: Pos, _key: ApiKey): { readonly acct: AccountTag; readonly bal: Balance } => {
    const acct = makeAccount(name);
    const b0 = makeBalance(initial);
    const b1 = addBalance(b0, initial);
    return { acct, bal: b1 };
  },
);
`;

    const okRes = checkSources({
      "shared/domain.sound.ts": domainSrc,
      "app/service.sound.ts": appSrc,
    });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    const appMod = okRes.modules.find((m) => m.modName === "app/service");
    assert.ok(appMod);
    assert.deepEqual(appMod.deps, ["shared/domain"]);
    assert.equal(appMod.grade, "PROVED");
    assert.equal(appMod.stratum, "[P]");
    assert.deepEqual(appMod.wrapGates, []);
    assert.deepEqual(appMod.secrets, ["ApiKey"]);

    // 2-bit provenance MUST still hold when importing Brand/Opaque via .sound.js
    const forgedBrand = checkSources({
      "shared/domain.sound.ts": domainSrc,
      "app/bad.sound.ts": `
import { AccountTag } from "../shared/domain.sound.js";
export function forge(s: string): AccountTag {
  return AccountTag.wrap(s);
}
`,
    });
    assert.equal(forgedBrand.ok, false);
    assert.ok(forgedBrand.diagnostics?.some((d) => d.code === "E_UNAUTHORIZED_WRAP"));

    const illegalUnwrap = checkSources({
      "shared/domain.sound.ts": domainSrc,
      "app/bad.sound.ts": `
import { Balance } from "../shared/domain.sound.js";
export function peek(b: Balance): bigint {
  return Balance.unwrap(b);
}
`,
    });
    assert.equal(illegalUnwrap.ok, false);
    assert.ok(illegalUnwrap.diagnostics?.some((d) => d.code === "E_UNAUTHORIZED_UNWRAP"));

    // Strictly reject non-.sound.{ts,js} specifiers
    for (const badSpec of [
      "./util.js",
      "./util.sound",
      "./util.sound.mjs",
      "./util.sound.cjs",
      "util.sound.js",
      "./util.sound.js/",
      "node:fs",
    ]) {
      const bad = checkSources({
        "a.sound.ts": `
import { x } from "${badSpec}";
export const y: string = x;
`,
      });
      assert.equal(bad.ok, false, `expected '${badSpec}' to be rejected`);
      assert.ok(
        bad.diagnostics?.some((d) => d.code === "E_EXTERNAL_IMPORT"),
        `expected E_EXTERNAL_IMPORT for '${badSpec}', got ${JSON.stringify(bad)}`,
      );
    }
  });

  it("4. Piped --json > 64KB drains completely (process.exitCode), reports schemaVersion: 1, and compact default shrinks dramatically vs --dump-ir", () => {
    // Verify dynamic 3-way version lockstep: sound-ts === @sound-ts/cli === sound-ts-kernel
    const runtimePkg = JSON.parse(
      fs.readFileSync(path.join(RUNTIME_PKG_DIR, "package.json"), "utf8"),
    ) as { readonly version: string };
    const cliPkg = JSON.parse(
      fs.readFileSync(path.join(CLI_PKG_DIR, "package.json"), "utf8"),
    ) as { readonly version: string };
    assert.equal(runtimePkg.version, cliPkg.version, "sound-ts and @sound-ts/cli versions must match");
    const expectedVersion = cliPkg.version;

    // Verify kernel version RPC and CLI --version
    const kv = runKernelVersion();
    assert.deepEqual(kv, { version: expectedVersion, schemaVersion: 1 });

    const verCli = spawnSync(process.execPath, [CLI_DIST_ENTRY, "--version"], {
      cwd: REPO_ROOT,
      encoding: "utf8",
    });
    assert.equal(verCli.status, 0, verCli.stderr);
    assert.deepEqual(JSON.parse(verCli.stdout.trim()), {
      version: expectedVersion,
      schemaVersion: 1,
    });

    // Verify collectSoundFiles skips dist/, node_modules/, .git/, and dot-dirs consistently with outer-imports
    const walkTmp = makeTempDir("soundts-walk-skip-");
    try {
      fs.mkdirSync(path.join(walkTmp, "src"), { recursive: true });
      fs.mkdirSync(path.join(walkTmp, "dist"), { recursive: true });
      fs.mkdirSync(path.join(walkTmp, "node_modules/pkg"), { recursive: true });
      fs.mkdirSync(path.join(walkTmp, ".hidden"), { recursive: true });
      const liveFile = path.join(walkTmp, "src/ok.sound.ts");
      fs.writeFileSync(liveFile, "export const x: bigint = 1n;\n", "utf8");
      fs.writeFileSync(path.join(walkTmp, "dist/stale.sound.ts"), "export const y: bigint = 2n;\n", "utf8");
      fs.writeFileSync(path.join(walkTmp, "node_modules/pkg/dep.sound.ts"), "export const z: bigint = 3n;\n", "utf8");
      fs.writeFileSync(path.join(walkTmp, ".hidden/h.sound.ts"), "export const h: bigint = 4n;\n", "utf8");
      assert.deepEqual(collectSoundFiles([walkTmp]), [liveFile]);
    } finally {
      fs.rmSync(walkTmp, { recursive: true, force: true });
    }

    // Generate a multi-module project whose --json --dump-ir output is > 64KB
    const tmp = makeTempDir("soundts-pipe-64k-");
    try {
      for (let m = 0; m < 14; m++) {
        const lines: string[] = ['import type { Refined } from "sound-ts";'];
        for (let k = 0; k < 4; k++) {
          const id = `m${m}_f${k}`;
          lines.push(
            `const ${id}Req = (a: bigint, b: bigint, c: bigint): boolean => a >= 0n && b >= 0n && c >= 0n && a <= b && b <= c;`,
            `const ${id}Ens = (a: bigint, b: bigint, c: bigint, res: bigint): boolean => res >= a && res >= b && res <= c + b + a;`,
            `export const ${id}: Refined<(a: bigint, b: bigint, c: bigint) => bigint, typeof ${id}Ens, typeof ${id}Req> = (a, b, c) => {`,
            `  if (a === b) { return c; }`,
            `  if (b === c) { return b + a; }`,
            `  return c + a;`,
            `};`,
          );
        }
        fs.writeFileSync(path.join(tmp, `mod_${String(m).padStart(2, "0")}.sound.ts`), lines.join("\n") + "\n", "utf8");
      }

      // Run BOTH dist/cli.js and src/cli.ts with piped stdout > 64KB
      for (const entry of [CLI_DIST_ENTRY, CLI_SRC_ENTRY]) {
        const fullJsonRun = spawnSync(
          process.execPath,
          [entry, "check", tmp, "--json", "--dump-ir"],
          {
            cwd: REPO_ROOT,
            encoding: "utf8",
            maxBuffer: 16 * 1024 * 1024,
          },
        );
        assert.equal(fullJsonRun.status, 0, `${entry}: ${fullJsonRun.stderr}`);
        const byteLen = Buffer.byteLength(fullJsonRun.stdout, "utf8");
        assert.ok(byteLen > 65536, `expected piped JSON > 64KB, got ${byteLen} bytes`);
        const fullParsed = JSON.parse(fullJsonRun.stdout) as {
          readonly schemaVersion: number;
          readonly kernelVersion: string;
          readonly ok: boolean;
          readonly manifest: string;
          readonly modules: readonly {
            readonly contracts: readonly {
              readonly fnName: string;
              readonly hasReq: boolean;
              readonly hasEns: boolean;
              readonly reqExpr?: string;
              readonly ensExpr?: string;
            }[];
          }[];
        };
        assert.equal(fullParsed.ok, true);
        assert.equal(fullParsed.schemaVersion, 1);
        assert.equal(fullParsed.kernelVersion, expectedVersion);
        assert.equal(fullParsed.modules.length, 14);
        assert.ok(
          fullParsed.modules.every((mod) =>
            mod.contracts.every(
              (c) => typeof c.reqExpr === "string" && typeof c.ensExpr === "string",
            ),
          ),
        );
        assert.match(fullParsed.manifest, /contract m0_f0: requires\(/);

        // Compare with compact default (no --dump-ir)
        const compactJsonRun = spawnSync(process.execPath, [entry, "check", tmp, "--json"], {
          cwd: REPO_ROOT,
          encoding: "utf8",
          maxBuffer: 16 * 1024 * 1024,
        });
        assert.equal(compactJsonRun.status, 0, compactJsonRun.stderr);
        const compactParsed = JSON.parse(compactJsonRun.stdout) as typeof fullParsed;
        assert.equal(compactParsed.ok, true);
        assert.equal(compactParsed.schemaVersion, 1);
        assert.equal(compactParsed.kernelVersion, expectedVersion);
        assert.ok(
          compactParsed.modules.every((mod) =>
            mod.contracts.every(
              (c) => !Object.hasOwn(c, "reqExpr") && !Object.hasOwn(c, "ensExpr"),
            ),
          ),
        );
        assert.match(compactParsed.manifest, /contract m0_f0: \[requires\] \[ensures\]/);
        assert.doesNotMatch(compactParsed.manifest, /contract m0_f0: requires\(/);
        assert.ok(
          compactParsed.manifest.length < fullParsed.manifest.length,
          `expected compact manifest (${compactParsed.manifest.length}) < full IR manifest (${fullParsed.manifest.length})`,
        );
        assert.ok(
          compactJsonRun.stdout.length < fullJsonRun.stdout.length,
          `expected compact JSON (${compactJsonRun.stdout.length}) < full IR JSON (${fullJsonRun.stdout.length})`,
        );
      }
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("5. Schema-position-redacted boundary diagnostics (zero raw value/secret echo) + outer-only Shape.safeParse", () => {
    const ScopeShape = Shape.enum(["users:read", "users:write"]);
    const PosQty = Shape.refined(Shape.big, (n) => n > 0n);
    const ApiKey = Secret("ApiKey", Shape.str);
    const PinSecret = Secret("PinSecret", Shape.big);
    const StatusShape = Shape.union("kind", {
      ok: Shape.record({ cents: Shape.big }),
      err: Shape.record({ code: Shape.str }),
    });
    const ReqShape = Shape.record({
      cents: Shape.big,
      qty: PosQty,
      token: Shape.secret(ApiKey),
      pin: Shape.secret(PinSecret),
      status: StatusShape,
    });

    const fn = boundary(
      [ReqShape, Shape.list(ScopeShape)],
      (req, scopes) => ({
        cents: req.cents,
        qty: req.qty,
        count: BigInt(scopes.length),
      }),
    );
    const rawFn = fn as (...args: unknown[]) => unknown;
    const validReq = {
      cents: 100n,
      qty: 2n,
      token: ApiKey.conceal("sk_live_SUPER_SECRET_999"),
      pin: PinSecret.conceal(4242n),
      status: { kind: "ok", cents: 100n },
    };

    // 5a. Nested list enum failure: path + expected enum + received string, ZERO raw string value
    assert.throws(
      () => rawFn(validReq, ["sk_live_SUPER_SECRET_999"]),
      (err: unknown) => {
        assert.ok(err instanceof TypeError);
        assert.match(
          err.message,
          /arg\[1\]\[0\]: expected enum\("users:read" \| "users:write"\), received string/,
        );
        assert.equal(err.message.includes("sk_live_SUPER_SECRET_999"), false);
        return true;
      },
    );

    // 5b. Record bigint field failure: path + expected bigint + received number, ZERO raw number
    assert.throws(
      () => rawFn({ ...validReq, cents: 987654321 }, ["users:read"]),
      (err: unknown) => {
        assert.ok(err instanceof TypeError);
        assert.match(err.message, /arg\[0\]\.cents: expected bigint, received number/);
        assert.equal(err.message.includes("987654321"), false);
        return true;
      },
    );

    // 5c. Refinement failure: path + failed refinement predicate, ZERO raw value
    assert.throws(
      () => rawFn({ ...validReq, qty: -99999n }, ["users:read"]),
      (err: unknown) => {
        assert.ok(err instanceof TypeError);
        assert.match(err.message, /arg\[0\]\.qty: failed refinement predicate/);
        assert.equal(err.message.includes("99999"), false);
        return true;
      },
    );

    // 5d. Secret redaction: raw string passed to Shape.secret(PinSecret) -> expected Secret(PinSecret), received <redacted>
    assert.throws(
      () => rawFn({ ...validReq, pin: "sk_live_SUPER_SECRET_999" }, ["users:read"]),
      (err: unknown) => {
        assert.ok(err instanceof TypeError);
        assert.match(err.message, /arg\[0\]\.pin: expected Secret\(PinSecret\), received <redacted>/);
        assert.equal(err.message.includes("sk_live_SUPER_SECRET_999"), false);
        assert.equal(err.message.includes("received string"), false);
        return true;
      },
    );

    // 5e. Secret redaction on string Secret when non-string / ill-formed string / wrapper object passed
    for (const badSecretVal of [
      123456,
      "\uD800sk_live_SUPER_SECRET_999",
      { raw: "sk_live_SUPER_SECRET_999" },
      undefined,
    ]) {
      assert.throws(
        () => rawFn({ ...validReq, token: badSecretVal }, ["users:read"]),
        (err: unknown) => {
          assert.ok(err instanceof TypeError);
          assert.match(
            err.message,
            /arg\[0\]\.token: expected Secret\(ApiKey\), received <redacted>/,
          );
          assert.equal(err.message.includes("sk_live_SUPER_SECRET_999"), false);
          assert.equal(err.message.includes("123456"), false);
          return true;
        },
      );
    }

    // 5f. Missing field, extra field, union bad discriminant — all value-free
    assert.throws(
      () => rawFn({ qty: 2n, token: validReq.token, pin: validReq.pin, status: validReq.status }, []),
      /arg\[0\]\.cents: missing required field/,
    );
    assert.throws(
      () => rawFn({ ...validReq, extraPii: "alice@example.com" }, []),
      (err: unknown) => {
        assert.ok(err instanceof TypeError);
        assert.match(err.message, /arg\[0\]: unexpected extra field\(s\) in record/);
        assert.equal(err.message.includes("alice@example.com"), false);
        return true;
      },
    );
    assert.throws(
      () => rawFn({ ...validReq, status: { kind: "secret_variant_999" } }, []),
      (err: unknown) => {
        assert.ok(err instanceof TypeError);
        assert.match(
          err.message,
          /arg\[0\]\.status\.kind: expected union discriminant \("ok" \| "err"\), received string/,
        );
        assert.equal(err.message.includes("secret_variant_999"), false);
        return true;
      },
    );

    // 5g. Shape.safeParse: success returns deep-frozen detached clone
    const NestedShape = Shape.record({
      tags: Shape.list(ScopeShape),
      meta: Shape.record({ count: PosQty }),
    });
    const mutableSrc = { tags: ["users:read"], meta: { count: 3n } };
    const good = Shape.safeParse(NestedShape, mutableSrc);
    assert.equal(good.ok, true);
    if (good.ok) {
      assert.deepEqual(good.value, { tags: ["users:read"], meta: { count: 3n } });
      assert.equal(Object.isFrozen(good.value), true);
      assert.equal(Object.isFrozen(good.value.tags), true);
      assert.equal(Object.isFrozen(good.value.meta), true);
      mutableSrc.tags.push("users:write");
      mutableSrc.meta.count = 99n;
      assert.deepEqual(good.value, { tags: ["users:read"], meta: { count: 3n } });
    }

    // 5h. Shape.safeParse: invalid input returns { ok: false, error } without throwing
    const bad1 = Shape.safeParse(NestedShape, { tags: ["sk_live_SUPER_SECRET_999"], meta: { count: 3n } });
    assert.equal(bad1.ok, false);
    if (!bad1.ok) {
      assert.match(bad1.error, /value\.tags\[0\]: expected enum\("users:read" \| "users:write"\), received string/);
      assert.equal(bad1.error.includes("sk_live_SUPER_SECRET_999"), false);
    }

    const badSecret = Shape.safeParse(Shape.secret(PinSecret), "sk_live_SUPER_SECRET_999");
    assert.equal(badSecret.ok, false);
    if (!badSecret.ok) {
      assert.match(badSecret.error, /value: expected Secret\(PinSecret\), received <redacted>/);
      assert.equal(badSecret.error.includes("sk_live_SUPER_SECRET_999"), false);
    }

    const throwingShape = Shape.refined(Shape.big, () => {
      throw new Error("boom_secret_value");
    });
    const badThrowPred = Shape.safeParse(throwingShape, 1n);
    assert.equal(badThrowPred.ok, false);
    if (!badThrowPred.ok) {
      assert.match(badThrowPred.error, /value: failed refinement predicate/);
      assert.equal(badThrowPred.error.includes("boom_secret_value"), false);
    }

    // 5i. Shape.safeParse STILL throws TypeError for an unrecognized Shape descriptor
    assert.throws(
      () => Shape.safeParse({} as unknown as typeof Shape.str, "hi"),
      TypeError,
    );

    // 5j. Shape.safeParse is strictly outer-only and rejected inside *.sound.ts in all positions
    const forbiddenCases: readonly string[] = [
      `import { Shape } from "sound-ts";\nexport const r = Shape.safeParse(Shape.str, "a");\n`,
      `import { Shape } from "sound-ts";\nexport const r: string = Shape.safeParse(Shape.str, "a");\n`,
      `import { Shape } from "sound-ts";\nexport function f(x: string): boolean {\n  const r = Shape.safeParse(Shape.str, x);\n  return r === x;\n}\n`,
      `import { Shape } from "sound-ts";\nexport const Bad = Shape.record({ a: Shape.safeParse(Shape.str, "x") });\n`,
    ];
    for (const src of forbiddenCases) {
      const res = checkSources({ "bad.sound.ts": src });
      assert.equal(res.ok, false, `expected Shape.safeParse inside *.sound.ts to fail:\n${src}`);
      assert.ok(
        res.diagnostics?.some((d) => d.code === "E_SHAPE_OUTER_ONLY"),
        `expected E_SHAPE_OUTER_ONLY, got ${JSON.stringify(res)}`,
      );
    }
  });

  it("6. Exact real non-zero source Span { line, col } on ensures, callRequires, refinement, CONTRACT_REFUTED, and CONTRACT_ABSTRACT_FAIL", () => {
    // Line numbers are 1-based and pinned explicitly below:
    const libSrc = [
      'import type { Refined } from "sound-ts";', // line 1
      "export const isPos = (n: bigint): boolean => n > 0n;", // line 2
      "export type Pos = Refined<bigint, typeof isPos>;", // line 3
      "const weakEns = (_n: bigint, res: bigint): boolean => res >= 0n;", // line 4
      "export const calcFee: Refined<(n: bigint) => bigint, typeof weakEns> = (n) => (n >= 0n ? 5n : 5n);", // line 5
      "const reqPos = (x: bigint): boolean => x > 0n;", // line 6
      "export const takePos: Refined<(x: bigint) => bigint, undefined, typeof reqPos> = (x) => x;", // line 7
    ].join("\n") + "\n";

    // 6a. PROVED obligations carry exact non-zero spans and text manifest prints `at line:col`
    const okCallerSrc = [
      'import type { Refined } from "sound-ts";', // line 1
      'import { isPos, takePos, type Pos } from "./lib.sound.ts";', // line 2
      "const okEns = (n: Pos, res: bigint): boolean => res > 0n;", // line 3
      "export const okFn: Refined<(n: Pos) => bigint, typeof okEns> = (n) => {", // line 4 (ensures)
      "  const p: Pos = n + 1n;", // line 5 (refinement)
      "  return takePos(p);", // line 6 (callRequires)
      "};", // line 7
    ].join("\n") + "\n";

    const okRes = checkSources({ "lib.sound.ts": libSrc, "ok.sound.ts": okCallerSrc });
    assert.equal(okRes.ok, true, JSON.stringify(okRes));
    const okMod = okRes.modules.find((m) => m.modName === "ok")!;
    const ensObl = okMod.obligations.find((o) => o.kind === "ensures" && o.fnName === "okFn");
    const refObl = okMod.obligations.find((o) => o.kind === "refinement" && o.fnName === "okFn");
    const callObl = okMod.obligations.find((o) => o.kind === "callRequires" && o.fnName === "okFn");
    assert.ok(ensObl && ensObl.span.line === 4 && ensObl.span.col >= 1, JSON.stringify(ensObl));
    assert.ok(refObl && refObl.span.line === 5 && refObl.span.col >= 1, JSON.stringify(refObl));
    assert.ok(callObl && callObl.span.line === 6 && callObl.span.col >= 1, JSON.stringify(callObl));
    assert.match(okRes.manifest, /ensures okFn at 4:\d+/);
    assert.match(okRes.manifest, /refinement okFn -> lib\.isPos at 5:\d+/);
    assert.match(okRes.manifest, /callRequires okFn -> lib\.takePos at 6:\d+/);

    // 6b. CONTRACT_REFUTED diagnostics on ensures, callRequires, AND refinement carry exact non-zero spans!
    const badRefutedSrc = [
      'import type { Refined } from "sound-ts";', // line 1
      'import { takePos, type Pos } from "./lib.sound.ts";', // line 2
      "const badEns = (x: bigint, res: bigint): boolean => res > x;", // line 3
      "export const buggyEns: Refined<(x: bigint) => bigint, typeof badEns> = (x) => x - 1n;", // line 4 (ensures)
      "export function buggyCall(x: bigint): bigint {", // line 5
      "  return takePos(x);", // line 6 (callRequires)
      "}", // line 7
      "export function buggyRef(x: bigint): Pos {", // line 8
      "  return x;", // line 9 (refinement)
      "}", // line 10
    ].join("\n") + "\n";

    const refutedRes = checkSources({ "lib.sound.ts": libSrc, "bad.sound.ts": badRefutedSrc });
    assert.equal(refutedRes.ok, false);
    const badDiags = (refutedRes.diagnostics ?? []).filter((d) => d.code === "CONTRACT_REFUTED");
    assert.equal(badDiags.length, 3, JSON.stringify(badDiags));
    for (const d of badDiags) {
      assert.ok(d.span.line > 0 && d.span.col > 0, `expected non-zero span, got ${JSON.stringify(d)}`);
    }
    assert.ok(badDiags.some((d) => d.message.includes("ensures buggyEns") && d.span.line === 4));
    assert.ok(badDiags.some((d) => d.message.includes("callRequires buggyCall") && d.span.line === 6));
    assert.ok(badDiags.some((d) => d.message.includes("refinement buggyRef") && d.span.line === 9));

    // 6c. CONTRACT_ABSTRACT_FAIL diagnostic carries exact non-zero span (no 0:0!)
    const absFailSrc = [
      'import type { Refined } from "sound-ts";', // line 1
      'import { calcFee } from "./lib.sound.ts";', // line 2
      "const strongEns = (_n: bigint, res: bigint): boolean => res >= 5n;", // line 3
      "export const fragileCaller: Refined<(n: bigint) => bigint, typeof strongEns> = (n) => {", // line 4
      "  return calcFee(n);", // line 5
      "};", // line 6
    ].join("\n") + "\n";

    const absRes = checkSources({ "lib.sound.ts": libSrc, "fragile.sound.ts": absFailSrc });
    assert.equal(absRes.ok, false);
    const absDiag = (absRes.diagnostics ?? []).find((d) => d.code === "CONTRACT_ABSTRACT_FAIL");
    assert.ok(absDiag, JSON.stringify(absRes));
    assert.equal(absDiag.span.line, 4);
    assert.ok(absDiag.span.col >= 1);

    // 6d. CLI stderr formats real file:line:col (never :0:0!) on both CONTRACT_REFUTED and CONTRACT_ABSTRACT_FAIL
    const tmp = makeTempDir("soundts-spans-cli-");
    try {
      fs.writeFileSync(path.join(tmp, "lib.sound.ts"), libSrc, "utf8");
      fs.writeFileSync(path.join(tmp, "bad.sound.ts"), badRefutedSrc, "utf8");
      fs.writeFileSync(path.join(tmp, "fragile.sound.ts"), absFailSrc, "utf8");

      const cliRun = spawnSync(process.execPath, [CLI_DIST_ENTRY, "check", tmp], {
        cwd: REPO_ROOT,
        encoding: "utf8",
      });
      assert.equal(cliRun.status, 1);
      assert.match(cliRun.stderr, /bad\.sound\.ts:4:\d+ \[CONTRACT_REFUTED\]/);
      assert.match(cliRun.stderr, /bad\.sound\.ts:6:\d+ \[CONTRACT_REFUTED\]/);
      assert.match(cliRun.stderr, /bad\.sound\.ts:9:\d+ \[CONTRACT_REFUTED\]/);
      assert.match(cliRun.stderr, /fragile\.sound\.ts:4:\d+ \[CONTRACT_ABSTRACT_FAIL\]/);
      assert.doesNotMatch(cliRun.stderr, /:0:0 \[CONTRACT_/);
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });
});
