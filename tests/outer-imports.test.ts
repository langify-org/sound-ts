import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";
import {
  checkOuterImports,
  collectSoundFiles,
  runKernelCheck,
  snapshotProjectFromFiles,
} from "@sound-ts/cli";

const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(TESTS_DIR, "..");
const CLI_DIST_ENTRY = path.resolve(REPO_ROOT, "packages/cli/dist/cli.js");

function makeTempDir(prefix: string): string {
  return fs.mkdtempSync(path.join(os.tmpdir(), prefix));
}

const DOMAIN_SOUND_SRC = `
import {
  Brand,
  Eff,
  Opaque,
  Secret,
  Shape,
  boundary,
  type Capability,
  type Data,
  type Infer,
  type InferShape,
} from "sound-ts";

export const AmountShape = Shape.big;
export type Amount = InferShape<typeof AmountShape>;

export const MAX_LIMIT: bigint = 1000n;

export const OrderTag = Brand("OrderTag", Shape.str);
export type OrderTag = Infer<typeof OrderTag>;

export const Money = Opaque("Money", Shape.record({ cents: Shape.big }));
export type Money = Infer<typeof Money>;

export const ApiKey = Secret("ApiKey", Shape.str);
export type ApiKey = Infer<typeof ApiKey>;

export function internalPure(x: bigint): bigint {
  return x + 1n;
}

export const boundaryPure = boundary(
  [AmountShape],
  (x: Amount): bigint => internalPure(x),
);

export type ServiceCaps = Data<{
  log: Capability<"log", string, string>;
}>;

export const ServiceCapsShape = Shape.capRecord({
  log: Shape.cap("log", Shape.str),
});

export const internalEff = (x: bigint, caps: ServiceCaps): Eff<"log", bigint> =>
  Eff.do(function* () {
    yield* caps.log("internal");
    return x;
  });

export const boundaryEff = boundary(
  [AmountShape, ServiceCapsShape],
  (x: Amount, caps: ServiceCaps): Eff<"log", bigint> =>
    Eff.do(function* () {
      yield* caps.log("boundary");
      return x;
    }),
);
`;

describe("Wave 2: Outer-Code Non-Boundary Import Enforcement (--check-outer-imports)", () => {
  it("exposes exportKinds, shapes, and exportedSecrets in ModuleManifest and allows valid outer imports", () => {
    const tmp = makeTempDir("soundts-outer-ok-");
    try {
      const soundFile = path.join(tmp, "domain.sound.ts");
      fs.writeFileSync(soundFile, DOMAIN_SOUND_SRC, "utf8");

      const validOuterTs = path.join(tmp, "app.ts");
      fs.writeFileSync(
        validOuterTs,
        `
import {
  AmountShape,
  ApiKey,
  MAX_LIMIT,
  ServiceCapsShape,
  boundaryEff,
  boundaryPure,
  type Amount,
  type Money,
  type OrderTag,
  type ServiceCaps,
} from "./domain.sound.ts";
import type { OrderTag as TagOnly } from "./domain.sound.js";
import type * as DomainTypes from "./domain.sound.ts";

export type UsesTypes = [Amount, Money, OrderTag, TagOnly, ServiceCaps, DomainTypes.Money];
export const ok = [AmountShape, ApiKey, MAX_LIMIT, ServiceCapsShape, boundaryEff, boundaryPure];
`,
        "utf8",
      );

      // Also test .sound.js alias from an outer .mjs file
      const validOuterMjs = path.join(tmp, "runner.mjs");
      fs.writeFileSync(
        validOuterMjs,
        `import { boundaryPure, AmountShape, ApiKey, MAX_LIMIT } from "./domain.sound.js";
export const run = [boundaryPure, AmountShape, ApiKey, MAX_LIMIT];
`,
        "utf8",
      );

      const res = runKernelCheck(snapshotProjectFromFiles(tmp, [soundFile]));
      assert.equal(res.ok, true, JSON.stringify(res));
      const mod = res.modules[0]!;
      assert.equal(mod.exportKinds["boundaryPure"], "boundary");
      assert.equal(mod.exportKinds["boundaryEff"], "boundary");
      assert.equal(mod.exportKinds["internalPure"], "internal");
      assert.equal(mod.exportKinds["internalEff"], "internal");
      assert.equal(mod.exportKinds["MAX_LIMIT"], "value");
      assert.ok(mod.shapes.includes("AmountShape"), JSON.stringify(mod.shapes));
      assert.ok(mod.shapes.includes("ServiceCapsShape"), JSON.stringify(mod.shapes));
      assert.deepEqual(mod.exportedSecrets, ["ApiKey"]);

      const diags = checkOuterImports(tmp, res.modules);
      assert.deepEqual(diags, []);

      // CLI --check-outer-imports -> exit 0
      const cliOk = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--check-outer-imports"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(cliOk.status, 0, `STDOUT:\n${cliOk.stdout}\nSTDERR:\n${cliOk.stderr}`);
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("rejects outer value imports of [internal] pure/eff functions, Brand/Opaque constructors, namespace imports, and wildcard re-exports with E_OUTER_NON_BOUNDARY_IMPORT", () => {
    const tmp = makeTempDir("soundts-outer-bad-");
    try {
      const soundFile = path.join(tmp, "domain.sound.ts");
      fs.writeFileSync(soundFile, DOMAIN_SOUND_SRC, "utf8");

      const res = runKernelCheck(snapshotProjectFromFiles(tmp, [soundFile]));
      assert.equal(res.ok, true, JSON.stringify(res));

      const badCases: readonly (readonly [string, string, RegExp])[] = [
        [
          "bad_internal_pure.ts",
          `import { internalPure } from "./domain.sound.ts";\nexport const x = internalPure(1n);\n`,
          /\[internal\] function 'internalPure'/,
        ],
        [
          "bad_internal_eff.ts",
          `import { internalEff } from "./domain.sound.js";\nexport const x = internalEff;\n`,
          /\[internal\] function 'internalEff'/,
        ],
        [
          "bad_brand.ts",
          `import { OrderTag } from "./domain.sound.ts";\nexport const forged = OrderTag.wrap("hi");\n`,
          /Brand\/Opaque constructor 'OrderTag'/,
        ],
        [
          "bad_opaque.ts",
          `import { Money } from "./domain.sound.ts";\nexport const forged = Money.wrap({ cents: -5n });\n`,
          /Brand\/Opaque constructor 'Money'/,
        ],
        [
          "bad_namespace.ts",
          `import * as domain from "./domain.sound.ts";\nexport const x = domain;\n`,
          /namespace import '\* as domain'/,
        ],
        [
          "bad_reexport.ts",
          `export { internalPure } from "./domain.sound.ts";\n`,
          /\[internal\] function 'internalPure'/,
        ],
        [
          "bad_wildcard_reexport.ts",
          `export * from "./domain.sound.ts";\n`,
          /wildcard re-export/,
        ],
      ];

      for (const [fileName, src, expectedMsg] of badCases) {
        const outerPath = path.join(tmp, fileName);
        fs.writeFileSync(outerPath, src, "utf8");
        const diags = checkOuterImports(tmp, res.modules, [outerPath]);
        assert.equal(diags.length, 1, `${fileName}: ${JSON.stringify(diags)}`);
        assert.equal(diags[0]!.code, "E_OUTER_NON_BOUNDARY_IMPORT");
        assert.equal(diags[0]!.filePath, fileName);
        assert.ok(diags[0]!.span.line >= 1 && diags[0]!.span.col >= 1);
        assert.match(diags[0]!.message, expectedMsg);
      }

      // CLI --check-outer-imports -> exit 1 in both text and --json modes!
      const cliFailText = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--check-outer-imports"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(cliFailText.status, 1, `expected exit 1, got ${cliFailText.status}`);
      assert.match(cliFailText.stderr, /\[E_OUTER_NON_BOUNDARY_IMPORT\]/);

      const cliFailJson = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--check-outer-imports", "--json"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(cliFailJson.status, 1, `expected exit 1, got ${cliFailJson.status}`);
      const parsed = JSON.parse(cliFailJson.stdout) as {
        readonly ok: boolean;
        readonly diagnostics?: readonly { readonly code: string; readonly filePath: string }[];
      };
      assert.equal(parsed.ok, false);
      assert.equal(parsed.diagnostics?.length, badCases.length);
      assert.ok(parsed.diagnostics?.every((d) => d.code === "E_OUTER_NON_BOUNDARY_IMPORT"));
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("exempts *.test.* and *.spec.* files from outer-import restrictions", () => {
    const tmp = makeTempDir("soundts-outer-test-exempt-");
    try {
      const soundFile = path.join(tmp, "domain.sound.ts");
      fs.writeFileSync(soundFile, DOMAIN_SOUND_SRC, "utf8");

      const testContent = `
import * as domain from "./domain.sound.ts";
import { internalPure, internalEff, OrderTag, Money } from "./domain.sound.ts";
export const used = [domain, internalPure, internalEff, OrderTag, Money];
`;
      const testTs = path.join(tmp, "domain.test.ts");
      const specTs = path.join(tmp, "domain.spec.ts");
      const testMjs = path.join(tmp, "domain.test.mjs");
      fs.writeFileSync(testTs, testContent, "utf8");
      fs.writeFileSync(specTs, testContent, "utf8");
      fs.writeFileSync(testMjs, testContent, "utf8");

      const res = runKernelCheck(snapshotProjectFromFiles(tmp, [soundFile]));
      assert.equal(res.ok, true, JSON.stringify(res));

      // Both directory walk and explicit outerFiles exempt test/spec files
      assert.deepEqual(checkOuterImports(tmp, res.modules), []);
      assert.deepEqual(checkOuterImports(tmp, res.modules, [testTs, specTs, testMjs]), []);

      const cliRes = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", tmp, "--check-outer-imports"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(cliRes.status, 0, cliRes.stderr);
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("passes with 0 violations on both examples/order-flow and packages/cli/src", () => {
    for (const relDir of ["examples/order-flow", "packages/cli/src"]) {
      const absDir = path.resolve(REPO_ROOT, relDir);
      const files = collectSoundFiles([absDir]);
      const res = runKernelCheck(snapshotProjectFromFiles(absDir, files));
      assert.equal(res.ok, true, `${relDir}: ${JSON.stringify(res)}`);
      assert.deepEqual(checkOuterImports(absDir, res.modules), [], `${relDir} should have 0 outer-import violations`);

      const cliRes = spawnSync(
        process.execPath,
        [CLI_DIST_ENTRY, "check", relDir, "--check-outer-imports"],
        { cwd: REPO_ROOT, encoding: "utf8" },
      );
      assert.equal(
        cliRes.status,
        0,
        `${relDir} CLI failed:\nSTDOUT:\n${cliRes.stdout}\nSTDERR:\n${cliRes.stderr}`,
      );
      assert.match(cliRes.stdout, /PROVED \[P\]/);
    }
  });

  it("fails closed on unresolved .sound specifiers and dynamic import()/require() escape hatches", () => {
    const tmp = makeTempDir("soundts-outer-failclosed-");
    try {
      const soundFile = path.join(tmp, "domain.sound.ts");
      fs.writeFileSync(soundFile, DOMAIN_SOUND_SRC, "utf8");

      const okTypeOnly = path.join(tmp, "ok-type-only.ts");
      fs.writeFileSync(
        okTypeOnly,
        `import type { NonNeg } from "#modules/missing.sound.js";\nexport type X = NonNeg;\n`,
        "utf8",
      );

      const badUnresolved = path.join(tmp, "bad-unresolved.ts");
      fs.writeFileSync(
        badUnresolved,
        `import { internalHelper } from "#modules/domain.sound.js";\nexport { other } from "./missing.sound.ts";\nexport const x = internalHelper;\n`,
        "utf8",
      );

      const badDynamic = path.join(tmp, "bad-dynamic.ts");
      fs.writeFileSync(
        badDynamic,
        `export async function load() {\n  const a = await import("./domain.sound.ts");\n  const b = require("./domain.sound.js");\n  return [a, b];\n}\n`,
        "utf8",
      );

      const res = runKernelCheck(snapshotProjectFromFiles(tmp, [soundFile]));
      assert.equal(res.ok, true, JSON.stringify(res));

      assert.deepEqual(checkOuterImports(tmp, res.modules, [okTypeOnly]), []);

      const unresDiags = checkOuterImports(tmp, res.modules, [badUnresolved]);
      assert.equal(unresDiags.length, 2, JSON.stringify(unresDiags));
      assert.ok(unresDiags.every((d) => d.code === "E_OUTER_UNRESOLVED_SOUND_IMPORT"));

      const dynDiags = checkOuterImports(tmp, res.modules, [badDynamic]);
      assert.equal(dynDiags.length, 2, JSON.stringify(dynDiags));
      assert.ok(dynDiags.every((d) => d.code === "E_OUTER_NON_BOUNDARY_IMPORT"));
    } finally {
      fs.rmSync(tmp, { recursive: true, force: true });
    }
  });
});
