// SoundTS Self-Hosted CLI Core & Effect Shell
// Dogfoods Step 3a (List<T>, .map/.reduce, xs.length, s.startsWith, Eff.forEach)
// alongside Shape.union / Shape.enum / Shape.refined / Refined / boundary / Eff.do.

import {
  Eff,
  Shape,
  boundary,
  type Capability,
  type Data,
  type InferShape,
  type List,
  type Refined,
} from "sound-ts";

// --- Single-Source-of-Truth Runtime & Static Shapes ---

export const FormatShape = Shape.enum(["text", "json"]);
export type OutputFormat = InferShape<typeof FormatShape>;

export const isNonEmptyTargets = (xs: List<string>): boolean => xs.length > 0;
export const NonEmptyTargetsShape = Shape.refined(Shape.list(Shape.str), isNonEmptyTargets);
export type NonEmptyTargets = InferShape<typeof NonEmptyTargetsShape>;

export const CliCommandShape = Shape.union("cmd", {
  help: Shape.record({}),
  version: Shape.record({ version: Shape.str }),
  usageError: Shape.record({ message: Shape.str }),
  check: Shape.record({
    format: FormatShape,
    targets: NonEmptyTargetsShape,
    dumpIr: Shape.bool,
    checkOuterImports: Shape.bool,
    baselinePath: Shape.opt(Shape.str),
    writeBaselinePath: Shape.opt(Shape.str),
    lockSpecPath: Shape.opt(Shape.str),
    writeLockPath: Shape.opt(Shape.str),
  }),
});
export type CliCommand = InferShape<typeof CliCommandShape>;

export const TargetFilesShape = Shape.list(Shape.str);
export type TargetFiles = InferShape<typeof TargetFilesShape>;

export const CliDiagnosticShape = Shape.record({
  filePath: Shape.str,
  lineCol: Shape.str,
  code: Shape.str,
  message: Shape.str,
});
export type CliDiagnostic = InferShape<typeof CliDiagnosticShape>;

export const CliCheckOutcomeShape = Shape.union("kind", {
  ok: Shape.record({ manifest: Shape.str, jsonReport: Shape.str }),
  fail: Shape.record({
    error: Shape.opt(Shape.str),
    diagnostics: Shape.list(CliDiagnosticShape),
    jsonReport: Shape.str,
  }),
});
export type CliCheckOutcome = InferShape<typeof CliCheckOutcomeShape>;

export const IoChannelShape = Shape.enum(["stdout", "stderr"]);
export type IoChannel = InferShape<typeof IoChannelShape>;

export const IoAckShape = Shape.str;

// --- Pure Functional Core ---

export const CLI_USAGE_TEXT: string =
  "Usage: sound-ts check <dir-or-file...> [--format text|json | --json] [--dump-ir] [--check-outer-imports] [--baseline <path>] [--write-baseline <path>] [--lock-spec <path>] [--write-lock <path>] | --version";

export const formatVersionJson = boundary([Shape.str], (version: string): string => {
  return '{"version":"' + version + '","schemaVersion":1}';
});

export const isExitCode = (code: bigint): boolean => code >= 0n && code <= 2n;
export type ExitCode = Refined<bigint, typeof isExitCode>;

export type CliOutcomeKind = "help" | "ok" | "checkFail" | "usageError";

export const exitCodeEns = (kind: CliOutcomeKind, code: ExitCode): boolean =>
  kind === "help" || kind === "ok"
    ? code === 0n
    : kind === "checkFail"
      ? code === 1n
      : code === 2n;

export const exitCodeFor: Refined<(kind: CliOutcomeKind) => ExitCode, typeof exitCodeEns> = (
  kind,
) => {
  switch (kind) {
    case "help":
    case "ok":
      return 0n;
    case "checkFail":
      return 1n;
    case "usageError":
      return 2n;
  }
};

export function firstTarget(targets: List<string>): string {
  const first = targets.reduce((acc: string | undefined, item) => {
    if (acc !== undefined) {
      return acc;
    }
    return item;
  }, undefined);
  if (first !== undefined) {
    return first;
  }
  return "";
}

export function formatErrorLine(err: string): string {
  return err.startsWith("ERROR:") ? err : "ERROR: " + err;
}

export function formatDiagnostic(d: CliDiagnostic): string {
  const loc: string = d.filePath === "" ? "<project>" : d.filePath + ":" + d.lineCol;
  return loc + " [" + d.code + "] " + d.message;
}

export function formatDiagnostics(diags: List<CliDiagnostic>): List<string> {
  return diags.map((d) => formatDiagnostic(d));
}

// --- Effectful Verified Entrypoint ---

export type IoMsg = Data<{
  channel: IoChannel;
  text: string;
}>;

export type KernelReq = Data<{
  rootTarget: string;
  fileGroups: List<TargetFiles>;
  dumpIr: boolean;
  checkOuterImports: boolean;
  baselinePath: string | undefined;
  writeBaselinePath: string | undefined;
  lockSpecPath: string | undefined;
  writeLockPath: string | undefined;
}>;

export type CliCaps = Data<{
  fs: Capability<"fs", string, TargetFiles>;
  kernel: Capability<"kernel", KernelReq, CliCheckOutcome>;
  io: Capability<"io", IoMsg, string>;
}>;

export const CliCapsShape = Shape.capRecord({
  fs: Shape.cap("fs", TargetFilesShape),
  kernel: Shape.cap("kernel", CliCheckOutcomeShape),
  io: Shape.cap("io", IoAckShape),
});

export const runCli = boundary(
  [CliCommandShape, CliCapsShape],
  (command: CliCommand, caps: CliCaps): Eff<"fs" | "io" | "kernel", ExitCode> =>
    Eff.do(function* () {
      switch (command.cmd) {
        case "help":
          yield* caps.io({ channel: "stdout", text: CLI_USAGE_TEXT });
          return exitCodeFor("help");
        case "version":
          yield* caps.io({ channel: "stdout", text: formatVersionJson(command.version) });
          return exitCodeFor("ok");
        case "usageError":
          yield* caps.io({ channel: "stderr", text: formatErrorLine(command.message) });
          yield* caps.io({ channel: "stderr", text: CLI_USAGE_TEXT });
          return exitCodeFor("usageError");
        case "check": {
          const fileGroups = yield* Eff.forEach(command.targets, (t) => caps.fs(t));
          const rootTarget = firstTarget(command.targets);
          const outcome = yield* caps.kernel({
            rootTarget,
            fileGroups,
            dumpIr: command.dumpIr,
            checkOuterImports: command.checkOuterImports,
            baselinePath: command.baselinePath,
            writeBaselinePath: command.writeBaselinePath,
            lockSpecPath: command.lockSpecPath,
            writeLockPath: command.writeLockPath,
          });
          switch (command.format) {
            case "json":
              switch (outcome.kind) {
                case "ok":
                  yield* caps.io({ channel: "stdout", text: outcome.jsonReport });
                  return exitCodeFor("ok");
                case "fail":
                  yield* caps.io({ channel: "stdout", text: outcome.jsonReport });
                  return exitCodeFor("checkFail");
              }
            case "text":
              switch (outcome.kind) {
                case "ok":
                  yield* caps.io({ channel: "stdout", text: outcome.manifest });
                  return exitCodeFor("ok");
                case "fail": {
                  const err = outcome.error;
                  const lines = formatDiagnostics(outcome.diagnostics);
                  if (err !== undefined) {
                    yield* caps.io({ channel: "stderr", text: formatErrorLine(err) });
                  }
                  yield* Eff.forEach(lines, (line) => caps.io({ channel: "stderr", text: line }));
                  return exitCodeFor("checkFail");
                }
              }
          }
        }
      }
    }),
);
