// Official ESLint 9/10 flat-config & oxlint override preset for SoundTS (`*.sound.ts`).
// Zero external dependencies; Node.js 26 `erasableSyntaxOnly` compatible.

export interface SoundTsEslintFlatConfig {
  readonly name: string;
  readonly files: readonly string[];
  readonly rules: Readonly<Record<string, unknown>>;
}

export interface SoundTsOxlintOverride {
  readonly files: readonly string[];
  readonly rules: Readonly<Record<string, unknown>>;
}

/**
 * Default variable-ignore regex allowing SoundTS's private `Refined` predicate
 * naming conventions (`isNonNeg`, `debitMoneyEns`, `canDebitReq`, `_unused`).
 */
export const SOUND_TS_UNUSED_VARS_IGNORE_PATTERN = "^_|(Ens|Req)$|^is[A-Z]";

/**
 * ESLint 9/10 flat-config entry scoped exclusively to `*.sound.ts` modules:
 * - Allows private `Refined<T, typeof pred>` / `Ens` / `Req` predicates referenced
 *   only in `typeof` type positions (which AST-only unused-vars rules cannot see).
 * - Disables AST-only `no-fallthrough` (exhaustiveness and fallthrough-freedom are
 *   enforced strictly by the SoundTS Lean kernel via `E_SWITCH_FALLTHROUGH` and
 *   `E_NON_EXHAUSTIVE_SWITCH`).
 */
export const soundTsEslintConfig: SoundTsEslintFlatConfig = Object.freeze({
  name: "sound-ts/verified-modules",
  files: Object.freeze(["**/*.sound.ts"]),
  rules: Object.freeze({
    "no-unused-vars": Object.freeze([
      "error",
      Object.freeze({
        varsIgnorePattern: SOUND_TS_UNUSED_VARS_IGNORE_PATTERN,
        argsIgnorePattern: "^_",
      }),
    ]),
    "@typescript-eslint/no-unused-vars": Object.freeze([
      "error",
      Object.freeze({
        varsIgnorePattern: SOUND_TS_UNUSED_VARS_IGNORE_PATTERN,
        argsIgnorePattern: "^_",
      }),
    ]),
    "no-fallthrough": "off",
  }),
});

/**
 * Ready-to-spread `overrides` entry for `.oxlintrc.json` / `oxlint` configurations.
 */
export const SOUND_TS_OXLINT_OVERRIDE: SoundTsOxlintOverride = Object.freeze({
  files: Object.freeze(["**/*.sound.ts"]),
  rules: Object.freeze({
    "no-unused-vars": Object.freeze([
      "error",
      Object.freeze({
        varsIgnorePattern: SOUND_TS_UNUSED_VARS_IGNORE_PATTERN,
        argsIgnorePattern: "^_",
      }),
    ]),
    "typescript/no-unused-vars": Object.freeze([
      "error",
      Object.freeze({
        varsIgnorePattern: SOUND_TS_UNUSED_VARS_IGNORE_PATTERN,
        argsIgnorePattern: "^_",
      }),
    ]),
    "no-fallthrough": "off",
  }),
});

export default soundTsEslintConfig;
