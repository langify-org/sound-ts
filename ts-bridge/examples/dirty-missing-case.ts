import { matchAdt } from "../src/runtime.ts";

// Passes `tsc --strict` via partial handler object, but rejected by SoundTs for non-exhaustive cases.
export type Status =
  | { readonly tag: "ok"; readonly value: number }
  | { readonly tag: "err"; readonly value: string };

export function badMissingCase(st: Status): number {
  return matchAdt(st, {
    ok: (n) => n,
  });
}
