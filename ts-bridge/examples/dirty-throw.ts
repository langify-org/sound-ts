// Passes `tsc --strict`, but rejected by SoundTs because exceptions are forbidden.
export function badThrow(): number {
  throw new Error("boom");
}
