// Passes `tsc --strict`, but rejected by SoundTs because unguarded 53-bit `number` arithmetic can silently overflow.
export function badUncheckedArith(a: number, b: number): number {
  return a + b;
}
