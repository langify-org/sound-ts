// Passes `tsc --strict`, but rejected by SoundTs because unbounded recursion breaks termination.
export function badRec(n: number): number {
  if (n < 1) {
    return 0;
  }
  return badRec(n - 1) + 1;
}
