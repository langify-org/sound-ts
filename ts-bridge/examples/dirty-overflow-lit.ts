// Passes `tsc --strict`, but rejected by SoundTs because `9007199254740992` (`2^53`) loses integer precision in IEEE-754 float64.
export function badOverflowLit(): number {
  return 9007199254740992;
}
