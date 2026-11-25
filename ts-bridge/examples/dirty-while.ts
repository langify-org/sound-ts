// Passes `tsc --strict`, but rejected by SoundTs because unbounded `while` may diverge.
export function badWhile(): void {
  while (true) {}
}
