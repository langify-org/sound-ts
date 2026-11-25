// Passes `tsc --strict`, but rejected by SoundTs because direct ambient global I/O violates purity.
export function badGlobal(): number {
  return Date.now();
}
