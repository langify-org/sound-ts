// Passes `tsc --strict`, but rejected by SoundTs because `as` casts bypass structural soundness.
export function badCast(): number {
  const obj = (7 as unknown) as { readonly x: number };
  return obj.x;
}
