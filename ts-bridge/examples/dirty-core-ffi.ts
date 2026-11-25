import { type Effect, defineFfi, effectSucceed, ffiCall } from "../src/runtime.ts";

const fetchCountFfi = defineFfi("fetchCount", (_key: string): Effect<number, string> =>
  effectSucceed(1),
);

// Passes `tsc --strict`, but rejected by SoundTs because Pure Core (without `@layer shell`) cannot call FFI.
export function badCoreFfi(key: string): Effect<number, string> {
  return ffiCall(fetchCountFfi, key);
}
