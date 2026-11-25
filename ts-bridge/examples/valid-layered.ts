import {
  type Brand,
  type Effect,
  type Result,
  brandUnwrap,
  defineFfi,
  defineSchema,
  effectBind,
  effectCatch,
  effectFail,
  effectSucceed,
  ffiCall,
  matchResult,
  safeMul,
  schemaDecode,
} from "../src/runtime.ts";

export type PositiveInt = Brand<"PositiveInt", number>;

export const PositiveIntSchema = defineSchema("PositiveInt", (n: number) => n > 0);

const fetchCountFfi = defineFfi("fetchCount", (key: string): Effect<number, string> =>
  key === "valid" ? effectSucceed(5) : effectFail("ffi_io_error"),
);

const saveAuditFfi = defineFfi("saveAudit", (_msg: string): Effect<void, string> =>
  effectSucceed(undefined),
);

export function parsePositive(raw: number): Result<PositiveInt, string> {
  return schemaDecode(PositiveIntSchema, raw);
}

export function unwrapDoublePos(p: PositiveInt): number {
  const raw: number = brandUnwrap(p);
  return matchResult(safeMul(raw, 2), (v) => v, (_e) => 0);
}

/** @layer shell */
export function syncPositiveCount(key: string): Effect<number, string> {
  return effectBind(ffiCall(fetchCountFfi, key), (rawCount) =>
    matchResult(
      parsePositive(rawCount),
      (p) =>
        effectBind(ffiCall(saveAuditFfi, "ok"), (_audit) =>
          effectSucceed(unwrapDoublePos(p)),
        ),
      (e) => effectFail(e),
    ),
  );
}

/** @layer shell */
export function syncPositiveSafe(key: string): Effect<number, string> {
  return effectCatch(syncPositiveCount(key), (_errMsg) => effectSucceed(0));
}
