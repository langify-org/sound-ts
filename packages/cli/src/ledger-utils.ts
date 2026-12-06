// Shared deterministic JSON ledger helpers for `baseline.ts`, `spec-lock.ts`, `snapshot.ts`, and `cli.ts`.

import * as fs from "node:fs";
import * as path from "node:path";

export function compareLex(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0;
}

export function parseLedgerObject(
  rawJson: string,
  kindLabel: string,
  expectedSchemaVersion: number,
  sourceLabel: string,
): Record<string, unknown> {
  let parsed: unknown;
  try {
    parsed = JSON.parse(rawJson);
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    throw new Error(`Invalid ${kindLabel} JSON in '${sourceLabel}': ${msg}`);
  }
  if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
    throw new Error(`Invalid ${kindLabel} '${sourceLabel}': expected a JSON object.`);
  }
  const obj = parsed as Record<string, unknown>;
  if (obj["schemaVersion"] !== expectedSchemaVersion) {
    throw new Error(
      `Unsupported ${kindLabel} schemaVersion in '${sourceLabel}': expected ${expectedSchemaVersion}, got ${String(obj["schemaVersion"])}.`,
    );
  }
  return obj;
}

export function writeLedgerFile(filePath: string, content: string): void {
  const absPath = path.resolve(filePath);
  fs.mkdirSync(path.dirname(absPath), { recursive: true });
  fs.writeFileSync(absPath, content, "utf8");
}
