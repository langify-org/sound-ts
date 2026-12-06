// Human-Readable Pretty-Printer for Layer-2 Canonical Spec IR
// Decodes the exact canonical strings emitted by `SoundTs.Verify.FiberLock` (`canonicalTerm`,
// `canonicalRefOf`) and `SoundTs.Cli.Manifest` (`canonicalDataTy`, `canonicalFnSig`,
// `canonicalExportSig`) so `E_FIBER_DRIFT` displays exact Before -> After diffs directly
// from the hashed `CanonicalModSpec` without changing `schemaVersion: 1` or the lock hash.

export interface TermPrettyContext {
  readonly bindNames?: readonly string[];
  readonly depExports?: readonly (readonly [string, readonly string[]])[];
  readonly impBase?: number;
}

export interface ProjectPrettyContext {
  readonly modExports?: ReadonlyMap<string, readonly string[]>;
  readonly modDeps?: ReadonlyMap<string, readonly string[]>;
}

class ParseFail extends Error {
  constructor(msg: string) {
    super(msg);
  }
}

class Cursor {
  readonly src: string;
  pos: number;

  constructor(src: string) {
    this.src = src;
    this.pos = 0;
  }

  eof(): boolean {
    return this.pos >= this.src.length;
  }

  peek(): string {
    return this.src[this.pos] ?? "";
  }

  startsWith(s: string): boolean {
    return this.src.startsWith(s, this.pos);
  }

  consume(s: string): boolean {
    if (this.startsWith(s)) {
      this.pos += s.length;
      return true;
    }
    return false;
  }

  expect(s: string): void {
    if (!this.consume(s)) {
      throw new ParseFail(`Expected '${s}' at offset ${this.pos}`);
    }
  }

  readInt(): string {
    const start = this.pos;
    if (this.peek() === "-") this.pos++;
    const digitStart = this.pos;
    while (!this.eof()) {
      const ch = this.src.charCodeAt(this.pos);
      if (ch >= 48 && ch <= 57) this.pos++;
      else break;
    }
    if (this.pos === digitStart) {
      throw new ParseFail(`Expected integer at offset ${start}`);
    }
    return this.src.slice(start, this.pos);
  }

  readQuotedString(): string {
    this.expect('"');
    let out = "";
    while (!this.eof()) {
      const ch = this.src[this.pos]!;
      this.pos++;
      if (ch === '"') return out;
      if (ch === "\\") {
        if (this.eof()) throw new ParseFail("Unterminated escape in string");
        const esc = this.src[this.pos]!;
        this.pos++;
        switch (esc) {
          case '"':
            out += '"';
            break;
          case "\\":
            out += "\\";
            break;
          case "n":
            out += "\n";
            break;
          case "r":
            out += "\r";
            break;
          case "t":
            out += "\t";
            break;
          case "x": {
            const hex = this.src.slice(this.pos, this.pos + 2);
            if (!/^[0-9a-fA-F]{2}$/.test(hex)) throw new ParseFail("Bad \\x escape");
            this.pos += 2;
            out += String.fromCharCode(Number.parseInt(hex, 16));
            break;
          }
          case "u": {
            const hex = this.src.slice(this.pos, this.pos + 4);
            if (!/^[0-9a-fA-F]{4}$/.test(hex)) throw new ParseFail("Bad \\u escape");
            this.pos += 4;
            out += String.fromCharCode(Number.parseInt(hex, 16));
            break;
          }
          default:
            out += esc;
            break;
        }
      } else {
        out += ch;
      }
    }
    throw new ParseFail("Unterminated quoted string");
  }

  readUntil(delim: string): string {
    const idx = this.src.indexOf(delim, this.pos);
    if (idx < 0) throw new ParseFail(`Expected '${delim}'`);
    const slice = this.src.slice(this.pos, idx);
    this.pos = idx;
    return slice;
  }

  readIdent(): string {
    const start = this.pos;
    while (!this.eof()) {
      const ch = this.src.charCodeAt(this.pos);
      const isAlphaNum =
        (ch >= 65 && ch <= 90) ||
        (ch >= 97 && ch <= 122) ||
        (ch >= 48 && ch <= 57) ||
        ch === 95;
      if (isAlphaNum) this.pos++;
      else break;
    }
    if (this.pos === start) {
      throw new ParseFail(`Expected identifier at offset ${start}`);
    }
    return this.src.slice(start, this.pos);
  }
}

function buildDepExportsForMod(
  modName: string,
  projCtx?: ProjectPrettyContext,
): { depNames: readonly string[]; depExports: readonly (readonly [string, readonly string[]])[] } {
  const depNames = projCtx?.modDeps?.get(modName) ?? [];
  const depExports: (readonly [string, readonly string[]])[] = depNames.map((d) => [
    d,
    projCtx?.modExports?.get(d) ?? [],
  ]);
  return { depNames, depExports };
}

// --- 1. Canonical Type / Signature Pretty-Printer ---

function parseCanonicalFields(c: Cursor, stopChar: string): string {
  const fields: string[] = [];
  if (c.peek() !== stopChar) {
    while (true) {
      const k = c.readQuotedString();
      c.expect(":");
      const ty = parseCanonicalDataTy(c);
      fields.push(`${k}: ${ty}`);
      if (!c.consume(",")) break;
    }
  }
  return fields.length === 0 ? "{}" : `{ ${fields.join("; ")} }`;
}

function parseCanonicalBaseTy(c: Cursor): string {
  if (c.consume("str")) return "string";
  if (c.consume("big")) return "bigint";
  if (c.consume("bool")) return "boolean";
  if (c.consume("enum(")) {
    const lits: string[] = [];
    if (c.peek() !== ")") {
      while (true) {
        lits.push(JSON.stringify(c.readQuotedString()));
        if (!c.consume("|")) break;
      }
    }
    c.expect(")");
    return lits.join(" | ");
  }
  if (c.consume("list(")) {
    const elem = parseCanonicalDataTy(c);
    c.expect(")");
    return `List<${elem}>`;
  }
  if (c.consume("brand(")) {
    const tag = c.readQuotedString();
    c.expect(",");
    parseCanonicalBaseTy(c);
    c.expect(")");
    return tag;
  }
  if (c.consume("rec(")) {
    const body = parseCanonicalFields(c, ")");
    c.expect(")");
    return body;
  }
  if (c.consume("union(")) {
    const disc = c.readQuotedString();
    c.expect(",");
    const variants: string[] = [];
    if (c.peek() !== ")") {
      while (true) {
        const tag = c.readQuotedString();
        c.expect(":(");
        const fList: string[] = [`${disc}: ${JSON.stringify(tag)}`];
        if (c.peek() !== ")") {
          while (true) {
            const k = c.readQuotedString();
            c.expect(":");
            const ty = parseCanonicalDataTy(c);
            fList.push(`${k}: ${ty}`);
            if (!c.consume(",")) break;
          }
        }
        c.expect(")");
        variants.push(`{ ${fList.join("; ")} }`);
        if (!c.consume("|")) break;
      }
    }
    c.expect(")");
    return variants.join(" | ");
  }
  throw new ParseFail(`Unknown canonical base type at offset ${c.pos}`);
}

function parseCanonicalDataTy(c: Cursor): string {
  if (c.consume("opt(")) {
    const inner = parseCanonicalBaseTy(c);
    c.expect(")");
    return `${inner} | undefined`;
  }
  return parseCanonicalBaseTy(c);
}

function parseCanonicalFnSig(c: Cursor): { text: string; arity: number } {
  c.expect("fn(");
  const kind = c.readIdent();
  c.expect(",[");
  const params: string[] = [];
  if (c.peek() !== "]") {
    while (true) {
      params.push(parseCanonicalDataTy(c));
      if (!c.consume(",")) break;
    }
  }
  c.expect("],");
  const ret = parseCanonicalDataTy(c);
  c.expect(")");
  const prefix = kind === "boundary" ? "[boundary] " : "";
  return {
    text: `${prefix}(${params.join(", ")}) => ${ret}`,
    arity: params.length,
  };
}

/** Pretty-print a Layer-2 canonical type or signature (`DataTy`, `BaseTy`, `FnSig`, `ExportSig`). */
export function prettyCanonicalType(raw: string): string {
  try {
    const c = new Cursor(raw);
    let out: string;
    if (c.startsWith("fn(")) {
      out = parseCanonicalFnSig(c).text;
    } else if (c.consume("val(")) {
      out = parseCanonicalDataTy(c);
      c.expect(")");
    } else {
      out = parseCanonicalDataTy(c);
    }
    if (!c.eof()) throw new ParseFail("Trailing characters");
    return out;
  } catch {
    return raw;
  }
}

/** Extract parameter arity from a canonical `fn(kind,[T1,T2],R)` signature. */
export function canonicalFnSigArity(sig: string): number {
  try {
    const c = new Cursor(sig);
    const parsed = parseCanonicalFnSig(c);
    if (!c.eof()) return 0;
    return parsed.arity;
  } catch {
    return 0;
  }
}

// --- 2. Canonical Term Pretty-Printer ---

interface ParsedTerm {
  readonly text: string;
  readonly simple: boolean;
  readonly rawBool?: "true" | "false";
  readonly aliasText?: string;
  readonly depChain?: { readonly depOffset: number; readonly sndCount: number };
}

function parseCanonicalTermNode(
  c: Cursor,
  env: readonly string[],
  depth: number,
  impBase: number,
  depExports: readonly (readonly [string, readonly string[]])[],
): ParsedTerm {
  if (c.consume("#")) {
    const idx = Number.parseInt(c.readInt(), 10);
    const name = env[idx] ?? `#${idx}`;
    if (idx >= impBase) {
      return {
        text: name,
        simple: true,
        aliasText: name,
        depChain: { depOffset: idx - impBase, sndCount: 0 },
      };
    }
    return { text: name, simple: true, aliasText: name };
  }
  const tag = c.readIdent();
  switch (tag) {
    case "true":
      return { text: "true", simple: true, rawBool: "true" };
    case "false":
      return { text: "false", simple: true, rawBool: "false" };
    case "unit":
      return { text: "undefined", simple: true };
    case "nil":
      return { text: "[]", simple: true };
    case "int": {
      c.expect("(");
      const n = c.readInt();
      c.expect(")");
      return { text: n, simple: true };
    }
    case "big": {
      c.expect("(");
      const n = c.readInt();
      c.expect(")");
      return { text: `${n}n`, simple: true };
    }
    case "str": {
      c.expect("(");
      const s = c.readQuotedString();
      c.expect(")");
      return { text: JSON.stringify(s), simple: true };
    }
    case "prim1": {
      c.expect("(");
      const op = c.readUntil(",");
      c.expect(",");
      const e = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      return { text: `(${op}${e.text})`, simple: false };
    }
    case "prim2":
    case "pred2": {
      c.expect("(");
      const op = c.readUntil(",");
      c.expect(",");
      const e1 = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const e2 = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      return { text: `(${e1.text} ${op} ${e2.text})`, simple: false };
    }
    case "addInt":
    case "eqInt":
    case "ltInt": {
      c.expect("(");
      const e1 = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const e2 = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      const op = tag === "addInt" ? "+" : tag === "eqInt" ? "===" : "<";
      return { text: `(${e1.text} ${op} ${e2.text})`, simple: false };
    }
    case "pair": {
      c.expect("(");
      const e1 = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const e2 = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      return { text: `(${e1.text}, ${e2.text})`, simple: false };
    }
    case "fst": {
      c.expect("(");
      const e = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      if (e.depChain !== undefined) {
        const depEntry = depExports[e.depChain.depOffset];
        const expName = depEntry?.[1][e.depChain.sndCount];
        if (depEntry !== undefined && expName !== undefined) {
          const qual = `${depEntry[0]}.${expName}`;
          return { text: qual, simple: true, aliasText: qual };
        }
      }
      return { text: `fst(${e.text})`, simple: true };
    }
    case "snd": {
      c.expect("(");
      const e = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      if (e.depChain !== undefined) {
        return {
          text: `snd(${e.text})`,
          simple: false,
          depChain: { depOffset: e.depChain.depOffset, sndCount: e.depChain.sndCount + 1 },
        };
      }
      return { text: `snd(${e.text})`, simple: false };
    }
    case "inl":
    case "inr": {
      c.expect("(");
      const e = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      return { text: `${tag}(${e.text})`, simple: false };
    }
    case "caseSum": {
      c.expect("(");
      const e = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const vl = `x${depth}`;
      const vr = `y${depth}`;
      const l = parseCanonicalTermNode(c, [vl, ...env], depth + 1, impBase + 1, depExports);
      c.expect(",");
      const r = parseCanonicalTermNode(c, [vr, ...env], depth + 1, impBase + 1, depExports);
      c.expect(")");
      return { text: `match(${e.text}, ${vl} => ${l.text}, ${vr} => ${r.text})`, simple: false };
    }
    case "cons": {
      c.expect("(");
      const h = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const t = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      return { text: `[${h.text} :: ${t.text}]`, simple: false };
    }
    case "foldr": {
      c.expect("(");
      const s = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const z = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const xs = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      return { text: `foldr(${xs.text}, ${z.text}, ${s.text})`, simple: false };
    }
    case "lam": {
      c.expect("(");
      const v = `v${depth}`;
      const body = parseCanonicalTermNode(c, [v, ...env], depth + 1, impBase + 1, depExports);
      c.expect(")");
      return { text: `(${v} => ${body.text})`, simple: false };
    }
    case "let": {
      c.expect("(");
      const rhs = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      if (rhs.aliasText !== undefined) {
        const body = parseCanonicalTermNode(c, [rhs.aliasText, ...env], depth, impBase + 1, depExports);
        c.expect(")");
        return body;
      }
      const v = `v${depth}`;
      const body = parseCanonicalTermNode(c, [v, ...env], depth + 1, impBase + 1, depExports);
      c.expect(")");
      return { text: `(let ${v} = ${rhs.text} in ${body.text})`, simple: false };
    }
    case "app": {
      c.expect("(");
      const f = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const a = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      return { text: f.simple ? `${f.text}(${a.text})` : `(${f.text})(${a.text})`, simple: true };
    }
    case "ite": {
      c.expect("(");
      const cond = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const t = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(",");
      const f = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      if (t.rawBool === "false" && f.rawBool === "true") {
        return { text: `(!${cond.text})`, simple: false };
      }
      if (f.rawBool === "false") {
        return { text: `(${cond.text} && ${t.text})`, simple: false };
      }
      if (t.rawBool === "true") {
        return { text: `(${cond.text} || ${f.text})`, simple: false };
      }
      return { text: `(${cond.text} ? ${t.text} : ${f.text})`, simple: false };
    }
    case "wrap":
    case "unwrap": {
      c.expect("(");
      const brandTag = c.readQuotedString();
      c.expect(",");
      const e = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      return { text: `${tag}(${brandTag}, ${e.text})`, simple: false };
    }
    case "trySeal": {
      c.expect("(");
      const brandTag = c.readQuotedString();
      c.expect(",");
      const p = parseCanonicalTermNode(c, ["v"], 0, 1, []);
      c.expect(",");
      const e = parseCanonicalTermNode(c, env, depth, impBase, depExports);
      c.expect(")");
      return { text: `trySeal(${brandTag}, ${e.text} | ${p.text})`, simple: false };
    }
    default:
      throw new ParseFail(`Unknown canonical term constructor '${tag}'`);
  }
}

/** Pretty-print a Layer-2 canonical de Bruijn `Residual.Term` string (`reqIr`, `ensIr`, `specReferencedExports`). */
export function prettyCanonicalTerm(raw: string, ctx?: TermPrettyContext): string {
  try {
    const c = new Cursor(raw);
    const bindNames = ctx?.bindNames ?? [];
    const depExports = ctx?.depExports ?? [];
    const impBase = ctx?.impBase ?? bindNames.length;
    const node = parseCanonicalTermNode(c, bindNames, 0, impBase, depExports);
    if (!c.eof()) throw new ParseFail("Trailing characters");
    return node.text;
  } catch {
    return raw;
  }
}

// --- 3. Canonical `RefOf` Pretty-Printer ---

function parsePredList(c: Cursor, projCtx?: ProjectPrettyContext): string[] {
  c.expect("[");
  const preds: string[] = [];
  if (c.peek() !== "]") {
    while (true) {
      c.expect("pred(");
      const predMod = c.readQuotedString();
      c.expect(",");
      const predName = c.readQuotedString();
      c.expect(",");
      const { depNames, depExports } = buildDepExportsForMod(predMod, projCtx);
      const term = parseCanonicalTermNode(c, ["v", ...depNames], 0, 1, depExports);
      c.expect(")");
      preds.push(`${predMod}.${predName}: ${term.text}`);
      if (!c.consume(",")) break;
    }
  }
  c.expect("]");
  return preds;
}

function attachPreds(base: string, preds: readonly string[]): string {
  return preds.length === 0 ? base : `${base} refined by [${preds.join("; ")}]`;
}

function parseRefBase(c: Cursor, projCtx?: ProjectPrettyContext): string {
  if (c.consume("str")) {
    return attachPreds("string", parsePredList(c, projCtx));
  }
  if (c.consume("big")) {
    return attachPreds("bigint", parsePredList(c, projCtx));
  }
  if (c.consume("bool")) {
    return attachPreds("boolean", parsePredList(c, projCtx));
  }
  if (c.consume("enum(")) {
    const lits: string[] = [];
    if (c.peek() !== ")") {
      while (true) {
        lits.push(JSON.stringify(c.readQuotedString()));
        if (!c.consume("|")) break;
      }
    }
    c.expect(")");
    return attachPreds(lits.join(" | "), parsePredList(c, projCtx));
  }
  if (c.consume("list(")) {
    const elem = parseRefOpt(c, projCtx);
    c.expect(")");
    return attachPreds(`List<${elem}>`, parsePredList(c, projCtx));
  }
  if (c.consume("brand(")) {
    const tag = c.readQuotedString();
    c.expect(",");
    const inner = parseRefBase(c, projCtx);
    c.expect(")");
    const preds = parsePredList(c, projCtx);
    const hasInnerRef = inner.includes(" refined by [");
    const label = hasInnerRef ? `${tag}<${inner}>` : tag;
    return attachPreds(label, preds);
  }
  if (c.consume("rec(")) {
    const fields: string[] = [];
    if (c.peek() !== ")") {
      while (true) {
        const k = c.readQuotedString();
        c.expect(":");
        const ty = parseRefOpt(c, projCtx);
        fields.push(`${k}: ${ty}`);
        if (!c.consume(",")) break;
      }
    }
    c.expect(")");
    const recText = fields.length === 0 ? "{}" : `{ ${fields.join("; ")} }`;
    return attachPreds(recText, parsePredList(c, projCtx));
  }
  if (c.consume("union(")) {
    const disc = c.readQuotedString();
    c.expect(",");
    const variants: string[] = [];
    if (c.peek() !== ")") {
      while (true) {
        const tag = c.readQuotedString();
        c.expect(":(");
        const fList: string[] = [`${disc}: ${JSON.stringify(tag)}`];
        if (c.peek() !== ")") {
          while (true) {
            const k = c.readQuotedString();
            c.expect(":");
            const ty = parseRefOpt(c, projCtx);
            fList.push(`${k}: ${ty}`);
            if (!c.consume(",")) break;
          }
        }
        c.expect(")");
        variants.push(`{ ${fList.join("; ")} }`);
        if (!c.consume("|")) break;
      }
    }
    c.expect(")");
    return attachPreds(variants.join(" | "), parsePredList(c, projCtx));
  }
  throw new ParseFail(`Unknown canonical RefBase at offset ${c.pos}`);
}

function parseRefOpt(c: Cursor, projCtx?: ProjectPrettyContext): string {
  if (c.consume("opt(")) {
    const inner = parseRefBase(c, projCtx);
    c.expect(")");
    const preds = parsePredList(c, projCtx);
    return attachPreds(`${inner} | undefined`, preds);
  }
  if (c.consume("(")) {
    const inner = parseRefBase(c, projCtx);
    c.expect(")");
    const preds = parsePredList(c, projCtx);
    return attachPreds(inner, preds);
  }
  return parseRefBase(c, projCtx);
}

/** Pretty-print a Layer-2 canonical `RefOf` string (`paramRefsIr[i]`, `retRefIr`). */
export function prettyCanonicalRef(raw: string, projCtx?: ProjectPrettyContext): string {
  try {
    const c = new Cursor(raw);
    const out = parseRefOpt(c, projCtx);
    if (!c.eof()) throw new ParseFail("Trailing characters");
    return out;
  } catch {
    return raw;
  }
}

// --- 4. List Diff & Formatting Helpers ---

export interface StringListDiff {
  readonly added: readonly string[];
  readonly removed: readonly string[];
}

export function diffStringList(
  locked: readonly string[],
  actual: readonly string[],
): StringListDiff {
  const lockedSet = new Set(locked);
  const actualSet = new Set(actual);
  return {
    added: actual.filter((x) => !lockedSet.has(x)),
    removed: locked.filter((x) => !actualSet.has(x)),
  };
}

export function formatStringListChange(
  locked: readonly string[],
  actual: readonly string[],
): string {
  const fmt = (xs: readonly string[]) => `[${xs.map((x) => JSON.stringify(x)).join(", ")}]`;
  const { added, removed } = diffStringList(locked, actual);
  const deltaParts: string[] = [];
  if (added.length > 0) deltaParts.push(`+${fmt(added)}`);
  if (removed.length > 0) deltaParts.push(`-${fmt(removed)}`);
  const delta = deltaParts.length > 0 ? ` (${deltaParts.join(", ")})` : "";
  return `${fmt(locked)} -> ${fmt(actual)}${delta}`;
}

export function truncateSpecDiff(text: string, maxLen = 240): string {
  return text.length <= maxLen ? text : `${text.slice(0, maxLen - 3)}...`;
}

/** Truncate a (locked, actual) pair while guaranteeing their first point of divergence stays visible. */
export function truncateDiffPair(
  locked: string,
  actual: string,
  maxLen = 240,
): { readonly locked: string; readonly actual: string } {
  if (locked.length <= maxLen && actual.length <= maxLen) {
    return { locked, actual };
  }
  const minLen = Math.min(locked.length, actual.length);
  let diffAt = 0;
  while (diffAt < minLen && locked[diffAt] === actual[diffAt]) {
    diffAt++;
  }
  if (diffAt < maxLen - 48) {
    return {
      locked: truncateSpecDiff(locked, maxLen),
      actual: truncateSpecDiff(actual, maxLen),
    };
  }
  const start = Math.max(0, diffAt - 48);
  const windowLen = maxLen - 6;
  const sliceWin = (s: string): string => {
    const end = start + windowLen;
    const prefix = start > 0 ? "..." : "";
    const suffix = end < s.length ? "..." : "";
    return `${prefix}${s.slice(start, end)}${suffix}`;
  };
  return { locked: sliceWin(locked), actual: sliceWin(actual) };
}
