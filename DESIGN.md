# SoundTS 設計ノート

SoundTS は TypeScript の厳格なサブセット（Mini-TS）の上で、型を命題、実装をその証明として扱う（カリー＝ハワード同型対応）ための仕組みである。人間がコードレビューで読む対象を「型と仕様の界面」だけに絞り、実装の細部を読まずに済むようにすることを目的としている。

開発者や AI は `*.sound.ts` という通常の TypeScript ファイルを書く。`sound-ts` はそこから関数本体の実装を削ぎ落とし、外部に公開される型・条件・法則・外界接続・免除事項だけを抜き出した `*.sig.ts` を自動生成する。

たとえば、次のような `task.sound.ts` を書いたとする。

```ts
import { Effect, Sealed, type Infer } from "sound-ts";
import type { AuthenticatedActor } from "./auth.sound.ts";
import type { DbError, Saved, TaskRepo } from "./repo.sound.ts";

export type OpenTask<Id, Owner> = {
  readonly status: "open";
  readonly id: Id;
  readonly ownerId: Owner;
};
export type ArchivedTask<Id, Owner> = {
  readonly status: "archived";
  readonly id: Id;
  readonly ownerId: Owner;
};

export const AuthorizedTask = Sealed(
  "AuthorizedTask",
  (p: { readonly task: OpenTask<string, string>; readonly actor: AuthenticatedActor }) =>
    p.actor.userId === p.task.ownerId,
);
export type AuthorizedTask = Infer<typeof AuthorizedTask>;

export type ArchiveError =
  | DbError
  | { readonly kind: "not_found" }
  | { readonly kind: "forbidden" }
  | { readonly kind: "already_archived" };

export function toArchived(auth: AuthorizedTask): ArchivedTask<string, string> {
  return { status: "archived", id: auth.task.id, ownerId: auth.task.ownerId };
}

export function archiveTaskById(
  repo: TaskRepo,
  actor: AuthenticatedActor,
  taskId: string,
): Effect<Saved<ArchivedTask<string, string>>, ArchiveError> {
  return Effect.gen(function* () {
    const current = yield* repo.findById(taskId);
    if (current === undefined) {
      return yield* Effect.err({ kind: "not_found" });
    }
    if (current.status === "archived") {
      return yield* Effect.err({ kind: "already_archived" });
    }
    const auth = AuthorizedTask.trySeal({ task: current, actor });
    if (auth === undefined) {
      return yield* Effect.err({ kind: "forbidden" });
    }
    const next = toArchived(auth);
    return yield* repo.save(next);
  });
}
```

ここから自動生成される `task.sig.ts` は次のようになる。`Effect.gen` 内の細かい分岐や手順はすべて消え、公開される型・条件・関数シグネチャだけが残る。参照先の型インポートも `*.sig.ts` に書き換えられ、界面だけで型が閉じる。

```ts
// Auto-generated SoundTS Signature — DO NOT EDIT MANUALLY
// [T] none (trySeal / types only)
// [E] none
// [W] none
import { type Effect, Sealed, type Infer } from "sound-ts";
import type { AuthenticatedActor } from "./auth.sig.ts";
import type { DbError, Saved, TaskRepo } from "./repo.sig.ts";

export type OpenTask<Id, Owner> = {
  readonly status: "open";
  readonly id: Id;
  readonly ownerId: Owner;
};
export type ArchivedTask<Id, Owner> = {
  readonly status: "archived";
  readonly id: Id;
  readonly ownerId: Owner;
};

export const AuthorizedTask = Sealed(
  "AuthorizedTask",
  (p: { readonly task: OpenTask<string, string>; readonly actor: AuthenticatedActor }) =>
    p.actor.userId === p.task.ownerId,
);
export type AuthorizedTask = Infer<typeof AuthorizedTask>;

export type ArchiveError =
  | DbError
  | { readonly kind: "not_found" }
  | { readonly kind: "forbidden" }
  | { readonly kind: "already_archived" };

export declare function toArchived(auth: AuthorizedTask): ArchivedTask<string, string>;

export declare function archiveTaskById(
  repo: TaskRepo,
  actor: AuthenticatedActor,
  taskId: string,
): Effect<Saved<ArchivedTask<string, string>>, ArchiveError>;
```

`*.sound.ts` も `*.sig.ts` も標準の TypeScript であり、`tsc --strict`（`noUncheckedIndexedAccess`、`exactOptionalPropertyTypes`、`allowImportingTsExtensions`、`erasableSyntaxOnly` を有効化）やエディタの補完がそのまま効き、通常の `.ts` ファイルからそのまま `import` して Node.js 26 (LTS) やブラウザで実行できる。

運用面では、GitHub の `CODEOWNERS` でリポジトリ全体（`*`）をデフォルトで人間レビュー必須にしたうえで、`*.sound.ts` だけをレビュー免除にする（`*.sig.ts` だけを指定すると、生 JS のアダプタ `*.raw.ts` や起動用 `.ts`、`package.json`、CI 設定が無審査で書き換えられてしまうため）。あわせて CI で `sound-ts check` 後に `*.sig.ts` に未反映差分がないことを強制すれば、内部リファクタリングのように `*.sig.ts` が変わらない変更だけを安全に自動マージできる。

ちなみに拡張子を `.d.ts` や `.spec.ts` にしていないのは、`.d.ts` にすると `tsc` の制約で `AuthorizedTask` のような条件式を書けなくなり、`.spec.ts` にするとテストランナーと衝突するためである。


## 設計原則（現時点の判断基準）

仕様の細部や実装方針で迷ったときは、現時点の判断基準として次の 4 点を優先する（今後の実運用で適合しない場面が出た場合は見直す）。

1. 検査器の単純さ（TCB の小ささ）を構文の利便性より優先する：書き手に少し明示的な記述を求める代わりに、チェッカーがデータフロー解析などの複雑な例外処理を持たず、局所的・構文的なルールだけで検査できる方を選ぶ。
2. 冗長な書き方を増やさず、最小の直交プリミティブに絞る：表現力が落ちない限り、同じことを別構文で書ける糖衣や例外を足さない。
3. 証明済み・実績済みの仕組みに寄せ、二重実装しない（TS コードを極小化する）：型検査と不変性の多くは `tsc --strict` に委ね、コンパイラの意味判断・解析核は Lean 4 の証明済みバイナリを直接呼ぶ。TypeScript で書くコードは最小限に抑える。
4. 暗黙の自動補完より、明示的な境界を優先する：非 `export` の自動コピーや暗黙の権限付与をせず、`export`・`Sealed` 能力分離・`*.sig.ts`・`sound-ts axioms` のようにコードと界面から境界が直接読める形にする。


## 全体構成：3 層アーキテクチャ（Lean 検証核中心・TS 資産活用）

SoundTS は TypeScript の型チェッカーを Lean で丸ごと作り直すことはしない。代わりに、役割と信頼境界を 3 層に分離し（`formal/SoundTs/LayeredArchitecture.lean` で機械証明済み）、TypeScript 側の TCB（信頼計算基盤）を極限まで小さく保つ。

- **Layer 0（検証 TCB 核：`formal/` → `sound-ts-kernel` ＋ `tsc --strict` ＋ `verifySigGate`）**
  「この Mini-TS サブセットの規則に従えば、必ず停止して未捕捉例外が起きず、5 基底 `Effect`・パラメトリシティ・モジュール境界隔離が成り立つ」という言語核の健全性を Lean 4 で `sorry` なしに証明する。実行時バイナリ `sound-ts-kernel` は、宣言的ホワイトリスト文法仕様（`MiniTsSpec.lean`、`sound-ts grammar` で一覧表示可能）に基づく閉じた Elaboration（生の `Json` AST → 7 コンストラクタ `CoreTerm`＋統一 `MiniTy`）、推移的 `[T]/[E]/[W]` 信頼前提と `externalStamps` の認定、局所等価ミュータント判定、および `Effect` 差分オラクルを担う。TS 側は `bridge.ts`（汎用 `dumpNode`＋`typeTable` 機械ダンプ）、`verifySigGate`＋`verifySigEquivalenceInMemory`（Layer 2 生成物の検証ゲート）、および最小ランタイム核（`runtime.ts`）のみを置く。
- **Layer 1（モジュール式健全ソルバ：証明付き `[T]` 削減器）**
  Layer 0 の上で `[T]`（テスト仮定）を安全に 0 へ減らす証明付き放電器（`SoundDischarger`）を独立モジュールとして積み上げる。現在は 53-bit 区間解析（`IntervalSoundness.lean`）、有限ドメイン網羅判定（`FiniteExhaustive.lean`）、無述語不透明 `Sealed(name)` の自動放電（`LayeredArchitecture.lean`）を備え、新しいソルバを足すほど `[T]` は単調減少する。
- **Layer 2（非信頼 TS 生成層：`packages/sound-ts/src/siggen.ts` ＋ Phase 3 ランナー）**
  `*.sig.ts` の文字列生成のような TS 資産の活用が向く生成処理は Lean TCB から完全に追い出し、TypeScript Compiler API を使う非信頼の Layer 2 へ置く。Layer 2 がどれほど敵対的な出力を返しても、Layer 0 の `verifySigGate`（Lean 認定 `[T]/[E]/[W]` ヘッダ・`__External_*` 刻印・公開型網羅・`.raw.ts` 非漏洩）と `tsc --strict` の双方向一致検査（`verifySigEquivalenceInMemory`）を通らない限り絶対に受理されない（`adversarial_layer2_blocked_by_gate`）。

その上に、自動 PBT＋自動ミューテーション検証（`[T]` が残った関数のみ対象）と人間レビュー（`*.sig.ts` の仕様妥当性 S の確認）を重ねる。

V8 最小ランタイム核（`runtime.ts`）は Node.js 上でアプリが直接 `import` して実行する `Sealed`・`IntRange`（`Decoder` 兼用・公開ブランドに `.seal` なし）・`Arr`（純粋パラメトリック配列ヘルパ）・単一パス `Decode`（WeakMap 隠蔽 `SchemaAst`＋単一インタプリタ）・5 基底 `Effect`（Lean の `EffectProg` と 1 対 1 対応する WeakMap 隠蔽 `EffectAst`＋単一インタプリタ）・`external`・`deepEqual`・`repeat` のみを持つ。5 基底 `Effect` の挙動は CI で Lean の状態機械オラクルと差分テストする。


## Mini-TS：なぜ普通の TypeScript では型が証明にならないのか

通常の TypeScript では、関数に `(a: A) => B` という型が付いていても、`A` から `B` を導く証明にはならない。例外を `throw` したり、無限ループに入ったり、`as` や `any` で型を偽装したり、渡されたオブジェクトを後から書き換えたりできるからである。特に `throw` や無限ループは任意の場所で `never` 型を作れるため、論理としては矛盾からあらゆる命題を導けてしまう状態にある。

さらに、ソースコード上に `any` や `as` を 1 文字も書かなくても、`tsc --strict` には標準ライブラリや部分型規則に由来する型破壊の抜け道が残っている。そこで SoundTS はブラックリストで危険構文を列挙するのではなく、**Lean 側の宣言的ホワイトリスト（`MiniTsSpec.lean` → `Elaborate.lean`）で「受け入れる構文・型・スコープだけを受理し、それ以外はすべて fail-closed で拒否する」方式** を採る。その結果、`*.sound.ts` では次が漏れなく遮断される。

- 明示的・暗黙的な型回避：`any`、`as`、旧式キャスト `<T>x`、非 null アサーション `x!`、ユーザー定義型ガード `x is T`、関数オーバーロード宣言、許可スコープ外の `lib.d.ts`・アンビエント API（`Array.isArray`、`JSON.parse`、`Function`、`Object.*`、`Math.random`、`Date`、`Map`/`Set`、`Promise`、`eval`、`fetch`、`globalThis` 等）、プロトタイプ／リフレクションプロパティ（`.constructor`、`.call`、`__proto__`、`.toString` 等）、オブジェクトリテラルの `__proto__` 指定、および宣言済み `ownProps` にない任意プロパティ参照はすべて fail-closed で拒否される。さらに Lean 側 `TsType.lean` の統一 `MiniTy` 解析（`typeTable` → 閉じた型代数、深さ超過は fail-closed `depthCutoff`）により、プリミティブ／配列／関数／ブランドをオブジェクト型（例：`{ readonly toFixed: ... }`、`{ readonly includes: ... }`）へアップキャストする構造的抜け道や、`external` 経由での `any`／ミュータブル型／標準ライブラリクラス注入も遮断する。
- 厳格な一方向 `import` 境界：名前付き `import` のみ許可し、`export ... from` 再エクスポートは禁止する。型 `import` は `sound-ts` と `*.sound.ts` のみ許可（`*.raw.ts`・`*.sig.ts` からの `import type` は未検査型・`any` 混入を防ぐため禁止し、共有型は `*.sound.ts` 側で定義する）。値 `import` は `sound-ts`・`*.sound.ts`・`*.raw.ts`（トップレベル `external({ fn })` 内専用）のみに限定する。
- 非停止・TDZ・例外：未捕捉の `throw`、すべての反復構文（`for` / `for...of` / `for...in` / `while` / `do...while` — 反復は `readonly T[]` の純粋パラメトリック全域メソッドと `repeat` のみに限定する）、モジュール内の**定義前参照（define-before-use）**（値・型・および型パラメータ制約 `<T extends C>` に統一適用することで、一般再帰・相互再帰・`const` アロー再帰・`law`/`Sealed` 再帰・トップレベル TDZ・モジュール内再帰型・F-bounded 循環 `Omega` を構造的に一掃）、およびモジュール間の循環 `import`。さらに `interface`（宣言マージによる閉世界破壊を排除し `type` に統一）、`switch`/`break`、分割代入（`const { a }`, `const [a]` — `x.a` / `tuple[0]` を使用）、テンプレートリテラル（`` `${x}` `` — 文字列 `+` を使用）、配列/文字列メソッドの単体切り出し（`const f = s.slice`）、値検査系・`Array.isArray` 検査系・例外送出系配列メソッド（`.includes` / `.indexOf` / `.join` / `.toSorted` / `.concat` / `.flat` / `.flatMap` / 初期値なし 1 引数 `.reduce` / `.reduceRight` / `.with` — `concat`/`flat`/`flatMap` は純粋パラメトリック関数 `Arr.concat` / `Arr.flat` / `Arr.flatMap` を使用し、2 引数 `.reduce(fn, init)` は全域のため許可）、`AbortSignal` 型、動的タプル添字 `tuple[i]` も遮断する。
- 状態変化・暗黙変換・リフレクション：`let` / `var` や再代入、`readonly` のないオブジェクト型・配列型・タプル型（`*.sound.ts` ではすべてのプロパティ・配列・タプルに `readonly` を必須とし、未注釈 `export const` のミュータブル配列・ネスト配列推論も `MiniTy` で遮断する）、`class`・`enum`・`async`/`await`・`new`・`this`・getter/setter・`/g`/`/y` 正規表現・`try`/`catch`/`finally`・実行時リフレクション（`typeof`、`in` 等）、非 `boolean` 条件の truthiness 変換（`!` / `&&` / `||` / `if` / `?:` および `.filter`/`.some`/`.every`/`.find`/`.findIndex`・`Sealed` 述語・`law` のコールバック戻り値）、`+` の暗黙文字列変換（`"" + T` / `"" + obj` / `"" + num` を遮断し同型 `number`/`string`/`bigint` のみ許可）、および型パラメータに対する `===` / `!==` / `+` / `deepEqual`（パラメトリシティ違反、`deepEqual` の別名化や括弧ラップも禁止）を遮断する。また `Effect` と `Decoder` の内部表現はランタイムの非公開 `WeakMap` に完全に隠蔽する。
- 構造的部分型の抜け道：オブジェクト辞書に対する任意文字列の添字参照、オプショナルプロパティ・オプショナル引数 `?` およびデフォルト引数（`T | undefined` に統一し幅部分型経由の別型混入を遮断）、およびメソッド記法 `{ fn(x: T): void }` の双変性（関数プロパティ記法 `readonly fn: (x: T) => void` に限定する）。なお生の `ReadonlyMap` / `ReadonlySet` は任意型キーによる参照等価・パラメトリシティ破壊を避けるため組み込みから除外し、必要時に `@sound-ts/std` で `string` キー限定の不変 `StringMap<V>` として提供する。
- 界面抽出とブランド保護：`*.sig.ts` に残る公開型・関数シグネチャ・`Sealed` 述語・`law` は公開スコープ（`export` 済み＋`import` 済み＋引数）のみで名前解決し、非 `export` 型の漏洩を遮断する。また `*.sig.ts` の先頭ヘッダに推移的な `[T]/[E]/[W]` 信頼前提を出力し、下位モジュールの `[T]`/`[E]` 変更も上位 `*.sig.ts` の `CODEOWNERS` レビュー差分で確実に露出させる（Layer 2 生成物のヘッダ・`__External_*` 刻印・公開型網羅は Layer 0 `verifySigGate` が強制する）。`Sealed` / `IntRange` の宣言はモジュールトップレベルかつプロジェクト全体で一意なブランド名に限定し、公開ブランドオブジェクトから `.seal` を完全に除去する（無検査封印は宣言モジュール内限定の静的フォーム `Sealed.seal(Brand, expr)` と静的区間証明つきの `IntRange.seal(Brand, expr)` のみに統一し、外側 `.ts` では `Sealed` / `IntRange` の `import` と `"sound-ts"` からの再エクスポート自体を禁止する）。

これらを塞いだ Mini-TS の上で `tsc --strict` を通すことで、純粋関数が有限ステップで停止し、型通りの値を返す全域関数として振る舞う前提を整える。


## 型で仕様を表す

専用の証明構文や複雑な型パズルは持ち込まず、TypeScript 標準の型設計で仕様を表現する。

### 有限状態・非空配列・パラメトリシティ

有限個の状態や非空のデータ構造は、ユニオン型やタプル型でそのまま定義する。たとえばアーカイブ可能なタスクを `OpenTask | InProgressTask | DoneTask` と定義しておけば、アーカイブ済みのタスクを渡すコードは通常の `if` で絞り込まない限り型エラーになる。空でない配列も `readonly [T, ...T[]]` と書くだけで表現できる。

これにジェネリクスを組み合わせると、型シグネチャだけで不変性が保証されるケースが増える（パラメトリシティ）。たとえば次のような関数では、Mini-TS の制約により関数内部から型パラメータ `Id` と `Owner` の中身を検査したり新しい値を作ったりする手段がないため、`id` と `ownerId` を別値にすり替える実装は書けない。

```ts
export function renameTask<Id, Owner>(
  task: OpenTask<Id, Owner> & { readonly title: string },
  title: string,
): OpenTask<Id, Owner> & { readonly title: string } {
  return { status: "open", id: task.id, ownerId: task.ownerId, title };
}
```

### 複数の値にまたがる条件

Lean のような依存型言語では「第 1 引数の `task.ownerId` と第 2 引数の `actorId` が等しい」という証人を別引数で渡せるが、依存型のない TypeScript で `task` と `proof` を別引数に分けると、別タスクの証人を横から渡せてしまい認可が壊れる。SoundTS では、複数の値にまたがる条件を次のどちらかの素直なパターンで書く。

- ペアごと `Sealed` に束ねる：冒頭の `AuthorizedTask` のように、操作対象 `task` と認証済み操作者 `actor` を 1 つの `Sealed` オブジェクトに封印する。`toArchived` はその箱の中の `auth.task` だけを受け取るため、別タスクの証人流用が型レベルで起きない。また `actor` に認証ミドルウェア由来の `AuthenticatedActor` 型を当てておけば、`task.ownerId` を `actor` 欄にすり替えるミスも `tsc` で止まる。
- 1 関数にまとめて `Result` / `Effect` を返す：認可チェックと状態遷移を 1 つの関数にまとめ、条件を満たさない場合は `err({ kind: "forbidden" })` を返す。
- 呼び忘れを防ぎたい副作用は戻り値型で強制する：冒頭の `archiveTaskById` のように、`repo.save` が `void` ではなく `Saved<ArchivedTask<...>>` を返し、ワークフローの戻り値型にもそれを要求しておけば、`repo.save(next)` を消し忘れるバグは `tsc` だけでコンパイルエラーになる。

### 数値と 53-bit 区間算術

数値はラッパーオブジェクトで包まず、実行時は純正の `number`（および `bigint`）のまま扱う。値の範囲を型に紐づけるときは、言語本体が区間を認識する `IntRange(name, min, max)` でブランド付き区間型を定義する。

```ts
import { IntRange, type Infer } from "sound-ts";

export const Price = IntRange("Price", 0, 1_000_000);
export type Price = Infer<typeof Price>;

export const Qty = IntRange("Qty", 1, 999);
export type Qty = Infer<typeof Qty>;

export const OrderTotal = IntRange("OrderTotal", 0, 1_000_000_000);
export type OrderTotal = Infer<typeof OrderTotal>;

export function calcTotal(p: Price, q: Qty, fee: Price): OrderTotal {
  return IntRange.seal(OrderTotal, p * q + fee);
}
```

途中の計算式 `p * q + fee` は `safeAdd` や `safeMul` を介さずに通常の `+`・`-`・`*` や三項演算子 `a < b ? a : b` でそのまま書ける。`tsc` 上では `p * q + fee` が素の `number` に戻るため、別の区間型として返す境目やリテラルだけ `IntRange.seal(OrderTotal, ...)` で包む。公開される `OrderTotal` ブランド自体には `.seal` メソッドが存在せず、`*.sound.ts` 内の `IntRange.seal(Brand, expr)` は Lean の区間解析（推論器自体のオーバーフローを防ぐため内部計算は任意精度整数で行う）が「すべての入力に対して最終結果だけでなく途中計算の 1 ステップごとも 53-bit 安全整数範囲（`±(2^53 - 1)`）に収まり、対象型の `[min, max]` 内である」と静的に証明できたときだけコンパイルを通る。

一方、通常の `.ts` ファイルから呼ぶときや、動的な入力値を検証するときは `Price.trySeal(raw)` を使う。`sound-ts check` はプロジェクト全体（通常 `.ts` を含む）を検査して `*.sound.ts` 以外での `Sealed` / `IntRange` の `import`・再エクスポート・呼び出しを禁止し、あわせて実行時の `IntRange.seal` 自体にも範囲＋`Number.isSafeInteger` の保険ガードを置く（`*.sound.ts` からは静的証明により到達不能）。`Price` や `Qty` にはブランドが付いているため、外側の `.ts` から `-999` や `NaN` を渡したり、`Price` と `Qty` を取り違えて渡したりするコードは `tsc` の段階でエラーになる。

`/`・`%`・`**`、暗黙に 32-bit 切り捨てを起こすビット演算子（`|`・`<<` 等）、および `bigint` の除算・剰余・負指数べき乗は `NaN` や `Infinity` や未捕捉 `RangeError` の原因になるため生演算子を禁止し、標準ライブラリの安全関数を使う。また、配列の `.reduce` による合計のように要素数が静的に非有界な計算や汎用用途に向けて、`@sound-ts/std` に `SafeInt`（`±(2^53 - 1)`）・`SafeNat`・`Int32`・`UInt32` といった定番レンジ型と安全算術関数（`SafeInt.add` 等）を用意する。


## 本体が提供する最小プリミティブ

言語コアを小さく保つため、`sound-ts` パッケージが直接提供する機能は、コンパイラと検証器が特別扱いしなければならないものだけに絞る。

1. `Sealed(name, predicate?)` / `Sealed.seal(Brand, expr)`（単一形式＋宣言モジュール隔離）
   ユニオン型では列挙できない条件（`n !== 0`、`actor.userId === task.ownerId`、ソート済み配列など）や「特定モジュールを通過した事実」（`AuthenticatedActor`、`Saved<T>`）に偽造できない型名を付ける。スプレッド構文 `{ ...proof, ... }` によるブランド偽造を防ぐ非分配の `private` マーカー（`[Extract<T, object>] extends [never]` によりユニオン型でも欠落しない）と、複数の `Sealed` を交差しても `never` に潰れないマップ型ブランドを分離して定義し、実行時にもディープクローン凍結して事後ミューテーション（TOCTOU）を防ぐ。
   公開ブランドオブジェクト自体には `.seal` メソッドを一切持たせず、無検査封印は `IntRange.seal(Brand, expr)` と対称な静的フォーム `Sealed.seal(Brand, expr)` に統一する（`Brand` は同一モジュール内で宣言された未シャドウのローカル `Sealed(...)` 識別子のみ許可し、他モジュールからの `import` や別名化・切り出しを静的禁止する）。
   - `Sealed(name)`（述語なし不透明ブランド `OpaqueBrand<Name>`）: `.trySeal` を持たず、宣言モジュール内から `Sealed.seal(Brand, value)` で単相・ジェネリック両方の値（例：`export type Saved<T> = SealedValue<"Saved", T>`）を封印する。「そのモジュールを通過したこと自体が証明」なので `[T]` ゼロかつ有限ドメイン展開可能。
   - `Sealed(name, predicate)`（述語つきブランド `SealedBrand<Name, T>`）: 公開オブジェクトには実行時検査つきの `.trySeal(x)` のみを持つ（`.trySeal` だけを使う場合は `[T]` ゼロ。例：`AuthorizedTask`）。宣言モジュール内から無検査の `Sealed.seal(Brand, expr)` を実際に呼んだ場合だけ `[T]`（`Brand.seal`）が計上され、自動 PBT・ミューテーション検証の対象になる（例：`sort(xs)` が構築する `SortedList`）。
2. `IntRange(name, min, max)` / `IntRange.seal(Brand, expr)`（兼 `Decoder<IntRangeValue<...>>`）
   `Sealed` のうち整数区間を表す組み込みファクトリであり、そのまま `Decoder` として `Decode.object({ price: Price })` に直接渡せる（`Infer<S>` で `Decoder` / `IntRange` / `Sealed` を統一推論）。公開ブランドには `.trySeal` のみを載せて `.seal` を置かず、`*.sound.ts` 内の `IntRange.seal(Brand, expr)` についてはテスト仮定に頼らず Lean の静的区間解析で範囲内・非オーバーフローを証明する。
3. `Decode`（パラメトリシティ安全な単一パス `Decoder<out T>`）
   `*.sound.ts` 内で `typeof` や `unknown` 検査関数を許すと `<T>(x: T)` から `T <: unknown` 経由でパラメトリシティが崩壊する。そのため `Decoder<out T>` を呼び出し可能メソッドを持たない不透明なトークン（`Decode.string` / `number` / `boolean` / `undefined` / `null` / `literal` / `array` / `object` / `union` / `sealed`、および `IntRange` 自体 — 内部は WeakMap 隠蔽 `SchemaAst`＋単一インタプリタ）として定義し、実行時に単一パスで循環検出・型検証・ディープ凍結を同時に行う。実行経路は `external({ decode })`・具象 `string` 入力の `Decode.parseJson(decoder, text)`・および外側 `.ts` 専用の `runDecoder(decoder, raw)` の 3 つだけに限定する。
4. `law(fn)`
   複数の関数にまたがる約束事（`encode` と `decode` の往復一致、DB に `insert` した直後の `get` など）を宣言するプリミティブ。実行時には何もしないが `*.sig.ts` に出力され、自動検証の判定基準になる（有限ドメイン（要素数 $\le 1024$）なら `[T]` ゼロで網羅検証、それ以外の無限・巨大ドメインなら `[T]` として自動 PBT・ミューテーション検証）。
5. `external`・`runEffect` / `runEffectWithSignal`・5 基底 `Effect<out Ok, out Err>`
   外界との唯一の入出力境界と構造化並行性の核。
6. Mini-TS の禁止構文上ユーザーコードでは書けない基盤プリミティブ
   構造的等価比較の `deepEqual`、配列確保なしに数値回数を回す有界反復 `repeat(n, init, step)`、JS の `Array.isArray` 検査を避けた純粋パラメトリック配列演算 `Arr.concat` / `Arr.flatMap` / `Arr.flat`、および Phase 3/4 で検証時に仮想時間で動かせるタイマー `sleep` / `timeout`。

これら以外の `Option<T>`（ジェネリクスで `Some(undefined)` と `None` が潰れないようタグ付きユニオン `{ kind: "some", value: T } | { kind: "none" }` とする。具象型の `Task | undefined` 自体は普通に使える）、`Result<Ok, Err>`、`SafeInt` 等のレンジ型、`Effect` コンビネータ（`.map`、`.andThen`、`retry`、`Effect.gen`）、HTTP や DB のパッケージはすべてその上の `@sound-ts/std` およびエコシステム側の通常の `*.sound.ts` として実装する。


## 副作用と構造化並行性

生 JavaScript の `Promise` は作った瞬間に副作用が走り出し、失敗時に何が投げられるかも型に現れない。SoundTS では副作用を遅延された値 `Effect<Ok, Err>` として扱う。

生 JavaScript（Node.js 標準 API や既存の npm パッケージ）は、数行の薄い `*.raw.ts` ファイルに置いたうえで `external` を使って取り込む。`external` は次の 3 つをランタイム核で強制する。

- キャンセル協調：呼び出し先の生 JS 関数へ `AbortSignal` を渡し、`race` や `timeout` による中断を外界 I/O へ伝播する。
- 安全な例外捕捉：同期例外と Promise rejection をすべて捕捉し、`Object.create(null)` などが投げられてもクラッシュしない安全なエラー情報 `{ readonly message: string }` に正規化してから `onError` へ渡す。
- 境界サニタイズ：戻り値を `decode` で検査するだけでなくプレーンなデータ構造へ深層再構築し、悪性 getter や `Proxy` が純粋領域へ侵入する経路を遮断する。

`external` を使った箇所は、非 `export` な内部呼び出しも含めてモジュール単位で必ず `*.sig.ts` に `External<Name, Type>` として出力する。また、`Effect` を実際に起動する `runEffect` は外側の起動用 `.ts` ファイル（`server.ts` など）からしか呼べないようにし、戻り値に `Effect` を含まない関数が裏で副作用を起こす経路を塞ぐ。

```ts
// sqlite.sound.ts
import { type Effect, deepEqual, external, law } from "sound-ts";
import { rawGet, rawInsert, withMemoryDb } from "./sqlite.raw.ts";

export type DbError = {
  readonly kind: "duplicate_key" | "io_error";
  readonly message: string;
};

export const insertRow = external({
  name: "sqlite.insertRow",
  fn: rawInsert,
  decode: UnitDecoder,
  onError: (err): DbError => ({ kind: "io_error", message: err.message }),
});

export const getRow = external({
  name: "sqlite.getRow",
  fn: rawGet,
  decode: OptionalStringDecoder,
  onError: (err): DbError => ({ kind: "io_error", message: err.message }),
});

export const insertThenGet = law((key: string, val: string) =>
  withMemoryDb((db) =>
    insertRow(db, key, val)
      .andThen(() => getRow(db, key))
      .map((got) => deepEqual(got, val)),
  ),
);
```

副作用を含むワークフロー（`archiveTaskById` 等）の検証では、言語コアに特殊なモック機構を足すのではなく、DB や外部連携パッケージ側が本番と同じインターフェースを満たすインメモリ実装（SQLite の `:memory:` など）を提供し、試行ごとに独立した環境で `law` を回す。なお、`law` の中だけで使う検証用ドライバは本番パスの `External` 刻印とは区別する（将来的に決済のような冪等でない操作の二重呼び出しを型だけで防ぎたくなった場合は、Lean 側に軽量なアフィン検査 `Once<T>` を追加する余地を残す）。

`Effect` を繋ぐ核のプリミティブは次の 5 つで構成する。

- `pure(result)`: `Result<Ok, Err>` を `Effect` に持ち上げる。
- `fold(eff, onOk, onErr)`: 成功時と失敗時の両方を受け取って次の `Effect` に繋ぐ。
- `all(effects)`: 複数の `Effect` を並行に走らせ、すべて成功すれば結果を集める。いずれかが失敗したら残りをキャンセルし、それぞれの解放処理の完了を待ってから決定的な規則でエラーを返す。
- `race(effects)`: 非空タプル `readonly [Effect<...>, ...Effect<...>[]]` を受け取り、最初に終わった結果を採用して残りをキャンセルし、解放処理の完了を待ってから返す。
- `bracket(acquire, use, release)`: リソースの取得と解放を結びつける。`release` には `use` の終了理由（`ok` / `err` / `cancelled`）を渡し、`race` によるキャンセル中も `release` 自体は中断せずに実行する（ただし `release` 内部の `timeout` 等がハングしないようスコープ付きの割り込み復元を持たせる）。

生の `fork` を入れず `all` と `race` に限定することで、親の関数が終わったときには子の並行処理も解放処理もすべて終わっている性質（構造化並行性）が保たれる。

普段のコードでは、この 5 つの上に用意した `.map()`、`.andThen()`、`retry`、`timeout`、あるいはジェネレータ構文 `Effect.gen(function* () { const x = yield* ... })` を使ってフラットに記述し、検証時には基本の 5 演算へ展開する。`Effect.err<const Err>` でリテラル型のワイドニングを防ぎ、静的チェッカー側で `Effect` 値の未使用（`yield*` の書き忘れ）と `function*` 内の `try ... finally` を禁止する。


## Lean との差分：なぜ PBT とミューテーションテストがあるのか

単純型・ユニオンとタプル（直和と直積）・全域関数（含意）・ジェネリクス（型についての全称）の範囲では、Mini-TS の上で通る `tsc --strict` の型検査は Lean のカリー＝ハワード同型対応と対応する。この範囲で表現された仕様は、テストを一切走らせなくても静的な検査だけで証明が完結する。

Lean と SoundTS の差分が現れるのは、「実行時の値 `x` に依存する型（依存型）」の領域である。Lean では `{ n : Int // n ≠ 0 }` のような部分型（Σ 型）や、`∀ (s : String), decode (encode s) = ok s` のような値についての全称命題（Π 型）を型として直接記述し、人間が帰納法やタクティクを使って証明項を手書きする。一方、標準の TypeScript には依存型も帰納法タクティクもない。

そこで SoundTS では、Lean の部分型 `{ x : T // P x }` を `Sealed(name, P)` に、全称命題 `∀ x, P x` を `law((x) => P(x))` に対応させたうえで、Lean なら人間が帰納法で書くはずだった「証明項」の部分を、裏側の自動 PBT と自動ミューテーション検証に肩代わりさせている。外から見ればテストに見えるが、言語の設計としては「静的検査＋自動反証・改変検査」を合わせた 1 つのコンパイラである。

- 自動 PBT の役割（反例探索）: 型の構造から境界値やランダムな入力 `x` を自動生成し、条件式や `law` が成り立つかを確かめる。`AuthorizedTask` やソート済み配列のように単純ランダム生成では条件を満たしにくい `Sealed` 型には、構築ベースの生成器を併用してテストの空振りを防ぐ。
- 自動ミューテーション検証の役割（原子仮定の裏付けと隠し分岐の排除）: ミューテーション検証は全コードに闇雲にかけるのではなく、「原子仮定（`h_T`・`h_E`・`P`）の信頼性を裏付けるゲート」として配置する。
  - 型・`IntRange`・`trySeal`・ライブラリ合成だけで閉じているコード（アプリの大半）は原子仮定 `h_T` を使わないため、ミューテーション検証自体が不要になる。
  - 基盤側（前提 P・E の裏付け）については、Lean 4 で証明する核自体は数学的証明で担保し、Lean の外側にある TypeScript / V8 の橋渡しコード（AST サブセットチェッカー、`*.sig.ts` 生成器、V8 ランタイム核）はコンパイラ開発 CI の差分テスト・敵対的テストで、下位パッケージ（`@sound-ts/sqlite` 等の `law` や `*.raw.ts`）はパッケージ公開前の CI でミューテーション検証する。アプリ側のユーザーはこれらを再検証しなくて済む。
  - アプリ側で独自に無限ドメインの `law` や `.seal` を書いた狭い箇所（後述の `sound-ts axioms` に `[T]` が出る関数）だけ、検証器が `*.sig.ts` の AST から検査ハーネスを生成し、`*.sound.ts` の実装 AST を 1 箇所ずつ書き換えて流す。もし `if (x === 777777)` のような隠し分岐が混ざっていれば、その改変が生き残るため機械的に検出できる。

### `law` の仮定（前提条件）による空虚なテストの防止

PBT や `law` では、`if (!cond) return true` のようにほとんど成り立たない前提条件を手書きすると、実質 0 件のテストで通過できてしまう。この抜け道を防ぐため、次の 4 ルールを固定する。

1. 原則、`law` の中に前提条件を書かず引数型（`NonZeroInt`、`AuthorizedTask` など）で入力を絞る。こうすれば前提条件が `*.sig.ts` の引数型にそのまま現れ、生成器も有効な値だけを作る。
2. やむを得ず複数引数間の前提条件を `assume` で書く場合は、有効入力の最低通過件数を強制し、目標件数に届かなければ「空虚な `law`（Vacuous Law）」として検証エラーにする。
3. 副作用を含む `law`（`Effect<boolean, Err>`）が `Err` を返した場合はスキップせず必ず失敗扱いにする（エラーを期待する法則だけ `fold` で明示判定する）。
4. 試行回数やミューテーション種別を緩める設定ファイルは持たせず、コンパイラの固定規則とする。

### 等価ミュータントへの対処

ミューテーション検証では、`min(a, b)` の `<` を `<=` に変える改変や、空配列に対する高速化用の早期リターン削除のように、書き換えてもすべての入力で同じ結果を返す「等価ミュータント」が原理的に避けられない。また、ログやエラーの説明文のような仕様外の自由文字列も改変しても検出されない。

一般のプログラム等価性判定は決定不能なため、SoundTS では次の 3 段で現実的に処理する。

1. 仕様に関係するユニオンタグ（`kind: "not_found"` など）や制御構造・数値演算を改変対象とし、人間向けの自由記述メッセージ文字列は対象外にする。
2. コンパイラが等価と自動証明できない箇所には 1 行の明示免除を許す代わりに、その免除箇所を必ず `*.sig.ts` に露出させる。これにより AI がテストを通すために勝手に免除を悪用しても、PR の `*.sig.ts` 差分で人間が即座に見抜ける。
3. そのうえで、`min` の `<` と `<=` や空配列の `map` / `reduce` 早期リターンのように実務で頻出する局所パターンについては、Lean 4 の決定手続き（`omega` や `simp`）で `sorry` なしに等価と証明できる書き換えルールから段階的に自動除外していく。

普段の編集時は `sound-ts check` で Mini-TS 準拠検査・53-bit 区間検査・`tsc --strict`・`*.sig.ts` 生成だけを高速に回し、コミット前や CI では `sound-ts verify` で原子仮定 `[T]` が発生する関数に対する自動 PBT とミューテーション検証を実行する。


## Lean 4 で証明する定理構造と `sound-ts axioms`

SoundTS は「コンパイラ自身が、最小の原子仮定を除いたすべてを数学的に証明済みの言語である」ことを Lean 4 で直接示す。Lean コード内にはカスタム `axiom` と `sorry` を一切置かず（`#print axioms` は Lean 標準公理のみ）、証明を次の 2 層に分ける。

### 土台の 5 定理（仮定引数ゼロで無条件に証明）

1. 純粋コアの健全性と不変性（`relational_parametricity`）
   Mini-TS の型規則（モジュール ID を含む）を通過した純粋式は、必ず有限ステップで停止して例外を出さず型通りの値を返す。その系として、定義モジュール外から `Sealed` を偽造できないこと（Representation Independence）と、ジェネリック関数が型変数の値をすり替えられないこと（自由定理）を導く。
2. 53-bit 区間算術の安全性（`interval53_soundness`）
   本体式 `Expr`（`let` 束縛・`if`/`?:` の区間 join・`IntRange.seal` を含む）が任意精度の区間チェッカーを通過すれば、最終結果だけでなく途中計算の 1 ステップごとも `±(2^53 - 1)` を超えず `[min, max]` に収まる。
3. 5 基底 `Effect` の境界封じ込めと構造化並行性（`effect_structured_concurrency`＋`effect_allExternalCallsDeclared`）
   固定の実行順ではなく任意の割り込みスケジューラと、例外・破損データを返しうる敵対的外界（ただし呼び出しと `AbortSignal` には有限時間で応答する `ResponsiveWorld`）のもとで、`Effect` は必ず型通りの `Result` に収束し、`acquire` が成功したリソースのみ `release` がちょうど 1 回完了し、野良タスクが残らず、実行トレース上の外界呼び出しはすべて `*.sig.ts` に宣言された `External` のみに封じ込められる。
4. 等価ミュータント除外の文脈合同性（`equiv_mutant_contextual_sound`）
   Lean が自動スキップした純粋式の局所改変（`e -> e'`）は型を保ち、任意の型付き文脈 `C` に埋め込んだ `C[e]` と `C[e']` が全入力で完全に同じ値を返す（本物のバグや副作用回数の変化を誤ってスキップしない）。
5. 有限ドメインの網羅証明（`finite_domain_exhaustive_sound`）
   取りうる値が有限個の型では、全パターンのテスト通過がそのままテスト仮定 `h_T` なしの数学的全称証明（`∀ x`）になる。

### 最上位の合成定理（最小の原子仮定だけを引数に取る）

仮定を「`VerifyPassed → プログラム全体が仕様を満たす`」のように大きく書いてしまうと飾り定理（ズル）になり、逆に無限ドメインのミューテーション仮定を任意の述語 `P : Val → Bool` に対して普遍量化（`∀ f P S, ...`）すると数学的に矛盾（`→ False`）してしまう。そこで SoundTS では、仮定をグローバル `axiom` ではなく **個別の `[T]` 項目 1 件ごとの局所仮定 `TestingObligationAdequate`** として定義し、対象プログラム `prog` に現れる `[T]` 項目分だけ束ねた `ProgramTestingAdequate prog` を最上位定理の引数に渡す。

```lean
/-- 無限ドメインの具体的な 1 項目 (f, P, S) に対する局所テスト仮定 [T] -/
def TestingObligationAdequate
    (curMod : ModuleId) (τ outTy : Ty) (f : Expr) (P : Val → Bool) (S : List Val) : Prop :=
  HasType curMod 0 [τ] f outTy →
  (∀ x ∈ S, ∃ v, EvalTo [x] f v ∧ P v = true) →
  (∀ f' ∈ singleMutants f, ¬ ObsEquiv1 τ f f' →
    ∃ x ∈ S, ∃ v', EvalTo [x] f' v' ∧ P v' = false) →
  ∀ x : Val, ValHasType x τ → ∃ v, EvalTo [x] f v ∧ P v = true

/-- 最上位合成定理：最小のスコープ済み仮定だけを引数に受け取り、システム全体の仕様充足を Lean が合成証明する -/
theorem soundts_compiler_soundness
    (h_tsc : TscConformsToMiniTS tsc)         -- Mini-TS 上で tsc --strict が健全であること
    (h_T   : ProgramTestingAdequate prog)     -- prog 中の具体的 [T] 項目ごとの局所テスト仮定
    (h_E   : AtomicExternalDriversValid world sig) -- 個別 *.raw.ts の単体仕様＋AbortSignal 応答性
    (h_check  : SoundTsStaticCheck tsc prog sig)
    (h_verify : SoundTsVerify prog sig) :
    ProgramSatisfiesSignature world prog sig
```

この構造には 4 つの利点がある。第 1 に、土台の 5 定理は `h_T` も `h_E` も引数に取らないため、土台側に仮定が紛れ込むのを Lean の型システム自体が防ぐ。第 2 に、`[T]` と `[E]` が空のモジュールでは `soundts_pure_type_closed_zero_T` により `h_T`・`h_E` を一切渡さずに完全健全性が証明される。第 3 に、同じ形の命題を有限型に絞ったバージョンは `testingObligation_holds_for_finite_without_assumption` として仮定ゼロで証明される。第 4 に、具体例 `codecModuleProgram` に対して `ProgramTestingAdequate codecModuleProgram` 自体を無仮定で証明する非矛盾性定理（`codecModule_testingHypotheses_consistent`）により、仮定が `False` に潰れていないことが Lean 上で機械保証される。

### `sound-ts axioms` による使用仮定の可視化

実際の開発では、Lean の `#print axioms` と同じ体験として `sound-ts axioms` コマンドを提供する。対象モジュールとその import 先（推移閉包）が実際に依存している最小原子仮定の一覧を出力し、ユーザーに「信じるべき仮定はこれだけであり、それ以外はコンパイラが証明済みである」ことを明示する（チェック失敗時は非 0 終了）。

```text
$ sound-ts axioms src/task.sound.ts
Trusted assumptions (axioms) used by src/task.sound.ts:
  [P] Mini-TS + tsc --strict + Node.js 26 (V8)
  [T] ScopedPBTMutation: none (trySeal / types only)
  [E] External: none
  [W] Mutant waivers: none

$ sound-ts axioms src/codec.sound.ts
Trusted assumptions (axioms) used by src/codec.sound.ts:
  [P] Mini-TS + tsc --strict + Node.js 26 (V8)
  [T] ScopedPBTMutation: SortedList.seal, roundTripLaw
  [E] External: sqlite.insertRow
  [W] Mutant waivers: none
```

冒頭の `task.sound.ts` のように型・ユニオン・`IntRange`・実行時検査つきの `.trySeal` だけで書かれたモジュールでは `[T]` も `[E]` も `[W]` も空になり、追加仮定ゼロ・ミューテーション対象ゼロであることが一目で分かる。独自に無限ドメインの `law` や実行時検査を省く `.seal` を書いた関数（`codec.sound.ts` 等）にだけ `[T]` が現れ、そこだけが `sound-ts verify` のミューテーション対象になる。


## 信頼境界：何を信頼すると何が証明されるか

ソフトウェアの検証において無条件の「100% 安全」は存在しないため、SoundTS では「どの前提を信頼すれば、どの性質がどういう手段で証明されるか」を段階ごとに切り分けて定義する。

前提となる信頼要素は次の 4 つである。

- 前提 P（実行・検証基盤）: Lean 4 のカーネルと `sound-ts-kernel`、Mini-TS の禁止ルール下で動作する `tsc --strict` と Node.js (V8)、および TypeScript 側の極薄ブリッジと V8 最小ランタイム核にバグがないこと。ただし OOM や V8 の最大文字列長・最大 BigInt ビット長といった実行環境のリソース上限は除く。判定核（サブセット検査・53-bit 区間解析・等価ミュータント判定・`axioms` 算出）は Lean バイナリを直接呼ぶことで二重実装を避け、JS 実装が必須の V8 最小ランタイム核（特に 5 基底 `Effect`）と TS ブリッジについては Lean モデルとの差分テストで継続検証する。
- 前提 S（仕様の妥当性）: 人間が PR で確認した `*.sig.ts` の型・条件・法則・免除注記が、本来求めている業務仕様を正しく表していること。人間の意図と形式仕様が一致しているかどうかだけは機械的に判定できないため、ここが人間の担う唯一の判断になる。
- 前提 T（依存型の代替としてのテスト仮定）: Lean の帰納法証明を自動 PBT とミューテーション検証で置き換えた差分にあたる仮定。入力が無限通りある条件式や `law` において、境界値を含む自動 PBT をすべて通過し、かつ実装の単一箇所改変（証明済み等価・明示免除を除く）が `*.sig.ts` の判定ですべて撃破されていれば、仕様と無関係な隠し分岐や未実装パスが存在せず、実務上あらゆる入力でその性質が成り立つとみなす。なお、余計な分岐を伴わない浮動小数点丸め誤差のようなアルゴリズム精度欠陥まで完全に排除する仮定ではないため、数値計算は整数区間算術と安全関数に限定する。
- 前提 E（外界ドライバの動作）: `*.sig.ts` に `External<Name, Type>` として明示された生 JavaScript 関数（`*.raw.ts` に置かれ `CODEOWNERS` で保護された SQLite や OS の I/O など）が、意図通りの外部動作をし、かつ通常の呼び出しおよび `AbortSignal` によるキャンセルに対して有限時間で応答すること。

これらの前提の組み合わせに応じて、証明される事柄は次の 4 段階に分かれる。

1. 前提 P のみで証明されること（安全性・停止性・境界封じ込め）
   `sound-ts check` を通過したすべてのコードについて、仕様の良し悪し（S）やテスト仮定（T）や外部ドライバの中身（E）に一切依存せず、次が保証される。
   - 純粋関数は必ず有限ステップで停止し、未捕捉の例外や `undefined` 参照を起こさず、宣言された型の値を返す（実行環境のリソース上限を除く）。
   - `IntRange` を使った `+`・`-`・`*` の演算は `NaN`・`Infinity`・53-bit オーバーフローを起こさない。
   - `Sealed` 型の値は定義モジュールの検査を通らずに外部やスプレッド構文から偽造されない。
   - `Effect` を返す関数は、接続先の生 JavaScript（`external`）がどんな例外を投げたり壊れたオブジェクトを返したりしてもプロセスを落とさず、必ず型通りの `Result<Ok, Err>` に収束する。また `race` や `all` の失敗で中断が起きても `bracket` の解放処理を実行し、野良タスクを残さず終了する。

2. 前提 P + S だけで証明されること（型・実行時検査・有限検査で閉じた仕様）
   テスト仮定（T）を一切使わず、前提 P と S の 2 つだけで次が 100% 証明される。
   - ユニオン型と絞り込みで表された状態遷移や呼び出し条件（例：`OpenTask` 以外をアーカイブ対象に渡せないこと、`repo.save` を通らずに `Saved<ArchivedTask>` を返せないこと）。
   - `.trySeal` を経由する `Sealed` 条件（例：冒頭の `AuthorizedTask` は実行時に `actor.userId === task.ownerId` を検査して封印するため、テスト仮定 T が入らない）。
   - ジェネリクスのパラメトリシティから導かれる不変性（例：`renameTask<Id, Owner>` が `id` と `ownerId` を別値に書き換えないこと）。
   - パターン数が有限個の型に対する条件や `law`（全入力パターンを網羅実行して確認できるため、サンプリングの仮定が入らない）。

3. 前提 P + S + T で証明されること（無限ドメインの純粋仕様と隠し分岐の不在）
   任意の文字列・数値範囲・配列など無限通りの入力に対して実行時検査を省く `.seal`（例：`sort(xs)` が構築する `SortedList`）や、複数関数の `law`（例：`encode` と `decode` の往復一致）については、前提 P・S に前提 T を加えることで、実装がその条件を満たし、かつ `*.sig.ts` に現れない余計な分岐を含まないことが保証される。

4. 前提 P + S + T + E で証明されること（I/O を含むシステム全体の仕様）
   DB や HTTP など外界とやり取りするワークフロー（冒頭の `archiveTaskById` など）については、下位パッケージの `*.sig.ts` に刻印された `External`（前提 E）とインメモリ検証付きの `law` の上に合成することで、全体の振る舞いが仕様通りであることが保証される。アプリケーション自身の `*.sig.ts` に新たな `External` が現れていなければ、前提 E として信頼すべき対象は下位パッケージの薄いアダプタ層だけに限定される。


## リポジトリ構成と開発環境

開発環境はリポジトリ直下の `flake.nix`（Nix）で固定し、Node.js 最新 Active LTS（Node.js 26）・`pnpm`・Lean 4・C コンパイラ（`gcc`）を再現可能に揃える。

- `formal/`: Lean 4 による Mini-TS の形式証明（土台 5 定理＋最上位合成定理）および実行用カーネルバイナリ `sound-ts-kernel`。
- `packages/`: `pnpm` ワークスペース上の最小 TypeScript パッケージ群（`sound-ts`、`@sound-ts/std`、`@sound-ts/sqlite`、`@sound-ts/http`）。TypeScript 側の開発テストには Node.js 26 標準の `node:test` を用い、外部テストランナーへの依存を増やさず本番と同じネイティブ Type Stripping 環境で検証する（ユーザー側のコードや `sound-ts verify` 自体は特定のテストランナーに依存しない）。


## 実装の進め方

`sound-ts` 本体は上記の最小プリミティブと検証ツールだけを持ち、その上に標準ライブラリ `@sound-ts/std`、さらに `@sound-ts/sqlite` や `@sound-ts/http` といったパッケージを通常の `*.sound.ts` として積み上げていく。ライブラリ側が `external` の境界とインメモリ検証付きの `law` を公開すれば、アプリケーション側は `External` を一つも使わずに、証明済みの型と関数を組み合わせるだけで Web サーバを組み立てられる。

実装は次の 4 段階で進める。

1. （完了：`formal/`）Lean 4 で、Mini-TS の最小形式核（穴付き統合型規則 `HasTypeH`・統一パラメトリシティ／文脈等価・53-bit 区間算術・5 基底 `Effect`・有限網羅検証）、土台の 5 定理、最上位合成定理 `soundts_compiler_soundness`、および 3 層アーキテクチャの形式証明 `LayeredArchitecture.lean`（Layer 0 独立健全性・Layer 1 単調 `[T]` 削減＋反例・Layer 2 `SigGateAccepts` 反例・統一 `Sealed.seal`・`Array.isArray` 排除・`Effect.gen` 脱糖 — すべて `sorry` なし・カスタム `axiom` なし）を実装・証明する。
2. （完了：`formal/SoundTs/Kernel/`・`packages/sound-ts/`）Lean 側の汎用 `Json` AST 直接 Elaboration（`RawAst.lean` 127 行・中間 `Surf*` 層なし）・統一 `MiniTy` 解析（`TsType.lean`・fail-closed `depthCutoff`）・define-before-use 単一パス Elaboration（7 コンストラクタ直接形式 `CoreTerm`）・1-bit `MethodSpec.boolRet`＋型付き演算子表・53-bit 区間検査（`.ite` join 含む）・統一 `FiniteDomain` 証人／`FiniteVal` 列挙・推移的 `[T]/[E]/[W]` ＋ `externalStamps` 認定・`grammar` 出力・`Effect` 差分オラクルを統合した `sound-ts-kernel` と、TypeScript 側の極薄ブリッジ（`bridge.ts`：汎用 `dumpNode`＋`typeTable` 機械ダンプ）、Layer 2 `*.sig.ts` 生成＋Layer 0 検証ゲート（`siggen.ts`：`verifySigGate`＋`cli.ts`：`verifySigEquivalenceInMemory`）、および統一 `Sealed(name, pred?)` / `Sealed.seal(Brand, expr)`・`IntRange.seal(Brand, expr)`・純粋パラメトリック `Arr.{concat, flatMap, flat}`・単一パス `Decode`・WeakMap 隠蔽 5 基底 `Effect` 最小ランタイム（`runtime.ts`）を実装する。
3. `axioms` で `[T]` が発生する関数に絞って、Lean の `CoreTerm` と `FiniteDomain` 上での有限列挙・ミュータント生成・局所等価判定（`isProvablyEquiv`）と V8 インメモリ実行器を組み合わせた `verify` コマンド（空虚な `law` の禁止、`*.sig.ts` 露出型の免除）を実装する。
4. `@sound-ts/std`、`@sound-ts/sqlite`（`:memory:` 検証実装付き）、`@sound-ts/http` をこの仕組みの上で実装し、実際の Web サーバを書いて記述量とレビュー体験を確かめる。
