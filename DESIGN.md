# SoundTS 設計書（Zero-Based Design）

## 1. ビジョンと出発点

AI がコードを書く時代において、品質と速度の最大のボトルネックは「人間が実装コードの細部をレビューし続けなければならないこと」にある。単なるリンターや外付けのテストフレームワークでは、結局「テストケースの塊（数千行）」や「実装の抜け道」を人間が読む負担が消えない。

**SoundTS** のゴールは次の 3 点に集約される：

1. **標準 TypeScript のサブセットで「カリー＝ハワード同型対応（型＝命題、実装＝証明）」を実現する**
   - 独自構文や別言語への書き換えを強いるのではなく、`tsc --strict`・VS Code 補完・Node ネイティブ実行がそのまま動く標準 TypeScript の部分集合として書く。
2. **人間がレビューする対象を、自動生成される仕様界面（`*.sig.ts`）だけに圧縮する**
   - 開発者・AI は普通に `*.sound.ts` を 1 ファイルとして書く。
   - ツールが実装本体（How）を削ぎ落とし、公開される型・条件・法則（What）だけを抽出した `*.sig.ts` を自動生成する。PR レビューで人間が見るのは `*.sig.ts` の差分のみとする。
3. **証明済みライブラリを積み上げて「バグなしの Web サーバ・アプリケーション」を組めるエコシステムを作る**
   - HTTP・DB・認証・CLI などのライブラリ作者が同じ仕組み（`*.sound.ts` + `*.sig.ts`）で安全性を証明して公開すれば、アプリ開発者はそれらを合成するだけで例外漏れ・認可漏れ・オーバーフローのないソフトウェアを構築できる。

---

## 2. 理論の 3 本柱（計算モデル）

生の TypeScript は「無限ループ・未捕捉例外・破壊的代入・`any`/`as`・野良非同期タスク」を許すため、型が付いていても証明にならない（任意の型を偽造できてしまう）。

SoundTS は、生の TypeScript から **「証明を破壊するカオス」だけを引き算** し、実用ソフトウェアの記述力を損なわない以下の **3 本柱の理論** の上に構築する。

| 軸 | SoundTS が採用する理論 | 生の TS から意図的に切り捨てるもの |
| --- | --- | --- |
| **① 純粋計算** | **全関数ラムダ計算（System F）＋ 直積・直和・タプル ＋ 有界反復**<br>検索・ソート・パース・金額計算・状態遷移など、停止する実用純粋計算すべて | 一般再帰・`while (true)` 等の停止保証がない無限ループ（カリー＝ハワードの無矛盾性を壊すため） |
| **② 逐次効果** | **計算モナド ＋ エフェクトハンドラ（`pure` + `fold` + `external`）**<br>DB・HTTP・ファイル・型付き失敗分岐など、1 本の時間軸上のすべての副作用（Moggi / Plotkin & Pretnar） | 場所を問わない破壊的代入（`obj.x = 1`）・未捕捉 `throw`・`any` / `as` キャスト・実行時リフレクション |
| **③ 並行効果** | **構造化並行性（Structured Concurrency: `all` + `race` + `bracket`）**<br>同時取得・タイムアウト・トランザクション解放など、親スコープ内で子タスクが必ず完結する木構造の並行処理 | 親を超えて裏で動き続ける野良タスク（生 `fork` / `setInterval`）や無制限な共有可変メモリ |

> **スコープの境界**: リクエスト＝レスポンス型の Web サーバ、DB トランザクション、外部 API 連携、CLI、フロントエンド状態管理はこの 3 本柱だけで 100% 記述できる。WebSocket の部屋共有やインメモリ PubSub のような「木構造を超えたグラフ状の並行通信（アクター / π計算領域）」が必要になった場合も、言語カーネルを汚さず `external` を用いた追加パッケージ（型付き `Queue` / `Stream` 等）として安全に拡張できる。

---

## 3. ファイル構造と開発・レビュー体験（`*.sound.ts` → `*.sig.ts`）

手動の設定ファイル（`core` / `shell` / `specs` のファイル列挙など）は廃止し、`tsc --declaration`（`.ts` → `.d.ts`）の証明版として運用する。

```text
foo.sound.ts   ──[ sound-ts codegen / verify ]──▶   foo.sig.ts（Git コミット & CODEOWNERS 保護）
（AI・開発者が書く実装＝証明）                      （人間が PR でレビューする唯一の仕様界面）
```

### なぜ `*.sound.ts` と `*.sig.ts` なのか
- **`*.sound.ts`**: 既存の `.ts` プロジェクト内に混在させても「SoundTS の厳格サブセットで検証されたファイル」であることが一目で分かり、通常の `.ts` ファイルからそのまま `import` して実行できる。
- **`*.sig.ts`**:
  - `.spec.ts` と違い Vitest / Jest 等のテストランナーと衝突しない。
  - `.d.ts` と違い `Sealed` の条件式や `law` のアロー関数を合法な TypeScript コードとしてそのまま記述でき、`tsc` の型検査も効く。
  - GitHub の `CODEOWNERS` に `*.sig.ts @human-reviewers` の 1 行を書くだけで運用が完結する。

### PR レビューの流れ
1. **リファクタリング・高速化 PR**: `*.sound.ts` の内部実装がどれだけ書き換わっても、仕様が変わっていなければ **`*.sig.ts` の Git diff は 0 行** になる。CI（`sound-ts verify`）が通れば人間レビュー 0 行で安全にマージできる。
2. **機能追加・仕様変更 PR**: 人間は `*.sig.ts` に現れた数十行の型・条件・法則の diff だけを読んで意図通りか確認する。
3. **乖離・改ざん防止**: CI が `*.sound.ts` から再生成した `*.sig.ts` とコミット済みファイルの完全一致を検査するため、仕様界面と実コードのズレは 100% 起きない。

### `*.sig.ts` に出力されるもの・隠されるもの
- **出力されるもの（What）**:
  - `export` された型定義（`type` / `interface`）
  - `export` された `Sealed` 型の名称と条件式（不変条件）
  - `export` された関数の型シグネチャ（`export declare function ...`）
  - `export` された `law(...)`（関数間の法則式）と明示的なビジネス公理定義（`defineRule(...)`）
  - モジュール内で使用されている外界接続 `External<Name, Fn>` の一覧
- **隠されるもの（How）**:
  - 通常の関数本体の実装コード・内部ヘルパー関数

---

## 4. 型設計による証明（特別な証明構文を増やさない原則）

SoundTS では、ゴツい専用ラッパー（`Sound<Int>` など）や不自然なタグ形式を強制せず、**綺麗な標準 TypeScript の型設計そのものが証明になる** ようにする。

### 4.1 直和・直積・タプル（不正な状態を表現不能にする）
有限個の状態や非空構造は、素の TypeScript のユニオン型・タプル型と通常の `if` / `switch` の絞り込み（Narrowing）だけで表現する。

```ts
export type OpenTask<Id, Title>       = { readonly status: "open";        readonly id: Id; readonly title: Title };
export type InProgressTask<Id, Title> = { readonly status: "in_progress"; readonly id: Id; readonly title: Title };
export type DoneTask<Id, Title>       = { readonly status: "done";        readonly id: Id; readonly title: Title };
export type ArchivedTask<Id, Title>   = { readonly status: "archived";    readonly id: Id; readonly title: Title };

export type ArchivableTask<Id, Title> =
  | OpenTask<Id, Title>
  | InProgressTask<Id, Title>
  | DoneTask<Id, Title>;

export type NonEmptyArray<T> = readonly [T, ...T[]];
```

### 4.2 ジェネリクスによる Parametricity（Theorems for Free）
`any`・`as`・`throw`・無限ループ・リフレクションが禁止された全関数の世界では、型パラメータ `<Id, Title>` を持つ関数は未知の型の値を捏造できない。

```ts
export declare function archiveTask<Id, Title>(
  task: ArchivableTask<Id, Title>,
): ArchivedTask<Id, Title>;
```
この型シグネチャ 1 行だけで、「`open | in_progress | done` からのみ `archived` に遷移できること」および「`task.id` と `task.title` を勝手に別値へ書き換えられないこと」がテスト 0 行で数学的に確定する。

### 4.3 純正 `number` と区間解析による安全な算術
実行時の数値は純正の `number`（および任意精度 `bigint`）のまま扱う。
`Sealed` 等で範囲（例：`0 <= n && n <= 1_000_000_000`）が与えられた数値同士の `+`, `-`, `*` については、Lean 4 側が **区間演算（Interval Arithmetic）** によって 53-bit 安全整数範囲（`±(2^53 - 1)`）を超えず `NaN` にもならないことを静的に証明する。これにより `safeAdd` のようなラッパー地獄なしに、素の `price * (100 + rate)` がそのまま安全に書ける（範囲不明の野良 `number` 演算のみエラーとして警告する）。

---

## 5. レイヤー構造と `sound-ts` 本体の最小プリミティブ

言語本体を肥大化させず、Lean 4 と同様に「コンパイラが直接知らないと実現不可能な最小の核」だけを Layer 1 に置き、残りはすべて SoundTS 自身で書かれたライブラリとする。

```text
[Layer 4] アプリケーション (*.sound.ts → *.sig.ts)
          業務ドメイン型・認可ルール・API ハンドラ（External ゼロで構築）
[Layer 3] エコシステム・ライブラリ (*.sound.ts パッケージ)
          @sound-ts/http, @sound-ts/sqlite, @sound-ts/cli, @sound-ts/auth ...
[Layer 2] 標準ライブラリ (@sound-ts/std — SoundTS 自身で実装)
          NonZero, Positive, IntRange, NonEmptyString, Result, Effect 派生関数群
[Layer 1] sound-ts 本体（最小ランタイム核 ＋ Lean チェッカー ＋ 自動検証器）
```

### Layer 1（`sound-ts` コア）が提供する全プリミティブ

#### ① `Sealed(name, predicate)` — 条件つき封印型
ユニオン型では列挙できない無限ドメインの条件（`n !== 0`、範囲、文字列形式）や、複数データの関係（`user.id === task.ownerId` の本人確認など）に偽造不能な型を与える。
- モジュール外からの勝手な生成を禁止し、生成箇所が必ず `predicate` を満たすことを Lean 静的検査および自動 PBT で保証する。

#### ② `law(fn)` / `defineRule(fn)` — 法則とビジネス公理
- **`law(fn)`**: 単一関数の型だけでは表現しきれない複数関数の関係（例：`decode(encode(x)) === x`、DB の `insert` 直後の `get` 一致）を宣言する。実行時コストはゼロで、`*.sig.ts` に出力され、裏の自動検証の正解判定（オラクル）になる。
- **`defineRule(fn)`**: 「3,000円以上は送料無料（0円）、未満は 500円」のような数行のビジネス定義そのものを `law` に二重書きせず、そのまま公理として `*.sig.ts` に表示するための明示宣言。

#### ③ `external(...)` と `runEffect(...)` — 外界との唯一の入口と出口
- **`external({ name, fn, decode, onError })`**: 通常の `.ts` に書かれた生 JS / Node API 関数を取り込み、例外・Promise rejection の捕捉と戻り値のランタイム型検証（`decode`）を強制して `Effect<Ok, Err>` に変換する唯一の関所。使用箇所は `*.sig.ts` に `External<Name, Sig>` として自動刻印される。
- **`runEffect(eff)`**: 一番外側のエントリポイント（通常の `server.ts` / `main.ts`）でのみ `Effect` を実行する出口。`*.sound.ts` 内では `Effect` の内部実行メソッドを隠蔽して `runEffect` の呼び出しを禁止するため、戻り値が `Effect` でない関数は物理的に副作用を起こせない（`core` / `shell` を設定ファイルで分ける必要がなくなる）。

#### ④ `Effect<Ok, Err>` の最小完備 5 演算
構造化並行性の範囲で、互いに他の 4 つから導出できず、かつ実用バックエンドに十分な 5 つの基底演算のみを核に持つ：

| # | 基底演算 | 役割（独立性の根拠） | Layer 2 標準ライブラリへ追い出せる派生操作 |
| --- | --- | --- | --- |
| 1 | **`pure(Result<Ok, Err>)`** | 値を `Effect` に持ち上げる単位元 | `Effect.ok`, `Effect.err`, `fromOption` |
| 2 | **`fold(eff, onOk, onErr)`** | 逐次結合＋成功/失敗ハンドリング（モナド結合） | `map`, `andThen`, `mapError`, `catchError`, `retry`, `Effect.gen` 糖衣 |
| 3 | **`all(effects)`** | **並列積**（複数効果の同時進行と全結果の収集） | `zip`, 並列バッチ実行 |
| 4 | **`race(effects)`** | **競合和**（先着完了時の他方キャンセル） | `timeout`（`sleep` との組合せ） |
| 5 | **`bracket(acquire, use, release)`** | **中断安全リソース解放**（`race` キャンセル中も `release` をマスク実行） | `ensuring`, `withTransaction`, `withResource` |

> 日常の記述では、`Effect.gen(function* () { const x = yield* ... })`（100% 標準 TS のジェネレータ構文）や `.map()` / `.andThen()` を標準ライブラリ側で提供し、抽出時に `fold` へ脱糖することで、見た目のフラットさとカーネルの最小性を両立する。

---

## 6. 裏側の自動検証パイプラインと 3 ブロック信頼モデル

開発者はテストデータも Mutation 設定も一切書かない。すべて `sound-ts` 側の内部責務として裏で実行する。

### 普段の開発時と CI の 2 段階実行
1. **`sound-ts check`（高速：保存時・エディタ向け）**
   - `tsc --strict` 型検査 ＋ Lean 4 静的検査（禁止構文・停止性・非例外・封印型境界・53-bit 区間算術） ＋ `*.sig.ts` 自動生成。
2. **`sound-ts verify`（完全証明：コミット前・PR・CI 向け）**
   - 上記に加え、**自動 PBT**（型構造から境界値・ランダム値を自動生成して `Sealed` 条件や `law` を検証）と、**`*.sig.ts` オラクル自動 Mutation** を実行。

### なぜ「`*.sig.ts` オラクル自動 Mutation」で抜け道が消えるのか
`sound-ts verify` は、裏で `*.sound.ts` の実装 AST を 1 箇所ずつ改変（演算子反転・定数変更・分岐削除など）し、**「生成された `*.sig.ts` に書かれている型・条件・法則だけ」を正解判定としてテストする**。
- もし改変しても `*.sig.ts` のどの制約にも引っかからず生き残る箇所があれば、それは **「`*.sig.ts` に現れていない勝手なビジネス分岐やマジックナンバーが実装に紛れ込んでいる（または仕様の型・法則が不足している）」** ことを意味するため、ツールが該当行をエラーとして指摘する。
- これにより、人間は `*.sig.ts` だけを読んでいれば、裏の実装に未証明のロジックやバックドアが潜む余地がなくなる。

### 3 ブロック信頼モデル（何を信頼すれば 100% 証明と言えるか）
曖昧な「99.9% 安全」ではなく、以下の明示的な前提のもとでの **条件付き 100% 証明** として定義する：

1. **Platform 基盤**: Lean 4 カーネル ＋ TypeScript (`tsc`) / Node.js (V8) ＋ SoundTS 抽出器（日々の Node / TS アップデート運用と V8↔Lean 差分テストで担保）
2. **Human Signature (`*.sig.ts`)**: 人間が PR で承認した `*.sig.ts` の型・条件・法則が、本当に欲しい業務仕様を表していること
3. **Infinite-Domain Testing 仮定**: 無限ドメイン上の `Sealed` / `law` において、自動境界 PBT ＋ Mutation 100% 撃破をすり抜ける特異点バグが存在しないという仮定（※ジェネリクス・ユニオン型・区間算術・有限全数検証のみで閉じた関数では **このブロックすら不要となり 1 & 2 のみの証明** になる）

---

## 7. 完成コードのイメージ（End-to-End 例）

### 例 1：ライブラリ層（`sqlite.sound.ts` → `sqlite.sig.ts`）

```ts
// sqlite.sound.ts（ライブラリ作者が書く実装）
import { type Effect, external, law } from "sound-ts";
import { deepEqual, ok } from "@sound-ts/std";
import { rawGet, rawInsert } from "./sqlite.raw.ts";

export type DbError = { readonly kind: "duplicate_key" | "io_error"; readonly message: string };

export const insertRow = external({
  name: "sqlite.insertRow",
  fn: rawInsert,
  decode: UnitDecoder,
  onError: (e): DbError => ({ kind: "io_error", message: String(e) }),
});

export const getRow = external({
  name: "sqlite.getRow",
  fn: rawGet,
  decode: OptionalStringDecoder,
  onError: (e): DbError => ({ kind: "io_error", message: String(e) }),
});

export const insertThenGetLaw = law((key: string, val: string) =>
  insertRow(key, val).andThen(() => getRow(key)).map((got) => deepEqual(got, val)),
);
```

自動生成される `sqlite.sig.ts`：
```ts
// Auto-generated SoundTS Signature (Human Review Surface)
import type { Effect, External, Law } from "sound-ts";

export type DbError = { readonly kind: "duplicate_key" | "io_error"; readonly message: string };

export declare const insertRow: External<"sqlite.insertRow", (key: string, val: string) => Effect<void, DbError>>;
export declare const getRow: External<"sqlite.getRow", (key: string) => Effect<string | undefined, DbError>>;

export const insertThenGetLaw: Law = law((key: string, val: string) =>
  insertRow(key, val).andThen(() => getRow(key)).map((got) => deepEqual(got, val)),
);
```

### 例 2：アプリ層（`task.sound.ts` → `task.sig.ts`）

```ts
// task.sound.ts（AI・アプリ開発者が書くコード）
import { Effect, Sealed, type Infer } from "sound-ts";
import { IntRange } from "@sound-ts/std";

export const Price = IntRange(0, 1_000_000_000);
export type Price = Infer<typeof Price>;

export const OwnedTask = Sealed(
  "OwnedTask",
  (p: { readonly actorId: string; readonly ownerId: string; readonly taskId: string }) =>
    p.actorId === p.ownerId,
);
export type OwnedTask = Infer<typeof OwnedTask>;

export type OpenTask<Id>     = { readonly status: "open";     readonly id: Id };
export type ArchivedTask<Id> = { readonly status: "archived"; readonly id: Id };

export function archiveTask<Id>(task: OpenTask<Id>): ArchivedTask<Id> {
  return { status: "archived", id: task.id };
}

export function calcOrderTotal(unitPrice: Price, qty: Price): number {
  // Price が 0..10^9… 範囲超過しうる場合は Lean 区間検査が検出し、
  // 例えば Qty = IntRange(1, 10_000) なら unitPrice * qty <= 10^13 < 2^53-1 でそのまま通る！
  return unitPrice + qty;
}
```

自動生成される `task.sig.ts`（`External` が 1 つも無く、型と条件だけが並ぶ）：
```ts
// Auto-generated SoundTS Signature (Human Review Surface)
import { Sealed, type Infer } from "sound-ts";
import { IntRange } from "@sound-ts/std";

export const Price = IntRange(0, 1_000_000_000);
export type Price = Infer<typeof Price>;

export const OwnedTask = Sealed(
  "OwnedTask",
  (p: { readonly actorId: string; readonly ownerId: string; readonly taskId: string }) =>
    p.actorId === p.ownerId,
);
export type OwnedTask = Infer<typeof OwnedTask>;

export type OpenTask<Id>     = { readonly status: "open";     readonly id: Id };
export type ArchivedTask<Id> = { readonly status: "archived"; readonly id: Id };

export declare function archiveTask<Id>(task: OpenTask<Id>): ArchivedTask<Id>;
export declare function calcOrderTotal(unitPrice: Price, qty: Price): number;
```

---

## 8. 実装ロードマップ

1. **Phase 1: Lean 4 形式コアの再構築**
   - 素直なユニオン・タプル・リテラル型・パラメータ多相（System F）・`Sealed` 不変条件・区間算術（53-bit `number` 安全証明）・5 基底 `Effect` の型検査と健全性証明（`sorry` ゼロ）。
2. **Phase 2: `sound-ts` 最小ランタイム ＆ `*.sound.ts` → `*.sig.ts` Codegen (`check`)**
   - `Sealed` / `law` / `defineRule` / `external` / `runEffect` / 5 基底 `Effect` の極小実装と、高速な静的チェック＋`*.sig.ts` 生成 CLI。
3. **Phase 3: 裏側の自動 PBT ＆ `*.sig.ts` オラクル自動 Mutation (`verify`)**
   - 型からの自動データ生成と、`*.sig.ts` のみを正解判定とする未証明分岐の自動検出エンジン。
4. **Phase 4: 標準ライブラリ (`@sound-ts/std`) と Web / SQLite リファレンスパッケージ実証**
   - `@sound-ts/std`、`@sound-ts/http`、`@sound-ts/sqlite` をすべて `*.sound.ts` + `*.sig.ts` で構築し、実戦 Web サーバでレビュー行数と書き心地を検証する。
