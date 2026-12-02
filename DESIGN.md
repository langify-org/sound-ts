# SoundTS 設計ノート

SoundTS は TypeScript のサブセットの上で、型を命題、実装をその証明として扱う（カリー＝ハワード同型対応）ための仕組みである。人間がコードレビューで読む対象を「型と仕様の界面」だけに絞り、実装の細部を読まずに済むようにすることを目的としている。

開発者や AI は `*.sound.ts` という通常の TypeScript ファイルを書く。`sound-ts` はそこから関数本体の実装を削ぎ落とし、外部に公開される型・条件・法則だけを抜き出した `*.sig.ts` を自動生成する。

たとえば、次のような `task.sound.ts` を書いたとする。

```ts
import { Effect, Sealed, type Infer } from "sound-ts";
import type { DbError, TaskRepo } from "./repo.sound.ts";

export type OpenTask<Id, Owner> = { readonly status: "open"; readonly id: Id; readonly ownerId: Owner };
export type ArchivedTask<Id, Owner> = { readonly status: "archived"; readonly id: Id; readonly ownerId: Owner };

export const Authorship = Sealed(
  "Authorship",
  (p: { readonly actorId: string; readonly ownerId: string }) => p.actorId === p.ownerId,
);
export type Authorship = Infer<typeof Authorship>;

export type ArchiveError =
  | DbError
  | { readonly kind: "not_found" }
  | { readonly kind: "forbidden" }
  | { readonly kind: "already_archived" };

function verifyOwner(actorId: string, ownerId: string): Authorship | undefined {
  if (actorId !== ownerId) return undefined;
  return Authorship.seal({ actorId, ownerId });
}

export function toArchived<Id, Owner>(
  task: OpenTask<Id, Owner>,
  _proof: Authorship,
): ArchivedTask<Id, Owner> {
  return { status: "archived", id: task.id, ownerId: task.ownerId };
}

export function archiveTaskById(
  repo: TaskRepo,
  actorId: string,
  taskId: string,
): Effect<ArchivedTask<string, string>, ArchiveError> {
  return Effect.gen(function* () {
    const current = yield* repo.findById(taskId);
    if (current === undefined) {
      return yield* Effect.err<ArchiveError>({ kind: "not_found" });
    }
    if (current.status === "archived") {
      return yield* Effect.err<ArchiveError>({ kind: "already_archived" });
    }
    const proof = verifyOwner(actorId, current.ownerId);
    if (proof === undefined) {
      return yield* Effect.err<ArchiveError>({ kind: "forbidden" });
    }
    const next = toArchived(current, proof);
    yield* repo.save(next);
    return next;
  });
}
```

ここから自動生成される `task.sig.ts` は次のようになる。内部ヘルパーの `verifyOwner` や `Effect.gen` 内の細かい分岐・DB 手順はすべて消え、公開される型と条件と関数シグネチャだけが残る。

```ts
// Auto-generated SoundTS Signature
import { type Effect, Sealed, type Infer } from "sound-ts";
import type { DbError, TaskRepo } from "./repo.sound.ts";

export type OpenTask<Id, Owner> = { readonly status: "open"; readonly id: Id; readonly ownerId: Owner };
export type ArchivedTask<Id, Owner> = { readonly status: "archived"; readonly id: Id; readonly ownerId: Owner };

export const Authorship = Sealed(
  "Authorship",
  (p: { readonly actorId: string; readonly ownerId: string }) => p.actorId === p.ownerId,
);
export type Authorship = Infer<typeof Authorship>;

export type ArchiveError =
  | DbError
  | { readonly kind: "not_found" }
  | { readonly kind: "forbidden" }
  | { readonly kind: "already_archived" };

export declare function toArchived<Id, Owner>(
  task: OpenTask<Id, Owner>,
  proof: Authorship,
): ArchivedTask<Id, Owner>;

export declare function archiveTaskById(
  repo: TaskRepo,
  actorId: string,
  taskId: string,
): Effect<ArchivedTask<string, string>, ArchiveError>;
```

`*.sound.ts` も `*.sig.ts` も標準の TypeScript であり、`tsc --strict` やエディタの補完がそのまま効き、通常の `.ts` ファイルからそのまま `import` して実行できる。内部実装だけを書き換えるリファクタリングでは `*.sig.ts` に差分が出ないため、CI が通れば人間は実装を読まずにマージできる。仕様が変わるときだけ `*.sig.ts` に差分が出るので、GitHub の `CODEOWNERS` で `*.sig.ts` だけを人間レビュー対象に指定すれば運用が回る。

ちなみに拡張子を `.d.ts` や `.spec.ts` にしていないのは、`.d.ts` にすると `tsc` の制約で `Authorship` のような条件式を書けなくなり、`.spec.ts` にすると Jest や Vitest などのテストランナーと衝突するためである。


## なぜ普通の TypeScript では型が証明にならないのか

通常の TypeScript では、関数に `(a: A) => B` という型が付いていても、`A` から `B` を導く証明にはならない。途中で例外を `throw` したり、無限ループに入ったり、`as` や `any` で型を偽装したり、渡されたオブジェクトを後から書き換えたりできるからである。特に `throw` や無限ループは任意の場所で `never` 型を作れるため、論理としては矛盾からあらゆる命題を導けてしまう状態にある。

SoundTS は `*.sound.ts` の中でこれらを禁止する。具体的には、`any`、型アサーション（`as`）、未捕捉の `throw`、停止保証のないループ（`while` や一般再帰）、変数の再代入とオブジェクトの破壊的変更、実行時リフレクションを認めない。すべての純粋関数が有限ステップで停止し、型通りの値を返す（全域関数である）ことを Lean 4 のチェッカーで検査することで、TypeScript の型を命題として扱えるようにする。


## 型で仕様を表す

専用の証明構文は持ち込まず、TypeScript 標準の型設計で仕様を表現する。

有限個の状態や非空のデータ構造は、ユニオン型やタプル型でそのまま定義する。たとえばアーカイブ可能なタスクを `OpenTask | InProgressTask | DoneTask` と定義しておけば、アーカイブ済みのタスクを渡すコードは通常の `if` や `switch` で絞り込まない限り型エラーになる。空でない配列も `readonly [T, ...T[]]` と書くだけで表現できる。

これにジェネリクスを組み合わせると、型シグネチャだけで実装がほぼ一意に定まるケースが増える（パラメトリシティ）。冒頭の `toArchived<Id, Owner>` では、関数内部から型パラメータ `Id` と `Owner` の具体的な型を知る手段がなく、新しい値を勝手に作ることができない。そのため、引数 `task.id` と `task.ownerId` をそのまま返す以外の実装が書けなくなり、テストを書かなくても ID や所有者が改変されないことが型だけで保証される。

数値については、専用ラッパーで包まず純正の `number`（および `bigint`）を使う。`IntRange(0, 1_000_000_000)` のように値の範囲が型に紐づいている場合、Lean 側が区間演算によって `+`、`-`、`*` の結果が 53-bit 安全整数範囲（`±(2^53 - 1)`）を超えず `NaN` にもならないことを静的に確認する。範囲が不明な生の `number` 演算だけをエラーにすることで、`safeAdd` のような関数を介さずに通常の算術演算子を書けるようにする。


## 本体が提供する最小プリミティブ

言語本体を小さく保つため、`sound-ts` パッケージが直接提供する機能は、コンパイラと検証器が特別扱いしなければならない最小限のプリミティブだけに絞る。`Option`（`T | undefined`）や `Result`、`IntRange` や `NonZero`、HTTP や DB のライブラリはすべてその上に書かれる通常のコードとする。

1つ目は `Sealed(name, predicate)` である。ユニオン型では列挙できない条件（`n !== 0` のような数値条件や、`actorId === ownerId` のような複数データの関係）に偽造できない型名を付ける。モジュール外からの勝手な生成を封じ、値を生成する箇所が `predicate` を満たすことを Lean の静的検査と自動テストで確認する。

2つ目は `law(fn)` と `defineRule(fn)` である。`encode` してから `decode` すると元に戻る性質や、DB に `insert` した直後に `get` すると同じ値が返る性質のように、複数の関数にまたがる約束事は 1 つの関数の型だけでは書けない。これを宣言するのが `law` であり、実行時には何もしないが `*.sig.ts` に出力され、裏側の自動検証の判定基準になる。一方、「3,000 円以上なら送料 0 円、未満なら 500 円」のように数行の式そのものが業務上の定義である場合は、`defineRule` を使うことで `law` に同じ式を二重書きせず `*.sig.ts` にその式を直接残せるようにする。

3つ目は外界とやり取りするための `external`、`runEffect`、および `Effect<Ok, Err>` である。


## 副作用と構造化並行性

生 JavaScript の `Promise` は作った瞬間に副作用が走り出し、失敗時に何が投げられるかも型に現れない。SoundTS では副作用を遅延された値 `Effect<Ok, Err>` として扱う。

生 JavaScript（Node.js 標準 API や既存の npm パッケージ）の関数は、数行の薄い `.ts` ファイルに置いたうえで `external` を使って取り込む。`external` は例外と Promise rejection の捕捉、および戻り値のランタイム型検証を強制して `Effect<Ok, Err>` に変換する。取り込んだ箇所は `*.sig.ts` に `External<Name, Type>` として出力されるため、どのモジュールが外の世界に触れているかは `*.sig.ts` を見れば分かる。また、`Effect` を実際に動かす `runEffect` は外側の起動用 `.ts` ファイル（`server.ts` など）からしか呼べないようにする。これにより、戻り値に `Effect` を含まない関数が裏で副作用を起こす経路を塞ぐ。

```ts
// sqlite.sound.ts
import { type Effect, external, law } from "sound-ts";
import { deepEqual } from "@sound-ts/std";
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

export const insertThenGet = law((key: string, val: string) =>
  insertRow(key, val).andThen(() => getRow(key)).map((got) => deepEqual(got, val)),
);
```

`Effect` を繋ぐ核のプリミティブは次の 5 つで構成する。

- `pure(result)`: `Result<Ok, Err>` を `Effect` に持ち上げる。
- `fold(eff, onOk, onErr)`: 成功時と失敗時の両方を受け取って次の `Effect` に繋ぐ。
- `all(effects)`: 複数の `Effect` を並行に走らせ、すべての結果を集める。
- `race(effects)`: 複数の `Effect` を競合させ、最初に終わった結果を採用して残りをキャンセルする。
- `bracket(acquire, use, release)`: リソースの取得と解放を結びつけ、`race` によるキャンセル中も `release` だけは中断せず実行する。

逐次計算モナド（`pure` と `fold`）だけでは並行実行が書けず、`all` は遅い方を待つためタイムアウト（`race`）の代わりにならず、`race` でキャンセルが入ると `fold` だけではリソース解放の実行を保証できないため `bracket` が要る。また、バックグラウンドに野良タスクを投げっぱなしにする生の `fork` を入れず `all` と `race` に限定することで、親の関数が終わったときには子の並行処理もすべて終わっている性質（構造化並行性）が保たれる。

普段のコードでは、この 5 つの上に標準ライブラリとして用意した `.map()`、`.andThen()`、`retry`、`timeout`、あるいはジェネレータ構文 `Effect.gen(function* () { const x = yield* ... })` を使ってフラットに記述し、検証時には基本の 5 演算へ展開して扱う。


## 裏側の自動検証と信頼境界

無限ドメイン上の `Sealed` 条件や `law` のように型検査だけでは閉じない性質については、`sound-ts` が裏側でプロパティベーステスト（PBT）と AST ミューテーションテストを自動実行する。開発者がテストケースやミューテーション設定を書く必要はない。

普段の編集時は `sound-ts check` で型検査・Lean による静的検査・`*.sig.ts` の生成だけを高速に実行する。コミット前や CI では `sound-ts verify` を実行し、型の構造からのテスト入力自動生成（PBT）とミューテーションテストまで回す。

ミューテーションテストでは、生成された `*.sig.ts` に書かれている型・条件・法則だけを正解判定にして、`*.sound.ts` の実装を少しずつ書き換える。もし実装を書き換えても `*.sig.ts` のどの制約にも引っかからない箇所があれば、それは `*.sig.ts` に現れていない勝手な分岐や定数が実装に含まれている（あるいは型や法則の記述が足りない）ことを意味するため、エラーとして報告する。

この仕組みを通過したコードについて、人間が信頼を置く前提は次の 3 点に整理される。

1. プラットフォーム基盤（Lean 4 カーネル、TypeScript と Node.js/V8、および SoundTS の抽出器が正しく動くこと）
2. 人間が PR で確認した `*.sig.ts` が、本来求めている仕様を正しく表していること
3. 無限ドメインの条件や `law` については、自動境界テストとミューテーション検証をすり抜けるバグがないという仮定（ユニオン型・ジェネリクス・区間算術・有限パターンの全数確認だけで閉じた関数では、この仮定も不要になる）


## 実装の進め方

`sound-ts` 本体は上記の最小プリミティブと検証ツールだけを持ち、その上に標準ライブラリ `@sound-ts/std`、さらに `@sound-ts/sqlite` や `@sound-ts/http` といったパッケージを通常の `*.sound.ts` として積み上げていく。ライブラリ側が `external` の境界と `law` を検証して公開すれば、アプリケーション側は `External` を一つも使わずに、証明済みの型と関数を組み合わせるだけで Web サーバを組み立てられる。

実装は次の 4 段階で進める。

1. Lean 4 で、ユニオン・タプル・ジェネリクス・`Sealed`・53-bit 区間算術・5 基底 `Effect` の型検査と健全性証明（`sorry` なし）を実装する。
2. `sound-ts` の最小ランタイムと、`*.sound.ts` から `*.sig.ts` を生成する `check` コマンドを実装する。
3. 型からの自動入力生成（PBT）と、`*.sig.ts` のみを判定基準にする自動ミューテーション検証（`verify`）を実装する。
4. `@sound-ts/std`、`@sound-ts/sqlite`、`@sound-ts/http` をこの仕組みの上で実装し、実際の Web サーバを書いて記述量とレビュー体験を確かめる。
