# sound-ts

Lean 4 で健全性を証明した TypeScript 安全サブセット（`ts_mini` + Effect/FFI 隔離層）チェッカ・JSON CLI・TypeScript AST/型抽出ブリッジ（v0.3）。

> 「TypeScript 全体を Lean で再実装する」のではなく、**Lean 4 上に純粋 Core（`Layer.core`）・Effect/FFI 隔離 Shell（`Layer.shell`）・外側の Dirty TS 世界を定義し、チェッカ `checkProgram` の通過が境界分離（Non-interference）や安全性・停止性・Brand 健全性を保証する（`sorry` ゼロ・独自公理ゼロ）** ことを証明する。さらに TypeScript Compiler API から実 `.ts` ファイルを抽出し、Lean 評価器 `evalFuel` と Node.js (V8) の**差分テスト（Differential Testing）**でランタイム一致を経験的に検証する。

---

## モジュール構成

### Lean 4 コア検証・CLI

| ファイル | 役割 |
| --- | --- |
| `SoundTs/Types.lean` | 構造的型 `Ty`（`int`/`str`/`bool`/`unit`/`list`/`record`/`adt`/`result`/`effect`/`brand`）、サイズ・決定可能同値性・連想リスト補題 |
| `SoundTs/Syntax.lean` | `Layer`（`.core` / `.shell`）、安全 Core・Effect/FFI Shell（`effectSucceed` / `effectFail` / `effectBind` / `effectCatch` / `ffiCall`）・Dirty TS 8 種の AST、DAG 宣言（`SchemaDecl`, `FfiDecl`, `FuncDecl`, `Program`） |
| `SoundTs/Semantics.lean` | `Heap`・`ExtWorld`・`FfiImpl`・`Outcome` 付きステップ上限評価器 `evalFuel`、および燃料単調性 `evalFuel_mono` |
| `SoundTs/Checker.lean` | Core での Effect/FFI や Shell 呼び出し、全レイヤでの Dirty 構文を拒否し DAG・型・`switch` 網羅性を検査する `checkProgram`、および `checkPbtCoverage` |
| `SoundTs/Soundness.lean` | **定理 1〜5・9〜11b**（型安全・例外不在・停止性・純粋性・Brand 篩型述語成立・`switch` 網羅性・Core↔FFI 非干渉・Shell Effect 安全・Effect Monad 単位元律）を `sorry` ゼロで証明 |
| `SoundTs/MetaTheory.lean` | **定理 6〜8**（PBT 再現性・有限ドメイン完全性・Export ↔ PBT 対応健全性・Mutation 非等価性証明）を `sorry` ゼロで証明 |
| `SoundTs/Examples.lean` | `okProgram` / `okLayeredProgram` 通過、全 Dirty TS 10 種＋レイヤ境界違反 5 種の拒否、モック FFI・`effectCatch` 復旧、変異テスト比較を `by decide` 等で証明 |
| `SoundTs/JsonCodec.lean` | `Lean.Data.Json` を用いた AST / 型 / 宣言 / `Val` / `Outcome` / `BatchReq` の JSON シリアライズ（証明本体から分離） |
| `Main.lean` | `self-test` / `check` / `eval` / `batch` サブコマンドを備えた Lean CLI エントリポイント |

### TypeScript Compiler API ブリッジ & 差分テスト（`ts-bridge/`）

| ファイル | 役割 |
| --- | --- |
| `ts-bridge/src/runtime.ts` | TS 版の安全プリミティブ（`Result`, `Brand`, `defineSchema`, `schemaDecode`, `Effect`, `defineFfi`, `ffiCall`, Lean 互換ユークリッド `safeDiv`, `jsToSoundVal`） |
| `ts-bridge/src/extract.ts` | TypeScript 5.9 Compiler API（`ts.createProgram` + `program.getTypeChecker()`）で実 `.ts` から型・AST・`@layer` を抽出し `SoundTs` JSON を生成 |
| `ts-bridge/examples/*.ts` | `tsc --noEmit`（`strict: true`）をすべて通過しつつ、合格 2 例（`valid-core.ts`, `valid-layered.ts`）と拒否 8 例（`dirty-*.ts`）を実演 |
| `ts-bridge/src/diff-test.ts` | (1) 実 `.ts` 10 ファイル E2E チェック、(2) `valid-core.ts` 17 ケース V8 vs Lean `evalFuel` 一致検証、(3) 60 個のランダム well-typed `ts_mini` プログラム差分ファジング |

---

## Lean 4 で証明済みの定理（すべて `sorry` ゼロ・独自公理ゼロ）

1. **型安全 & 例外不在 (`soundness_no_stuck_no_throw`)**: Core で `checkProgram p = true` なら `.stuck` にも `.thrown` にも到達せず期待型の値を返す
2. **停止性 (`soundness_termination`)**: 有限ステップ `f0` 以内に必ず終了し `.outOfFuel` にならない（非循環 DAG ＋ `map`/`filter`/`reduce`）
3. **純粋性・参照透過性 (`soundness_purity`)**: Core は外部世界 `w₁, w₂` や初期ヒープ `h₁, h₂` に依存せず、ヒープを書換えない（`h' = h`）
4. **Brand 篩型の健全性 (`soundness_brand_refinement`)**: `.brand name` 型の値は必ず `decl.pred` を `true` で満たす（`schemaDecode` 以外の偽造経路が不在）
5. **`switch` 全網羅性 (`soundness_switch_exhaustive`)**: すべての `.switch` で対応ケースへの分岐と停止が保証される
6. **PBT 再現性 & 有限ドメイン完全性 (`pbt_witness_reproducible` / `pbt_finite_domain_complete`)**: 純粋性により通過サンプルは全 `ffi`・環境で再現でき、有限領域を覆えば演繹証明と同等になる
7. **Export ↔ PBT 1:1 対応チェッカ健全性 (`pbt_coverage_checker_sound`)**: `checkPbtCoverage` 通過で全 exported 関数にモックなし・正回数 PBT が保証される
8. **Mutation 検出健全性 (`mutation_kill_sound` / `killsMutantFuel_sound`)**: テスト入力が変異体を殺せば、元関数と変異体は意味的に非等価である
9. **Core ↔ FFI 境界非干渉 (`soundness_core_ffi_noninterference`)**: 任意の（バグ含み・例外的・発散しうる）`ffi1`, `ffi2` の下でも Core 式の評価値とヒープ不変性は完全に独立して保たれる
10. **Shell / Effect / FFI 安全性 (`soundness_shell_effect_safety`)**: 契約 `FfiWellTyped prog ffi` を満たす任意の外側 FFI 実装の下で `Layer.shell` 式も安全に停止し、Effect 型・Brand 述語を保存する
11. **Effect Monad 単位元律 (`soundness_effect_monad_left_id` / `soundness_effect_monad_right_id`)**: Left Identity（`Effect.bind(succeed(e), x => cont) ≡ letConst x e cont`）と Right Identity（`Effect.bind(eff, x => succeed(x)) ≡ eff`）が同一値・同一最終ヒープで成立する

---

## ビルド・CLI・差分テストの実行

```bash
# Lean 4 モジュールのビルドと自己検証（24 個の自己テスト）
lake build
lake env lean --run Main.lean self-test

# JSON CLI サブコマンド
lake env lean --run Main.lean check <program.json>
lake env lean --run Main.lean eval <program.json> <fnName> <args.json> [fuel]
lake env lean --run Main.lean batch <batch.json>

# TypeScript ブリッジ & Node.js (V8) vs Lean 4 差分テスト（E2E 10件 + 具体17件 + ファジング60件）
corepack pnpm --dir ts-bridge run typecheck
corepack pnpm --dir ts-bridge test
```

> C コンパイラ（`cc`）が利用可能な環境では `lake build sound-ts && lake exe sound-ts` でネイティブバイナリもビルドできます。

---

## 明示する TCB（Trusted Computing Base）

- **証明の TCB**: Lean 4 カーネルおよび標準公理（`propext`, `Classical.choice`, `Quot.sound`）
- **運用上の境界**:
  - JS 数値（IEEE 754 float64）と Lean `Int` の乖離（安全な整数範囲 `Number.isSafeInteger` 内・明示的ユークリッド除算 `safeDiv` での一致は V8 差分テストで確認）
  - TypeScript 5.9 コンパイラによる AST/型解決と Node.js (V8) ランタイムの実装（E2E + 60 件差分ファジングで一致を継続検証）
  - 外側 FFI 実装が宣言型契約 `FfiWellTyped` を満たすこと
