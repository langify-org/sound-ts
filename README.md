# sound-ts

Lean 4 で健全性を証明した TypeScript 安全サブセット（`ts_mini` + Effect/FFI 隔離層 + 構造的部分型 + 高階関数クロージャ + 53-bit `SafeInt` / `BigInt` 分離）の形式検証済み静的解析器・マルチエラー診断 Linter・TypeScript AST 抽出ブリッジ・V8 差分テスト（v0.6）。

> 「TypeScript 全体を Lean で再実装する」のではなく、**Lean 4 上に純粋 Core（`Layer.core`）・Effect/FFI 隔離 Shell（`Layer.shell`）・外側の Dirty TS 世界を定義し、マルチエラー Linter `diagnoseProgram` がゼロ診断（`[]`）を返すことと `checkProgram = true` が完全同値であり、通過時に安全性・停止性・部分型包含・高階クロージャ終了性・53-bit 安全範囲・Core↔FFI 非干渉が成立する（`sorry` ゼロ・独自公理ゼロ）** ことを証明する。さらに TypeScript 5.9 Compiler API で単一／複数ファイルの `.ts` プロジェクトから直接抽出・検証し、Lean 評価器 `evalFuel` と Node.js (V8) の**差分テスト（Differential Testing）**および外部 TS プロジェクトへの Read-only スキャン（`scan`）を実行する。

---

## モジュール構成

### Lean 4 コア検証・診断・CLI

| ファイル | 役割 |
| --- | --- |
| `SoundTs/Types.lean` | 構造的型 `Ty`（`int` / `safeInt` / `str` / `bool` / `unit` / `list` / `option` / `record` / `adt` / `result` / `effect` / `fn isShell` / `brand`）、53-bit IEEE-754 境界 `MIN_SAFE_INT` / `MAX_SAFE_INT`、構造的部分型 `subTy`（幅・深さ・順列、反変引数・共変戻り値、純粋→Shell 昇格） |
| `SoundTs/Syntax.lean` | `Layer`（`.core` / `.shell`）、`SourceSpan`（`file` / `line` / `col`）、53-bit 安全演算と arbitrary-precision `Int` を分離した AST（`safeIntLit`, `intToSafeInt`, `optNone`, `optSome`, `matchOpt`, `lam`, `callClosure`, Effect/FFI 層、Dirty TS＋`uncheckedSafeIntArith`） |
| `SoundTs/Semantics.lean` | `Heap`・`ExtWorld`・`FfiImpl`・クロージャ値 `.vClosure`・任意精度 `vInt`・53-bit `vSafeInt`・`vNone`/`vSome` を含むステップ上限評価器 `evalFuel` と単調性 `evalFuel_mono` |
| `SoundTs/Checker.lean` | 階層化データ型検査 `checkDataTy`、最小上界計算 `joinSubTy`、`subTy` による構造的部分型付き `checkExpr`、`checkFuncs`、`checkPbtCoverage` |
| `SoundTs/Soundness.lean` | **定理 1〜5・9〜11b・13〜15**（Core/Shell 型安全・停止性・純粋性・Brand 述語・`switch` 網羅・非干渉・Effect 健全性・Monad 法則・部分型包含健全性・高階クロージャ停止性・53-bit SafeInt 境界証明）を `sorry` ゼロ・独自公理ゼロで証明 |
| `SoundTs/MetaTheory.lean` | **定理 6〜8**（PBT 再現性・有限ドメイン完全性・Export ↔ PBT 対応健全性・Mutation Kill 健全性）を `sorry` ゼロで証明 |
| `SoundTs/Diagnostics.lean` | **定理 12a・12b** 証明付きマルチエラー Linter `diagnoseProgram`（`diagnoseProgram p = [] ↔ checkProgram p = true`） |
| `SoundTs/Examples.lean` | v0.1〜v0.5 合格例・Dirty TS 拒否・レイヤ違反・構造的部分型＆クロージャ＆`2^100` BigInt＆53-bit Overflow 拒否の実例と自己証明 |
| `SoundTs/JsonCodec.lean` | `Lean.Data.Json` を用いた全構文・`SourceSpan`・`Diagnostic`・任意精度整数文字列対応 `Val` / `BatchReq` の JSON シリアライズ |
| `Main.lean` | `self-test` / `check` / `lint` / `eval` / `batch` サブコマンドを備えた Lean CLI |

### TypeScript Compiler API ブリッジ・実戦アプリ・Read-only スキャナ（`ts-bridge/`）

| ファイル | 役割 |
| --- | --- |
| `ts-bridge/src/runtime.ts` | TS 版の安全プリミティブ（`Result`, `Option`, `Brand`, `defineSchema`, `Effect`, `defineFfi`, `safeAdd`/`safeSub`/`safeMul`/`safeDiv53`, ユークリッド `safeDivBig`, `intToSafeInt`, `jsToSoundVal`） |
| `ts-bridge/src/extract.ts` | TypeScript 5.9 Compiler API 抽出器（`extractPrograms`, トポロジカル DAG 複数ファイル解決 `extractBundledProgram`, 耐障害宣言別抽出 `extractFileForScan`） |
| `ts-bridge/src/scan.ts` | 任意の TS ディレクトリを **完全 Read-only** で走査し、抽出・Lean 検証済み宣言／違反診断／非対応外部 TS 境界を一覧化する CLI |
| `ts-bridge/examples/*.ts` | `tsc --noEmit`（`strict: true`）を通過する合格 3 例・拒否 10 例（`dirty-unchecked-arith.ts`, `dirty-overflow-lit.ts` 含む） |
| `ts-bridge/realistic-app/*.ts` | 複数ファイル構成の実戦ドメインアプリ（`domain.ts`, `pipeline.ts`, `sync-shell.ts`, `buggy-pr-candidate.ts`） |
| `ts-bridge/src/diff-test.ts` | 単一/複数ファイル E2E `lint`・28+ 件の具体 V8 vs Lean 一致テスト（`2n ** 100n`・`MAX_SAFE_INT` 境界含む）・60 件ランダム差分ファジング |

---

## Lean 4 で証明済みの定理（すべて `sorry` ゼロ・独自公理ゼロ）

1. **型安全 & 例外不在 (`soundness_no_stuck_no_throw`)**: Core で `checkProgram p = true` なら `.stuck` にも `.thrown` にも到達しない
2. **停止性 (`soundness_termination`)**: 有限ステップ `f0` 以内に必ず終了し `.outOfFuel` にならない
3. **純粋性・参照透過性 (`soundness_referential_transparency`)**: Core は外部世界 `w₁, w₂` や初期ヒープ `h₁, h₂` に依存せず、ヒープを書換えない（`h' = h`）
4. **Brand 篩型の健全性 (`soundness_brand_predicate_holds`)**: `.brand name` 型の値は必ず `decl.pred` を `true` で満たす
5. **`switch` 全網羅性 (`soundness_switch_exhaustive`)**: すべての `.switch` で対応ケースへの分岐と停止が保証される
6. **PBT 再現性 & 有限ドメイン完全性 (`pbt_witness_reproducible` / `pbt_finite_domain_complete`)**: 純粋性により通過サンプルは全 `ffi`・環境で再現でき、有限領域を覆えば演繹証明と同等になる
7. **Export ↔ PBT 1:1 対応チェッカ健全性 (`pbt_coverage_checker_sound`)**: `checkPbtCoverage` 通過で全 exported 関数にモックなし・正回数 PBT が保証される
8. **Mutation 検出健全性 (`mutation_kill_sound` / `killsMutantFuel_sound`)**: テスト入力が変異体を殺せば、元関数と変異体は意味的に非等価である
9. **Core ↔ FFI 境界非干渉 (`soundness_core_ffi_noninterference`)**: 任意の（例外的・発散しうる）`ffi1`, `ffi2` の下でも Core 式の評価値とヒープ不変性は完全に独立して保たれる
10. **Shell / Effect / FFI 安全性 (`soundness_shell_effect_safety`)**: 契約 `FfiWellTyped prog ffi` を満たす任意の外側 FFI 実装の下で `Layer.shell` 式も安全に停止し Effect 型を保存する
11. **Effect Monad 単位元律 (`soundness_effect_monad_left_id` / `soundness_effect_monad_right_id`)**: Left Identity と Right Identity が同一値・同一最終ヒープで成立する
12. **マルチエラー診断完全同値性 (`diagnoseProgram_empty_iff` / `soundness_of_zero_diagnostics`)**: `diagnoseProgram prog = [] ↔ checkProgram prog = true`、および診断ゼロから全健全性が直ちに従う
13. **構造的部分型包含 (`soundness_structural_subtyping`)**: レコードの幅・深さ・順列、共変 ADT/`Option`/`List`/`Result`/`Effect`、反変引数＆共変戻り値＆純粋→Shell 昇格の関数部分型 `subTy a b = true` が意味的型付け `ValHasType` を保存する
14. **高階クロージャ終了性 (`soundness_higher_order_termination`)**: Core の第一級クロージャはどの型適合引数に対しても有限燃料で必ず停止し外部環境非依存性を保つ
15. **53-bit `SafeInt` 有界性 (`soundness_safe_int_53_bounds`)**: Core で型 `.safeInt` を持つ式は必ず `MIN_SAFE_INT ≤ n ≤ MAX_SAFE_INT`（`±(2^53 - 1)`）の安全整数へ評価される

---

## ビルド・CLI・スキャン・差分テストの実行

```bash
# Lean 4 全モジュールビルド & 自己テスト
lake build
lake env lean --run Main.lean self-test

# JSON CLI サブコマンド
lake env lean --run Main.lean check <program.json>
lake env lean --run Main.lean lint <program.json>
lake env lean --run Main.lean eval <program.json> <fnName> <args.json> [fuel]
lake env lean --run Main.lean batch <batch.json>

# TypeScript 型検査・E2E & V8 vs Lean 差分テスト・ファジング
corepack pnpm --dir ts-bridge run typecheck
corepack pnpm --dir ts-bridge test

# Read-only プロジェクトスキャナ（対象ディレクトリを一切変更せず抽出・Lean lint・境界分類を実行）
corepack pnpm --dir ts-bridge run scan realistic-app
corepack pnpm --dir ts-bridge run scan /path/to/external/ts/project/lib
```

---

## 明示する TCB（Trusted Computing Base）

- **証明の TCB**: Lean 4 カーネルおよび標準公理（`propext`, `Classical.choice`, `Quot.sound`）
- **運用上の境界**:
  - `bigint`（Lean `Int`）と IEEE-754 `number`（Lean `SafeInt`、±(2^53 - 1) の明示的検査付き演算）を型レベルで分離し、無防備な `number` 算術を `UncheckedSafeIntArith` で静的に遮断
  - TypeScript 5.9 Compiler API 抽出器と Node.js (V8) ランタイムの実装（単一/複数ファイル E2E + 差分テスト + 60 件ファジングで継続検証）
  - 外側 FFI 実装が宣言型契約 `FfiWellTyped` を満たすこと
