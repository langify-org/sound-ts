# sound-ts

AI 時代の TypeScript 開発において **「人間は仕様・設計境界だけ（`*.spec.ts` と `sound-ts.config.json`）をレビューし、AI が書く実装には抜け道を一つも残さない」** ことを目指す、Lean 4 形式検証済み安全サブセット検査 ＋ 5 段階 99.9% 検証ゲートシステム（v1.0）。

> Lean 4 上で健全性・停止性・非干渉性・53-bit `SafeInt` 安全域・部分型・検証ゲートメタ定理（**19 定理群・`sorry` ゼロ・独自公理ゼロ**）を証明した静的チェッカ／診断器 `Diagnostics` を核に、純粋 TypeScript Spec DSL（`spec.ts`）・SHA-256 Spec Lock ＆ 静的逃げ道監査（`audit.ts`）・AST Mutation Testing（`mutate.ts`）・V8 ↔ Lean 4 差分検証（`verify.ts` / `diff-test.ts`）を 1 本のゲートへ統合しています。

---

## 5 段階 99.9% 検証ゲート（`verify` アーキテクチャ）

```text
[Human Reviews ONLY]  *.spec.ts + sound-ts.config.json ──(SHA-256 Lock)──┐
                                                                          ▼
[Gate 1] Static Zero-Loophole & Spec Lock (audit.ts)
         ├── @ts-ignore / any / x! / as / eval / globalThis / untrusted import 禁止
         └── Mock 禁止 / 恒真 check (() => true) 禁止 / Spec 改ざん SHA-256 検知
[Gate 2] Lean 4 Formal Safety & Layer Isolation (extract.ts + Diagnostics.lean)
         └── Core/Shell 分離・無 throw・無ループ・switch 網羅・53-bit SafeInt 境界検査
[Gate 3] Pure-TS Spec Execution & 100% Export Coverage (spec.ts)
         └── Concrete Witness + 有限全網羅 + 境界重視決定論 PBT + 不変式 + Oracle
[Gate 4] AST Mutation Testing (mutate.ts)
         └── 全非等価ミュータントをテストで撃破（未テスト分岐や裏口 `if` を即検知）
[Gate 5] V8 <-> Lean 4 Witness Cross-Check (verify.ts + Main.lean)
         └── 全一次 Core Witness を Node.js (V8) と Lean 4 evalFuel の双方で一致検証
```

---

## モジュール構成

### Lean 4 コア検証・診断・メタ定理・CLI

| ファイル | 役割 |
| --- | --- |
| `SoundTs/Types.lean` | 構造的型 `Ty`（`int` / `safeInt` / `str` / `bool` / `unit` / `list` / `option` / `record` / `adt` / `result` / `effect` / `fn isShell` / `brand`）、53-bit IEEE-754 境界 `MIN_SAFE_INT` / `MAX_SAFE_INT`、構造的部分型 `subTy` |
| `SoundTs/Syntax.lean` | `Layer`（`.core` / `.shell`）、`SourceSpan`（`file` / `line` / `col`）、53-bit 安全演算と任意精度 `Int` を分離した AST |
| `SoundTs/Semantics.lean` | `Heap`・`ExtWorld`・`FfiImpl`・クロージャ値 `.vClosure`・任意精度 `vInt`・53-bit `vSafeInt`・`vNone`/`vSome` を含むステップ上限評価器 `evalFuel` |
| `SoundTs/Checker.lean` | 階層化データ型検査 `checkDataTy`、最小上界計算 `joinSubTy`、`subTy` 付き `checkExpr`、`checkFuncs`、`checkPbtCoverage` |
| `SoundTs/Soundness.lean` | **定理 1〜5・9〜11b・13〜15**（Core/Shell 型安全・停止性・純粋性・Brand 述語・`switch` 網羅・非干渉・Effect 健全性・Monad 法則・部分型包含・高階クロージャ終了性・53-bit SafeInt 境界証明） |
| `SoundTs/MetaTheory.lean` | **定理 6〜8**（PBT 再現性・有限ドメイン完全性・Export ↔ PBT 対応健全性・Mutation Kill 健全性） |
| `SoundTs/Diagnostics.lean` | **定理 12a・12b** 証明付きマルチエラー Linter `diagnoseProgram`（`diagnoseProgram p = [] ↔ checkProgram p = true`） |
| `SoundTs/VerificationGate.lean` | **定理 16〜19**（検証ゲート総合健全性・分割網羅完全性・Mutation Suite 全殺傷・SHA-256 Spec Lock 改ざん耐性） |
| `SoundTs/Examples.lean` | v0.1〜v0.5 合格例・Dirty TS 拒否・レイヤ違反・構造的部分型＆クロージャ＆`2^100` BigInt＆53-bit Overflow 拒否の実例 |
| `SoundTs/JsonCodec.lean` | `Lean.Data.Json` を用いた全構文・`SourceSpan`・`Diagnostic`・任意精度整数文字列対応 `Val` / `BatchReq` の JSON 変換 |
| `Main.lean` | 41 件の `self-test` / `check` / `lint` / `eval` / `batch` サブコマンドを備えた Lean CLI |

### TypeScript Spec DSL・静的監査・Mutation・5-Gate Verifier（`ts-bridge/`）

| ファイル | 役割 |
| --- | --- |
| `ts-bridge/src/runtime.ts` | TS 版の安全プリミティブ（`Result`, `Option`, `Brand`, `defineSchema`, `Effect`, `defineFfi`, `safeAdd`/`safeSub`/`safeMul`/`safeDiv53`, `safeDivBig`, `intToSafeInt`, `jsToSoundVal`） |
| `ts-bridge/src/extract.ts` | TypeScript 5.9 Compiler API 抽出器（1 段 `T \| null`・交差型 Brand・DAG 複数ファイルバンドル `extractBundledProgram`・耐障害スキャン抽出 `extractFileForScan`） |
| `ts-bridge/src/spec.ts` | ゼロ外部依存 TypeScript Spec DSL（具体 Witness・`ENUM_CAP` 全網羅・境界重視決定論 PBT＋Shrinker・関係不変式・Differential Oracle・`deepFreeze`） |
| `ts-bridge/src/audit.ts` | SHA-256 Spec Lock（`sound-ts.lock.json`）、ゼロ抜け道静的監査（`@ts-ignore`/`any`/`!`/`as`/動的脱出/Import 許可リスト）、Spec 品質監査（Mock/恒真 `check`/skip 禁止） |
| `ts-bridge/src/mutate.ts` | AST セマンティック Mutation Engine（関係演算・論理・算術・`safeAdd` 系・分岐/三項・HOF・数値/BigInt/文字列リテラル変異、相対 import 解決付き隔離実行） |
| `ts-bridge/src/verify.ts` | Gate 1〜5 統合実行 CLI＆99.9% 信頼証明書生成器（`verify` / `--update-lock` / `--json` / `--agent`） |
| `ts-bridge/src/scan.ts` | 任意の TS プロジェクトを **完全 Read-only** で走査し、Lean 検証済み宣言／違反診断／非対応外部境界を報告する CLI |
| `ts-bridge/realistic-app/` | 実戦アプリ本体（`domain.ts`, `pipeline.ts`, `sync-shell.ts`）・人間レビュー用 Spec（`domain.spec.ts`, `pipeline.spec.ts`, `sound-ts.config.json`, `sound-ts.lock.json`）・PR 地雷例（`buggy-pr-candidate.ts`） |
| `ts-bridge/src/diff-test.ts` | 単一/複数ファイル E2E `lint`・具体 V8 vs Lean 一致・60 件ファジング・`realistic-app` バンドル比較テスト |
| `ts-bridge/src/verify-test.ts` | クリーン基準 ＋ AI チート 10 連撃（`return 0`・境界バグ・`as any`・`Math.random`・未保護算術・Spec 改ざん・恒真 Spec・Export 漏れ・外部 import・**PBT をすり抜ける隠し裏口 `if (bonus === 777777)` を Mutation Testing 単独で撃墜**）ベンチマーク |

---

## Lean 4 で証明済みの定理（19 定理群・すべて `sorry` ゼロ・独自公理ゼロ）

1. **型安全 & 例外不在 (`soundness_no_stuck_no_throw`)**: Core で `checkProgram p = true` なら `.stuck` にも `.thrown` にも到達しない
2. **停止性 (`soundness_termination`)**: 有限ステップ `f0` 以内に必ず終了し `.outOfFuel` にならない
3. **純粋性・参照透過性 (`soundness_referential_transparency`)**: Core は外部世界や初期ヒープに依存せずヒープを書換えない
4. **Brand 篩型の健全性 (`soundness_brand_predicate_holds`)**: `.brand name` 値は必ず対応 Schema 述語を `true` で満たす
5. **`switch` 全網羅性 (`soundness_switch_exhaustive`)**: すべての `.switch` が対応ケースへ分岐・停止する
6. **PBT 再現性 & 有限ドメイン完全性 (`pbt_witness_reproducible` / `pbt_finite_domain_complete`)**: 純粋性により通過サンプルは全環境で再現でき、有限領域全網羅は演繹証明に一致する
7. **Export ↔ PBT 対応チェッカ健全性 (`pbt_coverage_checker_sound`)**: `checkPbtCoverage` 通過で全 exported 関数にモックなし・正回数 PBT が保証される
8. **Mutation 検出健全性 (`mutation_kill_sound` / `killsMutantFuel_sound`)**: テスト入力が変異体を殺せば元関数と変異体は意味的に非等価である
9. **Core ↔ FFI 境界非干渉 (`soundness_core_ffi_noninterference`)**: 任意の外部 `ffi1`, `ffi2` 下でも Core の評価値・ヒープ不変性が保たれる
10. **Shell / Effect / FFI 安全性 (`soundness_shell_effect_safety`)**: 契約 `FfiWellTyped` の下で `Layer.shell` 式も安全に停止し Effect 型を保存する
11. **Effect Monad 単位元律 (`soundness_effect_monad_left_id` / `soundness_effect_monad_right_id`)**: Left / Right Identity が成立する
12. **マルチエラー診断完全同値性 (`diagnoseProgram_empty_iff` / `soundness_of_zero_diagnostics`)**: `diagnoseProgram prog = [] ↔ checkProgram prog = true`
13. **構造的部分型包含 (`soundness_structural_subtyping`)**: 幅・深さ・順列・反変引数＆共変戻り値・純粋→Shell 昇格 `subTy` が `ValHasType` を保存する
14. **高階クロージャ終了性 (`soundness_higher_order_termination`)**: Core 第一級クロージャの有限燃料停止・環境非依存性
15. **53-bit `SafeInt` 有界性 (`soundness_safe_int_53_bounds`)**: `.safeInt` 式は必ず `±(2^53 - 1)` 内に評価される
16. **検証ゲート総合健全性 (`verified_gate_soundness`)**: `checkGate` 通過により Lean 健全性・100% Export PBT カバレッジ・Spec Lock が同時成立
17. **分割網羅完全性 (`exhaustive_partition_complete`)**: 分割した部分領域群の有限網羅から全領域の普遍的正当性を導出
18. **Mutation Suite 全殺傷健全性 (`mutation_suite_distinguishes_all`)**: `allMutantsKilled` 通過により Suite 内の全変異体との意味的非等価を証明
19. **Spec-Lock 改ざん耐性 (`gate_tamper_resistance`)**: 単射ダイジェストの下で `checkSpecLock` 通過により人間承認 Spec ID の無改ざんを保証

---

## ビルド・検証ゲート・テスト・スキャン実行

```bash
# Lean 4 全モジュールビルド & 41 件自己テスト
lake build
lake env lean --run Main.lean self-test

# TypeScript 型検査・E2E & V8 vs Lean 差分テスト・AI チート 10 連撃テスト
corepack pnpm --dir ts-bridge run typecheck
corepack pnpm --dir ts-bridge test

# 5 段階 99.9% 検証ゲート（realistic-app）
corepack pnpm --dir ts-bridge run verify realistic-app
corepack pnpm --dir ts-bridge run verify realistic-app --agent

# Spec / 閾値を人間レビュー後にロック更新する場合
corepack pnpm --dir ts-bridge run verify realistic-app --update-lock

# Read-only 外部プロジェクトスキャン
corepack pnpm --dir ts-bridge run scan realistic-app
corepack pnpm --dir ts-bridge run scan /path/to/external/ts/project/lib
```

---

## 明示する TCB（Trusted Computing Base）と限界

- **保証が及ぶ範囲**:
  - 人間が承認・ロックする仕様ファイル（`*.spec.ts`, `sound-ts.config.json`）に記述された不変条件・Witness・網羅領域・Mutation 耐性・Lean 4 安全性規則
- **TCB および残るリスク**:
  1. Lean 4 カーネルおよび標準公理（`propext`, `Classical.choice`, `Quot.sound`）
  2. Node.js 24 V8 上で動く TypeScript 抽出器 `extract.ts`・静的監査器 `audit.ts`・Mutation Engine `mutate.ts`・ランタイム `runtime.ts` の実装そのもの（`verify-test.ts` と `diff-test.ts` で継続テスト）
  3. **有限テストの本質的限界**: `spec.ts` / `mutate.ts` による仕様検証は 99.9% を目指す実用ゲートであり、理論上「既存の抽象構文単位では単一変異に収まらず、かつ PBT でも踏まない複数箇所同時の複合細工」まで 100% 数学的に排除することはしない
  4. 人間レビュー対象である `*.spec.ts` や `trustedImports` 自体に仕様の書き漏れがあれば防げない（人間が仕様のみをレビューすることが前提）
