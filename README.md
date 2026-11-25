# sound-ts

Lean 4 で健全性を証明した TypeScript 安全サブセット（`ts_mini`）チェッカおよび PBT / Mutation メタ理論プロジェクト（v0.1）。

> 「TypeScript 全体を Lean で再実装する」のではなく、**Lean 4 上に安全で純粋・全域・停止・Brand 健全な TS サブセット `ts_mini` とその外側の Dirty TS 世界を定義し、チェッカ `checkProgram` の通過が安全性を保証する（`sorry` ゼロ・独自公理ゼロ）** ことを証明する。

---

## モジュール構成

| ファイル | 役割 |
| --- | --- |
| `SoundTs/Types.lean` | 構造的型 `Ty`（`int`/`str`/`bool`/`unit`/`list`/`record`/`adt`/`result`/`brand`、相互再帰なし）、サイズ・決定可能同値性・連想リスト補題 |
| `SoundTs/Syntax.lean` | 安全サブセット + Dirty TS 8 種（`throw` / `while` / `mutateHeap` / `readHeap` / `impureGlobal` / `unsafeCast` / `forgeBrand` / `switchWithDefault`）AST、DAG 宣言（`SchemaDecl`, `FuncDecl`, `Program`） |
| `SoundTs/Semantics.lean` | `Heap`・`ExtWorld`・`Outcome` 付きステップ上限評価器 `evalFuel`、および燃料単調性 `evalFuel_mono` |
| `SoundTs/Checker.lean` | Dirty 構文をすべて拒否し DAG / 型 / `switch` 網羅性を検査する `checkProgram`、および PBT 網羅検査 `checkPbtCoverage` |
| `SoundTs/Soundness.lean` | **定理 1〜5**（型安全・例外不在・停止性・純粋性・Brand 篩型述語成立・`switch` 網羅性）を `sorry` ゼロで証明 |
| `SoundTs/MetaTheory.lean` | **定理 6〜8**（PBT 再現性・有限ドメイン完全性・Export ↔ PBT 対応健全性・Mutation 非等価性証明）を `sorry` ゼロで証明 |
| `SoundTs/Examples.lean` | `okProgram` 通過、全 Dirty TS 10 種の拒否＋実ランタイム危険挙動証明、弱い `sorry` PBT と Spec PBT の変異検出力差分の検証 |
| `Main.lean` | ビルド済み実行バイナリ `sound-ts` の自己検証ドライバ |

---

## Lean 4 で証明済みの 8 定理（すべて `sorry` ゼロ）

1. **型安全 & 例外不在 (`soundness_no_stuck_no_throw`)**: `checkProgram p = true` なら `.stuck` にも `.thrown` にも到達せず期待型の値を返す
2. **停止性 (`soundness_termination`)**: 有限ステップ `f0` 以内に必ず終了し `.outOfFuel` にならない（非循環 DAG ＋ `map`/`filter`/`reduce`）
3. **純粋性・参照透過性 (`soundness_purity`)**: 外部世界 `w₁, w₂` や初期ヒープ `h₁, h₂` に依存せず、ヒープを書換えない（`h' = h`）
4. **Brand 篩型の健全性 (`soundness_brand_refinement`)**: `.brand name` 型の値は必ず `decl.pred` を `true` で満たす（`schemaDecode` 以外の偽造経路が不在）
5. **`switch` 全網羅性 (`soundness_switch_exhaustive`)**: すべての `.switch` で対応ケースへの分岐と停止が保証される
6. **PBT 再現性 & 有限ドメイン完全性 (`pbt_witness_reproducible` / `pbt_finite_domain_complete`)**: 純粋性により通過サンプルは全環境で再現でき、有限型領域を覆えば演繹証明と同等になる
7. **Export ↔ PBT 1:1 対応チェッカ健全性 (`pbt_coverage_checker_sound`)**: `checkPbtCoverage` 通過で全 exported 関数にモックなし・正回数 PBT が保証される
8. **Mutation 検出健全性 (`mutation_kill_sound` / `killsMutantFuel_sound`)**: テスト入力が変異体を殺せば、元関数と変異体は意味的に非等価である

---

## ビルドと検証

```bash
lake build
lake env lean --run Main.lean
```

> C コンパイラ（`cc`）が利用可能な環境では `lake build sound-ts && lake exe sound-ts` でネイティブバイナリもビルドできます。

---

## 明示する TCB（Trusted Computing Base）と今後のロードマップ

### v0.1 の TCB（モデル外の前提）
- IEEE 754 `Float` と抽象 `Int` の差分（実 JS の `Number.isSafeInteger` 境界など）
- 実 TypeScript パーサ / エンジン（V8）と `ts_mini` `evalFuel` 意味論との一致
- `effect` ランタイムライブラリ内部実装の正しさ

### ロードマップ
- **v0.2**: `Effect` モナド（`Effect.gen` / `Effect.fail`）＋ `ffi` 隔離層を導入し、**境界分離（Non-interference）** を証明
- **v0.3**: `oxc-parser` + `tsc`（型推論補助）→ JSON AST → `sound-ts` 検証済みバイナリ接続、および `evalFuel` vs Node.js 差分テスト（Differential Testing）
