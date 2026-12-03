import Lean.Data.Json
import SoundTs.Kernel.MiniTsSpec
import SoundTs.Kernel.RawAst
import SoundTs.Kernel.TsType
import SoundTs.Kernel.CoreAst
import SoundTs.Kernel.Elaborate
import SoundTs.Kernel.Checker
import SoundTs.Kernel.EffectOracle

/-!
# SoundTsKernel (`sound-ts-kernel` CLI Binary)

Single JSON-over-stdin/stdout binary exposing Lean 4's certified compiler kernel:
- `check`: Closed-world whitelist elaboration (`RawTsFile → CoreModule`), 53-bit interval
  proofs (`SoundTs.inferInterval`), DAG checks, `*.sig.ts` emission, `sound-ts axioms`.
- `grammar`: Declarative Mini-TS whitelist grammar report (`MiniTsSpec.lean`).
- `equiv`: Provably equivalent mutant checking (`SoundTs.isProvablyEquiv`).
- `effectOracle`: 5-primitive `Effect` differential-testing oracle (`SoundTs.runSteps`).
-/

open Lean (Json toJson fromJson?)
open SoundTs.Kernel

def handleJson (input : String) : KernelResponse :=
  match Json.parse input with
  | .error err => .error s!"JSON parse error: {err}"
  | .ok j =>
      match fromJson? (α := KernelRequest) j with
      | .error err => .error s!"KernelRequest decode error: {err}"
      | .ok req =>
          match req with
          | .check creq        => .check (runCheck creq)
          | .grammar           => .grammar runGrammar
          | .equiv ereq        => .equiv (runEquiv ereq)
          | .effectOracle oreq => .effectOracle (runEffectOracle oreq)

def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let resp := handleJson input
  IO.println (toJson resp).compress
