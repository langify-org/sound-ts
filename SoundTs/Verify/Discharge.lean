import Residual.Algebra.Tool
import SoundTs.Model.Cert

/-!
  SoundTs/Verify/Discharge.lean
  ==============================
  Layer 2 trusted exact discharger over `VerifiedProject` linked contract obligations
  (imports ONLY `Residual.Algebra.Tool` and `SoundTs.Model.Cert` — ZERO `Frontend`, `Ts`,
  `Cli`, `Lean`, or `Std`):
  - `dischargeTool`: exact `[P]` `Residual.Tool` wrapping `Residual.fixedTrivialDischargeTool`
    (discharges syntactic `.litBool true` checks, statically unreachable paths, and closed
    obligations; refutes open obligations only with a verified default witness).
  - `dischargeTool_isExact`, `dischargeTool_sound_discharged`, `dischargeTool_sound_refuted`,
    `dischargeTool_apply_contracts_cert`, and `dischargeTool_all_discharged_contracts_hold`.

  ZERO `partial def`, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace SoundTs

open Residual

/-- Exact `[P]` trivial discharge tool for `FixedEnvObl`s in a `VerifiedProject`,
    wrapping `Residual.fixedTrivialDischargeTool`. -/
def dischargeTool (p : VerifiedProject) :
    Tool (FixedEnvObl.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit)) :=
  fixedTrivialDischargeTool (sig := tsPrimSig) (pol := p.pol) (fun _ => Unit)

/-- `dischargeTool` never over-approximates (always returns `.exact Δ` or `.refuted`). -/
theorem dischargeTool_isExact (p : VerifiedProject) :
    (dischargeTool p).IsExact :=
  fixedTrivialDischargeTool_isExact (sig := tsPrimSig) (pol := p.pol) (fun _ => Unit)

/-- Soundness of `[P]` discharge: returning `.exact []` proves `f.holds`. -/
theorem dischargeTool_sound_discharged (p : VerifiedProject)
    (f : FixedEnvObl tsPrimSig p.pol (fun _ => Unit))
    (h : (dischargeTool p).run f = .exact []) :
    f.holds :=
  ((dischargeTool p).sound_exact f [] h).mp (fun _ hm => by cases hm)

/-- Soundness of `[P]` refutation: returning `.refuted` proves `¬ f.holds`. -/
theorem dischargeTool_sound_refuted (p : VerifiedProject)
    (f : FixedEnvObl tsPrimSig p.pol (fun _ => Unit))
    (h : (dischargeTool p).run f = .refuted) :
    ¬ f.holds :=
  (dischargeTool p).sound_refute f h

/-- Running `dischargeTool` over `p.localFixedObls root` reduces the residual checklist while
    preserving the end-to-end export-contract certificate for `root`. -/
theorem dischargeTool_apply_contracts_cert (p : VerifiedProject) (root : Fin p.numMods)
    {res : List (FixedEnvObl tsPrimSig p.pol (fun _ => Unit))}
    (hRun : (runAll (dischargeTool p).run (p.localFixedObls root)).residual? = some res) :
    Cert (FixedEnvObl.holds (sig := tsPrimSig) (pol := p.pol) (ρ := fun _ => Unit))
         res
         ((p.dag.impl root).contracts.allExportContractsHold (p.evalDepEnv root) (p.eval root)) :=
  (dischargeTool p).applyCert (verifiedProject_contracts_cert p root) hRun

/-- When `dischargeTool` discharges every local obligation of `root` (`runAll ... = .exact []`),
    all export contracts of `root` hold unconditionally at `[P]`. -/
theorem dischargeTool_all_discharged_contracts_hold (p : VerifiedProject) (root : Fin p.numMods)
    (hRun : runAll (dischargeTool p).run (p.localFixedObls root) = .exact []) :
    (p.dag.impl root).contracts.allExportContractsHold (p.evalDepEnv root) (p.eval root) :=
  (dischargeTool_apply_contracts_cert p root (res := []) (by simp [hRun, Verdict.residual?])).sound
    (fun _ h => by cases h)

end SoundTs
