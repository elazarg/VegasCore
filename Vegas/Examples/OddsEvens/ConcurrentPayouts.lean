module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.ConcurrentNative
public import Vegas.Examples.OddsEvens.FullSource

@[expose] public section

/-! # Odds-Evens with concurrent moves and no forfeit

The declared payouts give nothing to a player that fails to reveal. That alone
makes failures unprofitable, so the fair equilibrium of the game is one of the
concurrent ledger for exactly the payouts written in the program.
-/

noncomputable section

namespace Vegas.Examples.OddsEvensConcurrent

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability
open OddsEvens

/-- The declared payouts leave a player that fails a reveal at most what it gets otherwise. -/
theorem failures_unprofitable : setup.FailuresUnprofitable (fun _ => ()) sourceUtility :=
  fun failing completing _ who failed _ =>
    (cash_zero_of_failedReveals (setup.parameterOutcome (fun _ => ()) failing) who failed).trans_le
      (sourceUtility_bounds (setup.parameterOutcome (fun _ => ()) completing) who).1

/-- The compiled concurrent clients are a Nash equilibrium of the ledger for the payouts written
in the program, with no forfeit. -/
theorem native_equilibrium_declared_payouts :
    IsεNash (serviceGame setup dependencies serviceDuration leaks serviceScheduler serviceHorizon)
      (setup.graphConfigPayoff dependencies (fun _ => ()) sourceUtility) 0 clients :=
  (native_compileIntendedExtension_isεNash_iff setup dependencies serviceDuration leaks
    serviceScheduler (fun _ => 2) serviceContract relaxed wellFormed serviceTimely (fun _ => ())
    sourceUtility uniformAssessment.strategy target target_extends finiteBindingTypes
    (fun who => ⟨200, fun outcome => abs_le.mpr
      ⟨by linarith [(sourceUtility_bounds outcome who).1], (sourceUtility_bounds outcome who).2⟩⟩)
    failures_unprofitable 0 0).mp uniform_isNash

end Vegas.Examples.OddsEvensConcurrent
