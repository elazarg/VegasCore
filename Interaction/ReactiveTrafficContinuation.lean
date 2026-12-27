module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveTrafficState

@[expose] public section

/-! # Traffic evidence through actual ledger continuations

The ledger round evaluator and the canonical history evaluator preserve the
same traffic records. These results allow arbitrary responses and builders;
neither conformance nor eventual acceptance of an envelope is required.
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Protocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

theorem stateTraffic_reaches (initial : PMF app.State) (horizon : Nat)
    (builder : app.Builder)
    {first last : (app.protocol initial horizon builder).History} {fuel : Nat}
    (path : (app.protocol initial horizon builder).ReachesWithin fuel first last) :
    app.stateTraffic first.state <+: app.stateTraffic last.state := by
  rw [← app.trafficAudit_eq_stateTraffic initial horizon builder first.trace,
    ← app.trafficAudit_eq_stateTraffic initial horizon builder last.trace]
  exact app.trafficAudit_reaches initial horizon builder path

end Interaction.ReactiveApplication
