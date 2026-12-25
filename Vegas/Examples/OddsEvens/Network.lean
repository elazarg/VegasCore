module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.ProgramNetwork
public import Vegas.Examples.OddsEvens.FullSource

@[expose] public section

/-! # Odds–Evens over a network

Each player can omit its commitment or its disclosure. A player that does so receives nothing,
and never less than nothing otherwise. So every law of results in sequential equilibrium is
kept, also on a network where messages can be late and lost, and where everyone sees a
disclosure while it is pending (`Vegas.Examples.OddsEvens.mempool_results_subset`). This
includes the equilibria in which a player omits an action on purpose.
-/

noncomputable section

namespace Vegas.Examples.OddsEvens

open GameTheory SourceProgram SourceProgram.Setup

instance : setup.Elementary where
  certain := ⟨_, rfl⟩
  finite := finiteBindingTypes
  wellFormed := wellFormed
  accepts := ⟨fun _ _ => rfl, fun _ _ => rfl, trivial⟩

/-- The payoff of the program at its end. -/
def settlement (who : Player) (state : setup.ProtocolState) : ℝ :=
  (setup.protocolReadout state).elim 0 fun final =>
    sourceUtility (setup.parameterOutcome (fun _ => ()) final) who

/-- A player that failed receives nothing. -/
theorem settles : Settles settlement fun _ _ => 0 := by
  intro who state trace stopped gone
  obtain ⟨final, read⟩ := setup.exists_protocolReadout_of_terminal (.values setup.program)
    (state := some state) stopped
  unfold settlement
  rw [read]
  exact cash_zero_of_failedReveals _ who (failedReveals_pos_of_defaulted trace gone read)

/-- The program over a network on which everyone sees pending messages. -/
abbrev mempool (patience : ℕ) (q : ℝ) (nonneg : 0 ≤ q) (proper : q ≤ 1) :
    RecordGame.Network settles.deadlines :=
  settles.mempool patience q nonneg proper

/-- Every law of results of the program is kept if messages can be late and lost, and everyone
sees them while they are pending. -/
theorem mempool_results_subset (patience : ℕ) (q : ℝ) (nonneg : 0 ≤ q) (proper : q ≤ 1) :
    setup.Results (.values program) settlement ⊆
      PMF.map (Settles.read (mempool patience q nonneg proper)) ''
        (mempool patience q nonneg proper).game.Results
          (mempool patience q nonneg proper).utility :=
  settles.results_subset _

/-- The same holds for the laws of results if everyone has to follow the rules. -/
theorem intended_results_kept (N : RecordGame.Network settles.deadlines)
    {intended : setup.intendedModel.BehavioralAssessment}
    (equilibrium : setup.IntendedSequentialEquilibrium (fun _ => ()) sourceUtility intended) :
    ∃ law ∈ N.game.Results N.utility,
      law.map (fun state => setup.protocolReadout (Settles.read N state)) =
        (setup.intendedModel.runBehavioralTerminalFrom
          setup.intended_bounded.wellFoundedHistories intended.strategy
          setup.intendedProtocol.initHistory).map
            fun final => setup.protocolReadout final.state :=
  Setup.intended_results_kept (fun _ => ()) sourceUtility settles
    (fun who state final read _ => by unfold settlement; rw [read]; rfl)
    (fun _ _ _ who => (sourceUtility_bounds _ who).1) N equilibrium

end Vegas.Examples.OddsEvens
