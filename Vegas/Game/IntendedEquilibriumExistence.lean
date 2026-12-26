module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.IntendedPreservation
public import GameTheory.Analysis.Protocol.SequentialExistence

@[expose] public section

/-! # A finite intended game has a sequential equilibrium -/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- An intended game with finitely many histories has a sequential equilibrium for every payoff. -/
theorem Setup.exists_sequentialEquilibrium_of_payoff [Finite Player]
    (setup : Setup (Player := Player) (L := L)) [Finite setup.intendedProtocol.History]
    (payoff : Player → setup.intendedProtocol.History → ℝ) :
    ∃ assessment : setup.intendedModel.BehavioralAssessment,
      assessment.IsSequentialEquilibrium setup.intended_decision_antichain
        setup.intended_bounded.wellFoundedHistories payoff := by
  have := Fintype.ofFinite Player
  let fallback (who : Player) : setup.intendedModel.Policy who
    | none => ⟨none, rfl⟩
    | some view => ⟨_, (ProtocolView.offeredMenu_nonempty false who setup.program view).choose_spec⟩
  exact setup.intendedModel.exists_sequentialEquilibrium (setup.offeredModel_decisionRecall false)
    fallback payoff setup.intended_bounded.wellFoundedHistories

/-- The intended game of a setup with finitely many histories has a sequential equilibrium. -/
theorem Setup.exists_intendedSequentialEquilibrium [Finite Player]
    (setup : Setup (Player := Player) (L := L)) [Finite setup.intendedProtocol.History]
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) :
    ∃ assessment, setup.IntendedSequentialEquilibrium parameter utility assessment :=
  setup.exists_sequentialEquilibrium_of_payoff _

end Vegas.SourceProgram
