module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.IntendedPreservation
public import GameTheory.Analysis.Protocol.SequentialExistence

@[expose] public section

/-! # A finite intended game has a sequential equilibrium -/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The game of a program, with or without omissions, has a sequential equilibrium for every
payoff if it has finitely many histories. -/
theorem Setup.exists_sequentialEquilibrium_of_payoff [Finite Player]
    (setup : Setup (Player := Player) (L := L)) (omits : Bool)
    [Finite (setup.offeredProtocol omits).History]
    (payoff : Player → (setup.offeredProtocol omits).History → ℝ) :
    ∃ assessment : (setup.offeredModel omits).BehavioralAssessment,
      assessment.IsSequentialEquilibrium
        (setup.offeredModel_decisionRecall omits).decisionInformationAntichain
        (setup.offered_bounded omits).wellFoundedHistories payoff := by
  have := Fintype.ofFinite Player
  let fallback (who : Player) : (setup.offeredModel omits).Policy who
    | none => ⟨none, rfl⟩
    | some view => ⟨_, (ProtocolView.offeredMenu_nonempty omits who setup.program view).choose_spec⟩
  exact (setup.offeredModel omits).exists_sequentialEquilibrium
    (setup.offeredModel_decisionRecall omits) fallback payoff
    (setup.offered_bounded omits).wellFoundedHistories

/-- The intended game of a setup with finitely many histories has a sequential equilibrium. -/
theorem Setup.exists_intendedSequentialEquilibrium [Finite Player]
    (setup : Setup (Player := Player) (L := L)) [Finite setup.intendedProtocol.History]
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) :
    ∃ assessment, setup.IntendedSequentialEquilibrium parameter utility assessment :=
  setup.exists_sequentialEquilibrium_of_payoff false _

end Vegas.SourceProgram
