module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.Setup
public import Vegas.Game.Program.EquilibriumExistence
public import Vegas.Game.Program.IntendedProfile

@[expose] public section

/-! # Sequential-equilibrium existence for the intended Odds–Evens game -/

noncomputable section

namespace Vegas.Examples.OddsEvens

open SourceProgram GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

/-- Finite-game existence for the actual intended source game. This statement
does not identify the assessment with the particular uniform-bit strategy. -/
theorem intended_equilibrium_exists :
    ∃ assessment : setup.intendedModel.BehavioralAssessment,
      assessment.IsSequentialEquilibrium setup.intended_decision_antichain
        setup.intended_bounded.wellFoundedHistories
        (fun who final => (setup.protocolReadout final.state).elim 0
          (fun terminal => sourceUtility (setup.parameterOutcome (fun _ => ()) terminal) who)) := by
  exact setup.exists_intendedSequentialEquilibrium (fun _ => ()) sourceUtility

end Vegas.Examples.OddsEvens
