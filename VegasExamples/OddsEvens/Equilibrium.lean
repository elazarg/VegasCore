module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OddsEvens.Setup
public import Vegas.Game.Program.EquilibriumExistence
public import Vegas.Game.Program.AbstractProfile

@[expose] public section

/-! # Sequential-equilibrium existence for the abstract Odds–Evens game -/

noncomputable section

namespace Vegas.Examples.OddsEvens

open SourceProgram GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

/-- Finite-game existence for the actual abstract game with disqualification. This statement
does not identify the assessment with the particular uniform-bit strategy. -/
theorem abstract_equilibrium_exists :
    ∃ assessment : setup.abstractModel.BehavioralAssessment,
      assessment.IsSequentialEquilibrium setup.abstract_decision_antichain
        setup.abstract_bounded.wellFoundedHistories
        (fun who final => (setup.terminalConfig? final.state).elim 0
          (fun terminal => sourceUtility (setup.parameterOutcome (fun _ => ()) terminal) who)) := by
  exact setup.exists_abstractSequentialEquilibrium (fun _ => ()) sourceUtility

end Vegas.Examples.OddsEvens
