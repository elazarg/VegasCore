module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.CorrelatedInitialBits.Service
public import Vegas.Game.SharedSignalImplementation
public import Vegas.Game.IntendedEquilibriumExistence

@[expose] public section

/-! # Equilibrium existence in the privately correlated Odds–Evens game -/

noncomputable section

namespace Vegas.Examples.CorrelatedInitialBits.Service

open SourceProgram

/-- At least one intended sequential equilibrium of the concrete game exists. -/
theorem intended_equilibrium_exists :
    ∃ assessment, setup.IntendedSequentialEquilibrium (fun _ => ()) utility assessment :=
  setup.exists_intendedSequentialEquilibrium (fun _ => ()) utility

local notation "raw" => bounds.rawMenu timeouts leaks
local notation "initial" => Vegas.initialDistribution setup
local notation "ledger" => Interaction.ReactiveApplication.ResponseMenu.information (raw)
  initial horizon scheduler

/-- Every intended sequential equilibrium of the correlated-bit game is realized by
a sequential equilibrium of the periodic raw ledger game on the original correlated prior. -/
theorem sequentialEquilibrium_preserved (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium (fun _ => ()) utility intended) :
    ∃ A : (ledger).BehavioralAssessment,
      A.IsSequentialEquilibrium ((raw).decisionInformationAntichain initial horizon scheduler)
        ((raw).bounded initial horizon scheduler).wellFoundedHistories
        (fun who h => (specification false).game.payoff who h.state) ∧
      (((raw).run initial horizon scheduler A.strategy).bind fun h =>
        (specification false).game.observation h.state) =
        (setup.intendedModel.runBehavioral intended.strategy (instructionCount program + 1)).map
          (intendedReadoutExclusion setup (fun _ => ()) utility (fun _ => 0)) := by
  obtain ⟨a, _, law, se⟩ := sharedSignal.preservesImplementation signal_supported
    specification false (fun _ => rfl) (fun _ => rfl) intended equilibrium
  rw [ClientGame.implementationProblem_law] at law
  refine ⟨a, ?_, ?_⟩
  · simpa only [ClientGame.implementationProblem,
      GameTheory.Protocol.InformationModel.sequentialProblem, ClientGame.payoff,
      Setup.conditionInitial_exclusionBase] using! se
  · simpa only [Setup.intendedImplementationProblem, ClientGame.observation, ClientGame.settlement,
      Setup.conditionInitial_exclusionBase] using! law

end Vegas.Examples.CorrelatedInitialBits.Service
