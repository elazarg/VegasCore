module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.CorrelatedInitialBits.Model
public import Vegas.Game.CommonInitialSignal
public import Vegas.Game.ConditionedSourceRationality

@[expose] public section

/-! # Remembered common-bit components at actual source information sets -/

noncomputable section

namespace Vegas.Examples.CorrelatedInitialBits

open SourceProgram GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

/-- Each player's actual initial observation determines the common bit on
the prior's support, despite the absence of public initial cells. -/
theorem sharedSignal : setup.SharesInitialSignal signal := by
  intro who first second firstMember secondMember observed
  obtain ⟨first, rfl⟩ := initialDistribution_support first firstMember
  obtain ⟨second, rfl⟩ := initialDistribution_support second secondMember
  cases who
  · have bits := congrArg (fun view : SourceObservation simpleExpr false context =>
      view.cells 0 (.privateInput false .bool) .here) observed
    exact Option.some.inj bits
  · have bits := congrArg (fun view : SourceObservation simpleExpr true context =>
      view.cells 1 (.privateInput true .bool) (.there .here)) observed
    exact Option.some.inj bits

/-- The exact proportional Bayes adapter applies to this correlated source,
with its information-fiber premise proved from the actual private views. -/
theorem conditional_bayesBelief (bit : Bool)
    (policies : ∀ who, setup.intendedModel.BehavioralPolicy who) (who : Player)
    (site : (setup.conditionInitial signal bit).intendedModel.InformationSite who)
    (conditionalPositive : 0 < (setup.conditionInitial signal bit).intendedModel.informationMass
      (fun who => setup.conditionInitial_policy signal bit who (policies who)) who site)
    (globalPositive : 0 < setup.intendedModel.informationMass policies who
      (setup.conditionInitial_informationSite signal bit (signal_supported bit) site)) :
    ((setup.conditionInitial signal bit).intendedModel.bayesBelief
      (fun who => setup.conditionInitial_policy signal bit who (policies who)) who site
        ((setup.conditionInitial signal bit).intended_decision_antichain who site)
        conditionalPositive).map
          (setup.conditionInitial_informationHistory signal bit (signal_supported bit) who site.1) =
      setup.intendedModel.bayesBelief policies who
        (setup.conditionInitial_informationSite signal bit (signal_supported bit) site)
          (setup.intended_decision_antichain who _) globalPositive :=
  setup.conditionInitial_bayesBelief signal bit (signal_supported bit) policies site
    (sharedSignal.sourceFiber bit (signal_supported bit) who site) _ _
    conditionalPositive globalPositive

/-- Conditioning the intended game on either privately observed common bit
preserves the supplied sequential equilibrium, including its off-path beliefs. -/
theorem conditional_intended_equilibrium (bit : Bool) {Parameter : Type}
    (parameter : State simpleExpr setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (assessment : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility assessment) :
    (setup.conditionInitial signal bit).IntendedSequentialEquilibrium parameter utility
      (setup.conditionInitial_assessment signal bit (signal_supported bit)
        (sharedSignal.sourceFiber bit (signal_supported bit)) assessment) :=
  setup.conditionInitial_intendedSequentialEquilibrium signal bit (signal_supported bit)
    (sharedSignal.sourceFiber bit (signal_supported bit)) parameter utility assessment equilibrium

end Vegas.Examples.CorrelatedInitialBits
