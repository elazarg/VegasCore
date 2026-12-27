module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.CompilerBudget

@[expose] public section

/-! # A funded receiver alone cannot implement the selected venue law -/

noncomputable section
namespace VegasTests.VenueDeposit

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Vegas.Examples
  Vegas.Examples.CoordinationService Vegas.Examples.OddsEvens Vegas.Examples.OddsEvensService
  Interaction GameTheory GameTheory.Enforcement

local notation "rt" => OddsEvensService.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon scheduler
local notation "bound" => ReactiveApplication.ResponseMenu.bounded (raw) initial horizon scheduler
local notation "recall" => ReactiveApplication.ResponseMenu.decisionRecall (raw) initial horizon
  scheduler
local notation "base" => disqualificationBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample

/-- With an unfunded sender, any receiver collateral leaves the selected law unimplementable. -/
theorem zero_sender_excludes_selected_law (receiver : ℝ) (funded : 0 ≤ receiver)
    (a : (model).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (recall).decisionInformationAntichain
      (bound).wellFoundedHistories (fun i h =>
        TerminalAudit.utility (base) app.stateTraffic (audit)
          (fun who => if who = even then 0 else receiver) h.state i)) :
    ((raw).run initial horizon scheduler a.strategy).map
      (fun h => sourceReadout setup rt leaks h.state) ≠
      (setup.intendedModel.runBehavioral assessment.strategy (instructionCount program + 1)).map
        (fun h => setup.protocolReadout h.state) := by
  intro preserves
  have impossible := sender_deposit_ge_of_preserving
    (fun who => if who = even then 0 else receiver)
    (fun who => by split <;> first | exact le_rfl | exact funded) a equilibrium preserves
  norm_num at impossible

/-- A budget can agree with the certified amount at all small stakes and still
fail the uniform compiler requirement at a higher stake. -/
example : ¬ UniformCompilerBudget (fun d => min d 1000) := by
  intro guarantee
  have tooSmall := guarantee.certified_le 2000 (by norm_num)
  norm_num at tooSmall

/-- A one-per-mille discount also fails when applied uniformly. -/
example : ¬ UniformCompilerBudget (fun d => (999 / 1000 : ℝ) * d) := by
  rw [uniformCompilerFraction_iff]
  norm_num

end VegasTests.VenueDeposit
