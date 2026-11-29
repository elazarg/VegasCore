module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.OddsEvensTimed
public import VegasExperiments.AuditedTimedCompilation

@[expose] public section

/-! # Timed Odds–Evens with a local watcher and reserved settlement slots -/

noncomputable section

namespace VegasExperiments.OddsEvensLocalSettlement

open Vegas Vegas.Examples Vegas.SourceProgram Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability

open OddsEvensTimed (PlayerDelay app scheduler menu specification routedDelivery
  routed_step_agreement)
open OddsEvensBlockService (initial horizon)

abbrev Window := LocalCountSettlement.Window OddsEvens.compiled

/-- Certain collection prices a violation at the old guaranteed expected
charge of 200, from a collection probability of one quarter and deposit 800. -/
theorem deposit_eq (delay : PlayerDelay) (who : OddsEvens.Player) :
    AuditedTimedCompilation.deposit (specification delay) who = 200 := by
  norm_num [AuditedTimedCompilation.deposit, OddsEvensTimed.specification,
    OddsEvensBlockService.specification, OddsEvensBlockService.specificationFor,
    OddsEvensRaw.halfRate]

variable (delay : PlayerDelay) (route : OddsEvens.Player → (app delay).TrafficRecord → Nat)
  (sameBlock : ∀ who record, route who record = 0 ↔ delay who record.envelope = 0)

local notation "delivery" => routedDelivery delay route
local notation "agree" => routed_step_agreement delay route sameBlock
local notation "model" => TimedRuntime.information (app delay) (delivery) initial horizon
  (scheduler delay) (menu delay)
local notation "fuel" => (2 * horizon + 1)

variable (window : Window)

local notation "payoff" => AuditedTimedCompilation.payoff (specification delay) window
local notation "observation" => AuditedTimedCompilation.observation (specification delay) window

/-- Every intended Odds–Evens SE implements the same initialized typed and
cash law in the clocked runtime. This covers arbitrary variations of transit
times within the immediate and delayed classes, on every legal play. -/
theorem preserves
    (intended : OddsEvens.setup.intendedModel.BehavioralAssessment)
    (sourceEquilibrium : OddsEvens.setup.IntendedSequentialEquilibrium
      (fun _ => ()) OddsEvens.sourceUtility intended) :
    ∃ target : (model).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (TimedRuntime.decisionRecall_of_step_agreement (app delay) (delivery) initial horizon
          (scheduler delay) (menu delay) (agree)).decisionInformationAntichain
        (TimedRuntime.bounded_of_step_agreement (app delay) (delivery) initial horizon
          (scheduler delay) (menu delay) (agree)).wellFoundedHistories
        (fun who history => (payoff) who history.state) ∧
      IsNash ((model).toBehavioralGameForm fuel)
        (euPreference (fun history who => (payoff) who history.state)) target.strategy ∧
      ((model).runBehavioral target.strategy fuel).bind
        (fun history => (observation) history.state) =
        (OddsEvens.setup.intendedModel.runBehavioral intended.strategy
          (instructionCount OddsEvens.setup.program + 1)).map
          (intendedReadoutExclusion OddsEvens.setup (fun _ => ()) OddsEvens.sourceUtility
            (fun _ => 0)) :=
  AuditedTimedCompilation.preserves (specification delay) window (delivery) (agree)
    intended sourceEquilibrium

/-- Traffic and reports each travel for one tick. Two replay paths add copies
with the original packet identity, and the following block settles reports. -/
def oneTickWindow : Window where
  captureBound := 1
  reportBound := 1
  captureDelay := fun _ => 1
  replayOffsets := fun _ => [1, 2]
  reportDelay := fun _ => 1
  captures := fun _ => le_rfl
  delivers := fun _ => le_rfl

/-- A recipient's delayed route takes one tick in even emission blocks
and two in odd emission blocks. Immediate routes deliver in either block. -/
def alternatingRoute (delay : PlayerDelay) (who : OddsEvens.Player)
    (record : (app delay).TrafficRecord) : Nat :=
  if delay who record.envelope = 0 then 0 else record.observation.clock % 2 + 1

theorem alternating_sameBlock (delay : PlayerDelay) (who : OddsEvens.Player)
    (record : (app delay).TrafficRecord) :
    alternatingRoute delay who record = 0 ↔ delay who record.envelope = 0 := by
  unfold alternatingRoute
  split <;> simp_all

section Fair

variable (delay : PlayerDelay)

local notation "alternating" => routedDelivery delay (alternatingRoute delay)
local notation "alternating_agree" => routed_step_agreement delay (alternatingRoute delay)
  (alternating_sameBlock delay)
local notation "actual" => TimedRuntime.information (app delay) (alternating) initial horizon
  (scheduler delay) (menu delay)
local notation "cash" => AuditedTimedCompilation.payoff (specification delay) oneTickWindow
local notation "result" => AuditedTimedCompilation.observation (specification delay) oneTickWindow

/-- A concrete clock-dependent network and settlement window realize both
equilibrium notions and the exact fair joint law. -/
theorem fair_equilibrium :
    ∃ target : (actual).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (TimedRuntime.decisionRecall_of_step_agreement (app delay) (alternating) initial horizon
          (scheduler delay) (menu delay) (alternating_agree)).decisionInformationAntichain
        (TimedRuntime.bounded_of_step_agreement (app delay) (alternating) initial horizon
          (scheduler delay) (menu delay) (alternating_agree)).wellFoundedHistories
        (fun who history => (cash) who history.state) ∧
      IsNash ((actual).toBehavioralGameForm fuel)
        (euPreference (fun history who => (cash) who history.state)) target.strategy ∧
      ((actual).runBehavioral target.strategy fuel).bind
        (fun history => (result) history.state) = OddsEvens.uniformJointDistribution := by
  obtain ⟨target, sequential, nash, law⟩ :=
    preserves delay (alternatingRoute delay) (alternating_sameBlock delay) oneTickWindow
      OddsEvens.uniformAssessment OddsEvens.uniformAssessment_equilibrium
  exact ⟨target, sequential, nash, law.trans OddsEvens.uniform_source_joint_distribution⟩

end Fair

end VegasExperiments.OddsEvensLocalSettlement
