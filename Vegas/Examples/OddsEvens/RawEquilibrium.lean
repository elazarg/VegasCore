module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.Service
public import Vegas.Examples.OddsEvens.FairDistribution
public import Vegas.Examples.OddsEvens.Equilibrium
public import Vegas.Game.SequentialCompilation
public import Vegas.Game.ClientFunding
public import Vegas.Pending.ThinnedCountCollection

@[expose] public section

/-! # Funded raw equilibrium under positive reaction and inclusion latency -/

noncomputable section

namespace Vegas.Examples.OddsEvensRaw

open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

open OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "steps" => OddsEvensService.horizon
local notation "serviceScheduler" => OddsEvensService.scheduler

def halfRate : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

abbrev evidenceService :=
  EvidenceReportService.thinned (Evidence := CountEvidence OddsEvens.compiled) halfRate halfRate

/-- Each actual evidence item is collected with probability exactly one quarter. -/
theorem collection_probability (actual : List (CountEvidence OddsEvens.compiled))
    (evidence : CountEvidence OddsEvens.compiled) (member : evidence ∈ actual) :
    ((evidenceService.sample actual).toOuterMeasure
      {collected | evidence ∈ collected}).toReal = 1 / 4 := by
  have mass := EvidenceReportService.thinned_collection_mass halfRate halfRate
    actual evidence member
  norm_num [halfRate] at mass
  exact mass

/-- The source, service and audit certificates of the two-player runtime. -/
def specification : Vegas.ClientSpec
    OddsEvens.setup rt leaks Vegas.Examples.OddsEvens.bounds steps serviceScheduler
    (fun _ => ()) Vegas.Examples.OddsEvens.sourceUtility (fun _ => 0) where
  finiteNature := by change app.FiniteNature initial serviceScheduler; infer_instance
  wellFormed := Vegas.Examples.OddsEvens.wellFormed
  prior := .independent Vegas.Examples.OddsEvens.signal Vegas.Examples.OddsEvens.independent
    Vegas.Examples.OddsEvens.observable
  delay := fun _ => 3
  bound := fun _ => 2
  opportunity := OddsEvensService.contract.opportunity
  inclusion := OddsEvensService.contract.inclusion
  completes := OddsEvensService.contract.completes
  timely := PeriodicService.timely (graph := OddsEvens.compiled)
  exitBelow := fun _ terminal _ who =>
    (Vegas.Examples.OddsEvens.sourceUtility_bounds
      (OddsEvens.setup.parameterOutcome (fun _ => ()) terminal) who).1
  outputValues := Vegas.Examples.OddsEvens.outputValues
  inputValues := Vegas.Examples.OddsEvens.inputValues
  capacity := Vegas.Examples.OddsEvens.candidateCapacity
  evidenceService := evidenceService
  observationRate := fun _ => halfRate.val
  deliveryRate := fun _ => halfRate.val
  delivery_nonnegative := fun _ => by norm_num [halfRate]
  coverage := thinnedCountEvidence_coverage halfRate halfRate
  deposit := fun _ => 800
  deposit_nonnegative := fun _ => by norm_num
  funded compliant deviating who := by
    have compared := ClientSpec.basePayoffGap_le_of_readoutBounds
      (setup := OddsEvens.setup) (timeouts := rt) (parameter := fun _ => ())
      (utility := Vegas.Examples.OddsEvens.sourceUtility) (excludedPayoff := fun _ => 0)
      (leaks := leaks) (fun _ => 0) (fun _ => 200)
      (fun _ i => Vegas.Examples.OddsEvens.sourceUtility_bounds _ i)
      compliant.1.state deviating.1.state who
    norm_num [halfRate] at compared ⊢
    exact compared

/-- Every intended source equilibrium has a clean raw-runtime realization under
the concrete two-player service and imperfect audit. -/
theorem intended_equilibrium_preserved
    (intended : OddsEvens.setup.intendedModel.BehavioralAssessment)
    (equilibrium :
      OddsEvens.setup.IntendedSequentialEquilibrium (fun _ => ()) OddsEvens.sourceUtility
        intended) :
    let raw := OddsEvens.bounds.rawMenu rt leaks
    let observe := app.stateTraffic
    let audit := countAudit rt leaks
      evidenceService.sample
    let settle := specification.settlement
    ∃ target : (raw.information initial steps serviceScheduler).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (raw.decisionInformationAntichain initial steps serviceScheduler)
        (raw.bounded initial steps serviceScheduler).wellFoundedHistories
        (fun who final => specification.payoff who final.state) ∧
      (∀ final ∈ (raw.run initial steps serviceScheduler target.strategy).support,
        ∀ control, final.state = some control →
          control.execution.application.config.defaulted = ∅) ∧
      (∀ final ∈ (raw.run initial steps serviceScheduler target.strategy).support,
        ∀ who, TerminalAudit.charge observe audit final.state who = 0) ∧
      (raw.run initial steps serviceScheduler target.strategy).bind
        (fun final => (settle final.state).map fun payoffs =>
          (sourceReadout OddsEvens.setup rt leaks final.state, payoffs)) =
        (OddsEvens.setup.intendedModel.runBehavioral intended.strategy
          (instructionCount OddsEvens.setup.program + 1)).map
          (intendedReadoutExclusion OddsEvens.setup (fun _ => ()) OddsEvens.sourceUtility
            (fun _ => 0)) := by
  intro raw observe audit settle
  let : app.FiniteNature (Vegas.initialDistribution OddsEvens.setup) serviceScheduler :=
    (inferInstance : app.FiniteNature initial serviceScheduler)
  obtain ⟨compiled⟩ := Vegas.intended_raw_sequentialEquilibrium_preserved
    specification intended equilibrium
  let target := compiled.assessment
  have rational := compiled.equilibrium
  have clear := compiled.noDefaults
  have noCharges := compiled.noCharges
  have joint := compiled.outcomeDistribution_eq
  refine ⟨target, ?_, clear, noCharges, joint⟩
  exact rational

/-- The actual forced-exit runtime realizes the fair independent-bit source
assessment, with its complete typed/payoff law and expected payoff one hundred. -/
theorem fair_equilibrium_exists :
    let raw := OddsEvens.bounds.rawMenu rt leaks
    let observe := app.stateTraffic
    let audit := countAudit rt leaks
      evidenceService.sample
    let settle := specification.settlement
    ∃ target : (raw.information initial steps serviceScheduler).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (raw.decisionInformationAntichain initial steps serviceScheduler)
        (raw.bounded initial steps serviceScheduler).wellFoundedHistories
        (fun who final => specification.payoff who final.state) ∧
      (∀ final ∈ (raw.run initial steps serviceScheduler target.strategy).support,
        ∀ control, final.state = some control →
          control.execution.application.config.defaulted = ∅) ∧
      (∀ final ∈ (raw.run initial steps serviceScheduler target.strategy).support,
        ∀ who, TerminalAudit.charge observe audit final.state who = 0) ∧
      (raw.run initial steps serviceScheduler target.strategy).bind
        (fun final => (settle final.state).map fun payoffs =>
          (sourceReadout OddsEvens.setup rt leaks final.state, payoffs)) =
              OddsEvens.uniformJointDistribution ∧
      ∀ who, expect (
        (raw.run initial steps serviceScheduler target.strategy).bind
        (fun final => (settle final.state).map fun payoffs =>
          (sourceReadout OddsEvens.setup rt leaks final.state, payoffs)))
          (fun realized => realized.2 who) = 100 := by
  intro raw observe audit settle
  obtain ⟨target, rational, clear, noCharges, joint⟩ :=
    intended_equilibrium_preserved OddsEvens.uniformAssessment (by
      exact OddsEvens.uniformAssessment_equilibrium)
  have sourceDistribution := OddsEvens.uniform_source_joint_distribution
  have actual := joint.trans sourceDistribution
  refine ⟨target, rational, clear, noCharges, actual, ?_⟩
  intro who
  rw [actual]
  exact OddsEvens.uniformJointDistribution_expected_payoff who

end Vegas.Examples.OddsEvensRaw
