module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OddsEvens.Ledger
public import VegasExamples.OddsEvens.FairDistribution
public import VegasExamples.OddsEvens.Equilibrium
public import Vegas.Game.RecordForm.Withholding
public import Vegas.Game.Client.SequentialEquilibrium
public import Vegas.Game.Client.Funding
public import Vegas.Ledger.Audit.ThinnedCollection

@[expose] public section

/-! # Funded raw equilibrium under positive reaction and inclusion latency -/

noncomputable section

namespace Vegas.Examples.OddsEvensRaw

open SourceProgram Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

open OddsEvensLedger

local notation "rt" => OddsEvensLedger.deadlines
local notation "steps" => OddsEvensLedger.horizon
local notation "ledgerBuilder" => OddsEvensLedger.builder

def halfRate : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

abbrev evidenceCollector :=
  EvidenceCollector.thinned (Evidence := CountEvidence OddsEvens.compiled) halfRate halfRate

/-- Each actual evidence item is collected with probability exactly one quarter. -/
theorem collection_probability (actual : List (CountEvidence OddsEvens.compiled))
    (evidence : CountEvidence OddsEvens.compiled) (member : evidence ∈ actual) :
    ((evidenceCollector.sample actual).toOuterMeasure
      {collected | evidence ∈ collected}).toReal = 1 / 4 := by
  have mass := EvidenceCollector.thinned_collection_mass halfRate halfRate
    actual evidence member
  norm_num [halfRate] at mass
  exact mass

/-- The two-binding ledger with zero disqualification utility. The deposit covers the
ordinary payoff range at quarter evidence coverage. -/
def boundedSpecification
    (utility : Unit × PublicOutcome OddsEvens.program → OddsEvens.Player → ℝ)
    (upper stake : ℝ) (nonneg : 0 ≤ upper) (margin : upper ≤ stake / 4)
    (bounded : ∀ o i, 0 ≤ utility o i ∧ utility o i ≤ upper) :
    ClientSpec OddsEvens.setup rt leaks OddsEvens.bounds steps ledgerBuilder
      (fun _ => ()) utility (fun _ => 0) where
  finiteNature := by change app.FiniteNature initial ledgerBuilder; infer_instance
  wellFormed := Vegas.Examples.OddsEvens.wellFormed
  delay := fun _ => 3
  bound := fun _ => 2
  reaction := OddsEvensLedger.timely.reaction
  inclusion := OddsEvensLedger.timely.inclusion
  completes := OddsEvensLedger.timely.completes
  meets := Periodic.meets (graph := OddsEvens.compiled)
  disqualifiedPayoff_le := fun _ terminal _ who =>
    (bounded (OddsEvens.setup.parameterOutcome (fun _ => ()) terminal) who).1
  outputValues := Vegas.Examples.OddsEvens.outputValues
  inputValues := Vegas.Examples.OddsEvens.inputValues
  capacity := Vegas.Examples.OddsEvens.candidateCapacity
  game := ⟨evidenceCollector, fun _ => stake⟩
  observationRate := fun _ => halfRate.val
  deliveryRate := fun _ => halfRate.val
  delivery_nonnegative := fun _ => by norm_num [halfRate]
  coverage := thinnedCountEvidence_coverage halfRate halfRate
  deposit_nonnegative := fun _ => by linarith
  funded compliant deviating who := by
    have compared := ClientSpec.basePayoffGap_le_of_readoutBounds
      (setup := OddsEvens.setup) (deadlines := rt) (parameter := fun _ => ())
      (utility := utility) (disqualifiedPayoff := fun _ => 0) (leaks := leaks)
      (fun _ => 0) (fun _ => upper) (fun _ i => bounded _ i)
      compliant.1.state deviating.1.state who
    simp only [min_self, max_eq_right nonneg, sub_zero] at compared
    change _ ≤ halfRate.val * halfRate.val * stake
    norm_num [halfRate]
    linarith

/-- The Odds–Evens payoff range is two hundred. -/
def specification : ClientSpec OddsEvens.setup rt leaks OddsEvens.bounds steps ledgerBuilder
    (fun _ => ()) OddsEvens.sourceUtility (fun _ => 0) :=
  boundedSpecification OddsEvens.sourceUtility 200 800 (by norm_num) (by norm_num)
    OddsEvens.sourceUtility_bounds

/-- Every abstract source equilibrium has a clean realization on the raw ledger under
the concrete two-player ledger and imperfect audit. -/
theorem abstract_equilibrium_preserved
    (abstract : OddsEvens.setup.abstractModel.BehavioralAssessment)
    (equilibrium :
      OddsEvens.setup.AbstractSequentialEquilibrium (fun _ => ()) OddsEvens.sourceUtility
        abstract) :
    let raw := OddsEvens.bounds.rawMenu rt leaks
    let observe := app.stateTraffic
    let audit := countAudit rt leaks
      evidenceCollector.sample
    let settle := specification.game.settlement
    ∃ target : (raw.information initial steps ledgerBuilder).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (raw.decisionInformationAntichain initial steps ledgerBuilder)
        (raw.bounded initial steps ledgerBuilder).wellFoundedHistories
        (fun who final => specification.game.payoff who final.state) ∧
      (∀ final ∈ (raw.run initial steps ledgerBuilder target.strategy).support,
        ∀ control, final.state = some control →
          control.execution.application.config.disqualified = ∅) ∧
      (∀ final ∈ (raw.run initial steps ledgerBuilder target.strategy).support,
        ∀ who, TerminalAudit.charge observe audit final.state who = 0) ∧
      (raw.run initial steps ledgerBuilder target.strategy).bind
        (fun final => (settle final.state).map fun payoffs =>
          (sourceReadout OddsEvens.setup rt leaks final.state, payoffs)) =
        (OddsEvens.setup.abstractModel.runBehavioral abstract.strategy
          (instructionCount OddsEvens.setup.program + 1)).map
          (programReadoutDisqualification OddsEvens.setup (fun _ => ()) OddsEvens.sourceUtility
            (fun _ => 0)) := by
  intro raw observe audit settle
  let : app.FiniteNature (Vegas.initialDistribution OddsEvens.setup) ledgerBuilder :=
    (inferInstance : app.FiniteNature initial ledgerBuilder)
  obtain ⟨compiled⟩ := Vegas.abstract_raw_sequentialEquilibrium_preserved
    specification abstract equilibrium
  let target := compiled.assessment
  have rational := compiled.equilibrium
  have clear := compiled.noneDisqualified
  have noCharges := compiled.noCharges
  have joint := compiled.outcomeDistribution_eq
  refine ⟨target, ?_, clear, noCharges, joint⟩
  exact rational

/-- **Withholding is kept.** Every sequential equilibrium of Odds–Evens in which players may omit
actions is played on the audited ledger, with the same decisions, beliefs, results and payoffs. A
player that omits an action receives nothing. -/
theorem withholding_equilibrium_preserved
    {assessment : (OddsEvens.setup.omissionModel).BehavioralAssessment}
    (equilibrium : assessment.IsSequentialEquilibrium
      (OddsEvens.setup.offeredModel_decisionRecall true).decisionInformationAntichain
      (OddsEvens.setup.offered_bounded true).wellFoundedHistories
      (programPayoff (fun _ => ()) OddsEvens.sourceUtility (fun _ => 0))) :
    let raw := OddsEvens.bounds.rawMenu rt leaks
    ∃ target : (raw.information initial steps ledgerBuilder).BehavioralAssessment,
      AssessmentFidelity (.omissions (SourceProgram.Setup.independentInputs_of_eq_pure rfl)
        specification.finiteBindingTypes specification.wellFormed) rt leaks OddsEvens.bounds steps
        ledgerBuilder raw assessment target ∧
      target.IsSequentialEquilibrium
        (raw.decisionInformationAntichain initial steps ledgerBuilder)
        (raw.bounded initial steps ledgerBuilder).wellFoundedHistories
        (fun who final => specification.game.payoff who final.state) ∧
      (raw.run initial steps ledgerBuilder target.strategy).bind
          (fun final => specification.game.observation final.state) =
        ((OddsEvens.setup.omissionModel).runBehavioral assessment.strategy
          (instructionCount OddsEvens.setup.program + 1)).map
          (programReadoutDisqualification OddsEvens.setup (fun _ => ()) OddsEvens.sourceUtility
            (fun _ => 0)) := by
  obtain ⟨target, -, fidelity, rational, _, law⟩ :=
    Vegas.offered_raw_sequentialEquilibrium_preserved specification.toLedgerSpec
      (SourceProgram.Setup.independentInputs_of_eq_pure rfl)
      (SourceProgram.Setup.failedInputsIrrelevant_of_eq_pure rfl _ _) equilibrium
  exact ⟨target, fidelity, rational, law⟩

/-- **Fair play survives if players may omit their actions.** The game of Odds–Evens in which
players may omit actions has a sequential equilibrium in which everyone plays the fair bits as long
as nobody has failed. The audited ledger has one with the same results and payoffs. -/
theorem fair_withholding_equilibrium_exists :
    ∃ assessment : (OddsEvens.setup.omissionModel).BehavioralAssessment,
      assessment.IsSequentialEquilibrium
        (OddsEvens.setup.offeredModel_decisionRecall true).decisionInformationAntichain
        (OddsEvens.setup.offered_bounded true).wellFoundedHistories
        (programPayoff (fun _ => ()) OddsEvens.sourceUtility (fun _ => 0)) ∧
      (∀ who (site : (OddsEvens.setup.omissionModel).InformationSite who),
        OddsEvens.setup.failedView who site.1 = ∅ →
          (assessment.strategy who site.1).map Subtype.val =
            (OddsEvens.uniformProfile who site.1).map Subtype.val) ∧
      let raw := OddsEvens.bounds.rawMenu rt leaks
      ∃ target : (raw.information initial steps ledgerBuilder).BehavioralAssessment,
        target.IsSequentialEquilibrium
          (raw.decisionInformationAntichain initial steps ledgerBuilder)
          (raw.bounded initial steps ledgerBuilder).wellFoundedHistories
          (fun who final => specification.game.payoff who final.state) ∧
        (raw.run initial steps ledgerBuilder target.strategy).bind
          (fun final => specification.game.observation final.state) =
            OddsEvens.uniformJointDistribution := by
  obtain ⟨assessment, rational, decisions, law⟩ :=
    OddsEvens.setup.withholding_sequentialEquilibrium_preserved (fun _ => ())
      OddsEvens.sourceUtility (fun _ => 0) OddsEvens.finiteBindingTypes OddsEvens.wellFormed
      (fun _ _ _ who => (OddsEvens.sourceUtility_bounds _ who).1)
      OddsEvens.uniformAssessment_equilibrium
  obtain ⟨target, -, optimal, same⟩ := withholding_equilibrium_preserved rational
  exact ⟨assessment, rational, fun who site nobody => (decisions who site nobody).1, target,
    optimal, same.trans (law.trans OddsEvens.uniform_source_joint_distribution)⟩

/-- The actual ledger with a disqualification utility realizes the fair independent-bit source
assessment, with its complete typed/payoff law and expected payoff one hundred. -/
theorem fair_equilibrium_exists :
    let raw := OddsEvens.bounds.rawMenu rt leaks
    let observe := app.stateTraffic
    let audit := countAudit rt leaks
      evidenceCollector.sample
    let settle := specification.game.settlement
    ∃ target : (raw.information initial steps ledgerBuilder).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (raw.decisionInformationAntichain initial steps ledgerBuilder)
        (raw.bounded initial steps ledgerBuilder).wellFoundedHistories
        (fun who final => specification.game.payoff who final.state) ∧
      (∀ final ∈ (raw.run initial steps ledgerBuilder target.strategy).support,
        ∀ control, final.state = some control →
          control.execution.application.config.disqualified = ∅) ∧
      (∀ final ∈ (raw.run initial steps ledgerBuilder target.strategy).support,
        ∀ who, TerminalAudit.charge observe audit final.state who = 0) ∧
      (raw.run initial steps ledgerBuilder target.strategy).bind
        (fun final => (settle final.state).map fun payoffs =>
          (sourceReadout OddsEvens.setup rt leaks final.state, payoffs)) =
              OddsEvens.uniformJointDistribution ∧
      ∀ who, expect (
        (raw.run initial steps ledgerBuilder target.strategy).bind
        (fun final => (settle final.state).map fun payoffs =>
          (sourceReadout OddsEvens.setup rt leaks final.state, payoffs)))
          (fun realized => realized.2 who) = 100 := by
  intro raw observe audit settle
  obtain ⟨target, rational, clear, noCharges, joint⟩ :=
    abstract_equilibrium_preserved OddsEvens.uniformAssessment (by
      exact OddsEvens.uniformAssessment_equilibrium)
  have sourceDistribution := OddsEvens.uniform_source_joint_distribution
  have actual := joint.trans sourceDistribution
  refine ⟨target, rational, clear, noCharges, actual, ?_⟩
  intro who
  rw [actual]
  exact OddsEvens.uniformJointDistribution_expected_payoff who

end Vegas.Examples.OddsEvensRaw
