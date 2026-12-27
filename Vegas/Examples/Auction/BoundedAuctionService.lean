module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Auction.BoundedPrivateAuctionConditions
public import Vegas.Examples.Auction.BoundedPrivateValueAuctionSequential
public import Vegas.Ledger.Periodic.Delivery
public import Vegas.Ledger.Audit.ReportSelection
public import Interaction.MessageNetworkObservation
public import Vegas.Game.Nash.InitialDrawExit
public import Vegas.Game.Client.Funding
public import Vegas.Game.Client.Compiler
public import Vegas.Game.Client.Payments

@[expose] public section

/-! # A funded native runtime for the private-value auction -/

noncomputable section

namespace Vegas.Examples.BoundedAuctionService

open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement
open BoundedPrivateValueAuction
open CommitRevealAuction (Player)

abbrev game := setup uniformPrior

def leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph) :=
  MessageNetwork.ObservationRule.allPending

def timeouts : EventTimeouts graph := PeriodicService.timeouts graph

abbrev app := reactiveApplication timeouts leaks

def initialDistribution : PMF app.State := Vegas.initialDistribution game

abbrev horizon := PeriodicService.horizon

def scheduler : app.Scheduler := PeriodicService.delayedScheduler graph roster leaks

instance : leaks.FiniteSupport := inferInstanceAs
  MessageNetwork.ObservationRule.allPending.FiniteSupport

instance : app.FiniteNature initialDistribution scheduler where
  toFiniteEnvironment := inferInstance
  initial_finite := serviceInitialDistribution_support_finite game game.informationDependencies
  scheduler_finite _ _ := by
    rw [scheduler, PeriodicService.delayedScheduler, PMF.support_pure]
    exact Set.finite_singleton _

/-- The actual builder meets its contract on all raw histories. -/
theorem contract :
    AsyncContract timeouts leaks initialDistribution horizon scheduler (fun _ => 3)
      (fun _ => 2) := by
  have supplied := PeriodicService.delayedContract (graph := graph) (roster := roster)
    (leaks := leaks)
    (inputLaw := game.initialDistribution.map game.eventInputs)
    (by decide) (by intro event; fin_cases event <;> rfl)
  simpa only [timeouts, initialDistribution, PeriodicService.initial, scheduler,
    Vegas.initialDistribution,
    serviceInitialDistribution, PMF.map_comp, Function.comp_def] using supplied

def halfRate : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

abbrev evidenceService :=
  thinnedFirstCountReports (graph := graph) halfRate halfRate

/-- Each offending bidder's first forbidden witness is collected with probability one quarter. -/
theorem collection_probability (actual : List (CountEvidence graph))
    (evidence : CountEvidence graph) (member : evidence ∈ firstCountReports actual) :
    ((evidenceService.sample actual).toOuterMeasure
      {collected | evidence ∈ collected}).toReal = 1 / 4 := by
  rw [evidenceService, thinnedFirstCountReports_sample]
  have mass := EvidenceReportService.thinned_collection_mass halfRate halfRate
    (firstCountReports actual) evidence member
  norm_num [halfRate] at mass
  exact mass

/-- The bounded auction's utility bounds, message catalogue and funded audit
serve every joint valuation prior and every builder meeting the stated timing conditions. -/
def fundedSpecification (prior : PMF (Player → Bid)) (rt : EventTimeouts graph)
    (steps : Nat) (builder : ((reactiveApplication rt) leaks).Scheduler)
    (finiteNature : ((reactiveApplication rt) leaks).FiniteNature (Vegas.initialDistribution
      (setup prior))
      builder) (delay bound : graph.EventId → Nat)
    (service : AsyncContract rt leaks (Vegas.initialDistribution
      (setup prior)) steps builder delay bound)
    (timely : AsyncTimely rt delay bound) :
    ClientSpec (setup prior) rt leaks bounds steps builder values utility (fun _ => -6) where
  finiteNature := finiteNature
  wellFormed := wellFormed prior
  delay := delay
  bound := bound
  opportunity := service.opportunity
  inclusion := service.inclusion
  completes := service.completes
  timely := timely
  exitBelow := fun _ terminal _ who => (utility_bounds _ who).1
  outputValues := outputValues
  inputValues := inputValues
  capacity := candidateCapacity
  game := ⟨evidenceService, fun _ => 48⟩
  observationRate := fun _ => halfRate.val
  deliveryRate := fun _ => halfRate.val
  delivery_nonnegative := fun _ => by norm_num [halfRate]
  coverage := thinnedFirstCountReports_coverage halfRate halfRate
  deposit_nonnegative := fun _ => by norm_num
  funded compliant deviating who := by
    have compared := ClientSpec.basePayoffGap_le_of_readoutBounds
      (setup := setup prior) (timeouts := rt) (parameter := values) (utility := utility)
      (disqualifiedPayoff := fun _ => -6) (leaks := leaks) (fun _ => -6) (fun _ => 6)
      (fun _ i => utility_bounds _ i) compliant.1.state deviating.1.state who
    norm_num [halfRate] at compared ⊢
    exact compared

/-- Independent uniform bids on the periodic full-pending service. -/
def specification : ClientSpec game timeouts leaks bounds horizon scheduler
    values utility (fun _ => -6) :=
  fundedSpecification uniformPrior timeouts horizon scheduler
    (inferInstanceAs (app.FiniteNature initialDistribution scheduler)) _ _ contract
    (PeriodicService.timely (graph := graph))

/-- **Withholding is kept with private values.** Every sequential equilibrium of the auction in
which bidders may omit actions is played on the audited ledger, with the same decisions, beliefs,
results and payoffs. -/
theorem withholding_equilibrium_preserved
    {assessment : (game.offeredModel true).BehavioralAssessment}
    (equilibrium : assessment.IsSequentialEquilibrium
      (game.offeredModel_decisionRecall true).decisionInformationAntichain
      (game.offered_bounded true).wellFoundedHistories
      (programPayoff values utility (fun _ => -6))) :
    let raw := bounds.rawMenu timeouts leaks
    ∃ target : (raw.information initialDistribution horizon scheduler).BehavioralAssessment,
      AssessmentFidelity (.exits independentInputs specification.finiteBindingTypes
        specification.wellFormed) timeouts leaks bounds horizon scheduler raw assessment target ∧
      target.IsSequentialEquilibrium
        (raw.decisionInformationAntichain initialDistribution horizon scheduler)
        (raw.bounded initialDistribution horizon scheduler).wellFoundedHistories
        (fun who final => specification.game.payoff who final.state) ∧
      (raw.run initialDistribution horizon scheduler target.strategy).bind
          (fun final => specification.game.observation final.state) =
        ((game.offeredModel true).runBehavioral assessment.strategy
          (instructionCount program + 1)).map
          (programReadoutDisqualification game values utility (fun _ => -6)) := by
  obtain ⟨target, fidelity, rational, _, law⟩ := Vegas.offered_raw_sequentialEquilibrium_preserved
    specification.toLedgerSpec independentInputs (failedInputsIrrelevant uniformPrior) equilibrium
  exact ⟨target, fidelity, rational, law⟩

/-- Shifting the auction's utility origin by 100 preserves its deposit of 48.
A funding interval forced to contain both zero and the shifted exit utility
would require more than the audit's expected charge of 12. -/
theorem shifted_utility_deposit (who : Player)
    (compliant : ((bounds.onePacketMenu timeouts leaks).protocol initialDistribution horizon
      scheduler).TerminalHistory)
    (deviating : ((bounds.rawMenu timeouts leaks).protocol initialDistribution horizon
      scheduler).TerminalHistory) :
    let shifted := specification.addUtilityConstant (fun _ => 100)
    shifted.game.deposit who = 48 ∧
    disqualificationBase game timeouts values (fun outcome i => utility outcome i + 100)
      (fun _ => -6 + 100) leaks deviating.1.state who -
    disqualificationBase game timeouts values (fun outcome i => utility outcome i + 100)
      (fun _ => -6 + 100) leaks compliant.1.state who ≤
        shifted.observationRate who * shifted.deliveryRate who * shifted.game.deposit who ∧
    ∀ lower upper : ℝ,
      halfRate.val * halfRate.val * shifted.game.deposit who <
        max 0 (max ((-6 : ℝ) + 100) upper) - min 0 (min ((-6 : ℝ) + 100) lower) := by
  let shifted := specification.addUtilityConstant (fun _ => 100)
  refine ⟨rfl, shifted.funded compliant deviating who, ?_⟩
  intro lower upper
  have exitIncluded : ((-6 : ℝ) + 100) ≤ max 0 (max ((-6 : ℝ) + 100) upper) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have zeroIncluded : min 0 (min ((-6 : ℝ) + 100) lower) ≤ 0 := min_le_left _ _
  calc
    halfRate.val * halfRate.val * shifted.game.deposit who = 12 := by
      change halfRate.val * halfRate.val * 48 = 12
      norm_num [halfRate]
    _ < (-6 : ℝ) + 100 := by norm_num
    _ ≤ max 0 (max ((-6 : ℝ) + 100) upper) - min 0 (min ((-6 : ℝ) + 100) lower) := by
      simpa only [sub_zero] using sub_le_sub exitIncluded zeroIncluded

/-- One selected raw assessment retains the truthful source assessment and its physical clients. -/
def compilation : ClientCompilation specification (truthfulAssessment uniformPrior) :=
  specification.compile (truthfulAssessment uniformPrior)
    (truthfulAssessment_equilibrium uniformPrior)

abbrev raw := bounds.rawMenu timeouts leaks

abbrev model := raw.information initialDistribution horizon scheduler

/-- A bidder incurs a disqualification cost of six plus its private initial valuation. -/
def valuationExit (types : Player → Bid) (who : Player) : ℝ := -6 - (types who).val

/-- Bounds on every terminal payoff relative to this bidder’s own outside option. -/
theorem netValuationExit_bounds (outcome : (Player → Bid) × PublicOutcome program)
    (who : Player) : 0 ≤ netOfInitialExit utility valuationExit outcome who ∧
      netOfInitialExit utility valuationExit outcome who ≤ 18 := by
  have value : (0 : ℝ) ≤ (outcome.1 who).val ∧ ((outcome.1 who).val : ℝ) ≤ 6 := by
    exact_mod_cast (outcome.1 who).property
  obtain ⟨lo, hi⟩ := utility_bounds outcome who
  unfold netOfInitialExit valuationExit
  constructor <;> linarith [value.1, value.2]

/-- At one-quarter coverage, a deposit of 72 funds the normalized payoff range [0, 18]. -/
def valuationExitSpecification : ClientSpec game timeouts leaks bounds horizon scheduler
    values (netOfInitialExit utility valuationExit) (fun _ => 0) where
  __ := specification
  exitBelow := fun _ terminal _ who => (netValuationExit_bounds _ who).1
  game := ⟨specification.game.evidenceService, fun _ => 72⟩
  deposit_nonnegative := fun _ => by norm_num
  funded compliant deviating who := by
    have compared := ClientSpec.basePayoffGap_le_of_readoutBounds
      (setup := game) (timeouts := timeouts) (parameter := values)
      (utility := netOfInitialExit utility valuationExit) (disqualifiedPayoff := fun _ => 0)
      (leaks := leaks) (fun _ => 0) (fun _ => 18) (fun _ i => netValuationExit_bounds _ i)
      compliant.1.state deviating.1.state who
    change _ ≤ halfRate.val * halfRate.val * 72
    norm_num [halfRate] at compared ⊢
    exact compared

/-- Truthful bidding has a ledger equilibrium with the valuation-dependent disqualification cost.
Its actual audited settlement has the truthful joint law in the auction's original units. -/
theorem truthful_valuationExit_equilibrium :
    let base := initialExitBase (setup := game) (timeouts := timeouts) (leaks := leaks)
      values utility valuationExit
    let audit := countAudit timeouts leaks valuationExitSpecification.game.evidenceService.sample
    ∃ compiled : ClientCompilation valuationExitSpecification (truthfulAssessment uniformPrior),
      compiled.assessment.IsSequentialEquilibrium
        (raw.decisionInformationAntichain initialDistribution horizon scheduler)
        (raw.bounded initialDistribution horizon scheduler).wellFoundedHistories
        (fun who h => TerminalAudit.utility base app.stateTraffic audit (fun _ => 72) h.state who) ∧
      ((raw.run initialDistribution horizon scheduler compiled.assessment.strategy).bind fun h =>
        (TerminalAudit.settlement base app.stateTraffic audit (fun _ => 72) h.state).map
          fun payoffs => (sourceReadout game timeouts leaks h.state, payoffs)) =
        (game.intendedModel.runBehavioral (truthfulAssessment uniformPrior).strategy
          (instructionCount program + 1)).map (fun h =>
            let readout := game.protocolReadout h.state
            (readout, fun who => readout.elim 0
              (fun result => utility (game.parameterOutcome values result) who))) :=
  intended_raw_sequentialEquilibrium_initialExit (setup := game) values utility valuationExit
    valuationExitSpecification _ (truthfulAssessment_equilibrium uniformPrior)

def jointDistribution :
    PMF (Option (Config Player simpleExpr program.terminalCtx) × (Player → ℝ)) :=
  uniformPrior.map (fun types =>
    (some (finalConfig types (types .alice) (types .bob)),
      surplus types (types .alice) (types .bob)))

def rawJointDistribution :
    PMF (Option (Config Player simpleExpr program.terminalCtx) × (Player → ℝ)) :=
  (raw.run initialDistribution horizon scheduler compilation.assessment.strategy).bind
    (fun final => specification.game.observation final.state)

private theorem intended_jointDistribution (prior : PMF (Player → Bid)) :
    (((setup prior).intendedModel.runBehavioral (truthfulAssessment prior).strategy
      (instructionCount program + 1)).map
      (programReadoutDisqualification (setup prior) values utility (fun _ => -6))) =
        prior.map (fun types => (some (finalConfig types (types .alice) (types .bob)),
          surplus types (types .alice) (types .bob))) := by
  have law := truthfulAssessment_joint_distribution prior
  refine Eq.trans ?_ law
  apply map_congr_on_support _
  intro final _supported
  refine Prod.ext rfl (funext fun who => ?_)
  exact (setup prior).intended_disqualificationReadoutUtility (wellFormed prior) values utility
    (fun _ => -6) final who

/-- For every joint valuation prior, including priors with missing type pairs,
every timely service realizes the truthful auction's exact joint law. -/
theorem truthful_every_prior (prior : PMF (Player → Bid)) (rt : EventTimeouts graph)
    (steps : Nat) (builder : ((reactiveApplication rt) leaks).Scheduler)
    (finiteNature : ((reactiveApplication rt) leaks).FiniteNature (Vegas.initialDistribution
      (setup prior))
      builder) (delay bound : graph.EventId → Nat)
    (service : AsyncContract rt leaks (Vegas.initialDistribution
      (setup prior)) steps builder delay bound)
    (timely : AsyncTimely rt delay bound) :
    let spec := fundedSpecification prior rt steps builder finiteNature delay bound service timely
    ∃ compiled : ClientCompilation spec (truthfulAssessment prior),
      (((bounds.rawMenu rt leaks).run (Vegas.initialDistribution (setup prior)) steps builder
        compiled.assessment.strategy).bind (fun final => spec.game.observation final.state)) =
          prior.map (fun types => (some (finalConfig types (types .alice) (types .bob)),
            surplus types (types .alice) (types .bob))) := by
  dsimp only
  let spec := fundedSpecification prior rt steps builder finiteNature delay bound service timely
  let compiled := spec.compile (truthfulAssessment prior) (truthfulAssessment_equilibrium prior)
  exact ⟨compiled, compiled.outcomeDistribution_eq.trans (intended_jointDistribution prior)⟩

private theorem raw_jointDistribution : rawJointDistribution = jointDistribution :=
  compilation.outcomeDistribution_eq.trans (intended_jointDistribution uniformPrior)

private theorem physical_jointDistribution :
    ((app.finish initialDistribution horizon scheduler compilation.clients none).bind
      specification.game.observation) = jointDistribution :=
  compilation.clients_outcomeDistribution.trans (intended_jointDistribution uniformPrior)

private theorem raw_readout_distribution :
    (raw.run initialDistribution horizon scheduler compilation.assessment.strategy).map
      (fun final => sourceReadout game timeouts leaks final.state) =
    (game.intendedModel.runBehavioral (truthfulAssessment uniformPrior).strategy
      (instructionCount program + 1)).map (fun final => game.protocolReadout final.state) := by
  have projected := congrArg (PMF.map Prod.fst) compilation.outcomeDistribution_eq
  have constant (final : (raw.protocol initialDistribution horizon scheduler).History) :
      (specification.game.settlement final.state).map
        (fun _ => sourceReadout game timeouts leaks final.state) =
      PMF.pure (sourceReadout game timeouts leaks final.state) := PMF.map_const _ _
  simp only [ClientGame.observation, PMF.map_bind, PMF.map_comp, Function.comp_def,
    programReadoutDisqualification] at projected
  simp_rw [constant] at projected
  exact projected

private theorem raw_clean
    (final : (raw.protocol initialDistribution horizon scheduler).History)
    (supported : final ∈ (raw.run initialDistribution horizon scheduler
      compilation.assessment.strategy).support) :
    ∃ (control : app.Control) (terminal : Config Player simpleExpr program.terminalCtx),
      final.state = some control ∧ control.execution.application.config.cut.Terminal ∧
      sourceReadout game timeouts leaks final.state = some terminal ∧
      control.execution.application.config.disqualified = ∅ ∧
      (∀ who, failedReveals program who (publicOutcome program terminal) = 0) ∧
      ∀ who, TerminalAudit.charge app.stateTraffic
        (countAudit timeouts leaks evidenceService.sample) final.state who = 0 := by
  have observed : sourceReadout game timeouts leaks final.state ∈
      ((game.intendedModel.runBehavioral (truthfulAssessment uniformPrior).strategy
        (instructionCount program + 1)).map
        (fun history => game.protocolReadout history.state)).support := by
    rw [← raw_readout_distribution]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
  have explicit := observed
  rw [truthfulAssessment_readout_distribution] at explicit
  obtain ⟨types, _present, same⟩ := (PMF.mem_support_map_iff _ _ _).mp explicit
  have read := same.symm
  obtain ⟨source, _reached, sourceRead⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  have sourceRead := sourceRead.trans read
  cases current : final.state with
  | none =>
      rw [current] at read
      cases read
  | some control =>
      have readAt : sourceReadout game timeouts leaks (some control) =
          some (finalConfig types (types .alice) (types .bob)) := by
        rw [← current]
        exact read
      have terminal : control.execution.application.config.cut.Terminal := by
        by_contra unfinished
        simp only [sourceReadout, serviceSourceReadout, Option.bind_some,
          unfinished, ite_false] at readAt
        cases readAt
      refine ⟨control, _, rfl, terminal, readAt,
        compilation.noneDisqualified final supported control current,
        game.intended_no_failed_reveals (wellFormed uniformPrior) source sourceRead, ?_⟩
      have evidenceSame : specification.game.evidenceService = evidenceService := rfl
      simpa only [current, evidenceSame] using compilation.noCharges final supported

private theorem physical_clean (state : app.ProtocolState)
    (supported : state ∈
      (app.finish initialDistribution horizon scheduler compilation.clients none).support) :
    ∃ (control : app.Control) (terminal : Config Player simpleExpr program.terminalCtx),
      state = some control ∧ control.execution.application.config.cut.Terminal ∧
      sourceReadout game timeouts leaks state = some terminal ∧
      control.execution.application.config.disqualified = ∅ ∧
      (∀ who, failedReveals program who (publicOutcome program terminal) = 0) ∧
      ∀ who, TerminalAudit.charge app.stateTraffic
        (countAudit timeouts leaks evidenceService.sample) state who = 0 := by
  have same : (raw.run initialDistribution horizon scheduler compilation.assessment.strategy).map
      (fun final => final.state) =
      app.finish initialDistribution horizon scheduler compilation.clients none :=
    compilation.clients_stateDistribution
  have transported : state ∈ ((raw.run initialDistribution horizon scheduler
      compilation.assessment.strategy).map (fun final => final.state)).support :=
    same.symm ▸ supported
  obtain ⟨final, present, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp transported
  exact raw_clean final present

private theorem jointDistribution_expected (who : Player) :
    expect jointDistribution (fun realized => realized.2 who) = 8 / 7 := by
  simpa only [jointDistribution, expect_map, Function.comp_def] using
    truthful_joint_distribution_expected who

/-- The selected raw equilibrium retains the intended assessment and its complete
truthful law under full pending observation; supported play is clean and funded. -/
theorem native_equilibrium :
    Nonempty (ClientAssessmentRefinement game timeouts leaks bounds horizon scheduler
      (truthfulAssessment uniformPrior) compilation.assessment) ∧
    compilation.assessment.IsSequentialEquilibrium
      (raw.decisionInformationAntichain initialDistribution horizon scheduler)
      (raw.bounded initialDistribution horizon scheduler).wellFoundedHistories
      (fun who final => specification.game.payoff who final.state) ∧
    (∀ who, raw.restrictPolicy initialDistribution horizon scheduler who (compilation.clients who) =
      compilation.assessment.strategy who) ∧
    (∀ final ∈ (raw.run initialDistribution horizon scheduler
      compilation.assessment.strategy).support,
      ∃ (control : app.Control) (terminal : Config Player simpleExpr program.terminalCtx),
        final.state = some control ∧ control.execution.application.config.cut.Terminal ∧
        sourceReadout game timeouts leaks final.state = some terminal ∧
        control.execution.application.config.disqualified = ∅ ∧
        (∀ who, failedReveals program who (publicOutcome program terminal) = 0) ∧
        ∀ who, TerminalAudit.charge app.stateTraffic
          (countAudit timeouts leaks evidenceService.sample) final.state who = 0) ∧
    (∀ state ∈ (app.finish initialDistribution horizon scheduler compilation.clients none).support,
      ∃ (control : app.Control) (terminal : Config Player simpleExpr program.terminalCtx),
        state = some control ∧ control.execution.application.config.cut.Terminal ∧
        sourceReadout game timeouts leaks state = some terminal ∧
        control.execution.application.config.disqualified = ∅ ∧
        (∀ who, failedReveals program who (publicOutcome program terminal) = 0) ∧
        ∀ who, TerminalAudit.charge app.stateTraffic
          (countAudit timeouts leaks evidenceService.sample) state who = 0) ∧
    rawJointDistribution = jointDistribution ∧
    ((app.finish initialDistribution horizon scheduler compilation.clients none).bind
      specification.game.observation) = jointDistribution ∧
    ∀ who, expect rawJointDistribution (fun realized => realized.2 who) = 8 / 7 ∧
      expect ((app.finish initialDistribution horizon scheduler compilation.clients none).bind
        specification.game.observation) (fun realized => realized.2 who) = 8 / 7 := by
  refine ⟨⟨compilation.refinement⟩, compilation.equilibrium, compilation.clients_strategy,
    raw_clean, physical_clean, raw_jointDistribution, physical_jointDistribution, ?_⟩
  intro who
  constructor
  · rw [raw_jointDistribution]
    exact jointDistribution_expected who
  · rw [physical_jointDistribution]
    exact jointDistribution_expected who

/-- The same selected assessment and physical clients retain the executable cash law. -/
theorem program_payments_preserved :
    ((raw.run initialDistribution horizon scheduler compilation.assessment.strategy).bind
      (fun final => specification.programPaymentObservation final.state)) =
        game.intendedPaymentDistribution (truthfulAssessment uniformPrior) ∧
    ((app.finish initialDistribution horizon scheduler compilation.clients none).bind
      specification.programPaymentObservation) =
        game.intendedPaymentDistribution (truthfulAssessment uniformPrior) := by
  exact ⟨intended_raw_programPayments_preserved game timeouts leaks bounds horizon scheduler
      values utility (fun _ => -6) specification (truthfulAssessment uniformPrior) compilation,
    compilation.clients_programPayments_preserved game timeouts leaks bounds horizon scheduler
      values utility (fun _ => -6) specification (truthfulAssessment uniformPrior)⟩

end Vegas.Examples.BoundedAuctionService
