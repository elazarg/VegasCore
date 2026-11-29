module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerCompiler
public import VegasExperiments.TickLedgerPublication
public import Vegas.Game.IntendedPreservation
public import GameTheoryExtensions.Analysis.Protocol.BoundedSequentialIncentives

@[expose] public section

/-! # Outcome and incentive certificates for compiled tick-ledger clients -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime
  GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player Builder Watcher : Type} [DecidableEq Player] [DecidableEq Builder]
  [DecidableEq Watcher] [Fintype Player] [Fintype Watcher]
  {L : IExpr} [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)

abbrev realized := (game setup timeouts service).toBehavioralGameForm (service.settle + 1)
abbrev intendedGame := setup.intendedModel.toBehavioralGameForm
  (instructionCount setup.program + 1)

variable (intended : Profile setup.intendedModel.behavioralSignature) (fee : Player → Nat)

abbrev terminal := Option (Config Player L setup.program.terminalCtx)
local notation "target" => realized setup timeouts service
local notation "source" => intendedGame setup
local notation "strategy" => compile setup timeouts service intended fee
local notation "read" => readout setup timeouts service
def intendedReadout (history : setup.intendedProtocol.History) :=
  setup.protocolReadout history.state

local notation "interpret" => intendedReadout setup
local notation "memory" => TickLedger.decisionRecall service
  (compiledContract (Watcher := Watcher) setup timeouts)
  EventGraphRuntime.State.publicView EventGraphRuntime.State.playerView
local notation "horizon" => TickLedger.bounded service
  (compiledContract (Watcher := Watcher) setup timeouts)

variable {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)

local notation "payoff" => settledPayoff setup parameter utility forfeit

omit [Fintype Player] in
theorem intended_settledPayoff (formed : setup.WellFormed) :
    (fun history : setup.intendedProtocol.History => payoff (interpret history)) =
      fun history who => (interpret history).elim 0
        (fun value => utility (setup.parameterOutcome parameter value) who) := by
  funext history who
  cases reaches : interpret history with
  | none => rfl
  | some value =>
      have succeeded := setup.intended_no_failed_reveals formed history reaches who
      simp [settledPayoff, forfeitUtility, SourceProgram.Setup.parameterOutcome, succeeded]

/-- Honest outcome fidelity and one-sided deviation coverage are separate.
A faulty deviation may produce an outcome absent from the source as long
as an admissible source replacement matches or exceeds its payoff. -/
structure NashComparison (honestError deviationError : ℝ) : Prop where
  honest : PMF.WithinTV honestError (((target).play (strategy)).map read)
    (((source).play intended).map interpret)
  deviations : ∀ who (replacement : (target).sig.Strategy who),
    ∃ alternative : (source).sig.Strategy who,
      expect ((target).play (Profile.update (strategy) who replacement))
          (fun history => payoff (read history) who) ≤
        expect ((source).play (Profile.update intended who alternative))
          (fun history => payoff (interpret history) who) + deviationError

omit [Fintype Player] [DecidableEq Builder] [DecidableEq Watcher] [Fintype Watcher] in
theorem terminalPayoff_bounded (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width)
    (who : Player) (outcome : terminal setup) :
    |payoff outcome who| ≤ |low who| + |width| := by
  obtain ⟨lower, upper⟩ := bounds who outcome
  exact abs_le.mpr ⟨by linarith [neg_abs_le (low who), abs_nonneg width],
    by linarith [le_abs_self (low who), le_abs_self width]⟩

/-- Equilibrium and the outcome law are certified for the actual compiled
clients on the full menu. Bounds are on final settled payoffs, including
unfinished or forfeiting runs. -/
theorem preserves_approximateNash {honestError deviationError ε : ℝ}
    (formed : setup.WellFormed) (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width)
    (equilibrium : IsεNash (source) (fun history who => (interpret history).elim 0
      (fun value => utility (setup.parameterOutcome parameter value) who)) ε intended)
    (comparison : NashComparison setup timeouts service intended fee parameter utility forfeit
      honestError deviationError) :
    IsεNash (target) (fun history => payoff (read history))
      (ε + honestError * width + deviationError) (strategy) ∧
    PMF.WithinTV honestError (((target).play (strategy)).map read)
      (((source).play intended).map interpret) := by
  rw [← intended_settledPayoff setup parameter utility forfeit formed] at equilibrium
  refine ⟨?_, comparison.honest⟩
  have bounded := terminalPayoff_bounded setup parameter utility forfeit low width bounds
  have sourceOpt := (isεNash_iff_expect_le_of_integrable (form := source)
    (profile := intended) _ (fun policies who =>
      payoffIntegrable_of_bounded ((source).play policies) _ (fun result =>
        bounded who (interpret result)))).mp equilibrium
  apply (isεNash_iff_expect_le_of_integrable (form := target) (profile := strategy) _
    (fun policies who => payoffIntegrable_of_bounded ((target).play policies) _ (fun result =>
        bounded who (read result)))).mpr
  intro who replacement
  obtain ⟨alternative, compared⟩ := comparison.deviations who replacement
  have honest := comparison.honest.symm.expect_sub_le (payoff · who) (low who) width
    (fun outcome _ => bounds who outcome)
  simp only [expect_map, Function.comp_def] at honest
  linarith only [honest, compared, sourceOpt who alternative]

/-- Exact preservation needs exact honest outcomes and one-sided
deviation coverage with zero residual gain. -/
theorem preserves_exactNash (formed : setup.WellFormed) (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width)
    (equilibrium : IsNash (source) (euPreference (fun history who => (interpret history).elim 0
      (fun value => utility (setup.parameterOutcome parameter value) who))) intended)
    (comparison : NashComparison setup timeouts service intended fee parameter utility forfeit
      0 0) :
    IsNash (target) (euPreference (fun history => payoff (read history))) (strategy) ∧
    (((target).play (strategy)).map read) = (((source).play intended).map interpret) := by
  have result := preserves_approximateNash setup timeouts service intended fee parameter utility
    forfeit formed low width bounds ((isNash_iff_isεNash_zero _ _).mp equilibrium) comparison
  exact ⟨(isNash_iff_isεNash_zero _ _).mpr (by simpa only [zero_mul, add_zero] using result.1),
    result.2.eq_of_zero⟩

/-- Exact Nash can be lifted to SE once the continuation and belief
obligations of this particular target are established. -/
theorem sequential_of_exactNash
    (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width)
    (assessment : (game setup timeouts service).BehavioralAssessment)
    (clients : assessment.strategy = strategy)
    (root : IsNash (target) (euPreference (fun history => payoff (read history))) (strategy))
    (consistent : assessment.IsSequentiallyConsistent
      (memory).decisionInformationAntichain)
    (unreached : ∀ who (deviation : (game setup timeouts service).AssessmentDeviation who),
      (game setup timeouts service).informationMass assessment.strategy who deviation.1 = 0 →
      ((game setup timeouts service).assessmentComparison
        (horizon).wellFoundedHistories id assessment who deviation).Holds
        (fun history => payoff (read history) who)) :
    assessment.IsSequentialEquilibrium
      (memory).decisionInformationAntichain
      (horizon).wellFoundedHistories
      (fun who history => payoff (read history) who) := by
  refine (game setup timeouts service).sequentialEquilibrium_of_bounded_nash assessment
    (memory) (horizon) (fun history => payoff (read history))
    (fun who => |low who| + |width|) ?_ consistent ?_ unreached
  · intro history who
    exact terminalPayoff_bounded setup parameter utility forfeit low width bounds who (read history)
  · rw [clients]
    exact root

/-- A publication loss may lead to different observations, retries and
outcomes. The compiler supplies the same client rule for both services.
Every policy's execution comparison degrades by a computed probability. -/
theorem NashComparison.withPublicationLoss {honestError deviationError : ℝ}
    (comparison : NashComparison setup timeouts service intended fee parameter utility forfeit
      honestError deviationError)
    (loss : Set.Icc (0 : ℝ) 1) (retains : loss.val < 1)
    (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width) :
    let error := 1 - (1 - loss.val) ^ (service.settle + 1)
    NashComparison setup timeouts (service.withPublicationLoss loss) intended fee
      parameter utility forfeit (error + honestError) (deviationError + error * width) := by
  let observe := fun world : Option (TickLedger.State Player Builder Watcher
      (WireBody setup.informationGraph) (EventGraphRuntime.State setup.informationGraph)) =>
    readConfig setup (world.map TickLedger.State.app)
  have compare (profile : Profile (game setup timeouts service).behavioralSignature) :=
    TickLedger.publication_readout_withinTV service (compiledContract setup timeouts)
      loss retains EventGraphRuntime.State.publicView EventGraphRuntime.State.playerView observe
      profile (service.settle + 1)
  constructor
  · exact (compare (strategy)).trans comparison.honest
  · intro who replacement
    obtain ⟨policy, covered⟩ := comparison.deviations who replacement
    refine ⟨policy, ?_⟩
    have perturbed := (compare (Profile.update (strategy) who replacement)).expect_sub_le
      (payoff · who) (low who) width (fun outcome _ => bounds who outcome)
    simp only [expect_map, Function.comp_def] at perturbed
    change expect (((realized setup timeouts (service.withPublicationLoss loss)).play
        (Profile.update (compile setup timeouts (service.withPublicationLoss loss) intended fee)
          who replacement)))
        (fun history => payoff (readout setup timeouts (service.withPublicationLoss loss)
          history) who) -
      expect ((target).play (Profile.update (strategy) who replacement))
        (fun history => payoff (read history) who) ≤ _ at perturbed
    linarith only [perturbed, covered]

end VegasExperiments.TickLedgerCompiler
