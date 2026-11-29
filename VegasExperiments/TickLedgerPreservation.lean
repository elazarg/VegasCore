module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerCompiler
public import VegasExperiments.TickLedgerPublication
public import Vegas.Game.FixedExitNash
public import GameTheoryExtensions.Analysis.Protocol.BoundedSequentialIncentives
public import GameTheoryExtensions.Analysis.Protocol.BoundedBayesCompletion
public import GameTheoryExtensions.Analysis.Protocol.UnilateralPayoffBound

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

/-- The actual compiled clients admit a consistent assessment on the full
countable request menu, even with infinite history fibers and fallible service. -/
theorem compile_consistent_assessment
    [Countable (TickLedger.Request Player Watcher (WitnessedSubmission setup.informationGraph))] :
    ∃ assessment : (game setup timeouts service).BehavioralAssessment,
      assessment.strategy = (strategy) ∧
      assessment.IsSequentiallyConsistent (memory).decisionInformationAntichain ∧
      ∀ who site, (assessment.belief who site).support = {history |
        InformationModel.MinimizesUnsupportedChoices (game setup timeouts service)
          (strategy) who site history} := by
  let model := game setup timeouts service
  let (who : Player) (info : model.InfoState who) : Countable (model.Choice who info) :=
    inferInstanceAs (Countable { move : Option (TickLedger.Request Player Watcher
      (WitnessedSubmission setup.informationGraph)) // move ∈ model.menu who info })
  exact InformationModel.BehavioralAssessment.exists_consistent_completion_of_countable_menus
    model
    (strategy) (Fintype.card Player) (fun _ => Finset.card_le_univ _) (horizon)
    (memory).decisionInformationAntichain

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
theorem preserves_exactSequential [Finite setup.intendedProtocol.History]
    (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width)
    (formed : setup.WellFormed) (original : setup.intendedModel.BehavioralAssessment)
    (sourceSE : setup.IntendedSequentialEquilibrium parameter utility original)
    (comparison : NashComparison setup timeouts service original.strategy fee
      parameter utility forfeit 0 0)
    (assessment : (game setup timeouts service).BehavioralAssessment)
    (clients : assessment.strategy = compile setup timeouts service original.strategy fee)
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
      (fun who history => payoff (read history) who) ∧
    IsNash (target) (euPreference (fun history => payoff (read history))) assessment.strategy ∧
    (((target).play assessment.strategy).map read) =
      (((source).play original.strategy).map interpret) := by
  obtain ⟨root, law⟩ := preserves_exactNash setup timeouts service original.strategy fee
    parameter utility forfeit formed low width bounds sourceSE.isNash comparison
  rw [← clients] at root law
  refine ⟨(game setup timeouts service).sequentialEquilibrium_of_bounded_nash assessment
    (memory) (horizon) (fun history => payoff (read history))
    (fun who => |low who| + |width|) ?_ consistent root unreached, root, law⟩
  intro history who
  exact terminalPayoff_bounded setup parameter utility forfeit low width bounds who (read history)

/-- On a countable menu the compiler supplies the assessment. At zero-mass
sites it suffices to bound continuation gains on histories minimizing the
number of unsupported choices under the compiled strategy. -/
theorem preserves_exactSequential_of_minimal_histories
    [Finite setup.intendedProtocol.History]
    [Countable (TickLedger.Request Player Watcher (WitnessedSubmission setup.informationGraph))]
    (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width)
    (formed : setup.WellFormed) (original : setup.intendedModel.BehavioralAssessment)
    (sourceSE : setup.IntendedSequentialEquilibrium parameter utility original)
    (comparison : NashComparison setup timeouts service original.strategy fee
      parameter utility forfeit 0 0)
    (unreached : let model := game setup timeouts service
      let profile := compile setup timeouts service original.strategy fee
      let run := model.runBehavioralTerminalFrom (horizon).wellFoundedHistories
      ∀ who (site : model.InformationSite who) (replacement : model.BehavioralPolicy who),
        model.informationMass profile who site = 0 →
        ∀ history : model.InformationHistory who site.1,
          InformationModel.MinimizesUnsupportedChoices model profile who site history →
          expect (run (Profile.update profile who replacement) history.1)
              (fun terminal => payoff (read terminal) who) ≤
            expect (run profile history.1) (fun terminal => payoff (read terminal) who)) :
    ∃ assessment : (game setup timeouts service).BehavioralAssessment,
      assessment.strategy = compile setup timeouts service original.strategy fee ∧
      assessment.IsSequentialEquilibrium
        (memory).decisionInformationAntichain (horizon).wellFoundedHistories
        (fun who history => payoff (read history) who) ∧
      IsNash (target) (euPreference (fun history => payoff (read history))) assessment.strategy ∧
      (((target).play assessment.strategy).map read) =
        (((source).play original.strategy).map interpret) := by
  let model := game setup timeouts service
  let run := model.runBehavioralTerminalFrom (horizon).wellFoundedHistories
  obtain ⟨assessment, strategyEq, consistent, supports⟩ :=
    compile_consistent_assessment setup timeouts service original.strategy fee
  refine ⟨assessment, strategyEq, preserves_exactSequential setup timeouts service fee
    parameter utility forfeit low width bounds formed original sourceSE comparison assessment
    strategyEq consistent ?_⟩
  rintro who ⟨site, replacement⟩ noReach
  let value (history : History setup timeouts service) := payoff (read history) who
  have integrable (law : PMF (History setup timeouts service)) : PayoffIntegrable law value :=
    payoffIntegrable_of_bounded law value (fun history =>
      terminalPayoff_bounded setup parameter utility forfeit low width bounds who (read history))
  let compared := model.assessmentComparison (horizon).wellFoundedHistories id assessment
    who (site, replacement)
  apply (compared.holds_iff_of_integrable value (integrable _) (integrable _)).mpr
  simp only [compared, InformationModel.assessmentComparison_alternative,
    InformationModel.assessmentComparison_prescribed, PMF.map_id]
  change expect ((assessment.belief who site).bind fun history =>
    run (Profile.update (sig := model.behavioralSignature) assessment.strategy who
      replacement) history.1) value ≤
    expect ((assessment.belief who site).bind fun history =>
      run (Profile.update (sig := model.behavioralSignature) assessment.strategy who
        (assessment.strategy who)) history.1) value
  rw [Profile.update_eq_self]
  apply expect_bind_mono_on_support _ _ _ value (integrable _) (integrable _)
  intro history supported
  rw [strategyEq]
  have minimal : InformationModel.MinimizesUnsupportedChoices model
      (compile setup timeouts service original.strategy fee) who site history := by
    rw [supports who site] at supported
    exact supported
  exact unreached who site replacement (strategyEq ▸ noReach) history minimal

section LocalPayoff

variable [∀ who, DecidableEq ((game setup timeouts service).InfoState who)]

local notation "Inside" => Player → History setup timeouts service → Prop
local notation "Value" => Player → History setup timeouts service → ℝ
local notation "initial" => ExecutionProtocol.initHistory
  (TickLedger.protocol service (compiledContract setup timeouts))

/-- A local potential gives the root deviation comparison when it starts
below the source payoff. The tests range over all legal raw requests. -/
theorem nashComparison_of_local_payoff_bounds (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width)
    (honest : (((target).play (strategy)).map read) = (((source).play intended).map interpret))
    (inside : Inside) (potential : Value) (cap : Player → ℝ)
    (cert : ∀ who, (game setup timeouts service).UnilateralPayoffBound (strategy) who
      (inside who) (potential who) (fun history => payoff (read history) who) (cap who))
    (root : ∀ who, inside who (initial))
    (upper : ∀ who, potential who (initial) ≤
      expect ((source).play intended) (fun history => payoff (interpret history) who)) :
    NashComparison setup timeouts service intended fee parameter utility forfeit 0 0 := by
  refine ⟨honest ▸ PMF.WithinTV.refl _, ?_⟩
  intro who replacement
  refine ⟨intended who, ?_⟩
  rw [show Profile.update intended who (intended who) = intended from
    Profile.update_eq_self _ _, add_zero]
  have gain := (cert who).expect_terminal_le (game setup timeouts service)
    (fun history => terminalPayoff_bounded setup parameter utility forfeit low width bounds
      who (read history)) (horizon) replacement (initial) (root who)
  rw [(game setup timeouts service).runBehavioralTerminalFrom_initHistory
    (horizon).wellFoundedHistories _ (horizon)] at gain
  exact gain.trans (upper who)

/-- The same local payoff certificates can cover root and unreached
decisions. The root bound is compared with the initialized source payoff.
At an unreached site the potential needs to fit the prescribed
continuation on the histories selected by the consistent completion. -/
theorem preserves_exactSequential_of_local_payoff_bounds
    [Finite setup.intendedProtocol.History]
    [Countable (TickLedger.Request Player Watcher (WitnessedSubmission setup.informationGraph))]
    (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width)
    (formed : setup.WellFormed) (original : setup.intendedModel.BehavioralAssessment)
    (sourceSE : setup.IntendedSequentialEquilibrium parameter utility original)
    (honest : let profile := compile setup timeouts service original.strategy fee
      (((target).play profile).map read) = (((source).play original.strategy).map interpret))
    (inside : Inside) (potential : Value) (cap : Player → ℝ)
    (cert : let profile := compile setup timeouts service original.strategy fee
      ∀ who, (game setup timeouts service).UnilateralPayoffBound profile who
        (inside who) (potential who) (fun history => payoff (read history) who) (cap who))
    (root : ∀ who, inside who (initial))
    (upper : ∀ who, potential who (initial) ≤
      expect ((source).play original.strategy) (fun history => payoff (interpret history) who))
    (unreached : let model := game setup timeouts service
      let profile := compile setup timeouts service original.strategy fee
      ∀ who (site : model.InformationSite who), model.informationMass profile who site = 0 →
        ∀ history : model.InformationHistory who site.1,
          InformationModel.MinimizesUnsupportedChoices model profile who site history →
          inside who history.1 ∧ potential who history.1 ≤
            expect (model.runBehavioralTerminalFrom (horizon).wellFoundedHistories
              profile history.1) (fun terminal => payoff (read terminal) who)) :
    ∃ assessment : (game setup timeouts service).BehavioralAssessment,
      assessment.strategy = compile setup timeouts service original.strategy fee ∧
      assessment.IsSequentialEquilibrium
        (memory).decisionInformationAntichain (horizon).wellFoundedHistories
        (fun who history => payoff (read history) who) ∧
      IsNash (target) (euPreference (fun history => payoff (read history))) assessment.strategy ∧
      (((target).play assessment.strategy).map read) =
        (((source).play original.strategy).map interpret) := by
  have comparison := nashComparison_of_local_payoff_bounds setup timeouts service
    original.strategy fee parameter utility forfeit low width bounds honest inside potential cap
    cert root upper
  apply preserves_exactSequential_of_minimal_histories setup timeouts service fee parameter utility
    forfeit low width bounds formed original sourceSE comparison
  dsimp only
  intro who site replacement missing history minimal
  obtain ⟨valid, finish⟩ := unreached who site missing history minimal
  exact ((cert who).expect_terminal_le (game setup timeouts service)
    (fun terminal => terminalPayoff_bounded setup parameter utility forfeit low width bounds
      who (read terminal)) (horizon) replacement history.1 valid).trans finish

end LocalPayoff

/-- A revised service may change later observations, retries and outcomes.
Retained one-step mass gives an explicit cost in the compiler comparison. -/
theorem NashComparison.revisePolicies {honestError deviationError : ℝ}
    (comparison : NashComparison setup timeouts service intended fee parameter utility forfeit
      honestError deviationError)
    (policies : TickLedger.Policies Player Builder Watcher
      (WitnessedSubmission setup.informationGraph) (WireBody setup.informationGraph))
    (retention : Set.Ioc (0 : ℝ) 1)
    (retained : TickLedger.RetainsTransitions service (compiledContract setup timeouts)
      policies retention)
    (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width) :
    let error := 1 - retention.val ^ (service.settle + 1)
    NashComparison setup timeouts (service.withPolicies policies) intended fee
      parameter utility forfeit (error + honestError) (deviationError + error * width) := by
  let observe := fun world : Option (TickLedger.State Player Builder Watcher
      (WireBody setup.informationGraph) (EventGraphRuntime.State setup.informationGraph)) =>
    readConfig setup (world.map TickLedger.State.app)
  have compare (profile : Profile (game setup timeouts service).behavioralSignature) :=
    TickLedger.revision_readout_withinTV service (compiledContract setup timeouts)
      policies retention retained EventGraphRuntime.State.publicView
      EventGraphRuntime.State.playerView
      observe profile (service.settle + 1)
  constructor
  · exact (compare (strategy)).trans comparison.honest
  · intro who replacement
    obtain ⟨policy, covered⟩ := comparison.deviations who replacement
    refine ⟨policy, ?_⟩
    have perturbed := (compare (Profile.update (strategy) who replacement)).expect_sub_le
      (payoff · who) (low who) width (fun outcome _ => bounds who outcome)
    simp only [expect_map, Function.comp_def] at perturbed
    change expect (((realized setup timeouts (service.withPolicies policies)).play
        (Profile.update (compile setup timeouts (service.withPolicies policies) intended fee)
          who replacement)))
        (fun history => payoff (readout setup timeouts (service.withPolicies policies)
          history) who) -
      expect ((target).play (Profile.update (strategy) who replacement))
        (fun history => payoff (read history) who) ≤ _ at perturbed
    linarith only [perturbed, covered]

/-- The publication fault discharges the retained step condition
without any restrictions on retries or strategic rebroadcast. -/
theorem NashComparison.withPublicationLoss {honestError deviationError : ℝ}
    (comparison : NashComparison setup timeouts service intended fee parameter utility forfeit
      honestError deviationError)
    (loss : Set.Icc (0 : ℝ) 1) (retains : loss.val < 1)
    (low : Player → ℝ) (width : ℝ)
    (bounds : ∀ who outcome, low who ≤ payoff outcome who ∧ payoff outcome who ≤ low who + width) :
    let error := 1 - (1 - loss.val) ^ (service.settle + 1)
    NashComparison setup timeouts (service.withPolicies (service.omissionPolicies loss))
      intended fee parameter utility forfeit (error + honestError)
      (deviationError + error * width) :=
  comparison.revisePolicies setup timeouts service intended fee parameter utility forfeit
    (service.omissionPolicies loss) _ (TickLedger.omissionPolicies_retainsTransitions service
      (compiledContract setup timeouts) loss retains) low width bounds

end VegasExperiments.TickLedgerCompiler
