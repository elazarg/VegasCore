module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.NonLateComparisons
public import Vegas.Game.OnePacket.Incentives.KeyedComparisons
public import Vegas.Game.OnePacket.Incentives.CommonCompletion
public import Vegas.Game.OnePacket.Incentives.ComparisonRetention
public import Vegas.Game.OnePacket.Incentives.OwingOptimality
public import Vegas.Game.OnePacket.History.ExclusionPayoff
public import Vegas.Game.OnePacket.Incentives.FidelityAssembly
public import Vegas.Game.FirstTurnReferenceExit
public import GameTheoryExtensions.Analysis.Protocol.LocalSimulationLimit
public import GameTheoryExtensions.Analysis.Protocol.GainComparison

@[expose] public section

/-! # Intended sequential equilibria in the native one-packet runtime

One common native completion supplies the assessment sequence, operational
weights and consistent limit used by every local comparison. Its limiting
sequential equilibrium preserves the complete source configuration and fixed
exit payoff jointly, and every supported execution remains free of defaults.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction EventGraphRuntime Filter

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [Finite setup.intendedProtocol.History]

local notation "Initial" => initialDistribution setup
local notation "Menu" => bounds.onePacketMenu timeouts leaks
local notation "N" => onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
  scheduler
local notation "E" => ReactiveApplication.ResponseMenu.protocol
  (bounds.onePacketMenu timeouts leaks) (initialDistribution setup) horizon scheduler

local instance nativeEquilibriumHistoryFintype : Fintype (E).History :=
  (Menu).historyFintype Initial horizon scheduler

variable {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (excludedPayoff : Player → ℝ)

open Classical in
private theorem exists_onePacket_locallyOptimal_assessment
    (wellFormed : setup.WellFormed)
    (priors : SequentialPriorCondition setup timeouts leaks bounds horizon scheduler)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks Initial horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks Initial horizon scheduler bound)
    (completes : CompletesPlay timeouts leaks Initial horizon scheduler)
    (timely : (AsyncTimely timeouts) delay bound)
    (lowerUtility upperUtility : Player → ℝ)
    (lower_le : ∀ outcome who, lowerUtility who ≤ utility outcome who)
    (le_upper : ∀ outcome who, utility outcome who ≤ upperUtility who)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, excludedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended)
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount) :
    ∃ native : (N).BehavioralAssessment,
      OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler intended native ∧
      native.IsSequentiallyConsistent ((Menu).decisionInformationAntichain Initial horizon
        scheduler) ∧
      (∀ who (site : (N).InformationSite who) (choice : (N).Choice who site.1),
        let context := native.truncatedContinuationContext site
          (fun final => exclusionBase setup timeouts parameter utility excludedPayoff leaks
            final.state who) (2 * horizon + 1)
        context.value ((native.strategy who).withLaw site.1 (PMF.pure choice)) ≤
          context.value (native.strategy who)) ∧
      ((N).runBehavioral native.strategy (2 * horizon + 1)).map
        (readoutExclusion setup timeouts leaks bounds Initial horizon scheduler parameter utility
          excludedPayoff) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map
          (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  classical
  obtain ⟨sourceSequence, sourceMixed, sourceBayes, sourceConverges, sourceRational⟩ :=
    setup.intended_exclusionSource wellFormed parameter utility excludedPayoff intended equilibrium
  let scale := combinedFloorScale setup timeouts leaks bounds horizon scheduler sourceSequence
    (2 * horizon + 2)
  have positive := combinedFloorScale_pos setup timeouts leaks bounds horizon scheduler
    sourceSequence (2 * horizon + 2)
  have le_one := combinedFloorScale_le_one setup timeouts leaks bounds horizon scheduler
    sourceSequence (2 * horizon + 2)
  have vanishes := tendsto_combinedFloorScale setup timeouts leaks bounds horizon scheduler
    sourceSequence (2 * horizon + 2)
  obtain ⟨weights, sequence, limit, index, assembled, mixed, bayes, increasing, converges,
      consistent, pooled, _limits, freeOptimal, _publicOptimal⟩ :=
    setup.exists_onePacket_consistent_completion timeouts leaks bounds Initial horizon scheduler
      parameter utility excludedPayoff sourceSequence bounds.candidateCount scale positive le_one
      vanishes
  have assembledNative : OnePacketAssembled setup timeouts leaks bounds horizon scheduler
      sourceSequence scale positive le_one weights sequence := assembled
  let payoffBound : ℝ := ∑ player,
    (max 0 (max (excludedPayoff player) (upperUtility player)) -
      min 0 (min (excludedPayoff player) (lowerUtility player)))
  obtain ⟨nonnegative, readoutBounded, excludedBounded⟩ :=
    exclusionPayoffs_bounded setup parameter utility excludedPayoff lowerUtility upperUtility
      lower_le le_upper
  have payoffBounded : ∀ who (final : (E).History),
      |exclusionBase setup timeouts parameter utility excludedPayoff leaks final.state who| ≤
        payoffBound :=
    fun who final => abs_exclusionBase_le setup timeouts parameter utility excludedPayoff leaks
      final.state who (excludedBounded who) (readoutBounded who)
  obtain ⟨irregularError, irregularLimit, irregular⟩ := irregular_belief_bounds_of_assembled
    setup timeouts leaks bounds horizon scheduler wellFormed priors sourceSequence sourceMixed
    scale positive le_one (fun _ => rfl) covers coversInputs capacity weights sequence
    assembledNative mixed bayes
  obtain ⟨distance, distanceLimit, posterior⟩ := source_belief_bounds_of_assembled setup
    timeouts leaks bounds horizon scheduler wellFormed priors sourceSequence sourceMixed
    sourceBayes scale positive le_one (fun _ => rfl) covers coversInputs capacity weights sequence
    assembledNative mixed bayes
  have fidelity := onePacketAssembled_limit_fidelity setup timeouts leaks bounds horizon scheduler
    wellFormed priors sourceSequence sourceMixed sourceBayes scale positive le_one vanishes
    covers coversInputs capacity weights sequence assembledNative distance distanceLimit posterior
    irregularError irregularLimit irregular intended limit sourceConverges index increasing
    converges opportunity inclusion completes timely
  obtain ⟨valueError, valueLimit, comparisonValues⟩ :=
    OnePacketComparison.assembled_terminal_stopped_comparison_bounds setup timeouts leaks bounds
      horizon scheduler parameter utility excludedPayoff wellFormed sourceSequence
      scale positive le_one vanishes covers capacity weights sequence assembledNative
      irregularError irregularLimit irregular opportunity inclusion timely completes nonnegative
      payoffBounded excludedBounded
  obtain ⟨nonlateError, nonlateLimit, nonlateComparisons⟩ :=
    OnePacketComparison.assembled_nonlate_local_comparisons setup timeouts leaks bounds horizon
      scheduler wellFormed covers capacity sourceSequence scale positive le_one weights sequence
      assembledNative
      vanishes irregularError irregularLimit irregular distance distanceLimit posterior opportunity
      inclusion timely
      completes parameter utility excludedPayoff below upperUtility le_upper nonnegative
      readoutBounded excludedBounded valueError valueLimit comparisonValues
  obtain ⟨keyedError, keyedLimit, keyedComparisons⟩ :=
    if slotsPositive : 0 < bounds.candidateCount then
      OnePacketComparison.assembled_keyed_local_comparisons setup timeouts leaks bounds horizon
        scheduler wellFormed priors sourceSequence sourceMixed scale
        positive le_one (fun _ => rfl) covers coversInputs capacity slotsPositive weights sequence
        assembledNative mixed bayes vanishes irregularError irregularLimit irregular
        distance distanceLimit posterior opportunity inclusion timely parameter utility
        excludedPayoff payoffBound nonnegative completes payoffBounded excludedBounded below
        upperUtility le_upper
        readoutBounded valueError valueLimit comparisonValues pooled
    else
      ⟨fun _ => 0, tendsto_const_nhds, by
        intro _ who _ _ _ _ _
        have impossible := capacity who
        omega⟩
  let error := fun n => |nonlateError n| + |keyedError n|
  have errorVanishes : Tendsto error atTop (nhds 0) := by
    simpa only [abs_zero, add_zero] using nonlateLimit.abs.add keyedLimit.abs
  have comparisons : ∀ n who (site : (N).InformationSite who),
      ¬ FreeAgent setup timeouts leaks bounds Initial horizon scheduler ((N).agentAt site) →
      ∀ choice : (N).Choice who site.1,
        localGain (2 * horizon + 1) (fun final => final.state)
            (exclusionBase setup timeouts parameter utility excludedPayoff leaks)
              (sequence n) site (PMF.pure choice) ≤ error n ∨
        ∃ mixture : PMF (setup.intendedModel.AssessmentDeviation who),
          localGain (2 * horizon + 1) (fun final => final.state)
              (exclusionBase setup timeouts parameter utility excludedPayoff leaks)
                (sequence n) site (PMF.pure choice) ≤
            expect mixture (intendedSiteGain setup parameter utility excludedPayoff
              (sourceSequence n)) + error n := by
    intro n who site notFree choice
    by_cases owing : OwingAgent setup timeouts leaks bounds Initial horizon scheduler
        ((N).agentAt site)
    · left
      rw [owingAgent_localGain_eq_zero setup timeouts leaks bounds horizon scheduler parameter
        utility excludedPayoff completes (sequence n) site owing]
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    by_cases keyed : ownedKeyed
        (FreeAgent setup timeouts leaks bounds Initial horizon scheduler)
        (LateDeliveryAgent setup timeouts leaks bounds Initial horizon scheduler) ((N).agentAt site)
    · have bounded := keyedComparisons n who site notFree owing keyed choice
      exact GainComparison.mono_error bounded (by
        dsimp only [error]
        linarith [le_abs_self (keyedError n), abs_nonneg (nonlateError n)])
    · have bounded := nonlateComparisons n who site notFree owing keyed choice
      exact GainComparison.mono_error bounded (by
        dsimp only [error]
        linarith [le_abs_self (nonlateError n), abs_nonneg (keyedError n)])
  let sourceObserve := intendedReadoutExclusion setup parameter utility excludedPayoff
  let targetObserve := readoutExclusion setup timeouts leaks bounds Initial horizon scheduler
    parameter utility excludedPayoff
  have nativeDistribution := OnePacketComparison.assembled_limit_readout_exclusion setup
    timeouts leaks bounds horizon scheduler wellFormed covers capacity sourceConverges.strategy
    vanishes assembledNative increasing converges.strategy opportunity inclusion timely completes
    parameter utility excludedPayoff
  refine ⟨limit, fidelity, consistent, ?_, nativeDistribution⟩
  intro who site choice
  by_cases free : FreeAgent setup timeouts leaks bounds Initial horizon scheduler ((N).agentAt site)
  · dsimp only
    rw [← limit.continuationContext_eq_truncated_of_bounded
      ((Menu).bounded Initial horizon scheduler).wellFoundedHistories
      ((Menu).bounded Initial horizon scheduler)]
    exact freeOptimal who site free (PMF.pure choice)
  exact pureChoice_optimal_of_gain_comparison_limit
    (instructionCount setup.program + 1) (2 * horizon + 1)
    (payoffComponent setup ∘ sourceObserve) (payoffComponent setup ∘ targetObserve) who
    sourceConverges (sourceRational who) increasing converges errorVanishes site choice (fun n => by
      have compared := comparisons n who site free choice
      unfold intendedSiteGain payoffComponent at compared
      simp only [localGain, assessmentComparisonWith, expect_map, Function.comp_def] at compared
      exact compared)

private theorem exists_bounded_utility_extension
    {History Outcome Agent : Type*} [Finite History]
    (readout : History → Option Outcome) (payoff : Outcome → Agent → ℝ) :
    ∃ extension : Outcome → Agent → ℝ, ∃ bound : Agent → ℝ,
      (∀ who, 0 ≤ bound who) ∧
      (∀ outcome who, |extension outcome who| ≤ bound who) ∧
      ∀ history outcome, readout history = some outcome → extension outcome = payoff outcome := by
  classical
  let := Fintype.ofFinite History
  let bound := fun who => ∑ history, |(readout history).elim 0 (fun outcome => payoff outcome who)|
  let extension := fun outcome who =>
    if ∃ history, readout history = some outcome then payoff outcome who else 0
  have nonnegative : ∀ who, 0 ≤ bound who :=
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨extension, bound, nonnegative, ?_, ?_⟩
  · intro outcome who
    by_cases represented : ∃ history, readout history = some outcome
    · simp only [extension, ite_eq_left represented]
      obtain ⟨history, observed⟩ := represented
      have bounded := Finset.single_le_sum
        (fun other (_ : other ∈ Finset.univ) =>
          abs_nonneg ((readout other).elim 0 (fun result => payoff result who)))
        (Finset.mem_univ history)
      simpa only [observed, Option.elim_some] using bounded
    · simpa only [extension, ite_eq_right represented, abs_zero] using nonnegative who
  · intro history outcome observed
    funext who
    exact ite_eq_left ⟨history, observed⟩

open Classical in
/-- The common one-packet assessment is faithful, consistent, locally optimal
against pure alternatives, and preserves the initialized joint law. -/
theorem intended_onePacket_locallyOptimal_assessment
    (wellFormed : setup.WellFormed)
    (priors : SequentialPriorCondition setup timeouts leaks bounds horizon scheduler)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks Initial horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks Initial horizon scheduler bound)
    (completes : CompletesPlay timeouts leaks Initial horizon scheduler)
    (timely : (AsyncTimely timeouts) delay bound)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, excludedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended)
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount) :
    ∃ native : (N).BehavioralAssessment,
      OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler intended native ∧
      native.IsSequentiallyConsistent ((Menu).decisionInformationAntichain Initial horizon
        scheduler) ∧
      (∀ who (site : (N).InformationSite who) (choice : (N).Choice who site.1),
        let context := native.truncatedContinuationContext site
          (fun final => exclusionBase setup timeouts parameter utility excludedPayoff leaks
            final.state who) (2 * horizon + 1)
        context.value ((native.strategy who).withLaw site.1 (PMF.pure choice)) ≤
          context.value (native.strategy who)) ∧
      ((N).runBehavioral native.strategy (2 * horizon + 1)).map
        (readoutExclusion setup timeouts leaks bounds Initial horizon scheduler parameter utility
          excludedPayoff) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map
          (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  classical
  let readout : setup.intendedProtocol.History ⊕ (E).History →
      Option (Parameter × PublicOutcome setup.program) := fun history =>
    (Sum.elim (fun source => setup.protocolReadout source.state)
      (fun native => sourceReadout setup timeouts leaks native.state) history).map
        (setup.parameterOutcome parameter)
  obtain ⟨extension, bound, nonnegative, bounded, agrees⟩ :=
    exists_bounded_utility_extension readout utility
  have sourceAgrees (history : setup.intendedProtocol.History) terminal
      (observed : setup.protocolReadout history.state = some terminal) :
      extension (setup.parameterOutcome parameter terminal) =
        utility (setup.parameterOutcome parameter terminal) := by
    exact agrees (.inl history) _ (by simp only [readout, Sum.elim_inl, observed, Option.map_some])
  have nativeAgrees (history : (E).History) terminal
      (observed : sourceReadout setup timeouts leaks history.state = some terminal) :
      extension (setup.parameterOutcome parameter terminal) =
        utility (setup.parameterOutcome parameter terminal) := by
    exact agrees (.inr history) _ (by simp only [readout, Sum.elim_inr, observed, Option.map_some])
  have sourcePayoff :
      (fun who (history : setup.intendedProtocol.History) =>
        (setup.protocolReadout history.state).elim 0
          (fun terminal => extension (setup.parameterOutcome parameter terminal) who)) =
      (fun who (history : setup.intendedProtocol.History) =>
        (setup.protocolReadout history.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) := by
    funext who history
    cases observed : setup.protocolReadout history.state with
    | none => rfl
    | some terminal => exact congrFun (sourceAgrees history terminal observed) who
  have extensionEquilibrium : setup.IntendedSequentialEquilibrium parameter extension intended := by
    unfold Setup.IntendedSequentialEquilibrium at equilibrium ⊢
    rw [sourcePayoff]
    exact equilibrium
  have extensionBelow : ∀ (history : setup.intendedProtocol.History) terminal,
      setup.protocolReadout history.state = some terminal →
        ∀ who, excludedPayoff who ≤ extension (setup.parameterOutcome parameter terminal) who := by
    intro history terminal observed who
    rw [sourceAgrees history terminal observed]
    exact below history terminal observed who
  obtain ⟨native, fidelity, consistent, pureOptimal, law⟩ :=
    exists_onePacket_locallyOptimal_assessment parameter extension
      excludedPayoff wellFormed priors opportunity inclusion completes timely
      (fun who => -bound who) bound
      (fun outcome who => (abs_le.mp (bounded outcome who)).1)
      (fun outcome who => (abs_le.mp (bounded outcome who)).2)
      extensionBelow intended extensionEquilibrium covers coversInputs capacity
  have readoutPayoff {readout : Option (Config Player L setup.program.terminalCtx)}
      (same : ∀ terminal, readout = some terminal →
        extension (setup.parameterOutcome parameter terminal) =
          utility (setup.parameterOutcome parameter terminal)) :
      exclusionReadoutUtility setup parameter extension excludedPayoff readout =
        exclusionReadoutUtility setup parameter utility excludedPayoff readout := by
    funext who
    cases observed : readout with
    | none => rfl
    | some terminal =>
      simp only [exclusionReadoutUtility, Option.elim_some, exclusionTerminalUtility,
        exclusionUtility]
      rw [same terminal observed]
  have nativePayoff (history : (E).History) :
      exclusionBase setup timeouts parameter extension excludedPayoff leaks history.state =
        exclusionBase setup timeouts parameter utility excludedPayoff leaks history.state := by
    have readoutSame := readoutPayoff (nativeAgrees history)
    funext who
    cases current : history.state with
    | none => rfl
    | some control =>
      simp only [exclusionBase, current] at readoutSame ⊢
      rw [congrFun readoutSame who]
  have nativeObservation :
      readoutExclusion setup timeouts leaks bounds Initial horizon scheduler parameter extension
          excludedPayoff =
        readoutExclusion setup timeouts leaks bounds Initial horizon scheduler parameter utility
          excludedPayoff := by
    funext history
    exact congrArg (fun payoff => (sourceReadout setup timeouts leaks history.state, payoff))
      (nativePayoff history)
  have sourceObservation : intendedReadoutExclusion setup parameter extension excludedPayoff =
      intendedReadoutExclusion setup parameter utility excludedPayoff := by
    funext history
    exact congrArg (fun payoff => (setup.protocolReadout history.state, payoff))
      (readoutPayoff (sourceAgrees history))
  refine ⟨native, fidelity, consistent, ?_, ?_⟩
  · intro who site choice
    have same : (fun history : (E).History => exclusionBase setup timeouts parameter extension
        excludedPayoff leaks history.state who) =
      (fun history : (E).History => exclusionBase setup timeouts parameter utility
        excludedPayoff leaks history.state who) := by
      funext history
      exact congrFun (nativePayoff history) who
    have optimal := pureOptimal who site choice
    dsimp only at optimal ⊢
    rwa [same] at optimal
  · rwa [nativeObservation, sourceObservation] at law

open Classical in
/-- Every intended sequential equilibrium has an actual native one-packet
implementation with the same joint configuration and base payoff law. -/
theorem intended_onePacket_sequentialEquilibrium_preserved
    (wellFormed : setup.WellFormed)
    (priors : SequentialPriorCondition setup timeouts leaks bounds horizon scheduler)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks Initial horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks Initial horizon scheduler bound)
    (completes : CompletesPlay timeouts leaks Initial horizon scheduler)
    (timely : (AsyncTimely timeouts) delay bound)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, excludedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended)
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount) :
    ∃ native : (N).BehavioralAssessment,
      OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler intended native ∧
      native.IsSequentialEquilibriumFor
        ((Menu).decisionInformationAntichain Initial horizon scheduler)
        (fun who site => native.truncatedContinuationContext site
          (fun final => exclusionBase setup timeouts parameter utility excludedPayoff leaks
            final.state who) (2 * horizon + 1)) ∧
      (∀ final ∈ ((N).runBehavioral native.strategy (2 * horizon + 1)).support,
        ∀ control, final.state = some control →
          control.execution.application.config.defaulted = ∅) ∧
      ((N).runBehavioral native.strategy (2 * horizon + 1)).map
        (readoutExclusion setup timeouts leaks bounds Initial horizon scheduler parameter utility
          excludedPayoff) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map
          (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  classical
  obtain ⟨native, fidelity, consistent, pureOptimal, law⟩ :=
    intended_onePacket_locallyOptimal_assessment parameter utility excludedPayoff
      wellFormed priors opportunity inclusion completes timely below intended equilibrium covers
      coversInputs capacity
  let reference := firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon)
    (scheduler := scheduler) bound horizon intended.strategy
  let payoff := fun (final : (E).History) who =>
    exclusionBase setup timeouts parameter utility excludedPayoff leaks final.state who
  have sourceNash := equilibrium.isNash
  rw [isNash_iff_isεNash_zero] at sourceNash
  have referenceNash : IsNash ((N).toBehavioralGameForm (2 * horizon + 1))
      (euPreference payoff) reference := by
    rw [isNash_iff_isεNash_zero]
    exact intended_firstTurn_onePacket_fixedExit_isεNash parameter utility excludedPayoff
      wellFormed covers coversInputs capacity opportunity inclusion completes timely below
      intended.strategy horizon 0 sourceNash
  have prescribed := firstTurnOnePacket_payoff_eq_of_readout parameter utility
    excludedPayoff covers coversInputs capacity ⟨opportunity, inclusion, completes⟩ timely
    intended.strategy horizon native.strategy law
  have sequential := fixedExit_sequentialEquilibrium_of_reference (failureProfile setup.program)
    (Menu) horizon scheduler parameter utility excludedPayoff completes reference native
    referenceNash prescribed
    (firstTurnOnePacket_agrees_before_ownExit wellFormed fidelity covers coversInputs capacity
      opportunity inclusion timely horizon)
    consistent (fun who site _ choice => pureOptimal who site choice)
  refine ⟨native, fidelity, sequential, ?_, law⟩
  have readoutLaw := congrArg (fun law => law.map Prod.fst) law
  simp only [PMF.map_comp, readoutExclusion, intendedReadoutExclusion, Function.comp_def]
    at readoutLaw
  exact onePacket_defaulted_eq_empty_of_readout_distribution setup timeouts leaks bounds Initial
    horizon scheduler wellFormed intended.strategy native.strategy (2 * horizon + 1) readoutLaw

end Vegas
