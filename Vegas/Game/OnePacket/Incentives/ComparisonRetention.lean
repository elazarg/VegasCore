module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.InitializedDistribution
public import Vegas.Game.OnePacket.Incentives.HonestTerminalApproximation
public import Vegas.Game.OnePacket.Beliefs.SequentialPreservation
public import Vegas.Game.OnePacket.Beliefs.SlotDistribution
public import Vegas.Game.SourceDebtObservation
public import GameTheoryExtensions.Analysis.Protocol.ReadoutLimit

@[expose] public section

/-! # The common comparison strategy retains honest boundary continuations -/

noncomputable section

namespace Vegas.OnePacketComparison

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime
  Filter

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

local notation "N" => onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
  scheduler
local notation "NP" => ReactiveApplication.ResponseMenu.protocol
  (bounds.onePacketMenu timeouts leaks) (initialDistribution setup) horizon scheduler

omit [DecidableEq Player] [Fintype Player] [IExpr.ResultTypes L] in
private theorem apply_eq_one_of_subsingleton {α : Type} [Subsingleton α]
    (law : PMF α) (choice : α) : law choice = 1 := by
  rw [← law.tsum_coe, tsum_eq_single choice (fun other different =>
    (different (Subsingleton.elim other choice)).elim)]

/-- An actual intended endpoint gives a default-free observation whenever the
player receives an input. -/
theorem clearInput_of_intended (history : (NP).History)
    {control : (application setup timeouts leaks).Control}
    (current : history.state = some control) {point : ProtocolState setup.program}
    (decoded : decodedPoint setup control.execution.application.config = some point)
    (intended : ProtocolState.Intended setup.program point) (who : Player) :
    ((N).infoOf who history.trace).isSome →
      (ClearInput timeouts) leaks ((N).infoOf who history.trace) := by
  intro deciding
  have observed : (N).infoOf who history.trace =
      (application setup timeouts leaks).observe who history.state :=
    (bounds.onePacketMenu timeouts leaks).info (initialDistribution setup) horizon scheduler who
      history.trace
  rw [observed] at deciding ⊢
  apply ((clearInput_observe_iff timeouts) leaks who history.state).mpr
  refine ⟨((application setup timeouts leaks).observe_isSome who history.state).mp deciding, ?_⟩
  intro found state
  cases Option.some.inj (current.symm.trans state)
  exact defaulted_eq_empty_of_decodedIntended decoded intended

/-- Counted native service makes every reached honest input nonlate and forced,
so the original common weights retain its honest choice at every future step. -/
theorem assembled_dominatesHonestFrom_boundary
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [∀ who, DecidableEq ((N).InfoState who)]
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (scale : ℕ → ℝ) (positive : ∀ n, 0 < scale n) (le_one : ∀ n, scale n ≤ 1)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (targetSequence : ℕ → (N).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      positive
      le_one weights targetSequence) (n : ℕ)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (inclusion : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      ProtectedInclusionAt timeouts leaks control.execution bound)
    (timely : (AsyncTimely timeouts) delay bound)
    (completes : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    (certificate : (NP).WellFoundedHistories)
    (rank : Nat) (start : (NP).History) (anchor : (application setup timeouts leaks).Execution)
    (state : start.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon scheduler rank anchor)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank anchor.application.config = some point)
    (intended : ProtocolState.Intended setup.program point) :
    DominatesHonestFrom setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
      (sequence n) (slotRetention (scale n))
      ((targetSequence n).strategy) start := by
  classical
  have sourceDistribution := counted_honest_boundary_readout_distribution
    (timeouts := timeouts) opportunity inclusion
    timely
    completes covers capacity
    (sequence n) certificate rank start anchor state boundary point decoded intended
  have sourceEq : sourceContinuation setup (setup.intendedOpeningProfile (sequence n).strategy) rank
      anchor.application.config =
        (setup.continuationDistribution (setup.intendedOpeningProfile (sequence n).strategy)
          (some point)).map some :=
    congrArg (fun decoded =>
      (setup.continuationDistribution (setup.intendedOpeningProfile
        (sequence n).strategy) decoded).map some)
      decoded
  have static := decodedPoint_staticAt
    ((decodedPoint_eq_of_isPrefix boundary.ordered).trans decoded)
  intro fuel history reached who choice
  by_cases current : history.state = none
  · have observed : (N).infoOf who history.trace = none := by
      change ((bounds.onePacketMenu timeouts leaks).signals (initialDistribution setup) horizon
        scheduler).infoOf who history.trace = none
      rw [ReactiveApplication.ResponseMenu.info, current]
      rfl
    revert choice
    rw [observed]
    intro choice
    have : Subsingleton ((N).Choice who none) :=
      InformationModel.subsingleton_choice_of_menu_subsingleton _ _ Set.subsingleton_singleton
    rw [apply_eq_one_of_subsingleton _ choice, apply_eq_one_of_subsingleton _ choice,
      ENNReal.toReal_one, mul_one]
    exact slotRetention_le_one (positive n).le (le_one n)
  · obtain ⟨control, controlState⟩ := Option.ne_none_iff_exists'.mp current
    obtain ⟨decodedPoint, decodedEq, intendedPoint⟩ :=
      honest_reached_intended_of_readout_distribution bounds wellFormed (sequence n)
        certificate start
        point static intended (sourceDistribution.trans sourceEq) fuel history reached control
          controlState
    have forced : Vegas.forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
        (initialDistribution setup) horizon scheduler who ((N).infoOf who history.trace) := by
      apply forcedAgent_of_history (timeouts := timeouts) history
      rw [controlState]
      exact (forcedState_iff_decodedPoint (timeouts := timeouts) control).mpr
        ⟨decodedPoint, decodedEq, forcedPoint_of_intended who intendedPoint⟩
    have notLate := counted_honest_reached_not_late (timeouts := timeouts) opportunity timely
      inclusion completes
      wellFormed covers capacity
      (sequence n) certificate rank start anchor state boundary point decoded intended fuel
      history reached who
    change slotRetention (scale n) *
      ((honestChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
        (sequence n)
        who
        ((N).infoOf who history.trace)) choice).toReal ≤
      (((targetSequence n).strategy who ((N).infoOf who history.trace)) choice).toReal
    rw [assembled n]
    exact onePacketMixture_ge_honest_of_not_late setup timeouts leaks bounds horizon scheduler
      sequence scale positive le_one n
      (weights n)
      notLate ⟨history, rfl⟩ forced
      (clearInput_of_intended setup timeouts leaks bounds horizon scheduler history controlState
        decodedEq intendedPoint who) choice

theorem assembled_dominatesHonestFrom_initialized
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [∀ who, DecidableEq ((N).InfoState who)]
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (scale : ℕ → ℝ) (positive : ∀ n, 0 < scale n) (le_one : ∀ n, scale n ≤ 1)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (targetSequence : ℕ → (N).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      positive
      le_one weights targetSequence) (n : ℕ)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (inclusion : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      ProtectedInclusionAt timeouts leaks control.execution bound)
    (timely : (AsyncTimely timeouts) delay bound)
    (completes : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    (certificate : (NP).WellFoundedHistories) :
    DominatesHonestFrom setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
      (sequence n) (slotRetention (scale n))
      ((targetSequence n).strategy) (NP).initHistory := by
  classical
  let players := honestProfile setup timeouts leaks bounds
    (initialDistribution setup) horizon scheduler
    (sequence n)
  intro fuel history reached who choice
  by_cases empty : history.state = none
  · have observed : (N).infoOf who history.trace = none := by
      change ((bounds.onePacketMenu timeouts leaks).signals (initialDistribution setup) horizon
        scheduler).infoOf who history.trace = none
      rw [ReactiveApplication.ResponseMenu.info, empty]
      rfl
    revert choice
    rw [observed]
    intro choice
    have : Subsingleton ((N).Choice who none) :=
      InformationModel.subsingleton_choice_of_menu_subsingleton _ _ Set.subsingleton_singleton
    have unit (law : PMF ((N).Choice who none)) : law choice = 1 := by
      rw [← law.tsum_coe, tsum_eq_single choice (fun other different =>
        (different (Subsingleton.elim other choice)).elim)]
    rw [unit, unit, ENNReal.toReal_one, mul_one]
    exact slotRetention_le_one (positive n).le (le_one n)
  · obtain ⟨control, current⟩ := Option.ne_none_iff_exists'.mp empty
    obtain ⟨point, decoded, intended⟩ := counted_honest_initialized_intended (timeouts := timeouts)
      opportunity
      inclusion timely
      completes
      wellFormed covers capacity (sequence n) certificate fuel history reached control
        current
    have forced : Vegas.forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
        (initialDistribution setup) horizon scheduler who ((N).infoOf who history.trace) := by
      apply forcedAgent_of_history (timeouts := timeouts) history
      rw [current]
      exact (forcedState_iff_decodedPoint (timeouts := timeouts) control).mpr
        ⟨point, decoded, forcedPoint_of_intended who intended⟩
    have notLate := counted_honest_initialized_not_late (timeouts := timeouts) opportunity inclusion
      timely
      completes wellFormed covers capacity
      (sequence n) certificate fuel history reached who
    change slotRetention (scale n) *
      ((honestChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
        (sequence n)
        who
        ((N).infoOf who history.trace)) choice).toReal ≤
      (((targetSequence n).strategy who ((N).infoOf who history.trace)) choice).toReal
    rw [assembled n]
    exact onePacketMixture_ge_honest_of_not_late setup timeouts leaks bounds horizon scheduler
      sequence scale positive le_one n
      (weights n)
      notLate ⟨history, rfl⟩ forced
      (clearInput_of_intended setup timeouts leaks bounds horizon scheduler history current
        decoded intended who) choice


/-- Common native component mixtures approximate the intended joint terminal configuration
and fixed-exit payoff law at the horizon response-budget rate. -/
theorem assembled_initialized_readout_exclusion_withinTV
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [∀ who, DecidableEq ((N).InfoState who)]
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (scale : ℕ → ℝ) (positive : ∀ n, 0 < scale n) (le_one : ∀ n, scale n ≤ 1)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (targetSequence : ℕ → (N).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      positive
      le_one weights targetSequence) (n : ℕ)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (inclusion : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      ProtectedInclusionAt timeouts leaks control.execution bound)
    (timely : (AsyncTimely timeouts) delay bound)
    (completes : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ) :
    PMF.WithinTV ((min (Fintype.card Player) 1 * horizon : ℕ) *
        (1 - slotRetention (scale n)))
      (((N).runBehavioral (targetSequence n).strategy (2 * horizon + 1)).map
        (readoutExclusion setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
          parameter utility excludedPayoff))
      ((setup.intendedModel.runBehavioral (sequence n).strategy
        (instructionCount setup.program + 1)).map
          (intendedReadoutExclusion setup parameter utility excludedPayoff)) := by
  classical
  let certificate := ((bounds.onePacketMenu timeouts leaks).bounded
    (initialDistribution setup) horizon
    scheduler).wellFoundedHistories
  have honestLaw := counted_honest_initialized_readout_distribution
    (timeouts := timeouts) opportunity
    inclusion timely completes wellFormed covers capacity (sequence n) certificate
  rw [(N).runBehavioralTerminalFrom_initHistory certificate _
    ((bounds.onePacketMenu timeouts leaks).bounded (initialDistribution setup) horizon scheduler)]
    at honestLaw
  have dominates := assembled_dominatesHonestFrom_initialized setup timeouts leaks bounds horizon
    scheduler wellFormed covers capacity sequence scale positive le_one weights targetSequence
    assembled n opportunity inclusion timely completes certificate
  exact onePacket_bounded_readout_exclusion_withinTV setup timeouts leaks bounds
    (initialDistribution setup)
    horizon scheduler parameter utility excludedPayoff (sequence n) (sequence n).strategy honestLaw
    (slotRetention_nonneg (positive n).le (le_one n))
    (slotRetention_le_one (positive n).le (le_one n)) (targetSequence n).strategy dominates

/-- The common assembled limit preserves the initialized readout and fixed-exit
payoff law. Only behavioral convergence and the service conditions enter. -/
theorem assembled_limit_readout_exclusion
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [Finite setup.intendedProtocol.History]
    [∀ who, DecidableEq ((N).InfoState who)]
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {sourceSequence : ℕ → setup.intendedModel.BehavioralAssessment}
    {source : setup.intendedModel.BehavioralAssessment}
    (sourceConverges : ∀ who (site : setup.intendedModel.InformationSite who),
      PMFConvergesPointwise (fun n => (sourceSequence n).strategy who site.1)
        (source.strategy who site.1))
    {scale : ℕ → ℝ} {positive : ∀ n, 0 < scale n} {le_one : ∀ n, scale n ≤ 1}
    (vanishes : Tendsto scale atTop (nhds 0))
    {slots : Nat}
    {weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p)}
    {sequence : ℕ → (N).BehavioralAssessment}
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sourceSequence
      scale positive le_one weights sequence)
    {target : (N).BehavioralAssessment} {index : ℕ → ℕ} (increasing : StrictMono index)
    (targetConverges : ∀ who (site : (N).InformationSite who),
      PMFConvergesPointwise (fun n => (sequence (index n)).strategy who site.1)
        (target.strategy who site.1))
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks (initialDistribution setup) horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks (initialDistribution setup) horizon
      scheduler bound)
    (timely : AsyncTimely timeouts delay bound)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ) :
    ((N).runBehavioral target.strategy (2 * horizon + 1)).map
      (readoutExclusion setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
        parameter utility excludedPayoff) =
      (setup.intendedModel.runBehavioral source.strategy (instructionCount setup.program + 1)).map
        (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  classical
  let menu := bounds.onePacketMenu timeouts leaks
  let _ : Fintype (NP).History := menu.historyFintype (initialDistribution setup) horizon scheduler
  let distributionError := fun n => ((min (Fintype.card Player) 1 * horizon : ℕ) : ℝ) *
    (1 - slotRetention (scale n))
  have lawVanishes : Tendsto distributionError atTop (nhds 0) := by
    simpa [distributionError] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_slotRetention vanishes)).const_mul
        (((min (Fintype.card Player) 1 * horizon : ℕ) : ℝ))
  refine runBehavioral_map_eq_of_distributionError
    (intendedReadoutExclusion setup parameter utility excludedPayoff)
    (readoutExclusion setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
      parameter utility excludedPayoff) (instructionCount setup.program + 1) (2 * horizon + 1)
    (fun who site => (sourceConverges who site).subseq increasing)
    targetConverges (lawVanishes.comp increasing.tendsto_atTop) ?_
  intro n outcome
  exact (assembled_initialized_readout_exclusion_withinTV setup timeouts leaks bounds horizon
    scheduler wellFormed covers capacity sourceSequence scale positive le_one weights sequence
    assembled (index n)
    (fun control trace _ => opportunity control
      (menu.toRawTrace (initialDistribution setup) horizon scheduler trace))
    (fun control trace _ => inclusion control
      (menu.toRawTrace (initialDistribution setup) horizon scheduler trace)) timely
    (fun control trace _ ended => completes control
      (menu.toRawTrace (initialDistribution setup) horizon scheduler trace) ended)
    parameter utility excludedPayoff).apply outcome


end Vegas.OnePacketComparison
