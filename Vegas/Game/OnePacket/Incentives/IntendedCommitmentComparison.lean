module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.CommittedContinuationValue
public import Vegas.Game.OnePacket.Incentives.FirstActivationValue
public import Vegas.Game.OnePacket.Incentives.EventPhaseDistribution
public import Vegas.Game.IntendedChoiceReach
public import Vegas.Game.OnePacket.Incentives.SourcePhase

@[expose] public section

/-! # Source incentive comparison for an intended first-callback commitment -/

noncomputable section

namespace Vegas.OnePacketComparison

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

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
local notation "Menu" => bounds.onePacketMenu timeouts leaks
local notation "Clear" => ReactiveApplication.stateInvariant
  (app := application setup timeouts leaks)
    (fun native : EventGraphRuntime.State setup.informationGraph =>
      EventGraph.Config.defaulted (EventGraphRuntime.State.config native) = ∅)

open Classical in
/-- A pure intended commitment at a genuine fresh callback gains no more than
its original source commitment, up to the same common continuation error. -/
theorem assembled_firstActivation_commitment_gain_le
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
      positive le_one weights targetSequence) (n : ℕ)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
        control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (inclusion : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
        control) →
      control.execution.application.config.defaulted = ∅ →
      ProtectedInclusionAt timeouts leaks control.execution bound)
    (timely : (AsyncTimely timeouts) delay bound)
    (completes : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
        control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    {who : Player} (site : (N).InformationSite who)
    (choice : (N).Choice who site.1) (response : (application setup timeouts leaks).Action)
    (selected : choice.1 = some response)
    (history : (N).InformationHistory who site.1)
    {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
    (current : history.1.state = some ⟨remaining, some who, execution⟩)
    (atSite : site.1 = some (execution.logs who,
      execution.observe (application setup timeouts leaks) who))
    (member : response ∈ bounds.onePacketActions timeouts leaks who
      (execution.logs who) (execution.observe (application setup timeouts leaks) who))
    (material : (application setup timeouts leaks).Submission)
    (sends : response.transmission = some material)
    (event : setup.informationGraph.EventId) {serial : Nat}
    (packet : material.call.packet = .commitment event (who, .prepared serial))
    (pending : pendingEvent setup timeouts leaks who site.1 = some event)
    (never : ∀ entry ∈ execution.logs who, ¬ ActivatedAt setup timeouts leaks who event entry)
    (key : LateKey setup timeouts leaks) (decided : decidedEvent (timeouts := timeouts) key = some
      event)
    {payload : L.Ty} (outputEq : setup.informationGraph.outputLayout event = .binding who payload)
    (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload)
    {value : L.Val payload}
    (after : material.call.candidateAfter who
      (execution.observe (application setup timeouts leaks) who).application.candidates
      (.prepared serial) = .openable ⟨payload, value⟩)
    (ordered : execution.application.config.cut.IsPrefix (siteRank (timeouts := timeouts) site.1))
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup (siteRank (timeouts := timeouts) site.1)
      execution.application.config =
      some point)
    (intended : ProtocolState.Intended setup.program point)
    (sourceSite : setup.intendedModel.InformationSite who)
    (sourceChoice : setup.intendedModel.Choice who sourceSite.1)
    (sourceAction : sourceChoice.1 = sourceOfValue setup event outputEq value)
    (sourceHistory : setup.intendedModel.InformationHistory who sourceSite.1)
    (sourceState : sourceHistory.1.state = some point)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, excludedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (upper : ℝ) (le_upper : ∀ outcome, utility outcome who ≤ upper)
    {payoffBound : ℝ} (boundNonneg : 0 ≤ payoffBound)
    (readoutBounded : ∀ readout,
      |exclusionReadoutUtility setup parameter utility excludedPayoff readout who| ≤ payoffBound)
    (excludedBounded : |excludedPayoff who| ≤ payoffBound) :
    let certificate := (Menu).bounded (initialDistribution setup) horizon scheduler
    let common := (targetSequence n).strategy
    let stopped := fun final : (NP).History => ¬ Clear final.state ∨
      DecodedState setup timeouts leaks (failureProfile setup.program)
        (ProtocolState.OwesFailure who setup.program) final.state
    let payoff := fun final : (NP).History => if stopped final then excludedPayoff who else
      exclusionBase setup timeouts parameter utility excludedPayoff leaks final.state who
    expect ((N).runBehavioralUntil certificate.wellFoundedHistories
        (Profile.update (sig := (N).behavioralSignature) common who
          ((common who).withLaw site.1 (PMF.pure choice))) stopped history.1) payoff -
      expect ((N).runBehavioralUntil certificate.wellFoundedHistories common stopped history.1)
        payoff ≤
      setup.intendedModel.historyGain
        (setup.intendedModel.truncatedRunner (instructionCount setup.program + 1))
        (intendedReadoutExclusion setup parameter utility excludedPayoff) (payoffComponent setup)
        (sequence n) (sourceSite, ((sequence n).strategy who).commit sourceSite.1 sourceChoice)
        sourceHistory +
      2 * ((2 * payoffBound * (1 - slotRetention (scale n))) *
        (2 * horizon + 1)) + 2 * payoffBound * (1 - slotRetention (scale n)) := by
  intro bounded common stopped payoff
  let certificate := bounded.wellFoundedHistories
  let installed := Profile.update (sig := (N).behavioralSignature) common who
    ((common who).withLaw site.1 (PMF.pure choice))
  let profile := setup.intendedOpeningProfile (sequence n).strategy
  let failure := expect ((N).runBehavioralFrom installed (2 * horizon + 1) history.1)
    (fun final => if DecisionFailed (timeouts := timeouts) key final.state then (1 : ℝ) else 0)
  have pendingHere := pending
  rw [atSite] at pendingHere
  obtain ⟨_turn, readyPublic, _owned, _unrecorded⟩ := pendingEvent_spec (timeouts := timeouts)
    pendingHere
  have ready := (execution.application.publicView_eventReady event).mp readyPublic
  have owned := nodeView_bind_actor outputEq codeEq
  have pointDecoded := (decodedPoint_eq_of_isPrefix ordered).trans decoded
  have clear := defaulted_eq_empty_of_decodedIntended pointDecoded intended
  have actors : ∀ player, ProtocolView.actor player setup.program
      (ProtocolState.observe player setup.program point) = some who := fun player =>
    (decodedPoint_actor player ready pointDecoded).trans (by simp [owned, clear])
  have sourceLegal : ProtocolView.intendedMenu who setup.program
      (ProtocolState.observe who setup.program point) sourceChoice.1 := by
    have offered : sourceChoice.1 ∈ setup.intendedModel.menu who
        (setup.intendedModel.infoOf who sourceHistory.1.trace) := by
      rw [sourceHistory.2]
      exact sourceChoice.2
    have legal := (setup.intendedModel.menu_adequate who sourceHistory.1.trace
      sourceChoice.1).mp offered
    rw [sourceState] at legal
    revert legal
    cases sourceChoice.1 <;> exact id
  have offered : sourceOfValue setup event outputEq value ∈
      setup.intendedMenu who (projectView setup timeouts leaks who site.1) := by
    have projected : projectView setup timeouts leaks who site.1 =
        setup.protocolObserve who (some point) := by
      rw [atSite]
      exact projectView_observe setup timeouts leaks who execution _ ordered point decoded
        (execution.logs who)
    rw [projected, ← sourceAction]
    exact sourceLegal
  have affine := assembled_commitment_value_affine setup timeouts leaks
    bounds horizon scheduler wellFormed covers capacity sequence scale positive le_one weights
    targetSequence assembled n opportunity inclusion timely completes site choice response selected
    history current atSite member material sends event packet pending key decided outputEq codeEq
    after ordered decoded intended offered parameter utility excludedPayoff
    boundNonneg readoutBounded excludedBounded
  have choiceLower := intendedChoice_sourceStep_value_lower wellFormed (sequence n) parameter
    utility excludedPayoff below upper le_upper sourceSite sourceChoice sourceHistory sourceState
    (actors who) readoutBounded
  rw [sourceAction] at choiceLower
  have failureNonnegative : 0 ≤ failure := by
    apply expect_nonneg
    intro final _
    split <;> norm_num
  let sourceValue := expect (ProtocolState.step setup.program point
    (fun _ => sourceOfValue setup event outputEq value))
    (sourcePointValue setup parameter utility excludedPayoff profile who)
  change excludedPayoff who ≤ sourceValue at choiceLower
  change |expect ((N).runBehavioralUntil certificate installed stopped history.1) payoff -
      (excludedPayoff who + (1 - failure) * (sourceValue - excludedPayoff who))| ≤
    (2 * payoffBound * (1 - slotRetention (scale n))) * (2 * horizon + 1) at affine
  have affine_le : excludedPayoff who + (1 - failure) * (sourceValue - excludedPayoff who) ≤
      sourceValue := by
    nlinarith [mul_nonneg failureNonnegative (sub_nonneg.mpr choiceLower)]
  have baseline := OnePacketComparison.assembled_firstActivation_value_lower setup timeouts
    leaks bounds horizon
    scheduler wellFormed covers capacity sequence scale positive le_one weights targetSequence
    assembled n opportunity
    inclusion timely completes certificate history.1 current clear event pendingHere never ordered
    decoded intended parameter utility excludedPayoff boundNonneg readoutBounded excludedBounded
  have sourceGain := intendedCommit_historyGain setup parameter utility excludedPayoff wellFormed
    (sequence n) sourceSite sourceChoice sourceHistory sourceState (actors who) readoutBounded
  rw [sourceGain, sourceAction]
  have upper := (abs_le.mp affine).2
  linarith

end Vegas.OnePacketComparison
