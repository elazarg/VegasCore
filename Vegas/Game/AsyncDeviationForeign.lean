module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceFirstTurnCompletion
public import Vegas.Game.SourceServiceDeviationChoice
public import Vegas.Game.SourceServiceCanonicalSlots
public import Interaction.ReactiveRoundCongruence
public import Vegas.Pending.EventActivationOrigin
public import Vegas.Pending.ForeignPublicationTraffic
public import Vegas.Pending.EventBindingInvariant
public import Vegas.Pending.ReactiveGuardedResponse

@[expose] public section

/-! # Honest opponents' decisions and the deviator's traffic

An honest player decides once, at the first turn for its event. With the action fixed, its client
is silent away from that turn and transmits the canonical packet at it. Two executions that look
the same to the deviating player, and in which an honest player binds different values, therefore
continue with traffic that also looks the same to the deviating player.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deps : setup.dataflowGraph.Dependencies} {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- Away from an unrecorded first turn that still fits the deadline, the
decided policy is silent. -/
theorem decidedTurnPolicy_closed {bound : (serviceGraph setup deps).EventId → Nat}
    {owner : Player} {event : (serviceGraph setup deps).EventId}
    (action : (serviceGraph setup deps).Action event)
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (selected : execution.application.publicView.ownTurn? owner = some event)
    (closed : ¬ (ownerTurns owner event execution = 0 ∧
      (eventRecorded (serviceTimeouts setup deps duration)) leaks (execution.logs owner) event =
        false ∧
      execution.application.publicView.InclusionFitsDeadline (serviceTimeouts setup deps duration)
        bound event)) :
    decidedTurnPolicy setup leaks bound owner event action (execution.logs owner)
        (execution.observe (serviceApplication setup deps duration leaks) owner) =
      PMF.pure ⟨none⟩ := by
  have turn := serviceTurn_of_turn execution selected
  unfold decidedTurnPolicy
  by_cases first : ownerTurns owner event execution = 0
  · rw [(serviceApplication setup deps duration leaks).turnScheduledPolicy_selected _ (0 : Fin 1)
      _ _ _ _ (by rw [turn, first]; rfl)]
    unfold fixedOpportunity
    by_cases recorded : (eventRecorded (serviceTimeouts setup deps duration)) leaks
        (execution.logs owner) event = true
    · simp only [recorded, ↓reduceIte, ReactiveApplication.silentPolicy_apply]
    · have unrecorded : (eventRecorded (serviceTimeouts setup deps duration)) leaks
          (execution.logs owner) event = false := by simpa using recorded
      have late : ¬ execution.application.publicView.InclusionFitsDeadline
          (serviceTimeouts setup deps duration) bound event := fun fits =>
        closed ⟨first, unrecorded, fits⟩
      have lateView : ¬ (execution.observe (serviceApplication setup deps duration leaks)
          owner).application.publicView.InclusionFitsDeadline
            (serviceTimeouts setup deps duration) bound event := late
      simp only [unrecorded, Bool.false_eq_true, ↓reduceIte, lateView,
        ReactiveApplication.silentPolicy_apply]
  · rw [(serviceApplication setup deps duration leaks).turnScheduledPolicy_unselected _ _ _ _ _ _
      (by
        intro slot chosen
        rw [turn]
        intro equal
        exact first ((Option.some.inj equal).trans
          ((Fin.val_eq_zero slot).trans (by rfl))))]
    rfl

/-- At an unrecorded first turn, the decided policy is its opportunity. -/
theorem decidedTurnPolicy_open {bound : (serviceGraph setup deps).EventId → Nat}
    {owner : Player} {event : (serviceGraph setup deps).EventId}
    (action : (serviceGraph setup deps).Action event)
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (selected : execution.application.publicView.ownTurn? owner = some event)
    (first : ownerTurns owner event execution = 0) :
    decidedTurnPolicy setup leaks bound owner event action (execution.logs owner)
        (execution.observe (serviceApplication setup deps duration leaks) owner) =
      fixedOpportunity (serviceTimeouts setup deps duration) leaks
        bound owner event action (execution.logs owner)
        (execution.observe (serviceApplication setup deps duration leaks) owner) := by
  have turn := serviceTurn_of_turn execution selected
  unfold decidedTurnPolicy
  rw [(serviceApplication setup deps duration leaks).turnScheduledPolicy_selected _ (0 : Fin 1)
    _ _ _ _ (by rw [turn, first]; rfl)]

/-- An opportunity that transmits a given decision. -/
theorem decidedOpportunity_transmits {bound : (serviceGraph setup deps).EventId → Nat}
    {owner : Player} {event : (serviceGraph setup deps).EventId}
    (action : (serviceGraph setup deps).Action event)
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (unrecorded : (eventRecorded (serviceTimeouts setup deps duration)) leaks
      (execution.logs owner) event = false)
    (fits : execution.application.publicView.InclusionFitsDeadline
      (serviceTimeouts setup deps duration) bound event)
    (material : (serviceApplication setup deps duration leaks).Submission)
    (decision : (canonicalServiceDecision (serviceTimeouts setup deps duration)) leaks owner
      (execution.logs owner) (execution.observe (serviceApplication setup deps duration leaks)
        owner) event action = ⟨some material⟩) :
    fixedOpportunity (serviceTimeouts setup deps duration) leaks
      bound owner event action (execution.logs owner)
        (execution.observe (serviceApplication setup deps duration leaks) owner) =
      PMF.pure ⟨some material⟩ := by
  have fitsView : (execution.observe (serviceApplication setup deps duration leaks)
      owner).application.publicView.InclusionFitsDeadline (serviceTimeouts setup deps duration)
        bound event := fits
  unfold fixedOpportunity
  simp only [unrecorded, Bool.false_eq_true, ↓reduceIte, fitsView, decision, reduceCtorEq]

theorem binding_response_matched
    {horizon leftRemaining rightRemaining : Nat}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {bound : (serviceGraph setup deps).EventId → Nat}
    {event : (serviceGraph setup deps).EventId} {owner focal : Player} {payload : L.Ty}
    (ownerSolitary : (serviceGraph setup deps).OwnerSolitary event)
    (foreign : owner ≠ focal)
    (outputEq : (serviceGraph setup deps).outputLayout event = .binding owner payload)
    (codeEq : cast (congrArg (EventCode (serviceGraph setup deps).layout) outputEq)
      ((serviceGraph setup deps).nodes event) = .bind owner payload)
    (node : nodeView (serviceGraph setup deps) event = .bind owner payload outputEq codeEq)
    (leftChoice rightChoice : Option (PublicationResult (L.Val payload)))
    (admitted : leftChoice.isSome = rightChoice.isSome)
    {left right : (serviceApplication setup deps duration leaks).Execution}
    (same : foreignReadout (leaks := leaks) focal owner event left =
      foreignReadout (leaks := leaks) focal owner event right)
    (leftTrace : ((serviceApplication setup deps duration leaks).protocol
      (serviceInitialDistribution setup deps) horizon scheduler).Trace
        (some ⟨leftRemaining + 1, none, left⟩))
    (rightTrace : ((serviceApplication setup deps duration leaks).protocol
      (serviceInitialDistribution setup deps) horizon scheduler).Trace
        (some ⟨rightRemaining + 1, none, right⟩))
    (leftReady : left.application.config.cut.Ready event)
    (rightReady : right.application.config.cut.Ready event)
    (leftOwn : OwnSubmissionsAtTurn (serviceTimeouts setup deps duration) leaks left owner)
    (leftSlots : EventGraphRuntime.CanonicalSlotsUsed
      (serviceTimeouts setup deps duration) leaks left owner)
    (rightOwn : OwnSubmissionsAtTurn (serviceTimeouts setup deps duration) leaks right owner)
    (rightSlots : EventGraphRuntime.CanonicalSlotsUsed
      (serviceTimeouts setup deps duration) leaks right owner)
    (selected : (.activate owner : (serviceApplication setup deps duration leaks).Command) ∈
      (scheduler left.environmentRecall
        (left.observeEnvironment (serviceApplication setup deps duration leaks))).support)
    (sample : Finset (MessageId Player))
    (sampled : sample ∈ ((serviceApplication setup deps duration leaks).observePending owner
      (left.observationContext _)).support) :
    let leftActive := left.sampledActivation (serviceApplication setup deps duration leaks)
      owner sample
    let rightActive := right.sampledActivation (serviceApplication setup deps duration leaks)
      owner sample
    ∃ leftResponse rightResponse,
      decidedTurnPolicy setup leaks bound owner event
        (cast (congrArg EventField.Action outputEq.symm) leftChoice)
        (leftActive.logs owner) (leftActive.observe
          (serviceApplication setup deps duration leaks) owner) = PMF.pure leftResponse ∧
      decidedTurnPolicy setup leaks bound owner event
        (cast (congrArg EventField.Action outputEq.symm) rightChoice)
        (rightActive.logs owner) (rightActive.observe
          (serviceApplication setup deps duration leaks) owner) = PMF.pure rightResponse ∧
      (submittedEvent? (serviceTimeouts setup deps duration)) leaks leftResponse =
        (submittedEvent? (serviceTimeouts setup deps duration)) leaks rightResponse ∧
      (bindingTraffic (serviceTimeouts setup deps duration)) leaks focal
        (leftActive.respond (serviceApplication setup deps duration leaks) owner leftResponse) =
      (bindingTraffic (serviceTimeouts setup deps duration)) leaks focal
        (rightActive.respond (serviceApplication setup deps duration leaks) owner
          rightResponse) := by
  rw [serviceInitialDistribution_eq_inputs setup] at leftTrace rightTrace
  exact EventGraphRuntime.binding_response_matched (timeouts := serviceTimeouts setup deps duration)
    ownerSolitary foreign outputEq codeEq node leftChoice rightChoice admitted same
    leftTrace rightTrace leftReady rightReady leftOwn leftSlots rightOwn rightSlots selected
    sample sampled

end Vegas
