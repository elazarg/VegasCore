module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.CompletionObservation

@[expose] public section

/-! # Focal observation of focal-authored packet handling -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

private theorem handle_playerView_transport_of_sender (timeouts : EventTimeouts graph)
    (left right after : State graph) (focal : Player) (message : Message Player (Payload graph))
    (views : left.playerView focal = right.playerView focal) (sender : message.sender = focal)
    (accepted : handle timeouts left message = some after) :
    ∃ next, handle timeouts right message = some next ∧
      after.playerView focal = next.playerView focal := by
  have publicEq : left.publicView = right.publicView :=
    congrArg PlayerView.publicView views
  have observationEq := left.playerView_observation_eq right focal views
  have statusEq : left.config.disqualified = right.config.disqualified :=
    congrArg EventPlayerObservation.disqualified observationEq
  have candidatesEq : (fun slot => left.candidates.lookup (focal, slot)) =
      fun slot => right.candidates.lookup (focal, slot) :=
    congrArg PlayerView.candidates views
  have acceptedEq : left.accepted = right.accepted :=
    congrArg PublicView.accepted publicEq
  have clockEq : left.clock = right.clock := congrArg PublicView.clock publicEq
  have activatedEq : left.activatedAt = right.activatedAt :=
    congrArg PublicView.activatedAt publicEq
  have orderEq : left.config.history.map EventCompletion.event =
      right.config.history.map EventCompletion.event :=
    congrArg EventPlayerObservation.completionOrder observationEq
  have cutEq : left.config.cut = right.config.cut :=
    cut_eq_of_completionOrder_eq left.config right.config orderEq
  have playerStoreEq : graph.playerStore focal left.config.store =
      graph.playerStore focal right.config.store :=
    congrArg EventPlayerObservation.store observationEq
  have readyTransport {event : graph.EventId} (ready : left.config.cut.Ready event) :
      right.config.cut.Ready event := by
    simpa only [← cutEq] using ready
  have timelyTransport {event : graph.EventId} (timely : left.WithinDeadline timeouts event) :
      right.WithinDeadline timeouts event := by
    unfold State.WithinDeadline at timely ⊢
    rw [← activatedEq, ← clockEq]
    exact timely
  rcases message with ⟨id, packet⟩
  change id.1 = focal at sender
  cases packet with
  | malformed raw => simp [handle] at accepted
  | commitment event candidate =>
      obtain ⟨active, ready, timely, owner, payload, outputEq, codeEq, view, senderOwner,
        handleOwner, vacant, unused, afterEq⟩ :=
        (handle_commitment_iff timeouts left after id event candidate).mp accepted
      have ownerEq : owner = focal := senderOwner.symm.trans sender
      cases ownerEq
      rcases candidate with ⟨candidateOwner, slot⟩
      change candidateOwner = focal at handleOwner
      subst candidateOwner
      have rightVacant : right.accepted (.inr event) = none := by
        rw [← acceptedEq]
        exact vacant
      have rightUnused : right.HandleUnused (focal, slot) := by
        intro field
        rw [← acceptedEq]
        exact unused field
      have resultEq : left.bindingResult (focal, slot) payload =
          right.bindingResult (focal, slot) payload := by
        unfold State.bindingResult
        rw [congrFun candidatesEq slot]
      have rightAccepted := handle_commitment_eq timeouts right id event (focal, slot) focal
        payload outputEq codeEq view (readyTransport ready) (timelyTransport timely)
        (by simpa only [← statusEq] using active) senderOwner rfl rightVacant rightUnused
      refine ⟨_, rightAccepted, ?_⟩
      rw [afterEq]
      apply State.acceptHandle_playerView_congr
      apply State.complete_playerView_congr left right focal publicEq observationEq candidatesEq
        event ready (readyTransport ready)
      · intro _
        rw [resultEq]
      · intro _
        rw [resultEq]
      · rw [left.config.completion_bind_some_newlyDisqualified event focal payload outputEq codeEq,
          right.config.completion_bind_some_newlyDisqualified event focal payload outputEq codeEq]
  | opening event candidate raw =>
      obtain ⟨active, ready, timely, owner, payload, binding, checks, outputEq, codeEq, value,
        result, view, senderOwner, handleOwner, associated, rawEq, verified, stored,
        resolved, afterEq⟩ :=
        (handle_opening_iff timeouts left after id event candidate raw).mp accepted
      have ownerEq : owner = focal := senderOwner.symm.trans sender
      cases ownerEq
      rcases candidate with ⟨candidateOwner, slot⟩
      change candidateOwner = focal at handleOwner
      subst candidateOwner
      have rightAssociated : right.accepted binding.field = some (focal, slot) := by
        rw [← acceptedEq]
        exact associated
      have rightVerified : right.candidates.lookup (focal, slot) =
          .openable ⟨payload, value⟩ := by
        rw [← congrFun candidatesEq slot]
        exact verified
      have rightStored : binding.get? right.config.store = some (.success value) := by
        rw [← binding.get?_playerStore focal right.config.store rfl, ← playerStoreEq,
          binding.get?_playerStore focal left.config.store rfl]
        exact stored
      have rightResolved : EventCode.resolveOutput? binding checks true right.config.store =
          some result := by
        rw [← EventCode.resolveOutput?_playerStore binding checks right.config.store true,
          ← playerStoreEq,
          EventCode.resolveOutput?_playerStore binding checks left.config.store true]
        exact resolved
      have rightAccepted := handle_opening_eq timeouts right id event (focal, slot) focal
        payload binding checks outputEq codeEq view (readyTransport ready)
        (timelyTransport timely) (by simpa only [← statusEq] using active)
        senderOwner rfl rightAssociated value rightVerified rightStored
        result rightResolved
      rw [rawEq]
      refine ⟨_, rightAccepted, ?_⟩
      rw [afterEq]
      apply State.complete_playerView_congr left right focal publicEq observationEq candidatesEq
        event ready (readyTransport ready)
      · exact fun _ => rfl
      · exact fun _ => rfl
      · rw [left.config.completion_resolve_newlyDisqualified event focal payload binding checks
          outputEq codeEq, right.config.completion_resolve_newlyDisqualified event focal payload
          binding checks outputEq codeEq, statusEq]

/-- Handling the same focal-authored packet has the same focal observation in
two states with equal focal views. Foreign candidate meanings, binding values,
and supplied graph actions need not agree. -/
theorem handle_playerView_congr_of_sender
    (timeouts : EventTimeouts graph) (left right : State graph) (focal : Player)
    (message : Message Player (Payload graph))
    (views : left.playerView focal = right.playerView focal)
    (sender : message.sender = focal) :
    Option.map (fun state => state.playerView focal) (handle timeouts left message) =
      Option.map (fun state => state.playerView focal) (handle timeouts right message) := by
  cases leftEq : handle timeouts left message with
  | none =>
      cases rightEq : handle timeouts right message with
      | none => rfl
      | some after =>
          obtain ⟨next, impossible, _⟩ :=
            handle_playerView_transport_of_sender timeouts right left after
              focal message views.symm sender rightEq
          rw [leftEq] at impossible
          cases impossible
  | some after =>
      obtain ⟨next, rightEq, equal⟩ :=
        handle_playerView_transport_of_sender timeouts left right after
          focal message views sender leftEq
      rw [rightEq]
      exact congrArg some equal

private theorem handle_commitment_playerView_transport (timeouts : EventTimeouts graph)
    (left right after : State graph) (focal : Player) (id : MessageId Player)
    (event : graph.EventId) (candidate : Handle graph)
    (views : left.playerView focal = right.playerView focal)
    (accepted : handle timeouts left ⟨id, .commitment event candidate⟩ = some after) :
    ∃ next, handle timeouts right ⟨id, .commitment event candidate⟩ = some next ∧
      after.playerView focal = next.playerView focal := by
  have publicEq : left.publicView = right.publicView :=
    congrArg PlayerView.publicView views
  have observationEq := left.playerView_observation_eq right focal views
  have statusEq : left.config.disqualified = right.config.disqualified :=
    congrArg EventPlayerObservation.disqualified observationEq
  have candidatesEq := congrArg PlayerView.candidates views
  have acceptedEq : left.accepted = right.accepted :=
    congrArg PublicView.accepted publicEq
  have clockEq : left.clock = right.clock := congrArg PublicView.clock publicEq
  have activatedEq : left.activatedAt = right.activatedAt :=
    congrArg PublicView.activatedAt publicEq
  have cutEq : left.config.cut = right.config.cut :=
    cut_eq_of_completionOrder_eq left.config right.config
      (congrArg EventPlayerObservation.completionOrder observationEq)
  change (fun slot => left.candidates.lookup (focal, slot)) =
    (fun slot => right.candidates.lookup (focal, slot)) at candidatesEq
  obtain ⟨active, ready, timely, owner, payload, outputEq, codeEq, view, sender, handleOwner,
    vacant, unused, afterEq⟩ :=
    (handle_commitment_iff timeouts left after id event candidate).mp accepted
  have rightReady : right.config.cut.Ready event := by simpa only [← cutEq] using ready
  have rightTimely : right.WithinDeadline timeouts event := by
    unfold State.WithinDeadline at timely ⊢
    rw [← activatedEq, ← clockEq]
    exact timely
  have rightVacant : right.accepted (.inr event) = none := by
    rw [← acceptedEq]
    exact vacant
  have rightUnused : right.HandleUnused candidate := by
    intro field
    rw [← acceptedEq]
    exact unused field
  have resultEq (ownerFocal : owner = focal) :
      left.bindingResult candidate payload = right.bindingResult candidate payload := by
    rcases candidate with ⟨candidateOwner, slot⟩
    change candidateOwner = owner at handleOwner
    have actualOwner : candidateOwner = focal := handleOwner.trans ownerFocal
    cases actualOwner
    unfold State.bindingResult
    rw [congrFun candidatesEq slot]
  have rightAccepted := handle_commitment_eq timeouts right id event candidate owner payload
    outputEq codeEq view rightReady rightTimely
    (by simpa only [← statusEq] using active) sender handleOwner rightVacant rightUnused
  refine ⟨_, rightAccepted, ?_⟩
  rw [afterEq]
  apply State.acceptHandle_playerView_congr
  apply State.complete_playerView_congr left right focal publicEq observationEq candidatesEq
    event ready rightReady
  · intro visible
    unfold EventGraph.fieldVisibleTo at visible
    change (graph.outputLayout event).VisibleTo focal at visible
    rw [outputEq] at visible
    change owner = focal at visible
    rw [resultEq visible]
  · intro focalActor
    have ownerActor : graph.actor? event = some owner := by
      change (graph.nodes event).actor = some owner
      rw [← EventCode.actor_cast outputEq (graph.nodes event), codeEq]
      rfl
    rw [resultEq (Option.some.inj (ownerActor.symm.trans focalActor))]
  · rw [left.config.completion_bind_some_newlyDisqualified event owner payload outputEq codeEq,
      right.config.completion_bind_some_newlyDisqualified event owner payload outputEq codeEq]

/-- Commitment packets have the same acceptance status and focal result under
equal focal views, regardless of their sender.  A foreign binding result may
differ semantically, but both its value and its action are hidden from the
focal observer. -/
theorem handle_commitment_playerView_congr
    (timeouts : EventTimeouts graph) (left right : State graph) (focal : Player)
    (id : MessageId Player) (event : graph.EventId) (candidate : Handle graph)
    (views : left.playerView focal = right.playerView focal) :
    Option.map (fun state => state.playerView focal)
        (handle timeouts left ⟨id, .commitment event candidate⟩) =
      Option.map (fun state => state.playerView focal)
        (handle timeouts right ⟨id, .commitment event candidate⟩) := by
  cases leftEq : handle timeouts left ⟨id, .commitment event candidate⟩ with
  | none =>
      cases rightEq : handle timeouts right ⟨id, .commitment event candidate⟩ with
      | none => rfl
      | some after =>
          obtain ⟨next, impossible, _⟩ :=
            handle_commitment_playerView_transport timeouts right left after
              focal id event candidate views.symm rightEq
          rw [leftEq] at impossible
          cases impossible
  | some after =>
      obtain ⟨next, rightEq, equal⟩ :=
        handle_commitment_playerView_transport timeouts left right after
          focal id event candidate views leftEq
      rw [rightEq]
      exact congrArg some equal

end Vegas.EventGraphRuntime
