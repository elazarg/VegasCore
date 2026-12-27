module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.CompletionObservation

@[expose] public section

/-! # What a player sees when its own packet is handled -/

noncomputable section

namespace Vegas.Ledger

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

private theorem handle_playerView_transport_of_sender (deadlines : EventDeadlines graph)
    (left right after : State graph) (viewer : Player) (message : Message Player (Packet graph))
    (views : left.playerView viewer = right.playerView viewer) (sender : message.sender = viewer)
    (accepted : handle deadlines left message = some after) :
    ∃ next, handle deadlines right message = some next ∧
      after.playerView viewer = next.playerView viewer := by
  have publicEq : left.publicView = right.publicView :=
    congrArg PlayerView.publicView views
  have observationEq := left.playerView_observation_eq right viewer views
  have statusEq : left.config.disqualified = right.config.disqualified :=
    congrArg EventPlayerObservation.disqualified observationEq
  have candidatesEq : (fun slot => left.candidates.lookup (viewer, slot)) =
      fun slot => right.candidates.lookup (viewer, slot) :=
    congrArg PlayerView.candidates views
  have acceptedEq : left.accepted = right.accepted :=
    congrArg PublicView.accepted publicEq
  have clockEq : left.clock = right.clock := congrArg PublicView.clock publicEq
  have readySinceEq : left.readySince = right.readySince :=
    congrArg PublicView.readySince publicEq
  have orderEq : left.config.history.map EventCompletion.event =
      right.config.history.map EventCompletion.event :=
    congrArg EventPlayerObservation.completionOrder observationEq
  have cutEq : left.config.cut = right.config.cut :=
    cut_eq_of_completionOrder_eq left.config right.config orderEq
  have playerStoreEq : graph.playerStore viewer left.config.store =
      graph.playerStore viewer right.config.store :=
    congrArg EventPlayerObservation.store observationEq
  have readyTransport {event : graph.EventId} (ready : left.config.cut.Ready event) :
      right.config.cut.Ready event := by
    simpa only [← cutEq] using ready
  have timelyTransport {event : graph.EventId} (meets : left.WithinDeadline deadlines event) :
      right.WithinDeadline deadlines event := by
    unfold State.WithinDeadline at meets ⊢
    rw [← readySinceEq, ← clockEq]
    exact meets
  rcases message with ⟨id, packet⟩
  change id.1 = viewer at sender
  cases packet with
  | malformed raw => simp [handle] at accepted
  | commitment event candidate =>
      obtain ⟨active, ready, meets, owner, payload, outputEq, codeEq, view, senderOwner,
        handleOwner, vacant, unused, afterEq⟩ :=
        (handle_commitment_iff deadlines left after id event candidate).mp accepted
      have ownerEq : owner = viewer := senderOwner.symm.trans sender
      cases ownerEq
      rcases candidate with ⟨candidateOwner, slot⟩
      change candidateOwner = viewer at handleOwner
      subst candidateOwner
      have rightVacant : right.accepted (.inr event) = none := by
        rw [← acceptedEq]
        exact vacant
      have rightUnused : right.HandleUnused (viewer, slot) := by
        intro field
        rw [← acceptedEq]
        exact unused field
      have resultEq : left.bindingResult (viewer, slot) payload =
          right.bindingResult (viewer, slot) payload := by
        unfold State.bindingResult
        rw [congrFun candidatesEq slot]
      have rightAccepted := handle_commitment_eq deadlines right id event (viewer, slot) viewer
        payload outputEq codeEq view (readyTransport ready) (timelyTransport meets)
        (by simpa only [← statusEq] using active) senderOwner rfl rightVacant rightUnused
      refine ⟨_, rightAccepted, ?_⟩
      rw [afterEq]
      apply State.acceptHandle_playerView_congr
      apply State.complete_playerView_congr left right viewer publicEq observationEq candidatesEq
        event ready (readyTransport ready)
      · intro _
        rw [resultEq]
      · intro _
        rw [resultEq]
      · rw [left.config.completion_bind_some_newlyDisqualified event viewer payload outputEq codeEq,
          right.config.completion_bind_some_newlyDisqualified event viewer payload outputEq codeEq]
  | opening event candidate raw =>
      obtain ⟨active, ready, meets, owner, payload, binding, checks, outputEq, codeEq, value,
        result, view, senderOwner, handleOwner, associated, rawEq, verified, stored,
        resolved, afterEq⟩ :=
        (handle_opening_iff deadlines left after id event candidate raw).mp accepted
      have ownerEq : owner = viewer := senderOwner.symm.trans sender
      cases ownerEq
      rcases candidate with ⟨candidateOwner, slot⟩
      change candidateOwner = viewer at handleOwner
      subst candidateOwner
      have rightAssociated : right.accepted binding.field = some (viewer, slot) := by
        rw [← acceptedEq]
        exact associated
      have rightVerified : right.candidates.lookup (viewer, slot) =
          .openable ⟨payload, value⟩ := by
        rw [← congrFun candidatesEq slot]
        exact verified
      have rightStored : binding.get? right.config.store = some (.success value) := by
        rw [← binding.get?_playerStore viewer right.config.store rfl, ← playerStoreEq,
          binding.get?_playerStore viewer left.config.store rfl]
        exact stored
      have rightResolved : EventCode.resolveOutput? binding checks true right.config.store =
          some result := by
        rw [← EventCode.resolveOutput?_playerStore binding checks right.config.store true,
          ← playerStoreEq,
          EventCode.resolveOutput?_playerStore binding checks left.config.store true]
        exact resolved
      have rightAccepted := handle_opening_eq deadlines right id event (viewer, slot) viewer
        payload binding checks outputEq codeEq view (readyTransport ready)
        (timelyTransport meets) (by simpa only [← statusEq] using active)
        senderOwner rfl rightAssociated value rightVerified rightStored
        result rightResolved
      rw [rawEq]
      refine ⟨_, rightAccepted, ?_⟩
      rw [afterEq]
      apply State.complete_playerView_congr left right viewer publicEq observationEq candidatesEq
        event ready (readyTransport ready)
      · exact fun _ => rfl
      · exact fun _ => rfl
      · rw [left.config.completion_resolve_newlyDisqualified event viewer payload binding checks
          outputEq codeEq, right.config.completion_resolve_newlyDisqualified event viewer payload
          binding checks outputEq codeEq, statusEq]

/-- Handling the same packet of the viewer gives the viewer the same observation in
two states that the viewer cannot tell apart. Foreign candidate meanings, binding values,
and supplied graph actions need not agree. -/
theorem handle_playerView_congr_of_sender
    (deadlines : EventDeadlines graph) (left right : State graph) (viewer : Player)
    (message : Message Player (Packet graph))
    (views : left.playerView viewer = right.playerView viewer)
    (sender : message.sender = viewer) :
    Option.map (fun state => state.playerView viewer) (handle deadlines left message) =
      Option.map (fun state => state.playerView viewer) (handle deadlines right message) := by
  cases leftEq : handle deadlines left message with
  | none =>
      cases rightEq : handle deadlines right message with
      | none => rfl
      | some after =>
          obtain ⟨next, impossible, _⟩ :=
            handle_playerView_transport_of_sender deadlines right left after
              viewer message views.symm sender rightEq
          rw [leftEq] at impossible
          cases impossible
  | some after =>
      obtain ⟨next, rightEq, equal⟩ :=
        handle_playerView_transport_of_sender deadlines left right after
          viewer message views sender leftEq
      rw [rightEq]
      exact congrArg some equal

private theorem handle_commitment_playerView_transport (deadlines : EventDeadlines graph)
    (left right after : State graph) (viewer : Player) (id : MessageId Player)
    (event : graph.EventId) (candidate : Handle graph)
    (views : left.playerView viewer = right.playerView viewer)
    (accepted : handle deadlines left ⟨id, .commitment event candidate⟩ = some after) :
    ∃ next, handle deadlines right ⟨id, .commitment event candidate⟩ = some next ∧
      after.playerView viewer = next.playerView viewer := by
  have publicEq : left.publicView = right.publicView :=
    congrArg PlayerView.publicView views
  have observationEq := left.playerView_observation_eq right viewer views
  have statusEq : left.config.disqualified = right.config.disqualified :=
    congrArg EventPlayerObservation.disqualified observationEq
  have candidatesEq := congrArg PlayerView.candidates views
  have acceptedEq : left.accepted = right.accepted :=
    congrArg PublicView.accepted publicEq
  have clockEq : left.clock = right.clock := congrArg PublicView.clock publicEq
  have readySinceEq : left.readySince = right.readySince :=
    congrArg PublicView.readySince publicEq
  have cutEq : left.config.cut = right.config.cut :=
    cut_eq_of_completionOrder_eq left.config right.config
      (congrArg EventPlayerObservation.completionOrder observationEq)
  change (fun slot => left.candidates.lookup (viewer, slot)) =
    (fun slot => right.candidates.lookup (viewer, slot)) at candidatesEq
  obtain ⟨active, ready, meets, owner, payload, outputEq, codeEq, view, sender, handleOwner,
    vacant, unused, afterEq⟩ :=
    (handle_commitment_iff deadlines left after id event candidate).mp accepted
  have rightReady : right.config.cut.Ready event := by simpa only [← cutEq] using ready
  have rightTimely : right.WithinDeadline deadlines event := by
    unfold State.WithinDeadline at meets ⊢
    rw [← readySinceEq, ← clockEq]
    exact meets
  have rightVacant : right.accepted (.inr event) = none := by
    rw [← acceptedEq]
    exact vacant
  have rightUnused : right.HandleUnused candidate := by
    intro field
    rw [← acceptedEq]
    exact unused field
  have resultEq (ownerDeviator : owner = viewer) :
      left.bindingResult candidate payload = right.bindingResult candidate payload := by
    rcases candidate with ⟨candidateOwner, slot⟩
    change candidateOwner = owner at handleOwner
    have actualOwner : candidateOwner = viewer := handleOwner.trans ownerDeviator
    cases actualOwner
    unfold State.bindingResult
    rw [congrFun candidatesEq slot]
  have rightAccepted := handle_commitment_eq deadlines right id event candidate owner payload
    outputEq codeEq view rightReady rightTimely
    (by simpa only [← statusEq] using active) sender handleOwner rightVacant rightUnused
  refine ⟨_, rightAccepted, ?_⟩
  rw [afterEq]
  apply State.acceptHandle_playerView_congr
  apply State.complete_playerView_congr left right viewer publicEq observationEq candidatesEq
    event ready rightReady
  · intro visible
    unfold EventGraph.fieldVisibleTo at visible
    change (graph.outputLayout event).VisibleTo viewer at visible
    rw [outputEq] at visible
    change owner = viewer at visible
    rw [resultEq visible]
  · intro deviatorActor
    have ownerActor : graph.actor? event = some owner := by
      change (graph.nodes event).actor = some owner
      rw [← EventCode.actor_cast outputEq (graph.nodes event), codeEq]
      rfl
    rw [resultEq (Option.some.inj (ownerActor.symm.trans deviatorActor))]
  · rw [left.config.completion_bind_some_newlyDisqualified event owner payload outputEq codeEq,
      right.config.completion_bind_some_newlyDisqualified event owner payload outputEq codeEq]

/-- Commitment packets have the same acceptance status and result for the viewer under
equal views, regardless of their sender.  A foreign binding result may
differ semantically, but both its value and its action are hidden from the
viewer. -/
theorem handle_commitment_playerView_congr
    (deadlines : EventDeadlines graph) (left right : State graph) (viewer : Player)
    (id : MessageId Player) (event : graph.EventId) (candidate : Handle graph)
    (views : left.playerView viewer = right.playerView viewer) :
    Option.map (fun state => state.playerView viewer)
        (handle deadlines left ⟨id, .commitment event candidate⟩) =
      Option.map (fun state => state.playerView viewer)
        (handle deadlines right ⟨id, .commitment event candidate⟩) := by
  cases leftEq : handle deadlines left ⟨id, .commitment event candidate⟩ with
  | none =>
      cases rightEq : handle deadlines right ⟨id, .commitment event candidate⟩ with
      | none => rfl
      | some after =>
          obtain ⟨next, impossible, _⟩ :=
            handle_commitment_playerView_transport deadlines right left after
              viewer id event candidate views.symm rightEq
          rw [leftEq] at impossible
          cases impossible
  | some after =>
      obtain ⟨next, rightEq, equal⟩ :=
        handle_commitment_playerView_transport deadlines left right after
          viewer id event candidate views leftEq
      rw [rightEq]
      exact congrArg some equal

end Vegas.Ledger
