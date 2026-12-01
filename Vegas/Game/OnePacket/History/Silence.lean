module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.ActorRecord
public import Vegas.Game.OnePacket.History.Factorization

@[expose] public section

/-! # Silence of other players in forced states of an observer

At a history of the one-packet game in a forced state of an observer `who`,
while an event is ready, a player other than `who` keeps silence when it is not
the event's actor, and also when it has already emitted a packet for the event
(`Vegas.onePacket_silent_of_forcedObserver`). A packet for a later event has no
readiness token; a packet for a completed event is a second packet for it,
since that event was completed by an accepted packet of its actor, who
otherwise would owe a failure, which the observer's forced state rules out; and
a packet for the ready event is a second packet once one was emitted. For the
same reasons a transmission of a player other than `who` names the ready event,
of which that player is the actor (`Vegas.onePacket_named_of_forcedObserver`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  (bounds : MessageBounds setup.informationGraph)

/-- **Silence of other players.** At a history of the one-packet game in a
forced state of `who`, while an event is ready, every one-packet response of a
player other than `who` keeps silence, if that player is not the event's actor
or has already emitted a packet naming the event. -/
theorem onePacket_silent_of_forcedObserver (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler) (who : Player)
    {control : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    (forced : ForcedState setup timeouts leaks who (some control))
    {event : setup.informationGraph.EventId} (ready :
      control.execution.application.config.cut.Ready event)
    (other : Player) (notWho : other ≠ who)
    (emitted : setup.informationGraph.actor? event = some other →
      ∃ message ∈ (application setup timeouts leaks).outputs (control.execution.logs other),
        message.payload.call.event? setup.informationGraph = some event)
    (response : (application setup timeouts leaks).Action)
    (member : response ∈ bounds.onePacketActions timeouts leaks other
      (control.execution.logs other)
      (control.execution.observe (application setup timeouts leaks) other)) :
    response.transmission = none := by
  let app := application setup timeouts leaks
  rcases ((bounds.mem_onePacketActions timeouts leaks other _ _ response).mp member).2 with
    silent | ⟨material, _, permitted⟩
  · exact silent
  exfalso
  have rawTrace : (app.protocol (initialDistribution setup) horizon scheduler).Trace
    (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon
      scheduler trace
  obtain ⟨rank, point, ordered, decoded, forcedPoint⟩ := forced
  obtain ⟨inputRecall, serialRecall, _⟩ := (countRecall_history timeouts) leaks rawTrace
  have facts := legalFacts setup leaks horizon scheduler control rawTrace
  have ledgerInputs : ∀ message ∈ control.execution.network.ledger,
      message ∈ control.execution.network.inputs := by
    intro message onLedger
    obtain ⟨entry, entryPresent, material, _transmission, emitted, _packet⟩ :=
      facts.provenance.ledger message onLedger
    have recalled : message ∈ app.outputs (control.execution.logs message.sender) :=
      List.mem_filterMap.mpr ⟨entry, entryPresent, emitted⟩
    rw [← inputRecall message.sender] at recalled
    exact (List.mem_filter.mp recalled).1
  obtain ⟨recordRank, ⟨residual⟩, record⟩ :=
    actorRecord_history (timeouts := timeouts) (failureProfile setup.program) horizon scheduler
      rawTrace
  have sameRank := EventOrder.Cut.IsPrefix.unique ordered residual.checkpoint.ordered
  subst sameRank
  set envelope := (localEnvelope timeouts) leaks other (control.execution.logs other)
    (control.execution.observe app other) material with envelopeEq
  obtain ⟨tokenValid, correct, first⟩ := (countPermits_eq_true_iff _ _).mp permitted
  obtain ⟨named, namedEvent, tokenEq⟩ := (WitnessedPacket.tokenValid_iff _).mp tokenValid
  have sender : envelope.sender = other := rfl
  have actor := correct.actor namedEvent
  rw [sender] at actor
  have earlierFirst : ∀ message ∈ control.execution.network.inputs, message.sender = other →
      message.payload.call.event? setup.informationGraph = some named → False := by
    intro message present messageSender messageNamed
    have recalled : message ∈ app.outputs (control.execution.logs other) := by
      rw [← inputRecall other]
      exact List.mem_filter.mpr ⟨present, by simp [messageSender]⟩
    have lower : message.id.2 < envelope.id.2 := by
      have bound := facts.serials.inputs message present
      change message.id.2 < control.execution.network.nextSerial message.sender at bound
      rw [messageSender, serialRecall other] at bound
      exact bound
    exact first message ⟨recalled, messageSender.trans sender.symm, lower⟩
      (messageNamed.trans namedEvent.symm)
  have issued : ∀ predecessor ∈ setup.informationGraph.order.predecessors named,
      predecessor ∈ control.execution.application.config.cut.completed := by
    have token : control.execution.application.publicView.tokenFor envelope.payload.call =
        some ⟨named⟩ := tokenEq
    unfold PublicView.tokenFor at token
    rw [namedEvent, Option.bind_some] at token
    obtain ⟨_, complete⟩ := (PublicView.readinessToken?_eq_some_iff _ named ⟨named⟩).mp token
    intro predecessor member
    exact (control.execution.application.config.history_exact predecessor).mp
      (complete predecessor member)
  by_cases completed : named ∈ control.execution.application.config.cut.completed
  · rcases record named completed other actor with
      ⟨message, onLedger, _, messageNamed, messageSender⟩ | owed
    · exact earlierFirst message (ledgerInputs message onLedger) messageSender
        messageNamed
    · exact ((forcedPoint.2 other notWho).2) (owed point decoded)
  · have same := setup.informationGraph.sequentialize_ready_unique _
      ⟨completed, fun predecessor member => issued predecessor member⟩ ready
    subst same
    obtain ⟨message, recalled, messageNamed⟩ := emitted actor
    rw [← inputRecall other] at recalled
    obtain ⟨present, fromOther⟩ := List.mem_filter.mp recalled
    exact earlierFirst message present (by simpa using fromOther) messageNamed

/-- **A transmission of another player names the ready event.** At a history
of the one-packet game in a forced state of `who`, every transmitting
one-packet response of a player other than `who` names a ready event, of which
that player is the actor. -/
theorem onePacket_named_of_forcedObserver (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler) (who : Player)
    {control : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    (forced : ForcedState setup timeouts leaks who (some control))
    (other : Player) (notWho : other ≠ who)
    {material : (application setup timeouts leaks).Submission}
    (member : (⟨some material⟩ : (application setup timeouts leaks).Action) ∈
      bounds.onePacketActions timeouts leaks other (control.execution.logs other)
        (control.execution.observe (application setup timeouts leaks) other)) :
    ∃ event, control.execution.application.config.cut.Ready event ∧
      material.call.packet.event? setup.informationGraph = some event ∧
      setup.informationGraph.actor? event = some other := by
  let app := application setup timeouts leaks
  rcases ((bounds.mem_onePacketActions timeouts leaks other _ _ _).mp member).2 with
    silent | ⟨material', transmitted, permitted⟩
  · cases silent
  cases transmitted
  have rawTrace : (app.protocol (initialDistribution setup) horizon scheduler).Trace
    (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon
      scheduler trace
  obtain ⟨rank, point, ordered, decoded, forcedPoint⟩ := forced
  obtain ⟨inputRecall, serialRecall, _⟩ := (countRecall_history timeouts) leaks rawTrace
  have facts := legalFacts setup leaks horizon scheduler control rawTrace
  have ledgerInputs : ∀ message ∈ control.execution.network.ledger,
      message ∈ control.execution.network.inputs := by
    intro message onLedger
    obtain ⟨entry, entryPresent, material, _transmission, emitted, _packet⟩ :=
      facts.provenance.ledger message onLedger
    have recalled : message ∈ app.outputs (control.execution.logs message.sender) :=
      List.mem_filterMap.mpr ⟨entry, entryPresent, emitted⟩
    rw [← inputRecall message.sender] at recalled
    exact (List.mem_filter.mp recalled).1
  obtain ⟨recordRank, ⟨residual⟩, record⟩ :=
    actorRecord_history (timeouts := timeouts) (failureProfile setup.program) horizon scheduler
      rawTrace
  have sameRank := EventOrder.Cut.IsPrefix.unique ordered residual.checkpoint.ordered
  subst sameRank
  set envelope := (localEnvelope timeouts) leaks other (control.execution.logs other)
    (control.execution.observe app other) material with envelopeEq
  obtain ⟨tokenValid, correct, first⟩ := (countPermits_eq_true_iff _ _).mp permitted
  obtain ⟨named, namedEvent, tokenEq⟩ := (WitnessedPacket.tokenValid_iff _).mp tokenValid
  have sender : envelope.sender = other := rfl
  have actor := correct.actor namedEvent
  rw [sender] at actor
  have issued : ∀ predecessor ∈ setup.informationGraph.order.predecessors named,
      predecessor ∈ control.execution.application.config.cut.completed := by
    have token : control.execution.application.publicView.tokenFor envelope.payload.call =
        some ⟨named⟩ := tokenEq
    unfold PublicView.tokenFor at token
    rw [namedEvent, Option.bind_some] at token
    obtain ⟨_, complete⟩ := (PublicView.readinessToken?_eq_some_iff _ named ⟨named⟩).mp token
    intro predecessor member
    exact (control.execution.application.config.history_exact predecessor).mp
      (complete predecessor member)
  by_cases completed : named ∈ control.execution.application.config.cut.completed
  · exfalso
    rcases record named completed other actor with
      ⟨message, onLedger, _, messageNamed, messageSender⟩ | owed
    · have present : message ∈ control.execution.network.inputs :=
        ledgerInputs message onLedger
      have recalled : message ∈ app.outputs (control.execution.logs other) := by
        rw [← inputRecall other]
        exact List.mem_filter.mpr ⟨present, by simp [messageSender]⟩
      have lower : message.id.2 < envelope.id.2 := by
        have bound := facts.serials.inputs message present
        change message.id.2 < control.execution.network.nextSerial message.sender at bound
        rw [messageSender, serialRecall other] at bound
        exact bound
      exact first message ⟨recalled, messageSender.trans sender.symm, lower⟩
        (messageNamed.trans namedEvent.symm)
    · exact ((forcedPoint.2 other notWho).2) (owed point decoded)
  · exact ⟨named, ⟨completed, fun predecessor member => issued predecessor member⟩, namedEvent,
      actor⟩

end Vegas
