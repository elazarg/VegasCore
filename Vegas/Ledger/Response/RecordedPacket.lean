module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.FreshPacketAcceptance
public import Vegas.Ledger.Response.CanonicalDecision
public import Vegas.Ledger.Builder.Timely

@[expose] public section

/-! # Acceptable protected packets

A fresh packet records the actual ledger packet, the public readiness and inclusion window
at its submission, and the handler's acceptance predicate. Authentic openings may publish
failure when deferred guards reject them.
-/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

/-- The envelope a response transmitting `material` emits. -/
def sentEnvelope (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (material : (reactiveApplication deadlines leaks).Submission) :
    Message Player (EnvelopeContent graph) :=
  ⟨(who, execution.network.nextSerial who),
    (reactiveApplication deadlines leaks).packet
      ((reactiveApplication deadlines leaks).submit execution.application who material) who
      (execution.network.known who) material⟩

/-- The recall entry a response appends: the view it was made from, the
response, and the envelope it emits. -/
def respondEntry (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (response : (reactiveApplication deadlines leaks).Action) :
      (reactiveApplication deadlines leaks).PlayerEntry :=
  ⟨execution.observe (reactiveApplication deadlines leaks) who, response,
    response.transmission.map (sentEnvelope deadlines leaks execution who)⟩

variable {deadlines leaks} in
/-- The entry of a transmitting response records its envelope. -/
theorem respondEntry_of_transmission (execution : (reactiveApplication deadlines leaks).Execution)
    (who : Player) (response : (reactiveApplication deadlines leaks).Action)
    (material : (reactiveApplication deadlines leaks).Submission)
    (submits : response.transmission = some material) :
    respondEntry deadlines leaks execution who response =
      ⟨execution.observe (reactiveApplication deadlines leaks) who, response,
        some (sentEnvelope deadlines leaks execution who material)⟩ := by
  unfold respondEntry
  rw [submits]
  rfl
/-- A fresh packet the handler accepts when included in time: the acceptance part
of the audit's public conformance rule, evaluated on the view its author saw
when emitting it. -/
def AcceptableFreshPacket (entry : (reactiveApplication deadlines leaks).PlayerEntry)
    (message : Message Player (EnvelopeContent graph)) : Prop :=
  (freshPacketAcceptable deadlines)
  entry.beforeView.application.publicView message

/-- One recorded fresh packet of `owner` for `event`: a fresh submission, sent
while the event was ready and early enough that an inclusion within
`bound event` slots lands before the deadline, and acceptable on the view its
author saw. -/
structure FreshPacket (owner : Player) (event : graph.EventId)
    (bound : graph.EventId → Nat)
    (entry : (reactiveApplication deadlines leaks).PlayerEntry)
    (message : Message Player (EnvelopeContent graph)) : Prop where
  fresh : ∃ material, entry.action.transmission = some material
  emitted : entry.emitted = some message
  authored : message.sender = owner
  addressed : message.payload.packet.event? graph = some event
  ready : entry.beforeView.application.publicView.EventReady event
  fits : entry.beforeView.application.publicView.InclusionFitsDeadline
      deadlines bound event
  conforming : AcceptableFreshPacket deadlines leaks entry message

/-- An event completes only together with an accepting receipt for `id`, and
every receipt for `id` is accompanied by an accepting one. -/
def Settled (event : graph.EventId) (id : MessageId Player)
    (execution : (reactiveApplication deadlines leaks).Execution) : Prop :=
  (event ∈ execution.application.config.cut.completed → (id, true) ∈ execution.receipts) ∧
    (∀ accepted, (id, accepted) ∈ execution.receipts → (id, true) ∈ execution.receipts) ∧
    ((id, true) ∈ execution.receipts → event ∈ execution.application.config.cut.completed)

/-- Every recorded fresh packet of `owner` for `event`, with no other identifier
emitted by `owner` for the event, is settled. -/
def SettlesFreshPackets (owner : Player) (event : graph.EventId)
    (bound : graph.EventId → Nat)
    (execution : (reactiveApplication deadlines leaks).Execution) :
    Prop :=
  ∀ earlier entry later message, execution.logs owner = earlier ++ entry :: later →
    FreshPacket deadlines leaks owner event bound entry message →
    (∀ other ∈ earlier ++ later, ¬ EmitsOtherFor deadlines leaks other
        event message.id) →
    Settled deadlines leaks event message.id execution

end Vegas.Ledger
