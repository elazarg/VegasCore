module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.PublicState
public import Vegas.Ledger.Response.Decision

@[expose] public section

/-! # Public conformance of a fresh packet

The check reads the public view and a signed envelope. It admits, for a ready event within its
deadline, the first commitment at the expected slot, whatever it hides, and an authentic opening
with its certificate. It uses public readiness and ledger metadata only, so it does not depend on
how the ledger orders ready events. Every conforming packet names a ready event of its sender.
-/

noncomputable section

namespace Vegas.Ledger

section

/-! ## Canonical certified opening packets

The public format admits only an opening with its exactly matching certificate.
Accepted packets in this format identify the current binding's fixed value.
Owned and forwarded requests for that certificate have the same semantic normal
form, without assuming an empty known-packet list or a particular value type.

This is a packet-format theorem. Readiness, deadlines and source conformance
remain separate obligations. In particular, a truthful opening can still yield
guard-rejected publication failure; identifying it with a source opening requires
guard-free code or a proof that the publication checks succeed.
-/

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- The packet admits neither a missing or mismatching certificate nor another kind of packet.
It does not inspect a private expected value, event phase, or source strategy. -/
def certifiedOpening (content : EnvelopeContent graph) : Bool :=
  match content.packet, content.certificate with
  | .opening _ candidate raw, some fact => decide (fact = ⟨candidate, raw⟩)
  | _, _ => false

theorem certifiedOpening_iff (content : EnvelopeContent graph) :
    certifiedOpening content = true ↔
      ∃ event candidate raw credential, content =
        ⟨.opening event candidate raw, some ⟨candidate, raw⟩, credential⟩ := by
  constructor
  · intro conforming
    rcases content with ⟨packet, evidence, credential⟩
    cases packet <;> cases evidence <;>
      simp only [certifiedOpening, Bool.false_eq_true, decide_eq_true_eq] at conforming
    rename_i event candidate raw fact
    subst fact
    exact ⟨event, candidate, raw, credential, rfl⟩
  · rintro ⟨event, candidate, raw, credential, rfl⟩
    simp only [certifiedOpening, decide_true]

end

section

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)

/-- Packet conformance uses no private candidate value or source strategy. -/
def freshEnvelope (view : PublicView graph)
    (message : Message Player (EnvelopeContent graph)) : Prop :=
  match message.payload.packet with
  | .commitment event candidate =>
      view.BindingIncludable deadlines ⟨message.id, message.payload.packet⟩ ∧
      candidate = (message.sender, .prepared (view.bindingCount message.sender)) ∧
      message.payload.certificate = none ∧ message.payload.credential = some ⟨event⟩
  | .opening event candidate raw =>
      view.EventReady event ∧
      (match view.readySince event with
        | none => False
        | some entered => view.clock - entered < deadlines.duration event) ∧
      certifiedOpening message.payload = true ∧
      (match nodeView graph event with
        | .resolve owner payload binding _ _ _ =>
            message.sender = owner ∧ candidate.1 = owner ∧
            view.accepted binding.field = some candidate ∧ raw.ty = payload ∧
            message.payload.credential = some ⟨event⟩
        | .bind .. | .sample .. => False)
  | .malformed .. => False

theorem freshEnvelope_binding_iff (view : PublicView graph)
    (id : MessageId Player) (event : graph.EventId) (candidate : Handle graph)
    (evidence : Option (OpeningCertificate graph))
    (credential : Option (ReadinessCredential graph)) :
    (freshEnvelope deadlines) view ⟨id, ⟨.commitment event candidate, evidence, credential⟩⟩ ↔
      view.BindingIncludable deadlines ⟨id, .commitment event candidate⟩ ∧
      candidate = (id.1, .prepared (view.bindingCount id.1)) ∧ evidence = none ∧
        credential = some ⟨event⟩ := Iff.rfl

/-- Every conforming fresh packet names a publicly ready event. -/
theorem freshEnvelope_ready (view : PublicView graph)
    (message : Message Player (EnvelopeContent graph))
    (permitted : (freshEnvelope deadlines) view message) :
    ∃ event, message.payload.packet.event? graph = some event ∧ view.EventReady event := by
  cases packet : message.payload.packet with
  | commitment event candidate =>
      simp only [freshEnvelope, packet, PublicView.BindingIncludable] at permitted
      exact ⟨event, rfl, permitted.1.2.1⟩
  | opening event candidate raw =>
      simp only [freshEnvelope, packet] at permitted
      exact ⟨event, rfl, permitted.1⟩
  | malformed =>
      simp only [freshEnvelope, packet] at permitted

/-- Every conforming fresh packet names a ready event whose actor is its sender. -/
theorem freshEnvelope_owned (view : PublicView graph)
    (message : Message Player (EnvelopeContent graph))
    (permitted : (freshEnvelope deadlines) view message) :
    ∃ event, message.payload.packet.event? graph = some event ∧ view.EventReady event ∧
      graph.actor? event = some message.sender := by
  cases packet : message.payload.packet with
  | commitment event candidate =>
      simp only [freshEnvelope, packet] at permitted
      have bound := permitted.1
      simp only [PublicView.BindingIncludable] at bound
      cases node : nodeView graph event with
      | bind owner payload outputEq codeEq =>
          simp only [node] at bound
          have authored : message.sender = owner := bound.2.2.2.1
          have actor := congrArg EventCode.actor codeEq
          rw [EventCode.actor_cast outputEq (graph.nodes event)] at actor
          exact ⟨event, rfl, bound.2.1, authored ▸ actor⟩
      | sample payload kernel outputEq codeEq =>
          simp only [node, and_false] at bound
      | resolve owner payload binding checks outputEq codeEq =>
          simp only [node, and_false] at bound
  | opening event candidate raw =>
      simp only [freshEnvelope, packet] at permitted
      cases node : nodeView graph event with
      | bind owner payload outputEq codeEq =>
          simp only [node, and_false] at permitted
      | sample payload kernel outputEq codeEq =>
          simp only [node, and_false] at permitted
      | resolve owner payload binding checks outputEq codeEq =>
          simp only [node] at permitted
          have authored : message.sender = owner := permitted.2.2.2.1
          have actor := congrArg EventCode.actor codeEq
          rw [EventCode.actor_cast outputEq (graph.nodes event)] at actor
          exact ⟨event, rfl, permitted.1, authored ▸ actor⟩
  | malformed =>
      simp only [freshEnvelope, packet] at permitted

end

end Vegas.Ledger
