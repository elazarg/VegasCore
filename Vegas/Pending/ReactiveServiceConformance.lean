module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveGuardConformance
public import Vegas.Pending.EventPublicState

@[expose] public section

/-! # Public conformance for binding and guarded disclosure phases

The checker reads the public view, its prior ledger and a signed envelope. It
admits, for a ready event within its deadline, the first canonical opaque
binding regardless of hidden opening material, and one authentic certified
opening. It uses public readiness and ledger metadata, with no
service cursor, so conformance does not depend on how an order serves ready events.
Already published envelopes and the current pending envelope remain
permitted. Serial evidence detects another fresh envelope without requiring
the auditor to have sampled the earlier one; it counts distinct identifiers,
so a chain that includes a published envelope again does not shift
any author's expected serial. Public default is a source-game outcome.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (timeouts : EventTimeouts graph)

/-- Packet conformance uses no private candidate value or source strategy. -/
def freshServiceEnvelope (view : PublicView graph)
    (message : Message Player (WitnessedPacket graph)) : Prop :=
  match message.payload.call with
  | .commitment event candidate =>
      view.BindingIncludable timeouts ⟨message.id, message.payload.call⟩ ∧
      candidate = (message.sender, .prepared (view.bindingCount message.sender)) ∧
      message.payload.evidence = none ∧ message.payload.token = some ⟨event⟩
  | .opening event candidate raw =>
      view.EventReady event ∧
      (match view.activatedAt event with
        | none => False
        | some entered => view.clock - entered < timeouts.duration event) ∧
      certifiedOpening message.payload = true ∧
      (match nodeView graph event with
        | .resolve owner payload binding _ _ _ =>
            message.sender = owner ∧ candidate.1 = owner ∧
            view.accepted binding.field = some candidate ∧ raw.ty = payload ∧
            message.payload.token = some ⟨event⟩
        | .bind .. | .sample .. => False)
  | .malformed .. => False

theorem freshServiceEnvelope_binding_iff (view : PublicView graph)
    (id : MessageId Player) (event : graph.EventId) (candidate : Handle graph)
    (evidence : Option (OpeningFact graph)) (token : Option (ReadinessToken graph)) :
    (freshServiceEnvelope timeouts) view ⟨id, ⟨.commitment event candidate, evidence, token⟩⟩ ↔
      view.BindingIncludable timeouts ⟨id, .commitment event candidate⟩ ∧
      candidate = (id.1, .prepared (view.bindingCount id.1)) ∧ evidence = none ∧
        token = some ⟨event⟩ := Iff.rfl

/-- Every conforming fresh call names a publicly ready event. -/
theorem freshServiceEnvelope_ready (view : PublicView graph)
    (message : Message Player (WitnessedPacket graph))
    (permitted : (freshServiceEnvelope timeouts) view message) :
    ∃ event, message.payload.call.event? graph = some event ∧ view.EventReady event := by
  cases call : message.payload.call with
  | commitment event candidate =>
      simp only [freshServiceEnvelope, call, PublicView.BindingIncludable] at permitted
      exact ⟨event, rfl, permitted.1.2.1⟩
  | opening event candidate raw =>
      simp only [freshServiceEnvelope, call] at permitted
      exact ⟨event, rfl, permitted.1⟩
  | malformed =>
      simp only [freshServiceEnvelope, call] at permitted

/-- Every conforming fresh call names a ready event whose actor is its sender. -/
theorem freshServiceEnvelope_owned (view : PublicView graph)
    (message : Message Player (WitnessedPacket graph))
    (permitted : (freshServiceEnvelope timeouts) view message) :
    ∃ event, message.payload.call.event? graph = some event ∧ view.EventReady event ∧
      graph.actor? event = some message.sender := by
  cases call : message.payload.call with
  | commitment event candidate =>
      simp only [freshServiceEnvelope, call] at permitted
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
      simp only [freshServiceEnvelope, call] at permitted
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
      simp only [freshServiceEnvelope, call] at permitted

end Vegas.EventGraphRuntime
