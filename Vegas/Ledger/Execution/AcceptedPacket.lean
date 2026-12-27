module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.FailureEvidence
public import Vegas.EventGraph.Canonical.PrefixRestriction

@[expose] public section

/-! # Reading an accepted packet after subsequent graph steps -/

noncomputable section

namespace Vegas.Ledger

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {leaks : MessageNetwork.LeakRule Player
    (EnvelopeContent graph)} (deadlines : EventDeadlines graph)

local notation "app" => reactiveApplication deadlines leaks

/-- The receipt and the particular ledger handler update that produced it.
Subsequent graph steps can only extend that update's configuration. -/
def AcceptedPacket (message : Message Player (app).Payload)
    (execution : (app).Execution) : Prop :=
  (message.id, true) ∈ execution.receipts ∧
  ∃ state onLedger, handle deadlines state ⟨message.id, message.payload.packet⟩ = some onLedger ∧
    Relation.ReflTransGen CompletionStep onLedger execution.application

theorem AcceptedPacket.mono {message : Message Player (app).Payload}
    {before after : (app).Execution} (applied : AcceptedPacket deadlines message before)
    (receipts : before.receipts ⊆ after.receipts)
    (path : Relation.ReflTransGen CompletionStep before.application after.application) :
    AcceptedPacket deadlines message after := by
  obtain ⟨seen, state, onLedger, handled, earlier⟩ := applied
  exact ⟨receipts seen, state, onLedger, handled, earlier.trans path⟩

private theorem graphPath {before after : State graph}
    (path : Relation.ReflTransGen CompletionStep before after) :
    Relation.ReflTransGen Config.Step before.config after.config := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    rcases step with ⟨same, _⟩ | ⟨event, ready, action, moved, _⟩
    · exact same ▸ ih
    · exact ih.tail ⟨event, ready, action, moved⟩

theorem CompletionStep.accepted_of_path {before after : State graph}
    (path : Relation.ReflTransGen CompletionStep before after) {field : graph.Field}
    {candidate : Handle graph} (installed : before.accepted field = some candidate) :
    after.accepted field = some candidate := by
  induction path with
  | refl => exact installed
  | @tail middle last _ step ih =>
    rcases step with ⟨_, same, _⟩ | ⟨_, _, _, _, _, changes⟩
    · exact same ▸ ih
    · by_contra wrong
      cases (changes field (fun eq => wrong (eq.trans ih))).1.symm.trans ih

/-- A commitment installs its named handle at the binding. Every later
completion step retains that association. -/
theorem AcceptedPacket.binding_handle {message : Message Player (app).Payload}
    {execution : (app).Execution} (applied : AcceptedPacket deadlines message execution)
    (event : graph.EventId) (candidate : Handle graph)
    (call : message.payload.packet = .commitment event candidate) :
    execution.application.accepted (.inr event) = some candidate := by
  obtain ⟨_, state, onLedger, handled, later⟩ := applied
  rw [call] at handled
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, installed⟩ :=
    (handle_commitment_iff deadlines state onLedger message.id event candidate).mp handled
  apply CompletionStep.accepted_of_path later
  rw [installed]
  exact Function.update_self ..

/-- For a publication whose checks allow every successful binding, an accepted
opening reads back exactly the typed value in its packet at every later state. -/
theorem AcceptedPacket.opening_output {message : Message Player (app).Payload}
    {execution : (app).Execution} (applied : AcceptedPacket deadlines message execution)
    (event : graph.EventId) (candidate : Handle graph) (owner : Player) (payload : L.Ty)
    (value : L.Val payload)
    (call : message.payload.packet = .opening event candidate ⟨payload, value⟩)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (layout : graph.outputLayout event = .publication payload)
    (code : cast (congrArg (EventCode graph.layout) layout) (graph.nodes event) =
      .resolve owner payload binding checks)
    (allows : ∀ store, binding.get? store = some (.success value) →
      EventCode.resolveOutput? binding checks true store = some (.success value)) :
    execution.application.config.outputs event =
      some (cast (congrArg EventField.Value layout.symm) (.success value)) := by
  obtain ⟨_, state, onLedger, handled, later⟩ := applied
  rw [call] at handled
  obtain ⟨_, ready, _, _, _, _, _, _, _, raw, _, node, _, _, _, typed, _, stored, result, eq⟩ :=
    (handle_opening_iff deadlines state onLedger message.id event candidate ⟨payload, value⟩).mp
      handled
  rw [nodeView_eq_resolve layout code] at node
  cases node
  cases typed
  rw [allows _ stored] at result
  cases Option.some.inj result
  apply Config.Step.path_store_of_some (graphPath later) (.inr event)
  rw [eq]
  exact Config.complete_output_same ..

/-- At a resolution, the accepted packet identifies both the associated handle
and the immutable value it opened, regardless of the attached certificate. -/
theorem AcceptedPacket.opening_of_resolve {message : Message Player (app).Payload}
    {execution : (app).Execution} (applied : AcceptedPacket deadlines message execution)
    (event : graph.EventId) (named : message.payload.packet.event? graph = some event)
    (owner : Player) (payload : L.Ty) (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (layout : graph.outputLayout event = .publication payload)
    (code : cast (congrArg (EventCode graph.layout) layout) (graph.nodes event) =
      .resolve owner payload binding checks) :
    ∃ candidate value, message.payload.packet = .opening event candidate ⟨payload, value⟩ ∧
      execution.application.accepted binding.field = some candidate ∧
      binding.get? execution.application.config.store = some (.success value) := by
  obtain ⟨_, state, onLedger, handled, later⟩ := applied
  cases packet : message.payload.packet with
  | malformed bits => simp [packet, Packet.event?] at named
  | commitment actual candidate =>
    rw [packet] at handled named
    cases Option.some.inj named
    obtain ⟨_, _, _, _, _, kind, _⟩ := (handle_commitment_iff deadlines ..).mp handled
    cases layout.symm.trans kind
  | opening actual candidate raw =>
    rw [packet] at handled named
    cases Option.some.inj named
    obtain ⟨_, _, _, _, _, _, _, _, _, value, _, node, _, _, installed, typed, _, stored, _⟩ :=
      (handle_opening_iff deadlines ..).mp handled
    rw [nodeView_eq_resolve layout code] at node
    cases node
    refine ⟨candidate, value, typed ▸ rfl, ?_, ?_⟩
    · apply CompletionStep.accepted_of_path later
      rw [(handle_resolution_tables deadlines state onLedger _ (by intros; simp) handled).1]
      exact installed
    · have steps := graphPath
        (later.head (completionStep_handle deadlines state onLedger _ handled))
      exact binding.get?_preserved _ _ (Config.Step.path_store_of_some steps) _ stored

end Vegas.Ledger
