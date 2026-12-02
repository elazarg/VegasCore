module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.PeriodicCallbackRecall
public import Vegas.Pending.ExecutionFacts
public import Vegas.EventGraph.SolitaryEvent
public import Interaction.ReactivePendingResult

@[expose] public section

/-! # Exact handling of an owner's pending call during periodic processing -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {leaks : MessageNetwork.ObservationRule Player
    (WitnessedPacket graph)}

/-- If all ready calls belong to one player, packets from any other authenticated
sender are inert. This also covers malformed packets and packets without a token. -/
theorem reactiveHandle_none_of_foreign_sender (timeouts : EventTimeouts graph)
    (state : State graph) (owner : Player)
    (owned : ∀ event, state.config.cut.Ready event →
      graph.actor? event = some owner)
    (message : Message Player (WitnessedPacket graph)) (foreign : message.sender ≠ owner) :
    (reactiveApplication timeouts leaks).handle state message = none := by
  cases result : (reactiveApplication timeouts leaks).handle state message with
  | none => rfl
  | some next =>
    obtain ⟨native, raw, _⟩ := reactiveHandle_call result
    obtain ⟨event, named, ready, _, _⟩ := handle_config_mem_step timeouts _ native _ raw
    have actor := handle_sender_actor timeouts _ native _ raw event named
    exact (foreign (Option.some.inj (actor.symm.trans (owned event ready)))).elim

namespace PeriodicService

variable {roster : Bool ≃ Player}
local notation "app" => reactiveApplication (timeouts graph) leaks

/-- At the slot processing an owner's packet, the application and the receipt
record the handler result at the beginning of the segment. Arbitrary packets
from other senders may precede it. -/
theorem processing_owner_result (players : Player → (app).Policy) (cycle slot : Nat)
    (execution : (app).Execution) (owner : Player)
    (owned : ∀ event, execution.application.config.cut.Ready event →
      graph.actor? event = some owner)
    (ahead : List (Message Player (WitnessedPacket graph)))
    (message : Message Player (WitnessedPacket graph))
    (rest : List (Message Player (WitnessedPacket graph)))
    (queue : execution.network.pending = ahead ++ message :: rest)
    (foreign : ∀ other ∈ ahead, other.sender ≠ owner)
    (room : slot + (ahead.length + 1) ≤ packetBudget)
    (cursor : execution.environmentRecall.length = cycle * width + slot)
    (after : (app).Execution)
    (reached : after ∈ ((app).runRounds (scheduler graph roster leaks) players
      (ahead.length + 1) execution).support) :
    let result := (app).handle execution.application message
    after.application = result.getD execution.application ∧
      (message.id, result.isSome) ∈ after.receipts := by
  rw [processing_segment_distribution players cycle slot _ execution room cursor,
    PMF.mem_support_pure_iff] at reached
  subst after
  exact (app).processPendingBatch_result execution ahead message rest queue fun other present =>
    reactiveHandle_none_of_foreign_sender _ _ owner owned _ (foreign other present)

/-- At the beginning of a processing block, a pending acceptable call for an
unfinished solitary event succeeds if this block falls before its deadline.
The conclusion identifies the native update and its positive receipt, including
when the owner previously sent unsuccessful calls for the same event. -/
theorem processing_accepts_recorded_call {inputLaw : PMF graph.Inputs} (remaining cycle : Nat)
    (before : (app).Execution)
    (trace : ((app).protocol (initial graph leaks inputLaw) horizon
      (scheduler graph roster leaks)).Trace (some ⟨remaining, none, before⟩))
    (cursor : before.environmentRecall.length = cycle * width)
    (event : graph.EventId) (solitary : graph.Solitary event)
    (owner : Player) (actor : graph.actor? event = some owner)
    (ahead rest : List (Message Player (app).Payload)) (message : Message Player (app).Payload)
    (queue : before.network.pending = ahead ++ message :: rest)
    (sender : message.sender = owner)
    (entry : (app).PlayerEntry) (recorded : entry ∈ before.logs owner)
    (acceptable : freshServiceAcceptable (timeouts graph)
      entry.beforeView.application.publicView message)
    (named : message.payload.call.event? graph = some event)
    (unfinished : event ∉ before.application.config.cut.completed)
    (entered : Nat) (activation : entry.beforeView.application.publicView.activatedAt event =
      some entered) (timely : cycle - entered < (timeouts graph).duration event)
    (players : Player → (app).Policy) (after : (app).Execution)
    (reached : after ∈ ((app).runRounds (scheduler graph roster leaks) players
      (ahead.length + 1) before).support) :
    ∃ native, handle (timeouts graph) before.application ⟨message.id, message.payload.call⟩ =
      some native ∧ after.application = native.drain ∧ (message.id, true) ∈ after.receipts := by
  have facts := legalFacts (timeouts graph) leaks inputLaw horizon _ _ trace
  obtain ⟨_, sameEvent, ready⟩ := freshServiceAcceptable_ready _ _ _ acceptable
  cases Option.some.inj (sameEvent.symm.trans named)
  obtain ⟨_, order, together, kept, changed⟩ :=
    facts.eventStable owner entry recorded event ready unfinished
  have now := ready_of_eventReady_extends order ready unfinished
  have clock := clock_history _ trace
  change before.application.clock = before.environmentRecall.length / width at clock
  rw [cursor, Nat.mul_div_cancel _ (by decide : 0 < width)] at clock
  have within : before.application.WithinDeadline (timeouts graph) event := by
    unfold State.WithinDeadline
    rw [kept owner actor entered activation, clock]
    exact timely
  have pending : message ∈ before.network.pending := by simp [queue]
  obtain ⟨native, handled⟩ := freshServiceAcceptable_accepted_of_extends _ _ _ _ acceptable
    event solitary.ownerSolitary named order together changed unfinished within
    (facts.evidence.pending message pending) facts.quiescent facts.binding
  have result : (app).handle before.application message = some native.drain := by
    rw [reactiveApplication_handle_of_tokenValid _ _ _ _ (freshServiceAcceptable.tokenValid _
      acceptable), handled, Option.map_some]
  have distinct := (app).pending_senders_nodup _ _ _
    (fun c path who active => pending_sender_ne_at_callback c path who active) trace
  change (before.network.pending.map Message.sender).Nodup at distinct
  rw [queue, List.map_append] at distinct
  have foreign (other) (prior : other ∈ ahead) : other.sender ≠ owner := by
    intro same
    apply (List.disjoint_of_nodup_append distinct) (List.mem_map_of_mem prior)
    rw [same, ← sender]
    exact List.mem_map_of_mem List.mem_cons_self
  have capacity := pending_le_budget _ trace
  change before.network.pending.length ≤ packetBudget at capacity
  rw [queue, List.length_append, List.length_cons] at capacity
  have step := processing_owner_result players cycle 0 before owner
    (fun other h => solitary _ h now ▸ actor) ahead message rest queue foreign
    (by omega) (by simpa using cursor) after reached
  rw [result] at step
  exact ⟨native, handled, step⟩

end PeriodicService
end Vegas.EventGraphRuntime
