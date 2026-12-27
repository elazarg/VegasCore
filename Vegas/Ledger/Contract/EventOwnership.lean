module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Basic

@[expose] public section

/-! # Ledger accepted events belong to their authenticated sender -/

namespace Vegas.Ledger

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- The ledger handler accepts only the source event owned by the packet sender.
This holds for arbitrary raw packets, without any prescribed-policy premise. -/
theorem handle_event_actor (deadlines : EventDeadlines graph) (state after : State graph)
    (message : Message Player (Packet graph))
    (accepted : handle deadlines state message = some after) :
    ∃ event, message.payload.event? graph = some event ∧
      graph.actor? event = some message.sender := by
  cases packet : message.payload with
  | malformed raw => simp [handle, packet] at accepted
  | commitment event candidate =>
    refine ⟨event, rfl, ?_⟩
    by_cases ready : state.config.cut.Ready event
    · by_cases meets : state.WithinDeadline deadlines event
      · cases node : nodeView graph event with
        | sample payload law outputEq codeEq =>
          simp [handle, packet, ready, meets, node] at accepted
        | resolve owner payload binding checks outputEq codeEq =>
          simp [handle, packet, ready, meets, node] at accepted
        | bind owner payload outputEq codeEq =>
          have sender : message.sender = owner := by
            by_contra different
            simp [handle, packet, ready, meets, node, different] at accepted
          rw [sender]
          change (graph.nodes event).actor = some owner
          rw [← EventCode.actor_cast outputEq (graph.nodes event), codeEq]
          rfl
      · simp [handle, packet, ready, meets] at accepted
    · simp [handle, packet, ready] at accepted
  | opening event candidate raw =>
    refine ⟨event, rfl, ?_⟩
    by_cases ready : state.config.cut.Ready event
    · by_cases meets : state.WithinDeadline deadlines event
      · cases node : nodeView graph event with
        | sample payload law outputEq codeEq =>
          simp [handle, packet, ready, meets, node] at accepted
        | bind owner payload outputEq codeEq =>
          simp [handle, packet, ready, meets, node] at accepted
        | resolve owner payload binding checks outputEq codeEq =>
          have sender : message.sender = owner := by
            by_contra different
            simp [handle, packet, ready, meets, node, different] at accepted
          rw [sender]
          change (graph.nodes event).actor = some owner
          rw [← EventCode.actor_cast outputEq (graph.nodes event), codeEq]
          rfl
      · simp [handle, packet, ready, meets] at accepted
    · simp [handle, packet, ready] at accepted

/-- While every ready event belongs to `who` or to chance, a packet authored by
any other player is rejected. -/
theorem handle_foreign_sender_none {deadlines : EventDeadlines graph} {who : Player}
    (state : Ledger.State graph)
    (viewer : ∀ event, state.config.cut.Ready event →
      graph.actor? event = none ∨
        graph.actor? event = some who)
    (message : Message Player (Packet graph)) (other : message.sender ≠ who) :
    handle deadlines state message = none := by
  cases accepted : handle deadlines state message with
  | none => rfl
  | some next =>
      exfalso
      obtain ⟨named, namedEq, namedReady, _, _⟩ :=
        handle_config_mem_step deadlines _ _ _ accepted
      have sender := handle_sender_actor deadlines _ _ _ accepted named
        namedEq
      rcases viewer named namedReady with none | owned
      · rw [none] at sender
        cases sender
      · exact other (Option.some.inj (sender.symm.trans owned))

end Vegas.Ledger
