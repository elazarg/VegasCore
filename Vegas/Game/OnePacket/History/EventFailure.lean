module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.ExclusionPayoff
public import Vegas.Pending.ReactiveAcceptedOutput
public import Vegas.Pending.ReactiveOnePacketMenu

@[expose] public section

/-! # Event-level failure read through the typed readout

A field value of a binding or publication kind is a failure when it records a
failed result (`Vegas.EventGraph.EventField.IsFailure`). An event failed in a
graph store when its output field holds a failure
(`Vegas.StoreEventFailed`), and in a terminal source state when a cell of the
terminal context read from the event's output holds a failure
(`Vegas.EventCellFailed`). Reading a failure through any reference to the
event's output field is a failure of the event in the store
(`Vegas.storeEventFailed_of_ref`).

The event-level failed readouts of a player are those recording a failure of
the event together with a failed reveal of that player
(`Vegas.EventFailedReadout`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open EventGraphRuntime Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The event's output field holds a failure in the store. -/
def StoreEventFailed {graph : EventGraph Player L} (store : EventGraph.Store graph.layout)
    (event : graph.EventId) : Prop :=
  ∃ value, store (.inr event) = some value ∧ (graph.layout (.inr event)).IsFailure value

omit [DecidableEq Player] in
/-- Reading a failure through any reference to the event's output field is a
failure of the event in the store. -/
theorem storeEventFailed_of_ref {graph : EventGraph Player L}
    (store : EventGraph.Store graph.layout) (event : graph.EventId)
    {kind : EventGraph.EventField Player L} (ref : EventGraph.FieldRef graph.layout kind)
    (field : ref.field = .inr event) {value : kind.Value} (read : ref.get? store = some value)
    (failed : kind.IsFailure value) : StoreEventFailed store event := by
  rcases ref with ⟨refField, layoutEq⟩
  change refField = .inr event at field
  subst field
  subst layoutEq
  exact ⟨value, read, failed⟩

omit [DecidableEq Player] in
/-- A failure stored in an event's output is a failure read through any
reference to that output. -/
theorem storeEventFailed_get? {graph : EventGraph Player L}
    {store : EventGraph.Store graph.layout} {event : graph.EventId}
    (failed : StoreEventFailed store event) {kind : EventGraph.EventField Player L}
    (ref : EventGraph.FieldRef graph.layout kind) (field : ref.field = .inr event) :
    ∃ value, ref.get? store = some value ∧ kind.IsFailure value := by
  rcases ref with ⟨refField, layoutEq⟩
  change refField = .inr event at field
  subst field
  subst layoutEq
  exact failed

omit [DecidableEq Player] in
/-- A successful output is not a failure of the event in the store. -/
theorem not_storeEventFailed_of_outputSucceeded {graph : EventGraph Player L}
    {store : EventGraph.Store graph.layout} {event : graph.EventId}
    (succeeded : OutputSucceeded store event) : ¬ StoreEventFailed store event := by
  rintro ⟨value, stored, failed⟩
  obtain ⟨other, otherStored, notFailed⟩ := succeeded
  rw [stored] at otherStored
  cases Option.some.inj otherStored
  exact notFailed failed

variable (setup : Setup (Player := Player) (L := L))

variable (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

variable (timeouts : EventTimeouts setup.informationGraph) [Fintype Player]
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

end Vegas
