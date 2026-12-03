module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Order
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-! # Topological event orders and adjacent swaps

The event-order skeleton is independent of node code, values and player policies.
A topological order lists every event once and places every direct predecessor
before its event. Adjacent events can exchange positions when neither is a
direct predecessor of the other.
-/

namespace Vegas.EventOrder

/-- A complete enumeration respecting every direct dependency. -/
structure Topological (order : EventOrder) (events : List (Fin order.eventCount)) : Prop where
  permutation : events.Perm (List.finRange order.eventCount)
  predecessor_before : ∀ predecessor event, predecessor ∈ order.predecessors event →
    events.idxOf predecessor < events.idxOf event

namespace Topological

variable {order : EventOrder} {events : List (Fin order.eventCount)}

theorem nodup (topological : order.Topological events) : events.Nodup :=
  topological.permutation.nodup_iff.mpr (List.nodup_finRange _)

theorem mem (topological : order.Topological events) (event : Fin order.eventCount) :
    event ∈ events :=
  topological.permutation.mem_iff.mpr (List.mem_finRange event)

theorem length (topological : order.Topological events) : events.length = order.eventCount := by
  simpa using topological.permutation.length_eq

end Topological

variable {order : EventOrder}

end Vegas.EventOrder
