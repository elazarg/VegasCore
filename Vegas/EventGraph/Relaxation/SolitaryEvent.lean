module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Relaxation.RevealScheduling
public import Vegas.EventGraph.Relaxation.Reveal

@[expose] public section

/-! # Solitary and leading events

An event is solitary when no other event is ready together with it, and leading
when every unfinished event comes no earlier than it in program order whenever it
is ready. Every event of a sequential graph is both. On a graph where only
independent reveals are concurrent, every event that is not a publication is
solitary, and leading when the graph is obtained by relaxing reveals in a total order.
-/

noncomputable section

namespace Vegas.EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

variable (graph) in
/-- No other event is ready together with `event`. -/
def Solitary (event : graph.EventId) : Prop :=
  ∀ (cut : graph.order.Cut) {other : graph.EventId}, cut.Ready other → cut.Ready event →
    other = event

omit [DecidableEq Player] in
/-- A globally solitary event is also solitary among its owner's events. -/
theorem Solitary.ownerSolitary {event : graph.EventId} (solitary : graph.Solitary event) :
    graph.OwnerSolitary event := by
  intro cut _ _ ready otherReady _ _
  exact solitary cut otherReady ready

variable (graph) in
/-- Whenever `event` is ready, every unfinished event comes no earlier in source
order. -/
def Leading (event : graph.EventId) : Prop :=
  ∀ (cut : graph.order.Cut) {other : graph.EventId}, cut.Ready event →
    other ∉ cut.completed → event.val ≤ other.val

omit [DecidableEq Player] in
/-- Every event of a sequential graph is solitary. -/
theorem sequentialize_solitary (graph : Vegas.EventGraph Player L) (event : graph.EventId) :
    graph.sequentialize.Solitary event :=
  fun cut _ otherReady ready => graph.sequentialize_ready_unique cut otherReady ready

/-- A random draw is solitary. -/
theorem RevealRelaxedOrdered.solitary (relaxed : graph.RevealRelaxedOrdered)
    {event : graph.EventId} (isPublic : (graph.outputLayout event).IsPublic)
    (plain : ¬ (graph.outputLayout event).IsPublication) : graph.Solitary event :=
  fun cut _ otherReady ready =>
    relaxed.ready_alone_of_not_publication cut isPublic plain ready otherReady

/-- A random draw is leading. -/
theorem RevealRelaxedOrdered.leading (relaxed : graph.RevealRelaxedOrdered)
    {event : graph.EventId} (isPublic : (graph.outputLayout event).IsPublic)
    (plain : ¬ (graph.outputLayout event).IsPublication) : graph.Leading event :=
  fun _ _ ready unfinished => Nat.le_of_not_gt fun earlier => unfinished (ready.2
    (relaxed.keeps (barrierOrder_public_event graph.outputLayout earlier isPublic) (.inr plain)))

end Vegas.EventGraph
