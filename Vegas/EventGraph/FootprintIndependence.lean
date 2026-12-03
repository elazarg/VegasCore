module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.RevealRelaxedScheduling

@[expose] public section

/-! # Ready independence from read footprints

A profile is footprint oblivious at publications when its kernel at a
publication depends on the observation only through the observed store on the
publication's read footprint. That footprint has completed whenever the
publication is ready, so completing a concurrently ready event leaves it
unchanged. On a graph whose only concurrency is between independent reveals,
the normalization of such a profile is therefore ready independent, and away
from one player when only the other players are footprint oblivious.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

variable (graph) in
/-- The kernels of the selected owners at publications read only the observed
store on the publication's read footprint. -/
def FootprintOblivious (profile : graph.BehavioralProfile) (owners : Player → Prop) : Prop :=
  ∀ owner, owners owner → ∀ event (actor : graph.actor? event = some owner),
    (graph.outputLayout event).IsPublication →
      ∀ (left right : graph.PlayerObservation owner) leftActive rightActive,
        Store.AgreeOn left.store right.store (graph.nodes event).readFields →
          profile owner event actor left leftActive = profile owner event actor right rightActive

omit [DecidableEq Player] in
/-- A concurrently ready event is not read by a ready event. -/
theorem not_mem_readFields_of_ready {config : graph.Config} {event other : graph.EventId}
    (eventReady : config.cut.Ready event) (otherReady : config.cut.Ready other) :
    (.inr other : graph.Field) ∉ (graph.nodes event).readFields := fun read =>
  otherReady.1 (eventReady.2 (graph.reads_available event (.inr other) read))

/-- Completing a concurrently ready event leaves every player's observed store
unchanged on a ready event's read footprint. -/
theorem playerStore_complete_agreeOn (who : Player) (config : graph.Config)
    {event other : graph.EventId} (eventReady : config.cut.Ready event)
    (otherReady : config.cut.Ready other) (action : graph.Action other)
    (value : (graph.outputLayout other).Value) :
    Store.AgreeOn (graph.playerStore who (config.complete other otherReady action value).store)
      (graph.playerStore who config.store) (graph.nodes event).readFields := by
  intro field read
  have different : field ≠ .inr other := by
    rintro rfl
    exact not_mem_readFields_of_ready eventReady otherReady read
  simp only [playerStore, store_complete, Function.update_of_ne different]

end Vegas.EventGraph
