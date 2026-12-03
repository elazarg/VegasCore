module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.RevealRelaxedScheduling
public import Vegas.EventGraph.DecisionTwin
public import Vegas.EventGraph.PolicyPatch

@[expose] public section

/-! # Distribution of erased keys under last-served scheduling

The erased key of a configuration is the order-free key of its erasure: the
cut, the store and the completion record of each event, with the decisions of
defaulted players wiped. It is read from the order-free key, and completing an
event maps configurations with one erased key to configurations with one erased
key.

The last-served law of erased keys is the law of the final erased key when one
player is served last. It is the image of the last-served key law, so it is
read from the erased key of the starting configuration for every ready
independent profile away from that player. When the event the scheduler serves
first is the only event two profiles disagree at, the run of the first profile
takes that event's step and then follows the second.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- The order-free key of a configuration with the decisions of its defaulted
players erased. -/
def erasedKey (config : graph.Config) := runKey config.erase

/-- Completing one event maps configurations with one key to configurations
with one key. -/
theorem runKey_complete_congr {left right : graph.Config} (same : runKey left = runKey right)
    (event : graph.EventId) (leftReady : left.cut.Ready event)
    (rightReady : right.cut.Ready event) (action : graph.Action event)
    (value : (graph.outputLayout event).Value) :
    runKey (left.complete event leftReady action value) =
      runKey (right.complete event rightReady action value) := by
  have cut : left.cut = right.cut := congrArg Prod.fst same
  have store : left.store = right.store := congrArg (fun key => key.2.1) same
  have records : completionOf left = completionOf right := congrArg (fun key => key.2.2) same
  have defaulted := defaulted_eq_of_completionOf_eq records
  have decision : left.actualDecision event action = right.actualDecision event action := by
    simp only [Config.actualDecision, defaulted]
  simp only [runKey, storeRecall]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext member
    simp only [Config.complete_cut, EventOrder.Cut.mem_complete, cut]
  · simp only [store_complete, store]
  · simp only [completionOf_complete, records, decision]

/-- The erased key is read from the key. -/
theorem erasedKey_congr {left right : graph.Config} (same : runKey left = runKey right) :
    erasedKey left = erasedKey right := by
  have records : completionOf left = completionOf right := congrArg (fun key => key.2.2) same
  have defaulted := defaulted_eq_of_completionOf_eq records
  have store : left.store = right.store := congrArg (fun key => key.2.1) same
  have cut : left.cut = right.cut := congrArg Prod.fst same
  simp only [erasedKey, runKey, storeRecall]
  refine Prod.ext cut (Prod.ext store ?_)
  funext event
  change completionOf left.erase event = completionOf right.erase event
  rw [completionOf_erase, completionOf_erase, records, defaulted]

end Vegas.EventGraph
