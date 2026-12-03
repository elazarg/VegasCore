module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.LastErasedDistribution
public import Vegas.EventGraph.NormalizedRestriction
public import Vegas.EventGraph.SequentialDistribution

@[expose] public section

/-! # Normalized observations from the order-free key

A player's normalized observation is determined by the cut, store and
completion records (`Vegas.EventGraph.keyView_runKey)). Forgetting the
additional source-order prerequisites of a sequentialized graph preserves
that observation (`Vegas.EventGraph.keyView_fromSequentialConfig`).
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

variable (graph) in
/-- The order-free key of a configuration: its cut, store and completion records. -/
abbrev RunKey :=
  graph.order.Cut × (Store graph.layout × (graph.EventId → Option graph.Completion))

/-- A player's normalized observation of any configuration with a given key. -/
def keyView (who : Player) (key : RunKey graph) : Option (graph.PlayerObservation who) :=
  open scoped Classical in
  if found : ∃ config : graph.Config, runKey config = key then
    some (graph.normalizeObservation who (graph.playerObserve who found.choose))
  else none

theorem keyView_runKey (who : Player) (config : graph.Config) :
    keyView who (runKey config) =
      some (graph.normalizeObservation who (graph.playerObserve who config)) := by
  have found : ∃ other : graph.Config, runKey other = runKey config := ⟨config, rfl⟩
  unfold keyView
  rw [dite_eq_left found]
  exact congrArg some (normalizeObservation_playerObserve_congr who
    (congrArg Prod.snd found.choose_spec))

/-- Forgetting only the additional source-order prerequisites preserves the
normalized semantic view of a source information prefix. -/
theorem keyView_fromSequentialConfig (graph : Vegas.EventGraph Player L) (who : Player)
    (config : graph.sequentialize.Config) :
    keyView who (runKey (graph.fromSequentialConfig config)) = keyView who (runKey config) := by
  rw [keyView_runKey, keyView_runKey]
  congr 1
  apply EventPlayerObservation.ext
  · rfl
  · funext field
    cases field <;> rfl
  · rfl
  · rfl

end Vegas.EventGraph
