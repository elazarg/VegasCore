module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.SchedulerErasure
public import Vegas.EventGraph.DependencyRelaxation

@[expose] public section

/-! # Profiles whose publication kernels ignore the observation

A profile that always opens is an example. On a graph whose only concurrency is between
independent reveals, such a profile has the same law under every public scheduler.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

variable (graph) in
/-- At every publication the profile's kernel ignores the observation. -/
def ObliviousAtPublications (profile : graph.BehavioralProfile) : Prop :=
  ∀ who event (actor : graph.actor? event = some who),
    (graph.outputLayout event).IsPublication →
      ∀ (left right : graph.PlayerObservation who) leftActive rightActive,
        profile who event actor left leftActive = profile who event actor right rightActive

end Vegas.EventGraph
