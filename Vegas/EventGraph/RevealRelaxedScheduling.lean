module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.SchedulerErasure
public import Vegas.EventGraph.DependencyRelaxation

@[expose] public section

/-! # Scheduling graphs whose only concurrency is between reveals

Relaxing the reveal dependencies of a totally ordered graph makes only
independent reveals concurrent: two simultaneously ready events are always
independent reveals of different owners. A foreign reveal can complete before a
reveal's own kernel acts. For a profile whose kernels ignore observations at
publications, for example one that always opens, normalization gives ready independence. Its
law of the final store and completion records is the same under every public
scheduler.

Bindings stay ordered in this specialization.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

variable (graph) in
/-- Two simultaneously ready events are always independent reveals. -/
def RevealsOnlyConcurrent : Prop :=
  ∀ (cut : graph.order.Cut) {left right : graph.EventId}, cut.Ready left → cut.Ready right →
    left ≠ right → graph.IndependentReveals left right ∨ graph.IndependentReveals right left

variable (graph) in
/-- At every publication the profile's kernel ignores the observation. -/
def ObliviousAtPublications (profile : graph.BehavioralProfile) : Prop :=
  ∀ who event (actor : graph.actor? event = some who),
    (graph.outputLayout event).IsPublication →
      ∀ (left right : graph.PlayerObservation who) leftActive rightActive,
        profile who event actor left leftActive = profile who event actor right rightActive

end Vegas.EventGraph
