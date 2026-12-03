module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.SchedulerReplay
public import Vegas.EventGraph.RevealRelaxedScheduling

@[expose] public section

/-! # Unilateral updates at publications

A profile whose policies ignore the observation at publications retains that property
when one player switches to another policy with the same property.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

variable (graph) in
/-- At every publication of its owner the policy ignores the observation. -/
def PolicyObliviousAtPublications (who : Player) (policy : graph.BehavioralPolicy who) : Prop :=
  ∀ event (actor : graph.actor? event = some who),
    (graph.outputLayout event).IsPublication →
      ∀ (left right : graph.PlayerObservation who) leftActive rightActive,
        policy event actor left leftActive = policy event actor right rightActive

theorem ObliviousAtPublications.update {profile : graph.BehavioralProfile}
    (oblivious : graph.ObliviousAtPublications profile) {who : Player}
    {policy : graph.BehavioralPolicy who}
    (policyOblivious : graph.PolicyObliviousAtPublications who policy) :
    graph.ObliviousAtPublications
      (Profile.update (sig := graph.gameSignature) profile who policy) := by
  intro owner event actor publication left right leftActive rightActive
  by_cases same : owner = who
  · subst owner
    simp only [Profile.update_same]
    exact policyOblivious event actor publication left right leftActive rightActive
  · simp only [Profile.update_of_ne _ _ same]
    exact oblivious owner event actor publication left right leftActive rightActive

end Vegas.EventGraph
