module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Scheduler.Replay
public import Vegas.EventGraph.Relaxation.RevealScheduling

@[expose] public section

/-! # Policies that ignore the observation at their own publications

Replacing one player's policy by such a policy keeps a profile oblivious at publications.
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
