module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.SchedulerReplay
public import Vegas.EventGraph.RevealRelaxedScheduling

@[expose] public section

/-! # Deviations against concurrent-reveal-oblivious profiles

On a graph whose only concurrency is between independent reveals, fix a profile
whose kernels ignore the observation at publications and normalize it. Let one
player deviate to any policy that also ignores the observation at its own
publications. That policy may still read the completion order, which a
randomized public scheduler reveals gradually. Its law under every public
scheduler is a mixture of canonical laws of normalized deviations: the scheduler
is a mixture of deterministic schedulers, under each of which the completion
order is recomputable from public data.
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
