module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.WithholdingCoupling
public import GameTheory.Math.Probability.ExpectationMap
public import GameTheory.Core.Approximate

@[expose] public section

/-! # Deviation bounds under every public scheduler of concurrent reveals

Fix a graph whose only concurrency is between independent reveals, and a
profile whose kernels ignore the observation at publications, normalized so
that it ignores completion order. Its law of final store and completion records
is the same under every public scheduler. Consider a payoff of one player that
reads that final state, is never below an excluded value, and equals it once
the player has defaulted, and suppose the player's honest kernel opens
decisively. Then a bound on the player's payoff from every normalized
deviation under canonical scheduling bounds its payoff from every deviation
under every public scheduler.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

theorem ObliviousAtPublications.policy {profile : graph.BehavioralProfile}
    (oblivious : graph.ObliviousAtPublications profile) (who : Player) :
    graph.PolicyObliviousAtPublications who (profile who) :=
  fun event actor publication left right leftActive rightActive =>
    oblivious who event actor publication left right leftActive rightActive

theorem PolicyObliviousAtPublications.honestAtPublications {who : Player}
    (policy : graph.BehavioralPolicy who) {honest : graph.BehavioralPolicy who}
    (oblivious : graph.PolicyObliviousAtPublications who honest) :
    graph.PolicyObliviousAtPublications who (graph.honestAtPublications who policy honest) := by
  intro event actor publication left right leftActive rightActive
  simp only [EventGraph.honestAtPublications, ite_eq_left publication]
  exact oblivious event actor publication left right leftActive rightActive

/-- The value of a payoff from the initial configuration is the expectation of a run. -/
theorem runValue_initial (profile : graph.BehavioralProfile) (scheduler : graph.PublicScheduler)
    (payoff : graph.Config → ℝ) (inputs : graph.Inputs) :
    runValue profile scheduler payoff (Config.initial inputs) =
      expect (graph.runPolicies scheduler profile inputs) payoff := by
  have initialRemaining : (Config.initial inputs : graph.Config).remaining =
      graph.order.eventCount := by
    simp [Config.remaining, Config.initial, EventOrder.Cut.empty]
  unfold runValue EventGraph.runPolicies EventGraph.run
  rw [initialRemaining]

omit [DecidableEq Player] in
/-- A payoff of configurations that depends only on the order-free key is a
function of that key. -/
theorem exists_value_of_factors (payoff : graph.Config → ℝ)
    (factors : ∀ left right : graph.Config, runKey left = runKey right →
      payoff left = payoff right) :
    ∃ value : graph.order.Cut × EventGraph.Store graph.layout ×
        (graph.EventId → Option graph.Completion) → ℝ, payoff = value ∘ runKey := by
  classical
  refine ⟨fun key => if found : ∃ config, runKey config = key then payoff found.choose else 0,
    funext fun config => ?_⟩
  have found : ∃ other, runKey other = runKey config := ⟨config, rfl⟩
  simp only [Function.comp_apply, dite_eq_left found]
  exact (factors _ _ found.choose_spec).symm

/-- The expected payoff of a play is that of its run. -/
theorem expect_gameForm_play (inputs : PMF graph.Inputs) (scheduler : graph.PublicScheduler)
    (profile : graph.BehavioralProfile) (payoff : graph.Config → ℝ) :
    expect ((graph.gameForm inputs scheduler).play profile) (fun outcome => payoff outcome.1) =
      expect (inputs.bind (graph.runPolicies scheduler profile)) payoff := by
  have mapped : ((graph.gameForm inputs scheduler).play profile).map Subtype.val =
      inputs.bind (graph.runPolicies scheduler profile) := by
    change (inputs.bind _).map Subtype.val = _
    rw [PMF.map_bind]
    simp only [EventGraph.terminalOutcomes_map_val]
  rw [← mapped, expect_map]
  rfl

end Vegas.EventGraph
