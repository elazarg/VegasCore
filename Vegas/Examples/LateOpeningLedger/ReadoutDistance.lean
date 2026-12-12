module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveImplementationDistance
public import Vegas.Examples.LateOpeningLedger.Separation

@[expose] public section

/-! # Positive distance from the intended late-opening readout -/

noncomputable section

namespace Vegas.Examples.LateOpeningLedger

open GameTheory.Math.Probability LateOpeningRuntimeSource

/-- For each fixed forfeit, one reward and builder work against all strictly
funded deposits. After deposits are fixed, the nearest physical equilibrium
law exists and its distance from the intended typed law is strictly positive. -/
theorem no_uniform_forfeit_positive_distance (forfeit : ℝ) (nonnegative : 0 ≤ forfeit) :
    ∃ (reward : ℝ) (q : Chance), (reward = 2 ∨ reward = 1 / 2) ∧ 0 < q.1 ∧ q.1 < 1 ∧
      ∀ deposit : Player → ℝ, reward + 2 * forfeit < deposit alice → 1 + forfeit < deposit bob →
      let game := menu.physicalProblem initial horizon (scheduler q) (payoff reward forfeit deposit)
        (sourceReadout setup deadlines leaks)
      let intended := prior.map fun d => some (finalConfig d.1 d.2 true safe true)
      ∃ a, game.equilibrium a ∧ 0 < statisticalDistance (game.law a) intended ∧
        ∀ b, game.equilibrium b →
          statisticalDistance (game.law a) intended ≤
            statisticalDistance (game.law b) intended := by
  obtain ⟨reward, q, prizes, offers, drops, defeats⟩ :=
    no_uniform_native_forfeit forfeit nonnegative
  refine ⟨reward, q, prizes, offers, drops, ?_⟩
  intro deposit fund strict game intended
  have compact := menu.physicalProblem_compactLaws initial horizon (scheduler q)
    (payoff reward forfeit deposit) (sourceReadout setup deadlines leaks)
  obtain ⟨candidate, eq⟩ := equilibrium_exists q reward forfeit deposit
  obtain ⟨a, -, optimal, best⟩ := compact.exists_nearest ⟨candidate, trivial, eq⟩ intended
  refine ⟨a, optimal, lt_of_le_of_ne (statisticalDistance_nonneg ..) ?_, ?_⟩
  · intro zero
    exact defeats deposit fund strict a optimal ((statisticalDistance_eq_zero_iff ..).mp zero.symm)
  · intro b equilibrium
    exact (best _).mp
      ⟨b, trivial, PMF.withinTV_iff_statisticalDistance_le.mpr le_rfl, equilibrium⟩

end Vegas.Examples.LateOpeningLedger
