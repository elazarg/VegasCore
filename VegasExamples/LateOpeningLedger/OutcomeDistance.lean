module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Equilibrium.ImplementationDistance
public import VegasExamples.LateOpeningLedger.Separation

@[expose] public section

/-! # Positive distance from the abstract late-opening terminal configuration -/

noncomputable section

namespace Vegas.Examples.LateOpeningLedger

open GameTheory.Math.Probability LateOpeningSource

/-- For each fixed forfeit, one reward and builder work against all strictly
funded deposits. After deposits are fixed, the nearest ledger equilibrium
law exists and its distance from the abstract typed law is strictly positive. -/
theorem no_uniform_forfeit_positive_distance (forfeit : ℝ) (nonnegative : 0 ≤ forfeit) :
    ∃ (reward : ℝ) (q : Chance), (reward = 2 ∨ reward = 1 / 2) ∧ 0 < q.1 ∧ q.1 < 1 ∧
      ∀ deposit : Player → ℝ, reward + 2 * forfeit < deposit alice → 1 + forfeit < deposit bob →
      let game := menu.clientProblem initial horizon (builder q) (payoff reward forfeit deposit)
        (sourceConfig? setup deadlines leaks)
      let abstract := prior.map fun d => some (finalConfig d.1 d.2 true safe true)
      ∃ a, game.equilibrium a ∧ 0 < statisticalDistance (game.observe a) abstract ∧
        ∀ b, game.equilibrium b →
          statisticalDistance (game.observe a) abstract ≤
            statisticalDistance (game.observe b) abstract := by
  obtain ⟨reward, q, prizes, offers, drops, defeats⟩ :=
    no_uniform_ledger_forfeit forfeit nonnegative
  refine ⟨reward, q, prizes, offers, drops, ?_⟩
  intro deposit fund strict game abstract
  have compact := menu.clientProblem_compactLaws initial horizon (builder q)
    (payoff reward forfeit deposit) (sourceConfig? setup deadlines leaks)
  obtain ⟨candidate, eq⟩ := equilibrium_exists q reward forfeit deposit
  obtain ⟨a, -, optimal, best⟩ := compact.exists_nearest ⟨candidate, trivial, eq⟩ abstract
  refine ⟨a, optimal, lt_of_le_of_ne (statisticalDistance_nonneg ..) ?_, ?_⟩
  · intro zero
    exact defeats deposit fund strict a optimal ((statisticalDistance_eq_zero_iff ..).mp zero.symm)
  · intro b equilibrium
    exact (best _).mp
      ⟨b, trivial, PMF.withinTV_iff_statisticalDistance_le.mpr le_rfl, equilibrium⟩

end Vegas.Examples.LateOpeningLedger
