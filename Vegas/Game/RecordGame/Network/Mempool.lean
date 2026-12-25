module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Network.Basic

@[expose] public section

/-! # A network on which everyone sees pending messages

At each chance a pending message is included with a fixed probability. A message that was sent at
the first chance is included at the last chance at the latest. While a message is pending,
everyone sees what it will publish (`Vegas.RecordGame.Network.mempool`).
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability

namespace RecordGame.Network

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ}

open Classical in
/-- Everyone sees the public result of a pending message. The result of a message has to be
certain. -/
@[reducible] def mempool (D : G.Deadlines payoff)
    (certain : ∀ {node record action child child'}, node ∈ D.timed → D.Sends node record action →
      child ∈ (G.move node record action).support →
        child' ∈ (G.move node record action).support → child.1 = child'.1)
    (patience : ℕ) (q : ℝ) (nonneg : 0 ≤ q) (proper : q ≤ 1) : Network D where
  Trace := G.Node
  patience := patience
  chance _ _ sent now := if sent = 0 ∧ now = patience then 1 else q
  chance_nonneg _ _ _ _ := by split_ifs <;> [exact zero_le_one; exact nonneg]
  chance_le_one _ _ _ _ := by split_ifs <;> [exact le_rfl; exact proper]
  prompt _ _ := ⟨patience, le_rfl, ite_eq_left ⟨rfl, rfl⟩⟩
  trace node record action :=
    if node ∈ D.timed then some (G.move node record action).support_nonempty.some.1 else none
  reveals {node} _ _ _ _ _ _ _ sends sends' reached reached' same := by
    by_cases timed : node ∈ D.timed
    · rw [ite_eq_left timed, ite_eq_left timed]
      exact congrArg some ((certain timed sends (Set.Nonempty.some_mem _) reached).trans
        (same.trans (certain timed sends' reached' (Set.Nonempty.some_mem _))))
    · rw [ite_eq_right timed, ite_eq_right timed]

end RecordGame.Network

end Vegas
