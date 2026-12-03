module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.Domination
public import GameTheory.Math.Probability.Mixture
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Atom domination through pushforwards and mixtures -/

noncomputable section

namespace GameTheory.Math.Probability

/-- A mixture contains each branch with at least its original weight. -/
theorem bind_branch_lower {α β : Type*} (timing : PMF α) (index : α)
    (branch : α → PMF β) (outcome : β) :
    (timing index).toReal * (branch index outcome).toReal ≤
      ((timing.bind branch) outcome).toReal := by
  rw [← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.bind_apply]
  exact le_tsum (f := fun other => timing other * (branch other) outcome) index

/-- A mixture retains its right component with its original weight. -/
theorem mix_retains_right {α : Type*} (weight : Set.Icc (0 : ℝ) 1)
    (extra retained : PMF α) (value : α) :
    (1 - weight.val) * (retained value).toReal ≤
      (mix weight.val weight.property.1 weight.property.2 extra retained value).toReal := by
  rw [mix_apply_toReal]
  exact le_add_of_nonneg_left (mul_nonneg weight.property.1 ENNReal.toReal_nonneg)

end GameTheory.Math.Probability
