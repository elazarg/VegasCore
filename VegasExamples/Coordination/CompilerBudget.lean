module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.Coordination.RareOperaDeposit

@[expose] public section

/-! # Sharp collateral guarantees for the sequential compiler -/

noncomputable section
namespace Vegas

open Examples.CoordinationLedger

/-- At every positive price level the full certified deposit is necessary in
the worst case. Both the target assessment and deposits may vary by input. -/
theorem UniformCompilerBudget.certified_le {budget : ℝ → ℝ}
    (guarantee : UniformCompilerBudget budget) (certified : ℝ) (nonnegative : 0 ≤ certified) :
    certified ≤ budget certified := by
  by_cases zero : certified = 0
  · subst certified
    let scale := fun _ : Examples.OddsEvens.Player => (0 : ℝ)
    obtain ⟨deposit, cap, _⟩ := guarantee (specification.scaleUtilities scale (fun _ => le_rfl))
      assessment (specification.sourceEquilibrium_scale assessment source_sequential scale
        (fun _ => le_rfl))
    have feasible := (cap Examples.OddsEvens.even).1.trans (cap Examples.OddsEvens.even).2
    simpa only [ClientSpec.scaleUtilities, scale, zero_mul] using feasible
  have positive : 0 < certified := lt_of_le_of_ne nonnegative (Ne.symm zero)
  have witness (t : Set.Ioo (0 : ℝ) 1) :
      certified * (1 - t.val)^2 ≤ budget certified := by
    have necessary := guarantee.le_of_necessary_deposit (rareOperaSpec t) (rareOperaAssessment t)
      (rareOpera_source_sequential t) Examples.OddsEvens.even _ (rareOpera_deposit_le t)
      (certified / 80) (div_pos positive (by norm_num))
    change certified / 80 * (80 * (1 - t.val)^2) ≤ budget (certified / 80 * 80) at necessary
    simpa only [← mul_assoc, div_mul_cancel₀ _ (by norm_num : (80 : ℝ) ≠ 0)] using necessary
  by_contra! short
  let t := min (1/2 : ℝ) ((certified - budget certified) / (4 * certified))
  have denominator : 0 < 4 * certified := by positivity
  have ht : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr short) denominator)
  have lt : t < 1 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  have gap := (le_div_iff₀ denominator).mp
    (min_le_right (1/2 : ℝ) ((certified - budget certified) / (4 * certified)))
  change t * (4 * certified) ≤ _ at gap
  have required := witness ⟨t, ht, lt⟩
  change certified * (1 - t)^2 ≤ _ at required
  nlinarith [mul_nonneg nonnegative (sq_nonneg t)]

/-- A budget rule works uniformly exactly when it covers the original
certificate at every nonnegative price. No regularity of the rule is required. -/
theorem uniformCompilerBudget_iff (budget : ℝ → ℝ) :
    UniformCompilerBudget budget ↔ ∀ d, 0 ≤ d → d ≤ budget d := by
  refine ⟨fun guarantee => guarantee.certified_le, ?_⟩
  intro enough Player dec finite L types setup deadlines leaks bounds horizon builder Parameter
    parameter utility disqualifiedPayoff spec abstract equilibrium
  obtain ⟨compiled⟩ := abstract_raw_sequentialEquilibrium_preserved spec abstract equilibrium
  exact ⟨spec.game.deposit, fun i => ⟨spec.deposit_nonnegative i,
    enough _ (spec.deposit_nonnegative i)⟩, compiled.implementsAtDeposit⟩

/-- One is the attained minimum uniform collateral fraction. -/
theorem uniformCompilerFraction_iff (fraction : ℝ) :
    UniformCompilerBudget (fun d => fraction * d) ↔ 1 ≤ fraction := by
  rw [uniformCompilerBudget_iff]
  constructor
  · intro uniform
    simpa only [mul_one] using uniform 1 zero_le_one
  · exact fun enough _ nonnegative => le_mul_of_one_le_left nonnegative enough

/-- No fixed finite nominal collateral cap can compile all source utilities. -/
theorem no_constant_uniformCompilerBudget (cap : ℝ) : ¬ UniformCompilerBudget (fun _ => cap) := by
  intro guarantee
  have required := guarantee.certified_le (|cap| + 1) (by positivity)
  linarith [le_abs_self cap]

end Vegas
