module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.CompilerDeposit
public import Vegas.Examples.Coordination.DepositBound

@[expose] public section

/-! # Worst-case collateral for the sequential compiler -/

noncomputable section

namespace Vegas

/-- Every uniform compiler budget must allow at least five eighths of the
certified collateral at every positive price level. This covers any selection
of native assessments, including a different selection for each input. -/
theorem UniformCompilerBudget.five_eighths_le {budget : ℝ → ℝ}
    (guarantee : UniformCompilerBudget budget) (certified : ℝ) (positive : 0 < certified) :
    5 / 8 * certified ≤ budget certified := by
  let scale := certified / 80
  have bound := guarantee.le_of_necessary_deposit Examples.CoordinationService.specification
    Examples.CoordinationService.assessment Examples.CoordinationService.source_sequential
    Examples.OddsEvens.even 50 (fun deposit funded ⟨a, eq, read⟩ =>
      Examples.CoordinationService.sender_deposit_ge_of_preserving deposit funded a eq read)
    scale (div_pos positive (by norm_num))
  change scale * 50 ≤ budget (scale * 80) at bound
  simpa only [scale, div_mul_cancel₀ _ (by norm_num : (80 : ℝ) ≠ 0),
    show certified / 80 * 50 = 5 / 8 * certified by ring] using bound

/-- No fixed finite nominal collateral cap can compile all source utilities,
even with input-dependent deposits and assessment selection. -/
theorem no_constant_uniformCompilerBudget (cap : ℝ) : ¬ UniformCompilerBudget (fun _ => cap) := by
  intro guarantee
  have bound := guarantee.five_eighths_le (2 * (|cap| + 1)) (by positivity)
  linarith [le_abs_self cap, abs_nonneg cap]

end Vegas
