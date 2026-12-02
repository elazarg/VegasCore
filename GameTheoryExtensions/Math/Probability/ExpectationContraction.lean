module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.Bounds

@[expose] public section

/-! # Absolute-error contraction under expectation

Expectation contracts mean absolute error. Integration guards are explicit;
none of the statements requires a finite outcome carrier or support.
-/

noncomputable section

namespace GameTheory.Math.Probability

/-- The absolute expected value is bounded by its mean absolute value. -/
theorem abs_expect_le_expect_abs {Outcome : Type*} (law : PMF Outcome)
    (value : Outcome → ℝ) (integrable : PayoffIntegrable law value) :
    |expect law value| ≤ expect law (fun outcome => |value outcome|) := by
  have summable : Summable (fun outcome => ‖(law outcome).toReal * value outcome‖) := by
    simpa only [PayoffIntegrable, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg] using integrable
  simpa only [expect, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg] using norm_tsum_le_tsum_norm summable

/-- Expected values differ by at most their mean absolute difference. -/
theorem abs_expect_sub_le_expect_abs_sub {Outcome : Type*} (law : PMF Outcome)
    (first second : Outcome → ℝ)
    (firstIntegrable : PayoffIntegrable law first)
    (secondIntegrable : PayoffIntegrable law second) :
    |expect law first - expect law second| ≤
      expect law (fun outcome => |first outcome - second outcome|) := by
  rw [← expect_sub firstIntegrable secondIntegrable]
  exact abs_expect_le_expect_abs law _ (payoffIntegrable_sub firstIntegrable secondIntegrable)

/-- A supported uniform error bounds the difference of two integrable values. -/
theorem abs_expect_sub_le_of_bound {Outcome : Type*} (law : PMF Outcome)
    (first second : Outcome → ℝ)
    (firstIntegrable : PayoffIntegrable law first)
    (secondIntegrable : PayoffIntegrable law second) (bound : ℝ)
    (near : ∀ outcome ∈ law.support, |first outcome - second outcome| ≤ bound) :
    |expect law first - expect law second| ≤ bound :=
  (abs_expect_sub_le_expect_abs_sub law first second firstIntegrable secondIntegrable).trans
    (expect_le_const law _ (payoffIntegrable_of_bounded_on_support law _
      (fun outcome supported => by simpa only [abs_abs] using near outcome supported)) bound near)

/-- An excess absolute error confined to an event contributes at most its
size times the probability of that event. -/
theorem abs_expect_sub_le_of_event_gap {Outcome : Type*} (law : PMF Outcome)
    (event : Set Outcome) (first second : Outcome → ℝ)
    (firstIntegrable : PayoffIntegrable law first)
    (secondIntegrable : PayoffIntegrable law second) {bound extra : ℝ}
    (outside : ∀ outcome ∈ law.support, outcome ∉ event →
      |first outcome - second outcome| ≤ bound)
    (inside : ∀ outcome ∈ law.support, outcome ∈ event →
      |first outcome - second outcome| ≤ bound + extra) :
    |expect law first - expect law second| ≤ bound + extra * (law.toOuterMeasure event).toReal := by
  have integrable : PayoffIntegrable law (fun outcome => |first outcome - second outcome|) := by
    simpa only [PayoffIntegrable, abs_abs] using
      payoffIntegrable_sub firstIntegrable secondIntegrable
  refine (abs_expect_sub_le_expect_abs_sub law first second firstIntegrable secondIntegrable).trans
    ?_
  simpa only [expect_constant] using
    expect_le_add_event_gap law event (fun _ => bound)
      (fun outcome => |first outcome - second outcome|) extra
      (payoffIntegrable_constant _ _) integrable outside inside

end GameTheory.Math.Probability
