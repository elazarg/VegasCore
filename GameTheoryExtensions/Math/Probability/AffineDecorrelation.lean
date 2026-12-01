module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Math.Probability.ProductDecorrelation

@[expose] public section

/-! # Affine payoff scores under approximate record independence -/

noncomputable section
namespace GameTheory.Math.Probability

/-- Centering at an exclusion payoff turns a concrete failure/value factor into
an affine scalar score after averaging the actual posterior. The payoff needs
an integration guard; the outcome carrier may be infinite. -/
private theorem abs_expect_affine_sub_le_of_decorrelated
    {H R T : Type*} (law : PMF H) (record : H → R) (hidden : H → T)
    {gamma : ℝ} (decorrelated : BeliefDecorrelated law record hidden gamma)
    (failure payoff value : H → ℝ) (lumped : R → ℝ) (valueOf : T → ℝ)
    (excluded : ℝ) {bound error epsilon : ℝ}
    (failureBounded : ∀ h, |failure h| ≤ 1)
    (lumpedBounded : ∀ record, |lumped record| ≤ 1)
    (valueBounded : ∀ point, |valueOf point| ≤ bound)
    (valueEq : ∀ h, value h = valueOf (hidden h))
    (excludedBounded : |excluded| ≤ bound)
    (payoffIntegrable : PayoffIntegrable law payoff)
    (failureNear : expect law (fun h => |failure h - lumped (record h)|) ≤ epsilon)
    (payoffNear : expect law (fun h =>
      |payoff h - (excluded + (1 - failure h) * (value h - excluded))|) ≤ error) :
    |expect law payoff - (excluded + (1 - expect law failure) *
        (expect law value - excluded))| ≤ error + 4 * bound * epsilon + 4 * bound * gamma := by
  have centeredBounded : ∀ point, |valueOf point - excluded| ≤ 2 * bound := by
    intro point
    calc |valueOf point - excluded| ≤ |valueOf point| + |excluded| := abs_sub _ _
      _ ≤ 2 * bound := by linarith [valueBounded point, excludedBounded]
  have covariance := abs_expect_mul_sub_le_of_decorrelated law record hidden decorrelated
    failure (fun h => value h - excluded) lumped (fun point => valueOf point - excluded)
    failureBounded lumpedBounded centeredBounded (fun h => by rw [valueEq]) failureNear
  have valueIntegrable : PayoffIntegrable law value :=
    payoffIntegrable_of_bounded law _ (fun h => by rw [valueEq]; exact valueBounded _)
  rw [expect_sub valueIntegrable (payoffIntegrable_constant _ _), expect_constant] at covariance
  have productIntegrable : PayoffIntegrable law
      (fun h => (1 - failure h) * (value h - excluded)) :=
    payoffIntegrable_of_bounded law _ fun h => by
      rw [abs_mul]
      exact mul_le_mul
        (show |1 - failure h| ≤ 2 by
          rcases abs_le.mp (failureBounded h) with ⟨lower, upper⟩
          rw [abs_le]; constructor <;> linarith)
        (by rw [valueEq]; exact centeredBounded _) (abs_nonneg _) (by norm_num)
  have near := (abs_expect_sub_le_expect_abs_sub law payoff
    (fun h => excluded + (1 - failure h) * (value h - excluded)) payoffIntegrable
    (payoffIntegrable_add (payoffIntegrable_constant _ _) productIntegrable)).trans payoffNear
  rw [expect_add (payoffIntegrable_constant _ _) productIntegrable, expect_constant] at near
  have centerEq :
      |excluded + expect law (fun h => (1 - failure h) * (value h - excluded)) -
        (excluded + (1 - expect law failure) * (expect law value - excluded))| =
      |expect law (fun h => (1 - failure h) * (value h - excluded)) -
        (1 - expect law failure) * (expect law value - excluded)| := by
    congr 1
    ring
  calc
    _ ≤ |expect law payoff -
          (excluded + expect law (fun h => (1 - failure h) * (value h - excluded)))| +
        |excluded + expect law (fun h => (1 - failure h) * (value h - excluded)) -
          (excluded + (1 - expect law failure) * (expect law value - excluded))| :=
      abs_sub_le _ _ _
    _ ≤ _ := by rw [centerEq]; linarith


private theorem expect_le_add_mul_of_exception {H : Type*} (law : PMF H)
    (regular : H → Prop) [DecidablePred regular] (score : H → ℝ)
    (integrable : PayoffIntegrable law score) {small large mass : ℝ}
    (smallNonnegative : 0 ≤ small) (largeNonnegative : 0 ≤ large)
    (massBound : expect law (fun h => if regular h then (0 : ℝ) else 1) ≤ mass)
    (regularBound : ∀ h ∈ law.support, regular h → score h ≤ small)
    (globalBound : ∀ h ∈ law.support, score h ≤ large) :
    expect law score ≤ small + large * mass := by
  let bad := fun h => if regular h then (0 : ℝ) else 1
  have integrableBad : PayoffIntegrable law bad :=
    payoffIntegrable_of_bounded law _ (C := 1) fun h => by
      dsimp only [bad]
      split <;> norm_num
  have integrableError : PayoffIntegrable law (fun h => large * bad h) :=
    payoffIntegrable_const_mul integrableBad
  have comparison := expect_mono (μ := law) (f := score)
    (g := fun h => small + large * bad h) (fun h supported => by
      by_cases good : regular h
      · simpa only [bad, good, ite_true, mul_zero, add_zero] using regularBound h supported good
      · simpa only [bad, good, ite_false, mul_one] using
          (globalBound h supported).trans (le_add_of_nonneg_left smallNonnegative))
    integrable (payoffIntegrable_add (payoffIntegrable_constant _ _) integrableError)
  rw [expect_add (payoffIntegrable_constant _ _) integrableError,
    expect_constant, expect_const_mul] at comparison
  exact comparison.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left massBound largeNonnegative))

/-- Conditional failure and payoff errors give an affine posterior bound.
Each exceptional history contributes at most one unit of probability error
and twice the payoff bound. -/
theorem abs_expect_affine_sub_le_of_decorrelated_on
    {H R T : Type*} (law : PMF H) (record : H → R) (hidden : H → T)
    {gamma : ℝ} (decorrelated : BeliefDecorrelated law record hidden gamma)
    (failure payoff value : H → ℝ) (lumped : R → ℝ) (valueOf : T → ℝ)
    (excluded : ℝ) {bound failureError payoffError mass : ℝ}
    (regular : H → Prop) [DecidablePred regular]
    (massBound : expect law (fun h => if regular h then (0 : ℝ) else 1) ≤ mass)
    (failureUnit : ∀ h, 0 ≤ failure h ∧ failure h ≤ 1)
    (lumpedUnit : ∀ r, 0 ≤ lumped r ∧ lumped r ≤ 1)
    (valueBounded : ∀ t, |valueOf t| ≤ bound)
    (valueEq : ∀ h, value h = valueOf (hidden h))
    (excludedBounded : |excluded| ≤ bound)
    (payoffBounded : ∀ h, |payoff h| ≤ bound)
    (failureNonnegative : 0 ≤ failureError) (payoffNonnegative : 0 ≤ payoffError)
    (failureNear : ∀ h ∈ law.support, regular h →
      |failure h - lumped (record h)| ≤ failureError)
    (payoffNear : ∀ h ∈ law.support, regular h →
      |payoff h - (excluded + (1 - failure h) * (value h - excluded))| ≤ payoffError) :
    |expect law payoff - (excluded + (1 - expect law failure) * (expect law value - excluded))| ≤
      (payoffError + 2 * bound * mass) + 4 * bound * (failureError + mass) + 4 * bound * gamma := by
  have failureGap (h : H) : |failure h - lumped (record h)| ≤ 1 := by
    rcases failureUnit h with ⟨failureNonneg, failureLe⟩
    rcases lumpedUnit (record h) with ⟨lumpedNonneg, lumpedLe⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have payoffGap (h : H) :
      |payoff h - (excluded + (1 - failure h) * (value h - excluded))| ≤ 2 * bound := by
    have sourceBound : |value h| ≤ bound := by rw [valueEq]; exact valueBounded _
    rcases failureUnit h with ⟨nonnegative, atMostOne⟩
    have remaining := sub_nonneg.mpr atMostOne
    have blend : |excluded + (1 - failure h) * (value h - excluded)| ≤ bound := by
      rw [show excluded + (1 - failure h) * (value h - excluded) =
        excluded * failure h + value h * (1 - failure h) by ring]
      calc
        _ ≤ |excluded * failure h| + |value h * (1 - failure h)| := abs_add_le _ _
        _ ≤ bound * failure h + bound * (1 - failure h) := by
          simp only [abs_mul, abs_of_nonneg nonnegative, abs_of_nonneg remaining]
          exact add_le_add (mul_le_mul_of_nonneg_right excludedBounded nonnegative)
            (mul_le_mul_of_nonneg_right sourceBound remaining)
        _ = bound := by ring
    exact (abs_sub _ _).trans (by linarith [payoffBounded h])
  have failureMean := expect_le_add_mul_of_exception law regular
    (fun h => |failure h - lumped (record h)|)
    (payoffIntegrable_of_bounded law _ fun h => by simpa only [abs_abs] using failureGap h)
    failureNonnegative zero_le_one massBound failureNear (fun h _ => failureGap h)
  have payoffMean := expect_le_add_mul_of_exception law regular
    (fun h => |payoff h - (excluded + (1 - failure h) * (value h - excluded))|)
    (payoffIntegrable_of_bounded law _ fun h => by simpa only [abs_abs] using payoffGap h)
    payoffNonnegative (by linarith [abs_nonneg excluded]) massBound payoffNear
    (fun h _ => payoffGap h)
  exact abs_expect_affine_sub_le_of_decorrelated law record hidden decorrelated failure payoff value
    lumped valueOf excluded
    (fun h => abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (failureUnit h).1, (failureUnit h).2⟩)
    (fun r => abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (lumpedUnit r).1, (lumpedUnit r).2⟩)
    valueBounded valueEq excludedBounded (payoffIntegrable_of_bounded law _ payoffBounded)
    (by simpa only [one_mul] using failureMean) payoffMean

end GameTheory.Math.Probability
