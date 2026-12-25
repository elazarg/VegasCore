module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.Convergence
public import GameTheory.Math.Probability.Mixture
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # Averages and mixtures on finite carriers -/

noncomputable section

namespace GameTheory.Math.Probability

open Filter

theorem expect_affine {α : Type*} [Finite α] (law : PMF α) (f : α → ℝ)
    (scale shift : ℝ) :
    expect law (fun a => scale * f a + shift) = scale * expect law f + shift := by
  have := Fintype.ofFinite α
  have total := expect_constant law shift
  rw [expect_eq_sum] at total
  simp only [expect_eq_sum, mul_add, Finset.sum_add_distrib, total, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- If no action beats the average, every action in use attains it. -/
theorem eq_expect_of_le {α : Type*} [Finite α] {law : PMF α} {f : α → ℝ}
    (best : ∀ a ∈ law.support, f a ≤ expect law f) {a : α} (used : a ∈ law.support) :
    f a = expect law f := by
  have := Fintype.ofFinite α
  have zero : ∑ b, (law b).toReal * (expect law f - f b) = 0 := by
    have total := expect_constant law (expect law f)
    rw [expect_eq_sum] at total
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [total, ← expect_eq_sum, sub_self]
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
    by_cases member : b ∈ law.support
    · exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (best b member))
    · rw [(PMF.apply_eq_zero_iff _ _).mpr member, ENNReal.toReal_zero, zero_mul]).mp zero a
        (Finset.mem_univ a)
  have positive := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp used) (PMF.apply_ne_top _ _)
  linarith [(mul_eq_zero.mp each).resolve_left positive.ne']

/-- What a mixture can give. -/
theorem mem_support_mix {α : Type*} {weight : ℝ} {nonneg : 0 ≤ weight} {small : weight ≤ 1}
    {first second : PMF α} {value : α} :
    value ∈ (mix weight nonneg small first second).support ↔
      (0 < weight ∧ value ∈ first.support) ∨ (weight < 1 ∧ value ∈ second.support) := by
  have positive (law : PMF α) : value ∈ law.support ↔ 0 < (law value).toReal := by
    rw [PMF.mem_support_iff, ENNReal.toReal_pos_iff, pos_iff_ne_zero]
    exact (and_iff_left (PMF.apply_lt_top _ _)).symm
  rw [positive, positive, positive, mix_apply_toReal]
  have left := ENNReal.toReal_nonneg (a := first value)
  have right := ENNReal.toReal_nonneg (a := second value)
  constructor
  · intro total
    by_contra neither
    simp only [not_or, not_and, not_lt] at neither
    have first_zero : weight * (first value).toReal = 0 := by
      rcases nonneg.eq_or_lt with zero | more
      · rw [← zero, zero_mul]
      · rw [le_antisymm (neither.1 more) left, mul_zero]
    have second_zero : (1 - weight) * (second value).toReal = 0 := by
      rcases small.eq_or_lt with one | less
      · rw [one, sub_self, zero_mul]
      · rw [le_antisymm (neither.2 less) right, mul_zero]
    linarith
  · rintro (⟨more, likely⟩ | ⟨less, likely⟩)
    · exact add_pos_of_pos_of_nonneg (mul_pos more likely)
        (mul_nonneg (sub_nonneg.mpr small) right)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg nonneg left)
        (mul_pos (sub_pos.mpr less) likely)

/-- Mixtures of convergent laws with convergent weights converge. -/
theorem PMFConvergesPointwise.mix {α : Type*}
    {weights : ℕ → ℝ} {weight : ℝ} {nonneg : ∀ n, 0 ≤ weights n} {small : ∀ n, weights n ≤ 1}
    {first : ℕ → PMF α} {law second : PMF α} (along : PMFConvergesPointwise first law)
    (nonneg' : 0 ≤ weight) (small' : weight ≤ 1) (converges : Tendsto weights atTop (nhds weight)) :
    PMFConvergesPointwise
      (fun n => Probability.mix (weights n) (nonneg n) (small n) (first n) second)
      (Probability.mix weight nonneg' small' law second) := by
  refine pmfConvergesPointwise_iff_toReal.mpr fun value => ?_
  simp only [mix_apply_toReal]
  exact (converges.mul (along.toReal value)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub converges).mul_const _)

theorem PMFConvergesPointwise.mix_right {α : Type*} {weight : ℝ} (nonneg : 0 ≤ weight)
    (small : weight ≤ 1) (first : PMF α) {second : ℕ → PMF α} {law : PMF α}
    (along : PMFConvergesPointwise second law) :
    PMFConvergesPointwise (fun n => Probability.mix weight nonneg small first (second n))
      (Probability.mix weight nonneg small first law) := by
  refine pmfConvergesPointwise_iff_toReal.mpr fun value => ?_
  simp only [mix_apply_toReal]
  exact tendsto_const_nhds.add ((along.toReal value).const_mul _)

end GameTheory.Math.Probability
