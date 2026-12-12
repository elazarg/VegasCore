module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.MatrixValue
public import GameTheoryExtensions.Analysis.ObservableSanctionBound
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # One observable charge for a family of incentive comparisons

The monitor chooses an event to charge at the full deposit. Its opponent
chooses a comparison. A mixed monitor is equivalent in expectation to a
single bounded charge. Against a fixed lottery of comparisons the most
effective event realizes the statistical distance of the two mixtures.
-/

noncomputable section

namespace GameTheory.Enforcement

open Math.Probability MatrixGame

universe u

private theorem expect_difference {α : Type*} [Finite α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun a => f a - g a) = expect p f - expect p g :=
  expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)

/-- A single charge in the given interval covers all gains exactly when
every lottery of comparisons passes the aggregate observation test.
Charges may be positive on prescribed observations. -/
theorem exists_common_charge_iff {I O : Type u} [Finite I] [Finite O]
    (prescribed deviating : I → PMF O) (gain : I → ℝ) (deposit : ℝ)
    (nonneg : 0 ≤ deposit) :
    (∃ charge : O → ℝ, (∀ o, charge o ∈ Set.Icc 0 deposit) ∧
      ∀ i, gain i ≤ expect (deviating i) charge - expect (prescribed i) charge) ↔
    ∀ lottery : PMF I, expect lottery gain ≤
      statisticalDistance (lottery.bind deviating) (lottery.bind prescribed) * deposit := by
  classical
  constructor
  · rintro ⟨charge, bounds, covers⟩ lottery
    have h := expect_mono (μ := lottery) (fun i _ => covers i)
      (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)
    rw [expect_difference, ← expect_bind_of_finite, ← expect_bind_of_finite] at h
    exact h.trans ((le_abs_self _).trans (abs_expect_sub_le_statisticalDistance_mul_range
      _ _ charge 0 deposit (fun o _ => by simpa using bounds o)))
  intro tests
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨fun _ => 0, fun _ => ⟨le_rfl, nonneg⟩, fun i => isEmptyElim i⟩
  | inr inhabited =>
    let _ := Fintype.ofFinite I
    let _ := Fintype.ofFinite (Set O)
    let price (s : Set O) (o : O) := (if o ∈ s then (1 : ℝ) else 0) * deposit
    let margin (s : Set O) (i : I) :=
      expect (deviating i) (price s) - expect (prescribed i) (price s) - gain i
    let lottery := valueColumn margin
    let p := lottery.bind prescribed
    let d := lottery.bind deviating
    let event := {o | (p o).toReal < (d o).toReal}
    have positive : 0 ≤ value margin := by
      apply le_trans _ ((columnCaps_iff margin _ _).mp (valueColumn_caps margin) (PMF.pure event))
      rw [expectedPayoff_pure_row]
      change 0 ≤ expect lottery (margin event)
      dsimp only [margin]
      rw [expect_difference, expect_difference, ← expect_bind_of_finite,
        ← expect_bind_of_finite, sub_nonneg]
      dsimp only [price]
      rw [expect_mul_const, expect_mul_const, expect_indicator, expect_indicator, ← sub_mul]
      have test : expect lottery gain ≤ statisticalDistance d p * deposit := tests lottery
      rw [statisticalDistance_eq_positive_event] at test
      exact test
    let monitor := valueRow margin
    let charge (o : O) := expect monitor (fun s => price s o)
    have mean (law : PMF O) :
        expect monitor (fun s => expect law (price s)) = expect law charge :=
      expect_comm_of_support_finite monitor law (Set.toFinite _) (Set.toFinite _) price
    refine ⟨charge, fun o => ⟨expect_nonneg _ _ ?_, expect_le_const _ _
      (payoffIntegrable_of_finite ..) _ ?_⟩, ?_⟩
    · intro s _
      dsimp only [price]
      split <;> simp [nonneg]
    · intro s _
      dsimp only [price]
      split <;> simp [nonneg]
    · intro i
      have safe := positive.trans ((rowGuarantees_iff margin _ _).mp
        (valueRow_guarantees margin) (PMF.pure i))
      rw [expectedPayoff_pure_column] at safe
      change 0 ≤ expect monitor (fun s => margin s i) at safe
      dsimp only [margin] at safe
      rw [expect_difference, expect_difference, expect_constant, mean, mean, sub_nonneg] at safe
      exact safe

end GameTheory.Enforcement
