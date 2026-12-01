module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.FiniteUniform
public import GameTheoryExtensions.Math.Probability.Expectation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Strategic placement and informed switching on three doors -/

noncomputable section
namespace Vegas.Examples.MontyHall

open GameTheory.Math.Probability

abbrev Door := Fin 3

/-- The guest's winning indicator in a completed round of the Vegas game. -/
def win (car pick : Door) (switch : Bool) : ℝ :=
  if decide (pick ≠ car) == switch then 1 else 0

/-- With a fresh uniform pick the switching guarantee holds for *every* host placement law.
The tie rule for opening a legal goat door cannot change this payment. -/
theorem uniform_pick_switch (placement : PMF Door) :
    expect (placement.bind fun car => (uniformLaw Door).map fun pick => win car pick true)
      id = 2 / 3 := by
  rw [expect_bind_tower _ _ _]
  · have fixed (car : Door) :
        expect ((uniformLaw Door).map fun pick => win car pick true) id = 2 / 3 := by
      rw [expect_map, expect_eq_sum]
      fin_cases car <;> norm_num [Door, win, Fin.sum_univ_succ, Function.comp_def]
    simp_rw [fixed]
    exact expect_constant _ _
  · apply payoffIntegrable_of_bounded_on_support _ _ (C := 1)
    intro x hx
    obtain ⟨car, _, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨pick, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
    simp only [id_eq, win]
    split <;> norm_num

/-- Relative to the initial pick, label the other doors left and right. Under uniform
placement each of the three rows has mass one third. Only the correct-pick row allows the
host to randomize which goat to open. The guest can react separately to each opening. -/
def uniformPlacementValue (openLeft switchAfterLeft switchAfterRight : Set.Icc (0 : ℝ) 1) : ℝ :=
  (openLeft * (1 - switchAfterLeft) + (1 - openLeft) * (1 - switchAfterRight) +
    switchAfterRight + switchAfterLeft) / 3

/-- The loss against always switching, allowing an arbitrary legal tie rule and a
randomized contingent guest strategy. At a deterministic tie one response may be indifferent. -/
theorem switching_advantage (t l r : Set.Icc (0 : ℝ) 1) :
    2 / 3 - uniformPlacementValue t l r =
      ((1 - t) * (1 - l) + t * (1 - r)) / 3 := by
  unfold uniformPlacementValue
  ring

theorem uniform_placement_upper_bound (t l r : Set.Icc (0 : ℝ) 1) :
    uniformPlacementValue t l r ≤ 2 / 3 := by
  have gap := switching_advantage t l r
  have left := mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr l.2.2)
  have right := mul_nonneg t.2.1 (sub_nonneg.mpr r.2.2)
  linarith

theorem always_switch_value (t : Set.Icc (0 : ℝ) 1) :
    uniformPlacementValue t ⟨1, by simp⟩ ⟨1, by simp⟩ = 2 / 3 := by
  simp [uniformPlacementValue]
  ring

end Vegas.Examples.MontyHall
