module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.ExpectationBind
public import GameTheory.Math.Probability.ExpectationCommutation
public import GameTheory.Math.Probability.ExpectationMixture
public import GameTheory.Math.Probability.FiniteUniform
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
The tie rule for opening a legal goat door cannot change this payout. -/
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

abbrev Probability := Set.Icc (0 : ℝ) 1

def coin (p : Probability) : PMF Bool :=
  mix p p.2.1 p.2.2 (PMF.pure true) (PMF.pure false)

private theorem expect_coin (p : Probability) (f : Bool → ℝ) :
    expect (coin p) f = p * f true + (1 - p) * f false := by
  rw [coin, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..)
    (payoffIntegrable_of_finite ..), expect_pure, expect_pure]

/-- Left means the next door cyclically after the pick. The other unpicked door is right. -/
def goat (pick : Door) (left : Bool) : Door := if left then pick + 1 else pick + 2

/-- If the first pick misses, there is only one legal opening. Otherwise the host
may use a different tie probability for every observed pick. -/
def openLeft (car pick : Door) (tie : Door → Probability) : PMF Bool :=
  if car = pick then coin (tie pick) else PMF.pure (decide (car ≠ goat pick true))

theorem opening_legal (car pick : Door) (tie : Door → Probability)
    (side : Bool) (allowed : side ∈ (openLeft car pick tie).support) :
    goat pick side ≠ pick ∧ goat pick side ≠ car := by
  fin_cases pick <;> fin_cases car <;> cases side <;>
    first | decide | simp [openLeft, goat, Fin.isValue] at allowed

/-- The host places a hidden car, the guest picks independently, then sees the opened door
before deciding whether to switch. The outcome retains all four moves. -/
def rounds (placement picks : PMF Door) (tie : Door → Probability)
    (switch : Door → Door → Probability) : PMF (Door × Door × Door × Bool) :=
  placement.bind fun car => picks.bind fun pick => (openLeft car pick tie).bind fun side =>
    (coin (switch pick (goat pick side))).map fun moved => (car, pick, goat pick side, moved)

def guestWin (result : Door × Door × Door × Bool) : ℝ := win result.1 result.2.1 result.2.2.2

private theorem rounds_value (placement picks : PMF Door) (tie : Door → Probability)
    (switch : Door → Door → Probability) :
    expect (rounds placement picks tie switch) guestWin =
      expect picks (fun pick => expect placement (fun car => expect (openLeft car pick tie)
        (fun side => expect (coin (switch pick (goat pick side))) (win car pick)))) := by
  simp only [rounds, expect_bind_of_finite, expect_map, Function.comp_def, guestWin]
  apply expect_comm
  exact payoffIntegrable_of_finite _ _

/-- For the uniform placement, the three conditional rows describe the actual round law
for every randomized initial pick, host tie rule and contingent switching policy. -/
theorem uniform_placement_value (picks : PMF Door) (tie : Door → Probability)
    (switch : Door → Door → Probability) :
    expect (rounds (uniformLaw Door) picks tie switch) guestWin =
      expect picks (fun pick => uniformPlacementValue (tie pick)
        (switch pick (goat pick true)) (switch pick (goat pick false))) := by
  rw [rounds_value]
  congr 1
  funext pick
  rw [expect_eq_sum]
  fin_cases pick <;> norm_num [Fin.sum_univ_succ, Door, win, openLeft, goat, expect_coin,
    expect_pure, uniformPlacementValue, Fin.isValue] <;> ring

/-- The guest's uniform first pick and always-switch response guarantee the value against
any strategic placement and legal host rule. Uniform placement gives the matching upper
bound against every guest strategy, including dependence on the opened goat. -/
theorem switching_minimax :
    (∀ placement tie, expect (rounds placement (uniformLaw Door) tie
        (fun _ _ => ⟨1, by simp⟩)) guestWin = 2 / 3) ∧
    (∀ picks tie switch,
      expect (rounds (uniformLaw Door) picks tie switch) guestWin ≤ 2 / 3) := by
  constructor
  · intro placement tie
    simp only [rounds, expect_bind_of_finite, expect_map, Function.comp_def, guestWin,
      expect_coin, one_mul, sub_self, zero_mul, add_zero, expect_constant]
    have fixed (car : Door) : expect (uniformLaw Door) (fun pick => win car pick true) = 2 / 3 := by
      rw [expect_eq_sum]
      fin_cases car <;> norm_num [Door, win, Fin.sum_univ_succ]
    simp only [fixed, expect_constant]
  · intro picks tie switch
    rw [uniform_placement_value]
    exact expect_le_const _ _ (payoffIntegrable_of_finite _ _) _ fun _ _ =>
      uniform_placement_upper_bound _ _ _

end Vegas.Examples.MontyHall
