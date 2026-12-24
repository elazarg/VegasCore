module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.LateTurn.Shares
public import Vegas.Game.RecordGame.LateTurn.Values

@[expose] public section

/-! # How fast the delayed share vanishes

The delayed share goes to zero more slowly than the errors of the owners that
act surely on time. Such an owner that finds itself at the second turn is there
because its action was delayed, and it acts again.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

/-- Some share vanishes more slowly than finitely many vanishing sequences. -/
theorem exists_rate {α : Type*} [Finite α] {errors : α → ℕ → ℝ}
    (nonneg : ∀ index n, 0 ≤ errors index n)
    (vanish : ∀ index, Tendsto (errors index) atTop (nhds 0)) :
    ∃ rate : ℕ → ℝ, (∀ n, 0 < rate n) ∧ (∀ n, rate n < 1) ∧ Tendsto rate atTop (nhds 0) ∧
      ∀ index, Tendsto (fun n => errors index n / rate n) atTop (nhds 0) := by
  have := Fintype.ofFinite α
  let total (n : ℕ) : ℝ := ∑ index, errors index n + 1 / ((n : ℝ) + 1)
  have positive (n : ℕ) : 0 < total n :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun index _ => nonneg index n) (by positivity)
  have totalVanishes : Tendsto total atTop (nhds 0) := by
    have sum := (tendsto_finsetSum Finset.univ fun index _ => vanish index).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Finset.sum_const_zero, add_zero] at sum
    exact sum
  have rootVanishes : Tendsto (fun n => √(total n)) atTop (nhds 0) := by
    have root := (Real.continuous_sqrt.tendsto 0).comp totalVanishes
    rw [Real.sqrt_zero] at root
    exact root
  have rootPositive (n : ℕ) : 0 < √(total n) := Real.sqrt_pos.mpr (positive n)
  refine ⟨fun n => √(total n) / (1 + √(total n)), fun n => div_pos (rootPositive n)
    (by linarith [rootPositive n]), fun n => (div_lt_one (by linarith [rootPositive n])).mpr
      (by linarith), ?_, fun index => ?_⟩
  · have quotient := rootVanishes.div ((tendsto_const_nhds (x := (1 : ℝ))).add rootVanishes)
      (by norm_num)
    rw [zero_div] at quotient
    exact quotient
  · have bound : Tendsto (fun n => √(total n) * (1 + √(total n))) atTop (nhds 0) := by
      simpa using rootVanishes.mul (tendsto_const_nhds.add rootVanishes)
    refine squeeze_zero (fun n => div_nonneg (nonneg index n) (div_nonneg (rootPositive n).le
      (by linarith [rootPositive n]))) (fun n => ?_) bound
    have small : errors index n ≤ √(total n) * √(total n) := by
      rw [Real.mul_self_sqrt (positive n).le]
      have := Finset.single_le_sum (f := fun index => errors index n)
        (fun other _ => nonneg other n) (Finset.mem_univ index)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [total]
      linarith
    rw [div_div_eq_mul_div, div_le_iff₀ (rootPositive n)]
    nlinarith [rootPositive n, mul_le_mul_of_nonneg_right small
      (by linarith [rootPositive n] : 0 ≤ 1 + √(total n))]

namespace LateTurn

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ} {L : G.LateTurn payoff}

variable (L) in
/-- The limit of delayed tables. -/
def settle (table : G.Table) : G.Table := by
  classical
  exact fun node record =>
    if node = L.turn then table L.turn record
    else if node = L.wait then
      if L.pass ∈ (table L.turn record).support then PMF.pure L.pass else table L.turn record
    else table (L.base node) record

theorem ratio_tendsto_one {rate pass : ℕ → ℝ} (positive : ∀ n, 0 < rate n)
    (vanishes : Tendsto rate atTop (nhds 0))
    (faster : Tendsto (fun n => pass n / rate n) atTop (nhds 0)) :
    Tendsto (fun n => rate n / waiting (rate n) (pass n)) atTop (nhds 1) := by
  have inverse : Tendsto (fun n => (1 + (1 - rate n) * (pass n / rate n))⁻¹) atTop (nhds 1) := by
    have inner := (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub vanishes).mul faster)
    simpa using inner.inv₀ (by norm_num)
  refine inverse.congr fun n => ?_
  have nonzero := (positive n).ne'
  rw [waiting, ← inv_div]
  field_simp

theorem ratio_tendsto_zero {rate pass : ℕ → ℝ} {limit : ℝ} (nonzero : limit ≠ 0)
    (vanishes : Tendsto rate atTop (nhds 0)) (converges : Tendsto pass atTop (nhds limit)) :
    Tendsto (fun n => rate n / waiting (rate n) (pass n)) atTop (nhds 0) := by
  have denominator : Tendsto (fun n => waiting (rate n) (pass n)) atTop (nhds limit) := by
    simpa [waiting] using vanishes.add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub vanishes).mul converges)
  have quotient := vanishes.div denominator nonzero
  rw [zero_div] at quotient
  exact quotient

/-- The delayed tables converge when the delayed share vanishes slowly. -/
theorem delay_converges {tables : ℕ → G.Table} {table : G.Table}
    (converges : ∀ node record,
      PMFConvergesPointwise (fun n => tables n node record) (table node record))
    {rate : ℕ → ℝ} (positive : ∀ n, 0 < rate n) (small : ∀ n, rate n < 1)
    (vanishes : Tendsto rate atTop (nhds 0))
    (slower : ∀ record, L.pass ∉ (table L.turn record).support →
      Tendsto (fun n => (tables n L.turn record L.pass).toReal / rate n) atTop (nhds 0))
    (node : G.Node) (record : G.Record) :
    PMFConvergesPointwise
      (fun n => L.delay (tables n) (rate n) (positive n) (small n) node record)
      (L.settle table node record) := by
  classical
  unfold delay settle
  have turn := (converges L.turn record).toReal
  split_ifs with first second used
  · refine pmfConvergesPointwise_iff_toReal.mpr fun action => ?_
    simp only [mix_apply_toReal]
    simpa using (vanishes.mul_const _).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub vanishes).mul (turn action))
  · refine pmfConvergesPointwise_iff_toReal.mpr fun action => ?_
    have ratio := ratio_tendsto_zero (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp used)
      (PMF.apply_ne_top _ _)).ne' vanishes (turn L.pass)
    simp only [mix_apply_toReal]
    simpa using (ratio.mul (turn action)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ratio).mul_const (PMF.pure L.pass action).toReal)
  · refine pmfConvergesPointwise_iff_toReal.mpr fun action => ?_
    have ratio := ratio_tendsto_one positive vanishes (slower record used)
    simp only [mix_apply_toReal]
    simpa using (ratio.mul (turn action)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ratio).mul_const (PMF.pure L.pass action).toReal)
  · exact converges (L.base node) record

/-- A table that is the settled one outside failures settles. -/
theorem settles_of_eq {table limit : G.Table} (legal : L.timely.Legal table)
    (legal' : G.Legal limit)
    (same : ∀ node, ¬ L.Failed node → limit node = L.settle table node) :
    L.Settles table limit where
  legal := legal_of_timely legal
  legal_limit := legal'
  silent := silent_of_timely legal
  turn := by
    rw [same _ not_failed_turn]
    exact funext fun _ => ite_eq_left rfl
  wait_act record used := by
    rw [same _ not_failed_wait]
    exact (ite_eq_right turn_ne_wait.symm).trans ((ite_eq_left rfl).trans (ite_eq_right used))
  wait_pass record used := by
    rw [same _ not_failed_wait]
    exact (ite_eq_right turn_ne_wait.symm).trans ((ite_eq_left rfl).trans (ite_eq_left used))
  elsewhere node alive other other' := by
    rw [same _ alive]
    exact funext fun _ => (ite_eq_right other).trans (ite_eq_right other')

end LateTurn

end RecordGame

end Vegas
