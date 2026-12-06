module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.Mixture

@[expose] public section

/-! # Sampling a binary choice by comparing successive fair bits with a rational cut -/

namespace Vegas.BinarySampling

open GameTheory.Math.Probability Filter
open scoped Topology

/-- Read a fair-bit prefix against a threshold in the given rational interval.
An unresolved prefix can be extended with further bits. -/
def read (below : ℚ → Bool) (lo hi : ℚ) : List Bool → Option Bool
  | [] => none
  | bit :: rest =>
    let mid := (lo + hi) / 2
    if below mid then
      if bit then read below mid hi rest else some true
    else
      if bit then some false else read below lo mid rest

/-- Extending the random tape preserves every answer already emitted. -/
theorem read_append_of_some (below : ℚ → Bool) (lo hi : ℚ) (bits extra : List Bool)
    {answer : Bool} (done : read below lo hi bits = some answer) :
    read below lo hi (bits ++ extra) = some answer := by
  induction bits generalizing lo hi with
  | nil => cases done
  | cons bit bits ih =>
    cases side : below ((lo + hi) / 2) <;> cases bit <;>
      simp only [List.cons_append, read, side, Bool.false_eq_true, ↓reduceIte] at done ⊢ <;>
      first | exact done | exact ih _ _ done

/-- Independent fair bits in the order consumed by the callback. -/
noncomputable def fairPrefix : Nat → PMF (List Bool)
  | 0 => PMF.pure []
  | n + 1 => mix (1/2) (by norm_num) (by norm_num)
      ((fairPrefix n).map (true :: ·)) ((fairPrefix n).map (false :: ·))

noncomputable def prefixLaw (below : ℚ → Bool) (lo hi : ℚ) (n : Nat) : PMF (Option Bool) :=
  (fairPrefix n).map (read below lo hi)

private theorem prefix_zero (below : ℚ → Bool) (lo hi : ℚ) :
    prefixLaw below lo hi 0 = PMF.pure none :=
  PMF.pure_map _ _

private theorem prefix_succ (below : ℚ → Bool) (lo hi : ℚ) (n : Nat) :
    prefixLaw below lo hi (n + 1) =
      if below ((lo + hi) / 2) then
        mix (1/2) (by norm_num) (by norm_num) (prefixLaw below ((lo + hi) / 2) hi n)
          (PMF.pure (some true))
      else mix (1/2) (by norm_num) (by norm_num) (PMF.pure (some false))
        (prefixLaw below lo ((lo + hi) / 2) n) := by
  unfold prefixLaw
  rw [fairPrefix, mix_map, PMF.map_comp, PMF.map_comp]
  cases side : below ((lo + hi) / 2) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_def, read, side] <;>
    congr 1 <;> exact PMF.map_const _ _

/-- Exactly one fair-bit prefix in each block of size two to the power n remains undecided. -/
theorem pending_mass (below : ℚ → Bool) (lo hi : ℚ) (n : Nat) :
    ((prefixLaw below lo hi n) none).toReal = (1/2 : ℝ)^n := by
  induction n generalizing lo hi with
  | zero => simp [prefix_zero]
  | succ n ih =>
    rw [prefix_succ]
    split <;> rw [mix_apply_toReal] <;> simp [ih, pow_succ, PMF.pure_apply] <;> ring

private theorem bracket (below : ℚ → Bool) {p : ℝ}
    (correct : ∀ q : ℚ, q ∈ Set.Icc 0 1 → (below q = true ↔ (q : ℝ) < p))
    (lo hi : ℚ) (nonneg : 0 ≤ lo) (cap : hi ≤ 1) (left : (lo : ℝ) ≤ p)
    (right : p ≤ (hi : ℝ)) (n : Nat) :
    let yes := ((prefixLaw below lo hi n) (some true)).toReal
    (lo : ℝ) + (hi - lo) * yes ≤ p ∧
      p ≤ (lo : ℝ) + (hi - lo) * (yes + (1/2 : ℝ)^n) := by
  induction n generalizing lo hi with
  | zero => simpa [prefix_zero, PMF.pure_apply] using And.intro left right
  | succ n ih =>
    let mid := (lo + hi) / 2
    have ordered : lo ≤ hi := by exact_mod_cast left.trans right
    have mnonneg : 0 ≤ mid := by dsimp [mid]; linarith
    have mcap : mid ≤ 1 := by dsimp [mid]; linarith
    have castMid : (mid : ℝ) = ((lo : ℝ) + hi) / 2 := by norm_cast
    dsimp only
    rw [prefix_succ]
    split
    · rename_i h
      have bounds := ih mid hi mnonneg cap ((correct mid ⟨mnonneg, mcap⟩).mp h).le right
      dsimp only at bounds
      rw [castMid] at bounds
      rw [mix_apply_toReal, pow_succ]
      norm_num only [PMF.pure_apply_self, ENNReal.toReal_one]
      constructor <;> linarith only [bounds.1, bounds.2]
    · rename_i h
      have upper := le_of_not_gt (fun greater => h ((correct mid ⟨mnonneg, mcap⟩).mpr greater))
      have bounds := ih lo mid nonneg mcap left upper
      dsimp only at bounds
      rw [castMid] at bounds
      rw [mix_apply_toReal, pow_succ]
      norm_num [PMF.pure_apply]
      constructor <;> linarith only [bounds.1, bounds.2]

/-- Under independent fair bits, the callback terminates almost surely and its eventual
probability of returning true is the threshold. The remaining mass after n bits is exact. -/
theorem read_probability (below : ℚ → Bool) {p : ℝ} (valid : p ∈ Set.Icc 0 1)
    (correct : ∀ q : ℚ, q ∈ Set.Icc 0 1 → (below q = true ↔ (q : ℝ) < p)) :
    Tendsto (fun n => ((prefixLaw below 0 1 n) (some true)).toReal) atTop (𝓝 p) ∧
    Tendsto (fun n => ((prefixLaw below 0 1 n) none).toReal) atTop (𝓝 0) := by
  have vanishes := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨?_, by simpa only [pending_mass] using vanishes⟩
  have bounds (n : Nat) := bracket below correct 0 1 (by norm_num) (by norm_num)
    (by simpa using valid.1) (by simpa using valid.2) n
  simp only [Rat.cast_zero, Rat.cast_one, sub_zero, one_mul, zero_add] at bounds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := p)).sub vanishes) tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (bounds n).2) (fun n => (bounds n).1)

end Vegas.BinarySampling
