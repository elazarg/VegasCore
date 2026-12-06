module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Core.Utility
public import GameTheory.Math.Probability.ExpectationMixture
public import GameTheory.Math.Probability.ExpectationBind
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # A rational four-player continuation with no rational behavioral equilibrium -/

namespace Vegas.Examples.OffPathAudit

inductive Player where
  | first | second | productCheck | equalityCheck
  deriving DecidableEq, Fintype, Repr

open Player GameTheory.Math.Probability

/-- Integer rewards in the continuation. Each player's silent action pays zero. -/
def score (bits : Player → Bool) (i : Player) : Int :=
  if bits i then match i with
    | first => if bits productCheck then -1 else 1
    | second => if bits equalityCheck then -1 else 1
    | productCheck => if bits first && bits second then 1 else -1
    | equalityCheck => (if bits second then 1 else 0) - (if bits first then 1 else 0)
  else 0

/-- The gain from switching from silence to transmission under independent play. -/
def gain (p : Player → ℝ) : Player → ℝ
  | first => 1 - 2 * p productCheck
  | second => 1 - 2 * p equalityCheck
  | productCheck => 2 * p first * p second - 1
  | equalityCheck => p second - p first

def bits (x y c d : Bool) : Player → Bool
  | first => x
  | second => y
  | productCheck => c
  | equalityCheck => d

noncomputable def lottery (p : Set.Icc (0 : ℝ) 1) : PMF Bool :=
  mix p.val p.2.1 p.2.2 (PMF.pure true) (PMF.pure false)

/-- Independent choices at the four hidden callbacks, in scheduler order. -/
noncomputable def choices (p : Player → Set.Icc (0 : ℝ) 1) : PMF (Player → Bool) :=
  (lottery (p first)).bind fun x => (lottery (p second)).bind fun y =>
    (lottery (p productCheck)).bind fun c => (lottery (p equalityCheck)).map (bits x y c)

private theorem lottery_mean (p : Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    expect (lottery p) f = p.val * f true + (1 - p.val) * f false := by
  rw [lottery, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..)
    (payoffIntegrable_of_finite ..), expect_pure, expect_pure]

theorem score_mean (p : Player → Set.Icc (0 : ℝ) 1) (i : Player) :
    expect (choices p) (fun b => (score b i : ℝ)) =
      (p i).val * gain (fun j => (p j).val) i := by
  unfold choices
  rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite ..)]
  simp_rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite ..), expect_map]
  simp_rw [lottery_mean]
  cases i <;> norm_num [bits, score, gain] <;> first | (solve | ring_nf; simp) | ring

/-- Pure deviations suffice. In every equilibrium both first coordinates satisfy
the irrational equation 2 x² = 1. All sixteen pure profiles have integer payoffs. -/
theorem irrational_of_pure_comparisons (p : Player → ℝ) (unit : ∀ i, p i ∈ Set.Icc 0 1)
    (silent : ∀ i, 0 ≤ p i * gain p i)
    (send : ∀ i, gain p i ≤ p i * gain p i) :
    p first = p second ∧ 2 * p first ^ 2 = 1 ∧ Irrational (p first) := by
  have zero (i) (h : gain p i < 0) : p i = 0 := by
    by_contra ne
    exact (not_lt_of_ge (silent i)) (mul_neg_of_pos_of_neg
      (lt_of_le_of_ne (unit i).1 (Ne.symm ne)) h)
  have one (i) (h : 0 < gain p i) : p i = 1 := by
    by_contra ne
    have strict := mul_lt_mul_of_pos_right (lt_of_le_of_ne (unit i).2 ne) h
    exact (not_lt_of_ge (send i)) (by simpa only [one_mul] using strict)
  have copy : p first = p second := by
    rcases lt_trichotomy (p first) (p second) with h | h | h
    · have check := one equalityCheck (by simpa [gain] using sub_pos.mpr h)
      have gone := zero second (by simp [gain, check])
      linarith [(unit first).1]
    · exact h
    · have check := zero equalityCheck (by simpa [gain] using sub_neg.mpr h)
      have full := one second (by simp [gain, check])
      linarith [(unit first).2]
  have square : 2 * p first ^ 2 = 1 := by
    rcases lt_trichotomy (2 * p first ^ 2) 1 with h | h | h
    · have check := zero productCheck (by rw [gain, ← copy]; nlinarith)
      have full := one first (by simp [gain, check])
      rw [full] at h
      norm_num at h
    · exact h
    · have check := one productCheck (by rw [gain, ← copy]; nlinarith)
      have gone := zero first (by simp [gain, check])
      rw [gone] at h
      norm_num at h
  refine ⟨copy, square, ?_⟩
  rintro ⟨q, represents⟩
  apply irrational_sqrt_two
  refine ⟨2 * q, ?_⟩
  push_cast
  rw [represents]
  have root := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  nlinarith [(unit first).1, Real.sqrt_nonneg (2 : ℝ),
    sq_nonneg (Real.sqrt 2 - 2 * p first)]

open GameTheory

/-- Strategies give the probability of sending at the player's sole callback. -/
noncomputable def stage : GameForm Player where
  sig := ⟨fun _ => Set.Icc (0 : ℝ) 1, Player → Bool⟩
  play := choices

def reward (b : Player → Bool) (i : Player) : ℝ := score b i

private theorem stage_best_response (p : Profile stage.sig) :
    IsNash stage (euPreference reward) p ↔
      ∀ i (q : Set.Icc (0 : ℝ) 1),
        q.val * gain (fun j => (p j).val) i ≤ (p i).val * gain (fun j => (p j).val) i := by
  let : Finite stage.sig.Outcome := inferInstanceAs (Finite (Player → Bool))
  have integrable : stage.HasIntegrableDeviations reward p :=
    fun _ _ => payoffIntegrable_of_finite ..
  rw [integrable.isNash_iff]
  apply forall_congr'; intro i
  apply forall_congr'; intro q
  change expect (choices _) (fun b => (score b i : ℝ)) ≤
    expect (choices p) (fun b => (score b i : ℝ)) ↔ _
  rw [score_mean, score_mean]
  cases i <;> simp [gain, Profile.update]

theorem irrational_of_nash (p : Profile stage.sig) (eqm : IsNash stage (euPreference reward) p) :
    (p .first).val = (p .second).val ∧ 2 * (p .first).val ^ 2 = 1 ∧
      Irrational (p .first).val := by
  have best := (stage_best_response p).mp eqm
  apply irrational_of_pure_comparisons _ (fun i => (p i).property)
  · intro i; simpa using best i 0
  · intro i; simpa using best i 1

/-- The required irrational probabilities are attained. -/
theorem exists_stage_equilibrium : ∃ p, IsNash stage (euPreference reward) p := by
  have sq := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have nonneg := Real.sqrt_nonneg (2 : ℝ)
  let x : Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt 2 / 2, by constructor <;> nlinarith⟩
  let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let p : Profile stage.sig := fun i => match i with
    | .first | .second => x
    | .productCheck | .equalityCheck => half
  refine ⟨p, (stage_best_response p).mpr ?_⟩
  intro i q
  have indifferent : gain (fun j => (p j).val) i = 0 := by
    cases i <;> dsimp [gain, p, x, half] <;> nlinarith
  simp [indifferent]

end Vegas.Examples.OffPathAudit
