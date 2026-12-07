module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.BinarySampling
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! # Exact rational comparisons with a real algebraic probability -/

namespace Vegas.AlgebraicCut

/-- Coefficients are stored from the constant term upwards. -/
def eval {R : Type} [Ring R] (coefficient : ℚ → R) (x : R) : List ℚ → R
  | [] => 0
  | a :: rest => coefficient a + x * eval coefficient x rest

inductive Cut where
  | rational (value : ℚ)
  | root (coefficients : List ℚ) (lower upper : ℚ)

def Cut.below : Cut → ℚ → Bool
  | .rational v, q => decide (q < v)
  | .root coeff lo hi, q =>
    if q ≤ lo then true else if hi ≤ q then false
    else decide (0 < eval id q coeff * eval id lo coeff)

/-- The endpoints have opposite signs and there is exactly one root in the interval. -/
def Cut.Represents : Cut → ℝ → Prop
  | .rational v, p => p = (v : ℝ)
  | .root coeff lo hi, p =>
    let f := fun x : ℝ => eval (↑) x coeff
    (lo : ℝ) < p ∧ p < (hi : ℝ) ∧ f p = 0 ∧ f lo * f hi < 0 ∧
      ∀ x ∈ Set.Icc (lo : ℝ) hi, f x = 0 → x = p

private theorem cast_eval (coeff : List ℚ) (q : ℚ) :
    ((eval id q coeff : ℚ) : ℝ) = eval (↑) (q : ℝ) coeff := by
  induction coeff with
  | nil => simp [eval]
  | cons a xs ih => simp [eval, ih]

private theorem continuous_eval (coeff : List ℚ) : Continuous (fun x : ℝ => eval (↑) x coeff) := by
  induction coeff with
  | nil => exact continuous_const
  | cons a xs ih => exact continuous_const.add (continuous_id.mul ih)

/-- The executable sign test works for either orientation of the isolating polynomial. -/
theorem below_correct {cut : Cut} {p : ℝ} (valid : cut.Represents p) (q : ℚ) :
    cut.below q = true ↔ (q : ℝ) < p := by
  cases cut with
  | rational v => subst p; simp [Cut.below]
  | root coeff lo hi =>
    obtain ⟨lower, upper, root, opposite, unique⟩ := valid
    dsimp only at lower upper root opposite unique
    simp only [Cut.below]
    split
    · rename_i left
      exact iff_of_true rfl (lt_of_le_of_lt (by exact_mod_cast left) lower)
    split
    · rename_i right
      exact iff_of_false (by decide) (not_lt_of_ge (upper.le.trans (by exact_mod_cast right)))
    rename_i right
    have left : (lo : ℝ) ≤ q := by exact_mod_cast (le_of_not_ge (by assumption : ¬ q ≤ lo))
    have cap : (q : ℝ) ≤ hi := by exact_mod_cast (le_of_not_ge right)
    let f := fun x : ℝ => eval (↑) x coeff * eval (↑) (lo : ℝ) coeff
    have cont : Continuous f := (continuous_eval coeff).mul continuous_const
    have atHi : f hi < 0 := by
      dsimp [f]
      rw [mul_comm]
      exact opposite
    have nonzero : eval ((↑) : ℚ → ℝ) (lo : ℝ) coeff ≠ 0 := by
      intro h; rw [h, zero_mul] at opposite; exact (lt_irrefl _ opposite)
    have atLo : 0 < f lo := mul_self_pos.mpr nonzero
    have atRoot {z : ℝ} (hz : z ∈ Set.Icc (lo : ℝ) hi) (zero : f z = 0) : z = p :=
      unique z hz ((mul_eq_zero.mp zero).resolve_right nonzero)
    have orientation : 0 < f q ↔ (q : ℝ) < p := by
      constructor
      · intro pos
        obtain ⟨z, hz, zero⟩ := intermediate_value_Icc' cap cont.continuousOn ⟨atHi.le, pos.le⟩
        have hit := atRoot ⟨left.trans hz.1, hz.2⟩ zero
        have ne : (q : ℝ) ≠ z := fun eq => (ne_of_gt pos) (eq ▸ zero)
        exact hit ▸ lt_of_le_of_ne hz.1 ne
      · intro before
        by_contra! neg
        obtain ⟨z, hz, zero⟩ := intermediate_value_Icc' left cont.continuousOn ⟨neg, atLo.le⟩
        have hit := atRoot ⟨hz.1, hz.2.trans cap⟩ zero
        exact (not_lt_of_ge (hit ▸ hz.2)) before
    rw [decide_eq_true_eq]
    apply Iff.trans _ orientation
    dsimp [f]
    rw [← cast_eval, ← cast_eval]
    exact_mod_cast Iff.rfl

/-- Equality is decidable at a rational grid boundary, including a rational root. -/
def Cut.equal : Cut → ℚ → Bool
  | .rational v, q => decide (q = v)
  | .root coeff lo hi, q => decide (lo < q ∧ q < hi ∧ eval id q coeff = 0)

theorem equal_correct {cut : Cut} {p : ℝ} (rep : cut.Represents p) (q : ℚ) :
    cut.equal q = true ↔ (q : ℝ) = p := by
  cases cut with
  | rational v => subst p; simp [Cut.equal]
  | root coeff lo hi =>
    obtain ⟨left, right, zero, _, unique⟩ := rep
    dsimp only at zero unique
    simp only [Cut.equal, decide_eq_true_eq]
    constructor
    · rintro ⟨loq, qhi, root⟩
      apply unique _ ⟨by exact_mod_cast loq.le, by exact_mod_cast qhi.le⟩
      rw [← cast_eval, root, Rat.cast_zero]
    · rintro rfl
      refine ⟨by exact_mod_cast left, by exact_mod_cast right, ?_⟩
      rw [← cast_eval] at zero
      exact_mod_cast zero

/-- Any certified algebraic cut in the unit interval compiles directly to an exact
almost-surely terminating binary callback. -/
theorem read_probability {cut : Cut} {p : ℝ} (rep : cut.Represents p) (unit : p ∈ Set.Icc 0 1) :
    Filter.Tendsto (fun n => ((BinarySampling.prefixLaw cut.below 0 1 n) (some true)).toReal)
      Filter.atTop (nhds p) ∧
    Filter.Tendsto (fun n => ((BinarySampling.prefixLaw cut.below 0 1 n) none).toReal)
      Filter.atTop (nhds 0) :=
  BinarySampling.read_probability _ unit fun q _ => below_correct rep q

end Vegas.AlgebraicCut
