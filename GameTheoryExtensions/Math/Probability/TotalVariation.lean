module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.StatisticalDistance
public import GameTheoryExtensions.Math.Probability.OptionalDomination
public import GameTheoryExtensions.Math.Probability.Domination

@[expose] public section

/-! # Closeness in total variation

Two laws are within `error` in total variation when every event's
probabilities differ by at most `error`. Closeness survives pushforward, chains
additively, and is preserved by a common start law with close kernels. A
lottery that takes one branch with probability at least `1 - error` is within
`error` of that branch.
-/

noncomputable section

namespace PMF

open GameTheory.Math.Probability

variable {α β ι : Type*}

/-- `first` and `second` give every event probabilities that differ by at most
`error`. -/
def WithinTV (error : ℝ) (first second : PMF α) : Prop :=
  ∀ event : Set α, |(first.toOuterMeasure event).toReal -
    (second.toOuterMeasure event).toReal| ≤ error

/-- The event-wise bound is exactly the bound on the half-ℓ¹ distance. -/
theorem withinTV_iff_statisticalDistance_le {error : ℝ} {μ ν : PMF α} :
    WithinTV error μ ν ↔ statisticalDistance μ ν ≤ error :=
  (statisticalDistance_le_iff μ ν error).symm

/-- A law containing a factor of another law loses at most the remaining mass. -/
theorem WithinTV.of_domination {α : Type*} (source target : PMF α)
    (factor : ℝ) (small : factor ≤ 1)
    (lower : ∀ value, factor * (source value).toReal ≤ (target value).toReal) :
    PMF.WithinTV (1 - factor) source target := by
  intro event
  have first := probOf_domination source target factor lower event
  have second := probOf_domination_excess source target factor lower event
  have atMostOne : (source.toOuterMeasure event).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using outerMeasure_le_one source event)
  have missing : (1 - factor) * (source.toOuterMeasure event).toReal ≤ 1 - factor :=
    mul_le_of_le_one_right (sub_nonneg.mpr small) atMostOne
  have scaled : factor * (source.toOuterMeasure event).toReal ≤
      (source.toOuterMeasure event).toReal :=
    mul_le_of_le_one_left ENNReal.toReal_nonneg small
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem WithinTV.refl (μ : PMF α) : WithinTV 0 μ μ := fun event => by
  rw [sub_self, abs_zero]

theorem WithinTV.symm {error : ℝ} {μ ν : PMF α} (close : WithinTV error μ ν) :
    WithinTV error ν μ := fun event => by
  rw [abs_sub_comm]
  exact close event

theorem WithinTV.trans {first second : ℝ} {μ ν ρ : PMF α} (left : WithinTV first μ ν)
    (right : WithinTV second ν ρ) : WithinTV (first + second) μ ρ := fun event =>
  (abs_sub_le _ _ _).trans (add_le_add (left event) (right event))

theorem WithinTV.mono {first second : ℝ} {μ ν : PMF α} (le : first ≤ second)
    (close : WithinTV first μ ν) : WithinTV second μ ν := fun event =>
  (close event).trans le

/-- The probability of a single outcome differs by at most the error. -/
theorem WithinTV.apply {error : ℝ} {μ ν : PMF α} (close : WithinTV error μ ν) (a : α) :
    |(μ a).toReal - (ν a).toReal| ≤ error := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using close {a}

theorem WithinTV.eq_of_zero {μ ν : PMF α} (close : WithinTV 0 μ ν) : μ = ν := by
  ext a
  have equal := abs_nonpos_iff.mp (close.apply a)
  exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top a) (ν.apply_ne_top a)).mp
    (sub_eq_zero.mp equal)

theorem WithinTV.map {error : ℝ} {μ ν : PMF α} (close : WithinTV error μ ν) (g : α → β) :
    WithinTV error (μ.map g) (ν.map g) := fun event => by
  simpa only [PMF.toOuterMeasure_map_apply] using close (g ⁻¹' event)

/-- Total variation bounds the expectation gap by the payoff width on the two supports. -/
theorem WithinTV.abs_expect_sub_le_interval {Outcome : Type*} {first second : PMF Outcome}
    {error : ℝ} (close : WithinTV error first second)
    (value : Outcome → ℝ) (low range : ℝ)
    (bounded : ∀ outcome, outcome ∈ first.support ∨ outcome ∈ second.support →
      low ≤ value outcome ∧ value outcome ≤ low + range) :
    |GameTheory.Math.Probability.expect first value -
      GameTheory.Math.Probability.expect second value| ≤ error * range := by
  obtain ⟨x, used⟩ := first.support_nonempty
  have interval := bounded x (Or.inl used)
  exact (abs_expect_sub_le_statisticalDistance_mul_range first second value low range
    bounded).trans (mul_le_mul_of_nonneg_right (withinTV_iff_statisticalDistance_le.mp close)
      (by linarith [interval.1, interval.2]))

/-- Laws within `error` in total variation have expectations within
`error * range` of a payoff whose values on both supports lie in an interval
of length `range`. -/
theorem WithinTV.expect_sub_le {error : ℝ} {μ ν : PMF α} (close : WithinTV error μ ν)
    (f : α → ℝ) (low range : ℝ)
    (bounded : ∀ a, a ∈ μ.support ∨ a ∈ ν.support → low ≤ f a ∧ f a ≤ low + range) :
    expect μ f - expect ν f ≤ error * range :=
  (le_abs_self _).trans (close.abs_expect_sub_le_interval f low range bounded)

/-- A common continuation kernel contracts total variation. -/
theorem WithinTV.bind_left {error : ℝ} {first second : PMF α}
    (close : WithinTV error first second) (kernel : α → PMF β) :
    WithinTV error (first.bind kernel) (second.bind kernel) :=
  withinTV_iff_statisticalDistance_le.mpr ((statisticalDistance_bind_left_le first second
    kernel).trans (withinTV_iff_statisticalDistance_le.mp close))

/-- A lottery retaining one branch loses at most its missing mass. -/
theorem WithinTV.of_bind_point (timing : PMF ι) (index : ι)
    (branch : ι → PMF α) {error : ℝ} (mass : 1 - (timing index).toReal ≤ error) :
    WithinTV error (timing.bind branch) (branch index) :=
  withinTV_iff_statisticalDistance_le.mpr ((statisticalDistance_bind_point_le timing index
    branch).trans mass)

/-- Any two laws are within one of each other. -/
theorem withinTV_one (μ ν : PMF α) : WithinTV 1 μ ν :=
  withinTV_iff_statisticalDistance_le.mpr (statisticalDistance_le_one μ ν)

/-- A common start law with kernels whose closeness varies with the start: the
laws are within the expected error. -/
theorem WithinTV.bind_right_expect (μ : PMF α) {first second : α → PMF β} (error : α → ℝ)
    (integrable : PayoffIntegrable μ error)
    (close : ∀ a ∈ μ.support, WithinTV (error a) (first a) (second a)) :
    WithinTV (expect μ error) (μ.bind first) (μ.bind second) := by
  apply withinTV_iff_statisticalDistance_le.mpr
  refine (statisticalDistance_bind_right_le μ first second).trans (expect_mono
    (fun a used => withinTV_iff_statisticalDistance_le.mp (close a used)) ?_ integrable)
  apply payoffIntegrable_of_bounded _ _ (C := 1)
  intro a
  rw [abs_of_nonneg (statisticalDistance_nonneg ..)]
  exact statisticalDistance_le_one ..

/-- Constant kernel errors are the constant case of expected kernel error. -/
theorem WithinTV.bind_right {error : ℝ} (law : PMF α) {first second : α → PMF β}
    (close : ∀ point ∈ law.support, WithinTV error (first point) (second point)) :
    WithinTV error (law.bind first) (law.bind second) := by
  simpa only [expect_constant] using WithinTV.bind_right_expect law (fun _ => error)
    (payoffIntegrable_constant law error) close

/-- A mixture stays within its extra component's weight of the retained law. -/
theorem WithinTV.mix_right (weight : ℝ) (nonnegative : 0 ≤ weight) (small : weight ≤ 1)
    (extra retained : PMF α) :
    WithinTV weight (mix weight nonnegative small extra retained) retained := by
  have bound := WithinTV.of_domination retained (mix weight nonnegative small extra retained)
    (1 - weight) (by linarith) (mix_retains_right ⟨weight, nonnegative, small⟩ extra retained)
  simpa only [sub_sub_cancel] using bound.symm

/-- **Coupling up to failure.** A start law `μ` reads, through `decode`, either a
point of `γ` or a failure (`none`), and its successful readouts are dominated
by the law `ν`. If, after every successful start, the kernel `first` is within
`error` of `second` at the decoded point, then the two composed laws are within
the failure probability plus the expected error on success. -/
theorem WithinTV.bind_of_dominated {γ : Type*} (μ : PMF α) (ν : PMF γ)
    (decode : α → Option γ) (dominated : ∀ c, (μ.map decode) (some c) ≤ ν c)
    (first : α → PMF β) (second : γ → PMF β) (error : α → ℝ)
    (errorNonneg : ∀ a, 0 ≤ error a) (errorAtMostOne : ∀ a, error a ≤ 1)
    (close : ∀ a ∈ μ.support, ∀ c, decode a = some c → WithinTV (error a) (first a) (second c)) :
    WithinTV ((((μ.map decode) none).toReal) +
        expect μ fun a => if (decode a).isSome then error a else 0)
      (μ.bind first) (ν.bind second) := by
  classical
  obtain ⟨residual, rebuilt⟩ := exists_residual_of_le (μ.map decode) ν dominated
  let joined : Option γ → PMF β := fun outcome => outcome.elim (residual.bind second) second
  have target : ν.bind second = μ.bind fun a => joined (decode a) := by
    rw [← rebuilt, PMF.bind_bind, PMF.bind_map]
    refine bind_congr_on_support _ fun a _ => ?_
    simp only [Function.comp_apply, joined]
    cases decode a with
    | none => rfl
    | some c => exact PMF.pure_bind _ _
  let total : α → ℝ := fun a => match decode a with
    | none => 1
    | some _ => error a
  have totalBounded (a : α) : |total a| ≤ 1 := by
    simp only [total]
    split
    · simp
    · rw [abs_of_nonneg (errorNonneg a)]
      exact errorAtMostOne a
  have closeAll := WithinTV.bind_right_expect μ (first := first)
    (second := fun a => joined (decode a)) total
    (payoffIntegrable_of_bounded μ _ (C := 1) totalBounded) fun a member => by
      simp only [total, joined]
      cases outcome : decode a with
      | none => exact withinTV_one _ _
      | some c => exact close a member c outcome
  rw [target]
  refine closeAll.mono (le_of_eq ?_)
  have failure : ((μ.map decode) none).toReal =
      expect μ fun a => if (decode a).isSome then 0 else 1 := by
    rw [toReal_map_apply]
    refine expect_congr_on_support fun a _ => ?_
    cases decode a <;> simp
  rw [failure, ← expect_add (payoffIntegrable_of_bounded μ _ (C := 1) fun a => by
      split <;> simp)
    (payoffIntegrable_of_bounded μ _ (C := 1) fun a => by
      split
      · rw [abs_of_nonneg (errorNonneg a)]
        exact errorAtMostOne a
      · simp)]
  refine expect_congr_on_support fun a _ => ?_
  simp only [total]
  cases decode a <;> simp

end PMF

namespace GameTheory.Math.Probability

/-- A function bounded by `bound` has expectations under two laws on a finite
type within `bound` times their `ℓ¹` distance. -/
theorem expect_sub_le_of_bounded {α : Type*} [Finite α] (first second : PMF α) (value : α → ℝ)
    {bound : ℝ} (bounded : ∀ point, |value point| ≤ bound) :
    expect first value - expect second value ≤
      bound * ∑' point, |(first point).toReal - (second point).toReal| := by
  let := Fintype.ofFinite α
  rw [tsum_fintype, expect_eq_sum, expect_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun point _ => ?_
  rw [← sub_mul]
  calc _ ≤ |((first point).toReal - (second point).toReal) * value point| := le_abs_self _
    _ = |(first point).toReal - (second point).toReal| * |value point| := abs_mul _ _
    _ ≤ _ := by
        rw [mul_comm bound]
        exact mul_le_mul_of_nonneg_left (bounded point) (abs_nonneg _)

/-- Classification with arbitrary unclassified outputs contracts TV without
doubling the error. Classified outputs must have their declared actual image. -/
theorem withinTV_map_of_partial_classes {Source Class Output : Type*}
    (law : PMF Source) (read : Source → Output) (classify : Source → Option Class)
    (image : Class → Output) (reference : PMF Class) {error : ℝ}
    (classified : ∀ point ∈ law.support, ∀ classValue,
      classify point = some classValue → read point = image classValue)
    (close : PMF.WithinTV error (law.map classify) (reference.map some)) :
    PMF.WithinTV error (law.map read) (reference.map image) := by
  intro event
  let lower : Set (Option Class) := {value | value.elim False (fun c => image c ∈ event)}
  let upper : Set (Option Class) := {value | value.elim True (fun c => image c ∈ event)}
  have referenceLower : (reference.map some).toOuterMeasure lower =
      (reference.map image).toOuterMeasure event := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    rfl
  have referenceUpper : (reference.map some).toOuterMeasure upper =
      (reference.map image).toOuterMeasure event := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    rfl
  have below : (law.map classify).toOuterMeasure lower ≤ (law.map read).toOuterMeasure event := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    apply law.toOuterMeasure_mono
    rintro point ⟨member, supported⟩
    change read point ∈ event
    cases reading : classify point with
    | none => simp [lower, reading] at member
    | some classValue =>
        rw [classified point supported classValue reading]
        simpa [lower, reading] using member
  have above : (law.map read).toOuterMeasure event ≤ (law.map classify).toOuterMeasure upper := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    apply law.toOuterMeasure_mono
    rintro point ⟨member, supported⟩
    cases reading : classify point with
    | none => simp [upper, reading]
    | some classValue =>
        change (classify point).elim True (fun c => image c ∈ event)
        rw [reading, Option.elim_some, ← classified point supported classValue reading]
        exact member
  have belowReal := ENNReal.toReal_mono (outerMeasure_ne_top (law.map read) event) below
  have aboveReal := ENNReal.toReal_mono (outerMeasure_ne_top (law.map classify) upper) above
  have lowerBound := (abs_le.mp (close lower)).1
  have upperBound := (abs_le.mp (close upper)).2
  rw [referenceLower] at lowerBound
  rw [referenceUpper] at upperBound
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end GameTheory.Math.Probability
