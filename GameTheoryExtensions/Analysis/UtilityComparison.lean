module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Core.Approximate
public import GameTheoryExtensions.Math.Probability.TotalVariation

@[expose] public section

/-! # Nash preservation under support-local utility comparison

A payoff change preserves the prescribed equilibrium when it leaves honest
payoffs unchanged and never increases a deviating player's payoff on that
deviation's support. Only the new deviation payoffs need a separate expectation
existence premise; the original equilibrium and honest-support equality supply
all remaining expectation facts.
-/

noncomputable section

namespace GameTheory

open Math.Probability

universe uι us uo us' uo'

variable {ι : Type uι} [DecidableEq ι] {form : GameForm.{uι, us, uo} ι}
variable {upper lower : form.sig.Outcome → ι → ℝ} {ε : ℝ} {profile : Profile form.sig}

/-- Finite outcome games can certify approximate Nash using real expected
gains. The strategy type need not be finite. -/
theorem isεNash_iff_expect_le_of_finite [Finite form.sig.Outcome]
    (utility : form.sig.Outcome → ι → ℝ) :
    IsεNash form utility ε profile ↔
      ∀ who replacement,
        expect (form.play (Profile.update profile who replacement)) (utility · who) ≤
          expect (form.play profile) (utility · who) + ε := by
  rw [isεNash_iff]
  refine forall_congr' fun who => forall_congr' fun replacement => ?_
  have honest : UtilityIntegrable utility who (form.play profile) :=
    payoffIntegrable_of_finite _ _
  have deviating : UtilityIntegrable utility who
      (form.play (Profile.update profile who replacement)) :=
    payoffIntegrable_of_finite _ _
  rw [extendedExpectedUtility_eq deviating, extendedExpectedUtility_eq honest,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact ⟨fun compared => compared.2.2, fun compared =>
    ⟨honest.hasExpectation, deviating.hasExpectation, compared⟩⟩

/-- A whole source replacement can bound the gain of each target
replacement. The games may have different strategies, outcomes, utilities
and prescribed values. A uniform comparison error adds to the Nash error. -/
theorem GameForm.isεNash_of_expected_gain_coverage
    {target : GameForm.{uι, us', uo'} ι}
    [Finite form.sig.Outcome] [Finite target.sig.Outcome]
    {targetUtility : target.sig.Outcome → ι → ℝ} {candidate : Profile target.sig} {error : ℝ}
    (equilibrium : IsεNash form upper ε profile)
    (cover : ∀ who (replacement : target.sig.Strategy who),
      ∃ alternative : form.sig.Strategy who,
        expect (target.play (Profile.update candidate who replacement)) (targetUtility · who) -
            expect (target.play candidate) (targetUtility · who) ≤
          expect (form.play (Profile.update profile who alternative)) (upper · who) -
            expect (form.play profile) (upper · who) + error) :
    IsεNash target targetUtility (ε + error) candidate := by
  rw [isεNash_iff_expect_le_of_finite] at equilibrium ⊢
  intro who replacement
  obtain ⟨alternative, gain⟩ := cover who replacement
  have reference := equilibrium who alternative
  linarith only [gain, reference]

/-- A common payoff readout allows approximate Nash transport between
different runtimes. Honest execution and every unilateral deviation need
their own law bounds. The deviation can have a different representation in
the reference runtime. -/
theorem GameForm.isεNash_of_readout_withinTV
    {target : GameForm.{uι, us', uo'} ι}
    [Finite form.sig.Outcome] [Finite target.sig.Outcome] {Readout : Type*}
    (referenceReadout : form.sig.Outcome → Readout) (targetReadout : target.sig.Outcome → Readout)
    (payoff : Readout → ι → ℝ) (low : ι → ℝ) (width honestError deviationError : ℝ)
    (bounded : ∀ who outcome, low who ≤ payoff outcome who ∧
      payoff outcome who ≤ low who + width)
    {candidate : Profile target.sig}
    (equilibrium : IsεNash form (fun result => payoff (referenceReadout result)) ε profile)
    (honest : PMF.WithinTV honestError ((target.play candidate).map targetReadout)
      ((form.play profile).map referenceReadout))
    (deviations : ∀ who (replacement : target.sig.Strategy who),
      ∃ alternative : form.sig.Strategy who,
        PMF.WithinTV deviationError
          ((target.play (Profile.update candidate who replacement)).map targetReadout)
          ((form.play (Profile.update profile who alternative)).map referenceReadout)) :
    IsεNash target (fun result => payoff (targetReadout result))
      (ε + (honestError + deviationError) * width) candidate := by
  apply GameForm.isεNash_of_expected_gain_coverage equilibrium
  intro who replacement
  obtain ⟨alternative, compared⟩ := deviations who replacement
  refine ⟨alternative, ?_⟩
  have base := honest.symm.expect_sub_le (payoff · who) (low who) width
    (fun outcome _ => bounded who outcome)
  have deviation := compared.expect_sub_le (payoff · who) (low who) width
    (fun outcome _ => bounded who outcome)
  simp only [expect_map, Function.comp_def] at base deviation
  linarith only [base, deviation]

/-- Lowering deviation payoffs while fixing honest payoffs preserves the same
approximate Nash equilibrium. All comparisons are local to the relevant supports. -/
theorem IsεNash.of_utility_le_on_support
    (equilibrium : IsεNash form upper ε profile)
    (honest : ∀ who outcome, outcome ∈ (form.play profile).support →
      lower outcome who = upper outcome who)
    (deviating : ∀ who replacement outcome,
      outcome ∈ (form.play (Profile.update profile who replacement)).support →
        lower outcome who ≤ upper outcome who)
    (expectation : ∀ who replacement, UtilityHasExpectation lower who
      (form.play (Profile.update profile who replacement))) :
    IsεNash form lower ε profile := by
  rw [isεNash_iff] at equilibrium ⊢
  intro who replacement
  obtain ⟨base, _alternative, bound⟩ := equilibrium who replacement
  have same : extendedExpectedUtility lower who (form.play profile) =
      extendedExpectedUtility upper who (form.play profile) :=
    extendedExpect_congr_on_support (honest who)
  refine ⟨(hasExpectation_congr_on_support (honest who)).mpr base,
    expectation who replacement, ?_⟩
  calc
    extendedExpectedUtility lower who (form.play (Profile.update profile who replacement)) ≤
        extendedExpectedUtility upper who (form.play (Profile.update profile who replacement)) :=
      extendedExpect_mono (deviating who replacement)
    _ ≤ extendedExpectedUtility upper who (form.play profile) + ε := bound
    _ = extendedExpectedUtility lower who (form.play profile) + ε := by rw [same]

end GameTheory
