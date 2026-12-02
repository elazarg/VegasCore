module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.Service

@[expose] public section

/-! # Fully mixed venue games with an arbitrarily small selected sender payoff -/

noncomputable section
namespace Vegas.Examples.CoordinationService

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Protocol.InformationModel Interaction EventGraphRuntime OddsEvens

/-- Bob retains his original coordination payoffs. Alice receives twenty if
Bob opens opera and a smaller positive payment if he opens the other venue. -/
def rareOperaCash (t : ℝ) (alice bob : PublicationResult Bool) (who : Player) : ℝ :=
  if who then publicationCash alice bob who else
    match alice, bob with
    | .failure, _ => 0
    | .success _, .success false => 20 * t
    | .success _, _ => 20

def rareOperaLaw (t : Set.Ioo (0 : ℝ) 1) : Player → PMF Bool
  | false => venueLaw false
  | true => mix t.val t.property.1.le t.property.2.le (PMF.pure true) (PMF.pure false)

theorem rareOpera_supported (t : Set.Ioo (0 : ℝ) 1) (i bit : Bool) :
    bit ∈ (rareOperaLaw t i).support := by
  cases i with
  | false => exact venue_supported false bit
  | true =>
    cases bit with
    | false => exact mem_support_mix_right _ t.property.1.le t.property.2.le t.property.2 (by simp)
    | true => exact mem_support_mix_left _ t.property.1.le t.property.2.le t.property.1 (by simp)

def rareOperaAssessment (t : Set.Ioo (0 : ℝ) 1) :=
  setup.intendedModel.bayesAssessment (bitProfile (rareOperaLaw t))
    (bitProfile_full _ (rareOpera_supported t)) setup.intended_decision_antichain

theorem rareOpera_utility_bounds (t : Set.Ioo (0 : ℝ) 1) (o : Unit × PublicOutcome program)
    (i : Bool) : publicationUtility (rareOperaCash t) o i ∈ Set.Icc 0 20 := by
  cases i with
  | true => exact bounds_utility o true
  | false =>
    unfold publicationUtility rareOperaCash
    generalize o.2.values.get (.there .here) = a
    generalize o.2.values.get .here = b
    rcases a with _ | a <;> rcases b with _ | (_ | _) <;> simp [Set.mem_Icc];
      constructor <;> linarith [t.property.1, t.property.2]

private def rareOperaMean (t : ℝ) (i : Player) : ℝ := if i then 7 / 2 else 20 * t * (2 - t)

private theorem rareOpera_indifferent (t : Set.Ioo (0 : ℝ) 1) (who : Player)
    (replacement : setup.intendedModel.BehavioralPolicy who) :
    let p := Profile.update (sig := setup.intendedModel.behavioralSignature)
      (bitProfile (rareOperaLaw t)) who replacement
    expect (setup.intendedModel.runBehavioral p (instructionCount program + 1))
      (publicationReward (rareOperaCash t) · who) = rareOperaMean t who := by
  intro p
  rw [ordinary_publication_value _ 20 (fun o i =>
    (abs_of_nonneg (rareOpera_utility_bounds t o i).1).trans_le (rareOpera_utility_bounds t o i).2)]
  cases who with
  | false =>
    have fixed : secondBitDistribution p = rareOperaLaw t true :=
      secondBitDistribution_bitProfile (rareOperaLaw t)
    have inner (a : Bool) : expect (rareOperaLaw t true)
        (fun b => rareOperaCash t (.success a) (.success b) false) = rareOperaMean t false := by
      rw [rareOperaLaw, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..)
        (payoffIntegrable_of_finite ..), expect_pure, expect_pure]
      dsimp [rareOperaCash, rareOperaMean]
      ring
    simp only [fixed, inner, expect_constant]
  | true =>
    have fixed : firstBitDistribution p = rareOperaLaw t false :=
      firstBitDistribution_bitProfile (rareOperaLaw t)
    rw [fixed, expect_comm _ _ _ (payoffIntegrable_of_finite ..)]
    have inner (b : Bool) : expect (rareOperaLaw t false)
        (fun a => rareOperaCash t (.success a) (.success b) true) = rareOperaMean t true := by
      rw [rareOperaLaw, venueLaw, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..)
        (payoffIntegrable_of_finite ..), expect_pure, expect_pure]
      cases b <;> norm_num [rareOperaCash, publicationCash, CoordinationDisclosure.cash,
        rareOperaMean]
    simp only [inner, expect_constant]

theorem rareOpera_source_sequential (t : Set.Ioo (0 : ℝ) 1) :
    setup.IntendedSequentialEquilibrium (fun _ => ()) (publicationUtility (rareOperaCash t))
      (rareOperaAssessment t) :=
  source_sequential_of_indifferent _ 20 (by norm_num)
    (fun o i => (abs_of_nonneg (rareOpera_utility_bounds t o i).1).trans_le
      (rareOpera_utility_bounds t o i).2) _ (rareOpera_supported t) _ (rareOpera_indifferent t)

theorem rareOpera_sender_mean (t : Set.Ioo (0 : ℝ) 1) :
    expect (setup.intendedModel.runBehavioral (rareOperaAssessment t).strategy
      (instructionCount program + 1)) (publicationReward (rareOperaCash t) · even) =
        20 * t.val * (2 - t.val) := by
  have mean := rareOpera_indifferent t even (bitProfile (rareOperaLaw t) even)
  simpa only [rareOperaAssessment, bayesAssessment_strategy, Profile.update_eq_self,
    rareOperaMean, even, Bool.false_eq_true, ↓reduceIte] using mean

def rareOperaSpec (t : Set.Ioo (0 : ℝ) 1) : ClientSpec setup OddsEvensService.timeouts
    OddsEvensService.leaks bounds OddsEvensService.horizon OddsEvensService.scheduler
    (fun _ => ()) (publicationUtility (rareOperaCash t)) (fun _ => 0) where
  __ := specification
  exitBelow _ _ _ i := (rareOpera_utility_bounds t _ i).1
  funded compliant deviating who := by
    have gap := ClientSpec.basePayoffGap_le_of_readoutBounds (setup := setup)
      (timeouts := OddsEvensService.timeouts) (parameter := fun _ => ())
      (utility := publicationUtility (rareOperaCash t)) (excludedPayoff := fun _ => 0)
      (leaks := OddsEvensService.leaks) (fun _ => 0) (fun _ => 20)
      (fun _ i => rareOpera_utility_bounds t _ i)
      compliant.1.state deviating.1.state who
    change _ ≤ OddsEvensRaw.halfRate.val * OddsEvensRaw.halfRate.val * 80
    norm_num [OddsEvensRaw.halfRate] at gap ⊢
    exact gap

end Vegas.Examples.CoordinationService
