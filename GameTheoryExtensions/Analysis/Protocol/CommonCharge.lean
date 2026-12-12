module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.CommonCharge
public import GameTheoryExtensions.Analysis.Protocol.Implementation
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash
public import GameTheory.Analysis.Protocol.Incentives

@[expose] public section

/-! # Simultaneous enforcement at all decision sites of one assessment -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open Math.Probability

variable {Player O : Type} [DecidableEq Player] {E : ExecutionProtocol.{0, 0, 0} Player}
  {M : InformationModel.{0, 0, 0, 0, 0, 0} E} [E.FiniteMovers]
  [∀ i, DecidableEq (M.InfoState i)]

/-- The laws of prescribed play and a pure switch at one decision,
both conditional on the selected assessment's belief at that site. -/
def BehavioralAssessment.pureSwitchComparison (a : M.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (i : Player)
    (d : (s : M.InformationSite i) × M.Choice i s.1) : IncentiveComparison E.History where
  prescribed := M.assessmentLaw ends a d.1 (a.strategy i)
  alternative := M.assessmentLaw ends a d.1
    ((a.strategy i).withLaw d.1.1 (PMF.pure d.2))

/-- A bounded charge per player, zero on exempt observations, makes the given
assessment a sequential equilibrium exactly when it is consistent and all
lotteries of that player's pure switches pass the aggregate gain test.
The lotteries can mix reached and unreached sites. -/
theorem BehavioralAssessment.exists_exempt_charges_iff [Finite E.History] [Finite O]
    (a : M.BehavioralAssessment) (memory : M.DecisionRecall) (ends : E.WellFoundedHistories)
    (base : Player → E.History → ℝ) (observe : E.History → O)
    (exempt : Player → Set O) (deposit : Player → ℝ) (nonneg : ∀ i, 0 ≤ deposit i) :
    (∃ charge : Player → O → ℝ, (∀ i o, charge i o ∈ Set.Icc 0 (deposit i)) ∧
      (∀ i o, o ∈ exempt i → charge i o = 0) ∧
      a.IsSequentialEquilibrium memory.decisionInformationAntichain ends
        (fun i h => base i h - charge i (observe h))) ↔
    a.IsSequentiallyConsistent memory.decisionInformationAntichain ∧
      ∀ i, let compare := a.pureSwitchComparison ends i
        ∀ lottery : PMF ((s : M.InformationSite i) × M.Choice i s.1),
          expect lottery (fun d => expect (compare d).alternative (base i) -
            expect (compare d).prescribed (base i)) ≤
          Enforcement.chargeableAdvantage (exempt i)
            (lottery.bind fun d => (compare d).alternative.map observe)
            (lottery.bind fun d => (compare d).prescribed.map observe) * deposit i := by
  let compare := a.pureSwitchComparison ends
  have criterion (i : Player) :=
    Enforcement.exists_common_charge_exempt_iff (exempt i)
      (fun d => (compare i d).prescribed.map observe)
      (fun d => (compare i d).alternative.map observe)
      (fun d => expect (compare i d).alternative (base i) -
        expect (compare i d).prescribed (base i)) (deposit i) (nonneg i)
  have net (i : Player) (c : O → ℝ) (d : (s : M.InformationSite i) × M.Choice i s.1) :
      (expect (compare i d).alternative (base i) - expect (compare i d).prescribed (base i) ≤
        expect ((compare i d).alternative.map observe) c -
          expect ((compare i d).prescribed.map observe) c) ↔
      (a.continuationContext ends d.1 (fun h => base i h - c (observe h))).value
          ((a.strategy i).withLaw d.1.1 (PMF.pure d.2)) ≤
        (a.continuationContext ends d.1 (fun h => base i h - c (observe h))).value
          (a.strategy i) := by
    change _ ↔ expect (compare i d).alternative (fun h => base i h - c (observe h)) ≤
      expect (compare i d).prescribed (fun h => base i h - c (observe h))
    rw [expect_map, expect_map, expect_sub (payoffIntegrable_of_finite ..)
      (payoffIntegrable_of_finite ..), expect_sub (payoffIntegrable_of_finite ..)
      (payoffIntegrable_of_finite ..)]
    simp only [Function.comp_def]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨charge, bounds, silent, eq⟩
    have localBest := (a.isSequentialEquilibrium_iff_locallyOptimal M memory ends _).mp eq
    exact ⟨eq.2, fun i => (criterion i).mp ⟨charge i, bounds i, silent i, fun d =>
      (net i _ d).mpr (localBest.2 i d.1 (PMF.pure d.2))⟩⟩
  · rintro ⟨consistent, tests⟩
    choose charge bounds silent covers using fun i => (criterion i).mpr (tests i)
    refine ⟨charge, bounds, silent,
      (a.isSequentialEquilibrium_iff_locallyOptimal M memory ends _).mpr ⟨consistent, ?_⟩⟩
    intro i s law
    exact a.continuation_value_le_of_pureChoices M memory ends s _
      (fun choice => (net i (charge i) ⟨s, choice⟩).mp (covers i _)) law

/-- One bounded observation-dependent charge per player makes the given
assessment a sequential equilibrium exactly when it is consistent and all
lotteries of that player's pure switches pass the aggregate gain test.
The lotteries can mix reached and unreached sites. -/
theorem BehavioralAssessment.exists_charges_iff [Finite E.History] [Finite O]
    (a : M.BehavioralAssessment) (memory : M.DecisionRecall) (ends : E.WellFoundedHistories)
    (base : Player → E.History → ℝ) (observe : E.History → O)
    (deposit : Player → ℝ) (nonneg : ∀ i, 0 ≤ deposit i) :
    (∃ charge : Player → O → ℝ, (∀ i o, charge i o ∈ Set.Icc 0 (deposit i)) ∧
      a.IsSequentialEquilibrium memory.decisionInformationAntichain ends
        (fun i h => base i h - charge i (observe h))) ↔
    a.IsSequentiallyConsistent memory.decisionInformationAntichain ∧
      ∀ i, let compare := a.pureSwitchComparison ends i
        ∀ lottery : PMF ((s : M.InformationSite i) × M.Choice i s.1),
          expect lottery (fun d => expect (compare d).alternative (base i) -
            expect (compare d).prescribed (base i)) ≤
          statisticalDistance (lottery.bind fun d => (compare d).alternative.map observe)
            (lottery.bind fun d => (compare d).prescribed.map observe) * deposit i := by
  simpa using a.exists_exempt_charges_iff memory ends base observe (fun _ => ∅) deposit nonneg

/-- A bounded terminal charge implements the joint readout and payoff law
without charging supported play iff some faithful, consistent assessment
realizes that law before charges and passes the conditional gain tests
outside its initialized observation support. -/
theorem exists_clean_implementation_iff [Finite E.History] [Finite O]
    {Result : Type*} {fuel : ℕ} (bounded : E.BoundedHorizon fuel) (memory : M.DecisionRecall)
    (base : Player → E.History → ℝ) (observe : E.History → O) (read : E.History → Result)
    (deposit : Player → ℝ) (nonneg : ∀ i, 0 ≤ deposit i)
    (intended : PMF (Result × (Player → ℝ))) (faithful : M.BehavioralAssessment → Prop) :
    let run := fun a : M.BehavioralAssessment => M.runBehavioral a.strategy fuel
    let exempt := fun a => observe '' (run a).support
    (∃ charge : Player → O → ℝ, (∀ i o, charge i o ∈ Set.Icc 0 (deposit i)) ∧
      let net := fun i h => base i h - charge i (observe h)
      (M.sequentialProblem bounded memory.decisionInformationAntichain net
        (fun h => PMF.pure (read h, fun i => net i h))).Implements intended
          (fun a => faithful a ∧ ∀ i o, o ∈ exempt a → charge i o = 0)) ↔
    ∃ a, faithful a ∧ (run a).map (fun h => (read h, fun i => base i h)) = intended ∧
      a.IsSequentiallyConsistent memory.decisionInformationAntichain ∧
      ∀ i, let compare := a.pureSwitchComparison bounded.wellFoundedHistories i
        ∀ lottery : PMF ((s : M.InformationSite i) × M.Choice i s.1),
          expect lottery (fun d => expect (compare d).alternative (base i) -
            expect (compare d).prescribed (base i)) ≤
          Enforcement.chargeableAdvantage (exempt a)
            (lottery.bind fun d => (compare d).alternative.map observe)
            (lottery.bind fun d => (compare d).prescribed.map observe) * deposit i := by
  intro run exempt
  have law (a : M.BehavioralAssessment) (charge : Player → O → ℝ)
      (silent : ∀ i o, o ∈ exempt a → charge i o = 0) :
      (run a).map (fun h => (read h, fun i => base i h - charge i (observe h))) =
        (run a).map (fun h => (read h, fun i => base i h)) := by
    apply map_congr_on_support _
    intro h seen
    have zero (i : Player) := silent i (observe h) ⟨h, seen, rfl⟩
    simp only [zero, sub_zero]
  have criterion (a : M.BehavioralAssessment) := a.exists_exempt_charges_iff memory
    bounded.wellFoundedHistories base observe (fun _ => exempt a) deposit nonneg
  constructor
  · rintro ⟨charge, bounds, a, ⟨eligible, silent⟩, realized, eq⟩
    exact ⟨a, eligible, (law a charge silent).symm.trans realized,
      (criterion a).mp ⟨charge, bounds, silent, eq⟩⟩
  · rintro ⟨a, eligible, realized, tests⟩
    obtain ⟨charge, bounds, silent, eq⟩ := (criterion a).mpr tests
    exact ⟨charge, bounds, a, ⟨eligible, silent⟩, (law a charge silent).trans realized, eq⟩

end GameTheory.Protocol.InformationModel
