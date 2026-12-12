module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.CommonCharge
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
  let compare := a.pureSwitchComparison ends
  have criterion (i : Player) :=
    Enforcement.exists_common_charge_iff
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
  · rintro ⟨charge, bounds, eq⟩
    have localBest := (a.isSequentialEquilibrium_iff_locallyOptimal M memory ends _).mp eq
    exact ⟨eq.2, fun i => (criterion i).mp ⟨charge i, bounds i, fun d =>
      (net i _ d).mpr (localBest.2 i d.1 (PMF.pure d.2))⟩⟩
  · rintro ⟨consistent, tests⟩
    choose charge bounds covers using fun i => (criterion i).mpr (tests i)
    refine ⟨charge, bounds, (a.isSequentialEquilibrium_iff_locallyOptimal M memory ends _).mpr
      ⟨consistent, ?_⟩⟩
    intro i s law
    exact a.continuation_value_le_of_pureChoices M memory ends s _
      (fun choice => (net i (charge i) ⟨s, choice⟩).mp (covers i _)) law

end GameTheory.Protocol.InformationModel
