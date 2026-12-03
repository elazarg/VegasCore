module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.BeliefTransport
public import GameTheory.Analysis.Protocol.InformationLocalization
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Outcome implementation across execution models

An implementation certifies the intended initialized readout and incentives
for the same target strategy. An obstruction can quantify over every target
strategy that realizes the intended law, independent of how it was generated.
-/

noncomputable section

namespace GameTheory

open Math.Probability

/-- To rule out every exact Nash implementation, it suffices to exhibit a
profitable deviation for every profile that realizes the desired law. -/
theorem GameForm.no_nash_implementation_of_deviation {Player : Type*} [DecidableEq Player]
    (target : GameForm Player) [Finite target.sig.Outcome] {Outcome : Type*}
    (readout : target.sig.Outcome → Outcome) (intended : PMF Outcome)
    (utility : Outcome → Player → ℝ) (error : ℝ)
    (profitable : ∀ profile, (target.play profile).map readout = intended →
      ∃ (who : Player) (replacement : target.sig.Strategy who),
        expect intended (utility · who) + error <
          expect ((target.play (Profile.update profile who replacement)).map readout)
            (utility · who)) :
    ¬ ∃ profile, (target.play profile).map readout = intended ∧
      IsεNash target (fun final => utility (readout final)) error profile := by
  rintro ⟨profile, exactLaw, nash⟩
  obtain ⟨who, replacement, gain⟩ := profitable profile exactLaw
  have bounded := (isεNash_iff_expect_le_of_finite _).mp nash who replacement
  rw [← exactLaw, expect_map, expect_map] at gain
  exact (not_lt_of_ge bounded) gain

namespace GameForm

variable {Player : Type*} [DecidableEq Player] {Outcome : Type*}

/-- Excess gross payoff over an intended law is bounded by Nash error, the
cost of changing the prescribed readout law, and the increase in expected fees.
Only the prescribed and deviating plays need integrable payoffs and fees. -/
theorem deviation_readout_gain_le (target : GameForm Player)
    (read : target.sig.Outcome → Outcome) (gross : Outcome → Player → ℝ)
    (fee : target.sig.Outcome → Player → ℝ) (intended : PMF Outcome)
    (profile : Profile target.sig) (who : Player) (response : target.sig.Strategy who)
    {error distance : ℝ} (low spread : ℝ)
    (nash : IsεNash target (fun final i => gross (read final) i - fee final i) error profile)
    (close : PMF.WithinTV distance ((target.play profile).map read) intended)
    (bounded : ∀ x, x ∈ ((target.play profile).map read).support ∨ x ∈ intended.support →
      low ≤ gross x who ∧ gross x who ≤ low + spread)
    (integrable : ∀ law ∈ [target.play profile, target.play (Profile.update profile who response)],
      PayoffIntegrable law (fun final => gross (read final) who) ∧
      PayoffIntegrable law (fee · who)) :
    let alternative := target.play (Profile.update profile who response)
    expect (alternative.map read) (gross · who) - expect intended (gross · who) ≤
      error + distance * spread +
        (expect alternative (fee · who) - expect (target.play profile) (fee · who)) := by
  intro alternative
  obtain ⟨hg, hf⟩ := integrable (target.play profile) (by simp)
  obtain ⟨dg, df⟩ := integrable alternative (by simp [alternative])
  have compared := ((isεNash_iff _ _).mp nash who response).2.2
  let net := fun final i => gross (read final) i - fee final i
  rw [extendedExpectedUtility_eq (utility := net) (agent := who) (payoffIntegrable_sub dg df),
    extendedExpectedUtility_eq (utility := net) (agent := who) (payoffIntegrable_sub hg hf),
    ← EReal.coe_add,
    EReal.coe_le_coe_iff] at compared
  change expect alternative _ ≤ expect (target.play profile) _ + error at compared
  rw [expect_sub dg df, expect_sub hg hf] at compared
  have fidelity := close.expect_sub_le (gross · who) low spread bounded
  rw [expect_map] at fidelity ⊢
  simp only [Function.comp_def] at fidelity ⊢
  linarith

/-- The same candidate provides the exact readout law and the Nash bound. -/
structure NashImplementation (target : GameForm Player)
    (readout : target.sig.Outcome → Outcome) (utility : Outcome → Player → ℝ)
    (intended : PMF Outcome) (error : ℝ) where
  profile : Profile target.sig
  outcome_eq : (target.play profile).map readout = intended
  equilibrium : IsεNash target (fun final => utility (readout final)) error profile

end GameForm

namespace Protocol.InformationModel

variable {Player : Type*} [DecidableEq Player] {E T : ExecutionProtocol Player}
  (source : InformationModel E) (target : InformationModel T)
  [E.FiniteMovers] [T.FiniteMovers] {Outcome : Type*}

/-- A machine's initialized semantic law uses its own terminal histories. -/
def initializedReadout (ends : E.WellFoundedHistories) (observe : E.History → Outcome)
    (profile : Profile source.behavioralSignature) : PMF Outcome :=
  (source.runBehavioralTerminalFrom ends profile E.initHistory).map observe

/-- An assessment and its exact initialized outcome law on one target. -/
structure SequentialImplementation (ends : E.WellFoundedHistories)
    (observe : E.History → Outcome) (decisionRecall : source.DecisionRecall)
    (utility : Outcome → Player → ℝ) (intended : PMF Outcome) where
  assessment : source.BehavioralAssessment
  outcome_eq : source.initializedReadout ends observe assessment.strategy = intended
  equilibrium : assessment.IsSequentialEquilibrium decisionRecall.decisionInformationAntichain
    ends (fun who history => utility (observe history) who)

end Protocol.InformationModel

end GameTheory
