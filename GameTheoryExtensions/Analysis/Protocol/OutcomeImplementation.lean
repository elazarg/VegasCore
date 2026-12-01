module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.SequentialIncentiveTransfer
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

/-- Positive mass on a forbidden readout for each policy prevents any exact
implementation, independently of incentives. -/
theorem no_exact_readout_of_unavoidable_failure {Policy Final Outcome : Type*}
    (run : Policy → PMF Final) (readout : Final → Outcome) (intended : PMF Outcome)
    (failure : ∀ policy, ∃ final ∈ (run policy).support, readout final ∉ intended.support) :
    ¬ ∃ policy, (run policy).map readout = intended := by
  rintro ⟨policy, equal⟩
  obtain ⟨final, reached, forbidden⟩ := failure policy
  apply forbidden
  rw [← equal, PMF.support_map]
  exact ⟨final, reached, rfl⟩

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

/-- Compose implementations through a common readout and a bound for each
whole target deviation. Each pass can choose its own strategy carriers. -/
def NashImplementation.transfer {source : GameForm Player} {target : GameForm Player}
    [Finite source.sig.Outcome] [Finite target.sig.Outcome]
    {sourceReadout : source.sig.Outcome → Outcome} {targetReadout : target.sig.Outcome → Outcome}
    {utility : Outcome → Player → ℝ} {intended : PMF Outcome} {error loss : ℝ}
    (original : source.NashImplementation sourceReadout utility intended error)
    (compiled : Profile target.sig)
    (law : (target.play compiled).map targetReadout =
      (source.play original.profile).map sourceReadout)
    (gains : ∀ who (replacement : target.sig.Strategy who),
      ∃ alternative : source.sig.Strategy who,
        expect ((target.play (Profile.update compiled who replacement)).map targetReadout)
            (utility · who) - expect ((target.play compiled).map targetReadout) (utility · who) ≤
          expect ((source.play (Profile.update original.profile who alternative)).map sourceReadout)
            (utility · who) -
            expect ((source.play original.profile).map sourceReadout) (utility · who) + loss) :
    target.NashImplementation targetReadout utility intended (error + loss) where
  profile := compiled
  outcome_eq := law.trans original.outcome_eq
  equilibrium := GameForm.isεNash_of_expected_gain_coverage original.equilibrium (by
    simpa only [expect_map, Function.comp_def] using gains)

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

/-- Compile an existing implementation by giving the downstream assessment,
its semantic law, and its own incentive and consistency arguments. No map
between the machines' states, histories, or actions is needed. -/
def SequentialImplementation.transfer [Finite Outcome]
    [∀ who (site : source.InformationSite who), Finite (source.InformationHistory who site.1)]
    [∀ who (site : target.InformationSite who), Finite (target.InformationHistory who site.1)]
    {sourceEnds : E.WellFoundedHistories} {targetEnds : T.WellFoundedHistories}
    {sourceObserve : E.History → Outcome} {targetObserve : T.History → Outcome}
    {sourceRecall : source.DecisionRecall} {targetRecall : target.DecisionRecall}
    {utility : Outcome → Player → ℝ} {intended : PMF Outcome}
    (original : source.SequentialImplementation sourceEnds sourceObserve sourceRecall utility
      intended) (compiled : target.BehavioralAssessment)
    (law : target.initializedReadout targetEnds targetObserve compiled.strategy =
      source.initializedReadout sourceEnds sourceObserve original.assessment.strategy)
    (consistent : compiled.IsSequentiallyConsistent targetRecall.decisionInformationAntichain)
    (incentives : IncentiveComparison.Implies
      (source.rootOrUnreachedComparison sourceEnds sourceObserve original.assessment)
      (target.rootOrUnreachedComparison targetEnds targetObserve compiled)) :
    target.SequentialImplementation targetEnds targetObserve targetRecall utility intended where
  assessment := compiled
  outcome_eq := law.trans original.outcome_eq
  equilibrium :=
    ((source.sequentialEquilibrium_preservation_iff_rootOrUnreached target sourceEnds targetEnds
      sourceObserve targetObserve original.assessment compiled sourceRecall targetRecall
      original.equilibrium.2).mpr ⟨consistent, incentives⟩) utility original.equilibrium

end Protocol.InformationModel

end GameTheory
