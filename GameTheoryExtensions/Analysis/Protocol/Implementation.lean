module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Implementation
public import GameTheoryExtensions.Analysis.Protocol.SequentialIncentiveTransfer
public import GameTheoryExtensions.Analysis.UtilityComparison
public import GameTheoryExtensions.Protocol.ContinuationHorizon

@[expose] public section

/-! # Equilibrium implementation with stochastic terminal observations -/

noncomputable section

namespace GameTheory

open Math.Probability

variable {Player O : Type*} [DecidableEq Player]

/-- The game's payoff can depend on history omitted from the reported outcome. -/
def GameForm.nashProblem (game : GameForm Player) (utility : game.sig.Outcome → Player → ℝ)
    (error : ℝ) (observe : game.sig.Outcome → PMF O) :
    ImplementationProblem (Profile game.sig) O where
  law a := (game.play a).bind observe
  equilibrium := IsεNash game utility error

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
    ¬ (target.nashProblem (utility ∘ readout) error (PMF.pure ∘ readout)).Implements
      intended (fun _ => True) := by
  rintro ⟨profile, _, exactLaw, nash⟩
  change (target.play profile).map readout = intended at exactLaw
  obtain ⟨who, replacement, gain⟩ := profitable profile exactLaw
  change IsεNash target (fun final => utility (readout final)) error profile at nash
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

/-- Readout equality and coverage of each unilateral gain transfer Nash
play, allowing the two games to use different strategy spaces. -/
theorem preserves_of_gain_coverage (source target : GameForm Player)
    [Finite source.sig.Outcome] [Finite target.sig.Outcome]
    (read : source.sig.Outcome → Outcome) (report : target.sig.Outcome → Outcome)
    (utility : Outcome → Player → ℝ) (error loss : ℝ)
    (faithful : Profile source.sig → Profile target.sig → Prop)
    (compile : ∀ a, IsεNash source (utility ∘ read) error a →
      ∃ b, faithful a b ∧ (target.play b).map report = (source.play a).map read ∧
        ∀ i (replacement : target.sig.Strategy i), ∃ alternative : source.sig.Strategy i,
          expect ((target.play (Profile.update b i replacement)).map report) (utility · i) -
            expect ((target.play b).map report) (utility · i) ≤
          expect ((source.play (Profile.update a i alternative)).map read) (utility · i) -
            expect ((source.play a).map read) (utility · i) + loss) :
    (source.nashProblem (utility ∘ read) error (PMF.pure ∘ read)).Preserves
      (target.nashProblem (utility ∘ report) (error + loss) (PMF.pure ∘ report)) faithful := by
  intro a eq
  obtain ⟨b, valid, law, gains⟩ := compile a eq
  refine ⟨b, valid, law, source.isεNash_of_expected_gain_coverage
    (target := target) (candidate := b) (targetUtility := utility ∘ report)
    (upper := utility ∘ read) (profile := a) (ε := error) (error := loss) eq ?_⟩
  simpa only [expect_map, Function.comp_def] using gains

end GameForm

namespace Protocol.InformationModel

variable {E T : ExecutionProtocol Player} [E.FiniteMovers] [T.FiniteMovers]

/-- Observe terminal play through a stochastic kernel. Incentives use the
protocol's own payoff, including any expected settlement. -/
def sequentialProblem (M : InformationModel E) (ends : E.WellFoundedHistories)
    (anti : M.DecisionInformationAntichain) (payoff : Player → E.History → ℝ)
    (observe : E.History → PMF O) : ImplementationProblem M.BehavioralAssessment O where
  law a := (M.runBehavioralTerminalFrom ends a.strategy E.initHistory).bind observe
  equilibrium a := a.IsSequentialEquilibrium anti ends payoff

/-- The protocols need only share players and observations. The compiler
supplies a related assessment, its law, consistency and incentive transfer. -/
theorem preserves_of_rootOrUnreached (source : InformationModel E) (target : InformationModel T)
    [Finite O]
    [∀ i (s : source.InformationSite i), Finite (source.InformationHistory i s.1)]
    [∀ i (s : target.InformationSite i), Finite (target.InformationHistory i s.1)]
    (ends : E.WellFoundedHistories) (stops : T.WellFoundedHistories)
    (read : E.History → O) (report : T.History → O)
    (memory : source.DecisionRecall) (targetRecall : target.DecisionRecall)
    (utility : O → Player → ℝ)
    (faithful : source.BehavioralAssessment → target.BehavioralAssessment → Prop)
    (compile : ∀ a : source.BehavioralAssessment, a.IsSequentialEquilibrium
        memory.decisionInformationAntichain ends (fun i h => utility (read h) i) →
      ∃ b, faithful a b ∧
        (target.runBehavioralTerminalFrom stops b.strategy T.initHistory).map report =
          (source.runBehavioralTerminalFrom ends a.strategy E.initHistory).map read ∧
        b.IsSequentiallyConsistent targetRecall.decisionInformationAntichain ∧
        IncentiveComparison.Implies (source.rootOrUnreachedComparison ends read a)
          (target.rootOrUnreachedComparison stops report b)) :
    (source.sequentialProblem ends memory.decisionInformationAntichain
      (fun i h => utility (read h) i) (PMF.pure ∘ read)).Preserves
      (target.sequentialProblem stops targetRecall.decisionInformationAntichain
        (fun i h => utility (report h) i) (PMF.pure ∘ report)) faithful := by
  intro a eq
  obtain ⟨b, valid, law, consistent, incentives⟩ := compile a eq
  exact ⟨b, valid, law,
    ((source.sequentialEquilibrium_preservation_iff_rootOrUnreached target ends stops
      read report a b memory targetRecall eq.2).mpr ⟨consistent, incentives⟩) utility eq⟩

end Protocol.InformationModel
end GameTheory
