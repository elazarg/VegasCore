module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.OutcomeImplementation
public import GameTheoryExtensions.Analysis.Protocol.BoundedSequentialIncentives

@[expose] public section

/-! # Disclosure that changes sequential incentives -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol

variable {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
  [E.FiniteMovers] (M : InformationModel E)

/-- At an informed decision, the terminal reward depends in expectation
only on the player's local action law. The player can obtain a stated
reward with a legal choice. This premise concerns every history in the
site, including ones with zero posterior probability. -/
structure ObservedPayoffChoice (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) (reward : ℝ) (who : Player)
    (site : M.InformationSite who) where
  score : M.Choice who site.1 → ℝ
  choice : M.Choice who site.1
  chosen : score choice = reward
  value : ∀ (profile : Profile M.behavioralSignature) (history : M.InformationHistory who site.1),
    expect (M.runBehavioralTerminalFrom ends profile history.1) payoff =
      expect (profile who site.1) score

/-- Sequential rationality forces the recipient to obtain at least the
available reward, regardless of its assessment's beliefs at that site. -/
theorem ObservedPayoffChoice.reward_le (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) (bound : ℝ) (bounded : ∀ history, |payoff history| ≤ bound)
    (assessment : M.BehavioralAssessment)
    (rational : assessment.IsSequentiallyRational ends (fun _ => payoff))
    {who : Player} {site : M.InformationSite who} {reward : ℝ}
    (observed : ObservedPayoffChoice M ends payoff reward who site) :
    reward ≤ expect (assessment.strategy who site.1) observed.score := by
  classical
  let replacement := (assessment.strategy who).withLaw site.1 (PMF.pure observed.choice)
  have holds := (M.isSequentiallyRational_iff_holds ends id assessment
    (fun history _ => payoff history)).mp rational who (site, replacement)
  have integrable (law : PMF E.History) := payoffIntegrable_of_bounded law payoff bounded
  have optimum := (IncentiveComparison.holds_iff_of_integrable _ _
    (integrable _) (integrable _)).mp holds
  simp only [assessmentComparison_alternative, assessmentComparison_prescribed, PMF.map_id]
    at optimum
  have value (policy : M.BehavioralPolicy who) :
      expect (M.assessmentLaw ends assessment site policy) payoff =
        expect (policy site.1) observed.score := by
    let profile := Profile.update (sig := M.behavioralSignature) assessment.strategy who policy
    change expect ((assessment.belief who site).bind fun history =>
      M.runBehavioralTerminalFrom ends profile history.1) payoff = _
    have court : ∀ history : M.InformationHistory who site.1,
        expect (M.runBehavioralTerminalFrom ends profile history.1) payoff =
          expect (policy site.1) observed.score := by
      intro history
      rw [observed.value, show profile who = policy from Profile.update_same _ _ _]
    rw [expect_bind_tower_on_support _ _ _ (integrable _) (fun _ => _) (fun history _ =>
      (court history).symm), expect_constant]
  rw [value, value, show replacement site.1 = PMF.pure observed.choice from
    BehavioralPolicy.withLaw_self _ _ _, expect_pure, observed.chosen] at optimum
  exact optimum

/-- With a shared payoff, if a sender can always reach an informed recipient
decision that guarantees a higher reward than the intended law, no
sequential equilibrium implements that law. This allows arbitrary legal
actions and all consistent beliefs, including on the disclosure histories. -/
theorem no_sequential_implementation_of_disclosure
    {Outcome : Type*} [Finite Outcome] (readout : E.History → Outcome)
    (utility : Outcome → ℝ) (bound : ℝ) (bounded : ∀ result, |utility result| ≤ bound)
    (memory : M.DecisionRecall) {fuel : Nat} (horizon : E.BoundedHorizon fuel)
    (sender recipient : Player) (distinct : recipient ≠ sender)
    (intended : PMF Outcome) (reward : ℝ) (advantage : expect intended utility < reward)
    (beforeReply : Nat)
    (disclose : ∀ profile : Profile M.behavioralSignature,
      ∃ replacement : M.BehavioralPolicy sender,
        ∀ history ∈ PMF.support (M.runBehavioral (Profile.update profile sender replacement)
            beforeReply),
          ∃ site : M.InformationSite recipient,
            M.infoOf recipient history.trace = site.1 ∧
            Nonempty (ObservedPayoffChoice M horizon.wellFoundedHistories (utility ∘ readout)
              reward recipient site)) :
    IsEmpty (M.SequentialImplementation horizon.wellFoundedHistories readout memory
      (fun result _ => utility result) intended) := by
  classical
  let : Fintype Outcome := Fintype.ofFinite Outcome
  constructor
  intro implementation
  let ends := horizon.wellFoundedHistories
  let assessment := implementation.assessment
  let payoff := utility ∘ readout
  have rational : assessment.IsSequentiallyRational ends (fun _ => payoff) :=
    implementation.equilibrium.1
  have consistent := implementation.equilibrium.2
  obtain ⟨replacement, informed⟩ := disclose assessment.strategy
  let deviated := Profile.update (sig := M.behavioralSignature)
    assessment.strategy sender replacement
  have reachedReward :
      reward ≤ expect (M.runBehavioralTerminalFrom ends deviated E.initHistory) payoff := by
    have longer : E.BoundedHorizon (beforeReply + fuel) :=
      fun state trace length => horizon state trace (by omega)
    rw [M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends longer,
      M.runBehavioralFrom_add]
    apply expect_bind_ge_constant_on_support _ _ _ reward
      (payoffIntegrable_of_bounded _ _ (fun history => bounded (readout history)))
    intro history supported
    obtain ⟨site, exactView, ⟨observed⟩⟩ := informed history supported
    rw [← M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends horizon]
    have conditionalValue : expect (M.runBehavioralTerminalFrom ends deviated history) payoff =
        expect (deviated recipient site.1) observed.score :=
      observed.value deviated ⟨history, exactView⟩
    change reward ≤ expect (M.runBehavioralTerminalFrom ends deviated history) payoff
    rw [conditionalValue, show deviated recipient = assessment.strategy recipient from
      Profile.update_of_ne _ _ distinct]
    exact observed.reward_le M ends payoff bound (fun history => bounded (readout history))
      assessment rational
  have bayes := BehavioralAssessment.IsSequentiallyConsistent.isBayesConsistent_of_pointwise
    M _ consistent
  have every := (M.isSequentiallyRational_iff_holds ends readout assessment
    (fun result _ => utility result)).mp rational
  have root := M.holds_root_of_assessment ends readout assessment memory bayes
    (fun result _ => utility result) every sender replacement
  have h := (IncentiveComparison.holds_iff_of_integrable _ _
    (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)).mp root
  change expect ((M.runBehavioralTerminalFrom ends deviated E.initHistory).map readout) utility ≤
    expect ((M.runBehavioralTerminalFrom ends assessment.strategy E.initHistory).map readout)
      utility at h
  rw [show (M.runBehavioralTerminalFrom ends assessment.strategy E.initHistory).map readout =
    intended from implementation.outcome_eq, expect_map] at h
  exact advantage.not_ge (reachedReward.trans h)

end GameTheory.Protocol.InformationModel
