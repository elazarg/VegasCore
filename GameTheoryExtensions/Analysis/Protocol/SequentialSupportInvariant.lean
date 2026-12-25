module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.SupportedChoices
public import GameTheoryExtensions.Analysis.Protocol.StoppedTerminalBound

@[expose] public section

/-! # Support invariants from full-information-site continuation comparisons -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol

variable {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
  [E.FiniteMovers] {M : InformationModel E}

/-- Replacing a current choice can improve the payoff on an entire information
set. The bounds are on supported terminal payoffs after the committed choice
and after a legal whole continuation, respectively. -/
structure UniformContinuationGap (assessment : M.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : E.History → ℝ) {who : Player}
    [DecidableEq (M.InfoState who)] (site : M.InformationSite who)
    (choice : M.Choice who site.1) where
  alternative : M.BehavioralPolicy who
  upper : ℝ
  lower : ℝ
  strict : upper < lower
  choice_le : ∀ history : M.InformationHistory who site.1, ∀ final ∈
    (M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
      assessment.strategy who ((assessment.strategy who).commit site.1 choice)) history.1).support,
      payoff final ≤ upper
  alternative_ge : ∀ history : M.InformationHistory who site.1, ∀ final ∈
    (M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
      assessment.strategy who alternative) history.1).support, lower ≤ payoff final

/-- A choice with a uniform continuation gap has no assessed probability.
Every hidden history in the site counts, including histories with zero belief. -/
theorem UniformContinuationGap.excludes [Finite E.History]
    (assessment : M.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) {who : Player} [DecidableEq (M.InfoState who)]
    (site : M.InformationSite who)
    (choice : M.Choice who site.1) (gap : UniformContinuationGap assessment ends payoff site choice)
    (once : M.ActsOnceWhereItMatters) (running : InformationSite.AllNonterminal M site)
    (rational : assessment.IsSequentiallyRationalAt site
      (assessment.continuationContextWith (M.runBehavioralTerminalFrom ends) site payoff)) :
    choice ∉ (assessment.strategy who site.1).support := by
  apply assessment.not_supported_choice_of_uniform_gap _ site
    (M.runnerFactorsAt_terminal ends once running) payoff rational
    (fun _ => payoffIntegrable_of_finite ..) choice gap.alternative gap.upper gap.lower gap.strict
  · intro history
    rw [← expect_constant _ gap.upper]
    exact expect_mono (gap.choice_le history) (payoffIntegrable_of_finite ..)
      (payoffIntegrable_constant ..)
  · intro history
    rw [← expect_constant _ gap.lower]
    exact expect_mono (gap.alternative_ge history) (payoffIntegrable_constant ..)
      (payoffIntegrable_of_finite ..)

omit [DecidableEq Player] in
/-- Induct over supported behavioral prefixes. The step may use the fact
that the current history was reached from the original start. -/
private theorem runBehavioralFrom_support_history_induction
    (profile : ∀ who, M.BehavioralPolicy who) (start : E.History)
    (property : E.History → Prop) (initial : property start)
    (advance : ∀ elapsed history,
      history ∈ (M.runBehavioralFrom profile elapsed start).support →
      property history → ¬ E.terminal history.state →
      ∀ next ∈ (M.runBehavioralFrom profile 1 history).support, property next) :
    ∀ elapsed history, history ∈ (M.runBehavioralFrom profile elapsed start).support →
      property history := by
  intro elapsed
  induction elapsed with
  | zero =>
    intro history visited
    have same : history = start := (PMF.mem_support_pure_iff _ _).mp visited
    exact same ▸ initial
  | succ elapsed ih =>
    intro next visited
    rw [M.runBehavioralFrom_add, PMF.mem_support_bind_iff] at visited
    obtain ⟨history, reached, stepped⟩ := visited
    by_cases ended : E.terminal history.state
    · rw [M.runBehavioralFrom_of_terminal profile 1 ended, PMF.mem_support_pure_iff]
        at stepped
      exact stepped ▸ ih history reached
    · exact advance elapsed history reached (ih history reached) ended next stepped

/-- On a supported continuation, an invariant can fail only if a step without
a uniform continuation gap can leave it. This applies to play with other
policies so long as the action witnessing a potential violation is supported
by the assessed strategy at its site. -/
theorem runBehavioralTerminalFrom_support_of_uniform_gaps [Finite E.History]
    [∀ who, DecidableEq (M.InfoState who)]
    (assessment : M.BehavioralAssessment) {fuel : Nat} (bounded : E.BoundedHorizon fuel)
    (payoff : Player → E.History → ℝ)
    (rational : assessment.IsSequentiallyRationalWith
      (M.runBehavioralTerminalFrom bounded.wellFoundedHistories) payoff)
    (once : M.ActsOnceWhereItMatters) (profile : Profile M.behavioralSignature)
    (start : E.History) (invariant : E.History → Prop) (initial : invariant start)
    (boundary : ∀ elapsed history,
      history ∈ (M.runBehavioralFrom profile elapsed start).support →
      invariant history → ¬ E.terminal history.state →
      ∀ next ∈ (M.runBehavioralFrom profile 1 history).support, ¬ invariant next →
        ∃ (who : Player) (site : M.InformationSite who) (choice : M.Choice who site.1),
          InformationSite.AllNonterminal M site ∧
          choice ∈ (assessment.strategy who site.1).support ∧
          Nonempty (UniformContinuationGap assessment bounded.wellFoundedHistories
            (payoff who) site choice)) :
    ∀ final ∈ (M.runBehavioralTerminalFrom bounded.wellFoundedHistories profile start).support,
      invariant final := by
  rw [M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _ bounded]
  apply runBehavioralFrom_support_history_induction (M := M) profile start invariant initial
  intro elapsed history reached holds running next moved
  by_contra loss
  obtain ⟨who, site, choice, live, supported, ⟨gap⟩⟩ :=
    boundary elapsed history reached holds running next moved loss
  exact gap.excludes assessment bounded.wellFoundedHistories (payoff who) site choice
    once live (rational who site) supported

end GameTheory.Protocol.InformationModel
