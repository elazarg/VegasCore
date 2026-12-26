module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.SupportedChoices
public import GameTheoryExtensions.Analysis.Protocol.StoppedTerminalBound
public import GameTheoryExtensions.Protocol.ContinuationHorizon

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

/-- **A player expects at least what it can surely get.** If at every history that the player thinks
possible some policy surely pays `least`, then the player's own strategy pays that in
expectation. -/
theorem BehavioralAssessment.le_value_of_attains [Finite Player] [Finite E.History]
    (assessment : M.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) {who : Player} (site : M.InformationSite who)
    (rational : assessment.IsSequentiallyRationalAt site
      (assessment.continuationContextWith (M.runBehavioralTerminalFrom ends) site payoff))
    (least : ℝ) (alternative : M.BehavioralPolicy who)
    (attained : ∀ history ∈ (assessment.belief who site).support, ∀ final ∈
      (M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
        assessment.strategy who alternative) history.1).support, least ≤ payoff final) :
    least ≤ expect ((assessment.belief who site).bind fun history =>
      M.runBehavioralTerminalFrom ends assessment.strategy history.1) payoff := by
  let context := assessment.continuationContextWith (M.runBehavioralTerminalFrom ends) site payoff
  have optimal := (Context.isLocallyOptimal_iff_of_integrable (ctx := context)
    (payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)).mp rational
    alternative (Set.mem_univ _)
  simp only [context, continuationContextWith_value, Profile.update_eq_self] at optimal
  refine le_trans ?_ optimal
  rw [← expect_constant ((assessment.belief who site).bind fun history =>
    M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
      assessment.strategy who alternative) history.1) least]
  refine expect_mono (fun final reached => ?_) (payoffIntegrable_constant ..)
    (payoffIntegrable_of_finite ..)
  obtain ⟨history, possible, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  exact attained history possible final reached

/-- **A player that can surely get the best payoff takes no other action.** Suppose that at every
history the player thinks possible, no continuation pays more than `best`, and some policy surely
pays it. Then every action the player may choose can lead to `best`, at each of these histories. -/
theorem BehavioralAssessment.choice_attains [Finite Player] [Finite E.History]
    (assessment : M.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) {who : Player} (site : M.InformationSite who)
    (running : InformationSite.AllNonterminal M site)
    (rational : assessment.IsSequentiallyRationalAt site
      (assessment.continuationContextWith (M.runBehavioralTerminalFrom ends) site payoff))
    (best : ℝ)
    (upper : ∀ history ∈ (assessment.belief who site).support, ∀ final ∈
      (M.runBehavioralTerminalFrom ends assessment.strategy history.1).support,
        payoff final ≤ best)
    (alternative : M.BehavioralPolicy who)
    (attained : ∀ history ∈ (assessment.belief who site).support, ∀ final ∈
      (M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
        assessment.strategy who alternative) history.1).support, best ≤ payoff final)
    {choice : M.Choice who site.1} (chosen : choice ∈ (assessment.strategy who site.1).support)
    {history : M.InformationHistory who site.1}
    (possible : history ∈ (assessment.belief who site).support) (closed : E.State → Prop)
    (step : ∀ state joint (legal : E.Legal state joint) target, closed state →
      target ∈ (E.step state ⟨joint, legal⟩).support → closed target)
    (enters : ∀ joint (legal : E.Legal history.1.state joint), joint who = choice.1 →
      ∀ target ∈ (E.step history.1.state ⟨joint, legal⟩).support, closed target) :
    ∃ final : E.History, E.terminal final.state ∧ closed final.state ∧ payoff final = best := by
  let law := (assessment.belief who site).bind fun history =>
    M.runBehavioralTerminalFrom ends assessment.strategy history.1
  have most : ∀ final ∈ law.support, payoff final ≤ best := by
    intro final reached
    obtain ⟨history, possible, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
    exact upper history possible final reached
  have least : best ≤ expect law payoff :=
    assessment.le_value_of_attains ends payoff site rational best alternative attained
  have sure := expect_eq_const_of_le_on_support law payoff best (payoffIntegrable_of_finite ..) most
    ((expect_le_const law payoff (payoffIntegrable_of_finite ..) best most).antisymm least)
  obtain ⟨final, reached, inside⟩ := M.runBehavioralTerminalFrom_exists_closed ends
    assessment.strategy who choice history.1 history.2 (running history) chosen closed step enters
  exact ⟨final, M.runBehavioralTerminalFrom_support_terminal ends _ _ final reached, inside,
    sure final ((PMF.mem_support_bind_iff _ _ _).mpr ⟨history, possible, reached⟩)⟩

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
