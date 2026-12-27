module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Protocol.BehavioralMixture
public import GameTheoryExtensions.Analysis.UtilityComparison
public import GameTheoryExtensions.Protocol.ContinuationHorizon

@[expose] public section

/-! # Local payoff bounds against unrestricted unilateral policies -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol

variable {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
  [E.FiniteMovers] (M : InformationModel E)

omit [DecidableEq Player] in
/-- Only the current laws determine one behavioral step. -/
theorem runBehavioralFrom_one_eq_of_current_laws
    {first second : Profile M.behavioralSignature} (history : E.History)
    (same : ∀ player, first player (M.infoOf player history.trace) =
      second player (M.infoOf player history.trace)) :
    M.runBehavioralFrom first 1 history = M.runBehavioralFrom second 1 history := by
  by_cases stopped : E.terminal history.state
  · rw [M.runBehavioralFrom_of_terminal _ _ stopped, M.runBehavioralFrom_of_terminal _ _ stopped]
  · rw [M.runBehavioralFrom_succ_of_not_terminal _ 0 stopped,
      M.runBehavioralFrom_succ_of_not_terminal _ 0 stopped,
      M.behavioralJoint_congr history.trace stopped same]
    rfl

variable [∀ player, DecidableEq (M.InfoState player)]

/-- A bounded potential certifies an upper payoff bound against every
unilateral policy. Check closure and expected drift for each legal move
at the current decision, and check the potential against the terminal payoff.
The region can include histories reached only by deviations. -/
structure UnilateralPayoffBound (profile : Profile M.behavioralSignature) (who : Player)
    (inside : E.History → Prop) (potential payoff : E.History → ℝ) (bound : ℝ) : Prop where
  bounded : ∀ history, |potential history| ≤ bound
  closed : ∀ history, inside history → ¬ E.terminal history.state →
    ∀ choice : M.Choice who (M.infoOf who history.trace),
      ∀ next ∈ (M.runBehavioralFrom (Profile.update profile who
        ((profile who).commit (M.infoOf who history.trace) choice)) 1 history).support, inside next
  drift : ∀ history, inside history → ¬ E.terminal history.state →
    ∀ choice : M.Choice who (M.infoOf who history.trace),
      expect (M.runBehavioralFrom (Profile.update profile who
        ((profile who).commit (M.infoOf who history.trace) choice)) 1 history) potential ≤
        potential history
  terminal : ∀ history, inside history → E.terminal history.state →
    payoff history ≤ potential history

/-- The local bound composes over all later requests, including requests that
respond to earlier observations. -/
theorem UnilateralPayoffBound.expect_terminal_le
    {profile : Profile M.behavioralSignature} {who : Player}
    {inside : E.History → Prop} {potential payoff : E.History → ℝ} {bound payoffBound : ℝ}
    (cert : M.UnilateralPayoffBound profile who inside potential payoff bound)
    (bounded : ∀ history, |payoff history| ≤ payoffBound)
    {fuel : Nat} (horizon : E.BoundedHorizon fuel)
    (alternative : M.BehavioralPolicy who) (start : E.History) (starts : inside start) :
    expect (M.runBehavioralTerminalFrom horizon.wellFoundedHistories
      (Profile.update profile who alternative) start) payoff ≤ potential start := by
  let deviated := Profile.update (sig := M.behavioralSignature) profile who alternative
  have integrable (law : PMF E.History) := payoffIntegrable_of_bounded law potential cert.bounded
  have step (history : E.History) (valid : inside history) :
      (∀ next ∈ (M.runBehavioralFrom deviated 1 history).support, inside next) ∧
      expect (M.runBehavioralFrom deviated 1 history) potential ≤ potential history := by
    by_cases stopped : E.terminal history.state
    · rw [M.runBehavioralFrom_of_terminal _ _ stopped, expect_pure]
      exact ⟨fun next member => ((PMF.mem_support_pure_iff _ _).mp member).symm ▸ valid, le_rfl⟩
    let info := M.infoOf who history.trace
    let law := alternative info
    have same : M.runBehavioralFrom deviated 1 history =
        M.runBehavioralFrom (Profile.update profile who ((profile who).withLaw info law))
          1 history := by
      apply M.runBehavioralFrom_one_eq_of_current_laws
      intro player
      by_cases deviator : player = who
      · subst player
        simp [deviated, law, info]
      · rw [show deviated player = profile player from Profile.update_of_ne _ _ deviator,
          Profile.update_of_ne _ _ deviator]
    let pureStep (choice : M.Choice who info) := M.runBehavioralFrom
      (Profile.update (sig := M.behavioralSignature) profile who
        ((profile who).commit info choice)) 1 history
    have mixture : M.runBehavioralFrom deviated 1 history = law.bind pureStep := by
      rw [same, M.runBehavioralFrom_succ_of_not_terminal _ 0 stopped,
        M.behavioralJoint_update_withLaw_eq_bind profile who (profile who) info law
          history.trace stopped rfl, PMF.bind_bind]
      apply bind_congr_on_support _
      intro choice _
      exact (M.runBehavioralFrom_succ_of_not_terminal _ 0 stopped).symm
    rw [mixture]
    constructor
    · intro next reached
      obtain ⟨choice, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
      exact cert.closed history valid stopped choice next member
    · exact expect_bind_le_constant_on_support _ _ _ _ (integrable _)
        (fun choice _ => cert.drift history valid stopped choice)
  have iterated (n : Nat) (history : E.History) (valid : inside history) :
      (∀ final ∈ (M.runBehavioralFrom deviated n history).support, inside final) ∧
      expect (M.runBehavioralFrom deviated n history) potential ≤ potential history := by
    induction n generalizing history with
    | zero =>
        change (∀ final ∈ (PMF.pure history).support, inside final) ∧
          expect (PMF.pure history) potential ≤ potential history
        rw [expect_pure]
        refine ⟨?_, le_rfl⟩
        intro final reached
        exact ((PMF.mem_support_pure_iff _ _).mp reached).symm ▸ valid
    | succ n ih =>
        rw [show n + 1 = 1 + n by omega, M.runBehavioralFrom_add]
        obtain ⟨closed, drift⟩ := step history valid
        constructor
        · intro final reached
          obtain ⟨next, first, rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
          exact (ih next (closed next first)).1 final rest
        · refine le_trans ?_ drift
          conv_rhs => rw [← PMF.bind_pure (M.runBehavioralFrom deviated 1 history)]
          exact expect_bind_mono_on_support _ _ _ potential (integrable _) (integrable _)
            (fun next first => by rw [expect_pure]; exact (ih next (closed next first)).2)
  let run := M.runBehavioralTerminalFrom horizon.wellFoundedHistories deviated start
  have result := iterated fuel start starts
  rw [← M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded
    horizon.wellFoundedHistories horizon] at result
  change expect run payoff ≤ potential start
  refine le_trans (expect_mono (μ := run) ?_ (payoffIntegrable_of_bounded _ _ bounded)
    (integrable _)) result.2
  intro final supported
  exact cert.terminal final (result.1 final supported)
    (M.runBehavioralTerminalFrom_support_terminal horizon.wellFoundedHistories deviated
      start final supported)

end GameTheory.Protocol.InformationModel
