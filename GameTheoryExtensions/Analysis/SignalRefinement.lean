module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.IncentiveCone
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # Incentive effects of revealing an additional signal

The continuation law may depend on the signal whether or not the decision
maker sees it. Revealing the signal changes the available alternatives from
constant decisions to signal-dependent decisions. Changing the decision only
on one signal scales its conditional incentive comparison by the probability
of that signal. This identifies exactly when the extra signal creates a new
profitable decision for the prescribed action. Belief consistency in an
enclosing game is a separate condition.
-/

noncomputable section

namespace GameTheory.IncentiveComparison

open Math.Probability

variable {Signal Action Outcome : Type*}

/-- Compare a prescribed decision to one that can depend on the observed signal.
The kernel can be a terminal continuation law conditional on that signal. -/
def signalComparison (signals : PMF Signal) (law : Signal → Action → PMF Outcome)
    (prescribed : Action) (alternative : Signal → Action) : IncentiveComparison Outcome :=
  ⟨signals.bind (fun signal => law signal prescribed),
    signals.bind (fun signal => law signal (alternative signal))⟩

section FiniteOutcome

variable [Finite Outcome]
  (signals : PMF Signal) (law : Signal → Action → PMF Outcome) (prescribed : Action)

/-- A one-signal policy switch earns the conditional gain times the signal's
probability. This identity requires no bound on how rare the signal may be. -/
theorem signalComparison_update_gain [DecidableEq Signal] (utility : Outcome → ℝ)
    (signal : Signal) (action : Action) :
    let comparison := signalComparison signals law prescribed
      (Function.update (fun _ => prescribed) signal action)
    expect comparison.alternative utility - expect comparison.prescribed utility =
      (signals signal).toReal *
        (expect (law signal action) utility - expect (law signal prescribed) utility) := by
  let alternative := Function.update (fun _ => prescribed) signal action
  change expect (signals.bind (fun seen => law seen (alternative seen))) utility -
    expect (signals.bind (fun seen => law seen prescribed)) utility = _
  rw [expect_bind_of_finite, expect_bind_of_finite, ← expect_sub
    (payoffIntegrable_bind_conditionalExpectation signals _ _ (payoffIntegrable_of_finite _ _))
    (payoffIntegrable_bind_conditionalExpectation signals _ _ (payoffIntegrable_of_finite _ _))]
  rw [← expect_ite_eq signals signal]
  apply congrArg (expect signals)
  funext seen
  by_cases same : signal = seen
  · subst seen
    simp [alternative]
  · simp [alternative, same, Function.update_of_ne (Ne.symm same)]

/-- Conditional optimality on the support is equivalent to optimality before
observing the signal against all signal-dependent alternatives. -/
theorem all_signalComparisons_hold_iff (utility : Outcome → ℝ) :
    (∀ alternative, (signalComparison signals law prescribed alternative).Holds utility) ↔
      ∀ signal ∈ signals.support, ∀ action,
        (IncentiveComparison.mk (law signal prescribed) (law signal action)).Holds utility := by
  classical
  let _ : Fintype Outcome := Fintype.ofFinite _
  simp only [holds_iff, signalComparison]
  constructor
  · intro optimal signal supported action
    by_contra! profitable
    let alternative := Function.update (fun _ => prescribed) signal action
    have gain := signalComparison_update_gain signals law prescribed utility signal action
    have positive := ENNReal.toReal_pos ((signals.mem_support_iff signal).mp supported)
      (signals.apply_ne_top signal)
    have improves := mul_pos positive (sub_pos.mpr profitable)
    change expect (signals.bind (fun seen => law seen (alternative seen))) utility -
      expect (signals.bind (fun seen => law seen prescribed)) utility = _ at gain
    linarith [optimal alternative]
  · intro optimal alternative
    exact expect_bind_mono_on_support signals _ _ utility
      (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
      (fun signal supported => optimal signal supported (alternative signal))

/-- Pure conditional alternatives suffice even when the prescribed decision
and every signal-dependent alternative may randomize. -/
theorem all_randomizedSignalComparisons_hold_iff (prescribedLaw : PMF Action)
    (utility : Outcome → ℝ) :
    (∀ alternative, (signalComparison signals (fun signal decision =>
      decision.bind (law signal)) prescribedLaw alternative).Holds utility) ↔
      ∀ signal ∈ signals.support, ∀ action,
        (IncentiveComparison.mk (prescribedLaw.bind (law signal)) (law signal action)).Holds
          utility := by
  let _ : Fintype Outcome := Fintype.ofFinite _
  rw [all_signalComparisons_hold_iff]
  simp only [holds_iff]
  constructor
  · intro optimal signal supported action
    simpa only [PMF.pure_bind] using optimal signal supported (PMF.pure action)
  · intro optimal signal supported decision
    exact expect_bind_le_of_forall_on_support decision (law signal) utility
      (payoffIntegrable_of_finite _ _) _ (fun action _ => optimal signal supported action)

end FiniteOutcome

section FintypeOutcome

variable [Fintype Outcome]
  (signals : PMF Signal) (law : Signal → Action → PMF Outcome) (prescribed : Action)

/-- For all utilities, a new signal preserves the prescribed decision exactly
when every supported conditional comparison is implied by the comparisons
with constant alternatives. The cone can use all constant alternatives. -/
theorem signalComparisons_preservation_iff_cone :
    (∀ utility : Outcome → ℝ,
      (∀ action, (signalComparison signals law prescribed (fun _ => action)).Holds utility) →
      ∀ alternative, (signalComparison signals law prescribed alternative).Holds utility) ↔
      ∀ signal ∈ signals.support, ∀ action,
        (IncentiveComparison.mk (law signal prescribed) (law signal action)).difference ∈
          cone (fun other => signalComparison signals law prescribed (fun _ => other)) := by
  constructor
  · intro preserves signal supported action
    apply (mem_cone_iff _ _).mpr
    intro utility optimal
    exact (all_signalComparisons_hold_iff signals law prescribed utility).mp
      (preserves utility optimal) signal supported action
  · intro included utility optimal
    apply (all_signalComparisons_hold_iff signals law prescribed utility).mpr
    intro signal supported action
    exact (mem_cone_iff _ _).mp (included signal supported action) utility optimal

/-- A failed local inclusion produces both a separating utility and an
explicit policy changing the prescribed decision at just that signal. -/
theorem signalComparisons_separating_utility
    (signal : Signal) (supported : signal ∈ signals.support) (action : Action)
    (outside : (IncentiveComparison.mk (law signal prescribed) (law signal action)).difference ∉
      cone (fun other => signalComparison signals law prescribed (fun _ => other))) :
    ∃ utility : Outcome → ℝ,
      (∀ other, (signalComparison signals law prescribed (fun _ => other)).Holds utility) ∧
      ∃ alternative : Signal → Action,
        (∀ seen, seen ≠ signal → alternative seen = prescribed) ∧
        expect (signalComparison signals law prescribed alternative).prescribed utility <
          expect (signalComparison signals law prescribed alternative).alternative utility := by
  classical
  obtain ⟨utility, optimal, gain⟩ := separating_utility _ _ outside
  let alternative := Function.update (fun _ => prescribed) signal action
  refine ⟨utility, optimal, alternative, fun seen different => Function.update_of_ne different ..,
    ?_⟩
  have equal := signalComparison_update_gain signals law prescribed utility signal action
  have positive := ENNReal.toReal_pos ((signals.mem_support_iff signal).mp supported)
      (signals.apply_ne_top signal)
  have improves := mul_pos positive (sub_pos.mpr gain)
  change expect (signalComparison signals law prescribed alternative).alternative utility -
    expect (signalComparison signals law prescribed alternative).prescribed utility = _ at equal
  rw [← equal] at improves
  exact sub_pos.mp improves

end FintypeOutcome

section BinaryDecision

variable {State : Type*} [Finite State]

/-- A change in the belief on payoff states can reverse a strict binary
decision when state-dependent rewards are unrestricted. The reward can use
only one event of the state space and one constant. -/
theorem exists_binary_reward_strict_reversal (prior posterior : PMF State)
    (changed : posterior ≠ prior) :
    ∃ (utility : State × Bool → ℝ),
      expect (prior.map (fun state => (state, true))) utility <
        expect (prior.map (fun state => (state, false))) utility ∧
      expect (posterior.map (fun state => (state, false))) utility <
        expect (posterior.map (fun state => (state, true))) utility := by
  classical
  have unequal : ∃ state, (posterior state).toReal ≠ (prior state).toReal := by
    by_contra! equal
    apply changed
    ext state
    exact (ENNReal.toReal_eq_toReal_iff' (posterior.apply_ne_top state)
      (prior.apply_ne_top state)).mp (equal state)
  obtain ⟨event, different⟩ := unequal
  let midpoint := ((prior event).toReal + (posterior event).toReal) / 2
  let sign : ℝ := if (prior event).toReal < (posterior event).toReal then 1 else -1
  let utility (outcome : State × Bool) : ℝ :=
    if outcome.2 then (if event = outcome.1 then sign else 0) - midpoint * sign else 0
  have baseline (belief : PMF State) :
      expect (belief.map (fun state => (state, false))) utility = 0 := by
    rw [expect_map]
    simp [utility, Function.comp_def, expect_zero]
  have alternative (belief : PMF State) :
      expect (belief.map (fun state => (state, true))) utility =
        ((belief event).toReal - midpoint) * sign := by
    rw [expect_map]
    change expect belief (fun state => (if event = state then sign else 0) - midpoint * sign) = _
    rw [expect_sub (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _),
      expect_ite_eq, expect_constant]
    ring
  refine ⟨utility, ?_⟩
  rw [alternative, baseline, baseline, alternative]
  by_cases rises : (prior event).toReal < (posterior event).toReal
  · simp only [sign, rises, ↓reduceIte, mul_one]
    dsimp [midpoint]
    constructor <;> linarith
  · have falls := lt_of_le_of_ne (le_of_not_gt rises) different
    simp only [sign, rises, ↓reduceIte, mul_neg, mul_one]
    dsimp [midpoint]
    constructor <;> linarith

/-- For a binary decision with unrestricted rewards on the state and action,
revealing a signal preserves all rewards for which the prescribed action is
optimal exactly when the signal leaves the state law unchanged. The conditional
laws may already be projected to the states that affect the model's rewards. -/
theorem binary_signal_preservation_iff (signals : PMF Signal)
    (posterior : Signal → PMF State) :
    let law := fun signal (action : Bool) => (posterior signal).map (fun state => (state, action))
    (∀ utility : State × Bool → ℝ,
      (∀ action, (signalComparison signals law false (fun _ => action)).Holds utility) →
      ∀ alternative, (signalComparison signals law false alternative).Holds utility) ↔
      ∀ signal ∈ signals.support, posterior signal = signals.bind posterior := by
  classical
  let _ : Fintype State := Fintype.ofFinite _
  let law := fun signal (action : Bool) => (posterior signal).map (fun state => (state, action))
  let prior := signals.bind posterior
  change (∀ utility, (∀ action, (signalComparison signals law false (fun _ => action)).Holds
    utility) → ∀ alternative, (signalComparison signals law false alternative).Holds utility) ↔
      ∀ signal ∈ signals.support, posterior signal = prior
  have constantLaw (action : Bool) :
      (signals.bind (fun signal => law signal action)) = prior.map (fun state => (state, action)) :=
    (PMF.map_bind _ _ _).symm
  constructor
  · intro preserves signal supported
    by_contra changed
    obtain ⟨utility, wasWorse, becomesBetter⟩ :=
      exists_binary_reward_strict_reversal prior (posterior signal) changed
    have source : ∀ action, (signalComparison signals law false (fun _ => action)).Holds
        utility := by
      intro action
      rw [holds_iff]
      change expect (signals.bind (fun seen => law seen action)) utility ≤
        expect (signals.bind (fun seen => law seen false)) utility
      rw [constantLaw, constantLaw]
      cases action
      · exact le_rfl
      · exact wasWorse.le
    have conditional := (all_signalComparisons_hold_iff signals law false utility).mp
      (preserves utility source) signal supported true
    exact (not_le_of_gt becomesBetter) ((holds_iff _ _).mp conditional)
  · intro unchanged utility source
    apply (all_signalComparisons_hold_iff signals law false utility).mpr
    intro signal supported action
    have bound := (holds_iff _ _).mp (source action)
    change expect (signals.bind (fun seen => law seen action)) utility ≤
      expect (signals.bind (fun seen => law seen false)) utility at bound
    rw [constantLaw, constantLaw] at bound
    rw [holds_iff]
    change expect ((posterior signal).map (fun state => (state, action))) utility ≤
      expect ((posterior signal).map (fun state => (state, false))) utility
    rwa [unchanged signal supported]

end BinaryDecision
end GameTheory.IncentiveComparison
