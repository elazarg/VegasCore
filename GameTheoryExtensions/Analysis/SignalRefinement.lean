module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.IncentiveCone
public import GameTheory.Math.Probability.StatisticalDistance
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

variable {State : Type*}

/-- A binary reward in the unit interval can give opposite advantages of
half the statistical distance. The two actions pay an event indicator and
the midpoint of the two event probabilities. -/
theorem exists_binary_reward_gap (p q : PMF State) :
    ∃ reward : Bool → State → ℝ, (∀ b x, reward b x ∈ Set.Icc 0 1) ∧
      expect p (reward true) - expect p (reward false) = statisticalDistance p q / 2 ∧
      expect q (reward false) - expect q (reward true) = statisticalDistance p q / 2 := by
  classical
  let event := {x | (q x).toReal < (p x).toReal}
  let mass (r : PMF State) := (r.toOuterMeasure event).toReal
  let midpoint := (mass p + mass q) / 2
  have bound (r : PMF State) : mass r ∈ Set.Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using outerMeasure_le_one r event)⟩
  let reward (b : Bool) (x : State) : ℝ := if b then (if x ∈ event then 1 else 0) else midpoint
  refine ⟨reward, ?_, ?_⟩
  · intro b x
    cases b
    · change midpoint ∈ Set.Icc 0 1
      dsimp only [midpoint]
      constructor <;> linarith [(bound p).1, (bound p).2, (bound q).1, (bound q).2]
    · change (if x ∈ event then (1 : ℝ) else 0) ∈ Set.Icc 0 1
      split <;> simp
  · have gap : statisticalDistance p q = mass p - mass q :=
      statisticalDistance_eq_positive_event p q
    simp only [reward, Bool.false_eq_true, ↓reduceIte, expect_indicator, expect_constant, gap]
    dsimp only [midpoint, mass]
    constructor <;> ring

/-- For a suitable bounded binary decision, the smallest worst-case regret
of a single randomized policy under two beliefs is a quarter of their
statistical distance. The fair lottery attains the bound. -/
theorem exists_binary_reward_pooled_regret (p q : PMF State) :
    ∃ reward : Bool → State → ℝ, (∀ b x, reward b x ∈ Set.Icc 0 1) ∧
      ∀ error : ℝ, (∃ policy : PMF Bool, ∀ belief ∈ ({p, q} : Set (PMF State)), ∀ b,
        expect belief (reward b) ≤
          expect policy (fun action => expect belief (reward action)) + error) ↔
        statisticalDistance p q / 4 ≤ error := by
  obtain ⟨reward, bounded, first, second⟩ := exists_binary_reward_gap p q
  refine ⟨reward, bounded, fun error => ?_⟩
  constructor
  · rintro ⟨policy, works⟩
    have hp := works p (by simp) true
    have hq := works q (by simp) false
    have total (b : Bool) : expect p (reward b) + expect q (reward b) =
        expect p (reward true) + expect q (reward true) := by
      cases b <;> linarith
    have sum := add_le_add hp hq
    rw [add_add_add_comm, ← expect_add_of_finite] at sum
    simp_rw [total, expect_constant] at sum
    linarith
  · intro enough
    refine ⟨mix (1 / 2) (by norm_num) (by norm_num) (PMF.pure true) (PMF.pure false), ?_⟩
    intro belief member b
    rw [expect_mix_of_finite, expect_pure, expect_pure]
    rcases Set.mem_insert_iff.mp member with rfl | last
    · cases b <;> linarith [statisticalDistance_nonneg belief q]
    · obtain rfl := Set.mem_singleton_iff.mp last
      cases b <;> linarith [statisticalDistance_nonneg p belief]

/-- For a binary decision with unrestricted rewards on the state and action,
revealing a signal preserves all rewards for which the prescribed action is
optimal exactly when the signal leaves the state law unchanged. The conditional
laws may already be projected to the states that affect the model's rewards. -/
theorem binary_signal_preservation_iff [Finite State] (signals : PMF Signal)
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
    obtain ⟨reward, -, high, low⟩ := exists_binary_reward_gap (posterior signal) prior
    have positive := lt_of_le_of_ne (statisticalDistance_nonneg _ _)
      (Ne.symm (mt (statisticalDistance_eq_zero_iff (posterior signal) prior).mp changed))
    let utility (outcome : State × Bool) := reward outcome.2 outcome.1
    have source : ∀ action, (signalComparison signals law false (fun _ => action)).Holds
        utility := by
      intro action
      rw [holds_iff]
      change expect (signals.bind (fun seen => law seen action)) utility ≤
        expect (signals.bind (fun seen => law seen false)) utility
      rw [constantLaw, constantLaw]
      cases action
      · exact le_rfl
      · rw [expect_map, expect_map]
        exact (sub_nonneg.mp (le_trans (half_pos positive).le low.ge))
    have conditional := (all_signalComparisons_hold_iff signals law false utility).mp
      (preserves utility source) signal supported true
    have bound := (holds_iff _ _).mp conditional
    change expect ((posterior signal).map (fun state => (state, true))) utility ≤
      expect ((posterior signal).map (fun state => (state, false))) utility at bound
    rw [expect_map, expect_map] at bound
    exact (not_le_of_gt (sub_pos.mp ((half_pos positive).trans_eq high.symm))) bound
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
