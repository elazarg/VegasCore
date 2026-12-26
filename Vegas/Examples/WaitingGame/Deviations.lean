module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.WaitingGame.Continuations

@[expose] public section

/-! # Two arguments about deviations

If a player cannot gain by answering an early publication with its opening, then it answers each
early publication, and so the other player gets at most zero
(`Vegas.Examples.WaitingGame.answer_forces`). If a player cannot gain by waiting, and an early
publication brings it at most zero, then nobody publishes early
(`Vegas.Examples.WaitingGame.waiting_forces`).
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

variable {leaks : Leaks} {loss reward : ℝ} {deposit : Player → ℝ}

/-- Two policies of a player give the same runs if they agree on its turns in these runs. -/
theorem run_update {property : (app leaks).Control → Prop}
    (invariant : (app leaks).TurnInvariant (scheduler leaks) (fun _ _ _ => True) property)
    (players : Player → (app leaks).Policy) (who : Player) (first second : (app leaks).Policy)
    (remaining count : ℕ) (e : (app leaks).Execution)
    (valid : property ⟨remaining + count, none, e⟩)
    (same : ∀ left (e : (app leaks).Execution), remaining ≤ left → property ⟨left, some who, e⟩ →
      first (e.logs who) (e.observe (app leaks) who) =
        second (e.logs who) (e.observe (app leaks) who)) :
    run (Function.update players who first) count e =
      run (Function.update players who second) count e := by
  refine invariant.runRounds_congr _ _ (fun _ _ _ _ => trivial) remaining count e valid
    fun left p e late holds => ?_
  by_cases own : p = who
  · subst own
    rw [Function.update_self, Function.update_self]
    exact same left e late holds
  · rw [Function.update_of_ne own, Function.update_of_ne own]

/-- After the other player has published, the client `answer` plays `openFrom`. -/
theorem run_answer_published (players : Player → (app leaks).Policy) (who : Player) (t : ℕ)
    (policy : (app leaks).Policy) (count : ℕ) (e : (app leaks).Execution)
    (valid : OnSchedule ⟨count, none, e⟩) (other : Published e !who) :
    run (Function.update players who (answer who t policy)) count e =
      run (Function.update players who (openFrom who t)) count e := by
  obtain ⟨bit, known⟩ := other
  refine run_update (lasting (!who) (.success bit)) players who _ _ 0 count e
    ⟨by rwa [Nat.zero_add], known⟩ fun left e _ holds => ?_
  refine ite_eq_left ((seen e (!who) who).1.mpr ?_)
  rw [show result e.application.config (!who) = _ from holds.2]
  exact Option.some_ne_none _

/-- If the other player does not publish before the last block, the client `answer` changes
nothing. -/
theorem run_answer_quiet (players : Player → (app leaks).Policy) (who : Player) (t : ℕ)
    (count : ℕ) (e : (app leaks).Execution) (other : Quiet (!who) ⟨count, none, e⟩) :
    run (Function.update players who (answer who t (players who))) count e =
      run players count e := by
  conv_rhs => rw [← Function.update_eq_self who players]
  refine run_update (quiet !who) players who _ _ 0 count e (by rwa [Nat.zero_add])
    fun left e _ holds => ?_
  refine ite_eq_right ((seen e (!who) who).1.not.mpr (not_not.mpr (holds.none ?_)))
  have position := holds.schedule.acts who rfl
  cases who <;> rcases position with place | place <;> rw [place] <;> decide

/-- **A player that cannot gain by answering answers each early publication**, and the other one
gets at most zero by publishing early. -/
theorem answer_forces (positive : 0 < loss) (fair : ∀ who, 0 ≤ deposit who)
    (players : Player → (app leaks).Policy) {who : Player} {t : ℕ} (small : t ≤ 1)
    {before after : ℕ} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨after + before, none, e⟩)
    (idle : run (Function.update players who (answer who t (players who))) before e =
      run players before e)
    (ready : ∀ middle ∈ (run players before e).support, Clean who t ⟨after, none, middle⟩)
    (near : ∀ middle ∈ (run players before e).support, ¬ Published middle (!who) →
      Quiet (!who) ⟨after, none, middle⟩)
    (later : 4 ≤ after)
    (legal : ∀ f ∈ (run (Function.update players who (answer who t (players who)))
      (before + after) e).support, Legal f)
    (optimal : value loss reward deposit
        (Function.update players who (answer who t (players who))) (before + after) e who ≤
      value loss reward deposit players (before + after) e who) :
    ∀ middle ∈ (run players before e).support, Published middle (!who) →
      ∀ f ∈ (run players after middle).support,
        payoff leaks loss reward deposit ((app leaks).finished f) (!who) ≤ 0 := by
  let clever := Function.update players who (answer who t (players who))
  have schedule (middle) (reached : middle ∈ (run players before e).support) :
      OnSchedule ⟨after, none, middle⟩ := support_position valid reached
  have done (middle) (reached : middle ∈ (run players before e).support) (f)
      (continued : f ∈ (run players after middle).support) : OnSchedule ⟨0, none, f⟩ :=
    support_position (by rw [Nat.zero_add]; exact schedule middle reached) continued
  have low (middle) (reached : middle ∈ (run players before e).support)
      (other : Published middle !who) (f) (continued : f ∈ (run players after middle).support) :=
    payoff_nonpos (reward := reward) positive fair (done middle reached f continued)
      (other.run (by rw [Nat.zero_add]; exact schedule middle reached) continued)
  have zero (middle) (reached : middle ∈ (run players before e).support)
      (other : Published middle !who) :
      value loss reward deposit clever after middle who = 0 := by
    have same := run_answer_published players who t (players who) after middle
      (schedule middle reached) other
    unfold value
    rw [same]
    refine value_served small (Function.update_self ..)
      ⟨ready middle reached, other, fun late => ?_⟩ fun f continued => legal f ?_
    · have budget : after + middle.environmentRecall.length = 11 := (schedule middle reached).budget
      change 8 ≤ middle.environmentRecall.length at late
      omega
    · unfold run
      rw [ReactiveApplication.runRounds_add]
      refine (PMF.mem_support_bind_iff ..).mpr ⟨middle, ?_, ?_⟩
      · change middle ∈ (run clever before e).support
        rwa [idle]
      · change f ∈ (run clever after middle).support
        rwa [same]
  have below (middle) (reached : middle ∈ (run players before e).support) :
      value loss reward deposit players after middle who ≤
        value loss reward deposit clever after middle who := by
    by_cases other : Published middle !who
    · rw [zero middle reached other]
      exact expect_le_const _ _ (integrable _ who) 0 fun f continued =>
        (low middle reached other f continued).1
    · unfold value
      rw [run_answer_quiet players who t after middle (near middle reached other)]
  obtain ⟨_, bounded⟩ := value_bounded (leaks := leaks) loss reward deposit players after who
  obtain ⟨_, bounded'⟩ := value_bounded (leaks := leaks) loss reward deposit clever after who
  intro middle reached other f continued
  have level : value loss reward deposit players after middle who = 0 := by
    refine le_antisymm ((below middle reached).trans (zero middle reached other).le) ?_
    by_contra negative
    have strict := expect_lt_of_mem_support (μ := run players before e)
      (payoffIntegrable_of_bounded _ _ bounded) (payoffIntegrable_of_bounded _ _ bounded')
      below middle reached ((not_le.mp negative).trans_le (zero middle reached other).ge)
    rw [value_add, value_add, idle] at optimal
    exact absurd optimal (not_le.mpr strict)
  have nothing := expect_eq_const_of_le_on_support _ _ 0 (integrable (loss := loss)
    (reward := reward) (deposit := deposit) (run players after middle) who)
    (fun f continued => (low middle reached other f continued).1) level f continued
  have own := (low middle reached other f continued).2 nothing
  exact (payoff_nonpos (reward := reward) positive fair (done middle reached f continued)
    (by rwa [Bool.not_not])).1

/-- **A player that cannot gain by waiting makes everybody wait**, if an early publication brings
it at most zero. -/
theorem waiting_forces (ordered : loss < reward) (players : Player → (app leaks).Policy)
    {who : Player} {before after : ℕ} {e : (app leaks).Execution}
    (early : 4 ≤ after ∧ after ≤ 7) (valid : OnSchedule ⟨after + before, none, e⟩)
    (positive : 0 < loss) (fair : ∀ who, 0 ≤ deposit who)
    (optimal : lateValue loss reward ≤ value loss reward deposit players (before + after) e who)
    (useless : ∀ middle ∈ (run players before e).support, (∃ p, Published middle p) →
      ∀ f ∈ (run players after middle).support,
        payoff leaks loss reward deposit ((app leaks).finished f) who ≤ 0) :
    ∀ middle ∈ (run players before e).support, ∀ p, Quiet p ⟨after, none, middle⟩ := by
  have gain : 0 < lateValue loss reward := by unfold lateValue; linarith
  have still (middle) (reached : middle ∈ (run players before e).support)
      (nobody : ¬ ∃ p, Published middle p) (p : Player) : Quiet p ⟨after, none, middle⟩ := by
    have schedule : OnSchedule ⟨after, none, middle⟩ := support_position valid reached
    have budget : after + middle.environmentRecall.length = 11 := schedule.budget
    have near : first p ≤ 4 := by cases p <;> decide
    exact quiet_of_unpublished schedule (near.trans (by omega)) (by omega)
      fun published => nobody ⟨p, published⟩
  obtain ⟨_, bounded⟩ := value_bounded (leaks := leaks) loss reward deposit players after who
  have bound (middle) (reached : middle ∈ (run players before e).support) :
      value loss reward deposit players after middle who ≤ lateValue loss reward := by
    by_cases somebody : ∃ p, Published middle p
    · exact (expect_le_const _ _ (integrable _ who) 0 (useless middle reached somebody)).trans
        gain.le
    · obtain ⟨count, rfl⟩ := Nat.exists_eq_add_of_le early.1
      rw [Nat.add_comm 4 count]
      exact value_le positive ordered.le fair players (still middle reached somebody) who
  intro middle reached
  refine still middle reached fun somebody => ?_
  rw [value_add] at optimal
  have level := le_antisymm (expect_le_const _ _ (payoffIntegrable_of_bounded _ _ bounded) _ bound)
    optimal
  have all := expect_eq_const_of_le_on_support _ _ _ (payoffIntegrable_of_bounded _ _ bounded)
    bound level middle reached
  have none_ : value loss reward deposit players after middle who ≤ 0 :=
    expect_le_const _ _ (integrable _ who) 0 (useless middle reached somebody)
  linarith

end Vegas.Examples.WaitingGame
