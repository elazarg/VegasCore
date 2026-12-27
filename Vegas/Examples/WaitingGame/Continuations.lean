module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.WaitingGame.Phases

@[expose] public section

/-! # What the players can expect

Once a player has published, the other one can expect at most zero
(`Vegas.Examples.WaitingGame.payoff_nonpos`), and it gets zero by opening at its next turn
(`Vegas.Examples.WaitingGame.value_served`). If nobody has published before the last block, both
compete for one place, and each of them can expect at most half the difference between the reward
and the loss (`Vegas.Examples.WaitingGame.value_le`). A player gets this value by opening at its
second turn (`Vegas.Examples.WaitingGame.value_late`).
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

variable {leaks : Leaks}

/-- The executions after a number of further commands. -/
abbrev run (players : Player → (app leaks).Policy) (count : ℕ) (e : (app leaks).Execution) :
    PMF (app leaks).Execution := (app leaks).runRounds (scheduler leaks) players count e

/-- What a player expects from an execution on, with a number of commands left. -/
def value (loss reward : ℝ) (deposit : Player → ℝ) (players : Player → (app leaks).Policy)
    (count : ℕ) (e : (app leaks).Execution) (who : Player) : ℝ :=
  expect (run players count e) fun f =>
    payoff leaks loss reward deposit ((app leaks).finished f) who

/-- What a player expects if both compete for the last place. -/
def lateValue (loss reward : ℝ) : ℝ := (reward - loss) / 2

variable {loss reward : ℝ} {deposit : Player → ℝ} {players : Player → (app leaks).Policy}

theorem integrable (law : PMF (app leaks).Execution) (who : Player) :
    PayoffIntegrable law fun f => payoff leaks loss reward deposit ((app leaks).finished f) who :=
  have ⟨_, bound⟩ := payoff_bounded (leaks := leaks) loss reward deposit who
  payoffIntegrable_of_bounded _ _ fun _ => bound _

theorem value_bounded (loss reward : ℝ) (deposit : Player → ℝ)
    (players : Player → (app leaks).Policy) (count : ℕ) (who : Player) :
    ∃ bound, ∀ e, |value loss reward deposit players count e who| ≤ bound := by
  obtain ⟨bound, bounded⟩ := payoff_bounded (leaks := leaks) loss reward deposit who
  exact ⟨bound, fun e => expect_abs_le_of_bounded_on_support fun f _ => bounded _⟩

theorem value_add (first second : ℕ) (e : (app leaks).Execution) (who : Player) :
    value loss reward deposit players (first + second) e who =
      expect (run players first e) fun middle =>
        value loss reward deposit players second middle who := by
  obtain ⟨_, bound⟩ := payoff_bounded (leaks := leaks) loss reward deposit who
  unfold value run
  rw [ReactiveApplication.runRounds_add]
  exact expect_bind_tower_bounded _ _ _ fun f => bound _

/-! ## Completed executions -/

theorem published_or_failed {e : (app leaks).Execution} (done : OnSchedule ⟨0, none, e⟩)
    (who : Player) : Published e who ∨ result e.application.config who = some .failure := by
  have finished : e.environmentRecall.length = 11 := by
    have budget : 0 + e.environmentRecall.length = horizon := done.budget
    exact (Nat.zero_add _).symm.trans budget
  have over := done.over who (by
    change lastCall who ≤ e.environmentRecall.length
    rw [finished]
    cases who <;> decide)
  obtain ⟨value, known⟩ := Option.ne_none_iff_exists'.mp over
  cases value with
  | failure => exact .inr known
  | success bit => exact .inl ⟨bit, known⟩

theorem results_exist {e : (app leaks).Execution} (done : OnSchedule ⟨0, none, e⟩) :
    ∃ value : Player → PublicationResult Bool, ∀ who,
      result e.application.config who = some (value who) := by
  have each (who : Player) : ∃ value : PublicationResult Bool,
      result e.application.config who = some value :=
    (published_or_failed done who).elim (fun ⟨_, known⟩ => ⟨_, known⟩) fun known => ⟨_, known⟩
  exact Classical.skolem.mp each

/-- **Once a player has published, the other one gets at most zero**, and it loses something
unless it publishes, too. -/
theorem payoff_nonpos (positive : 0 < loss) (fair : ∀ who, 0 ≤ deposit who)
    {e : (app leaks).Execution} (done : OnSchedule ⟨0, none, e⟩) {who : Player}
    (other : Published e !who) :
    payoff leaks loss reward deposit ((app leaks).finished e) who ≤ 0 ∧
      (payoff leaks loss reward deposit ((app leaks).finished e) who = 0 → Published e who) := by
  obtain ⟨value, known⟩ := results_exist done
  have bound := payoff_le (loss := loss) (reward := reward) fair e value known who
  obtain ⟨bit, success⟩ := other
  have theirs : value (!who) = .success bit := Option.some.inj ((known _).symm.trans success)
  rw [theirs] at bound
  rcases published_or_failed done who with own | failed
  · obtain ⟨mine, good⟩ := own
    rw [show value who = .success mine from Option.some.inj ((known _).symm.trans good)] at bound
    exact ⟨bound, fun _ => ⟨mine, good⟩⟩
  · rw [show value who = .failure from Option.some.inj ((known _).symm.trans failed)] at bound
    have lost : payoff leaks loss reward deposit ((app leaks).finished e) who ≤ -loss := bound
    exact ⟨by linarith, fun zero => absurd zero (by linarith)⟩

/-! ## The last block -/

theorem support_position {players : Player → (app leaks).Policy} {remaining count : ℕ}
    {e next : (app leaks).Execution} (valid : OnSchedule ⟨remaining + count, none, e⟩)
    (reached : next ∈ (run players count e).support) : OnSchedule ⟨remaining, none, next⟩ :=
  onSchedule.runRounds players (fun _ _ _ _ => trivial) remaining count e next valid reached

theorem Published.run {players : Player → (app leaks).Policy} {remaining count : ℕ}
    {e next : (app leaks).Execution} {who : Player} (published : Published e who)
    (valid : OnSchedule ⟨remaining + count, none, e⟩)
    (reached : next ∈ (WaitingGame.run players count e).support) : Published next who :=
  published.imp fun bit known => ((lasting who (.success bit)).runRounds players
    (fun _ _ _ _ => trivial) remaining count e next ⟨valid, known⟩ reached).2

/-- The continuation in which the last block takes a packet of the given player. -/
def lastFor (players : Player → (app leaks).Policy) (e : (app leaks).Execution) (who : Player) :
    PMF (app leaks).Execution :=
  ((app leaks).dispatch players
      ((app leaks).includeLatest who (e.observeEnvironment (app leaks))) e).bind
    (run players 3)

/-- Nobody has published before the last block. -/
structure Undecided (e : (app leaks).Execution) : Prop where
  schedule : OnSchedule ⟨4, none, e⟩
  results : ∀ who, result e.application.config who = none

theorem Undecided.position {e : (app leaks).Execution} (undecided : Undecided e) :
    e.environmentRecall.length = 7 := by
  have budget : 4 + e.environmentRecall.length = 11 := undecided.schedule.budget
  omega

theorem Undecided.run_eq {e : (app leaks).Execution} (undecided : Undecided e)
    (players : Player → (app leaks).Policy) :
    run players 4 e = mix (1 / 2) (by norm_num) (by norm_num) (lastFor players e alice)
      (lastFor players e bob) := by
  change ((scheduler leaks e.environmentRecall (e.observeEnvironment (app leaks))).bind
    fun cmd => (app leaks).dispatch players cmd e).bind (run players 3) = _
  rw [scheduler_last undecided.position, lastPlace_fair undecided.results, PMF.bind_map,
    PMF.bind_bind, mix_bind, PMF.pure_bind, PMF.pure_bind]
  rfl

theorem Undecided.chosen {e : (app leaks).Execution} (undecided : Undecided e) (who : Player) :
    (app leaks).includeLatest who (e.observeEnvironment (app leaks)) ∈
      (scheduler leaks e.environmentRecall (e.observeEnvironment (app leaks))).support := by
  rw [scheduler_last undecided.position, lastPlace_fair undecided.results]
  refine (PMF.mem_support_map_iff ..).mpr ⟨who, ?_, rfl⟩
  cases who
  · exact mem_support_mix_left _ _ _ (by norm_num) ((PMF.mem_support_pure_iff _ _).mpr rfl)
  · exact mem_support_mix_right _ _ _ (by norm_num) ((PMF.mem_support_pure_iff _ _).mpr rfl)

theorem lastFor_step {e f : (app leaks).Execution} (undecided : Undecided e) (who : Player)
    (reached : f ∈ (lastFor players e who).support) :
    ∃ middle, middle ∈ (e.environmentStep (app leaks)
        ((app leaks).includeLatest who (e.observeEnvironment (app leaks)))).support ∧
      OnSchedule ⟨3, none, middle⟩ ∧ f ∈ (run players 3 middle).support := by
  obtain ⟨middle, moved, continued⟩ := (PMF.mem_support_bind_iff ..).mp reached
  refine ⟨middle, ?_, onSchedule.dispatch players (fun _ _ _ _ => trivial) 3 _ e middle
    undecided.schedule (undecided.chosen who) moved, continued⟩
  unfold ReactiveApplication.dispatch at moved
  rw [(includeLatest_passive who (e.observeEnvironment (app leaks))).2.1] at moved
  obtain ⟨_, reached, same⟩ := (PMF.mem_support_bind_iff ..).mp moved
  cases (PMF.mem_support_pure_iff _ _).mp same
  exact reached

/-- **The last block has one place**: the other player gets a failure. -/
theorem lastFor_other {e f : (app leaks).Execution} (undecided : Undecided e) (who : Player)
    (reached : f ∈ (lastFor players e who).support) :
    OnSchedule ⟨0, none, f⟩ ∧ result f.application.config (!who) = some .failure := by
  obtain ⟨middle, stepped, schedule, continued⟩ := lastFor_step undecided who reached
  have done := support_position (remaining := 0) schedule continued
  obtain ⟨ordinary, _, _, owner⟩ :=
    includeLatest_passive who (e.observeEnvironment (app leaks))
  have moves := ordinary_moves undecided.schedule.kept undecided.schedule.sent ordinary stepped
  have open_ : result middle.application.config (!who) = none := by
    rcases moves.results !who with same | ⟨_, _, _, serial, command⟩
    · exact same.trans (undecided.results _)
    · exact absurd (owner _ serial command) (by cases who <;> decide)
  have position : 8 ≤ middle.environmentRecall.length := by
    have budget : 3 + middle.environmentRecall.length = 11 := schedule.budget
    omega
  have last := ((disqualified !who).runRounds players (fun _ _ _ _ => trivial) 0 3 middle f
    ⟨schedule, position, .inl open_⟩ continued).2.2
  refine ⟨done, last.resolve_left fun missing => ?_⟩
  rcases published_or_failed done !who with ⟨_, known⟩ | known <;> cases missing.symm.trans known

/-- What a completed execution pays if one player surely fails. -/
theorem payoff_other_failed (fair : ∀ who, 0 ≤ deposit who) (ordered : loss ≤ reward)
    (positive : 0 < loss) {e : (app leaks).Execution} (done : OnSchedule ⟨0, none, e⟩)
    {failed : Player} (failure : result e.application.config failed = some .failure)
    (who : Player) :
    payoff leaks loss reward deposit ((app leaks).finished e) who ≤
      if who = failed then -loss else reward := by
  obtain ⟨value, known⟩ := results_exist done
  have bound := payoff_le (loss := loss) (reward := reward) fair e value known who
  have theirs : value failed = .failure := Option.some.inj ((known _).symm.trans failure)
  split
  · next same => subst same; rw [theirs] at bound; exact bound
  · next different =>
      have other : (!who) = failed := by cases who <;> cases failed <;> simp_all
      rw [other, theirs] at bound
      refine bound.trans ?_
      cases value who
      · change -loss ≤ reward
        linarith
      · exact le_refl reward

theorem Undecided.value_eq {e : (app leaks).Execution} (undecided : Undecided e)
    (players : Player → (app leaks).Policy) (who : Player) :
    value loss reward deposit players 4 e who =
      1 / 2 * expect (lastFor players e who)
        (fun f => payoff leaks loss reward deposit ((app leaks).finished f) who) +
      1 / 2 * expect (lastFor players e !who)
        (fun f => payoff leaks loss reward deposit ((app leaks).finished f) who) := by
  unfold value
  rw [undecided.run_eq players, expect_mix _ _ _ _ _ _ (integrable _ who) (integrable _ who)]
  cases who
  · norm_num
  · change _ = 1 / 2 * expect (lastFor players e bob) _ + 1 / 2 * expect (lastFor players e alice) _
    rw [add_comm]
    norm_num

/-- **Before the last block each player can expect at most half of the difference.** -/
theorem Undecided.value_le {e : (app leaks).Execution} (undecided : Undecided e)
    (positive : 0 < loss) (ordered : loss ≤ reward) (fair : ∀ who, 0 ≤ deposit who)
    (players : Player → (app leaks).Policy) (who : Player) :
    value loss reward deposit players 4 e who ≤ lateValue loss reward := by
  rw [undecided.value_eq players who]
  have mine := expect_le_const _ _ (integrable (loss := loss) (reward := reward)
    (deposit := deposit) (lastFor players e who) who) reward fun f reached => by
      obtain ⟨done, failure⟩ := lastFor_other undecided who reached
      have bound := payoff_other_failed fair ordered positive done failure who
      rwa [ite_eq_right (by cases who <;> decide)] at bound
  have theirs := expect_le_const _ _ (integrable (loss := loss) (reward := reward)
    (deposit := deposit) (lastFor players e !who) who) (-loss) fun f reached => by
      obtain ⟨done, failure⟩ := lastFor_other undecided (!who) reached
      have bound := payoff_other_failed fair ordered positive done failure who
      rwa [ite_eq_left (Bool.not_not who).symm] at bound
  unfold lateValue
  linarith

/-- The histories in which an execution can end. -/
abbrev Legal (e : (app leaks).Execution) : Prop :=
  Nonempty (((app leaks).protocol (initial leaks) horizon (scheduler leaks)).Trace
    ((app leaks).finished e))

/-- A client `openFrom` plays its turns as described. -/
theorem playsOpenFrom {who : Player} {t : ℕ} (honest : players who = openFrom who t)
    (p : Player) (e : (app leaks).Execution) (action : (app leaks).Action)
    (follows : (app leaks).Follows players p e action) : PlaysOpenFrom who t p e action := by
  intro same
  subst same
  unfold ReactiveApplication.Follows at follows
  rw [honest] at follows
  exact (PMF.mem_support_pure_iff _ _).mp follows

/-- **A player whose opening waits for the last block gets exactly half of the difference.** -/
theorem Undecided.value_late {e : (app leaks).Execution} (undecided : Undecided e) {who : Player}
    (honest : players who = openFrom who 1) (clean : Clean who 1 ⟨4, none, e⟩)
    (legal : ∀ f ∈ (run players 4 e).support, Legal f) :
    value loss reward deposit players 4 e who = lateValue loss reward := by
  have within := playsOpenFrom honest
  have tried : ¬ Untried e who := clean.sent (by
    have turn : (e.logs who).length + 0 = turns who e.environmentRecall.length :=
      undecided.schedule.turn who
    rw [undecided.position] at turn
    have twice : turns who 7 = 2 := by cases who <;> rfl
    change 1 < (e.logs who).length
    omega)
  have supported (p : Player) (f : (app leaks).Execution)
      (reached : f ∈ (lastFor players e p).support) : f ∈ (run players 4 e).support := by
    rw [undecided.run_eq players]
    cases p
    · exact mem_support_mix_left _ _ _ (by norm_num) reached
    · exact mem_support_mix_right _ _ _ (by norm_num) reached
  have exact_ (f : (app leaks).Execution) (reached : f ∈ (run players 4 e).support)
      (result_ : Player → PublicationResult Bool)
      (known : ∀ p, result f.application.config p = some (result_ p)) :
      payoff leaks loss reward deposit ((app leaks).finished f) who =
        worth loss reward (result_ who) (result_ !who) := by
    have last := (Vegas.Examples.WaitingGame.clean who 1).runRounds players within 0 4 e f clean
      reached
    obtain ⟨trace⟩ := legal f reached
    rw [payoff_eq loss reward deposit f result_ known who, last.no_charge trace, zero_mul,
      sub_zero]
  rw [undecided.value_eq players who]
  have mine := expect_congr_on_support (μ := lastFor players e who)
    (f := fun f => payoff leaks loss reward deposit ((app leaks).finished f) who)
    (g := fun _ => reward) fun f reached => by
      obtain ⟨done, failure⟩ := lastFor_other undecided who reached
      obtain ⟨result_, known⟩ := results_exist done
      have own : Published f who := by
        obtain ⟨_, stepped, schedule, continued⟩ := lastFor_step undecided who reached
        exact (place_opening clean tried undecided.position.le stepped).run (remaining := 0)
          schedule continued
      obtain ⟨bit, success⟩ := own
      rw [exact_ f (supported who f reached) result_ known,
        show result_ who = .success bit from Option.some.inj ((known _).symm.trans success),
        show result_ (!who) = .failure from Option.some.inj ((known _).symm.trans failure)]
      rfl
  have theirs := expect_congr_on_support (μ := lastFor players e !who)
    (f := fun f => payoff leaks loss reward deposit ((app leaks).finished f) who)
    (g := fun _ => -loss) fun f reached => by
      obtain ⟨done, failure⟩ := lastFor_other undecided (!who) reached
      rw [Bool.not_not] at failure
      obtain ⟨result_, known⟩ := results_exist done
      rw [exact_ f (supported _ f reached) result_ known,
        show result_ who = .failure from Option.some.inj ((known _).symm.trans failure)]
      rfl
  rw [mine, theirs, expect_constant, expect_constant]
  unfold lateValue
  ring

/-! ## Before the last block -/

/-- As long as nobody has published, each player can expect at most half of the difference. -/
theorem value_le (positive : 0 < loss) (ordered : loss ≤ reward) (fair : ∀ who, 0 ≤ deposit who)
    (players : Player → (app leaks).Policy) {count : ℕ} {e : (app leaks).Execution}
    (open_ : ∀ who, Quiet who ⟨4 + count, none, e⟩) (who : Player) :
    value loss reward deposit players (count + 4) e who ≤ lateValue loss reward := by
  obtain ⟨_, bounded⟩ := value_bounded (leaks := leaks) loss reward deposit players 4 who
  rw [value_add]
  refine expect_le_const _ _ (payoffIntegrable_of_bounded _ _ bounded) _ fun middle reached => ?_
  have still (p : Player) := (quiet p).runRounds players (fun _ _ _ _ => trivial) 4 count e middle
    (open_ p) reached
  have position : middle.environmentRecall.length ≤ 7 := by
    have budget : 4 + middle.environmentRecall.length = 11 := (still who).schedule.budget
    omega
  exact Undecided.value_le ⟨(still who).schedule, fun p => (still p).none position⟩ positive
    ordered fair players who

/-- **A player that opens at its second turn gets half of the difference** if the other one does
not publish before. -/
theorem value_late {who : Player} (honest : players who = openFrom who 1) {count : ℕ}
    {e : (app leaks).Execution} (own : Late who ⟨4 + count, none, e⟩)
    (other : Quiet (!who) ⟨4 + count, none, e⟩)
    (legal : ∀ f ∈ (run players (count + 4) e).support, Legal f) :
    value loss reward deposit players (count + 4) e who = lateValue loss reward := by
  rw [value_add]
  refine (expect_congr_on_support (g := fun _ => lateValue loss reward) fun middle reached => ?_)
    |>.trans (expect_constant _ _)
  have mine := (late who).runRounds players (playsOpenFrom honest) 4 count e middle own reached
  have theirs := (quiet !who).runRounds players (fun _ _ _ _ => trivial) 4 count e middle other
    reached
  have position : middle.environmentRecall.length ≤ 7 := by
    have budget : 4 + middle.environmentRecall.length = 11 := theirs.schedule.budget
    omega
  refine Undecided.value_late ⟨theirs.schedule, fun p => ?_⟩ honest mine.clean fun f continued =>
    legal f ?_
  · by_cases same : p = who
    · exact same ▸ mine.none position
    · rw [show p = !who by cases p <;> cases who <;> simp_all]
      exact theirs.none position
  · unfold run
    rw [ReactiveApplication.runRounds_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨middle, reached, continued⟩

/-- **A player that opens after the other one has published gets zero.** -/
theorem value_served {who : Player} {t : ℕ} (small : t ≤ 1)
    (honest : players who = openFrom who t) {count : ℕ}
    {e : (app leaks).Execution} (ready : Served who t ⟨count, none, e⟩)
    (legal : ∀ f ∈ (run players count e).support, Legal f) :
    value loss reward deposit players count e who = 0 := by
  refine (expect_congr_on_support (g := fun _ => (0 : ℝ)) fun f reached => ?_).trans
    (expect_constant _ _)
  have last := (served who small).runRounds players (playsOpenFrom honest) 0 count e f
    (by rwa [Nat.zero_add]) reached
  have done := last.clean.schedule
  have finished : f.environmentRecall.length = 11 := by
    have budget : 0 + f.environmentRecall.length = horizon := done.budget
    exact (Nat.zero_add _).symm.trans budget
  obtain ⟨_, own⟩ := last.own (by change 8 ≤ f.environmentRecall.length; omega)
  obtain ⟨_, other⟩ := last.other
  obtain ⟨results, known⟩ := results_exist done
  obtain ⟨trace⟩ := legal f reached
  rw [payoff_eq loss reward deposit f results known who, last.clean.no_charge trace, zero_mul,
    sub_zero, show results who = .success _ from Option.some.inj ((known _).symm.trans own),
    show results (!who) = .success _ from Option.some.inj ((known _).symm.trans other)]
  rfl

end Vegas.Examples.WaitingGame
