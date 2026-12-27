module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.GuessingGame.Turns

@[expose] public section

/-! # What can still happen

A commitment only changes in a block for its owner, or when its time is over
(`Vegas.Examples.GuessingGame.bound_still`). If Alice has no commitment that it can open after the
lottery, or if it has not opened it after its last turn, then it fails
(`Vegas.Examples.GuessingGame.lost`, `Vegas.Examples.GuessingGame.unopened`). A block that surely
takes the packet of a player settles its response (`Vegas.Examples.GuessingGame.settles`), and if
Bob is late, the packet of Alice is left out with probability `risk`
(`Vegas.Examples.GuessingGame.lottery_le`).
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks}

variable (risk) in
/-- The executions after a number of further commands. -/
abbrev run (players : Player → (app leaks).Policy) (count : ℕ) (e : (app leaks).Execution) :
    PMF (app leaks).Execution := (app leaks).runRounds (builder risk leaks) players count e

variable (risk) in
/-- A policy keeps to the menu of a player. -/
abbrev Admitted (who : Player) (policy : (app leaks).Policy) : Prop :=
  (menu leaks).Admissible (initial leaks) horizon (builder risk leaks) who policy

variable {players : Player → (app leaks).Policy}

theorem run_split (first second : ℕ) {e f : (app leaks).Execution} :
    f ∈ (run risk players (first + second) e).support ↔
      ∃ middle ∈ (run risk players first e).support,
        f ∈ (run risk players second middle).support := by
  unfold run
  rw [ReactiveApplication.runRounds_add]
  exact PMF.mem_support_bind_iff ..

/-! ## Positions -/

theorem OnSchedule.place {remaining : ℕ} {actor : Option Player} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining, actor, e⟩) : e.environmentRecall.length = 22 - remaining := by
  have budget : remaining + e.environmentRecall.length = 22 := valid.budget
  omega

theorem OnSchedule.run {remaining count : ℕ} {e f : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining + count, none, e⟩)
    (reached : f ∈ (GuessingGame.run risk players count e).support) :
    OnSchedule ⟨remaining, none, f⟩ :=
  onSchedule.runRounds players (fun _ _ _ _ => trivial) remaining count e f valid reached

theorem OnSchedule.respond {remaining : ℕ} {who : Player} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining, some who, e⟩) (action : (app leaks).Action) :
    OnSchedule ⟨remaining, none, e.respond (app leaks) who action⟩ :=
  (onSchedule (risk := ⟨0, by simp⟩)).respond remaining who e action valid trivial

theorem Legal.run (admitted : ∀ who, Admitted risk who (players who)) {remaining count : ℕ}
    {e f : (app leaks).Execution} (legal : Legal risk ⟨remaining + count, none, e⟩)
    (reached : f ∈ (GuessingGame.run risk players count e).support) :
    Legal risk ⟨remaining, none, f⟩ :=
  legal.elim fun trace => (menu leaks).trace_runRounds_of_admissible (initial leaks) horizon
    (builder risk leaks) players admitted remaining count e f trace reached

theorem Legal.respond {remaining : ℕ} {who : Player} {e : (app leaks).Execution}
    (legal : Legal risk ⟨remaining, some who, e⟩) {action : (app leaks).Action}
    (member : action ∈ (menu leaks).actions who (e.logs who) (e.observe (app leaks) who)) :
    Legal risk ⟨remaining, none, e.respond (app leaks) who action⟩ :=
  legal.elim fun trace => (menu leaks).trace_respond (initial leaks) horizon
    (builder risk leaks) remaining e who action trace member

theorem last_turn : ∀ first < 22, ∀ second < 22, ∀ who, calendar first = .turn who →
    calendar second = .turn who → turns who (first + 1) = turns who (second + 1) →
      first = second := by
  decide +kernel

/-- A player can tell the position from the number of its turns. -/
theorem same_position {first second : ℕ} {who : Player} {e f : (app leaks).Execution}
    (one : OnSchedule ⟨first, some who, e⟩) (two : OnSchedule ⟨second, some who, f⟩)
    (same : f.logs who = e.logs who) : second = first := by
  obtain ⟨here, place, duty⟩ := one.acts who rfl
  obtain ⟨there, place', duty'⟩ := two.acts who rfl
  have mine := one.turn who
  have theirs := two.turn who
  have budget : first + e.environmentRecall.length = 22 := one.budget
  have budget' : second + f.environmentRecall.length = 22 := two.budget
  change e.environmentRecall.length = here + 1 at place
  change f.environmentRecall.length = there + 1 at place'
  change _ = turns who e.environmentRecall.length at mine
  change _ = turns who f.environmentRecall.length at theirs
  rw [place] at mine
  rw [place'] at theirs
  have count : turns who (there + 1) = turns who (here + 1) := by
    rw [← mine, ← theirs]
    change (f.logs who).length + _ = (e.logs who).length + _
    rw [same]
  have := last_turn there (by omega) here (by omega) who duty' duty count
  omega

/-! ## Results that stay -/

theorem stays {remaining count : ℕ} {e f : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining + count, none, e⟩)
    (reached : f ∈ (run risk players count e).support) {event : graph.EventId}
    {value : PublicationResult Bool} (known : result e.application.config event = some value) :
    result f.application.config event = some value :=
  ((lasting event value).runRounds players (fun _ _ _ _ => trivial) remaining count e f
    ⟨valid, known⟩ reached).2

theorem bit_stays {remaining count : ℕ} {e f : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining + count, none, e⟩)
    (reached : f ∈ (run risk players count e).support) :
    bitOf f.application.config = bitOf e.application.config :=
  ((withBit _).runRounds players (fun _ _ _ _ => trivial) remaining count e f ⟨valid, rfl⟩
    reached).2

/-- Between two positions no block takes a packet of the player, and its commitment is not
closed. -/
abbrev Calm (who : Player) (first last : ℕ) : Prop := ∀ slot < last, first ≤ slot →
  ¬ (calendar slot).Takes who ∧ calendar slot ≠ .close (commit who)

/-- **A commitment does not change** without a block for its owner. -/
theorem bound_still {who : Player} {remaining count : ℕ} {e f : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining + count, none, e⟩)
    (reached : f ∈ (run risk players count e).support)
    (calm : Calm who (22 - (remaining + count)) (22 - remaining)) : bound f who = bound e who := by
  have invariant : (app leaks).TurnInvariant (builder risk leaks) (fun _ _ _ => True)
      fun c => OnSchedule c ∧ 22 - (remaining + count) ≤ c.execution.environmentRecall.length ∧
        (c.execution.environmentRecall.length ≤ 22 - remaining →
          bound c.execution who = bound e who) := {
    respond := fun left p g action holds _ => by
      refine ⟨holds.1.respond action, ?_, ?_⟩ <;>
        simp only [(app leaks).respond_environmentRecall g p action, bound,
          (respond_kept holds.1.kept holds.1.quiet p action).2.2.1]
      · exact holds.2.1
      · exact holds.2.2
    environment := fun left g next cmd holds chosen moved => by
      have past := (app leaks).environmentStep_environmentRecall g next cmd moved
      have count : next.environmentRecall.length = g.environmentRecall.length + 1 := by
        rw [past, List.length_append, List.length_singleton]
      have near : 22 - (remaining + _) ≤ g.environmentRecall.length := holds.2.1
      refine ⟨onSchedule.environment left g next cmd holds.1 chosen moved, ?_, fun within => ?_⟩
      · change _ ≤ next.environmentRecall.length
        omega
      · change next.environmentRecall.length ≤ _ at within
        have here := calm g.environmentRecall.length (by omega) near
        rcases (stepped holds.1 chosen moved).changes.commitment who with
          same | ⟨_, takes | ⟨close, _⟩⟩
        · exact same.trans (holds.2.2 (show g.environmentRecall.length ≤ _ by omega))
        · exact absurd takes here.1
        · exact absurd close here.2 }
  have after := invariant.runRounds players (fun _ _ _ _ => trivial) remaining count e f
    ⟨valid, valid.place.ge, fun _ => rfl⟩ reached
  exact after.2.2 after.1.place.le

/-- **Alice fails if it cannot open a commitment after the lottery.** -/
theorem lost {count : ℕ} {e f : (app leaks).Execution} (valid : OnSchedule ⟨count, none, e⟩)
    (late : count ≤ 15) (empty : ∀ value, bound e alice ≠ some (.success value))
    (reached : f ∈ (run risk players count e).support) : shown f alice = some .failure := by
  have invariant : (app leaks).TurnInvariant (builder risk leaks) (fun _ _ _ => True)
      fun c => OnSchedule c ∧ 7 ≤ c.execution.environmentRecall.length ∧
        ∀ value, bound c.execution alice ≠ some (.success value) := {
    respond := fun left p g action holds _ => by
      refine ⟨holds.1.respond action, ?_, ?_⟩ <;>
        simp only [(app leaks).respond_environmentRecall g p action, bound,
          (respond_kept holds.1.kept holds.1.quiet p action).2.2.1]
      · exact holds.2.1
      · exact holds.2.2
    environment := fun left g next cmd holds chosen moved => by
      have past := (app leaks).environmentStep_environmentRecall g next cmd moved
      have count : next.environmentRecall.length = g.environmentRecall.length + 1 := by
        rw [past, List.length_append, List.length_singleton]
      have near : 7 ≤ g.environmentRecall.length := holds.2.1
      refine ⟨onSchedule.environment left g next cmd holds.1 chosen moved, ?_, fun value => ?_⟩
      · change _ ≤ next.environmentRecall.length
        omega
      · change bound next alice ≠ _
        rcases (stepped holds.1 chosen moved).changes.commitment alice with
          same | ⟨open_, takes | ⟨_, failed⟩⟩
        · rw [same]
          exact holds.2.2 value
        · have early : g.environmentRecall.length < 11 := by
            by_contra over
            exact holds.1.committed alice (not_lt.mp over) open_
          have none_ : ∀ slot < 11, 7 ≤ slot → ¬ (calendar slot).Takes alice := by decide
          exact absurd takes (none_ _ early near)
        · rw [failed]
          exact nofun }
  have after := invariant.runRounds players (fun _ _ _ _ => trivial) 0 count e f
    (by rw [Nat.zero_add]; exact ⟨valid, by rw [valid.place]; omega, empty⟩) reached
  obtain ⟨guess, known⟩ := after.1.guess
  cases guess with
  | failure => exact known
  | success value => exact absurd (after.1.kept.faithful alice value known) (after.2.2 value)

/-- **Alice fails if it has not opened its commitment after its last turn.** -/
theorem unopened {count : ℕ} {e f : (app leaks).Execution} (valid : OnSchedule ⟨count, none, e⟩)
    (late : count ≤ 7) (empty : ∀ value, shown e alice ≠ some (.success value))
    (reached : f ∈ (run risk players count e).support) : shown f alice = some .failure := by
  have invariant : (app leaks).TurnInvariant (builder risk leaks) (fun _ _ _ => True)
      fun c => OnSchedule c ∧ 15 ≤ c.execution.environmentRecall.length ∧
        ∀ value, shown c.execution alice ≠ some (.success value) := {
    respond := fun left p g action holds _ => by
      refine ⟨holds.1.respond action, ?_, ?_⟩ <;>
        simp only [(app leaks).respond_environmentRecall g p action, shown,
          (respond_kept holds.1.kept holds.1.quiet p action).2.2.1]
      · exact holds.2.1
      · exact holds.2.2
    environment := fun left g next cmd holds chosen moved => by
      have past := (app leaks).environmentStep_environmentRecall g next cmd moved
      have count : next.environmentRecall.length = g.environmentRecall.length + 1 := by
        rw [past, List.length_append, List.length_singleton]
      have near : 15 ≤ g.environmentRecall.length := holds.2.1
      refine ⟨onSchedule.environment left g next cmd holds.1 chosen moved, ?_, fun value => ?_⟩
      · change _ ≤ next.environmentRecall.length
        omega
      · change shown next alice ≠ _
        rcases (stepped holds.1 chosen moved).changes.revealing alice with
          same | ⟨_, ⟨takes, _⟩ | ⟨failed, _⟩⟩
        · rw [same]
          exact holds.2.2 value
        · have inside := (stepped holds.1 chosen moved)
          have budget : left + 1 + g.environmentRecall.length = 22 := holds.1.budget
          have none_ : ∀ slot < 22, 15 ≤ slot → ¬ (calendar slot).Takes alice := by decide
          exact absurd takes (none_ _ (by omega) near)
        · rw [failed]
          exact nofun }
  have after := invariant.runRounds players (fun _ _ _ _ => trivial) 0 count e f
    (by rw [Nat.zero_add]; exact ⟨valid, by rw [valid.place]; omega, empty⟩)
    reached
  obtain ⟨guess, known⟩ := after.1.guess
  cases guess with
  | failure => exact known
  | success value => exact absurd known (after.2.2 value)

/-! ## Turns and blocks -/

/-- Everybody sees whether an event is over. -/
theorem completed_iff (e : (app leaks).Execution) (event : graph.EventId) :
    (event ∈ (e.observeEnvironment (app leaks)).application.observation.completionOrder ↔
      result e.application.config event ≠ none) ∧
    ∀ who, (event ∈ (e.observe (app leaks) who).application.observation.completionOrder ↔
      result e.application.config event ≠ none) := by
  rw [ne_eq, result_eq_none, not_not]
  exact ⟨e.application.config.history_exact _, fun _ => e.application.config.history_exact _⟩

variable (risk) in
/-- The lottery surely takes the packet of Alice: it leaves out nothing, or Bob is done. -/
def Secured (e : (app leaks).Execution) : Prop := risk = safe ∨ bound e bob ≠ none

variable (risk) in
/-- The next command surely takes the packet of the player. -/
def Sure (who : Player) (e : (app leaks).Execution) : Prop :=
  calendar e.environmentRecall.length = .block who ∨
    calendar e.environmentRecall.length = .lottery ∧ who = alice ∧ Secured risk e

theorem Sure.builder_eq {who : Player} {e : (app leaks).Execution} (sure : Sure risk who e) :
    builder risk leaks e.environmentRecall (e.observeEnvironment (app leaks)) =
      PMF.pure ((app leaks).includeLatest who (e.observeEnvironment (app leaks))) := by
  change perform risk leaks (calendar e.environmentRecall.length) _ = _
  rcases sure with duty | ⟨duty, rfl, rfl | done⟩ <;> rw [duty]
  · rfl
  · unfold perform
    dsimp only
    split
    · rfl
    · exact mix_zero _ _
  · exact ite_eq_left ((completed_iff e (commit bob)).1.mpr done)

/-- After a command that activates nobody, the round is over. -/
theorem dispatch_passive {cmd : (app leaks).Command} (passive : cmd.actor? (app leaks) = none)
    (e : (app leaks).Execution) :
    (app leaks).dispatch players cmd e = e.environmentStep (app leaks) cmd := by
  unfold ReactiveApplication.dispatch
  rw [passive]
  exact PMF.bind_pure _

theorem Sure.run_eq {who : Player} {e : (app leaks).Execution} (sure : Sure risk who e)
    (count : ℕ) :
    run risk players (count + 1) e = (e.environmentStep (app leaks) ((app leaks).includeLatest who
      (e.observeEnvironment (app leaks)))).bind (run risk players count) := by
  change ((builder risk leaks e.environmentRecall _).bind _).bind _ = _
  rw [sure.builder_eq, PMF.pure_bind, dispatch_passive (includeLatest_passive who _).1]

theorem Sure.respond {remaining : ℕ} {who : Player} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining, some who, e⟩) (sure : Sure risk who e)
    (action : (app leaks).Action) : Sure risk who (e.respond (app leaks) who action) := by
  unfold Sure Secured bound at *
  rwa [(app leaks).respond_environmentRecall e who action,
    (respond_kept valid.kept valid.quiet who action).2.2.1]

/-- **A sure block settles a response.** -/
theorem settles {who : Player} {remaining count : ℕ} {e f : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining, some who, e⟩) (sure : Sure risk who e)
    (action : (app leaks).Action)
    (reached : f ∈ (run risk players (count + 1) (e.respond (app leaks) who action)).support) :
    ∃ middle ∈ (run risk players 1 (e.respond (app leaks) who action)).support,
      middle.application = settled e who action ∧ f ∈ (run risk players count middle).support := by
  have still := sure.respond valid action
  rw [still.run_eq] at reached
  obtain ⟨middle, moved, continued⟩ := (PMF.mem_support_bind_iff ..).mp reached
  refine ⟨middle, ?_, block_settles valid.books (Nat.le_zero.mp ((valid.waiting who).trans
    (ite_eq_left rfl).le)) action moved, continued⟩
  rw [still.run_eq]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨middle, moved, (PMF.mem_support_pure_iff _ _).mpr rfl⟩

/-- **At its turn a player responds as its policy tells.** -/
theorem takes_turn (admitted : ∀ who, Admitted risk who (players who)) {who : Player}
    {remaining count : ℕ} {e f : (app leaks).Execution}
    (legal : Legal risk ⟨remaining + 1, none, e⟩)
    (turn : calendar e.environmentRecall.length = .turn who)
    (reached : f ∈ (run risk players (count + 1) e).support) :
    ∃ g action, Legal risk ⟨remaining, some who, g⟩ ∧ g.application = e.application ∧
      action ∈ (players who (g.logs who) (g.observe (app leaks) who)).support ∧
      Legal risk ⟨remaining, none, g.respond (app leaks) who action⟩ ∧
      f ∈ (run risk players count (g.respond (app leaks) who action)).support := by
  obtain ⟨middle, moved, continued⟩ := (PMF.mem_support_bind_iff ..).mp reached
  obtain ⟨cmd, chosen, dispatched⟩ := (PMF.mem_support_bind_iff ..).mp moved
  have command : cmd = .activate who := by
    change cmd ∈ (perform risk leaks (calendar e.environmentRecall.length) _).support at chosen
    rw [turn] at chosen
    exact (PMF.mem_support_pure_iff _ _).mp chosen
  subst command
  obtain ⟨g, stepped, resumed⟩ := (PMF.mem_support_bind_iff ..).mp dispatched
  obtain ⟨action, played, rfl⟩ := (PMF.mem_support_map_iff ..).mp resumed
  have there : Legal risk ⟨remaining, some who, g⟩ := legal.elim fun trace =>
    (menu leaks).trace_environment (initial leaks) horizon (builder risk leaks) remaining e g _
      trace
      chosen stepped
  refine ⟨g, action, there, ?_, played, there.respond ?_, continued⟩
  · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp stepped
    rename_i reached
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
    rfl
  · exact there.elim fun trace => admitted who _ trace rfl action played

/-! ## The lottery -/

/-- **If Bob is late, the packet of Alice is left out with probability `risk`.** So a quantity that
is at most `low` in that case, and at most `high` otherwise, is expected to be at most their
mixture. -/
theorem lottery_le (positive : 0 < risk.1) (small : risk.1 < 1) {e : (app leaks).Execution}
    (valid : OnSchedule ⟨16, none, e⟩) (late : bound e bob = none)
    {score : (app leaks).Execution → ℝ} {size low high : ℝ} (bounded : ∀ f, |score f| ≤ size)
    (missed : ∀ middle ∈ (run risk players 1 e).support, middle.application = e.application →
      ∀ f ∈ (run risk players 15 middle).support, score f ≤ low)
    (taken : ∀ middle ∈ (run risk players 1 e).support,
      middle ∈ (e.environmentStep (app leaks) ((app leaks).includeLatest alice
        (e.observeEnvironment (app leaks)))).support →
      ∀ f ∈ (run risk players 15 middle).support, score f ≤ high) :
    expect (run risk players 16 e) score ≤ risk.1 * low + (1 - risk.1) * high := by
  let left := (e.environmentStep (app leaks) .wait)
  let included := (e.environmentStep (app leaks) ((app leaks).includeLatest alice
    (e.observeEnvironment (app leaks))))
  have split (count : ℕ) : run risk players (count + 1) e = mix risk.1 risk.2.1 risk.2.2
      (left.bind (run risk players count)) (included.bind (run risk players count)) := by
    change ((perform risk leaks (calendar e.environmentRecall.length) _).bind _).bind _ = _
    rw [valid.place]
    change ((ite _ _ _ : PMF _).bind _).bind _ = _
    rw [ite_eq_right ((completed_iff e (commit bob)).1.not.mpr (not_not.mpr late)), mix_bind,
      mix_bind, PMF.pure_bind, PMF.pure_bind, dispatch_passive rfl,
      dispatch_passive (includeLatest_passive alice _).1]
  have integrable (law : PMF (app leaks).Execution) : PayoffIntegrable law score :=
    payoffIntegrable_of_bounded _ _ bounded
  rw [split, expect_mix _ _ _ _ _ _ (integrable _) (integrable _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (expect_le_const _ _ (integrable _) _ ?_) risk.2.1)
    (mul_le_mul_of_nonneg_left (expect_le_const _ _ (integrable _) _ ?_)
      (sub_nonneg.mpr risk.2.2)) <;>
    intro f reached <;>
      obtain ⟨middle, moved, continued⟩ := (PMF.mem_support_bind_iff ..).mp reached
  · refine missed middle ?_ ?_ f continued
    · rw [split 0]
      exact mem_support_mix_left _ _ _ positive
        ((PMF.mem_support_bind_iff ..).mpr ⟨middle, moved, (PMF.mem_support_pure_iff _ _).mpr rfl⟩)
    · obtain ⟨_, same, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
      cases (PMF.mem_support_pure_iff _ _).mp same
      rfl
  · refine taken middle ?_ moved f continued
    rw [split 0]
    exact mem_support_mix_right _ _ _ small
      ((PMF.mem_support_bind_iff ..).mpr ⟨middle, moved, (PMF.mem_support_pure_iff _ _).mpr rfl⟩)

end Vegas.Examples.GuessingGame
