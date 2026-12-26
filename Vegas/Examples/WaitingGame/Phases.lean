module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.WaitingGame.Clients

@[expose] public section

/-! # When a player can publish

A player can publish in the block after its first turn, or in the last block, which takes a packet
of one player only. Between these two blocks nothing changes (`Vegas.Examples.WaitingGame.quiet`),
and after the last block nobody can publish any more (`Vegas.Examples.WaitingGame.excluded`). If
one of the players has published early, then the last block is for the other one. A player that
opens in this situation surely publishes (`Vegas.Examples.WaitingGame.served`).
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {leaks : Leaks}

/-- The contract has accepted a packet of the player. -/
def Published (e : (app leaks).Execution) (who : Player) : Prop :=
  ∃ bit, result e.application.config who = some (.success bit)

/-- The position after the first block that may take a packet of the player. -/
def first : Player → ℕ
  | false => 2
  | true => 4

/-- Nothing of the player has been published, and until the last block nothing will be. -/
structure Quiet (who : Player) (c : (app leaks).Control) : Prop where
  schedule : OnSchedule c
  near : first who ≤ c.execution.environmentRecall.length + 1
  before : c.execution.environmentRecall.length < first who →
    c.actor = none ∧ Untried c.execution who
  none : c.execution.environmentRecall.length ≤ 7 →
    result c.execution.application.config who = none

theorem quiet (who : Player) :
    (app leaks).TurnInvariant (scheduler leaks) (fun _ _ _ => True) (Quiet who) where
  respond remaining p e action valid _ := by
    have past := (app leaks).respond_environmentRecall e p action
    refine ⟨onSchedule.respond remaining p e action valid.schedule trivial, ?_, ?_, ?_⟩
    · change first who ≤ (e.respond (app leaks) p action).environmentRecall.length + 1
      rw [past]
      exact valid.near
    · change (e.respond (app leaks) p action).environmentRecall.length < first who → _
      rw [past]
      exact fun early => nomatch (valid.before early).1
    · change (e.respond (app leaks) p action).environmentRecall.length ≤ 7 →
        result (e.respond (app leaks) p action).application.config who = _
      rw [past, (respond_kept valid.schedule.kept p action).2]
      exact valid.none
  environment remaining e next cmd valid chosen moved := by
    have past := (app leaks).environmentStep_environmentRecall e next cmd moved
    have count : next.environmentRecall.length = e.environmentRecall.length + 1 := by
      rw [past, List.length_append, List.length_singleton]
    have near : first who ≤ e.environmentRecall.length + 1 := valid.near
    refine ⟨onSchedule.environment remaining e next cmd valid.schedule chosen moved, ?_, ?_, ?_⟩
    · change first who ≤ next.environmentRecall.length + 1
      omega
    · change next.environmentRecall.length < first who → _
      omega
    · intro early
      change next.environmentRecall.length ≤ 7 at early
      have open_ : result e.application.config who = none :=
        valid.none (show e.environmentRecall.length ≤ 7 by omega)
      rcases step_cases valid.schedule chosen moved with ⟨_, moves, _, block⟩ | ⟨_, late, _⟩
      · rcases moves.results who with same | ⟨_, tried, _, serial, command⟩
        · exact same.trans open_
        · have place := block who serial command
          have untried := fun small => tried (valid.before small).2
          change ¬ e.environmentRecall.length < first who at untried
          rw [count] at early
          cases who <;> rcases place with place | place <;> rw [place] at untried early <;>
            first | exact absurd (by decide) untried | omega
      · omega

/-- A player that has not published by its first block does not publish before the last one. -/
theorem quiet_of_unpublished {remaining : ℕ} {e : (app leaks).Execution} {who : Player}
    (schedule : OnSchedule ⟨remaining, none, e⟩)
    (over : first who ≤ e.environmentRecall.length) (early : e.environmentRecall.length ≤ 9)
    (nobody : ¬ Published e who) : Quiet who ⟨remaining, none, e⟩ := by
  refine ⟨schedule, Nat.le_succ_of_le over, fun small => absurd over (not_le.mpr small),
    fun _ => ?_⟩
  change result e.application.config who = none
  cases known : result e.application.config who with
  | none => rfl
  | some value =>
      cases value with
      | failure => exact (schedule.early early who known).elim
      | success bit => exact (nobody ⟨bit, known⟩).elim

/-- After the last block a player without a result can only get a failure. -/
def Excluded (who : Player) (c : (app leaks).Control) : Prop :=
  OnSchedule c ∧ 8 ≤ c.execution.environmentRecall.length ∧
    (result c.execution.application.config who = none ∨
      result c.execution.application.config who = some .failure)

theorem excluded (who : Player) :
    (app leaks).TurnInvariant (scheduler leaks) (fun _ _ _ => True) (Excluded who) where
  respond remaining p e action valid _ := by
    refine ⟨onSchedule.respond remaining p e action valid.1 trivial, ?_, ?_⟩
    · change 8 ≤ (e.respond (app leaks) p action).environmentRecall.length
      rw [(app leaks).respond_environmentRecall e p action]
      exact valid.2.1
    · change result (e.respond (app leaks) p action).application.config who = _ ∨ _ = _
      rw [(respond_kept valid.1.kept p action).2]
      exact valid.2.2
  environment remaining e next cmd valid chosen moved := by
    have past := (app leaks).environmentStep_environmentRecall e next cmd moved
    have count : next.environmentRecall.length = e.environmentRecall.length + 1 := by
      rw [past, List.length_append, List.length_singleton]
    have late : 8 ≤ e.environmentRecall.length := valid.2.1
    refine ⟨onSchedule.environment remaining e next cmd valid.1 chosen moved, ?_, ?_⟩
    · change 8 ≤ next.environmentRecall.length
      omega
    · change result next.application.config who = _ ∨ _ = _
      have known : result e.application.config who = none ∨
        result e.application.config who = some .failure := valid.2.2
      rcases step_cases valid.1 chosen moved with ⟨_, moves, _, block⟩ | ⟨target, _, _, update⟩
      · rcases moves.results who with same | ⟨_, _, _, serial, command⟩
        · rwa [same]
        · have place := block who serial command
          cases who <;> rcases place with place | place <;> omega
      · rw [update]
        by_cases same : who = target
        · subst same
          rw [Function.update_self]
          rcases known with known | known <;> rw [known] <;> exact .inr rfl
        · rwa [Function.update_of_ne same]

/-- A player that opens at its second turn has no result before the last block. -/
structure Late (who : Player) (c : (app leaks).Control) : Prop where
  clean : Clean who 1 c
  none : c.execution.environmentRecall.length ≤ 7 →
    result c.execution.application.config who = none

theorem late (who : Player) :
    (app leaks).TurnInvariant (scheduler leaks) (PlaysOpenFrom who 1) (Late who) where
  respond remaining p e action valid plays := by
    refine ⟨(clean who 1).respond remaining p e action valid.clean plays, ?_⟩
    change (e.respond (app leaks) p action).environmentRecall.length ≤ 7 →
      result (e.respond (app leaks) p action).application.config who = _
    rw [(app leaks).respond_environmentRecall e p action,
      (respond_kept valid.clean.schedule.kept p action).2]
    exact valid.none
  environment remaining e next cmd valid chosen moved := by
    refine ⟨(clean who 1).environment remaining e next cmd valid.clean chosen moved, ?_⟩
    have past := (app leaks).environmentStep_environmentRecall e next cmd moved
    have count : next.environmentRecall.length = e.environmentRecall.length + 1 := by
      rw [past, List.length_append, List.length_singleton]
    intro early
    change next.environmentRecall.length ≤ 7 at early
    have open_ : result e.application.config who = none :=
      valid.none (show e.environmentRecall.length ≤ 7 by omega)
    rcases step_cases valid.clean.schedule chosen moved with ⟨_, moves, _, block⟩ | ⟨_, end_, _⟩
    · rcases moves.results who with same | ⟨_, tried, _, serial, command⟩
      · exact same.trans open_
      · have place := block who serial command
        have turn : (e.logs who).length + 0 = turns who e.environmentRecall.length :=
          valid.clean.schedule.turn who
        refine (tried (valid.clean.fresh ?_)).elim
        change (e.logs who).length ≤ 1
        rw [count] at early
        cases who <;> rcases place with place | place <;> rw [place] at turn early <;>
          first | exact turn.le | omega
    · omega

/-- The packet that the builder takes from a player whose opening is waiting. -/
theorem includeLatest_opening {who : Player} {e : (app leaks).Execution}
    (sent : e.network.pending ⊆ e.network.inputs)
    (only : ∀ message ∈ e.network.inputs, message.sender = who → message = openingMessage who)
    (waiting : openingMessage who ∈ e.network.pending) :
    includeLatest who (e.observeEnvironment (app leaks)) = .include (who, 0) := by
  unfold includeLatest
  change (match e.network.pending.reverse.find? (fun message => message.sender == who) with
    | none => (.wait : (app leaks).Command) | some message => .include message.id) = _
  cases found : e.network.pending.reverse.find? (fun message => message.sender == who) with
  | none =>
      have absent := List.find?_eq_none.mp found _ (List.mem_reverse.mpr waiting)
      exact absurd (beq_self_eq_true who) absent
  | some message =>
      have owned : message.sender = who := by simpa using List.find?_some found
      have member := sent (List.mem_reverse.mp (List.mem_of_find?_eq_some found))
      rw [only message member owned]
      rfl

/-- **An opening that is taken in time is accepted.** -/
theorem place_opening {who : Player} {t : ℕ} {remaining : ℕ} {e next : (app leaks).Execution}
    (valid : Clean who t ⟨remaining + 1, none, e⟩) (tried : ¬ Untried e who)
    (early : e.environmentRecall.length ≤ 7)
    (moved : next ∈ (e.environmentStep (app leaks)
      (includeLatest who (e.observeEnvironment (app leaks)))).support) :
    Published next who := by
  have schedule := valid.schedule
  have moves := ordinary_moves schedule.kept schedule.sent (includeLatest_passive who _).1 moved
  cases known : result e.application.config who with
  | some value =>
      rcases moves.results who with same | ⟨success, _⟩
      · cases value with
        | failure => exact (schedule.early (Nat.le_trans early (by decide)) who known).elim
        | success bit => exact ⟨bit, same.trans known⟩
      · exact ⟨true, success⟩
  | none =>
      have waiting := (valid.waiting tried).resolve_right fun over => over known
      rw [includeLatest_opening schedule.sent valid.only waiting] at moved
      obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
      cases (PMF.mem_support_pure_iff _ _).mp reached
      have timely : e.application.clock < 2 := by
        rw [show e.application.clock = _ from schedule.clock]
        change hour e.environmentRecall.length < 2
        unfold hour
        split
        · decide
        · rw [ite_eq_left (by omega)]; decide
      obtain ⟨message, found⟩ : ∃ message, e.network.lookup (who, 0) = some message := by
        refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, waiting, ?_⟩)
        exact decide_eq_true rfl
      have named : message.id = (who, 0) := by simpa using List.find?_some found
      obtain rfl := valid.only message (schedule.sent (List.mem_of_find?_eq_some found))
        (congrArg Prod.fst named)
      obtain ⟨state, accepted⟩ := Option.isSome_iff_exists.mp
        (handle_openingMessage schedule.kept who known timely)
      obtain ⟨_, _, update⟩ := handle_result schedule.kept accepted
      refine ⟨true, ?_⟩
      change result (e.includePending (app leaks) (who, 0)).application.config who = _
      unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
      rw [found]
      simp only [accepted, Option.getD_some]
      rw [update]
      exact Function.update_self ..

/-! ## The place in the last block -/

/-- Everybody sees who has a result. -/
theorem seen (e : (app leaks).Execution) (who observer : Player) :
    (reveal who ∈ (e.observe (app leaks) observer).application.observation.completionOrder ↔
      result e.application.config who ≠ none) ∧
    (reveal who ∈
        (e.observeEnvironment (app leaks)).application.observation.completionOrder ↔
      result e.application.config who ≠ none) := by
  rw [ne_eq, result_eq_none, not_not]
  exact ⟨e.application.config.history_exact _, e.application.config.history_exact _⟩

theorem scheduler_last {e : (app leaks).Execution} (position : e.environmentRecall.length = 7) :
    scheduler leaks e.environmentRecall (e.observeEnvironment (app leaks)) =
      (lastPlace (e.observeEnvironment (app leaks))).map
        fun who => includeLatest who (e.observeEnvironment (app leaks)) := by
  unfold scheduler
  rw [position]
  rfl

/-- If only one player has published, the last block is for the other one. -/
theorem lastPlace_other {e : (app leaks).Execution} {who : Player}
    (open_ : result e.application.config who = none) (other : Published e !who) :
    lastPlace (e.observeEnvironment (app leaks)) = PMF.pure who := by
  have mine := (seen e who who).2.not.mpr (not_not.mpr open_)
  have done := (seen e (!who) who).2.mpr (by
    obtain ⟨bit, known⟩ := other
    rw [known]
    exact Option.some_ne_none _)
  cases who
  · exact (ite_eq_right mine).trans (ite_eq_left done)
  · exact ite_eq_left done

/-- If nobody has published, a fair coin decides. -/
theorem lastPlace_fair {e : (app leaks).Execution}
    (open_ : ∀ who, result e.application.config who = none) :
    lastPlace (e.observeEnvironment (app leaks)) =
      mix (1 / 2) (by norm_num) (by norm_num) (PMF.pure alice) (PMF.pure bob) := by
  have waiting (who : Player) := (seen e who who).2.not.mpr (not_not.mpr (open_ who))
  exact (ite_eq_right (waiting alice)).trans (ite_eq_right (waiting bob))

/-- The other player has published, and this one opens at its next turn. -/
structure Served (who : Player) (t : ℕ) (c : (app leaks).Control) : Prop where
  clean : Clean who t c
  other : Published c.execution !who
  own : 8 ≤ c.execution.environmentRecall.length → Published c.execution who

theorem served (who : Player) {t : ℕ} (small : t ≤ 1) :
    (app leaks).TurnInvariant (scheduler leaks) (PlaysOpenFrom who t) (Served who t) where
  respond remaining p e action valid plays := by
    have config := (respond_kept valid.clean.schedule.kept p action).2
    refine ⟨(clean who t).respond remaining p e action valid.clean plays, ?_, ?_⟩
    · change Published (e.respond (app leaks) p action) _
      unfold Published
      rw [config]
      exact valid.other
    · change 8 ≤ (e.respond (app leaks) p action).environmentRecall.length →
        Published (e.respond (app leaks) p action) _
      unfold Published
      rw [config, (app leaks).respond_environmentRecall e p action]
      exact valid.own
  environment remaining e next cmd valid chosen moved := by
    have schedule : OnSchedule ⟨remaining + 1, none, e⟩ := valid.clean.schedule
    have last {p : Player} (before : Published e p) : Published next p := by
      obtain ⟨bit, known⟩ := before
      exact ⟨bit, ((lasting p _).environment remaining e next cmd ⟨schedule, known⟩ chosen moved).2⟩
    refine ⟨(clean who t).environment remaining e next cmd valid.clean chosen moved,
      last valid.other, fun reached => ?_⟩
    have past := (app leaks).environmentStep_environmentRecall e next cmd moved
    have count : next.environmentRecall.length = e.environmentRecall.length + 1 := by
      rw [past, List.length_append, List.length_singleton]
    change 8 ≤ next.environmentRecall.length at reached
    by_cases later : 8 ≤ e.environmentRecall.length
    · exact last (valid.own later)
    · have position : e.environmentRecall.length = 7 := by omega
      cases known : result e.application.config who with
      | some value =>
          cases value with
          | failure => exact (schedule.early (show e.environmentRecall.length ≤ 9 by omega) who
              known).elim
          | success bit => exact last ⟨bit, known⟩
      | none =>
          rw [scheduler_last position, lastPlace_other known valid.other, PMF.pure_map] at chosen
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
          refine place_opening valid.clean (valid.clean.sent ?_) position.le moved
          have turn : (e.logs who).length + 0 = turns who e.environmentRecall.length :=
            schedule.turn who
          change t < (e.logs who).length
          rw [position] at turn
          have twice : turns who 7 = 2 := by cases who <;> rfl
          omega

end Vegas.Examples.WaitingGame
