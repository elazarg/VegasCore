module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DeadlineOddsEvens.Stages

@[expose] public section

/-! # Play of the deadline game goes through the stages

At a stage, the owner of the next event acts or fails, and the next stage follows.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability DeadlineGame

namespace DeadlineOddsEvens.Stage

variable {stage : Stage} {state : rounds.game.State}

/-- The state shows this stage. -/
structure Shows (stage : Stage) (state : rounds.game.State) : Prop where
  trail : state.1.1 = stage.trail
  log : ∀ who, (state.2 who).1 = stage.log who

/-- Skipped openings count as opened. -/
def Canonical : Stage → Prop
  | three first _ opens => first = none → opens = true
  | four first second opens opens' =>
      (first = none → opens = true) ∧ (second = none → opens' = true)
  | _ => True

theorem canonical_next (canonical : stage.Canonical) (choice : Option Choice)
    (skips : stage.mover = none → choice = some .open) : (stage.next choice).Canonical := by
  rcases stage with _ | _ | ⟨_ | _, _⟩ | ⟨_, _ | _, _⟩ | _
  · rcases choice with _ | _ | _ <;> trivial
  · rcases choice with _ | _ | _ <;> trivial
  · intro _
    rw [skips rfl]
    rfl
  · exact nofun
  · refine ⟨canonical, fun _ => ?_⟩
    rw [skips rfl]
    rfl
  · exact ⟨canonical, nofun⟩
  · exact canonical

theorem log_length (stage : Stage) (who : Option Bool) : (stage.log who).length ≤ 2 := by
  rcases stage with _ | _ | _ | ⟨_ | _, _, _⟩ | ⟨_ | _, _ | _, _, _⟩ <;>
    rcases who with _ | _ | _ <;> simp [log]

theorem Shows.mover (shows_ : stage.Shows state) (running : stage.count < 4) :
    rounds.game.mover state.1 = stage.mover := by
  change rounds.owner state.1.1 = _
  rw [shows_.trail]
  exact owner_trail running

theorem Shows.length (shows_ : stage.Shows state) : state.1.1.length = stage.count := by
  rw [shows_.trail]
  exact count_trail stage

theorem Shows.room (shows_ : stage.Shows state) (who : Option Bool) :
    (state.2 who).1.length < rounds.length := by
  rw [shows_.log]
  exact (log_length stage who).trans_lt (by decide : 2 < 4)

theorem menu_trail (running : stage.count < 4) (log : rounds.Log) :
    rounds.menu stage.trail log = {action | stage.Allows action} := by
  change (if stage.trail.length < 2 then _ else _) = _
  rcases stage with _ | _ | _ | _ | _
  on_goal 5 => exact absurd running (lt_irrefl _)
  all_goals
    simp only [trail, List.length_nil, List.length_cons, Nat.reduceAdd, Nat.reduceLT, ite_true,
      ite_false]
    ext action
    cases action <;> simp [Allows]

private theorem allows_skipped (skipped : stage.mover = none) {action other : Choice}
    (allowed : stage.Allows action) (allowed' : stage.Allows other) : action = other := by
  cases stage <;> cases action <;> cases other <;>
    first | rfl | exact allowed.elim | exact allowed'.elim | cases skipped

theorem options_trail (running : stage.count < 4) (log : rounds.Log) :
    rounds.options stage.trail log = {action | stage.Allows action} := by
  unfold options
  split_ifs with skipped
  · have offered := (Set.ext_iff.mp (menu_trail running log) _).mp
      (rounds.menu_nonempty stage.trail log).some_mem
    ext action
    exact ⟨fun same => same ▸ offered,
      fun allowed => allows_skipped ((skipped_trail running).mp skipped) allowed offered⟩
  · exact menu_trail running log

theorem act_trail (running : stage.count < 4) {action : Choice} (allowed : stage.Allows action) :
    rounds.act stage.trail (stage.log stage.mover) action = PMF.pure (stage.signal, ()) := by
  unfold DeadlineGame.act
  split_ifs with skipped
  · have silent := (skipped_trail running).mp skipped
    rcases stage with _ | _ | ⟨_ | _, _⟩ | ⟨_, _ | _, _⟩ | _ <;> first | rfl | cases silent
  · have decides := mt (skipped_trail running).mpr skipped
    rcases stage with _ | _ | ⟨_ | _, _⟩ | ⟨_, _ | _, _⟩ | _ <;> cases action <;>
      first | rfl | exact allowed.elim | exact (decides rfl).elim

theorem Shows.timed (shows_ : stage.Shows state) (running : stage.count < 4) :
    rounds.timed state.1.1 ↔ stage.mover ≠ none := by
  rw [shows_.trail]
  refine ⟨fun timed => mt (skipped_trail running).mpr timed.1, fun decides =>
    ⟨mt (skipped_trail running).mp decides, Option.some_ne_none _, trivial, ?_⟩⟩
  exact (count_trail stage).trans_lt running

/-- A move adds one result and one fact. -/
private theorem Shows.advance (shows_ : stage.Shows state) (running : stage.count < 4)
    {choice : Option Choice} {result : Option (Option Bool)} {fact : Option (Choice × Unit)}
    (valid : result = none → rounds.timed state.1.1)
    (trail : (stage.next choice).trail = result :: stage.trail)
    (log : ∀ who, (stage.next choice).log who =
      if who = stage.mover then fact :: stage.log who else stage.log who) :
    (stage.next choice).Shows
      (rounds.game.next state (extend state.1 result, note (state.2 stage.mover) fact)) := by
  refine ⟨?_, fun who => ?_⟩
  · refine (extend_val ⟨state.1.2, shows_.length.trans_lt running, valid⟩).trans ?_
    rw [shows_.trail, trail]
  · rw [log, ← shows_.log who]
    change (Function.update state.2 (rounds.game.mover state.1) _ who).1 = _
    rw [shows_.mover running, Function.update_apply]
    split_ifs with own
    · subst own
      exact note_val (shows_.room _)
    · rfl

/-- An action leads to the next stage. -/
theorem Shows.act (shows_ : stage.Shows state) (running : stage.count < 4) {action : Choice}
    (allowed : stage.Allows action) : ∃ child,
      rounds.game.move state.1 (state.2 stage.mover) (some action) = PMF.pure child ∧
        (stage.next (some action)).Shows (rounds.game.next state child) := by
  refine ⟨_, ?_, shows_.advance running (result := some stage.signal) (fact := some (action, ()))
    nofun (trail_act allowed) (log_act allowed)⟩
  change (rounds.act state.1.1 (state.2 stage.mover).1 action).map _ = _
  rw [shows_.log, shows_.trail, act_trail running allowed]
  exact PMF.pure_map _ _

/-- A failure leads to the next stage as well. -/
theorem Shows.fail (shows_ : stage.Shows state) (running : stage.count < 4)
    (decides : stage.mover ≠ none) : ∃ child,
      rounds.game.move state.1 (state.2 stage.mover) none = PMF.pure child ∧
        (stage.next none).Shows (rounds.game.next state child) :=
  ⟨_, rfl, shows_.advance running (fun _ => (shows_.timed running).mpr decides)
    (trail_fail decides) (log_fail decides)⟩

/-! ## Offers -/

theorem Shows.leaf (shows_ : stage.Shows state) :
    rounds.game.Leaf state.1 ↔ ¬ stage.count < 4 := by
  refine leaf_iff.trans ?_
  rw [shows_.length]
  rfl

theorem Shows.offers_act (shows_ : stage.Shows state) (running : stage.count < 4)
    {action : Choice} (record : rounds.Record) :
    some action ∈ rounds.game.menu state.1 record ↔ stage.Allows action := by
  change action ∈ rounds.options state.1.1 record.1 ↔ _
  rw [shows_.trail, options_trail running]
  rfl

theorem Shows.offers_pass (shows_ : stage.Shows state) (running : stage.count < 4)
    (record : rounds.Record) :
    none ∈ rounds.game.menu state.1 record ↔ stage.mover ≠ none :=
  shows_.timed running

/-! ## Every play -/

theorem running_of_mover (decides : stage.mover ≠ none) : stage.count < 4 := by
  cases stage <;> first | exact absurd rfl decides | simp [count]

theorem allows_skipped_open (skipped : stage.mover = none) {action : Choice}
    (allowed : stage.Allows action) : action = .open := by
  cases stage <;> cases action <;> first | rfl | exact allowed.elim | cases skipped

/-- Every move leads to the next stage. -/
theorem Shows.move (shows_ : stage.Shows state) (canonical : stage.Canonical)
    (running : stage.count < 4) {choice : Option Choice}
    (offered : choice ∈ rounds.game.menu state.1 (state.2 stage.mover)) : ∃ child,
      rounds.game.move state.1 (state.2 stage.mover) choice = PMF.pure child ∧
        (stage.next choice).Shows (rounds.game.next state child) ∧
          (stage.next choice).Canonical ∧ (stage.mover = none → choice = some .open) := by
  cases choice with
  | none =>
      have decides := (shows_.offers_pass running _).mp offered
      obtain ⟨child, moved, after⟩ := shows_.fail running decides
      have skips (skipped : stage.mover = none) : none = some Choice.open :=
        absurd skipped decides
      exact ⟨child, moved, after, canonical_next canonical _ skips, skips⟩
  | some action =>
      have allowed := (shows_.offers_act running _).mp offered
      obtain ⟨child, moved, after⟩ := shows_.act running allowed
      have skips (skipped : stage.mover = none) : some action = some Choice.open :=
        congrArg some (allows_skipped_open skipped allowed)
      exact ⟨child, moved, after, canonical_next canonical _ skips, skips⟩

/-- Every reached state shows a stage. -/
theorem shows_of_trace : ∀ {state : rounds.game.State}, rounds.game.arena.Trace state →
    ∃ stage, Canonical stage ∧ stage.Shows state
  | _, .start => ⟨.start, trivial, rfl, fun _ => rfl⟩
  | _, .extend prior joint legal reached => by
      obtain ⟨stage, canonical, shows_⟩ := shows_of_trace prior
      obtain ⟨choice, child, offered, support, rfl, -⟩ := RecordGame.exists_move legal reached
      have running : stage.count < 4 := not_not.mp (mt shows_.leaf.mpr legal.1)
      rw [shows_.mover running] at offered support
      obtain ⟨other, moved, after, canonical', -⟩ := shows_.move canonical running offered
      rw [moved, PMF.mem_support_pure_iff] at support
      exact ⟨_, canonical', support ▸ after⟩

end DeadlineOddsEvens.Stage

end Vegas
