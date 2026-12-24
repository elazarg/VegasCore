module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DeadlineOddsEvens.Stages

@[expose] public section

/-! # Play of the deadline game goes through the stages

At a stage, the owner of the next event acts, and the next stage follows, or it
waits. After waiting it can only fail, which leads to the next stage as well.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability DeadlineGame

namespace DeadlineOddsEvens

/-- The game in which a player may withhold a message but not send it late. -/
abbrev timely (q : ℝ) (positive : 0 < q) (proper : q ≤ 1) : RecordGame :=
  (game q positive proper).game (game q positive proper).second

namespace Stage

variable {q : ℝ} {positive : 0 < q} {proper : q ≤ 1} {stage : Stage}
  {state : (timely q positive proper).State}

/-- The state shows this stage, after the given steps. -/
structure Shows (stage : Stage) (extra : List (Step (Option Bool) Unit))
    (state : (timely q positive proper).State) : Prop where
  trail : state.1.1 = extra ++ stage.trail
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

theorem Shows.mover (shows_ : stage.Shows [] state) (running : stage.count < 4) :
    (timely q positive proper).mover state.1 = stage.mover := by
  change (game q positive proper).owner (past state.1.1) = _
  rw [shows_.trail]
  exact owner_trail running

theorem Shows.waiting (shows_ : stage.Shows [] state) : waiting state.1.1 = false := by
  rw [shows_.trail]
  exact waiting_trail stage

theorem Shows.length (shows_ : stage.Shows [] state) : (past state.1.1).length = stage.count := by
  rw [shows_.trail]
  exact count_trail stage

theorem Shows.room {extra : List (Step (Option Bool) Unit)} (shows_ : stage.Shows extra state)
    (who : Option Bool) : (state.2 who).1.length < (game q positive proper).length := by
  rw [shows_.log]
  exact (log_length stage who).trans_lt (by decide : 2 < 4)

theorem menu_trail (running : stage.count < 4) (log : (game q positive proper).Log) :
    (game q positive proper).menu (past stage.trail) log = {action | stage.Allows action} := by
  change (if (past (D := game q positive proper) stage.trail).length < 2 then _ else _) = _
  rw [count_trail]
  rcases stage with _ | _ | _ | _ | _
  · rw [ite_eq_left (by decide)]
    ext action
    cases action <;> simp [Allows]
  · rw [ite_eq_left (by simp [count])]
    ext action
    cases action <;> simp [Allows]
  · rw [ite_eq_right (by simp [count])]
    ext action
    cases action <;> simp [Allows]
  · rw [ite_eq_right (by simp [count])]
    ext action
    cases action <;> simp [Allows]
  · exact absurd running (lt_irrefl _)

private theorem allows_skipped (skipped : stage.mover = none) {action other : Choice}
    (allowed : stage.Allows action) (allowed' : stage.Allows other) : action = other := by
  cases stage <;> cases action <;> cases other <;>
    first | rfl | exact allowed.elim | exact allowed'.elim | cases skipped

theorem options_trail (running : stage.count < 4) (log : (game q positive proper).Log) :
    (game q positive proper).options (past stage.trail) log = {action | stage.Allows action} := by
  unfold options
  split_ifs with skipped
  · have offered := (Set.ext_iff.mp (menu_trail running log) _).mp
      ((game q positive proper).menu_nonempty (past stage.trail) log).some_mem
    ext action
    exact ⟨fun same => same ▸ offered,
      fun allowed => allows_skipped ((skipped_trail running).mp skipped) allowed offered⟩
  · exact menu_trail running log

theorem act_trail (running : stage.count < 4) {action : Choice} (allowed : stage.Allows action) :
    (game q positive proper).act (past stage.trail) (stage.log stage.mover) action =
      PMF.pure (stage.signal, ()) := by
  unfold DeadlineGame.act
  split_ifs with skipped
  · have silent := (skipped_trail running).mp skipped
    rcases stage with _ | _ | ⟨_ | _, _⟩ | ⟨_, _ | _, _⟩ | _ <;> first | rfl | cases silent
  · have decides := mt (skipped_trail (positive := positive) (proper := proper) running).mpr skipped
    rcases stage with _ | _ | ⟨_ | _, _⟩ | ⟨_, _ | _, _⟩ | _ <;> cases action <;>
      first | rfl | exact allowed.elim | exact (decides rfl).elim

theorem Shows.timed (shows_ : stage.Shows [] state) (running : stage.count < 4) :
    (game q positive proper).timed (past state.1.1) ↔ stage.mover ≠ none := by
  rw [shows_.trail]
  refine ⟨fun timed => mt (skipped_trail running).mpr timed.1, fun decides =>
    ⟨mt (skipped_trail running).mp decides, Option.some_ne_none _, trivial, ?_⟩⟩
  exact (count_trail stage).trans_lt running

private theorem next_record {mover : Option Bool}
    (moves : (timely q positive proper).mover state.1 = mover)
    (child : (game q positive proper).Node × (game q positive proper).Record) (who : Option Bool) :
    ((timely q positive proper).next state child).2 who =
      if who = mover then child.2 else state.2 who := by
  subst moves
  exact Function.update_apply ..

/-- An action leads to the next stage. -/
theorem Shows.act (shows_ : stage.Shows [] state) (running : stage.count < 4) {action : Choice}
    (allowed : stage.Allows action) : ∃ child,
      (timely q positive proper).move state.1 (state.2 stage.mover) (some action) =
        PMF.pure child ∧
      (stage.next (some action)).Shows [] ((timely q positive proper).next state child) := by
  have valid : Valid (.sent stage.signal :: state.1.1) :=
    ⟨state.1.2, shows_.waiting, shows_.length.trans_lt running⟩
  refine ⟨(extend state.1 (.sent stage.signal), note (state.2 stage.mover) (.acted action ())),
    ?_, ?_, fun who => ?_⟩
  · change DeadlineGame.move state.1 (state.2 stage.mover) (some action) = _
    simp only [DeadlineGame.move, shows_.waiting, Bool.false_eq_true, ite_false, included]
    rw [shows_.log, shows_.trail]
    exact (congrArg (PMF.map _) (act_trail running allowed)).trans (PMF.pure_map _ _)
  · refine (extend_val valid).trans ?_
    rw [shows_.trail]
    exact (trail_act allowed).symm
  · rw [log_act allowed, ← shows_.log who, next_record (shows_.mover running)]
    split_ifs with own
    · subst own
      exact note_val (shows_.room _)
    · rfl

/-- Waiting shows. -/
theorem Shows.wait (shows_ : stage.Shows [] state) (running : stage.count < 4)
    (decides : stage.mover ≠ none) : ∃ child,
      (timely q positive proper).move state.1 (state.2 stage.mover) none = PMF.pure child ∧
      stage.Shows [.wait] ((timely q positive proper).next state child) := by
  have valid : Valid (.wait :: state.1.1) :=
    ⟨state.1.2, shows_.waiting, (shows_.timed running).mpr decides⟩
  refine ⟨(extend state.1 .wait, state.2 stage.mover), ?_, ?_, fun who => ?_⟩
  · change DeadlineGame.move state.1 (state.2 stage.mover) none = _
    simp only [DeadlineGame.move, shows_.waiting, Bool.false_eq_true, ite_false]
  · refine (extend_val valid).trans ?_
    rw [shows_.trail]
    rfl
  · rw [← shows_.log who, next_record (shows_.mover running)]
    split_ifs with own
    · rw [own]
    · rfl

theorem Shows.mover_wait (shows_ : stage.Shows [.wait] state) (running : stage.count < 4) :
    (timely q positive proper).mover state.1 = stage.mover := by
  change (game q positive proper).owner (past state.1.1) = _
  rw [shows_.trail]
  exact owner_trail running

/-- After waiting, the player fails, and the next stage follows. -/
theorem Shows.fail (shows_ : stage.Shows [.wait] state) (running : stage.count < 4)
    (decides : stage.mover ≠ none) : ∃ child,
      (timely q positive proper).move state.1 (state.2 stage.mover) none = PMF.pure child ∧
      (stage.next none).Shows [] ((timely q positive proper).next state child) := by
  have waited : DeadlineGame.waiting state.1.1 = true := by
    rw [shows_.trail]
    rfl
  have valid : Valid (.failed none :: state.1.1) := ⟨state.1.2, waited⟩
  refine ⟨(extend state.1 (.failed none), note (state.2 stage.mover) .quiet), ?_, ?_, fun who => ?_⟩
  · change DeadlineGame.move state.1 (state.2 stage.mover) none = _
    simp only [DeadlineGame.move, waited, ite_true]
  · refine (extend_val valid).trans ?_
    rw [shows_.trail]
    exact (trail_fail decides).symm
  · rw [log_fail decides, ← shows_.log who, next_record (shows_.mover_wait running)]
    split_ifs with own
    · subst own
      exact note_val (shows_.room _)
    · rfl

/-! ## Offers -/

theorem Shows.leaf (shows_ : stage.Shows [] state) :
    (timely q positive proper).Leaf state.1 ↔ ¬ stage.count < 4 := by
  refine leaf_iff.trans ?_
  rw [shows_.length]
  rfl

theorem Shows.waited (shows_ : stage.Shows [.wait] state) :
    DeadlineGame.waiting state.1.1 = true := by
  rw [shows_.trail]
  rfl

theorem Shows.not_leaf_wait (shows_ : stage.Shows [.wait] state) :
    ¬ (timely q positive proper).Leaf state.1 := fun leaf =>
  leaf_iff.mp leaf ((Valid.bound state.1.2).2.1 shows_.waited)

theorem Shows.offers_act (shows_ : stage.Shows [] state) (running : stage.count < 4)
    {action : Choice} (record : (game q positive proper).Record) :
    some action ∈ (timely q positive proper).menu state.1 record ↔ stage.Allows action := by
  refine act_mem.trans ?_
  rw [show state.1.1 = stage.trail from shows_.trail, options_trail running]
  refine and_iff_left fun waits => ?_
  exact absurd ((waiting_trail stage).symm.trans waits) Bool.false_ne_true

theorem Shows.offers_pass (shows_ : stage.Shows [] state) (running : stage.count < 4)
    (record : (game q positive proper).Record) :
    none ∈ (timely q positive proper).menu state.1 record ↔ stage.mover ≠ none := by
  refine pass_mem.trans ?_
  rw [shows_.waiting, shows_.timed running]
  refine (or_iff_right Bool.false_ne_true).trans (and_iff_left fun waits => ?_)
  exact absurd (shows_.waiting.symm.trans waits) Bool.false_ne_true

theorem Shows.offers_wait (shows_ : stage.Shows [.wait] state) {choice : Option Choice}
    {record : (game q positive proper).Record}
    (offered : choice ∈ (timely q positive proper).menu state.1 record) : choice = none := by
  cases choice with
  | none => rfl
  | some action => exact absurd shows_.waited ((act_mem.mp offered).2 shows_.waited)

/-! ## Every play -/

theorem running_of_mover (decides : stage.mover ≠ none) : stage.count < 4 := by
  cases stage <;> first | exact absurd rfl decides | simp [count]

theorem allows_skipped_open (skipped : stage.mover = none) {action : Choice}
    (allowed : stage.Allows action) : action = .open := by
  cases stage <;> cases action <;> first | rfl | exact allowed.elim | cases skipped

/-- Every reached state shows a stage, or a stage after which the player waited. -/
theorem shows_of_trace : ∀ {state : (timely q positive proper).State},
    (timely q positive proper).arena.Trace state →
    (∃ stage, Canonical stage ∧ stage.Shows [] state) ∨
      ∃ stage, Canonical stage ∧ stage.mover ≠ none ∧ stage.Shows [.wait] state
  | _, .start => .inl ⟨.start, trivial, rfl, fun _ => rfl⟩
  | _, .extend prior joint legal reached => by
      have earlier := shows_of_trace prior
      obtain ⟨choice, child, offered, support, rfl, -⟩ := RecordGame.exists_move legal reached
      rcases earlier with ⟨stage, canonical, shows_⟩ | ⟨stage, canonical, decides, shows_⟩
      · have running : stage.count < 4 := not_not.mp (mt shows_.leaf.mpr legal.1)
        rw [shows_.mover running] at offered support
        cases choice with
        | none =>
            have decides := (shows_.offers_pass running _).mp offered
            obtain ⟨other, moved, after⟩ := shows_.wait running decides
            rw [moved, PMF.mem_support_pure_iff] at support
            exact .inr ⟨stage, canonical, decides, support ▸ after⟩
        | some action =>
            have allowed := (shows_.offers_act running _).mp offered
            obtain ⟨other, moved, after⟩ := shows_.act running allowed
            rw [moved, PMF.mem_support_pure_iff] at support
            exact .inl ⟨_, canonical_next canonical _ fun skipped =>
              congrArg some (allows_skipped_open skipped allowed), support ▸ after⟩
      · have running := running_of_mover decides
        rw [shows_.mover_wait running] at offered support
        obtain rfl := shows_.offers_wait offered
        obtain ⟨other, moved, after⟩ := shows_.fail running decides
        rw [moved, PMF.mem_support_pure_iff] at support
        exact .inl ⟨_, canonical_next canonical _ fun skipped => absurd skipped decides,
          support ▸ after⟩

end Stage

end DeadlineOddsEvens

end Vegas
