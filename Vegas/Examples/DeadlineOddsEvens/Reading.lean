module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DeadlineOddsEvens.Moves
public import Vegas.Examples.DeadlineOddsEvens.Views
public import Vegas.Game.SourceInformation
public import GameTheoryExtensions.Analysis.Protocol.Padding

@[expose] public section

/-! # Reading the deadline game as the program

The program `Vegas.Examples.OddsEvens.program` lets a player fail at each of its
instructions. The deadline game lets a player wait and then fail. It has more
moves: after waiting, a player has to fail, and a third player takes over the
skipped events. All of these are forced, so the deadline game is a padding of
the program (`Vegas.DeadlineOddsEvens.pads`).

An accepted binding of the program can always be opened here, because the
deadline game has no other bindings.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability SourceProgram DeadlineGame
open Examples.OddsEvens (program setup)

namespace DeadlineOddsEvens

/-- The rules of the program, in which a player may fail at each instruction. -/
abbrev rules : ExecutionProtocol Bool := setup.executionProtocol (.values program)

/-- What the players of the program observe. -/
abbrev observed : InformationModel rules := setup.informationModel (.values program)

/-! ## The program's state in the deadline game -/

/-- The bit in a player's log. -/
def bit : List (Fact Choice Unit) → Option Bool
  | [] => none
  | [.acted (.bind bit) _] => some bit
  | _ :: log => bit log

/-- The player's last action was an opening. -/
def revealed : List (Fact Choice Unit) → Bool
  | .acted .open _ :: _ => true
  | _ => false

namespace Stage

/-- The stage with these private logs after a number of events. -/
def ofLogs (events : ℕ) (even odd : List (Fact Choice Unit)) : Stage :=
  match events with
  | 0 => start
  | 1 => one (bit even)
  | 2 => two (bit even) (bit odd)
  | 3 => three (bit even) (bit odd) ((bit even).isNone || revealed even)
  | _ => four (bit even) (bit odd) ((bit even).isNone || revealed even)
      ((bit odd).isNone || revealed odd)

variable {q : ℝ} {positive : 0 < q} {proper : q ≤ 1} {stage : Stage}
  {state : (timely q positive proper).State}

/-- The stage that a state of the deadline game shows. A player that has waited
has failed. -/
def ofState (state : (timely q positive proper).State) : Stage :=
  ofLogs ((past state.1.1).length + (waiting state.1.1).toNat) (state.2 (some false)).1
    (state.2 (some true)).1

theorem ofLogs_log (canonical : stage.Canonical) :
    ofLogs stage.count (stage.log (some false)) (stage.log (some true)) = stage := by
  rcases stage with _ | ⟨_ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _, _ | _⟩ |
    ⟨_ | _, _ | _, _ | _, _ | _⟩ <;>
  first
    | rfl
    | exact absurd (canonical rfl) Bool.false_ne_true
    | exact absurd (canonical.1 rfl) Bool.false_ne_true
    | exact absurd (canonical.2 rfl) Bool.false_ne_true

theorem ofLogs_wait (canonical : stage.Canonical) (decides : stage.mover ≠ none) :
    ofLogs (stage.count + 1) (stage.log (some false)) (stage.log (some true)) =
      stage.next none := by
  rcases stage with _ | ⟨_ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _, _ | _⟩ | _ <;>
  first
    | rfl
    | exact absurd rfl decides
    | exact absurd (canonical rfl) Bool.false_ne_true

theorem Shows.ofState (shows_ : stage.Shows [] state) (canonical : stage.Canonical) :
    ofState state = stage := by
  unfold Stage.ofState
  rw [shows_.waiting, shows_.length, shows_.log, shows_.log]
  exact ofLogs_log canonical

theorem Shows.ofState_wait (shows_ : stage.Shows [.wait] state) (canonical : stage.Canonical)
    (decides : stage.mover ≠ none) : Stage.ofState state = stage.next none := by
  unfold Stage.ofState
  have length : (past state.1.1).length = stage.count := by
    rw [shows_.trail]
    exact count_trail stage
  rw [shows_.waited, length, shows_.log, shows_.log]
  exact ofLogs_wait canonical decides

end Stage

/-- How to read the deadline game as the program. A failure of the program is
the decision to wait. -/
def reading (q : ℝ) (positive : 0 < q) (proper : q ≤ 1) :
    observed.Reading (timely q positive proper).model where
  seat := some
  read state := some (Stage.ofState state).spot
  translate := Stage.translate
  origin := setup.entered (.values program) rfl

variable {q : ℝ} {positive : 0 < q} {proper : q ≤ 1} {stage : Stage}
  {state : (timely q positive proper).State}

theorem active_iff (stage : Stage) (who : Bool) :
    rules.active (some stage.spot) who ↔ stage.mover = some who := by
  change ProtocolView.actor who program (ProtocolState.observe who program stage.spot) = _ ↔ _
  rw [Stage.actor_spot]

theorem terminal_iff (stage : Stage) : rules.terminal (some stage.spot) ↔ stage.count = 4 :=
  stage.terminal_spot

private theorem moved {stage : Stage} (joint : Bool → Option (OwnAction Bool simpleExpr))
    {turn : Option Choice} (step : ProtocolState.step program stage.spot joint =
      PMF.pure (stage.next turn).spot) :
    setup.protocolStep (some stage.spot) joint = PMF.pure (some (stage.next turn).spot) :=
  (congrArg (PMF.map some) step).trans (PMF.pure_map _ _)

/-- What a player may do at its decision, or at a skipped event. -/
theorem menu_shows (shows_ : stage.Shows [] state) (running : stage.count < 4) :
    (timely q positive proper).menu state.1 (state.2 stage.mover) =
      {choice | (choice = none → stage.mover ≠ none) ∧
        ∀ action, choice = some action → stage.Allows action} := by
  ext choice
  cases choice with
  | none => exact (shows_.offers_pass running _).trans ⟨fun decides => ⟨fun _ => decides, nofun⟩,
      fun offered => offered.1 rfl⟩
  | some action => exact (shows_.offers_act running _).trans ⟨fun allowed =>
      ⟨nofun, fun _ same => Option.some.inj same ▸ allowed⟩, fun offered => offered.2 _ rfl⟩

/-- Every move leads to the next stage, or to a state in which the player has
waited, which reads the same as its failure. -/
theorem step_shows (shows_ : stage.Shows [] state) (canonical : stage.Canonical)
    (running : stage.count < 4)
    (joint : {joint : Option Bool → Option (Option Choice) //
      (timely q positive proper).arena.Legal state joint}) :
    ∃ choice target, joint.1 stage.mover = some choice ∧
      (timely q positive proper).arena.step state joint = PMF.pure target ∧
        Stage.ofState target = stage.next choice ∧ (stage.mover = none → choice = some .open) := by
  have moves := shows_.mover running
  have allowed := (timely q positive proper).arena.legalOption_of_legal joint.2 stage.mover
  obtain ⟨choice, chosen⟩ := allowed.exists_eq_some_of_active _
    ⟨mt shows_.leaf.mp (not_not.mpr running), moves⟩
  rw [chosen] at allowed
  have offered : choice ∈ (timely q positive proper).menu state.1 (state.2 stage.mover) := allowed.2
  rw [menu_shows shows_ running] at offered
  have stepped (child) (move : (timely q positive proper).move state.1 (state.2 stage.mover)
      choice = PMF.pure child) : (timely q positive proper).arena.step state joint =
        PMF.pure ((timely q positive proper).next state child) := by
    change (((timely q positive proper).move state.1
      (state.2 ((timely q positive proper).mover state.1))
      ((joint.1 ((timely q positive proper).mover state.1)).getD default)).map _) = _
    rw [moves, chosen, Option.getD_some, move, PMF.pure_map]
  cases choice with
  | none =>
      have decides := offered.1 rfl
      obtain ⟨child, move, after⟩ := shows_.wait running decides
      exact ⟨none, _, chosen, stepped child move, after.ofState_wait canonical decides,
        fun skipped => absurd skipped decides⟩
  | some action =>
      have allowed := offered.2 action rfl
      have skips (skipped : stage.mover = none) : some action = some Choice.open :=
        congrArg some (Stage.allows_skipped_open skipped allowed)
      obtain ⟨child, move, after⟩ := shows_.act running allowed
      exact ⟨some action, _, chosen, stepped child move,
        after.ofState (Stage.canonical_next canonical _ skips), skips⟩

/-- After waiting, only failure is left. -/
theorem pauses (shows_ : stage.Shows [.wait] state) (canonical : stage.Canonical)
    (decides : stage.mover ≠ none) : (reading q positive proper).Pauses state := by
  have running := Stage.running_of_mover decides
  have moves := shows_.mover_wait running
  refine ⟨fun j _ first offered second offered' =>
    (shows_.offers_wait offered).trans (shows_.offers_wait offered').symm, ?_⟩
  obtain ⟨child, move, after⟩ := shows_.fail running decides
  refine ⟨(timely q positive proper).next state child, ?_, fun joint => ?_⟩
  · refine congrArg (fun stage : Stage => some stage.spot) ?_
    rw [shows_.ofState_wait canonical decides]
    exact after.ofState (Stage.canonical_next canonical _ fun skipped => absurd skipped decides)
  · have allowed := (timely q positive proper).arena.legalOption_of_legal joint.2 stage.mover
    obtain ⟨choice, chosen⟩ := allowed.exists_eq_some_of_active _ ⟨shows_.not_leaf_wait, moves⟩
    rw [chosen] at allowed
    obtain rfl := shows_.offers_wait allowed.2
    change (((timely q positive proper).move state.1
      (state.2 ((timely q positive proper).mover state.1))
      ((joint.1 ((timely q positive proper).mover state.1)).getD default)).map _) = _
    rw [moves, chosen, Option.getD_some, move, PMF.pure_map]

private theorem binding_bijOn {who : Bool} {available : Set (OwnAction Bool simpleExpr)}
    {offers : Set (Option Choice)}
    (actions : ∀ action, action ∈ available ↔ ∃ choice : Option (PublicationResult Bool),
      choice ≠ some .failure ∧ action = .commit who (if who then 1 else 0) BaseTy.bool choice)
    (binds : ∀ choice, choice ∈ offers ↔
      ∀ action, choice = some action → ∃ bit, action = .bind bit) :
    Set.BijOn (Stage.translate who) available offers := by
  refine ⟨fun action offered => ?_, fun action offered action' offered' same => ?_,
    fun choice offered => ?_⟩
  · obtain ⟨choice, admitted, rfl⟩ := (actions action).mp offered
    rw [Stage.translate_commit]
    rcases choice with _ | _ | bit
    · exact (binds _).mpr nofun
    · exact absurd rfl admitted
    · exact (binds _).mpr fun _ same => ⟨bit, (Option.some.inj same).symm⟩
  · obtain ⟨choice, admitted, rfl⟩ := (actions action).mp offered
    obtain ⟨choice', admitted', rfl⟩ := (actions action').mp offered'
    rw [Stage.translate_commit, Stage.translate_commit] at same
    rcases choice with _ | _ | bit <;> rcases choice' with _ | _ | bit' <;>
      first | exact absurd rfl admitted | exact absurd rfl admitted' | cases same; rfl | cases same
  · cases choice with
    | none => exact ⟨_, (actions _).mpr ⟨none, nofun, rfl⟩, Stage.translate_commit who none⟩
    | some action =>
        obtain ⟨bit, rfl⟩ := (binds _).mp offered _ rfl
        exact ⟨_, (actions _).mpr ⟨some (.success bit), nofun, rfl⟩,
          Stage.translate_commit who (some (.success bit))⟩

private theorem opening_bijOn {who : Bool} {name : VarId}
    {available : Set (OwnAction Bool simpleExpr)} {offers : Set (Option Choice)}
    (actions : ∀ action, action ∈ available ↔ ∃ discloses, action = .reveal who name discloses)
    (opens : ∀ choice, choice ∈ offers ↔ ∀ action, choice = some action → action = .open) :
    Set.BijOn (Stage.translate who) available offers := by
  refine ⟨fun action offered => ?_, fun action offered action' offered' same => ?_,
    fun choice offered => ?_⟩
  · obtain ⟨discloses, rfl⟩ := (actions action).mp offered
    cases discloses
    · exact (opens _).mpr nofun
    · exact (opens _).mpr fun _ same => (Option.some.inj same).symm
  · obtain ⟨discloses, rfl⟩ := (actions action).mp offered
    obtain ⟨discloses', rfl⟩ := (actions action').mp offered'
    cases discloses <;> cases discloses' <;> first | rfl | cases same
  · cases choice with
    | none => exact ⟨_, (actions _).mpr ⟨false, rfl⟩, rfl⟩
    | some action =>
        obtain rfl := (opens _).mp offered _ rfl
        exact ⟨_, (actions _).mpr ⟨true, rfl⟩, rfl⟩

/-- The options of the program correspond to those of the deadline game. -/
theorem translate_bijOn {who : Bool} (decides : stage.mover = some who) :
    Set.BijOn (Stage.translate who) (rules.available (some stage.spot) who)
      {choice | (choice = none → stage.mover ≠ none) ∧
        ∀ action, choice = some action → stage.Allows action} := by
  have waits : stage.mover ≠ none := decides ▸ Option.some_ne_none _
  have admits {choice : Option (PublicationResult Bool)} :
      CommitmentAdmission.values.Admits choice ↔ choice ≠ some .failure := by
    rcases choice with _ | _ | _ <;> simp [CommitmentAdmission.Admits]
  have allows (choice : Option Choice) :
      choice ∈ {choice | (choice = none → stage.mover ≠ none) ∧
        ∀ action, choice = some action → stage.Allows action} ↔
      ∀ action, choice = some action → stage.Allows action := and_iff_right fun _ => waits
  rcases stage with _ | first | ⟨_ | first, second⟩ | ⟨first, _ | second, opens⟩ | _ <;>
    cases decides
  · refine binding_bijOn (who := false) (fun action => exists_congr fun choice =>
      and_congr admits Iff.rfl) fun choice => (allows choice).trans ?_
    refine forall₂_congr fun action _ => ?_
    cases action <;> simp [Stage.Allows]
  · refine binding_bijOn (who := true) (fun action => exists_congr fun choice =>
      and_congr admits Iff.rfl) fun choice => (allows choice).trans ?_
    refine forall₂_congr fun action _ => ?_
    cases action <;> simp [Stage.Allows]
  · refine opening_bijOn (fun action => Iff.rfl) fun choice => (allows choice).trans ?_
    refine forall₂_congr fun action _ => ?_
    cases action <;> simp [Stage.Allows]
  · refine opening_bijOn (fun action => Iff.rfl) fun choice => (allows choice).trans ?_
    refine forall₂_congr fun action _ => ?_
    cases action <;> simp [Stage.Allows]

theorem read_shows (shows_ : stage.Shows [] state) (canonical : stage.Canonical) :
    (reading q positive proper).read state = some stage.spot :=
  congrArg (fun stage : Stage => some stage.spot) (shows_.ofState canonical)

theorem matches_ (shows_ : stage.Shows [] state) (canonical : stage.Canonical)
    (running : stage.count < 4) : (reading q positive proper).Matches state where
  running := by
    rw [read_shows shows_ canonical, terminal_iff]
    exact running.ne
  decides who acts := by
    rw [read_shows shows_ canonical] at acts ⊢
    have decides := (active_iff stage who).mp acts
    refine ⟨⟨mt shows_.leaf.mp (not_not.mpr running), (shows_.mover running).trans decides⟩, ?_⟩
    have offers := menu_shows shows_ running
    rw [show state.2 stage.mover = state.2 (some who) from congrArg _ decides] at offers
    exact (congrArg (Set.BijOn (Stage.translate who) (rules.available (some stage.spot) who))
      offers).mpr (translate_bijOn decides)
  forced j acts := by
    have moves : stage.mover = j := (shows_.mover running).symm.trans acts.2
    subst moves
    rw [read_shows shows_ canonical]
    cases decides : stage.mover with
    | some who => exact .inl ⟨who, rfl, (active_iff stage who).mpr decides⟩
    | none =>
        refine .inr ?_
        have offers := menu_shows shows_ running
        rw [decides] at offers
        change ((timely q positive proper).menu state.1 (state.2 none)).Subsingleton
        rw [offers]
        have single {choice : Option Choice}
            (offered : (choice = none → (none : Option Bool) ≠ none) ∧
              ∀ action, choice = some action → stage.Allows action) : choice = some .open := by
          cases choice with
          | none => exact absurd rfl (offered.1 rfl)
          | some action =>
              exact congrArg some (Stage.allows_skipped_open decides (offered.2 _ rfl))
        exact fun first offered second offered' => (single offered).trans (single offered').symm
  step joint joint' corresponds := by
    obtain ⟨choice, target, chosen, stepped, next, skips⟩ :=
      step_shows shows_ canonical running joint'
    rw [stepped, PMF.pure_map]
    change PMF.pure (some (Stage.ofState target).spot) =
      setup.protocolStep ((reading q positive proper).read state) joint.1
    have legality (own : Bool → Option (OwnAction Bool simpleExpr))
        (legal : rules.Legal ((reading q positive proper).read state) own) :
        rules.Legal (some stage.spot) own := read_shows shows_ canonical ▸ legal
    have legal := rules.legalOption_of_legal (legality joint.1 joint.2)
    rw [next]
    refine ((congrArg (fun before => setup.protocolStep before joint.1)
      (read_shows shows_ canonical)).trans (moved joint.1 ?_)).symm
    cases decides : stage.mover with
    | none =>
        rw [skips decides]
        exact Stage.step_spot_skipped running decides joint.1
    | some who =>
        obtain ⟨action, own⟩ :=
          (legal who).exists_eq_some_of_active _ ((active_iff stage who).mpr decides)
        have offered := legal who
        rw [own] at offered
        have same := corresponds who action own
        rw [decides] at chosen
        obtain rfl := Option.some.inj (chosen.symm.trans same)
        exact Stage.step_spot decides joint.1 offered.2 own
  faithful joint := by
    obtain ⟨_, target, _, stepped, _⟩ := step_shows shows_ canonical running joint
    rw [stepped, PMF.support_pure]
    exact Set.injOn_singleton _ _

private theorem mover_parity {who : Bool} (decides : stage.mover = some who) :
    (stage.count % 2 == 1) = who := by
  rcases stage with _ | first | ⟨_ | first, second⟩ | ⟨first, _ | second, opens⟩ | _ <;>
    cases decides <;> simp [Stage.count]

private theorem count_next (running : stage.count < 4) (choice : Option Choice) :
    (stage.next choice).count = stage.count + 1 := by
  cases stage with
  | four => exact absurd running (lt_irrefl _)
  | _ => rcases choice with _ | _ | _ <;> rfl

private theorem next_mover (decides : stage.mover ≠ none) (choice : Option Choice) :
    (stage.next choice).mover ≠ stage.mover := by
  intro same
  obtain ⟨who, mover⟩ := Option.ne_none_iff_exists'.mp decides
  have parity := mover_parity mover
  have parity' := mover_parity (same.trans mover)
  rw [count_next (Stage.running_of_mover decides), ← parity] at parity'
  rcases Nat.mod_two_eq_zero_or_one stage.count with even | odd
  · simp [Nat.add_mod, even] at parity'
  · simp [Nat.add_mod, odd] at parity'

/-- A player decides at a state that shows one of its stages. -/
theorem decides_iff (history : (timely q positive proper).arena.History) (who : Bool) :
    (reading q positive proper).Decides who history.state ↔ ∃ stage : Stage,
      stage.Canonical ∧ stage.Shows [] history.state ∧ stage.mover = some who := by
  constructor
  · rintro ⟨matching, acts⟩
    rcases Stage.shows_of_trace history.trace with
      ⟨stage, canonical, shows_⟩ | ⟨stage, canonical, decides, shows_⟩
    · rw [read_shows shows_ canonical] at acts
      exact ⟨stage, canonical, shows_, (active_iff stage who).mp acts⟩
    · have moves := (matching.decides who acts).1.2
      have mover : stage.mover = some who :=
        (shows_.mover_wait (Stage.running_of_mover decides)).symm.trans moves
      have reads : (reading q positive proper).read history.state =
          some (stage.next none).spot :=
        congrArg (fun stage : Stage => some stage.spot) (shows_.ofState_wait canonical decides)
      rw [reads] at acts
      exact absurd (((active_iff _ who).mp acts).trans mover.symm) (next_mover decides none)
  · rintro ⟨stage, canonical, shows_, mover⟩
    refine ⟨matches_ shows_ canonical (Stage.running_of_mover (mover ▸ Option.some_ne_none _)), ?_⟩
    rw [read_shows shows_ canonical]
    exact (active_iff stage who).mpr mover

/-- **The deadline game is a padding of the program.** -/
theorem pads : (reading q positive proper).Pads where
  seat_injective := Option.some_injective _
  tree := setup.protocol_state_injective _
  tree' := (timely q positive proper).state_injective
  alone history _ _ := setup.protocol_singleMover _ history.state
  alone' _ _ _ first second := first.2.symm.trans second.2
  active_running := by
    rintro ⟨state, trace⟩ who acts
    cases state with
    | none => exact acts.elim
    | some state => exact ProtocolState.not_terminal_of_actor who who _ state acts
  active_running' _ _ acts := acts.1
  origin_state := rfl
  origin_certain := setup.entered_certain _ rfl
  origin_first history who acts := setup.entered_first _ rfl history.trace fun start => by
    rw [start] at acts
    exact acts
  terminal history stopped := by
    rcases Stage.shows_of_trace history.trace with
      ⟨stage, canonical, shows_⟩ | ⟨stage, canonical, decides, shows_⟩
    · rw [read_shows shows_ canonical, terminal_iff]
      have over := shows_.leaf.mp stopped
      have := stage.count_le
      omega
    · exact absurd stopped shows_.not_leaf_wait
  cases history running := by
    rcases Stage.shows_of_trace history.trace with
      ⟨stage, canonical, shows_⟩ | ⟨stage, canonical, decides, shows_⟩
    · exact .inr (matches_ shows_ canonical (not_not.mp (mt shows_.leaf.mpr running)))
    · exact .inl (pauses shows_ canonical decides)
  same_info who first second k k' decides state state' := by
    obtain ⟨stage, canonical, shows_, mover⟩ := (decides_iff first who).mp decides
    rw [read_shows shows_ canonical] at state
    have info : (timely q positive proper).model.infoOf (some who) second.trace =
        (timely q positive proper).model.infoOf (some who) first.trace ↔
        (second.state.1, second.state.2 (some who)) =
          (first.state.1, first.state.2 (some who)) := by
      rw [show (timely q positive proper).model.infoOf (some who) second.trace = _ from
          (timely q positive proper).infoOf_eq _ second.trace,
        show (timely q positive proper).model.infoOf (some who) first.trace = _ from
          (timely q positive proper).infoOf_eq _ first.trace]
      rfl
    have views {stage' : Stage} (state' : k'.state = some stage'.spot) :
        observed.infoOf who k'.trace = observed.infoOf who k.trace ↔
          stage'.view who = stage.view who := by
      rw [show observed.infoOf who k'.trace = _ from setup.protocol_info _ who k'.trace,
        show observed.infoOf who k.trace = _ from setup.protocol_info _ who k.trace, state, state']
      exact Option.some_inj
    refine info.trans ?_
    rcases Stage.shows_of_trace second.trace with
      ⟨stage', canonical', shows'⟩ | ⟨stage', canonical', waits, shows'⟩
    · rw [read_shows shows' canonical'] at state'
      rw [views state', ← Stage.same_info mover]
      constructor
      · intro same
        have trail : stage'.trail = stage.trail :=
          (shows'.trail.symm.trans (congrArg (fun seen => seen.1.1) same)).trans shows_.trail
        have own : stage'.log (some who) = stage.log (some who) :=
          ((shows'.log _).symm.trans (congrArg (fun seen => seen.2.1) same)).trans (shows_.log _)
        have seen := (Stage.same_info mover).mp ⟨trail, own⟩
        refine ⟨(decides_iff second who).mpr ⟨stage', canonical', shows', ?_⟩, trail, own⟩
        rw [← Stage.actor_spot who stage', ← mover, ← Stage.actor_spot who stage]
        exact congrArg _ seen
      · rintro ⟨-, trail, own⟩
        exact Prod.ext (Subtype.ext ((shows'.trail.trans trail).trans shows_.trail.symm))
          (Subtype.ext (((shows'.log _).trans own).trans (shows_.log _).symm))
    · constructor
      · intro same
        have node : second.state.1 = first.state.1 := congrArg (fun seen => seen.1) same
        have waited := shows'.waited
        rw [node, shows_.waiting] at waited
        exact absurd waited Bool.false_ne_true
      · rintro ⟨decides', -⟩
        obtain ⟨_, _, plain, _⟩ := (decides_iff second who).mp decides'
        exact absurd (plain.waiting.symm.trans shows'.waited) Bool.false_ne_true

end DeadlineOddsEvens

end Vegas
