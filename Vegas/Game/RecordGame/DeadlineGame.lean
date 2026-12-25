module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Network.Preservation
public import Vegas.Game.RecordGame.Withholding
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-! # Games in which events have deadlines

A deadline game is a fixed number of scheduled events. The owner of an event chooses an
action, which publishes a signal and may give the owner private information. What it can
choose and what the choice does depend on the earlier results and on the owner's own log.

At an event with a deadline the owner may also fail. It is then out of the game. Its later
events are skipped, and its payoff depends only on the actions that it completed.

`Vegas.DeadlineGame.game` is a record game with deadlines
(`Vegas.DeadlineGame.deadlines`). So its players can be obliged to act
(`Vegas.RecordGame.Deadlines.obliged`), and its actions can travel as messages over any
network (`Vegas.RecordGame.Network`). In a deterrent game, failing pays at most what any
complete play pays. Then every equilibrium result of the game in which everyone has to act
is one over every such network (`Vegas.DeadlineGame.Deterrent.results_subset`).
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Math.Probability

/-- A finite sequence of events with deadlines. The results of the events are listed newest
first: a signal, or `none` for a failure. In the same way, a player's log lists its own
events: an action with what the player learned, or `none` for a failure. -/
structure DeadlineGame where
  Player : Type
  Signal : Type
  Private : Type
  Action : Type
  [playerFintype : Fintype Player]
  [playerDecidable : DecidableEq Player]
  [signalFintype : Fintype Signal]
  [signalDecidable : DecidableEq Signal]
  [privateFintype : Fintype Private]
  [privateDecidable : DecidableEq Private]
  [actionFintype : Fintype Action]
  [actionDecidable : DecidableEq Action]
  /-- The number of events. -/
  length : ℕ
  /-- The player whose event is next. -/
  schedule : List (Option Signal) → Player
  /-- The player who takes over the events of players that are out. It has
  nothing to decide at these events, and none of its own events has a deadline. -/
  bystander : Player
  /-- The result of a skipped event. -/
  idle : Signal × Private
  /-- Whether the next event has a deadline. If not, its owner has to act. -/
  deadline : List (Option Signal) → Prop
  menu : List (Option Signal) → List (Option (Action × Private)) → Set Action
  menu_nonempty : ∀ past log, (menu past log).Nonempty
  /-- The signal of an action and what its owner learns. -/
  perform : List (Option Signal) → List (Option (Action × Private)) → Action →
    PMF (Signal × Private)
  /-- The payoff of a player that completed all its events. -/
  pay : Player → List (Option Signal) → (Player → List (Option (Action × Private))) → ℝ
  /-- The payoff of a player that is out, given the actions that it completed. -/
  leave : Player → List (Action × Private) → ℝ

namespace DeadlineGame

attribute [instance] playerFintype playerDecidable signalFintype signalDecidable privateFintype
  privateDecidable actionFintype actionDecidable

variable (D : DeadlineGame)

/-- The results of the events so far, newest first. -/
abbrev Past := List (Option D.Signal)

/-- A player's own history, newest event first. -/
abbrev Log := List (Option (D.Action × D.Private))

variable {D}

/-- The players that failed an event. -/
def out : D.Past → Finset D.Player
  | [] => ∅
  | some _ :: past => out past
  | none :: past =>
      insert (if D.schedule past ∈ out past then D.bystander else D.schedule past) (out past)

variable (D) in
/-- The player who moves at the next event. -/
def owner (past : D.Past) : D.Player :=
  if D.schedule past ∈ out past then D.bystander else D.schedule past

variable (D) in
/-- The owner of the next event may fail. -/
def timed (past : D.Past) : Prop :=
  D.schedule past ∉ out past ∧ D.schedule past ≠ D.bystander ∧ D.deadline past ∧
    past.length < D.length

variable (D) in
/-- The result of an action. Skipped events have a fixed result. -/
def act (past : D.Past) (log : D.Log) (action : D.Action) : PMF (D.Signal × D.Private) :=
  if D.schedule past ∈ out past then PMF.pure D.idle else D.perform past log action

variable (D) in
/-- What the owner of the next event can do. There is nothing to decide at a
skipped event. -/
def options (past : D.Past) (log : D.Log) : Set D.Action :=
  if D.schedule past ∈ out past then {(D.menu_nonempty past log).some} else D.menu past log

theorem options_nonempty (past : D.Past) (log : D.Log) : (D.options past log).Nonempty := by
  unfold options
  split_ifs
  · exact Set.singleton_nonempty _
  · exact D.menu_nonempty past log

variable (D) in
/-- The payoff after an own failure. -/
def exit (who : D.Player) (log : D.Log) : ℝ := D.leave who log.reduceOption

/-- The public histories that can occur. -/
def Valid : D.Past → Prop
  | [] => True
  | result :: past => Valid past ∧ past.length < D.length ∧ (result = none → D.timed past)

theorem Valid.length_le {past : D.Past} (valid : Valid past) : past.length ≤ D.length := by
  cases past with
  | nil => exact Nat.zero_le _
  | cons result past => exact valid.2.1

theorem owner_timed {past : D.Past} (timed : D.timed past) : D.owner past = D.schedule past :=
  ite_eq_right timed.1

theorem bystander_not_out {past : D.Past} (valid : Valid past) : D.bystander ∉ out past := by
  induction past with
  | nil => exact Finset.notMem_empty _
  | cons result past ih =>
      cases result with
      | some signal => exact ih valid.1
      | none =>
          have timed := valid.2.2 rfl
          refine fun inside => (Finset.mem_insert.mp inside).elim (fun same => ?_) (ih valid.1)
          rw [ite_eq_right timed.1] at same
          exact timed.2.1 same.symm

/-- A player that is out does not move again. -/
theorem owner_not_out {past : D.Past} (valid : Valid past) : D.owner past ∉ out past := by
  unfold owner
  split_ifs with skipped
  · exact bystander_not_out valid
  · exact skipped

theorem out_cons (result : Option D.Signal) (past : D.Past) : out past ⊆ out (result :: past) := by
  cases result with
  | none => exact Finset.subset_insert _ _
  | some signal => exact subset_rfl

variable (D)

/-- A public node. -/
abbrev Node := {past : D.Past // Valid past}

/-- A private record. -/
abbrev Record := {log : D.Log // log.length ≤ D.length}

instance : Finite D.Node :=
  (Set.finite_coe_iff (s := {past : D.Past | Valid past})).mpr
    ((List.finite_length_le (Option D.Signal) D.length).subset fun _ valid => valid.length_le)

instance : Finite D.Record :=
  Set.finite_coe_iff.mpr (List.finite_length_le (Option (D.Action × D.Private)) D.length)

instance : Fintype D.Node := Fintype.ofFinite _

instance : Fintype D.Record := Fintype.ofFinite _

variable {D}

open Classical in
/-- The node after a result. -/
def extend (node : D.Node) (result : Option D.Signal) : D.Node :=
  if valid : Valid (result :: node.1) then ⟨_, valid⟩ else node

theorem extend_val {node : D.Node} {result : Option D.Signal} (valid : Valid (result :: node.1)) :
    (extend node result).1 = result :: node.1 := by
  rw [extend, dite_eq_left valid]

/-- The record after an own event. -/
def note (record : D.Record) (fact : Option (D.Action × D.Private)) : D.Record :=
  if room : record.1.length < D.length then ⟨fact :: record.1, room⟩ else record

theorem note_val {record : D.Record} {fact : Option (D.Action × D.Private)}
    (room : record.1.length < D.length) : (note record fact).1 = fact :: record.1 := by
  rw [note, dite_eq_left room]

theorem exit_note (who : D.Player) (record : D.Record) :
    D.exit who (note record none).1 = D.exit who record.1 := by
  unfold note
  split_ifs <;> rfl

/-- The law of a move. Failing is `none`. -/
def move (node : D.Node) (record : D.Record) : Option D.Action → PMF (D.Node × D.Record)
  | none => PMF.pure (extend node none, note record none)
  | some action => (D.act node.1 record.1 action).map fun result =>
      (extend node (some result.1), note record (some (action, result.2)))

/-- What the owner may do. -/
def offers (node : D.Node) (record : D.Record) : Set (Option D.Action) :=
  {choice | match choice with
    | none => D.timed node.1
    | some action => action ∈ D.options node.1 record.1}

/-- The node before the last result. -/
def before (node : D.Node) : D.Node :=
  ⟨node.1.tail, by
    obtain ⟨past, valid⟩ := node
    cases past with
    | nil => exact valid
    | cons result past => exact valid.1⟩

/-- An event is in progress at a node with a child. -/
theorem running {node : D.Node}
    (child : ∃ other : D.Node, other ≠ ⟨[], trivial⟩ ∧ before other = node) :
    node.1.length < D.length := by
  obtain ⟨⟨past, valid⟩, entered, rfl⟩ := child
  cases past with
  | nil => exact absurd rfl entered
  | cons result past => exact valid.2.1

/-- A move adds a result to the public history and a fact to the owner's log. -/
theorem move_cases {node : D.Node} {record : D.Record} {choice : Option D.Action}
    {child : D.Node × D.Record} (room : node.1.length < D.length)
    (offered : choice ∈ offers node record) (reached : child ∈ (move node record choice).support) :
    ∃ result fact, Valid (result :: node.1) ∧ (result = none ↔ choice = none) ∧
      fact.map Prod.fst = choice ∧ child = (extend node result, note record fact) := by
  cases choice with
  | none =>
      exact ⟨none, none, ⟨node.2, room, fun _ => offered⟩, by simp, rfl,
        (PMF.mem_support_pure_iff _ _).mp reached⟩
  | some action =>
      obtain ⟨result, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      exact ⟨some result.1, some (action, result.2), ⟨node.2, room, nofun⟩, by simp, rfl, rfl⟩

variable (D)

/-- The game in which a player may fail at a deadline. -/
@[reducible] def game : RecordGame where
  Player := D.Player
  Node := D.Node
  Record := D.Record
  Action := Option D.Action
  root := ⟨[], trivial⟩
  parent := before
  rank node := node.1.length
  start _ := ⟨[], Nat.zero_le _⟩
  mover node := D.owner node.1
  menu := offers
  move := move
  held node _ := {record | record.1.length ≤ node.1.length}
  rank_root := rfl
  rank_parent := by
    rintro ⟨past, valid⟩ entered
    cases past with
    | nil => exact absurd rfl entered
    | cons result past => rfl
  menu_nonempty node record := by
    obtain ⟨action, offered⟩ := options_nonempty node.1 record.1
    exact ⟨some action, offered⟩
  enters child offered reached := by
    obtain ⟨result, fact, valid, -, -, rfl⟩ := move_cases (running child) offered reached
    refine ⟨fun same => ?_, Subtype.ext (by simp only [before, extend_val valid, List.tail_cons])⟩
    exact List.cons_ne_nil _ _ ((extend_val valid).symm.trans (congrArg Subtype.val same))
  held_start _ := Nat.zero_le _
  held_own child holds offered reached := by
    have room := running child
    obtain ⟨result, fact, valid, -, -, rfl⟩ := move_cases room offered reached
    change (note _ fact).1.length ≤ (extend _ result).1.length
    rw [extend_val valid, note_val (lt_of_le_of_lt holds room)]
    exact Nat.succ_le_succ holds
  held_other := by
    rintro ⟨past, valid⟩ who entered _ record holds
    refine le_trans (show record.1.length ≤ _ from holds) ?_
    simp [before]
  remembers child holds holds' offered offered' reached reached' := by
    have room := running child
    obtain ⟨result, fact, -, -, rfl, rfl⟩ := move_cases room offered reached
    obtain ⟨result', fact', -, -, rfl, same⟩ := move_cases room offered' reached'
    have logs := congrArg (fun child : D.Node × D.Record => child.2.1) same
    simp only [note_val (lt_of_le_of_lt holds room), note_val (lt_of_le_of_lt holds' room),
      List.cons.injEq] at logs
    exact ⟨Subtype.ext logs.2, congrArg _ logs.1⟩

/-- The payoff at a state. -/
def utility (who : D.Player) (state : D.Node × (D.Player → D.Record)) : ℝ :=
  if who ∈ out state.1.1 then D.exit who (state.2 who).1
  else D.pay who state.1.1 fun other => (state.2 other).1

variable {D}

/-- The game ends after the last event. -/
theorem leaf_iff {node : D.Node} : D.game.Leaf node ↔ ¬ node.1.length < D.length := by
  refine ⟨fun leaf room => ?_, fun full => ?_⟩
  swap
  · by_contra stopped
    exact full (running (RecordGame.running_iff.mp stopped))
  obtain ⟨choice, offered⟩ := D.game.menu_nonempty node ⟨[], Nat.zero_le _⟩
  obtain ⟨child, reached⟩ := (D.game.move node ⟨[], Nat.zero_le _⟩ choice).support_nonempty
  obtain ⟨result, fact, valid, -, -, rfl⟩ := move_cases room offered reached
  refine RecordGame.running_iff.mpr ⟨extend node result, fun same => ?_, Subtype.ext ?_⟩ leaf
  · exact List.cons_ne_nil _ _ ((extend_val valid).symm.trans (congrArg Subtype.val same))
  · simp only [before, extend_val valid, List.tail_cons]

theorem extend_none {node : D.Node} (timed : D.timed node.1) :
    (extend node none).1 = none :: node.1 :=
  extend_val ⟨node.2, timed.2.2.2, fun _ => timed⟩

variable (D) in
/-- Failing at an event. -/
def deadlines : D.game.Deadlines D.utility where
  timed := {node | D.timed node.1}
  pass := none
  fail node := extend node none
  quiet _ record := note record none
  gone node := ↑(out node.1)
  exit who record := D.exit who record.1
  running timed := leaf_iff.not.mpr (not_not.mpr timed.2.2.2)
  pass_offered timed _ := timed
  move_pass _ _ := rfl
  act_ne_fail {node record action child} timed offered acts reached same := by
    obtain ⟨result, fact, valid, sent, -, rfl⟩ := move_cases timed.2.2.2 offered reached
    have results := (extend_val valid).symm.trans ((congrArg Subtype.val same).trans
      (extend_none timed))
    exact acts (sent.mp (List.cons.inj results).1)
  gone_fail {node} timed := by
    rw [extend_none timed]
    exact Finset.mem_insert_self _ _
  gone_child := by
    rintro ⟨past, valid⟩ who entered gone
    cases past with
    | nil => exact absurd rfl entered
    | cons result past => exact out_cons _ _ gone
  gone_mover {node} _ := owner_not_out node.2
  pays _ gone _ := ite_eq_left gone

/-- There is always something to do besides failing. -/
theorem sends (node : D.Node) (record : D.Record) :
    ∃ action, D.deadlines.Sends node record action := by
  obtain ⟨action, offered⟩ := options_nonempty node.1 record.1
  exact ⟨some action, offered, fun _ => Option.some_ne_none _⟩

variable (D) in
/-- The game in which everyone has to act. -/
abbrev obliged : RecordGame := D.deadlines.obliged sends

/-! ## Deterrent games -/

variable (D) in
/-- A player that completed the actions in `log` gets at most as much by failing
now as by any way to finish the game in which nobody fails. -/
def Deterrent : Prop :=
  ∀ (who : D.Player) (log : D.Log) (past : D.Past) (logs : D.Player → D.Log),
    who ≠ D.bystander → out past = ∅ → past.length = D.length → log <:+ logs who →
      D.exit who log ≤ D.pay who past logs

theorem suffix_note (record : D.Record) (fact : Option (D.Action × D.Private)) :
    record.1 <:+ (note record fact).1 := by
  unfold note
  split_ifs
  · exact List.suffix_cons _ _
  · exact List.suffix_rfl

/-- Nobody is out as long as nobody failed. -/
theorem out_eq_empty : ∀ {node : D.Node}, ¬ D.deadlines.Failed node → out node.1 = ∅
  | ⟨[], _⟩, _ => rfl
  | ⟨result :: past, valid⟩, here => by
      have entered : (⟨result :: past, valid⟩ : D.Node) ≠ D.game.root := fun same =>
        List.cons_ne_nil _ _ (congrArg Subtype.val same)
      have earlier := out_eq_empty (node := ⟨past, valid.1⟩)
        (RecordGame.Deadlines.here_parent entered here)
      cases result with
      | some signal => exact earlier
      | none =>
          have timed : (⟨past, valid.1⟩ : D.Node) ∈ D.deadlines.timed := valid.2.2 rfl
          refine absurd ?_ here
          rw [show (⟨none :: past, valid⟩ : D.Node) = D.deadlines.fail ⟨past, valid.1⟩ from
            Subtype.ext (extend_none timed).symm]
          exact .fail timed

theorem Deterrent.exit_le_value (deterrent : D.Deterrent) {table : D.game.Table}
    (legal : D.obliged.Legal table) {who : D.Player} (plays : who ≠ D.bystander) (log : D.Log)
    (node : D.Node) : ¬ D.deadlines.Failed node → ∀ records : D.Player → D.Record,
      log <:+ (records who).1 →
        D.exit who log ≤ D.game.value table (D.utility who) (node, records) := by
  refine RecordGame.children_induction D.game (motive := fun node : D.Node =>
    ¬ D.deadlines.Failed node → ∀ records : D.Player → D.Record, log <:+ (records who).1 →
      D.exit who log ≤ D.game.value table (D.utility who) (node, records))
    (fun node ih here records earlier => ?_) node
  by_cases stopped : D.game.Leaf node
  · rw [RecordGame.value_leaf _ _ stopped]
    have none := out_eq_empty here
    refine (deterrent who log node.1 (fun other => (records other).1) plays none
      (le_antisymm node.2.length_le (not_lt.mp (leaf_iff.mp stopped))) earlier).trans_eq ?_
    exact (ite_eq_right (by rw [none]; exact Finset.notMem_empty _)).symm
  · rw [RecordGame.value_step (RecordGame.Deadlines.legal_of_obliged legal) _ stopped]
    refine (expect_constant _ _).symm.trans_le (expect_mono (fun choice used =>
      (expect_constant _ _).symm.trans_le (expect_mono (fun child reached => ?_)
        (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)))
      (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _))
    have offered := legal _ _ _ used
    obtain ⟨entered, parent⟩ := D.game.enters (RecordGame.running_iff.mp stopped) offered.1 reached
    refine ih child.1 entered parent
      (RecordGame.Deadlines.stays here stopped offered reached) _ (earlier.trans ?_)
    by_cases acts : who = D.owner node.1
    · subst acts
      obtain ⟨result, fact, -, -, -, rfl⟩ :=
        move_cases (not_not.mp (leaf_iff.not.mp stopped)) offered.1 reached
      change _ <:+ (Function.update records _ (note _ fact) _).1
      rw [Function.update_self]
      exact suffix_note _ _
    · change _ <:+ (Function.update records _ child.2 _).1
      rw [Function.update_of_ne acts]

/-- In a deterrent game, offering to fail keeps equilibrium results. -/
theorem Deterrent.results_withhold (deterrent : D.Deterrent) :
    D.obliged.Results D.utility ⊆ D.game.Results D.utility :=
  RecordGame.Deadlines.results_obliged_subset fun node timed here table legal records =>
    (exit_note _ _).trans_le (deterrent.exit_le_value legal (by
      change D.owner node.1 ≠ _
      rw [owner_timed timed]
      exact timed.2.1) _ node here records List.suffix_rfl)

/-- **Two steps of the tower.** In a deterrent game, every law of results of a sequential
equilibrium in which everyone has to act is one of the game over any network, in which
players may withhold their messages, send them late and lose them. -/
theorem Deterrent.results_subset (deterrent : D.Deterrent)
    (N : RecordGame.Network D.deadlines) :
    D.obliged.Results D.utility ⊆ PMF.map N.read '' N.game.Results N.utility :=
  deterrent.results_withhold.trans N.results_subset

end DeadlineGame

end Vegas
