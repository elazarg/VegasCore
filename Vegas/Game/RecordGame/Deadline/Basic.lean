module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Protocol
public import GameTheoryExtensions.Math.Probability.Uniform
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-! # Games in which events have deadlines

A deadline game is a fixed number of scheduled events. The owner of an event
chooses an action, which publishes a signal and may give the owner private
information. What it can choose and what the choice does depend on the earlier
results and on the owner's own log.

At an event with a deadline the owner may also wait. After waiting it can still
act, but a late action is included only with some probability and is lost
otherwise. A lost action, like silence, is a failure of the event. The owner is
then out of the game. Its later events are skipped, and its payoff depends only
on the actions that it completed.

Everyone sees the signals, the failures and whether an action was late. A lost
action may leave a public residue. A player also knows its own actions.

`Vegas.DeadlineGame.game` is a family of record games on the same histories.
They differ only in the nodes at which waiting or acting late is allowed.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Math.Probability

/-- What a player notes about its own events. -/
inductive DeadlineGame.Fact (Action Private : Type)
  | acted (action : Action) (learned : Private)
  | quiet
  | gone (action : Action)
  deriving DecidableEq, Fintype

/-- A step that everyone sees. -/
inductive DeadlineGame.Step (Signal Residue : Type)
  | sent (signal : Signal)
  | wait
  | late (signal : Signal)
  | failed (residue : Option Residue)
  deriving DecidableEq, Fintype

/-- A finite sequence of events with deadlines. Results are listed newest
first: a signal, or a failure with the residue it left. -/
structure DeadlineGame where
  Player : Type
  Signal : Type
  Private : Type
  Residue : Type
  Action : Type
  [playerFintype : Fintype Player]
  [playerDecidable : DecidableEq Player]
  [signalFintype : Fintype Signal]
  [signalDecidable : DecidableEq Signal]
  [privateFintype : Fintype Private]
  [privateDecidable : DecidableEq Private]
  [residueFintype : Fintype Residue]
  [residueDecidable : DecidableEq Residue]
  [actionFintype : Fintype Action]
  [actionDecidable : DecidableEq Action]
  /-- The number of events. -/
  length : ℕ
  /-- The player whose event is next. -/
  schedule : List (Signal ⊕ Option Residue) → Player
  /-- The player who takes over the events of players that are out. It has
  nothing to decide at these events, and none of its own events has a deadline. -/
  bystander : Player
  /-- The result of a skipped event. -/
  idle : Signal × Private
  /-- Whether the next event has a deadline. If not, its owner has to act. -/
  deadline : List (Signal ⊕ Option Residue) → Prop
  menu : List (Signal ⊕ Option Residue) → List (DeadlineGame.Fact Action Private) → Set Action
  menu_nonempty : ∀ past log, (menu past log).Nonempty
  /-- The signal of an action and what its owner learns. -/
  perform : List (Signal ⊕ Option Residue) → List (DeadlineGame.Fact Action Private) → Action →
    PMF (Signal × Private)
  /-- What a lost action leaves in public. Without a residue it looks like
  silence. -/
  residue : List (Signal ⊕ Option Residue) → List (DeadlineGame.Fact Action Private) → Action →
    Option Residue
  /-- The probability that a late action is included. -/
  inclusion : List (Signal ⊕ Option Residue) → ℝ
  inclusion_pos : ∀ past, 0 < inclusion past
  inclusion_le_one : ∀ past, inclusion past ≤ 1
  /-- The payoff of a player that completed all its events. -/
  pay : Player → List (Signal ⊕ Option Residue) →
    (Player → List (DeadlineGame.Fact Action Private)) → ℝ
  /-- The payoff of a player that is out, given the actions that it completed. -/
  leave : Player → List (DeadlineGame.Fact Action Private) → ℝ

namespace DeadlineGame

attribute [instance] playerFintype playerDecidable signalFintype signalDecidable privateFintype
  privateDecidable residueFintype residueDecidable actionFintype actionDecidable

variable (D : DeadlineGame)

/-- The results of the events so far, newest first. -/
abbrev Past := List (D.Signal ⊕ Option D.Residue)

/-- A public history, newest step first. -/
abbrev Trail := List (Step D.Signal D.Residue)

/-- A player's own history, newest fact first. -/
abbrev Log := List (Fact D.Action D.Private)

variable {D}

/-- The players that failed an event. -/
def out : D.Past → Finset D.Player
  | [] => ∅
  | .inl _ :: past => out past
  | .inr _ :: past =>
      insert (if D.schedule past ∈ out past then D.bystander else D.schedule past) (out past)

variable (D) in
/-- The player who moves at the next event. -/
def owner (past : D.Past) : D.Player :=
  if D.schedule past ∈ out past then D.bystander else D.schedule past

variable (D) in
/-- The owner of the next event may wait. -/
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

/-- The player completed the action. -/
def Fact.completed : Fact D.Action D.Private → Bool
  | .acted _ _ => true
  | _ => false

variable (D) in
/-- The payoff after an own failure. -/
def exit (who : D.Player) (log : D.Log) : ℝ := D.leave who (log.filter Fact.completed)

variable (D) in
/-- The payoff at the end. -/
def payoff (who : D.Player) (past : D.Past) (logs : D.Player → D.Log) : ℝ :=
  if who ∈ out past then D.exit who (logs who) else D.pay who past logs

theorem exit_quiet (who : D.Player) (log : D.Log) : D.exit who (.quiet :: log) = D.exit who log :=
  rfl

theorem exit_gone (who : D.Player) (action : D.Action) (log : D.Log) :
    D.exit who (.gone action :: log) = D.exit who log := rfl

theorem owner_mem_out (later : D.Past) (residue : Option D.Residue) (past : D.Past) :
    D.owner past ∈ out (later ++ .inr residue :: past) := by
  induction later with
  | nil => exact Finset.mem_insert_self _ _
  | cons result later ih =>
      cases result with
      | inl signal => exact ih
      | inr other => exact Finset.mem_insert_of_mem ih

theorem owner_timed {past : D.Past} (timed : D.timed past) : D.owner past = D.schedule past :=
  ite_eq_right timed.1

/-- A player that failed at a deadline owns no later event. -/
theorem owner_out (later : D.Past) (residue : Option D.Residue) {past : D.Past}
    (timed : D.timed past) : D.owner (later ++ .inr residue :: past) ≠ D.owner past := by
  have gone := owner_mem_out later residue past
  rw [owner_timed timed] at gone ⊢
  intro same
  unfold owner at same
  split_ifs at same with skipped
  · exact timed.2.1 same.symm
  · exact skipped (same ▸ gone)

/-- Its payoff is the exit payoff. -/
theorem payoff_exit (later : D.Past) (residue : Option D.Residue) (past : D.Past)
    (logs : D.Player → D.Log) : D.payoff (D.owner past) (later ++ .inr residue :: past) logs =
      D.exit (D.owner past) (logs (D.owner past)) :=
  ite_eq_left (owner_mem_out later residue past)

/-- The results in a public history. They do not tell which actions were late. -/
def past : D.Trail → D.Past
  | [] => []
  | .sent signal :: trail => .inl signal :: past trail
  | .wait :: trail => past trail
  | .late signal :: trail => .inl signal :: past trail
  | .failed residue :: trail => .inr residue :: past trail

/-- The owner of the current event has waited. -/
def waiting : D.Trail → Bool
  | .wait :: _ => true
  | _ => false

/-- The public histories that can occur. -/
def Valid : D.Trail → Prop
  | [] => True
  | .sent _ :: trail => Valid trail ∧ waiting trail = false ∧ (past trail).length < D.length
  | .wait :: trail => Valid trail ∧ waiting trail = false ∧ D.timed (past trail)
  | .late _ :: trail => Valid trail ∧ waiting trail = true
  | .failed _ :: trail => Valid trail ∧ waiting trail = true

theorem Valid.tail {step : Step D.Signal D.Residue} {trail : D.Trail}
    (valid : Valid (step :: trail)) : Valid trail := by
  cases step <;> exact valid.1

theorem Valid.bound {trail : D.Trail} (valid : Valid trail) :
    (past trail).length ≤ D.length ∧
      (waiting trail = true → (past trail).length < D.length) ∧
        trail.length ≤ 2 * (past trail).length + (waiting trail).toNat := by
  induction trail with
  | nil => exact ⟨Nat.zero_le _, Bool.noConfusion, Nat.zero_le _⟩
  | cons step trail ih =>
      have ⟨_, before, short⟩ := ih valid.tail
      cases step with
      | sent signal =>
          rw [valid.2.1, Bool.toNat_false] at short
          refine ⟨valid.2.2, Bool.noConfusion, ?_⟩
          change trail.length + 1 ≤ 2 * ((past trail).length + 1) + 0
          omega
      | wait =>
          rw [valid.2.1, Bool.toNat_false] at short
          refine ⟨valid.2.2.2.2.2.le, fun _ => valid.2.2.2.2.2, ?_⟩
          change trail.length + 1 ≤ 2 * (past trail).length + 1
          omega
      | late signal =>
          rw [valid.2, Bool.toNat_true] at short
          refine ⟨before valid.2, Bool.noConfusion, ?_⟩
          change trail.length + 1 ≤ 2 * ((past trail).length + 1) + 0
          omega
      | failed residue =>
          rw [valid.2, Bool.toNat_true] at short
          refine ⟨before valid.2, Bool.noConfusion, ?_⟩
          change trail.length + 1 ≤ 2 * ((past trail).length + 1) + 0
          omega

variable (D)

/-- A public node. -/
abbrev Node := {trail : D.Trail // Valid trail}

/-- A private record. -/
abbrev Record := {log : D.Log // log.length ≤ D.length}

instance : Finite D.Node := by
  refine (Set.finite_coe_iff (s := {trail : D.Trail | Valid trail})).mpr (Set.Finite.subset
    (List.finite_length_le (Step D.Signal D.Residue) (2 * D.length)) fun trail valid => ?_)
  have ⟨total, waits, short⟩ := Valid.bound (D := D) valid
  change trail.length ≤ _
  by_cases waited : waiting trail = true
  · have := waits waited
    rw [waited, Bool.toNat_true] at short
    omega
  · rw [Bool.not_eq_true] at waited
    rw [waited, Bool.toNat_false] at short
    omega

instance : Finite D.Record :=
  Set.finite_coe_iff.mpr (List.finite_length_le (Fact D.Action D.Private) D.length)

instance : Fintype D.Node := Fintype.ofFinite _

instance : Fintype D.Record := Fintype.ofFinite _

variable {D}

open Classical in
/-- The node after a step. -/
def extend (node : D.Node) (step : Step D.Signal D.Residue) : D.Node :=
  if valid : Valid (step :: node.1) then ⟨_, valid⟩ else node

theorem extend_val {node : D.Node} {step : Step D.Signal D.Residue}
    (valid : Valid (step :: node.1)) : (extend node step).1 = step :: node.1 := by
  rw [extend, dite_eq_left valid]

/-- The record after an own event. -/
def note (record : D.Record) (fact : Fact D.Action D.Private) : D.Record :=
  if room : record.1.length < D.length then ⟨fact :: record.1, room⟩ else record

theorem note_val {record : D.Record} {fact : Fact D.Action D.Private}
    (room : record.1.length < D.length) : (note record fact).1 = fact :: record.1 := by
  rw [note, dite_eq_left room]

/-- The law of the result of an action that is included. -/
def included (step : D.Signal → Step D.Signal D.Residue) (node : D.Node) (record : D.Record)
    (action : D.Action) : PMF (D.Node × D.Record) :=
  (D.act (past node.1) record.1 action).map fun result =>
    (extend node (step result.1), note record (.acted action result.2))

/-- What a lost action leads to. -/
def lost (node : D.Node) (record : D.Record) (action : D.Action) : D.Node × D.Record :=
  (extend node (.failed (D.residue (past node.1) record.1 action)), note record (.gone action))

/-- The law of a move. Passing is `none`. -/
def move (node : D.Node) (record : D.Record) : Option D.Action → PMF (D.Node × D.Record)
  | none => if waiting node.1 then PMF.pure (extend node (.failed none), note record .quiet)
      else PMF.pure (extend node .wait, record)
  | some action => if waiting node.1 then
        mix (D.inclusion (past node.1)) (D.inclusion_pos _).le (D.inclusion_le_one _)
          (included .late node record action) (PMF.pure (lost node record action))
      else included .sent node record action

/-- What the owner may do. A closed node lacks one option. The owner may not
wait there, or may not act late if it has waited. -/
def offers (closed : Set D.Node) (node : D.Node) (record : D.Record) : Set (Option D.Action) :=
  {choice | match choice with
    | none => waiting node.1 = true ∨ D.timed (past node.1) ∧ node ∉ closed
    | some action => action ∈ D.options (past node.1) record.1 ∧
        (waiting node.1 = true → node ∉ closed)}

theorem pass_mem {closed : Set D.Node} {node : D.Node} {record : D.Record} :
    none ∈ offers closed node record ↔
      waiting node.1 = true ∨ D.timed (past node.1) ∧ node ∉ closed := Iff.rfl

theorem act_mem {closed : Set D.Node} {node : D.Node} {record : D.Record} {action : D.Action} :
    some action ∈ offers closed node record ↔ action ∈ D.options (past node.1) record.1 ∧
      (waiting node.1 = true → node ∉ closed) := Iff.rfl

/-- The node before the last step. -/
def before (node : D.Node) : D.Node :=
  ⟨node.1.tail, by
    obtain ⟨trail, valid⟩ := node
    cases trail with
    | nil => exact valid
    | cons step trail => exact valid.tail⟩

theorem before_extend {node : D.Node} {step : Step D.Signal D.Residue}
    (valid : Valid (step :: node.1)) : before (extend node step) = node :=
  Subtype.ext (by simp only [before, extend_val valid, List.tail_cons])

/-- An event is in progress at a node with a child. -/
theorem running {node : D.Node}
    (child : ∃ other : D.Node, other ≠ ⟨[], trivial⟩ ∧ before other = node) :
    (past node.1).length < D.length := by
  obtain ⟨⟨trail, valid⟩, entered, rfl⟩ := child
  cases trail with
  | nil => exact absurd rfl entered
  | cons step trail =>
      cases step with
      | sent signal => exact valid.2.2
      | wait => exact valid.2.2.2.2.2
      | late signal => exact (Valid.bound valid.1).2.1 valid.2
      | failed residue => exact (Valid.bound valid.1).2.1 valid.2

/-- The ways to make a move. -/
theorem move_cases {closed : Set D.Node} {node : D.Node} {record : D.Record}
    {choice : Option D.Action} {child : D.Node × D.Record}
    (room : (past node.1).length < D.length) (offered : choice ∈ offers closed node record)
    (reached : child ∈ (move node record choice).support) :
    (waiting node.1 = true ∧ choice = none ∧ Valid (.failed none :: node.1) ∧
      child = (extend node (.failed none), note record .quiet)) ∨
    (waiting node.1 = false ∧ choice = none ∧ Valid (.wait :: node.1) ∧
      child = (extend node .wait, record)) ∨
    (waiting node.1 = true ∧ ∃ action signal learned, choice = some action ∧
      Valid (.late signal :: node.1) ∧
        child = (extend node (.late signal), note record (.acted action learned))) ∨
    (waiting node.1 = true ∧ ∃ action residue, choice = some action ∧
      Valid (.failed residue :: node.1) ∧
        child = (extend node (.failed residue), note record (.gone action))) ∨
    (waiting node.1 = false ∧ ∃ action signal learned, choice = some action ∧
      Valid (.sent signal :: node.1) ∧
        child = (extend node (.sent signal), note record (.acted action learned))) := by
  cases waits : waiting node.1 with
  | true =>
      cases choice with
      | none =>
          simp only [move, waits, ite_true, PMF.mem_support_pure_iff] at reached
          exact .inl ⟨rfl, rfl, ⟨node.2, waits⟩, reached⟩
      | some action =>
          simp only [move, waits, ite_true] at reached
          rcases support_mix_subset _ _ _ _ _ reached with acted | gone
          · obtain ⟨result, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp acted
            exact .inr (.inr (.inl ⟨rfl, action, result.1, result.2, rfl, ⟨node.2, waits⟩, rfl⟩))
          · rw [PMF.mem_support_pure_iff] at gone
            exact .inr (.inr (.inr (.inl ⟨rfl, action, _, rfl, ⟨node.2, waits⟩, gone⟩)))
  | false =>
      cases choice with
      | none =>
          simp only [move, waits, Bool.false_eq_true, ite_false,
            PMF.mem_support_pure_iff] at reached
          refine .inr (.inl ⟨rfl, rfl, ⟨node.2, waits, ?_⟩, reached⟩)
          exact ((pass_mem.mp offered).resolve_left (by simp [waits])).1
      | some action =>
          simp only [move, waits, Bool.false_eq_true, ite_false] at reached
          obtain ⟨result, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact .inr (.inr (.inr (.inr
            ⟨rfl, action, result.1, result.2, rfl, ⟨node.2, waits, room⟩, rfl⟩)))

theorem past_length_le_extend (node : D.Node) (step : Step D.Signal D.Residue) :
    (past node.1).length ≤ (past (extend node step).1).length := by
  unfold extend
  split_ifs
  · cases step <;> simp [past]
  · exact le_rfl

theorem move_child {closed : Set D.Node} {node : D.Node} {record : D.Record}
    {choice : Option D.Action} {child : D.Node × D.Record}
    (room : (past node.1).length < D.length) (offered : choice ∈ offers closed node record)
    (reached : child ∈ (move node record choice).support) :
    child.1 ≠ ⟨[], trivial⟩ ∧ before child.1 = node := by
  have entered {step : Step D.Signal D.Residue} (valid : Valid (step :: node.1)) :
      extend node step ≠ ⟨[], trivial⟩ ∧ before (extend node step) = node := by
    refine ⟨fun same => ?_, before_extend valid⟩
    have := congrArg Subtype.val same
    rw [extend_val valid] at this
    exact List.cons_ne_nil _ _ this
  rcases move_cases room offered reached with ⟨_, _, valid, rfl⟩ | ⟨_, _, valid, rfl⟩ |
    ⟨_, _, _, _, _, valid, rfl⟩ | ⟨_, _, _, _, valid, rfl⟩ | ⟨_, _, _, _, _, valid, rfl⟩ <;>
  exact entered valid

theorem move_held {closed : Set D.Node} {node : D.Node} {record : D.Record}
    {choice : Option D.Action} {child : D.Node × D.Record}
    (room : (past node.1).length < D.length) (holds : record.1.length ≤ (past node.1).length)
    (offered : choice ∈ offers closed node record)
    (reached : child ∈ (move node record choice).support) :
    child.2.1.length ≤ (past child.1.1).length := by
  have short := holds.trans_lt room
  rcases move_cases room offered reached with ⟨_, _, valid, rfl⟩ | ⟨_, _, valid, rfl⟩ |
    ⟨_, _, _, _, _, valid, rfl⟩ | ⟨_, _, _, _, valid, rfl⟩ | ⟨_, _, _, _, _, valid, rfl⟩ <;>
  simp only [extend_val valid, past, note_val short, List.length_cons] <;> omega

/-- The choice that led to a node, and the owner's log before it. -/
def decode : D.Trail → D.Log → Option D.Action × D.Log
  | .wait :: _, log => (none, log)
  | _, .acted action _ :: log => (some action, log)
  | _, .gone action :: log => (some action, log)
  | _, log => (none, log.tail)

theorem move_decode {closed : Set D.Node} {node : D.Node} {record : D.Record}
    {choice : Option D.Action} {child : D.Node × D.Record}
    (room : (past node.1).length < D.length) (holds : record.1.length ≤ (past node.1).length)
    (offered : choice ∈ offers closed node record)
    (reached : child ∈ (move node record choice).support) :
    decode child.1.1 child.2.1 = (choice, record.1) := by
  have short := holds.trans_lt room
  rcases move_cases room offered reached with ⟨_, rfl, valid, rfl⟩ | ⟨_, rfl, valid, rfl⟩ |
    ⟨_, _, _, _, rfl, valid, rfl⟩ | ⟨_, _, _, rfl, valid, rfl⟩ | ⟨_, _, _, _, rfl, valid, rfl⟩ <;>
  simp only [extend_val valid, note_val short, decode, List.tail_cons]

theorem move_remembers {closed : Set D.Node} {node : D.Node} {record record' : D.Record}
    {choice choice' : Option D.Action} {child : D.Node × D.Record}
    (room : (past node.1).length < D.length) (holds : record.1.length ≤ (past node.1).length)
    (holds' : record'.1.length ≤ (past node.1).length)
    (offered : choice ∈ offers closed node record) (offered' : choice' ∈ offers closed node record')
    (reached : child ∈ (move node record choice).support)
    (reached' : child ∈ (move node record' choice').support) :
    record = record' ∧ choice = choice' := by
  have same := (move_decode room holds offered reached).symm.trans
    (move_decode room holds' offered' reached')
  exact ⟨Subtype.ext (congrArg Prod.snd same), congrArg Prod.fst same⟩

variable (D)

/-- The game in which the closed nodes lack the option to wait, or to act late. -/
@[reducible] def game (closed : Set D.Node) : RecordGame where
  Player := D.Player
  Node := D.Node
  Record := D.Record
  Action := Option D.Action
  root := ⟨[], trivial⟩
  parent := before
  rank node := node.1.length
  start _ := ⟨[], Nat.zero_le _⟩
  mover node := D.owner (past node.1)
  menu := offers closed
  move := move
  held node _ := {record | record.1.length ≤ (past node.1).length}
  rank_root := rfl
  rank_parent := by
    rintro ⟨trail, valid⟩ entered
    cases trail with
    | nil => exact absurd rfl entered
    | cons step trail => rfl
  menu_nonempty node record := by
    cases waits : waiting node.1 with
    | true => exact ⟨none, pass_mem.mpr (.inl waits)⟩
    | false =>
        obtain ⟨action, offered⟩ := options_nonempty (past node.1) record.1
        exact ⟨some action, act_mem.mpr ⟨offered, by simp [waits]⟩⟩
  enters child offered reached := move_child (running child) offered reached
  held_start _ := Nat.zero_le _
  held_own child holds offered reached := move_held (running child) holds offered reached
  held_other := by
    rintro ⟨trail, valid⟩ who entered _ record holds
    refine le_trans (show record.1.length ≤ _ from holds) ?_
    cases trail with
    | nil => exact le_rfl
    | cons step trail => cases step <;> simp [before, past]
  remembers child holds holds' offered offered' reached reached' :=
    move_remembers (running child) holds holds' offered offered' reached reached'

/-- The payoff at a state. -/
def utility (who : D.Player) (state : D.Node × (D.Player → D.Record)) : ℝ :=
  D.payoff who (past state.1.1) fun other => (state.2 other).1

end DeadlineGame

end Vegas
