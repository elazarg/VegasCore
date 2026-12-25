module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Deadlines
public import GameTheoryExtensions.Math.Probability.Uniform
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-! # Playing a record game over a network

In a record game an action takes effect at once. Over a network
(`Vegas.RecordGame.Network`) a player at a turn with a deadline has several chances to send
its action as a message, and the message is included at one of them or never. At each chance
a message that was sent is included with some probability. If none was included by the last
chance, the player has failed (`Vegas.RecordGame.Deadlines`), whether it was silent or its
message was lost.

Everyone sees when a message is included. The others may also see a pending message, or
part of it, before that. Its sender knows when it sent the message.

`Vegas.RecordGame.Network.game` is the resulting record game. It has the results of the
original game, read by `Vegas.RecordGame.Network.read`.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

namespace RecordGame

variable {G : RecordGame}

/-- A step that everyone sees: a chance that passes without an inclusion, or the end of a
turn. The others may have seen a pending message, or part of it. -/
inductive Network.Step (Trace : Type)
  | wait (seen : Option Trace)
  | done (seen : Option Trace)
  deriving DecidableEq, Fintype

/-- How messages travel at the turns with a deadline. -/
structure Network {payoff : G.Player → G.State → ℝ} (D : G.Deadlines payoff) where
  /-- What the others can see of a pending message. -/
  Trace : Type
  [traceFintype : Fintype Trace]
  [traceDecidable : DecidableEq Trace]
  /-- The number of chances to send after the first one. -/
  patience : ℕ
  /-- The probability that a pending message is included at a chance. It depends on the
  public history before the turn, the chance at which it was sent and the current one. -/
  chance : G.Node → List (Network.Step Trace) → ℕ → ℕ → ℝ
  chance_nonneg : ∀ node before sent now, 0 ≤ chance node before sent now
  chance_le_one : ∀ node before sent now, chance node before sent now ≤ 1
  /-- A message sent at the first chance arrives. -/
  prompt : ∀ node before, ∃ now ≤ patience, chance node before 0 now = 1
  /-- What the others see of a pending message. -/
  trace : G.Node → G.Record → G.Action → Option Trace
  /-- An action that took effect shows at least what its message showed. -/
  reveals : ∀ {node record record' action action' child child'}, ¬ G.Leaf node →
    D.Sends node record action → D.Sends node record' action' →
    child ∈ (G.move node record action).support → child' ∈ (G.move node record' action').support →
      child.1 = child'.1 → trace node record action = trace node record' action'

namespace Network

attribute [instance] traceFintype traceDecidable

variable {payoff : G.Player → G.State → ℝ} {D : G.Deadlines payoff} (N : Network D)

/-- What everyone has seen of the network, newest step first. -/
abbrev Trail := List (Step N.Trace)

variable {N}

/-- The number of chances that have passed at the current turn. -/
def clock : N.Trail → ℕ
  | .wait _ :: trail => clock trail + 1
  | _ => 0

/-- What everyone had seen when the current turn began. -/
def opening : N.Trail → N.Trail
  | .wait _ :: trail => opening trail
  | trail => trail

variable (N) in
/-- The trails that can occur at a node. -/
def Valid : G.Node → N.Trail → Prop
  | node, [] => node = G.root
  | node, .wait _ :: trail => Valid node trail ∧ node ∈ D.timed ∧ clock trail < N.patience
  | node, .done _ :: trail => node ≠ G.root ∧ Valid (G.parent node) trail

theorem clock_le {node : G.Node} {trail : N.Trail} (valid : N.Valid node trail) :
    clock trail ≤ N.patience := by
  match trail, valid with
  | [], _ => exact Nat.zero_le _
  | .wait _ :: _, valid => exact valid.2.2
  | .done _ :: _, _ => exact Nat.zero_le _

theorem length_le {trail : N.Trail} : ∀ {node : G.Node}, N.Valid node trail →
    trail.length ≤ (N.patience + 1) * G.rank node + clock trail := by
  induction trail with
  | nil => exact fun _ => Nat.zero_le _
  | cons step trail ih =>
      intro node valid
      cases step with
      | wait seen =>
          have := ih valid.1
          simp only [List.length_cons, clock]
          omega
      | done seen =>
          have before := ih valid.2
          have early := clock_le valid.2
          rw [List.length_cons, G.rank_parent valid.1, Nat.mul_succ]
          omega

/-- What a player notes about its own turn at a node. -/
inductive Note (Action : Type) (patience : ℕ)
  | unused
  | sent (tick : Fin (patience + 1))
  | silent
  | lost (action : Action) (tick : Fin (patience + 1))
  deriving Fintype

variable (N)

/-- An action and the chance at which it was sent. -/
abbrev Message := G.Action × Fin (N.patience + 1)

/-- A public node: a node of the game and what everyone has seen of the network. -/
abbrev Node := {place : G.Node × N.Trail // N.Valid place.1 place.2}

/-- A private record: the player's record in the game, its notes about its own turns, and
its pending message. -/
@[ext] structure Record where
  own : G.Record
  notes : G.Node → Note G.Action N.patience
  pending : Option N.Message

instance : Finite N.Node := by
  have finite := (Set.finite_univ (α := G.Node)).prod (List.finite_length_le (Step N.Trace)
    ((N.patience + 1) * G.bound + N.patience))
  refine (Set.finite_coe_iff (s := {place : G.Node × N.Trail | N.Valid place.1 place.2})).mpr
    (finite.subset fun place valid => ⟨Set.mem_univ _, ?_⟩)
  have short := length_le valid
  have early := clock_le valid
  have deep := Nat.mul_le_mul_left (N.patience + 1) (rank_le_bound (G := G) place.1)
  change place.2.length ≤ _
  omega

instance : Finite N.Record := by
  have := Classical.decEq G.Node
  refine Finite.of_injective (β := G.Record × (G.Node → Note G.Action N.patience) ×
    Option N.Message) (fun record => (record.own, record.notes, record.pending)) ?_
  intro first second same
  simp only [Prod.mk.injEq] at same
  exact Record.ext same.1 same.2.1 same.2.2

instance : Fintype N.Node := Fintype.ofFinite _

instance : Fintype N.Record := Fintype.ofFinite _

variable {N}

open Classical in
/-- A node with a trail, or the root if the trail cannot occur there. -/
def spot (node : G.Node) (trail : N.Trail) : N.Node :=
  if valid : N.Valid node trail then ⟨(node, trail), valid⟩ else ⟨(G.root, []), rfl⟩

theorem eq_root {node : G.Node} (valid : N.Valid node []) :
    (⟨(node, []), valid⟩ : N.Node) = ⟨(G.root, []), rfl⟩ := by
  obtain rfl : node = G.root := valid
  rfl

theorem spot_eq {node : G.Node} {trail : N.Trail} (valid : N.Valid node trail) :
    spot node trail = ⟨(node, trail), valid⟩ := dite_eq_left valid

/-- The current chance. -/
def now (trail : N.Trail) : Fin (N.patience + 1) := Fin.ofNat _ (clock trail)

theorem now_val {node : G.Node} {trail : N.Trail} (valid : N.Valid node trail) :
    (now trail).val = clock trail :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (clock_le valid))

open Classical in
/-- The message that the mover sent earlier at this turn. -/
def carried (node : G.Node) (record : N.Record) : Option N.Message :=
  record.pending.filter fun message =>
    decide (node ∈ D.timed ∧ D.Sends node record.own message.1)

theorem carried_eq_some {node : G.Node} {record : N.Record} {message : N.Message} :
    carried node record = some message ↔
      record.pending = some message ∧ node ∈ D.timed ∧ D.Sends node record.own message.1 := by
  simp [carried, Option.filter_eq_some_iff]

/-- The message in flight after the mover's choice. -/
def flight (node : G.Node) (trail : N.Trail) (record : N.Record) (choice : Option G.Action) :
    Option N.Message :=
  match carried node record with
  | some message => some message
  | none => choice.map (·, now trail)

/-- What the others see of a message in flight. -/
def visible (node : G.Node) (record : G.Record) (message : Option N.Message) : Option N.Trace :=
  message.bind fun message => N.trace node record message.1

/-- The note about a failure. -/
def failNote : Option N.Message → Note G.Action N.patience
  | none => .silent
  | some message => .lost message.1 message.2

/-- The law after a message is included. -/
def arrive (node : G.Node) (trail : N.Trail) (record : N.Record) (message : N.Message) :
    PMF (N.Node × N.Record) :=
  (G.move node record.own message.1).map fun child =>
    (spot child.1 (.done (visible node record.own (some message)) :: trail),
      ⟨child.2, Function.update record.notes node (.sent message.2), none⟩)

/-- What happens if nothing is included at the current chance. -/
def miss (node : G.Node) (trail : N.Trail) (record : N.Record) (message : Option N.Message) :
    N.Node × N.Record :=
  if clock trail < N.patience then
    (spot node (.wait (visible node record.own message) :: trail),
      { record with pending := message })
  else (spot (D.fail node) (.done (visible node record.own message) :: trail),
    ⟨D.quiet node record.own, Function.update record.notes node (failNote message), none⟩)

open Classical in
/-- The law of a move. Sending nothing is `none`. -/
def move (place : N.Node) (record : N.Record) (choice : Option G.Action) :
    PMF (N.Node × N.Record) :=
  match flight place.1.1 place.1.2 record choice with
  | none => PMF.pure (miss place.1.1 place.1.2 record none)
  | some message =>
      if place.1.1 ∈ D.timed then
        mix (N.chance place.1.1 (opening place.1.2) message.2 (clock place.1.2))
          (N.chance_nonneg _ _ _ _) (N.chance_le_one _ _ _ _)
          (arrive place.1.1 place.1.2 record message)
          (PMF.pure (miss place.1.1 place.1.2 record (some message)))
      else arrive place.1.1 place.1.2 record message

/-- What the mover can do. A player with a pending message has to wait. -/
def options (place : N.Node) (record : N.Record) : Set (Option G.Action) :=
  {choice | match carried place.1.1 record, choice with
    | some _, choice => choice = none
    | none, none => place.1.1 ∈ D.timed
    | none, some action => D.Sends place.1.1 record.own action}

theorem options_carried {place : N.Node} {record : N.Record} {message : N.Message}
    (sent : carried place.1.1 record = some message) {choice : Option G.Action} :
    choice ∈ options place record ↔ choice = none := by
  simp [options, sent]

theorem options_none {place : N.Node} {record : N.Record}
    (idle : carried place.1.1 record = none) :
    none ∈ options place record ↔ place.1.1 ∈ D.timed := by
  simp [options, idle]

theorem options_some {place : N.Node} {record : N.Record}
    (idle : carried place.1.1 record = none) {action : G.Action} :
    some action ∈ options place record ↔ D.Sends place.1.1 record.own action := by
  simp [options, idle]

theorem options_nonempty (place : N.Node) (record : N.Record) :
    (options place record).Nonempty := by
  cases sent : carried place.1.1 record with
  | some message => exact ⟨none, (options_carried sent).mpr rfl⟩
  | none =>
      by_cases timed : place.1.1 ∈ D.timed
      · exact ⟨none, (options_none sent).mpr timed⟩
      · obtain ⟨action, offered⟩ := G.menu_nonempty place.1.1 record.own
        exact ⟨some action, (options_some sent).mpr ⟨offered, fun inside => absurd inside timed⟩⟩

/-- A message in flight can be sent at this turn. -/
theorem flight_sends {place : N.Node} {record : N.Record} {choice : Option G.Action}
    (offered : choice ∈ options place record) {message : N.Message}
    (flies : flight place.1.1 place.1.2 record choice = some message) :
    D.Sends place.1.1 record.own message.1 := by
  unfold flight at flies
  cases sent : carried place.1.1 record with
  | some earlier =>
      simp only [sent, Option.some.injEq] at flies
      exact flies ▸ (carried_eq_some.mp sent).2.2
  | none =>
      simp only [sent] at flies
      obtain ⟨action, rfl, rfl⟩ := Option.map_eq_some_iff.mp flies
      exact (options_some sent).mp offered

/-- Without a message in flight the turn has a deadline. -/
theorem flight_none {place : N.Node} {record : N.Record} {choice : Option G.Action}
    (offered : choice ∈ options place record)
    (nothing : flight place.1.1 place.1.2 record choice = none) : place.1.1 ∈ D.timed := by
  unfold flight at nothing
  cases sent : carried place.1.1 record with
  | some earlier => simp [sent] at nothing
  | none =>
      simp only [sent, Option.map_eq_none_iff] at nothing
      exact (options_none sent).mp (nothing ▸ offered)

theorem valid_done {place : N.Node} {child : G.Node} (entered : child ≠ G.root)
    (parent : G.parent child = place.1.1) (seen : Option N.Trace) :
    N.Valid child (.done seen :: place.1.2) := ⟨entered, parent ▸ place.2⟩

/-- The ways to make a move: the message is included, the turn goes on, or it ends with a
failure. -/
theorem move_cases {place : N.Node} {record : N.Record} {choice : Option G.Action}
    {child : N.Node × N.Record} (running : ¬ G.Leaf place.1.1)
    (offered : choice ∈ options place record)
    (reached : child ∈ (move place record choice).support) :
    (∃ message next, flight place.1.1 place.1.2 record choice = some message ∧
      D.Sends place.1.1 record.own message.1 ∧
      next ∈ (G.move place.1.1 record.own message.1).support ∧
      ∃ valid : N.Valid next.1 (.done (visible place.1.1 record.own (some message)) :: place.1.2),
        child = (⟨(next.1, .done (visible place.1.1 record.own (some message)) :: place.1.2),
            valid⟩, ⟨next.2, Function.update record.notes place.1.1 (.sent message.2), none⟩)) ∨
    (place.1.1 ∈ D.timed ∧ ∃ message, flight place.1.1 place.1.2 record choice = message ∧
      ((∃ valid : N.Valid place.1.1 (.wait (visible place.1.1 record.own message) :: place.1.2),
        child = (⟨(place.1.1, .wait (visible place.1.1 record.own message) :: place.1.2), valid⟩,
          { record with pending := message })) ∨
      ∃ valid : N.Valid (D.fail place.1.1) (.done (visible place.1.1 record.own message) ::
          place.1.2),
        child = (⟨(D.fail place.1.1, .done (visible place.1.1 record.own message) :: place.1.2),
            valid⟩, ⟨D.quiet place.1.1 record.own,
            Function.update record.notes place.1.1 (failNote message), none⟩))) := by
  have missed (timed : place.1.1 ∈ D.timed) (message : Option N.Message)
      (same : child = miss place.1.1 place.1.2 record message) :
      (∃ valid : N.Valid place.1.1 (.wait (visible place.1.1 record.own message) :: place.1.2),
        child = (⟨(place.1.1, .wait (visible place.1.1 record.own message) :: place.1.2), valid⟩,
          { record with pending := message })) ∨
      ∃ valid : N.Valid (D.fail place.1.1) (.done (visible place.1.1 record.own message) ::
          place.1.2),
        child = (⟨(D.fail place.1.1, .done (visible place.1.1 record.own message) :: place.1.2),
            valid⟩, ⟨D.quiet place.1.1 record.own,
            Function.update record.notes place.1.1 (failNote message), none⟩) := by
    unfold miss at same
    split_ifs at same with early
    · have valid : N.Valid place.1.1 (.wait (visible place.1.1 record.own message) :: place.1.2) :=
        ⟨place.2, timed, early⟩
      exact .inl ⟨valid, by rw [same, spot_eq valid]⟩
    · have valid := valid_done (D.fail_child timed).1 (D.fail_child timed).2
        (visible place.1.1 record.own message)
      exact .inr ⟨valid, by rw [same, spot_eq valid]⟩
  have arrived {message : N.Message}
      (flies : flight place.1.1 place.1.2 record choice = some message)
      (inside : child ∈ (arrive place.1.1 place.1.2 record message).support) :
      ∃ next, D.Sends place.1.1 record.own message.1 ∧
        next ∈ (G.move place.1.1 record.own message.1).support ∧
        ∃ valid : N.Valid next.1 (.done (visible place.1.1 record.own (some message)) ::
            place.1.2),
          child = (⟨(next.1, .done (visible place.1.1 record.own (some message)) :: place.1.2),
              valid⟩,
            ⟨next.2, Function.update record.notes place.1.1 (.sent message.2), none⟩) := by
    obtain ⟨next, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp inside
    have sends := flight_sends offered flies
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) sends.1 possible
    have valid := valid_done entered parent (visible place.1.1 record.own (some message))
    exact ⟨next, sends, possible, valid, by rw [spot_eq valid]⟩
  cases flies : flight place.1.1 place.1.2 record choice with
  | none =>
      simp only [move, flies, PMF.mem_support_pure_iff] at reached
      have timed := flight_none offered flies
      exact .inr ⟨timed, none, rfl, missed timed none reached⟩
  | some message =>
      simp only [move, flies] at reached
      split_ifs at reached with timed
      · rcases support_mix_subset _ _ _ _ _ reached with inside | outside
        · obtain ⟨next, rest⟩ := arrived flies inside
          exact .inl ⟨message, next, rfl, rest⟩
        · rw [PMF.mem_support_pure_iff] at outside
          exact .inr ⟨timed, some message, rfl, missed timed _ outside⟩
      · obtain ⟨next, rest⟩ := arrived flies reached
        exact .inl ⟨message, next, rfl, rest⟩

/-- The node before the last step. -/
def before (place : N.Node) : N.Node :=
  match place with
  | ⟨(node, []), valid⟩ => ⟨(node, []), valid⟩
  | ⟨(node, .wait _ :: trail), valid⟩ => ⟨(node, trail), valid.1⟩
  | ⟨(node, .done _ :: trail), valid⟩ => ⟨(G.parent node, trail), valid.2⟩

/-- The records that a player can have. -/
def possible (place : N.Node) (who : G.Player) : Set N.Record :=
  {record | record.own ∈ G.held place.1.1 who ∧
    (∀ other, G.rank place.1.1 ≤ G.rank other → record.notes other = .unused) ∧
    ∀ message, record.pending = some message → who = G.mover place.1.1 ∧ place.1.1 ∈ D.timed ∧
      D.Sends place.1.1 record.own message.1 ∧ message.2.val < clock place.1.2}

theorem carried_of_possible {place : N.Node} {who : G.Player} {record : N.Record}
    (holds : record ∈ possible place who) : carried place.1.1 record = record.pending := by
  cases sent : record.pending with
  | none => simp [carried, sent]
  | some message =>
      obtain ⟨_, timed, sends, _⟩ := holds.2.2 message sent
      exact carried_eq_some.mpr ⟨sent, timed, sends⟩

/-- The message in flight tells what the mover did. -/
theorem flight_injective {place : N.Node} {who : G.Player} {record record' : N.Record}
    {choice choice' : Option G.Action} (holds : record ∈ possible place who)
    (holds' : record' ∈ possible place who) (offered : choice ∈ options place record)
    (offered' : choice' ∈ options place record')
    (same : flight place.1.1 place.1.2 record choice = flight place.1.1 place.1.2 record' choice') :
    record.pending = record'.pending ∧ choice = choice' := by
  have current := now_val place.2
  have early {record : N.Record} (holds : record ∈ possible place who) {message : N.Message}
      (sent : record.pending = some message) : message.2 ≠ now place.1.2 := fun equal => by
    have := (holds.2.2 message sent).2.2.2
    rw [equal, current] at this
    exact lt_irrefl _ this
  unfold flight at same
  rw [carried_of_possible holds, carried_of_possible holds'] at same
  cases sent : record.pending with
  | some message =>
      have stays := (options_carried ((carried_of_possible holds).trans sent)).mp offered
      cases sent' : record'.pending with
      | some message' =>
          have stays' := (options_carried ((carried_of_possible holds').trans sent')).mp offered'
          simp only [sent, sent'] at same
          exact ⟨same, stays.trans stays'.symm⟩
      | none =>
          simp only [sent, sent'] at same
          obtain ⟨action, _, rfl⟩ := Option.map_eq_some_iff.mp same.symm
          exact absurd rfl (early holds sent)
  | none =>
      cases sent' : record'.pending with
      | some message' =>
          simp only [sent, sent'] at same
          obtain ⟨action, _, rfl⟩ := Option.map_eq_some_iff.mp same
          exact absurd rfl (early holds' sent')
      | none =>
          simp only [sent, sent'] at same
          exact ⟨rfl, Option.map_injective (fun _ _ equal => congrArg Prod.fst equal) same⟩

theorem failNote_injective : Function.Injective (failNote (N := N)) := by
  rintro (_ | ⟨action, tick⟩) (_ | ⟨action', tick'⟩) same <;> simp_all [failNote]

/-- A player remembers its notes about earlier turns. -/
theorem notes_injective {place : N.Node} {who : G.Player} {record record' : N.Record}
    (holds : record ∈ possible place who) (holds' : record' ∈ possible place who)
    {note note' : Note G.Action N.patience}
    (same : Function.update record.notes place.1.1 note =
      Function.update record'.notes place.1.1 note') :
    record.notes = record'.notes ∧ note = note' := by
  refine ⟨funext fun other => ?_, by simpa using congrFun same place.1.1⟩
  by_cases here : other = place.1.1
  · subst here
    rw [holds.2.1 _ le_rfl, holds'.2.1 _ le_rfl]
  · simpa [Function.update_of_ne here] using congrFun same other

theorem move_remembers {place : N.Node} {record record' : N.Record}
    {choice choice' : Option G.Action} {child : N.Node × N.Record} (running : ¬ G.Leaf place.1.1)
    (holds : record ∈ possible place (G.mover place.1.1))
    (holds' : record' ∈ possible place (G.mover place.1.1))
    (offered : choice ∈ options place record) (offered' : choice' ∈ options place record')
    (reached : child ∈ (move place record choice).support)
    (reached' : child ∈ (move place record' choice').support) :
    record = record' ∧ choice = choice' := by
  have finish (own : record.own = record'.own) (notes : record.notes = record'.notes)
      (flights : flight place.1.1 place.1.2 record choice =
        flight place.1.1 place.1.2 record' choice') : record = record' ∧ choice = choice' := by
    obtain ⟨pending, choices⟩ := flight_injective holds holds' offered offered' flights
    exact ⟨Record.ext own notes pending, choices⟩
  have child_running := running_iff.mp running
  rcases move_cases running offered reached with ⟨message, next, flies, sends, possible, _, rfl⟩ |
    ⟨timed, message, flies, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
  rcases move_cases running offered' reached' with
    ⟨message', next', flies', sends', possible', _, same⟩ |
    ⟨timed', message', flies', ⟨_, same⟩ | ⟨_, same⟩⟩ <;>
  simp only [Prod.mk.injEq, Subtype.mk.injEq, Record.mk.injEq, List.cons.injEq, reduceCtorEq,
    false_and, and_false, and_true] at same
  · obtain ⟨⟨node, _⟩, own, notes⟩ := same
    obtain rfl : next = next' := Prod.ext node own
    obtain ⟨owns, actions⟩ := G.remembers child_running holds.1 holds'.1 sends.1 sends'.1
      possible possible'
    obtain ⟨notes, ticks⟩ := notes_injective holds holds' notes
    refine finish owns notes (flies.trans (Eq.trans ?_ flies'.symm))
    exact congrArg some (Prod.ext actions (by simpa using ticks))
  · exact absurd same.1.1 (D.act_ne_fail timed' sends.1 (sends.2 timed') possible)
  · obtain ⟨_, own, notes, pending⟩ := same
    exact finish own notes (flies.trans (pending.trans flies'.symm))
  · exact absurd same.1.1.symm (D.act_ne_fail timed sends'.1 (sends'.2 timed) possible')
  · obtain ⟨_, own, notes⟩ := same
    have passes (record : G.Record) : (D.fail place.1.1, D.quiet place.1.1 record) ∈
        (G.move place.1.1 record D.pass).support := by
      rw [D.move_pass timed, PMF.mem_support_pure_iff]
    obtain ⟨owns, _⟩ := G.remembers child_running holds.1 holds'.1 (D.pass_offered timed _)
      (D.pass_offered timed _) (passes _) (own ▸ passes _)
    obtain ⟨notes, messages⟩ := notes_injective holds holds' notes
    exact finish owns notes (flies.trans ((failNote_injective messages).trans flies'.symm))

theorem running_of_child {place : N.Node}
    (child : ∃ other : N.Node, other ≠ ⟨(G.root, []), rfl⟩ ∧ before other = place) :
    ¬ G.Leaf place.1.1 := by
  obtain ⟨⟨⟨node, trail⟩, valid⟩, entered, rfl⟩ := child
  match trail, valid with
  | [], valid => exact absurd (eq_root valid) entered
  | .wait _ :: _, valid => exact D.running valid.2.1
  | .done _ :: _, valid => exact running_iff.mpr ⟨node, valid.1, rfl⟩

variable (N)

/-- The game over the network. -/
@[reducible] def game : RecordGame where
  Player := G.Player
  Node := N.Node
  Record := N.Record
  Action := Option G.Action
  nodeDecidable := Classical.decEq _
  recordDecidable := Classical.decEq _
  root := ⟨(G.root, []), rfl⟩
  parent := before
  rank place := place.1.2.length
  start who := ⟨G.start who, fun _ => .unused, none⟩
  mover place := G.mover place.1.1
  menu := options
  move := move
  held := possible
  rank_root := rfl
  rank_parent := by
    rintro ⟨⟨node, trail⟩, valid⟩ entered
    match trail, valid with
    | [], valid => exact absurd (eq_root valid) entered
    | .wait _ :: _, _ => rfl
    | .done _ :: _, _ => rfl
  menu_nonempty := options_nonempty
  enters child offered reached := by
    rcases move_cases (running_of_child child) offered reached with
      ⟨_, _, _, sends, possible, valid, rfl⟩ | ⟨timed, _, _, ⟨valid, rfl⟩ | ⟨valid, rfl⟩⟩
    · obtain ⟨_, parent⟩ := G.enters (running_iff.mp (running_of_child child)) sends.1 possible
      exact ⟨fun same => by simp at same, Subtype.ext (Prod.ext parent rfl)⟩
    · exact ⟨fun same => by simp at same, rfl⟩
    · exact ⟨fun same => by simp at same, Subtype.ext (Prod.ext (D.fail_child timed).2 rfl)⟩
  held_start who := ⟨G.held_start who, fun _ _ => rfl, fun _ sent => by simp at sent⟩
  held_own {place record choice child} exists_ holds offered reached := by
    have running := running_of_child exists_
    have quiet (next : G.Node) (entered : next ≠ G.root) (parent : G.parent next = place.1.1)
        (note : Note G.Action N.patience) (other : G.Node) (deep : G.rank next ≤ G.rank other) :
        Function.update record.notes place.1.1 note other = .unused := by
      have := G.rank_parent entered
      rw [parent] at this
      rw [Function.update_of_ne (fun same => by subst same; omega)]
      exact holds.2.1 other (by omega)
    rcases move_cases running offered reached with
      ⟨_, _, _, sends, possible, valid, rfl⟩ | ⟨timed, message, flies, ⟨valid, rfl⟩ | ⟨valid, rfl⟩⟩
    · obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) sends.1 possible
      exact ⟨G.held_own (running_iff.mp running) holds.1 sends.1 possible,
        quiet _ entered parent _, fun _ sent => by simp at sent⟩
    · refine ⟨holds.1, holds.2.1, fun later sent => ⟨rfl, timed, ?_, ?_⟩⟩
      · exact flight_sends offered (flies.trans sent)
      · have flies := flies.trans sent
        change later.2.val < clock place.1.2 + 1
        unfold flight at flies
        rw [carried_of_possible holds] at flies
        cases earlier : record.pending with
        | some message' =>
            simp only [earlier, Option.some.injEq] at flies
            subst flies
            exact (holds.2.2 _ earlier).2.2.2.trans (Nat.lt_succ_self _)
        | none =>
            simp only [earlier] at flies
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp flies
            exact (now_val place.2).trans_lt (Nat.lt_succ_self _)
    · obtain ⟨entered, parent⟩ := D.fail_child timed
      refine ⟨G.held_own (running_iff.mp running) holds.1 (D.pass_offered timed record.own)
        (child := (D.fail place.1.1, D.quiet place.1.1 record.own)) ?_,
        quiet _ entered parent _, fun _ sent => by simp at sent⟩
      rw [D.move_pass timed, PMF.mem_support_pure_iff]
  held_other := by
    rintro ⟨⟨node, trail⟩, valid⟩ who entered other record holds
    match trail, valid with
    | [], valid => exact absurd (eq_root valid) entered
    | .wait _ :: trail, valid =>
        exact ⟨holds.1, holds.2.1, fun message sent => absurd (holds.2.2 message sent).1 other⟩
    | .done _ :: trail, valid =>
        refine ⟨G.held_other valid.1 other holds.1, fun later deep => holds.2.1 later ?_,
          fun message sent => absurd (holds.2.2 message sent).1 other⟩
        change G.rank node ≤ _ at deep
        exact (Nat.le_succ _).trans ((G.rank_parent valid.1).symm.trans_le deep)
  remembers exists_ := move_remembers (running_of_child exists_)

/-- The state of the original game. -/
def read (state : N.game.State) : G.State := (state.1.1.1, fun who => (state.2 who).own)

/-- The payoffs are those of the original game. -/
def utility (who : N.game.Player) (state : N.game.State) : ℝ := payoff who (N.read state)

variable {N}

theorem leaf_iff {place : N.Node} : N.game.Leaf place ↔ G.Leaf place.1.1 := by
  refine ⟨fun leaf => ?_, fun leaf child entered parent =>
    absurd leaf (running_of_child ⟨child, entered, parent⟩)⟩
  by_contra running
  obtain ⟨child, entered, parent⟩ := running_iff.mp running
  refine leaf ⟨(child, .done none :: place.1.2), valid_done entered parent _⟩
    (fun same => by simp at same) (Subtype.ext (Prod.ext parent rfl))

end Network

end RecordGame

end Vegas
