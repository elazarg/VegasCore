module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DeadlineOddsEvens.Game
public import Vegas.Source.ProtocolTree

@[expose] public section

/-! # The stages of Odds–Evens

A stage lists the decisions so far. It has a state in the source protocol of the
program, and a public trail with private logs in the deadline game. The tables
below describe one decision on both sides.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability SourceProgram DeadlineGame
open Examples.OddsEvens (program acceptGuard)

namespace DeadlineOddsEvens

/-- The decisions so far. A failure is `none` for a binding and `false` for an
opening. The opening of a player that failed to bind is irrelevant. -/
inductive Stage
  | start
  | one (first : Option Bool)
  | two (first second : Option Bool)
  | three (first second : Option Bool) (opens : Bool)
  | four (first second : Option Bool) (opens opens' : Bool)

namespace Stage

/-- The stage after a decision. -/
def next : Stage → Option Choice → Stage
  | start, some (.bind bit) => one (some bit)
  | start, _ => one none
  | one first, some (.bind bit) => two first (some bit)
  | one first, _ => two first none
  | two first second, choice => three first second (choice == some .open)
  | three first second opens, choice => four first second opens (choice == some .open)
  | four first second opens opens', _ => four first second opens opens'

/-- The number of decisions. -/
def count : Stage → ℕ
  | start => 0
  | one _ => 1
  | two _ _ => 2
  | three _ _ _ => 3
  | four _ _ _ _ => 4

theorem count_le (stage : Stage) : stage.count ≤ 4 := by
  cases stage <;> simp [count]

/-- The player who decides next, unless its event is skipped. -/
def mover : Stage → Option Bool
  | start => some false
  | one _ => some true
  | two first _ => if first.isSome then some false else none
  | three _ second _ => if second.isSome then some true else none
  | four _ _ _ _ => none

/-! ## The deadline game -/

/-- The trail after an event that sent a signal or failed. -/
def record (trail : List (Step (Option Bool) Unit)) :
    Option (Option Bool) → List (Step (Option Bool) Unit)
  | some signal => .sent signal :: trail
  | none => .failed none :: .wait :: trail

/-- What an opening publishes. -/
def opening : Option Bool → Bool → Option (Option Bool)
  | none, _ => some none
  | some bit, opens => if opens then some (some bit) else none

/-- The public trail after both bindings. -/
def bindings (first second : Option Bool) : List (Step (Option Bool) Unit) :=
  record (record [] (first.map fun _ => none)) (second.map fun _ => none)

/-- The public trail. -/
def trail : Stage → List (Step (Option Bool) Unit)
  | start => []
  | one first => record [] (first.map fun _ => none)
  | two first second => bindings first second
  | three first second opens => record (bindings first second) (opening first opens)
  | four first second opens opens' =>
      record (record (bindings first second) (opening first opens)) (opening second opens')

/-- What a player notes about its binding. -/
def bindFact : Option Bool → Fact Choice Unit
  | some bit => .acted (.bind bit) ()
  | none => .quiet

/-- What a player notes about its opening. -/
def openFact (opens : Bool) : Fact Choice Unit := if opens then .acted .open () else .quiet

/-- The private logs. -/
def log : Stage → Option Bool → List (Fact Choice Unit)
  | start, _ => []
  | one first, some false => [bindFact first]
  | one _, _ => []
  | two first _, some false => [bindFact first]
  | two _ second, some true => [bindFact second]
  | two _ _, none => []
  | three first _ opens, some false =>
      if first.isSome then [openFact opens, bindFact first] else [bindFact first]
  | three _ second _, some true => [bindFact second]
  | three first _ _, none => if first.isSome then [] else [.acted .open ()]
  | four first _ opens _, some false =>
      if first.isSome then [openFact opens, bindFact first] else [bindFact first]
  | four _ second _ opens', some true =>
      if second.isSome then [openFact opens', bindFact second] else [bindFact second]
  | four first second _ _, none =>
      (if second.isSome then [] else [.acted .open ()]) ++
        if first.isSome then [] else [.acted .open ()]

/-- The signal of the next event if its owner acts. -/
def signal : Stage → Option Bool
  | two first _ => first
  | three _ second _ => second
  | _ => none

/-- An action that is possible at the next event. -/
def Allows : Stage → Choice → Prop
  | start, .bind _ | one _, .bind _ | two _ _, .open | three _ _ _, .open => True
  | _, _ => False

theorem trail_act {stage : Stage} {action : Choice} (allowed : stage.Allows action) :
    (stage.next (some action)).trail = .sent stage.signal :: stage.trail := by
  cases stage <;> cases action <;> try exact allowed.elim
  case start.bind | one.bind => rfl
  case two.open first _ => cases first <;> rfl
  case three.open _ second _ => cases second <;> rfl

theorem trail_fail {stage : Stage} (decides : stage.mover ≠ none) :
    (stage.next none).trail = .failed none :: .wait :: stage.trail := by
  rcases stage with _ | _ | ⟨_ | _, _⟩ | ⟨_, _ | _, _⟩ | _ <;>
    first | rfl | exact absurd rfl decides

theorem log_act {stage : Stage} {action : Choice} (allowed : stage.Allows action)
    (who : Option Bool) : (stage.next (some action)).log who =
      if who = stage.mover then .acted action () :: stage.log who else stage.log who := by
  rcases stage with _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _ | _, _⟩ | _ <;> cases action <;>
    (try exact allowed.elim) <;> rcases who with _ | _ | _ <;> rfl

theorem log_fail {stage : Stage} (decides : stage.mover ≠ none) (who : Option Bool) :
    (stage.next none).log who =
      if who = stage.mover then .quiet :: stage.log who else stage.log who := by
  rcases stage with _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _ | _, _⟩ | _ <;>
    (try exact absurd rfl decides) <;> rcases who with _ | _ | _ <;> rfl

variable {q : ℝ} {positive : 0 < q} {proper : q ≤ 1}

theorem count_trail (stage : Stage) :
    (past (D := game q positive proper) stage.trail).length = stage.count := by
  rcases stage with _ | ⟨_ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _, _ | _⟩ |
    ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rfl

theorem waiting_trail (stage : Stage) :
    waiting (D := game q positive proper) stage.trail = false := by
  rcases stage with _ | ⟨_ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _, _ | _⟩ |
    ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rfl

theorem skipped_trail {stage : Stage} (running : stage.count < 4) :
    (game q positive proper).schedule (past stage.trail) ∈
      out (D := game q positive proper) (past stage.trail) ↔ stage.mover = none := by
  rcases stage with _ | ⟨_ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _, _ | _⟩ | _
  all_goals first
    | exact absurd running (lt_irrefl _)
    | simp [trail, bindings, record, opening, past, out, game, mover]

theorem owner_trail {stage : Stage} (running : stage.count < 4) :
    (game q positive proper).owner (past stage.trail) = stage.mover := by
  unfold owner
  split_ifs with skipped
  · exact ((skipped_trail running).mp skipped).symm
  · have decides := mt (skipped_trail (positive := positive) (proper := proper) running).mpr skipped
    change some ((past (D := game q positive proper) stage.trail).length % 2 == 1) = _
    rw [count_trail]
    rcases stage with _ | _ | ⟨_ | _, _⟩ | ⟨_, _ | _, _⟩ | _ <;>
      first | exact (decides rfl).elim | simp [mover, count]

end Stage

end DeadlineOddsEvens

end Vegas
