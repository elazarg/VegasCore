module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Deadline.Preservation

@[expose] public section

/-! # Odds–Evens with a deadline for every message

Odd and Even each bind a bit, and then each opens it. All four events have a
deadline. A message sent after waiting is included with probability `q`, and
nothing shows that it was lost. A player that fails pays a forfeit. If only one
player fails, the other one receives a prize.

Allowing late messages at all four deadlines keeps the law of results of every
sequential equilibrium, whatever the forfeit and the prize are. This includes
equilibria in which a player fails on purpose.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Math.Probability

/-- The two players, and a third one that takes over skipped events. -/
inductive DeadlineOddsEvens.Seat
  | odd
  | even
  | bystander
  deriving DecidableEq, Fintype

/-- A player binds a bit or opens its bit. -/
inductive DeadlineOddsEvens.Choice
  | bind (bit : Bool)
  | open
  deriving DecidableEq, Fintype

namespace DeadlineOddsEvens

/-- The bit that a player has bound. -/
def bound : List (DeadlineGame.Fact Choice Unit) → Bool
  | .acted (.bind bit) _ :: _ => bit
  | _ :: log => bound log
  | [] => false

/-- Whether an opened pair of bits makes the player win. -/
def wins : Seat → Bool → Bool → Prop
  | .odd, first, second => first ≠ second
  | .even, first, second => first = second
  | .bystander, _, _ => False

open Classical in
/-- Four events: Odd binds, Even binds, Odd opens, Even opens. A signal is
`none` for a binding and the bit for an opening. -/
def game (q forfeit prize : ℝ) (positive : 0 < q) (proper : q ≤ 1) : DeadlineGame where
  Player := Seat
  Signal := Option Bool
  Private := Unit
  Residue := Unit
  Action := Choice
  length := 4
  schedule past := if past.length % 2 = 0 then .odd else .even
  bystander := .bystander
  idle := (none, ())
  deadline _ := True
  menu past _ := if past.length < 2 then Set.range .bind else {.open}
  menu_nonempty past _ := by
    split_ifs
    · exact ⟨_, false, rfl⟩
    · exact Set.singleton_nonempty _
  perform _ log
    | .bind _ => PMF.pure (none, ())
    | .open => PMF.pure (some (bound log), ())
  residue _ _ _ := none
  inclusion _ := q
  inclusion_pos _ := positive
  inclusion_le_one _ := proper
  pay who past _ := if who = .bystander then 0 else match past with
    | [.inl (some second), .inl (some first), _, _] => if wins who first second then 1 else -1
    | _ => prize
  leave _ _ := -forfeit

variable (q forfeit prize : ℝ) (positive : 0 < q) (proper : q ≤ 1)

/-- Every law of results of a sequential equilibrium without late messages is
one with late messages. -/
theorem results_subset : (game q forfeit prize positive proper).results
      {node | DeadlineGame.waiting node.1 = true} ⊆
    (game q forfeit prize positive proper).results ∅ :=
  DeadlineGame.results_subset _

/-- There is such a law. -/
theorem results_nonempty : ((game q forfeit prize positive proper).results
    {node | DeadlineGame.waiting node.1 = true}).Nonempty :=
  RecordGame.results_nonempty _ _

/-- Odd can be late with its first message. -/
theorem odd_waits : (game q forfeit prize positive proper).timed [] :=
  ⟨Finset.notMem_empty _, Seat.noConfusion, trivial⟩

end DeadlineOddsEvens

end Vegas
