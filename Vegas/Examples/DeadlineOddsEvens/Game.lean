module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Deadline.Withholding
public import Vegas.Examples.OddsEvens.Setup

@[expose] public section

/-! # Odds–Evens with a deadline for every message

Even and Odd each bind a bit, and then each opens it. All four events have a
deadline. A message sent after waiting is included with probability `q`, and
nothing shows that it was lost. The payoffs are those of the program
`Vegas.Examples.OddsEvens.program`: a player that fails receives nothing, and a
player whose opponent alone failed receives the whole pot.

Allowing late messages at all four deadlines keeps the law of results of every
sequential equilibrium, including those in which a player fails on purpose.
Failing never pays more than playing, so the results of the game in which nobody
can fail are kept as well.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Math.Probability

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

/-- The published result of an opening. -/
def opened : Option Bool ⊕ Option Unit → PublicationResult Bool
  | .inl (some bit) => .success bit
  | _ => .failure

/-- The payoff of a player that did not fail. The bystander is `none`. -/
def pay (who : Option Bool) (past : List (Option Bool ⊕ Option Unit)) : ℝ :=
  match who, past with
  | some who, odd :: even :: _ => Examples.OddsEvens.cash (opened even) (opened odd) who
  | _, _ => 0

theorem pay_nonneg (who : Option Bool) (past : List (Option Bool ⊕ Option Unit)) :
    0 ≤ pay who past := by
  unfold pay
  split
  · unfold Examples.OddsEvens.cash
    split <;> (try split_ifs) <;> norm_num
  · exact le_rfl

/-- Four events: Even binds, Odd binds, Even opens, Odd opens. A signal is
`none` for a binding and the bit for an opening. A third player, `none`, takes
over skipped events. -/
def game (q : ℝ) (positive : 0 < q) (proper : q ≤ 1) : DeadlineGame where
  Player := Option Bool
  Signal := Option Bool
  Private := Unit
  Residue := Unit
  Action := Choice
  length := 4
  schedule past := some (past.length % 2 == 1)
  bystander := none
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
  pay who past _ := pay who past
  leave _ _ := 0

variable (q : ℝ) (positive : 0 < q) (proper : q ≤ 1)

/-- Every law of results of a sequential equilibrium without late messages is
one with late messages. -/
theorem results_subset : (game q positive proper).results (game q positive proper).second ⊆
    (game q positive proper).results ∅ :=
  DeadlineGame.results_subset _

/-- Failing never pays. -/
theorem deterrent : (game q positive proper).Deterrent := by
  intro who log past logs _ _ _ _
  exact pay_nonneg who past

/-- Every law of results of the game in which nobody can fail or be late is one
with both options. -/
theorem results_subset_of_deterrent :
    (game q positive proper).results Set.univ ⊆ (game q positive proper).results ∅ :=
  (deterrent q positive proper).results_subset

/-- There is such a law. -/
theorem results_nonempty : ((game q positive proper).results Set.univ).Nonempty :=
  RecordGame.results_nonempty _ _

/-- Even can be late with its first message. -/
theorem even_waits : (game q positive proper).timed [] :=
  ⟨Finset.notMem_empty _, Option.some_ne_none _, trivial, by simp [game]⟩

end DeadlineOddsEvens

end Vegas
