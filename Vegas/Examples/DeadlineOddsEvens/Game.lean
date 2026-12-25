module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.DeadlineGame
public import Vegas.Examples.OddsEvens.Setup

@[expose] public section

/-! # Odds–Evens with a deadline for every message

Even and Odd each bind a bit, and then each opens it. All four events have a deadline. The
payoffs are those of the program `Vegas.Examples.OddsEvens.program`: a player that fails
receives nothing, and a player whose opponent alone failed receives the whole pot.

On the network `Vegas.DeadlineOddsEvens.mempool` everyone sees pending messages. A pending
binding does not show the bit, and a pending opening does. A message sent at the first
chance is surely included by the deadline, and a later one may be lost.

Every network keeps the law of results of every sequential equilibrium, including those in
which a player fails on purpose. Failing never pays more than playing, so the results of the
game in which nobody can fail are kept as well.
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
def bound : List (Option (Choice × Unit)) → Bool
  | some (.bind bit, _) :: _ => bit
  | _ :: log => bound log
  | [] => false

/-- The published result of an opening. -/
def opened : Option (Option Bool) → PublicationResult Bool
  | some (some bit) => .success bit
  | _ => .failure

/-- The payoff of a player that did not fail. The bystander is `none`. -/
def pay (who : Option Bool) (past : List (Option (Option Bool))) : ℝ :=
  match who, past with
  | some who, odd :: even :: _ => Examples.OddsEvens.cash (opened even) (opened odd) who
  | _, _ => 0

theorem pay_nonneg (who : Option Bool) (past : List (Option (Option Bool))) :
    0 ≤ pay who past := by
  unfold pay
  split
  · unfold Examples.OddsEvens.cash
    split <;> (try split_ifs) <;> norm_num
  · exact le_rfl

/-- Four events: Even binds, Odd binds, Even opens, Odd opens. A signal is
`none` for a binding and the bit for an opening. A third player, `none`, takes
over skipped events. -/
def rounds : DeadlineGame where
  Player := Option Bool
  Signal := Option Bool
  Private := Unit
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
  pay who past _ := pay who past
  leave _ _ := 0

/-- What everyone sees of a pending message: nothing of a bit that is bound, and the bit that
is opened. -/
def shown (past : rounds.Past) (log : rounds.Log) : Choice → Option Bool
  | .bind _ => none
  | .open => if rounds.schedule past ∈ DeadlineGame.out past then none else some (bound log)

/-- A message shows no more than its action. -/
theorem signal_shown {past : rounds.Past} {log : rounds.Log} {action : Choice}
    {result : Option Bool × Unit} (reached : result ∈ (rounds.act past log action).support) :
    result.1 = shown past log action := by
  unfold DeadlineGame.act at reached
  unfold shown
  split_ifs at reached ⊢ with skipped
  all_goals cases action <;> obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached <;> rfl

/-- A network on which everyone sees pending messages. Each pending message is included with
probability `q` at each chance. One that was sent at the first chance is included at the last
chance at the latest. -/
def mempool (patience : ℕ) (q : ℝ) (nonneg : 0 ≤ q) (proper : q ≤ 1) :
    RecordGame.Network rounds.deadlines where
  Trace := Option Bool
  patience := patience
  chance _ _ sent now := if sent = 0 ∧ now = patience then 1 else q
  chance_nonneg _ _ _ _ := by split_ifs <;> [exact zero_le_one; exact nonneg]
  chance_le_one _ _ _ _ := by split_ifs <;> [exact le_rfl; exact proper]
  prompt _ _ := ⟨patience, le_rfl, ite_eq_left ⟨rfl, rfl⟩⟩
  trace node record choice := choice.map (shown node.1 record.1)
  reveals {node record record' choice choice' child child'} running sends sends' reached reached'
      same := by
    have room := not_not.mp (DeadlineGame.leaf_iff.not.mp running)
    have shows {record : rounds.Record} {choice : Option Choice}
        {child : rounds.Node × rounds.Record} (sends : rounds.deadlines.Sends node record choice)
        (reached : child ∈ (rounds.game.move node record choice).support) :
        child.1.1.head? = some (choice.map (shown node.1 record.1)) := by
      cases choice with
      | none => exact absurd rfl (sends.2 sends.1)
      | some action =>
          obtain ⟨result, performed, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          have valid : DeadlineGame.Valid (D := rounds) (some result.1 :: node.1) :=
            ⟨node.2, room, fun failed => absurd failed (Option.some_ne_none _)⟩
          exact (congrArg List.head? (DeadlineGame.extend_val valid)).trans
            (congrArg (fun signal => some (some signal)) (signal_shown performed))
    exact Option.some.inj ((shows sends reached).symm.trans
      ((congrArg (fun node : rounds.Node => node.1.head?) same).trans (shows sends' reached')))

/-- Every law of results of a sequential equilibrium of the game itself is one over any
network. -/
theorem results_subset (N : RecordGame.Network rounds.deadlines) :
    rounds.game.Results rounds.utility ⊆ PMF.map N.read '' N.game.Results N.utility :=
  N.results_subset

/-- Failing never pays. -/
theorem deterrent : rounds.Deterrent := fun who _ past _ _ _ _ _ => pay_nonneg who past

/-- Every law of results of the game in which everyone has to act is one over any network. -/
theorem results_subset_of_deterrent (N : RecordGame.Network rounds.deadlines) :
    rounds.obliged.Results rounds.utility ⊆ PMF.map N.read '' N.game.Results N.utility :=
  deterrent.results_subset N

/-- There is such a law. -/
theorem results_nonempty : (rounds.obliged.Results rounds.utility).Nonempty :=
  RecordGame.results_nonempty _ _

/-- Even can fail to send its first message. -/
theorem even_timed : rounds.timed [] :=
  ⟨Finset.notMem_empty _, Option.some_ne_none _, trivial, by simp [rounds]⟩

end DeadlineOddsEvens

end Vegas
