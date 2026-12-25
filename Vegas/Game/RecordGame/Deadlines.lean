module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Basic

@[expose] public section

/-! # Record games in which players may fail

At a turn with a deadline a player may fail. Everyone sees the failure. The player is then
out of the game, and its payoff depends on its own record only.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

namespace RecordGame

variable {G : RecordGame}

variable (G) in
/-- The turns at which a player may fail, and what a failure means. -/
structure Deadlines (payoff : G.Player → G.State → ℝ) where
  timed : Set G.Node
  /-- The action of a player that fails. -/
  pass : G.Action
  /-- The node after a failure. -/
  fail : G.Node → G.Node
  /-- The record of a player that failed. -/
  quiet : G.Node → G.Record → G.Record
  /-- The players that have failed. -/
  gone : G.Node → Set G.Player
  /-- The payoff of a player that has failed, given its record. -/
  exit : G.Player → G.Record → ℝ
  running : ∀ {node}, node ∈ timed → ¬ G.Leaf node
  pass_offered : ∀ {node}, node ∈ timed → ∀ record, pass ∈ G.menu node record
  move_pass : ∀ {node}, node ∈ timed → ∀ record,
    G.move node record pass = PMF.pure (fail node, quiet node record)
  /-- A failure is public. -/
  act_ne_fail : ∀ {node record action child}, node ∈ timed → action ∈ G.menu node record →
    action ≠ pass → child ∈ (G.move node record action).support → child.1 ≠ fail node
  gone_fail : ∀ {node}, node ∈ timed → G.mover node ∈ gone (fail node)
  gone_child : ∀ {node who}, node ≠ G.root → who ∈ gone (G.parent node) → who ∈ gone node
  gone_mover : ∀ {node}, ¬ G.Leaf node → G.mover node ∉ gone node
  pays : ∀ {node who}, G.Leaf node → who ∈ gone node → ∀ records,
    payoff who (node, records) = exit who (records who)

namespace Deadlines

variable {payoff : G.Player → G.State → ℝ} (D : G.Deadlines payoff)

/-- The mover can choose this action, and it is not a failure. -/
def Sends (node : G.Node) (record : G.Record) (action : G.Action) : Prop :=
  action ∈ G.menu node record ∧ (node ∈ D.timed → action ≠ D.pass)

theorem fail_child {node : G.Node} (timed : node ∈ D.timed) :
    D.fail node ≠ G.root ∧ G.parent (D.fail node) = node := by
  obtain ⟨record⟩ : Nonempty G.Record := ⟨G.start (G.mover node)⟩
  refine G.enters (running_iff.mp (D.running timed)) (D.pass_offered timed record)
    (child := (D.fail node, D.quiet node record)) ?_
  rw [D.move_pass timed, PMF.mem_support_pure_iff]

open Classical in
/-- Failing means to send nothing. -/
def hold (action : G.Action) : Option G.Action := if action = D.pass then none else some action

/-- A player that has failed has its exit payoff. -/
theorem value_gone {table : G.Table} (legal : G.Legal table)
    {who : G.Player} {node : G.Node} (gone : who ∈ D.gone node) (records : G.Player → G.Record) :
    G.value table (payoff who) (node, records) = D.exit who (records who) :=
  value_absent legal (out := {node | who ∈ D.gone node}) (fun entered => D.gone_child entered)
    (fun gone running same => D.gone_mover running (same ▸ gone))
    (fun gone stopped records => D.pays stopped gone records) node gone records

variable {D}

theorem hold_eq_some {action other : G.Action} :
    D.hold action = some other ↔ action = other ∧ other ≠ D.pass := by
  unfold hold
  split_ifs with passes
  · simp only [false_iff, not_and, not_not]
    exact fun same => same ▸ passes
  · simp only [Option.some.injEq]
    exact ⟨fun same => ⟨same, same ▸ passes⟩, And.left⟩

theorem hold_eq_none {action : G.Action} : D.hold action = none ↔ action = D.pass := by
  unfold hold
  split_ifs with passes <;> simp [passes]

end Deadlines

end RecordGame

end Vegas
