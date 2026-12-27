module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Expr.Simple
public import Vegas.Source.Language.InitialState
public import Vegas.Game.Program.AbstractNash
public import Vegas.Game.Ledger.Basic

@[expose] public section

/-! # Two reveals that may happen at the same time

Alice and Bob have each committed to a bit. The program only publishes the two bits, so nobody has
a decision to make. A player whose reveal fails pays `loss`, and a player that succeeds while the
other one fails receives `reward`. If nothing fails, nobody pays or receives anything.

The two reveals do not depend on each other. In the graph that relaxes such reveals both are ready
from the start (`Vegas.Examples.WaitingGame.ready`).
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph GameTheory GameTheory.Protocol GameTheory.Math.Probability

abbrev Player := Bool
abbrev alice : Player := false
abbrev bob : Player := true

def initialCtx : SourceCtx Player simpleExpr :=
  [(0, .commitment alice .bool), (1, .commitment bob .bool)]

def program : SourceProgram Player simpleExpr initialCtx {0, 1} :=
  .reveal 2 alice 0 (by decide) .here (by decide) <|
  .reveal 3 bob 1 (by decide) (.there (.there .here)) (by decide) <|
  .ret []

def start : State simpleExpr initialCtx :=
  Env.cons (.success true) <| Env.cons (.success true) <| Env.empty _

def setup : Setup (Player := Player) (L := simpleExpr) where
  context := initialCtx
  namesNodup := by decide
  initialDistribution := PMF.pure start
  sealedInputs := {0, 1}
  program := program
  sealedInputs_eq := rfl
  disqualificationTransfers := fun _ => 0

instance : setup.FiniteInitialSupport where
  support_finite := by change (PMF.pure _).support.Finite; simp

theorem finiteBindingTypes : program.FiniteBindingTypes := trivial

theorem wellFormed : setup.WellFormed where
  initialValues := by
    intro initial supported name owner payload cell
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
    cases cell with
    | here => exact ⟨true, rfl⟩
    | there cell => cases cell with
      | here => exact ⟨true, rfl⟩
      | there cell => cases cell
  guardsSatisfiable := fun _ _ => trivial

/-- What the program published for a player. -/
def published (outcome : PublicOutcome program) : Player → PublicationResult Bool
  | false => outcome.values.get (.there .here)
  | true => outcome.values.get .here

/-- What two results are worth to a player: a failure costs `loss`, and it pays the other player
`reward`. -/
def worth (loss reward : ℝ) (own other : PublicationResult Bool) : ℝ :=
  if own.isFailure then -loss else if other.isFailure then reward else 0

def utility (loss reward : ℝ) (result : Unit × PublicOutcome program) (who : Player) : ℝ :=
  worth loss reward (published result.2 who) (published result.2 !who)

/-- The reveals do not wait for each other. -/
abbrev dependencies := setup.dataflowGraph.bindingDependencies setup.revealDependencies
abbrev graph := compiledGraph setup dependencies

theorem relaxed : graph.RevealRelaxedOrdered :=
  setup.programOrderGraph.relaxReveals.relaxBindings_revealRelaxedOrdered
    (setup.programOrderGraph.relaxReveals_revealRelaxedOrdered
      (toProgramOrderGraph_barrierOrdered setup.program).revealRelaxedOrdered)

/-- The reveal of a player. -/
def reveal : Player → graph.EventId
  | false => ⟨0, by decide⟩
  | true => ⟨1, by decide⟩

/-- The commitment that a player opens. -/
def sealed : Player → graph.InputId
  | false => ⟨0, by decide⟩
  | true => ⟨1, by decide⟩

theorem actor_reveal (who : Player) : graph.actor? (reveal who) = some who := by
  cases who <;> rfl

theorem reveal_surjective (event : graph.EventId) : ∃ who, event = reveal who := by
  change Fin 2 at event
  fin_cases event
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem reveal_injective : Function.Injective reveal := by
  intro first second same
  have acts := (actor_reveal first).symm.trans ((congrArg graph.actor? same).trans
    (actor_reveal second))
  exact Option.some.inj acts

theorem reveals_independent : setup.dataflowGraph.IndependentReveals ⟨0, by decide⟩
    ⟨1, by decide⟩ := by
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> decide

theorem reveal_predecessors (who : Player) : graph.order.predecessors (reveal who) = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun prior member => ?_
  have earlier := graph.order.predecessor_lt member
  cases who
  · exact Nat.not_lt_zero _ earlier
  · have same : prior = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp earlier)
    subst same
    have edge := (Finset.mem_filter.mp member).1
    exact (Finset.mem_filter.mp edge).2 reveals_independent

/-- **Both reveals are ready until they are over.** -/
theorem ready {config : graph.Config} {who : Player}
    (unfinished : reveal who ∉ config.cut.completed) : config.cut.Ready (reveal who) :=
  ⟨unfinished, by rw [reveal_predecessors]; exact Finset.empty_subset _⟩

end Vegas.Examples.WaitingGame
