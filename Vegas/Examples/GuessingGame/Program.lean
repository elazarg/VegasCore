module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Math.Probability.Uniform
public import Vegas.Expr.Simple
public import Vegas.Source.Language.InitialState
public import Vegas.Game.Program.IntendedNash
public import Vegas.Game.Ledger.Basic

@[expose] public section

/-! # Two commitments that may happen at the same time

Bob knows a fair bit. Alice commits to a guess of this bit, and Bob commits to a bit that matters to
nobody. Then both open their commitments. A player that does not publish anything loses `1`. Alice
gets `1` for a right guess and nothing for a wrong one. Bob cares about whether Alice publishes a
guess, and what it wants depends on its bit: with the bit `true` it loses `1` if Alice does not
publish one, and with the bit `false` it gains `1`.

In the program nobody can fail, so Bob has nothing to gain, and Alice cannot do better than guess
blindly. The two commitments do not depend on each other. In the graph that relaxes such
commitments both are ready from the start.
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph GameTheory GameTheory.Protocol GameTheory.Math.Probability

abbrev Player := Bool
abbrev alice : Player := false
abbrev bob : Player := true

def initialCtx : SourceCtx Player simpleExpr := [(0, .privateInput bob .bool)]

def program : SourceProgram Player simpleExpr initialCtx ∅ :=
  .commit 1 alice (payload := .bool) (by decide) ⟨[]⟩ <|
  .commit 2 bob (payload := .bool) (by decide) ⟨[]⟩ <|
  .reveal 3 alice 1 (by decide) (.there .here) (by decide) <|
  .reveal 4 bob 2 (by decide) (.there .here) (by decide) <|
  .ret []

/-- The program starts with Bob's bit. -/
def draw (bit : Bool) : State simpleExpr initialCtx := Env.cons bit (Env.empty _)

def setup : Setup (Player := Player) (L := simpleExpr) where
  context := initialCtx
  namesNodup := by decide
  initialDistribution := (uniformLaw Bool).map draw
  obligations := ∅
  program := program
  accounts := by decide
  exitTransfers := fun _ => 0

instance : setup.FiniteInitialSupport where
  support_finite := by
    change ((uniformLaw Bool).map draw).support.Finite
    rw [PMF.support_map]
    exact (Set.toFinite _).image _

theorem expect_fair (f : Bool → ℝ) : expect (uniformLaw Bool) f = (f true + f false) / 2 := by
  rw [expect_eq_sum, Fintype.sum_bool, toReal_uniformDistribution_apply,
    toReal_uniformDistribution_apply, Fintype.card_bool]
  norm_num
  ring

theorem finiteBindingTypes : program.FiniteBindingTypes :=
  ⟨inferInstanceAs (Finite Bool), inferInstanceAs (Finite Bool), trivial⟩

theorem wellFormed : setup.WellFormed where
  initialValues := by
    intro initial _ name owner payload cell
    cases cell with
    | there cell => cases cell
  guardsSatisfiable := by
    intro initial _
    exact ⟨⟨true, rfl⟩, fun _ _ => ⟨⟨true, rfl⟩, fun _ _ => trivial⟩⟩

/-- What the program published for a player. -/
def published (outcome : PublicOutcome program) : Player → PublicationResult Bool
  | false => outcome.values.get (.there .here)
  | true => outcome.values.get .here

/-- What the published results are worth to a player if Bob has the given bit. -/
def worth (bit : Bool) (results : Player → PublicationResult Bool) : Player → ℝ
  | false => match results alice with
    | .success guess => if guess = bit then 1 else 0
    | .failure => -1
  | true => if (results bob).isFailure then -1
    else if (results alice).isFailure then (if bit then -1 else 1) else 0

theorem worth_bounded (bit : Bool) (results : Player → PublicationResult Bool) (who : Player) :
    |worth bit results who| ≤ 1 := by
  unfold worth
  cases who <;> dsimp only <;> repeat' split
  all_goals norm_num

/-- A player that publishes nothing loses `1`. -/
theorem worth_of_failure (bit : Bool) {results : Player → PublicationResult Bool} {who : Player}
    (failed : (results who).isFailure = true) : worth bit results who = -1 := by
  unfold worth
  cases who with
  | false =>
      cases known : results false with
      | failure => rfl
      | success value =>
          rw [known] at failed
          cases failed
  | true => exact ite_eq_left failed

/-- Bob gets nothing if both players publish. -/
theorem worth_of_success (bit : Bool) {results : Player → PublicationResult Bool}
    (fine : ∀ who, ∃ value, results who = .success value) : worth bit results bob = 0 := by
  have kept (who : Player) : (results who).isFailure = false := by
    obtain ⟨value, known⟩ := fine who
    rw [known]
    rfl
  unfold worth
  rw [kept alice, kept bob]
  rfl

def utility (result : Bool × PublicOutcome program) (who : Player) : ℝ :=
  worth result.1 (published result.2) who

/-- Bob's bit in an initial state. -/
def secret (initial : State simpleExpr initialCtx) : Bool := initial.get .here

abbrev dependencies := setup.dataflowGraph.bindingDependencies setup.revealDependencies
abbrev graph := compiledGraph setup dependencies

theorem relaxed : graph.RevealRelaxedOrdered :=
  setup.informationGraph.relaxReveals.relaxBindings_revealRelaxedOrdered
    (setup.informationGraph.relaxReveals_revealRelaxedOrdered
      (toInformationGraph_barrierOrdered setup.program).revealRelaxedOrdered)

/-- The commitment of a player. -/
def commit : Player → graph.EventId
  | false => ⟨0, by decide⟩
  | true => ⟨1, by decide⟩

/-- The reveal of a player. -/
def reveal : Player → graph.EventId
  | false => ⟨2, by decide⟩
  | true => ⟨3, by decide⟩

theorem actor_commit (who : Player) : graph.actor? (commit who) = some who := by
  cases who <;> rfl

theorem actor_reveal (who : Player) : graph.actor? (reveal who) = some who := by
  cases who <;> rfl

theorem event_cases (event : graph.EventId) : ∃ who, event = commit who ∨ event = reveal who := by
  change Fin 4 at event
  fin_cases event
  · exact ⟨false, .inl rfl⟩
  · exact ⟨true, .inl rfl⟩
  · exact ⟨false, .inr rfl⟩
  · exact ⟨true, .inr rfl⟩

theorem output_commit (who : Player) :
    graph.outputLayout (commit who) = .binding who (.bool : simpleExpr.Ty) := by
  cases who <;> rfl

theorem output_reveal (who : Player) :
    graph.outputLayout (reveal who) = .publication (.bool : simpleExpr.Ty) := by
  cases who <;> rfl

theorem code_commit (who : Player) :
    cast (congrArg (EventCode graph.layout) (output_commit who)) (graph.nodes (commit who)) =
      .bind (L := simpleExpr) who .bool := by cases who <;> rfl

abbrev commitment (who : Player) : FieldRef graph.layout (.binding who .bool) :=
  ⟨.inr (commit who), output_commit who⟩

/-- The instruction behind a reveal: open the commitment. -/
abbrev instruction (who : Player) : EventCode graph.layout (.publication (.bool : simpleExpr.Ty)) :=
  .resolve (L := simpleExpr) (owner := who) (payload := .bool) (binding := commitment who)
    (checks := [])

theorem code_reveal (who : Player) :
    cast (congrArg (EventCode graph.layout) (output_reveal who)) (graph.nodes (reveal who)) =
      instruction who := by cases who <;> rfl

theorem commits_independent :
    setup.dataflowGraph.IndependentBindings ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  ⟨alice, bob, .bool, .bool, rfl, rfl, by decide⟩

theorem commit_predecessors (who : Player) : graph.order.predecessors (commit who) = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun prior member => ?_
  have earlier := graph.order.predecessor_lt member
  cases who
  · exact Nat.not_lt_zero _ earlier
  · have same : prior = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp earlier)
    subst same
    exact (Finset.mem_filter.mp member).2 commits_independent

/-- **Both commitments are ready until they are over.** -/
theorem commit_ready {config : graph.Config} {who : Player}
    (unfinished : commit who ∉ config.cut.completed) : config.cut.Ready (commit who) :=
  ⟨unfinished, by rw [commit_predecessors]; exact Finset.empty_subset _⟩

/-- The reveals wait for both commitments, and not for each other. -/
theorem mem_reveal_predecessors (who : Player) (prior : graph.EventId) :
    prior ∈ graph.order.predecessors (reveal who) ↔ ∃ other, prior = commit other := by
  classical
  constructor
  · intro member
    obtain ⟨other, rfl | rfl⟩ := event_cases prior
    · exact ⟨other, rfl⟩
    · exfalso
      have earlier := graph.order.predecessor_lt member
      cases who <;> cases other
      · exact Nat.lt_irrefl _ earlier
      · exact absurd earlier (by decide)
      · refine (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2 ⟨trivial, trivial, ?_, ?_⟩
        · decide
        · decide
      · exact Nat.lt_irrefl _ earlier
  · rintro ⟨other, rfl⟩
    refine relaxed (reveal who) (commit other) ?_ fun independent => ?_
    · cases who <;> cases other <;> decide
    · cases other <;> exact independent.1

theorem reveal_ready {config : graph.Config} {who : Player}
    (unfinished : reveal who ∉ config.cut.completed)
    (committed : ∀ other, commit other ∈ config.cut.completed) :
    config.cut.Ready (reveal who) :=
  ⟨unfinished, fun prior member => by
    obtain ⟨other, rfl⟩ := (mem_reveal_predecessors who prior).mp member
    exact committed other⟩

end Vegas.Examples.GuessingGame
