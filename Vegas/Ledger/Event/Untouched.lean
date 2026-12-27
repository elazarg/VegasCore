module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Client.Turn
public import Vegas.EventGraph.Prefix.Policy
public import Vegas.Ledger.Contract.AutomaticCompletion
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Ledger.Response.ActivationRecall
public import Vegas.Ledger.Event.Boundary
public import Vegas.Ledger.Execution.GraphSteps
public import Vegas.Ledger.Builder.Timely
public import Vegas.Ledger.Outcome.Publication
public import Vegas.Ledger.Execution.StateInvariant
public import Vegas.EventGraph.Canonical.Step
public import Vegas.EventGraph.Canonical.Blocks
public import Interaction.Trace.RoundReachability
public import Interaction.Trace.RawRoundTrace
public import Interaction.Trace.Stopping
public import Interaction.Recall.Invariant

@[expose] public section

/-! # Events that no recorded response has seen

An event is untouched when no recorded response of any player saw it ready. Runs that stop
when a block of events completes leave every later event untouched. A client whose decisions
change only at untouched events reaches the same executions.
-/

noncomputable section

namespace Vegas

open Interaction Ledger EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- No recorded response has seen `event` ready. -/
def Untouched (event : graph.EventId)
    (execution : (app).Execution) : Prop :=
  ∀ who, ∀ entry ∈ execution.logs who,
    ¬ entry.beforeView.application.publicView.EventReady event

/-- Every event a recorded response saw ready satisfies `allowed`. -/
def SeenOnly (allowed : graph.EventId → Prop)
    (execution : (app).Execution) : Prop :=
  ∀ who, ∀ entry ∈ execution.logs who, ∀ event,
    entry.beforeView.application.publicView.EventReady event → allowed event

/-- An event outside the allowed ones is untouched. -/
theorem SeenOnly.untouched {allowed : graph.EventId → Prop}
    {execution : (app).Execution}
    (seen : SeenOnly allowed execution) {event : graph.EventId}
    (disallowed : ¬ allowed event) : Untouched event execution :=
  fun who entry member readyView => disallowed (seen who entry member event readyView)

/-- A round keeps the bound when every event ready before it is allowed. -/
theorem round_seenOnly {allowed : graph.EventId → Prop}
    {builder : (app).Builder}
    {players : Player → (app).Policy}
    {execution next : (app).Execution}
    (seen : SeenOnly allowed execution)
    (readyAllowed : ∀ event, execution.application.config.cut.Ready event → allowed event)
    (reached : next ∈ ((app).round builder players execution).support) :
    SeenOnly allowed next := by
  obtain ⟨command, _, middle, moved, cases⟩ := round_cases (deadlines := deadlines) leaks reached
  have recallEq := (app).environmentStep_recall execution middle command moved
  intro who entry member event readyView
  rcases cases with ⟨_, rfl⟩ | ⟨actor, active, response, _, rfl⟩
  · rw [recallEq] at member
    exact seen who entry member event readyView
  · rcases (app).respond_entry_origin middle actor who response entry member with
      prior | ⟨_, fresh⟩
    · rw [recallEq] at prior
      exact seen who entry prior event readyView
    · have commandEq : command = .activate actor := by
        cases command <;> simp_all [ReactiveApplication.Command.actor?]
      subst command
      have sameApp := activation_application (deadlines := deadlines) leaks execution middle actor
          moved
      rw [fresh] at readyView
      change middle.application.publicView.EventReady event at readyView
      have readyNow := (State.publicView_eventReady _ event).mp readyView
      rw [sameApp] at readyNow
      exact readyAllowed event readyNow

/-- A stopped run keeps the bound when, along an invariant kept by every round
taken, every event ready before a round is allowed. -/
theorem runUntil_seenOnly {allowed : graph.EventId → Prop}
    (builder : (app).Builder)
    (players : Player → (app).Policy)
    (stop : (app).Execution → Prop) [DecidablePred stop]
    (invariant : (app).Execution → Prop)
    (preserved : ∀ execution, invariant execution → ¬ stop execution →
      ∀ next ∈ ((app).round builder players execution).support, invariant next)
    (readyAllowed : ∀ execution, invariant execution → ¬ stop execution →
      ∀ event, execution.application.config.cut.Ready event → allowed event)
    (count : Nat) (execution : (app).Execution)
    (valid : invariant execution) (seen : SeenOnly allowed execution)
    (final : (app).Execution)
    (reached : final ∈ ((app).runUntil builder players stop count execution).support) :
    SeenOnly allowed final := by
  obtain ⟨_, _, finalSeen⟩ := (app).runUntil_support_holds
    builder players stop (fun _ current => invariant current ∧ SeenOnly allowed current)
    (fun _ current holds running next moved =>
      ⟨preserved current holds.1 running next moved,
        round_seenOnly holds.2 (readyAllowed current holds.1 running) moved⟩)
    count execution ⟨valid, seen⟩ final reached
  exact finalSeen

/-- Stopping no later than block completion leaves every later event unseen,
including under arbitrary ledger clients and automatic completion tails. -/
theorem blockRun_untouched
    {start finish : Nat}
    (shaped : BlockShaped (graph := graph) start finish)
    (builder : (app).Builder)
    (players : Player → (app).Policy)
    (stop : (app).Execution → Prop) [DecidablePred stop]
    (completed : ∀ current, BlockDone finish current.application.config → stop current)
    (count : Nat) (origin final : (app).Execution)
    (inside : origin.application.config.cut.Within start finish)
    (untouched : ∀ event : graph.EventId, finish ≤ event.val → Untouched event origin)
    (reached : final ∈ ((app).runUntil builder players stop count origin).support) :
    ∀ event : graph.EventId, finish ≤ event.val →
      Untouched event final := by
  let holds := fun current : (app).Execution =>
    ¬ stop current → current.application.config.cut.Within start finish
  have initial : holds origin := fun _ => inside
  have preserved : ∀ current, holds current → ¬ stop current →
      ∀ next ∈ ((app).round builder players current).support, holds next := by
    intro current valid running next moved unfinished
    exact (valid running).path shaped
      (reactive_round_graph_steps deadlines leaks builder players
        current next moved) (fun done => unfinished (completed next done))
  have allowed : ∀ current, holds current → ¬ stop current →
      ∀ event, current.application.config.cut.Ready event → event.val < finish := by
    intro current valid running event ready
    exact (shaped _ (valid running) (fun done => running (completed current done)) event ready).2
  have seen : SeenOnly (fun event => event.val < finish) origin := by
    intro who entry present event ready
    by_contra later
    exact untouched event (by omega) who entry present ready
  have finalSeen := runUntil_seenOnly builder players stop holds preserved allowed count origin
    initial seen final reached
  intro event later
  exact finalSeen.untouched (Nat.not_lt.mpr later)

/-- Changing unseen graph decisions preserves initialized ledger support. -/
theorem roundsFrom_support_of_untouched
    (builder : (app).Builder)
    (bound : graph.EventId → Nat) (turns : Nat)
    (left right : graph.BehavioralProfile)
    (changed : graph.EventId → Prop)
    (same : ∀ who event actor observation active, ¬ changed event →
      left who event actor observation active = right who event actor observation active)
    (deviator : Player) (deviation : (app).Policy)
    (count : Nat) (after : (app).Execution)
    (unseen : ∀ event, changed event → Untouched event after)
    (reached : after ∈ ((app).roundsFrom
      (inputs.map State.initial) builder
      (Function.update (turnPolicy deadlines leaks bound turns
        firstTurnTiming (graph.prefixProfile left))
          deviator deviation) count).support) :
    after ∈ ((app).roundsFrom
      (inputs.map State.initial) builder
      (Function.update (turnPolicy deadlines leaks bound turns
        firstTurnTiming (graph.prefixProfile right))
          deviator deviation) count).support := by
  classical
  apply ReactiveApplication.roundsFrom_support_of_recorded_policy_eq
    (app) (inputs.map State.initial)
      builder _ _
      count after reached
  intro who entry member past
  by_cases own : who = deviator
  · subst who
    simp only [Function.update_self]
  · simp only [Function.update_of_ne own]
    apply turnPolicy_eq_of_kernel_at_turn bound turns
    intro event turn actor observation active
    simp only [prefixProfile, prefixPolicy]
    apply same
    intro modified
    exact unseen event modified who entry member
      (entry.beforeView.application.publicView.ownTurn?_spec who event turn).1

end Vegas
