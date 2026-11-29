module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerCompiler
public import VegasExperiments.TickLedgerInvariant
public import Vegas.Pending.ReactiveServiceProgress

@[expose] public section

/-! # Source execution provenance for the typed tick ledger -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime
  GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L}

theorem graph_reachable_of_steps {inputs : graph.Inputs} {before after : graph.Config}
    (start : before.Reachable inputs) (moves : Relation.ReflTransGen EventGraph.Config.Step
      before after) : after.Reachable inputs := by
  induction moves with
  | refl => exact start
  | tail _ edge induction =>
      obtain ⟨event, ready, action, supported⟩ := edge
      exact .step induction event ready action _ supported

variable (timeouts : EventTimeouts graph)

theorem serviceEvent_graph_steps (event : graph.EventId)
    (before after : EventGraphRuntime.State graph)
    (supported : after ∈ (serviceEvent timeouts event before).support) :
    Relation.ReflTransGen EventGraph.Config.Step before.config after.config :=
  (reactiveApplication_graphSteps timeouts (fun _ _ => PMF.pure ∅)).environment
    before _ after supported

theorem advance_graph_steps (slot : Nat) (before after : EventGraphRuntime.State graph)
    (supported : after ∈ (advance timeouts slot before).support) :
    Relation.ReflTransGen EventGraph.Config.Step before.config after.config := by
  unfold advance at supported
  have propagate (events : List graph.EventId) (start : PMF (EventGraphRuntime.State graph))
      (paths : ∀ first ∈ start.support,
        Relation.ReflTransGen EventGraph.Config.Step before.config first.config)
      (supported : after ∈ (events.foldl
        (fun law event => law.bind (serviceEvent timeouts event)) start).support) :
      Relation.ReflTransGen EventGraph.Config.Step before.config after.config := by
    induction events generalizing start with
    | nil => exact paths after supported
    | cons event rest induction =>
        apply induction _ _ supported
        intro next reached
        obtain ⟨prior, member, stepped⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
        exact (paths prior member).trans
          (serviceEvent_graph_steps timeouts event prior next stepped)
  apply propagate _ _ _ supported
  intro first selected
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp selected
  exact .refl

private theorem serviceEvent_clock (event : graph.EventId)
    (before after : EventGraphRuntime.State graph)
    (supported : after ∈ (serviceEvent timeouts event before).support) :
    after.clock = before.clock := by
  unfold serviceEvent at supported
  split at supported <;>
    (have kept := reactiveApplication_environment_clock timeouts _ before after _ supported
     exact kept.trans (Nat.add_zero _))

theorem advance_clock (slot : Nat) (before after : EventGraphRuntime.State graph)
    (supported : after ∈ (advance timeouts slot before).support) : after.clock = slot := by
  have propagate (events : List graph.EventId) (law : PMF (EventGraphRuntime.State graph))
      (holds : ∀ state ∈ law.support, state.clock = slot)
      (arrived : after ∈ (events.foldl
        (fun law event => law.bind (serviceEvent timeouts event)) law).support) :
      after.clock = slot := by
    induction events generalizing law with
    | nil => exact holds _ arrived
    | cons event remaining induction =>
        refine induction _ (fun next reached => ?_) arrived
        obtain ⟨prior, member, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
        exact (serviceEvent_clock timeouts event prior next moved).trans (holds prior member)
  apply propagate _ _ _ supported
  intro first selected
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp selected
  rfl

variable {Watcher : Type}

/-- An application trace retains a graph execution starting at one of the
original typed inputs, even when the ledger fails, reorders or drops calls. -/
theorem graphReachability (initial : PMF (EventGraphRuntime.State graph))
    (seeds : Set graph.Inputs)
    (compatible : ∀ app ∈ initial.support, ∃ inputs ∈ seeds, app.config.Reachable inputs) :
    (contract (Watcher := Watcher) initial timeouts).Invariant
      (fun state => ∃ inputs ∈ seeds, state.config.Reachable inputs) where
  initial := compatible
  encode := by
    intro state author known input reached
    cases author with
    | inr watch => exact reached
    | inl player =>
        obtain ⟨inputs, initial, reachable⟩ := reached
        exact ⟨inputs, initial, graph_reachable_of_steps reachable
          ((reactiveApplication_graphSteps timeouts (fun _ _ => PMF.pure ∅)).submit
            state player input)⟩
  accept := by
    intro slot state envelope next reached accepted
    obtain ⟨inputs, initial, reachable⟩ := reached
    obtain ⟨message, _, valid⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨inputs, initial, graph_reachable_of_steps reachable
      ((reactiveApplication_graphSteps timeouts (fun _ _ => PMF.pure ∅)).handle
          state message next valid)⟩
  advance := by
    intro slot before after reached moved
    obtain ⟨inputs, initial, reachable⟩ := reached
    exact ⟨inputs, initial, graph_reachable_of_steps reachable
      (advance_graph_steps timeouts slot before after moved)⟩

variable {Builder : Type} [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

/-- Every reachable compiled application configuration has a source input
from the actual setup prior and a finite typed graph execution from it. -/
theorem typed_execution_sound (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
    (history : History setup timeouts service)
    (world : TickLedger.State Player Builder Watcher (WireBody setup.informationGraph)
      (EventGraphRuntime.State setup.informationGraph))
    (reached : history.state = some world) :
    ∃ initial ∈ setup.initialDistribution.support,
      EventGraph.Config.Reachable (graph := setup.informationGraph)
        (setup.eventInputs initial) world.app.config := by
  let seeds : Set setup.informationGraph.Inputs :=
    (fun initial => setup.eventInputs initial) '' setup.initialDistribution.support
  have starting : ∀ app ∈ (compiledContract (Watcher := Watcher) setup timeouts).initial.support,
      ∃ inputs ∈ seeds, app.config.Reachable inputs := by
    intro app supported
    obtain ⟨initial, drawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
    exact ⟨setup.eventInputs initial, ⟨initial, drawn, rfl⟩, .initial⟩
  obtain ⟨_, ⟨initial, drawn, rfl⟩, path⟩ :=
    (graphReachability (Watcher := Watcher) timeouts _ seeds starting).trace
      service history.trace world reached
  exact ⟨initial, drawn, path⟩

/-- The application enforces deadlines on the canonical tick clock even
after a slot with no published block. -/
theorem typed_clock_eq (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
    (history : History setup timeouts service) :
    ∀ world, history.state = some world → world.app.clock = world.clock := by
  rcases history with ⟨state, trace⟩
  induction trace with
  | start => intro _ impossible; cases impossible
  | @extend before after prior joint legal reached _ =>
      intro world same
      change after = some world at same
      subst after
      cases before with
      | none =>
          obtain ⟨app, drawn, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp drawn
          rfl
      | some before =>
          obtain ⟨next, arrived, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          obtain ⟨closed, _, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp arrived
          obtain ⟨after, advanced, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
          exact advance_clock timeouts _ closed.app after advanced

end VegasExperiments.TickLedgerCompiler
