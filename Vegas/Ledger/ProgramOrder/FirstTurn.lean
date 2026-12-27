module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Event.FirstTurnAction
public import Vegas.Ledger.Client.FirstTurnMixture
public import Vegas.Ledger.ProgramOrder.EventDistribution
public import Vegas.Ledger.Event.ChanceCompletion
public import Vegas.Ledger.Client.TurnActionDistribution

@[expose] public section

/-! # Probabilistic simulation at ledger event boundaries -/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- At a sequential event boundary the stopped configuration has the graph
step and automatic drain law whenever the ready event's owner follows the
reference first-turn policy. All other ledger policies may vary freely. -/
theorem firstTurn_event_config_distribution_of_owner_follows
    (deadlines : EventDeadlines graph.sequentialize)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph.sequentialize))
    {horizon turns : Nat} (builder : (reactiveApplication deadlines leaks).Builder)
    (delay bound : graph.sequentialize.EventId → Nat)
    (inputs : PMF graph.sequentialize.Inputs) (reference : graph.sequentialize.BehavioralProfile)
    (timely : TimelyBuilder deadlines leaks (inputs.map State.initial) horizon builder
      delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (realizable : RealizableProfile (graph := graph.sequentialize) inputs reference)
    (event : graph.sequentialize.EventId)
    (players : Player → (reactiveApplication deadlines leaks).Policy)
    (follows : ∀ owner, graph.sequentialize.actor? event = some owner →
      players owner = turnPolicy deadlines leaks bound turns
        firstTurnTiming reference owner)
    (execution : (reactiveApplication deadlines leaks).Execution)
    (boundary : PrefixBoundary (inputs.map State.initial) builder players event.val execution)
    (bounded : execution.environmentRecall.length ≤ horizon) :
    ((reactiveApplication deadlines leaks).runUntilHorizon builder players
      (fun final => event ∈ final.application.config.cut.completed) horizon execution).map
        (fun final => final.application.config) =
      (EventGraph.eventStep reference
        execution.application.config event (boundary.ordered.ready event.isLt)).map
          State.drainConfig := by
  classical
  let app := reactiveApplication deadlines leaks
  let stopped := app.runUntilHorizon builder players
    (fun final => event ∈ final.application.config.cut.completed) horizon execution
  have ready := boundary.ordered.ready event.isLt
  have progress (final : app.Execution) (reached : final ∈ stopped.support) :=
    runUntilHorizon_event_progress timely.completes event execution final boundary.supported
      bounded ready.1 reached
  cases owned : graph.sequentialize.actor? event with
  | none =>
      simp only [EventGraph.eventStep, EventGraph.actionDistribution_of_ownerless _ _ owned,
        PMF.pure_bind]
      exact chance_completed_config_distribution deadlines leaks
        (fun node => (graph.sequentialize_solitary node).ownerSolitary)
        builder players event owned (graph.sequentialize_solitary event) _
        execution ready (fun final reached => (progress final reached).2.2.1)
  | some owner =>
      obtain ⟨trace⟩ := app.raw_trace_roundsFrom (inputs.map State.initial) horizon builder
        players execution.environmentRecall.length bounded execution boundary.supported
      obtain ⟨initial, supported, valid⟩ := reactive_history_invariant deadlines leaks
        inputs horizon builder trace
      have mixture := firstTurn_mixture (horizon := horizon) builder bound reference owner event
        players (follows owner owned) execution (fun _ other =>
          graph.sequentialize_solitary event _ other ready)
        boundary.supported (boundary.untouched event le_rfl owner) bounded
      let drain := fun config : graph.sequentialize.Config => PMF.pure (State.drainConfig config)
      calc
        _ = stopped.map (fun final => State.drainConfig final.application.config) := by
          apply map_congr_on_support _
          intro final reached
          obtain ⟨seen, within, _⟩ := progress final reached
          obtain ⟨later⟩ := app.raw_trace_roundsFrom (inputs.map State.initial) horizon builder
            players final.environmentRecall.length within final seen
          exact (State.drainConfig_of_quiescent final.application
            (legalFacts deadlines leaks inputs horizon builder _ later).quiescent).symm
        _ = _ := by
          dsimp only [stopped]
          rw [mixture, EventGraph.eventStep, PMF.map_bind, PMF.map_bind]
          apply bind_congr_on_support _
          intro action member
          have fixed := firstTurn_fixedAction_continuation builder delay bound reference drain
            (fun state => congrArg PMF.pure (State.drainConfig_drain_eq state))
            timely meets owner event owned (graph.sequentialize_solitary event)
            players (follows owner owned) action execution ready boundary.supported
            (boundary.untouched event le_rfl) bounded
            (realizable initial supported _ valid.reachable event ready action member)
          rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
          exact fixed

/-- From each reached sequential event boundary, the next completed ledger configuration has
the law of the graph action and step followed by automatic completion. -/
theorem firstTurn_event_config_distribution
    (deadlines : EventDeadlines graph.sequentialize)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph.sequentialize))
    {horizon turns : Nat} (builder : (reactiveApplication deadlines leaks).Builder)
    (delay bound : graph.sequentialize.EventId → Nat)
    (inputs : PMF graph.sequentialize.Inputs) (reference : graph.sequentialize.BehavioralProfile)
    (timely : TimelyBuilder deadlines leaks (inputs.map State.initial) horizon builder
      delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (realizable : RealizableProfile (graph := graph.sequentialize) inputs reference)
    (event : graph.sequentialize.EventId)
    (execution : (reactiveApplication deadlines leaks).Execution)
    (boundary : PrefixBoundary (inputs.map State.initial) builder
      (turnPolicy deadlines leaks bound turns
        firstTurnTiming reference) event.val
        execution)
    (bounded : execution.environmentRecall.length ≤ horizon) :
    let players := turnPolicy deadlines leaks
      bound turns
      firstTurnTiming reference
    ((reactiveApplication deadlines leaks).runUntilHorizon builder players
      (fun final => event ∈ final.application.config.cut.completed) horizon execution).map
        (fun final => final.application.config) =
      (EventGraph.eventStep reference
        execution.application.config event (boundary.ordered.ready event.isLt)).map
          State.drainConfig := by
  exact firstTurn_event_config_distribution_of_owner_follows deadlines leaks builder delay bound
    inputs reference timely meets realizable event _ (fun _ _ => rfl) execution boundary bounded

/-- Sequential first-turn clients realize the full canonical graph configuration distribution. -/
theorem firstTurn_config_distribution
    (deadlines : EventDeadlines graph.sequentialize)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph.sequentialize))
    {horizon turns : Nat} (builder : (reactiveApplication deadlines leaks).Builder)
    (delay bound : graph.EventId → Nat) (inputs : PMF graph.sequentialize.Inputs)
    (reference : graph.sequentialize.BehavioralProfile)
    (timely : TimelyBuilder deadlines leaks (inputs.map State.initial) horizon builder
      delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (realizable : RealizableProfile (graph := graph.sequentialize) inputs reference) :
    ((reactiveApplication deadlines leaks).roundsFrom (inputs.map State.initial) builder
      (turnPolicy deadlines leaks bound turns firstTurnTiming reference) horizon).map
        (fun execution => execution.application.config) =
      ((graph.sequentialize.canonicalGame inputs).play reference).map Subtype.val :=
  config_distribution_of_event_steps inputs reference timely.completes
    (firstTurn_event_config_distribution deadlines leaks builder delay bound inputs reference
      timely meets realizable)

end Vegas.Ledger
