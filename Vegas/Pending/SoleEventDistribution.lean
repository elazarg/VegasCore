module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.CanonicalOutcomeHead
public import Vegas.Pending.FirstTurnClientSimulation
public import Vegas.Pending.UntouchedEvents

@[expose] public section

/-! # A solitary event's segment of the service run

While a solitary event is ready and untouched, the service runs until it
completes. When that event is not a publication, honest owner clients of a
ready-independent reference preserve the reference's outcome law over that
segment, against arbitrary other players: the owner's first callback draws the
reference's action, the fixed action has its own continuation, and a chance
event steps by itself.
-/

noncomputable section

namespace Vegas

open EventGraph EventGraphRuntime GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

omit [DecidableEq Player] in
/-- An event that is not a publication accepts every action. -/
theorem effectiveAction_of_not_publication (config : graph.Config)
    (event : graph.EventId)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (action : graph.Action event) :
    EffectiveAction config event action := by
  unfold EffectiveAction
  cases view : nodeView graph event with
  | resolve owner payload binding checks outputEq codeEq =>
      exact (notPublication (by rw [outputEq]; trivial)).elim
  | bind owner payload outputEq codeEq => trivial
  | sample payload law outputEq codeEq => trivial

/-- **A solitary segment preserves the outcome law.** From an initialized
execution where a solitary leading event that is not a publication is ready and
untouched, running until it completes preserves the outcome law of a
ready-independent reference followed by the event's owner, whatever the other
players do. -/
theorem soleSegment_outcomeDistribution
    {horizon turns : Nat} (scheduler : (app).Scheduler)
    (delay bound : graph.EventId → Nat)
    (contract : AsyncContract timeouts leaks (inputs.map State.initial) horizon
      scheduler
      delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (client : graph.BehavioralProfile) (independent : ReadyIndependent client)
    {Outcome : Type*} (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right)
    (players : Player → (app).Policy)
    (event : graph.EventId)
    (follows : ∀ owner, graph.actor? event = some owner →
      players owner = turnPolicy timeouts leaks bound turns
        firstTurnTiming client owner)
    (solitary : graph.Solitary event)
    (leading : graph.Leading event)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (execution : (app).Execution)
    (ready : execution.application.config.cut.Ready event)
    (supported : execution ∈ ((app).roundsFrom
      (inputs.map State.initial) scheduler players
        execution.environmentRecall.length).support)
    (untouched : Untouched event execution)
    (bounded : execution.environmentRecall.length ≤ horizon) :
    ((app).runUntilHorizon scheduler players
        (fun final => event ∈ final.application.config.cut.completed) horizon execution).bind
      (fun final => outcomeDistribution client read final.application.config) =
      outcomeDistribution client read execution.application.config := by
  classical
  have drained := outcomeDistribution_drain independent read keyed
  have least : ∀ other, other ∉ execution.application.config.cut.completed →
      event.val ≤ other.val := fun _ unfinished => leading _ ready unfinished
  cases owned : graph.actor? event with
  | none =>
      exact chance_runUntil_bind_continuation timeouts leaks
        (outcomeDistribution client read) drained
        scheduler players event solitary
        (fun config configReady action => step_bind_outcomeDistribution_ownerless client read
          config event
          configReady (fun _ unfinished => leading config.cut configReady unfinished) owned action)
        owned (horizon - execution.environmentRecall.length) execution ready
  | some owner =>
      obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon
        scheduler
        players execution.environmentRecall.length bounded execution supported
      have facts := legalFacts timeouts leaks inputs horizon scheduler _ trace
      have active : owner ∉ execution.application.config.defaulted :=
        execution.application.active_of_ready_owned facts.quiescent ready owned
      have mixture := firstTurn_mixture (horizon := horizon) scheduler bound client owner event
        players (follows owner owned) execution (fun _ other => solitary _ other ready)
        supported (untouched owner) bounded
      rw [actionDistribution_of_actor _ _ owned, dite_eq_right active] at mixture
      rw [mixture, PMF.bind_bind, outcomeDistribution_actor client read
        execution.application.config event
        ready least owner owned active]
      apply bind_congr_on_support _
      intro action _
      exact firstTurn_fixedAction_continuation scheduler delay bound client
        (outcomeDistribution client read) drained contract timely owner event owned solitary players
        (follows owner owned) action execution ready supported untouched bounded
        (effectiveAction_of_not_publication _ event notPublication action)

end Vegas
