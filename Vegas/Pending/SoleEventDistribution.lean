module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.CanonicalOutcomeHead
public import Vegas.Pending.FirstCallback
public import Vegas.Pending.TurnSubmissionDiscipline
public import Vegas.Pending.CanonicalAcceptance
public import Vegas.Pending.FirstTurnClientSimulation
public import Interaction.ReactiveMixtureRounds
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

/-- Fixing one owner's first source choice preserves its full canonical
continuation against arbitrary other players, including automatic completion. -/
theorem turnPolicy_fixedAction_continuation
    {horizon turns : Nat} (scheduler : (app).Scheduler)
    (delay bound : graph.EventId → Nat)
    (client : graph.BehavioralProfile) {Result : Type*} (continuation : graph.Config → PMF Result)
    (drained : ∀ state : State graph, continuation state.drain.config = continuation state.config)
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner) (solitary : graph.Solitary event)
    (background : Player → (app).Policy)
    (follows : background owner = turnPolicy timeouts leaks
      bound turns firstTurnTiming client owner)
    (action : graph.Action event)
    (execution : (app).Execution)
    (ready : execution.application.config.cut.Ready event)
    (supported : execution ∈ ((app).roundsFrom
      (inputs.map State.initial) scheduler background
        execution.environmentRecall.length).support)
    (untouched : Untouched event execution)
    (bounded : execution.environmentRecall.length ≤ horizon)
    (effective : EffectiveAction execution.application.config event action) :
    let players := turnPolicy timeouts leaks bound turns
      firstTurnTiming client
    let member := fun past view =>
      if turnIndex timeouts leaks owner event past view = some 0 then
        fixedOpportunity timeouts leaks bound owner event action past view
      else players owner past view
    (((app).runUntilHorizon scheduler
        (Function.update background owner member)
        (fun final => event ∈ final.application.config.cut.completed) horizon execution).bind
      fun stopped =>
        continuation stopped.application.config) =
      (execution.application.config.step event ready action).bind
        fun after => continuation after := by
  exact firstTurn_fixedAction_continuation timeouts leaks scheduler delay bound
    client continuation drained contract timely owner event owned solitary background follows action
    execution ready supported untouched bounded effective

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
      let law := client owner event owned
        (graph.playerObserve owner execution.application.config) active
      have callback (current : (app).Execution)
          (same : current.application.config = execution.application.config) :
          referencePolicy timeouts leaks client owner
              (current.logs owner) (current.observe app owner) =
            law.map (fun action => canonicalServiceDecision timeouts leaks owner
              (current.logs owner) (current.observe app owner) event action) := by
        have currentReady : current.application.config.cut.Ready event := same.symm ▸ ready
        have turn := current.application.ownTurn?_of_ready solitary.ownerSolitary currentReady owned
        have currentActive : owner ∉ current.application.config.defaulted := same.symm ▸ active
        have kernel (left right : graph.Config) (sameConfig : left = right)
            (leftActive : owner ∉ left.defaulted) (rightActive : owner ∉ right.defaulted) :
            client owner event owned (graph.playerObserve owner left)
                leftActive =
              client owner event owned (graph.playerObserve owner right)
                rightActive := by
          subst sameConfig
          rfl
        rw [referencePolicy_at_turn client owner current event
          turn owned, dite_eq_right currentActive]
        exact congrArg (PMF.map _) (kernel _ _ same currentActive active)
      have mixture := firstTurn_mixture timeouts leaks scheduler bound client owner event owned
        players (follows owner owned) execution (fun _ other => solitary _ other ready)
        supported (untouched owner) bounded law (fun current same _ => callback current same)
      rw [mixture, PMF.bind_bind, outcomeDistribution_actor client read
        execution.application.config event
        ready least owner owned active]
      apply bind_congr_on_support _
      intro action _
      exact turnPolicy_fixedAction_continuation scheduler delay bound client
        (outcomeDistribution client read) drained contract timely owner event owned solitary players
        (follows owner owned) action execution ready supported untouched bounded
        (effectiveAction_of_not_publication _ event notPublication action)

end Vegas
