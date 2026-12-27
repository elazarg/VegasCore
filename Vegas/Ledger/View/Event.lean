module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Relaxation.SolitaryEvent
public import Vegas.Ledger.Client.FixedAction
public import Vegas.Ledger.Event.Boundary
public import Vegas.Ledger.View.Run
public import Vegas.Ledger.Client.TurnSubmission
public import Vegas.Ledger.Contract.Drain
public import Vegas.Ledger.Event.CompletionStopping
public import Vegas.EventGraph.Information.CompletionObservation
public import GameTheory.Math.Probability.ConditionalObservation

@[expose] public section

/-! # The traffic until one event is complete

This is the case of `Vegas.runUntilHorizon_traffic_congr` in which nothing but one event is ready.
What a player sees until the event is complete depends only on what it has seen before and, if the
event belongs to another player, on what the action of that player shows.
-/

noncomputable section

namespace Vegas.Ledger

/-! ## Traffic factors across graph checkpoints

At an automatic rank the ledger execution may already be ahead of the graph
checkpoint. Its traffic can be carried unchanged across the graph completion
while retaining the observation-local factorization.
-/

open GameTheory.Math.Probability EventGraph Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- A solitary automatic checkpoint changes the graph rank while keeping
the full ledger execution. Its advanced graph configuration drains to the
same ledger configuration, even if the ledger consumed several events. -/
theorem automatic_checkpoint_ledger_stutter
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (builder : (reactiveApplication deadlines leaks).Builder)
    (players : Player → (reactiveApplication deadlines leaks).Policy)
    (horizon : Nat) (execution : (reactiveApplication deadlines leaks).Execution)
    (config : graph.Config) (aligned : execution.application.config = State.drainConfig config)
    (event : graph.EventId) (eligible : (State.ofConfig config).AutomaticReady event)
    (unique : ∀ other, config.cut.Ready other → other = event) :
    let next := ((State.ofConfig config).completeAutomatic event eligible).config
    (reactiveApplication deadlines leaks).runUntilHorizon builder players
      (fun final => event ∈ final.application.config.cut.completed) horizon execution =
      PMF.pure execution ∧
    execution.application.config = State.drainConfig next := by
  obtain ⟨owner, owned, inactive⟩ := eligible.owned
  have completed : event ∈ execution.application.config.cut.completed := by
    rw [aligned]
    exact State.drainConfig_completed_of_disqualified config event eligible.1 unique owner owned
      inactive
  refine ⟨?_, ?_⟩
  · exact (reactiveApplication deadlines leaks).runUntil_of_stop builder players _ _ execution
      completed
  · rw [aligned, ← State.drain_config_eq ((State.ofConfig config).completeAutomatic event eligible)]
    change (State.ofConfig config).drain.config =
      ((State.ofConfig config).completeAutomatic event eligible).drain.config
    rw [State.drain_eq_completeAutomatic_of_unique _ event eligible unique]

end Vegas.Ledger

namespace Vegas

open EventGraph Ledger Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- A player whose action shows nothing sends nothing at its turn for the event. -/
private theorem turnPolicy_of_shown_none (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile) {owner : Player} {event : graph.EventId}
    {action : graph.Action event} (current : (app).Execution)
    (turn : current.application.publicView.ownTurn? owner = some event)
    (chosen : actionDistribution reference current.application.config event = PMF.pure action)
    (shown : shownAction current.application.config.store event action = none) :
    turnPolicy deadlines leaks bound turns firstTurnTiming reference owner (current.logs owner)
        (current.observe (app) owner) = PMF.pure ⟨none⟩ := by
  have owned := (current.application.publicView.ownTurn?_spec owner event turn).2
  by_cases first : turnIndex deadlines leaks owner event (current.logs owner)
      (current.observe (app) owner) = some 0
  · have silent := referencePolicy_actionDistribution deadlines leaks reference owner current event
      turn owned
    rw [chosen, PMF.pure_map, canonicalResponse_of_shown_none current owner event owned
      action shown] at silent
    rw [turnPolicy_first owned first]
    unfold referenceTurn
    simp only [silent, PMF.pure_bind, ReactiveApplication.silentPolicy_apply, ite_self]
  · exact turnPolicy_later owned turn first

/-- One round adds no submission for the event if the action of its owner shows nothing. -/
private theorem eventRecorded_round_of_shown_none {builder : (app).Builder}
    {players : Player → (app).Policy} {bound : graph.EventId → Nat} {turns : Nat}
    {reference : graph.BehavioralProfile} {owner : Player}
    (follows : players owner = turnPolicy deadlines leaks bound turns firstTurnTiming reference
      owner) {event : graph.EventId} {action : graph.Action event}
    {before after : (app).Execution}
    (chosen : actionDistribution reference before.application.config event = PMF.pure action)
    (shown : shownAction before.application.config.store event action = none)
    (unsent : eventRecorded deadlines leaks (before.logs owner) event = false)
    (reached : after ∈ ((app).round builder players before).support) :
    eventRecorded deadlines leaks (after.logs owner) event = false := by
  obtain ⟨command, _, middle, moved, cases⟩ := round_cases deadlines leaks reached
  have recalled := (app).environmentStep_recall before middle command moved
  have kept : eventRecorded deadlines leaks (middle.logs owner) event = false := by
    rw [recalled]
    exact unsent
  rcases cases with ⟨_, rfl⟩ | ⟨actor, active, response, responded, rfl⟩
  · exact kept
  by_cases same : actor = owner
  · subst actor
    have commandEq : command = .activate owner := by
      cases command <;> simp_all [ReactiveApplication.Command.actor?]
    subst command
    have application := activation_application deadlines leaks before middle owner moved
    rw [follows] at responded
    have quiet : submittedEvent? deadlines leaks response ≠ some event := by
      intro named
      have turn := (turnPolicy_submission deadlines leaks bound turns firstTurnTiming
        reference owner
        _ _ response responded event named).1
      rw [turnPolicy_of_shown_none bound turns reference middle turn
        (by rw [application]; exact chosen) (by rw [application]; exact shown),
        PMF.mem_support_pure_iff] at responded
      subst response
      cases named
    rw [respond_recall deadlines leaks middle owner owner response, ite_eq_left rfl]
    simp only [eventRecorded, List.any_append, List.any_cons, List.any_nil, quiet, decide_false,
      Bool.or_false]
    exact kept
  · rw [(app).respond_recall_other middle actor owner (fun equal => same equal.symm) response]
    exact kept

/-- **What a player sees of one event.** Two executions look the same to `who`, and only `event`
is ready. If it belongs to another player, then the action of that player is determined on each
side, and the two actions show the same. Then `who` sees the same until the event is complete. -/
theorem event_traffic_congr (serial : graph.ActorSerial) {horizon : Nat}
    (builder : (app).Builder) (bound : graph.EventId → Nat) (turns : Nat)
    (leftReference rightReference : graph.BehavioralProfile) (who : Player)
    (deviation : (app).Policy) (event : graph.EventId) (solitary : graph.Solitary event)
    {left right : (app).Execution}
    (leftHistory : HonestHistory inputs horizon builder bound (· ≠ who) left)
    (rightHistory : HonestHistory inputs horizon builder bound (· ≠ who) right)
    (ready : event ∉ left.application.config.cut.completed →
      left.application.config.cut.Ready event)
    (determined : ∀ owner, graph.actor? event = some owner → owner ≠ who →
      eventRecorded deadlines leaks (left.logs owner) event = false ∧
      ∃ leftAction rightAction,
        actionDistribution leftReference left.application.config event = PMF.pure leftAction ∧
        actionDistribution rightReference right.application.config event = PMF.pure rightAction ∧
        shownAction left.application.config.store event leftAction =
          shownAction right.application.config.store event rightAction)
    (same : bindingTraffic deadlines leaks who left = bindingTraffic deadlines leaks who right) :
    let players := fun reference => Function.update
      (turnPolicy deadlines leaks bound turns firstTurnTiming reference) who deviation
    let complete := fun current : (app).Execution =>
      event ∈ current.application.config.cut.completed
    ((app).runUntilHorizon builder (players leftReference) complete horizon left).map
        (bindingTraffic deadlines leaks who) =
      ((app).runUntilHorizon builder (players rightReference) complete horizon right).map
        (bindingTraffic deadlines leaks who) := by
  intro players complete
  have cuts {first second : (app).Execution}
      (equal : bindingTraffic deadlines leaks who first = bindingTraffic deadlines leaks who second)
      : first.application.config.cut = second.application.config.cut :=
    cut_eq_of_publicView_eq (congrArg (fun value => value.2.2.2.2.2) equal)
  have rightReady : event ∉ right.application.config.cut.completed →
      right.application.config.cut.Ready event := by
    rw [← cuts same]
    exact ready
  let holds := fun (reference : graph.BehavioralProfile) (start current : (app).Execution) =>
    (¬ complete current → current.application.config = start.application.config) ∧
      ∀ owner, graph.actor? event = some owner → owner ≠ who → ∀ action,
        actionDistribution reference start.application.config event = PMF.pure action →
        shownAction start.application.config.store event action = none →
        eventRecorded deadlines leaks (current.logs owner) event = false
  have keeps (reference : graph.BehavioralProfile) (start : (app).Execution)
      (available : ¬ complete start → start.application.config.cut.Ready event)
      (current : (app).Execution) (valid : holds reference start current)
      (running : ¬ complete current) (next : (app).Execution)
      (reached : next ∈ ((app).round builder (players reference) current).support) :
      holds reference start next := by
    have config := valid.1 running
    have atStart : start.application.config.cut.Ready event :=
      available fun done => running (by
        change event ∈ current.application.config.cut.completed
        rwa [config])
    refine ⟨fun pending => (reactive_round_config_eq_of_pending deadlines leaks builder _ event
        current next (fun other otherReady => solitary _ (config ▸ otherReady) atStart) pending
        reached).trans config, ?_⟩
    intro owner owned other action chosen shown
    exact eventRecorded_round_of_shown_none (Function.update_of_ne other _ _)
      (by rw [config]; exact chosen) (by rw [config]; exact shown)
      (valid.2 owner owned other action chosen shown) reached
  refine runUntilHorizon_traffic_congr serial builder bound turns leftReference rightReference who
    deviation complete (fun first second equal => by
      change event ∈ first.application.config.cut.completed ↔
        event ∈ second.application.config.cut.completed
      rw [cuts equal])
    (holds leftReference left) (holds rightReference right)
    (fun current _ _ => keeps leftReference left ready current)
    (fun current _ _ => keeps rightReference right rightReady current)
    (fun first second firstHistory secondHistory firstValid secondValid equal running => ?_)
    leftHistory rightHistory
    ⟨fun _ => rfl, fun owner owned other _ _ _ => (determined owner owned other).1⟩
    ⟨fun _ => rfl, fun owner owned other _ _ _ => ?_⟩ same
  · have firstConfig := firstValid.1 running
    have secondConfig := secondValid.1 (by
      change event ∉ second.application.config.cut.completed
      rwa [← cuts equal])
    have atStart : left.application.config.cut.Ready event := ready fun done => running (by
      change event ∈ first.application.config.cut.completed
      rwa [firstConfig])
    constructor
    · intro node owner owned other nodeReady
      obtain rfl := solitary _ (firstConfig ▸ nodeReady) atStart
      obtain ⟨_, leftAction, rightAction, leftChosen, rightChosen, shown⟩ :=
        determined owner owned other
      rw [firstConfig, secondConfig, leftChosen, rightChosen, PMF.pure_map, PMF.pure_map, shown]
    · intro node owner owned other nodeReady recorded action
      obtain rfl := solitary _ (firstConfig ▸ nodeReady) atStart
      obtain ⟨_, leftAction, rightAction, leftChosen, _, shown⟩ := determined owner owned other
      rw [firstConfig, secondConfig]
      refine shownAction_congr_of_shown shown (fun none => ?_) action
      rw [firstValid.2 owner owned other leftAction leftChosen none] at recorded
      cases recorded
  · obtain ⟨leftTrace⟩ := leftHistory.trace
    obtain ⟨rightTrace⟩ := rightHistory.trace
    rw [← eventRecorded_congr_of_traffic leftTrace rightTrace same owner event]
    exact (determined owner owned other).1

end Vegas
