module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.HandledPacket
public import Vegas.Pending.ReactiveSubmissionRecall
public import Interaction.ReactiveEnvironmentStep
public import Interaction.ReactiveMixtureRounds
public import Interaction.ReactiveRawRoundTrace
public import Interaction.ReactiveResponseAccounting
public import Interaction.ReactiveRoundCongruence
public import Interaction.ReactiveStopping

@[expose] public section

/-! # The traffic of a run

One player may use any client, and the others play a profile of the graph. This module compares
two runs in which the others may play different profiles from different states.
`Vegas.runUntilHorizon_traffic_congr` says when the one player sees the same in both, with the
same probabilities: whenever another player acts or has opened a value, the two sides show the
same.

The theorem does not mention commitments, reveals or the order of the events. Those matter only
for showing that its hypothesis holds.
-/

noncomputable section

namespace Vegas

open EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

section Counters

private theorem eventRecorded_eq_network
    (initial : PMF (app).State) (horizon : Nat)
    (scheduler : (app).Scheduler)
    {control : (app).Control}
    (trace : ((app).protocol initial horizon scheduler).Trace
      (some control)) (owner : Player) (event : graph.EventId) :
    eventRecorded timeouts leaks (control.execution.logs owner) event =
      (control.execution.network.inputs.filter (fun message => message.sender = owner)).any
        (fun message => decide (message.payload.call.event? graph = some event)) := by
  classical
  have recalled := (app).history_inputRecall initial horizon scheduler trace
  change control.execution.InputRecall app at recalled
  rw [recalled owner]
  apply Bool.eq_iff_iff.mpr
  simp only [eventRecorded, List.any_eq_true, decide_eq_true_eq, ReactiveApplication.outputs,
    List.mem_filterMap]
  constructor
  · rintro ⟨entry, member, submitted⟩
    have emitted := (submittedEvent_eq_recalled_emission timeouts leaks initial horizon scheduler
      trace owner entry member).symm.trans submitted
    obtain ⟨message, present, named⟩ := Option.bind_eq_some_iff.mp emitted
    exact ⟨message, ⟨entry, member, present⟩, named⟩
  · rintro ⟨message, ⟨entry, member, present⟩, named⟩
    refine ⟨entry, member, ?_⟩
    rw [submittedEvent_eq_recalled_emission timeouts leaks initial horizon scheduler trace
      owner entry member, present, Option.bind_some]
    exact named

/-- Between rounds, the traffic of one player determines how often an event was the turn of any
other player. -/
theorem turnIndex_congr_of_traffic
    {horizon leftRemaining rightRemaining : Nat} {scheduler : (app).Scheduler} {who : Player}
    {left right : (app).Execution}
    (leftTrace : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
      (some ⟨leftRemaining, none, left⟩))
    (rightTrace : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
      (some ⟨rightRemaining, none, right⟩))
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (owner : Player) (event : graph.EventId) :
    turnIndex timeouts leaks owner event (left.logs owner) (left.observe (app) owner) =
      turnIndex timeouts leaks owner event (right.logs owner) (right.observe (app) owner) := by
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have publics : left.application.publicView = right.application.publicView :=
    congrArg (fun value => value.2.2.2.2.2) same
  let query : (app).PublicObservation → Bool := fun view =>
    decide (PublicView.ownTurn? (graph := graph) view owner = some event)
  have leftTurns := (app).public_response_count_eq_activations
    (fun view : PlayerView graph => view.publicView) (by intro state who; rfl) query owner
    (inputs.map State.initial) horizon scheduler leftTrace rfl
  have rightTurns := (app).public_response_count_eq_activations
    (fun view : PlayerView graph => view.publicView) (by intro state who; rfl) query owner
    (inputs.map State.initial) horizon scheduler rightTrace rfl
  have counts : (left.logs owner).countP (fun entry =>
        decide (entry.beforeView.application.publicView.ownTurn? owner = some event)) =
      (right.logs owner).countP (fun entry =>
        decide (entry.beforeView.application.publicView.ownTurn? owner = some event)) := by
    refine leftTurns.trans (Eq.trans ?_ rightTurns.symm)
    change List.countP _ left.environmentRecall = List.countP _ right.environmentRecall
    rw [environments]
  unfold turnIndex
  change (if left.application.publicView.ownTurn? owner = some event then _ else _) =
    if right.application.publicView.ownTurn? owner = some event then _ else _
  rw [publics, counts]

/-- The traffic of one player determines for which events any other player has submitted. -/
theorem eventRecorded_congr_of_traffic
    {horizon leftRemaining rightRemaining : Nat} {scheduler : (app).Scheduler} {who : Player}
    {left right : (app).Execution}
    (leftTrace : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
      (some ⟨leftRemaining, none, left⟩))
    (rightTrace : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
      (some ⟨rightRemaining, none, right⟩))
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (owner : Player) (event : graph.EventId) :
    eventRecorded timeouts leaks (left.logs owner) event =
      eventRecorded timeouts leaks (right.logs owner) event := by
  have networks : left.network = right.network := congrArg Prod.fst same
  rw [eventRecorded_eq_network (inputs.map State.initial) horizon scheduler leftTrace owner event,
    eventRecorded_eq_network (inputs.map State.initial) horizon scheduler rightTrace owner event,
    networks]

end Counters

/-- An execution between two rounds in which every player but `who` has so far submitted only at
its turns and used its commitment slots in order. -/
structure HonestHistory (inputs : PMF graph.Inputs) (horizon : Nat) (scheduler : (app).Scheduler)
    (who : Player) (execution : (app).Execution) : Prop where
  trace : Nonempty (((app).protocol (inputs.map State.initial) horizon scheduler).Trace
    (some ⟨horizon - execution.environmentRecall.length, none, execution⟩))
  bounded : execution.environmentRecall.length ≤ horizon
  honest : ∀ owner, owner ≠ who → OwnSubmissionsAtTurn timeouts leaks execution owner ∧
    CanonicalSlotsUsed timeouts leaks execution owner

/-- Playing any profile of the graph from the start gives such an execution. -/
theorem HonestHistory.of_roundsFrom (serial : graph.ActorSerial) {horizon : Nat}
    {scheduler : (app).Scheduler} {players : Player → (app).Policy} {who : Player}
    {bound : graph.EventId → Nat} {turns : Nat} {reference : graph.BehavioralProfile}
    (follows : ∀ owner, owner ≠ who →
      players owner = turnPolicy timeouts leaks bound turns firstTurnTiming reference owner)
    {execution : (app).Execution}
    (supported : execution ∈ ((app).roundsFrom (inputs.map State.initial) scheduler players
      execution.environmentRecall.length).support)
    (bounded : execution.environmentRecall.length ≤ horizon) :
    HonestHistory inputs horizon scheduler who execution where
  trace := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon scheduler players
    execution.environmentRecall.length bounded execution supported
  bounded := bounded
  honest owner other := canonicalSlots_roundsFrom timeouts leaks inputs serial scheduler players
    owner firstTurnTiming reference (follows owner other) _ execution supported

/-- One more round of any profile keeps the history honest. -/
theorem HonestHistory.round (serial : graph.ActorSerial) {horizon : Nat}
    {scheduler : (app).Scheduler} {who : Player} {execution next : (app).Execution}
    (history : HonestHistory inputs horizon scheduler who execution)
    (within : execution.environmentRecall.length < horizon)
    (bound : graph.EventId → Nat) (turns : Nat) (reference : graph.BehavioralProfile)
    (deviation : (app).Policy)
    (reached : next ∈ ((app).round scheduler (Function.update
      (turnPolicy timeouts leaks bound turns firstTurnTiming reference) who deviation)
        execution).support) :
    HonestHistory inputs horizon scheduler who next := by
  obtain ⟨trace⟩ := history.trace
  have length := (app).round_environmentRecall_length scheduler _ execution next reached
  obtain ⟨remaining, counted⟩ : ∃ remaining, horizon - execution.environmentRecall.length =
      remaining + 1 := ⟨horizon - execution.environmentRecall.length - 1, by omega⟩
  rw [counted] at trace
  refine ⟨?_, by omega, fun owner other => ?_⟩
  · rw [length, show horizon - (execution.environmentRecall.length + 1) = remaining by omega]
    exact (app).raw_trace_round (inputs.map State.initial) horizon scheduler _ remaining execution
      next trace reached
  · have follows := Function.update_of_ne other deviation
      (turnPolicy timeouts leaks bound turns firstTurnTiming reference)
    exact canonicalSlots_round timeouts leaks serial
      (follows ▸ turnPolicy_submitsCanonically timeouts leaks bound turns firstTurnTiming
        reference owner)
      (follows ▸ turnPolicy_submitsAtTurn timeouts leaks bound turns firstTurnTiming reference
        owner) trace (history.honest owner other).1 (history.honest owner other).2 reached

/-- A player that never had its turn for an event has not submitted for it. -/
theorem HonestHistory.eventRecorded_eq_false {horizon : Nat} {scheduler : (app).Scheduler}
    {who owner : Player} {execution : (app).Execution}
    (history : HonestHistory inputs horizon scheduler who execution) (other : owner ≠ who)
    {event : graph.EventId}
    (untouched : ∀ entry ∈ execution.logs owner,
      ¬ entry.beforeView.application.publicView.EventReady event) :
    eventRecorded timeouts leaks (execution.logs owner) event = false := by
  by_contra recorded
  obtain ⟨entry, remembered, submitted⟩ := (eventRecorded_iff timeouts leaks _ event).mp
    (Bool.eq_true_of_not_eq_false recorded)
  exact untouched entry remembered (entry.beforeView.application.publicView.ownTurn?_spec owner
    event ((history.honest owner other).1 entry remembered event submitted)).1

/-- What the other players are about to show `who` is the same in two executions. At its ready
event, a player shows the same with the same probabilities under both profiles. Once a player has
submitted for an event, the two states also show the same for each of its actions. -/
structure ShowsAlike (who : Player) (leftReference rightReference : graph.BehavioralProfile)
    (left right : (app).Execution) : Prop where
  chosen : ∀ event owner, graph.actor? event = some owner → owner ≠ who →
    left.application.config.cut.Ready event →
    (actionDistribution leftReference left.application.config event).map
        (shownAction left.application.config.store event) =
      (actionDistribution rightReference right.application.config event).map
        (shownAction right.application.config.store event)
  submitted : ∀ event owner, graph.actor? event = some owner → owner ≠ who →
    left.application.config.cut.Ready event →
    eventRecorded timeouts leaks (left.logs owner) event = true →
    ∀ action, shownAction left.application.config.store event action =
      shownAction right.application.config.store event action

/-- One round gives `who` the same traffic with the same probabilities from two executions that
have the same traffic so far and are about to show the same. -/
theorem round_traffic_congr (serial : graph.ActorSerial) {horizon : Nat}
    (scheduler : (app).Scheduler) (bound : graph.EventId → Nat) (turns : Nat)
    (leftReference rightReference : graph.BehavioralProfile) (who : Player)
    (deviation : (app).Policy) {left right : (app).Execution}
    (leftHistory : HonestHistory inputs horizon scheduler who left)
    (rightHistory : HonestHistory inputs horizon scheduler who right)
    (within : left.environmentRecall.length < horizon)
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (alike : ShowsAlike who leftReference rightReference left right) :
    let players := fun reference => Function.update
      (turnPolicy timeouts leaks bound turns firstTurnTiming reference) who deviation
    ((app).round scheduler (players leftReference) left).map (bindingTraffic timeouts leaks who) =
      ((app).round scheduler (players rightReference) right).map
        (bindingTraffic timeouts leaks who) := by
  intro players
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have observed := observeEnvironment_eq_of_bindingTraffic who same
  have views : left.application.playerView who = right.application.playerView who :=
    congrArg (fun value => value.2.2.2.2.1) same
  obtain ⟨leftTrace⟩ := leftHistory.trace
  obtain ⟨rightTrace⟩ := rightHistory.trace
  have leftFacts := legalFacts timeouts leaks inputs horizon scheduler _ leftTrace
  have rightFacts := legalFacts timeouts leaks inputs horizon scheduler _ rightTrace
  refine (app).round_map_congr scheduler _ _ left right _ environments observed ?_ ?_
  · intro actor selected sample sampled
    let leftActive := left.sampledActivation app actor sample
    let rightActive := right.sampledActivation app actor sample
    have activated : bindingTraffic timeouts leaks who leftActive =
        bindingTraffic timeouts leaks who rightActive :=
      bindingTraffic_activation timeouts leaks left right who actor same sample
    change ((players leftReference actor (leftActive.logs actor)
        (leftActive.observe app actor)).map (leftActive.respond app actor)).map _ =
      ((players rightReference actor (rightActive.logs actor)
        (rightActive.observe app actor)).map (rightActive.respond app actor)).map _
    by_cases isWho : actor = who
    · subst actor
      have recalled : leftActive.logs who = rightActive.logs who :=
        congrArg (fun value => value.2.2.2.1) activated
      simp only [players, Function.update_self]
      rw [recalled, observe_eq_of_bindingTraffic who activated, PMF.map_comp, PMF.map_comp]
      exact map_congr_on_support _ fun response _ =>
        bindingTraffic_owner_response timeouts leaks leftActive rightActive who activated response
    simp only [players, Function.update_of_ne isWho]
    obtain ⟨leftRemaining, leftCounted⟩ : ∃ remaining,
        horizon - left.environmentRecall.length = remaining + 1 :=
      ⟨horizon - left.environmentRecall.length - 1, by omega⟩
    rw [leftCounted] at leftTrace
    rw [← environments, leftCounted] at rightTrace
    have activation (current : (app).Execution)
        (chosen : (.activate actor : (app).Command) ∈ (scheduler current.environmentRecall
          (current.observeEnvironment app)).support)
        (seen : sample ∈ ((app).observePending actor (current.observationContext _)).support)
        (trace : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
          (some ⟨leftRemaining + 1, none, current⟩)) :
        Nonempty (((app).protocol (inputs.map State.initial) horizon scheduler).Trace
          (some ⟨leftRemaining, some actor, current.sampledActivation app actor sample⟩)) :=
      (app).raw_trace_environment (inputs.map State.initial) horizon scheduler leftRemaining
        current _ (.activate actor) trace chosen (by
          rw [ReactiveApplication.Execution.activation_samples, PMF.support_map]
          exact ⟨sample, seen, rfl⟩)
    obtain ⟨leftActiveTrace⟩ := activation left (by rw [environments, observed]; exact selected)
      (by
        rw [ReactiveApplication.Execution.observationContext_congr _ environments observed]
        exact sampled) leftTrace
    obtain ⟨rightActiveTrace⟩ := activation right selected sampled rightTrace
    have sameTurns : ∀ event, turnIndex timeouts leaks actor event (leftActive.logs actor)
          (leftActive.observe app actor) =
        turnIndex timeouts leaks actor event (rightActive.logs actor)
          (rightActive.observe app actor) :=
      turnIndex_congr_of_traffic leftTrace rightTrace same actor
    have records : ∀ event, eventRecorded timeouts leaks (leftActive.logs actor) event =
        eventRecorded timeouts leaks (rightActive.logs actor) event :=
      eventRecorded_congr_of_traffic leftTrace rightTrace same actor
    have leftHonest : OwnSubmissionsAtTurn timeouts leaks leftActive actor ∧
        CanonicalSlotsUsed timeouts leaks leftActive actor := leftHistory.honest actor isWho
    have rightHonest : OwnSubmissionsAtTurn timeouts leaks rightActive actor ∧
        CanonicalSlotsUsed timeouts leaks rightActive actor := rightHistory.honest actor isWho
    exact turnPolicy_traffic_congr serial bound turns leftReference rightReference
      (Ne.symm isWho) leftActiveTrace rightActiveTrace activated leftHonest.1 rightHonest.1
      leftHonest.2 rightHonest.2 sameTurns records
      (fun event owned ready => alike.chosen event actor owned isWho ready)
  · intro command selected inactive
    cases command with
    | activate actor => cases inactive
    | «include» id =>
        have included : bindingTraffic timeouts leaks who (left.includePending app id) =
            bindingTraffic timeouts leaks who (right.includePending app id) := by
          apply include_bindingTraffic_of_handled same id
          intro message found
          apply handle_playerView_congr left.application right.application who views
            leftFacts.binding rightFacts.binding ⟨message.id, message.payload.call⟩
          intro event candidate raw call owned other ready
          apply alike.submitted event message.sender owned other ready
          obtain ⟨entry, member, material, transmitted, _, state, known, packet⟩ :=
            leftFacts.provenance.lookup id message found
          refine (eventRecorded_iff timeouts leaks _ event).mpr ⟨entry, member, ?_⟩
          have named : material.call.packet = message.payload.call :=
            congrArg (fun value => value.call) packet
          simp only [submittedEvent?, transmitted, named]
          change message.payload.call.event? graph = some event
          rw [show message.payload.call = .opening event candidate raw from call]
          rfl
        simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]
        rw [environments, observed]
        exact congrArg PMF.pure (bindingTraffic_with_environmentRecall who included _)
    | application command => exact application_environmentStep_traffic_congr same command
    | wait =>
        simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]
        exact congrArg PMF.pure (bindingTraffic_record (leaks := leaks) who same .wait)

/-- **What a player sees of a run.** Play two profiles from two executions that look the same to
`who`, until a stop that `who` can see. If the two sides show `who` the same all the way, then it
sees the same at the stop, with the same probabilities. Each side may also carry a fact of its own
that every round keeps. -/
theorem runUntilHorizon_traffic_congr (serial : graph.ActorSerial) {horizon : Nat}
    (scheduler : (app).Scheduler) (bound : graph.EventId → Nat) (turns : Nat)
    (leftReference rightReference : graph.BehavioralProfile) (who : Player)
    (deviation : (app).Policy) (stop : (app).Execution → Prop) [DecidablePred stop]
    (seen : ∀ left right : (app).Execution,
      bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right →
        (stop left ↔ stop right))
    (leftHolds rightHolds : (app).Execution → Prop)
    (leftRound : ∀ current, HonestHistory inputs horizon scheduler who current →
      current.environmentRecall.length < horizon → leftHolds current → ¬ stop current →
      ∀ next ∈ ((app).round scheduler (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming leftReference) who deviation) current).support, leftHolds next)
    (rightRound : ∀ current, HonestHistory inputs horizon scheduler who current →
      current.environmentRecall.length < horizon → rightHolds current → ¬ stop current →
      ∀ next ∈ ((app).round scheduler (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming rightReference) who deviation) current).support, rightHolds next)
    (alike : ∀ left right, HonestHistory inputs horizon scheduler who left →
      HonestHistory inputs horizon scheduler who right → leftHolds left → rightHolds right →
      bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right →
      ¬ stop left → ShowsAlike who leftReference rightReference left right)
    {left right : (app).Execution}
    (leftHistory : HonestHistory inputs horizon scheduler who left)
    (rightHistory : HonestHistory inputs horizon scheduler who right)
    (leftStart : leftHolds left) (rightStart : rightHolds right)
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right) :
    let players := fun reference => Function.update
      (turnPolicy timeouts leaks bound turns firstTurnTiming reference) who deviation
    ((app).runUntilHorizon scheduler (players leftReference) stop horizon left).map
        (bindingTraffic timeouts leaks who) =
      ((app).runUntilHorizon scheduler (players rightReference) stop horizon right).map
        (bindingTraffic timeouts leaks who) := by
  intro players
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  let invariant := fun (holds : (app).Execution → Prop) (count : Nat)
      (current : (app).Execution) => HonestHistory inputs horizon scheduler who current ∧
    current.environmentRecall.length + count = horizon ∧ holds current
  have advance (reference : graph.BehavioralProfile) (holds : (app).Execution → Prop)
      (keeps : ∀ current, HonestHistory inputs horizon scheduler who current →
        current.environmentRecall.length < horizon → holds current → ¬ stop current →
        ∀ next ∈ ((app).round scheduler (players reference) current).support, holds next)
      (count : Nat) (current : (app).Execution) (valid : invariant holds (count + 1) current)
      (running : ¬ stop current) (next : (app).Execution)
      (reached : next ∈ ((app).round scheduler (players reference) current).support) :
      invariant holds count next := by
    obtain ⟨history, counted, held⟩ := valid
    have length := (app).round_environmentRecall_length scheduler _ current next reached
    exact ⟨history.round serial (by omega) bound turns reference deviation reached, by omega,
      keeps current history (by omega) held running next reached⟩
  unfold ReactiveApplication.runUntilHorizon
  rw [← environments]
  have leftBounded := leftHistory.bounded
  exact (app).runUntil_map_congr_of_rounds scheduler (players leftReference)
    (players rightReference) stop (bindingTraffic timeouts leaks who) (invariant leftHolds)
    (invariant rightHolds) (fun _ first second _ _ equal => seen first second equal)
    (fun count first second leftValid rightValid equal running =>
      round_traffic_congr serial scheduler bound turns leftReference rightReference who deviation
        leftValid.1 rightValid.1 (by have := leftValid.2.1; omega) equal
        (alike first second leftValid.1 rightValid.1 leftValid.2.2 rightValid.2.2 equal running))
    (advance leftReference leftHolds leftRound) (advance rightReference rightHolds rightRound)
    (horizon - left.environmentRecall.length) left right
    ⟨leftHistory, by omega, leftStart⟩ ⟨rightHistory, by rw [← environments]; omega, rightStart⟩
    same

end Vegas
