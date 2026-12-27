module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.View.HandledPacket
public import Vegas.Ledger.Response.SubmissionRecall
public import Vegas.Ledger.Client.HonestHistory
public import Interaction.Game.EnvironmentStep
public import Interaction.Trace.MixtureRounds
public import Interaction.Trace.RawRoundTrace
public import Interaction.Recall.ResponseAccounting
public import Interaction.Recall.RoundCongruence
public import Interaction.Trace.Stopping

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

open EventGraph Ledger Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

section Counters

private theorem eventRecorded_eq_network
    (initial : PMF (app).State) (horizon : Nat)
    (builder : (app).Builder)
    {control : (app).Control}
    (trace : ((app).protocol initial horizon builder).Trace
      (some control)) (owner : Player) (event : graph.EventId) :
    eventRecorded deadlines leaks (control.execution.logs owner) event =
      (control.execution.network.inputs.filter (fun message => message.sender = owner)).any
        (fun message => decide (message.payload.packet.event? graph = some event)) := by
  classical
  have recalled := (app).history_inputRecall initial horizon builder trace
  change control.execution.InputRecall app at recalled
  rw [recalled owner]
  apply Bool.eq_iff_iff.mpr
  simp only [eventRecorded, List.any_eq_true, decide_eq_true_eq, ReactiveApplication.outputs,
    List.mem_filterMap]
  constructor
  · rintro ⟨entry, member, submitted⟩
    have emitted := (submittedEvent_eq_recalled_emission deadlines leaks initial horizon builder
      trace owner entry member).symm.trans submitted
    obtain ⟨message, present, named⟩ := Option.bind_eq_some_iff.mp emitted
    exact ⟨message, ⟨entry, member, present⟩, named⟩
  · rintro ⟨message, ⟨entry, member, present⟩, named⟩
    refine ⟨entry, member, ?_⟩
    rw [submittedEvent_eq_recalled_emission deadlines leaks initial horizon builder trace
      owner entry member, present, Option.bind_some]
    exact named

/-- Between rounds, the traffic of one player determines how often an event was the turn of any
other player. -/
theorem turnIndex_congr_of_traffic
    {horizon leftRemaining rightRemaining : Nat} {builder : (app).Builder} {who : Player}
    {left right : (app).Execution}
    (leftTrace : ((app).protocol (inputs.map State.initial) horizon builder).Trace
      (some ⟨leftRemaining, none, left⟩))
    (rightTrace : ((app).protocol (inputs.map State.initial) horizon builder).Trace
      (some ⟨rightRemaining, none, right⟩))
    (same : bindingTraffic deadlines leaks who left = bindingTraffic deadlines leaks who right)
    (owner : Player) (event : graph.EventId) :
    turnIndex deadlines leaks owner event (left.logs owner) (left.observe (app) owner) =
      turnIndex deadlines leaks owner event (right.logs owner) (right.observe (app) owner) := by
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have publics : left.application.publicView = right.application.publicView :=
    congrArg (fun value => value.2.2.2.2.2) same
  let query : (app).PublicObservation → Bool := fun view =>
    decide (PublicView.ownTurn? (graph := graph) view owner = some event)
  have leftTurns := (app).public_response_count_eq_activations
    (fun view : PlayerView graph => view.publicView) (by intro state who; rfl) query owner
    (inputs.map State.initial) horizon builder leftTrace rfl
  have rightTurns := (app).public_response_count_eq_activations
    (fun view : PlayerView graph => view.publicView) (by intro state who; rfl) query owner
    (inputs.map State.initial) horizon builder rightTrace rfl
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
    {horizon leftRemaining rightRemaining : Nat} {builder : (app).Builder} {who : Player}
    {left right : (app).Execution}
    (leftTrace : ((app).protocol (inputs.map State.initial) horizon builder).Trace
      (some ⟨leftRemaining, none, left⟩))
    (rightTrace : ((app).protocol (inputs.map State.initial) horizon builder).Trace
      (some ⟨rightRemaining, none, right⟩))
    (same : bindingTraffic deadlines leaks who left = bindingTraffic deadlines leaks who right)
    (owner : Player) (event : graph.EventId) :
    eventRecorded deadlines leaks (left.logs owner) event =
      eventRecorded deadlines leaks (right.logs owner) event := by
  have networks : left.network = right.network := congrArg Prod.fst same
  rw [eventRecorded_eq_network (inputs.map State.initial) horizon builder leftTrace owner event,
    eventRecorded_eq_network (inputs.map State.initial) horizon builder rightTrace owner event,
    networks]

end Counters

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
    eventRecorded deadlines leaks (left.logs owner) event = true →
    ∀ action, shownAction left.application.config.store event action =
      shownAction right.application.config.store event action

/-- One round gives `who` the same traffic with the same probabilities from two executions that
have the same traffic so far and are about to show the same. -/
theorem round_traffic_congr (serial : graph.ActorSerial) {horizon : Nat}
    (builder : (app).Builder) (bound : graph.EventId → Nat) (turns : Nat)
    (leftReference rightReference : graph.BehavioralProfile) (who : Player)
    (deviation : (app).Policy) {left right : (app).Execution}
    (leftHistory : HonestHistory inputs horizon builder bound (· ≠ who) left)
    (rightHistory : HonestHistory inputs horizon builder bound (· ≠ who) right)
    (within : left.environmentRecall.length < horizon)
    (same : bindingTraffic deadlines leaks who left = bindingTraffic deadlines leaks who right)
    (alike : ShowsAlike who leftReference rightReference left right) :
    let players := fun reference => Function.update
      (turnPolicy deadlines leaks bound turns firstTurnTiming reference) who deviation
    ((app).round builder (players leftReference) left).map (bindingTraffic deadlines leaks who) =
      ((app).round builder (players rightReference) right).map
        (bindingTraffic deadlines leaks who) := by
  intro players
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have observed := observeEnvironment_eq_of_bindingTraffic who same
  obtain ⟨leftTrace⟩ := leftHistory.trace
  obtain ⟨rightTrace⟩ := rightHistory.trace
  have leftFacts := legalFacts deadlines leaks inputs horizon builder _ leftTrace
  have rightFacts := legalFacts deadlines leaks inputs horizon builder _ rightTrace
  refine round_traffic_congr_of_answers builder _ _ who
    (by simp only [players, Function.update_self]) same ?_ ?_
  · intro actor isWho selected sample sampled leftActive rightActive activated
    simp only [players, Function.update_of_ne isWho]
    obtain ⟨leftRemaining, leftCounted⟩ : ∃ remaining,
        horizon - left.environmentRecall.length = remaining + 1 :=
      ⟨horizon - left.environmentRecall.length - 1, by omega⟩
    rw [leftCounted] at leftTrace
    rw [← environments, leftCounted] at rightTrace
    have activation (current : (app).Execution)
        (chosen : (.activate actor : (app).Command) ∈ (builder current.environmentRecall
          (current.observeEnvironment app)).support)
        (seen : sample ∈ ((app).observePending actor (current.observationContext _)).support)
        (trace : ((app).protocol (inputs.map State.initial) horizon builder).Trace
          (some ⟨leftRemaining + 1, none, current⟩)) :
        Nonempty (((app).protocol (inputs.map State.initial) horizon builder).Trace
          (some ⟨leftRemaining, some actor, current.sampledActivation app actor sample⟩)) :=
      (app).raw_trace_environment (inputs.map State.initial) horizon builder leftRemaining
        current _ (.activate actor) trace chosen (by
          rw [ReactiveApplication.Execution.activation_samples, PMF.support_map]
          exact ⟨sample, seen, rfl⟩)
    obtain ⟨leftActiveTrace⟩ := activation left (by rw [environments, observed]; exact selected)
      (by
        rw [ReactiveApplication.Execution.observationContext_congr _ environments observed]
        exact sampled) leftTrace
    obtain ⟨rightActiveTrace⟩ := activation right selected sampled rightTrace
    have sameTurns : ∀ event, turnIndex deadlines leaks actor event (leftActive.logs actor)
          (leftActive.observe app actor) =
        turnIndex deadlines leaks actor event (rightActive.logs actor)
          (rightActive.observe app actor) :=
      turnIndex_congr_of_traffic leftTrace rightTrace same actor
    have records : ∀ event, eventRecorded deadlines leaks (leftActive.logs actor) event =
        eventRecorded deadlines leaks (rightActive.logs actor) event :=
      eventRecorded_congr_of_traffic leftTrace rightTrace same actor
    have leftHonest : HonestSubmissions bound leftActive actor :=
      let past := leftHistory.submissions actor isWho
      ⟨past.atTurn, past.slots, past.packets, past.once⟩
    have rightHonest : HonestSubmissions bound rightActive actor :=
      let past := rightHistory.submissions actor isWho
      ⟨past.atTurn, past.slots, past.packets, past.once⟩
    exact turnPolicy_traffic_congr serial bound turns leftReference rightReference
      (Ne.symm isWho) leftActiveTrace rightActiveTrace activated leftHonest.atTurn
      rightHonest.atTurn leftHonest.slots rightHonest.slots sameTurns records
      (fun event owned ready => alike.chosen event actor owned isWho ready)
  · intro id message found
    apply handle_playerView_congr left.application right.application who
      (congrArg (fun value => value.2.2.2.2.1) same) leftFacts.binding rightFacts.binding
      ⟨message.id, message.payload.packet⟩
    intro event candidate raw call owned other ready
    apply alike.submitted event message.sender owned other ready
    obtain ⟨entry, member, material, transmitted, _, state, known, packet⟩ :=
      leftFacts.provenance.lookup id message found
    refine (eventRecorded_iff deadlines leaks _ event).mpr ⟨entry, member, ?_⟩
    have named : material.prepared.packet = message.payload.packet :=
      congrArg (fun value => value.packet) packet
    simp only [submittedEvent?, transmitted, named]
    change message.payload.packet.event? graph = some event
    rw [show message.payload.packet = .opening event candidate raw from call]
    rfl

/-- **What a player sees of a run.** Play two profiles from two executions that look the same to
`who`, until a stop that `who` can see. If the two sides show `who` the same all the way, then it
sees the same at the stop, with the same probabilities. Each side may also carry a fact of its own
that every round keeps. -/
theorem runUntilHorizon_traffic_congr (serial : graph.ActorSerial) {horizon : Nat}
    (builder : (app).Builder) (bound : graph.EventId → Nat) (turns : Nat)
    (leftReference rightReference : graph.BehavioralProfile) (who : Player)
    (deviation : (app).Policy) (stop : (app).Execution → Prop) [DecidablePred stop]
    (seen : ∀ left right : (app).Execution,
      bindingTraffic deadlines leaks who left = bindingTraffic deadlines leaks who right →
        (stop left ↔ stop right))
    (leftHolds rightHolds : (app).Execution → Prop)
    (leftRound : ∀ current, HonestHistory inputs horizon builder bound (· ≠ who) current →
      current.environmentRecall.length < horizon → leftHolds current → ¬ stop current →
      ∀ next ∈ ((app).round builder (Function.update (turnPolicy deadlines leaks bound turns
        firstTurnTiming leftReference) who deviation) current).support, leftHolds next)
    (rightRound : ∀ current, HonestHistory inputs horizon builder bound (· ≠ who) current →
      current.environmentRecall.length < horizon → rightHolds current → ¬ stop current →
      ∀ next ∈ ((app).round builder (Function.update (turnPolicy deadlines leaks bound turns
        firstTurnTiming rightReference) who deviation) current).support, rightHolds next)
    (alike : ∀ left right, HonestHistory inputs horizon builder bound (· ≠ who) left →
      HonestHistory inputs horizon builder bound (· ≠ who) right →
      leftHolds left → rightHolds right →
      bindingTraffic deadlines leaks who left = bindingTraffic deadlines leaks who right →
      ¬ stop left → ShowsAlike who leftReference rightReference left right)
    {left right : (app).Execution}
    (leftHistory : HonestHistory inputs horizon builder bound (· ≠ who) left)
    (rightHistory : HonestHistory inputs horizon builder bound (· ≠ who) right)
    (leftStart : leftHolds left) (rightStart : rightHolds right)
    (same : bindingTraffic deadlines leaks who left = bindingTraffic deadlines leaks who right) :
    let players := fun reference => Function.update
      (turnPolicy deadlines leaks bound turns firstTurnTiming reference) who deviation
    ((app).runUntilHorizon builder (players leftReference) stop horizon left).map
        (bindingTraffic deadlines leaks who) =
      ((app).runUntilHorizon builder (players rightReference) stop horizon right).map
        (bindingTraffic deadlines leaks who) := by
  intro players
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  let invariant := fun (holds : (app).Execution → Prop) (count : Nat)
      (current : (app).Execution) => HonestHistory inputs horizon builder bound (· ≠ who) current ∧
    current.environmentRecall.length + count = horizon ∧ holds current
  have advance (reference : graph.BehavioralProfile) (holds : (app).Execution → Prop)
      (keeps : ∀ current, HonestHistory inputs horizon builder bound (· ≠ who) current →
        current.environmentRecall.length < horizon → holds current → ¬ stop current →
        ∀ next ∈ ((app).round builder (players reference) current).support, holds next)
      (count : Nat) (current : (app).Execution) (valid : invariant holds (count + 1) current)
      (running : ¬ stop current) (next : (app).Execution)
      (reached : next ∈ ((app).round builder (players reference) current).support) :
      invariant holds count next := by
    obtain ⟨history, counted, held⟩ := valid
    have length := (app).round_environmentRecall_length builder _ current next reached
    exact ⟨history.round serial (by omega) (fun _ other => Function.update_of_ne other _ _) reached,
      by omega,
      keeps current history (by omega) held running next reached⟩
  unfold ReactiveApplication.runUntilHorizon
  rw [← environments]
  have leftBounded := leftHistory.bounded
  exact (app).runUntil_map_congr_of_rounds builder (players leftReference)
    (players rightReference) stop (bindingTraffic deadlines leaks who) (invariant leftHolds)
    (invariant rightHolds) (fun _ first second _ _ equal => seen first second equal)
    (fun count first second leftValid rightValid equal running =>
      round_traffic_congr serial builder bound turns leftReference rightReference who deviation
        leftValid.1 rightValid.1 (by have := leftValid.2.1; omega) equal
        (alike first second leftValid.1 rightValid.1 leftValid.2.2 rightValid.2.2 equal running))
    (advance leftReference leftHolds leftRound) (advance rightReference rightHolds rightRound)
    (horizon - left.environmentRecall.length) left right
    ⟨leftHistory, by omega, leftStart⟩ ⟨rightHistory, by rw [← environments]; omega, rightStart⟩
    same

end Vegas
