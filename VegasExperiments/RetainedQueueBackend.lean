module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ServiceRosterAsync
public import Vegas.Pending.ReactiveMonitoring
public import Interaction.ReactiveTrafficState

@[expose] public section

/-! # A bounded raw backend with retained pending traffic

This backend reserves service by event and author. An inclusion slot examines
only packets addressed to that event by its owner. Irrelevant traffic can
remain pending across events and clock advances. Players get repeated
callbacks and use the same raw menu, including malformed calls and packet
forwarding, as the periodic compiler instance.
-/

noncomputable section

namespace VegasExperiments.RetainedQueueBackend

open Vegas Vegas.EventGraphRuntime Interaction
  GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (graph : EventGraph Player L)

abbrev Packet := Message Player (WitnessedPacket graph.sequentialize)
abbrev Observation := MessageNetwork.ObservationRule Player (WitnessedPacket graph.sequentialize)
abbrev app (observe : Observation graph) := rosterApplication graph observe

/-- Each event supplies its public polling roster and covers its owner. -/
structure Calendar where
  poll : graph.EventId → List Player
  covers : ActorOpportunities graph poll

/-- Poll the event's owner once and then offer the requested number of
retries. Chance events are sampled by the service. -/
def ownerCalendar (retries : Nat) : Calendar graph where
  poll event := (ownerRoster graph event).flatMap (List.replicate (retries + 1))
  covers := by
    intro event who owned
    unfold ownerRoster
    simp [owned]

variable (calendar : Calendar graph)

abbrev horizon := (rosterPlan graph calendar.poll).length

def scheduler (observe : Observation graph) : (app graph observe).Scheduler :=
  rosterScheduler graph observe calendar.poll (idleNetwork (rosterTimeouts graph) observe)

/-- Dedicated ingress routes deliver only packets addressed to that
recipient's transport route. Builder inclusion uses separate event lanes. -/
def gossip (routed : Player → Packet graph → Bool) : Observation graph :=
  fun who view => PMF.pure ((view.pending.filter (routed who)).map Message.id).toFinset

instance (routed : Player → Packet graph → Bool) : (gossip graph routed).FiniteSupport where
  support_finite _ _ := by simp [gossip]

abbrev peerGossip : Observation graph := gossip graph (fun who packet => packet.sender != who)

/-- In the reserved lane only the packets tagged for this event and author
are needed. Inclusion and priority within the lane are unchanged by the
contents of other queues. -/
def eventInbox (event : graph.sequentialize.EventId) (owner : Player)
    (packets : List (Packet graph)) :
    List (Packet graph) :=
  packets.filter fun message =>
    decide (message.sender = owner ∧ message.payload.call.event? graph.sequentialize = some event)

theorem selection_from_event_inbox (observe : Observation graph)
    (event : graph.sequentialize.EventId) (owner : Player)
    (view : (app graph observe).EnvironmentView) :
    reactiveLatest (rosterTimeouts graph) observe event owner
      { view with network := { view.network with
          pending := eventInbox graph event owner view.network.pending } } =
      reactiveLatest (rosterTimeouts graph) observe event owner view := by
  unfold reactiveLatest eventInbox
  rw [← List.filter_reverse, List.find?_filter]
  congr 1
  apply congrArg (fun test => view.network.pending.reverse.find? test)
  funext packet
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨And.right, fun found => ⟨⟨found.1, found.2.1⟩, found⟩⟩

/-- A protected include can only name an addressed envelope from the
lane for the scheduled event. -/
theorem scheduled_include_addressed (observe : Observation graph)
    (past : List (app graph observe).EnvironmentEntry) (view : (app graph observe).EnvironmentView)
    (id : MessageId Player)
    (selected : (ReactiveApplication.Command.include id : (app graph observe).Command) ∈
      (scheduler graph calendar observe past view).support) :
    ∃ packet ∈ view.network.pending, packet.id = id ∧
      (packet.payload.call.event? graph.sequentialize).isSome := by
  unfold scheduler at selected
  cases planned : (rosterPlan graph calendar.poll)[past.length]? with
  | none =>
    simp [rosterScheduler, planned] at selected
  | some pair =>
    obtain ⟨event, entry⟩ := pair
    cases entry with
    | player who => simp [planned, rosterScheduler, interactionInstruction] at selected
    | wire =>
      exact (rosterPlan_no_wire graph calendar.poll event (List.mem_of_getElem? planned)).elim
    | tick =>
      simp only [planned, rosterScheduler, PMF.mem_support_pure_iff] at selected
      split at selected <;> cases selected
    | sample event' => simp [planned, rosterScheduler, interactionInstruction] at selected
    | expire event' => simp [planned, rosterScheduler, interactionInstruction] at selected
    | includeLatest event' who =>
      simp only [planned, rosterScheduler, interactionInstruction, PMF.mem_support_pure_iff,
        reactiveLatest] at selected
      split at selected
      · cases selected
      · rename_i packet found
        obtain ⟨rfl⟩ := selected
        have addressing := List.find?_some found
        simp only [decide_eq_true_eq] at addressing
        exact ⟨packet, List.mem_reverse.mp (List.mem_of_find?_eq_some found), rfl,
          Option.isSome_iff_exists.mpr ⟨event', addressing.2.1⟩⟩

/-- Unaddressed traffic survives all environmental operations, including
clock advances. In particular the builder can service a new event while
old, authentic but malformed envelopes remain available for gossip. -/
theorem pending_unaddressed_environment (observe : Observation graph)
    (execution next : (app graph observe).Execution) (command : (app graph observe).Command)
    (selected : command ∈ (scheduler graph calendar observe execution.environmentRecall
      (execution.observeEnvironment (app graph observe))).support)
    (moved : next ∈ (execution.environmentStep (app graph observe) command).support)
    (unique : execution.network.UniqueIds) (packet : Packet graph)
    (member : packet ∈ execution.network.pending)
    (unaddressed : packet.payload.call.event? graph.sequentialize = none) :
    packet ∈ next.network.pending := by
  refine (app graph observe).environmentStep_cases execution next command moved
    (predicate := fun current next =>
      current ∈ (scheduler graph calendar observe execution.environmentRecall
        (execution.observeEnvironment (app graph observe))).support →
        packet ∈ next.network.pending) (fun _ => member) (fun _ _ _ _ => member) ?_
          (fun _ _ _ _ => member) selected
  intro included picked
  by_cases same : packet.id = included
  · obtain ⟨other, present, id, addressed⟩ :=
      scheduled_include_addressed graph calendar observe _ _ _ picked
    have equal := (unique.pending other present).pending packet member (same.trans id.symm)
    rw [← equal, unaddressed] at addressed
    contradiction
  · change packet ∈ (execution.includePending (app graph observe) included).network.pending
    rw [(app graph observe).includePending_network]
    cases found : execution.network.lookup included with
    | none => simpa only [MessageNetwork.includePending, found] using member
    | some selected =>
      simp only [MessageNetwork.includePending, found]
      rcases MessagePool.mem_removeFirst_or_found included _ packet member with retained | read
      · exact retained
      · have ids := (List.find?_eq_some_iff_append.mp read).1
        exact (same (of_decide_eq_true ids)).elim

/-- A legal trace can expose an earlier authored, unaddressed packet at
any later callback. The packet is still pending even if the clock moved. -/
theorem unaddressed_pending (observe : Observation graph)
    (initial : PMF (app graph observe).State) (control : (app graph observe).Control)
    (trace : ((app graph observe).protocol initial (horizon graph calendar)
      (scheduler graph calendar observe)).Trace
      (some control))
    (packet : Packet graph) (authored : packet ∈ control.execution.network.inputs)
    (untagged : packet.payload.call.event? graph.sequentialize = none) :
    packet ∈ control.execution.network.pending := by
  let physical := app graph observe
  let scheduled := scheduler graph calendar observe
  let identity := physical.messageIdentityInvariant scheduled
  let valid (execution : physical.Execution) :=
    (execution.network.SerialsBeforeNext ∧ execution.network.UniqueIds) ∧
      ∀ p ∈ execution.network.inputs, p.payload.call.event? graph.sequentialize = none →
        p ∈ execution.network.pending
  let invariant : physical.ServiceInvariant scheduled valid := {
    respond := fun execution who action earlier => by
      refine ⟨identity.respond execution who action earlier.1, ?_⟩
      rcases action with ⟨transmission⟩
      cases transmission with
      | none => exact earlier.2
      | some material =>
        intro p member noEvent
        simp only [ReactiveApplication.Execution.respond, MessageNetwork.submit,
          List.mem_append] at member ⊢
        exact member.imp_left fun entered => earlier.2 p entered noEvent
    environment := fun execution next command earlier chosen reached => by
      refine ⟨identity.environment execution next command earlier.1 chosen reached, ?_⟩
      intro p entered noEvent
      rw [physical.environmentStep_inputs execution next command reached] at entered
      exact pending_unaddressed_environment graph calendar observe execution next command
        chosen reached earlier.1.2 p (earlier.2 p entered noEvent) noEvent }
  have retention := (invariant.history initial (horizon graph calendar) (fun _ _ =>
    ⟨⟨MessageNetwork.SerialsBeforeNext.empty, MessageNetwork.UniqueIds.empty⟩,
      fun _ impossible _ => (List.not_mem_nil impossible).elim⟩) trace).2
  exact retention packet authored untagged

end VegasExperiments.RetainedQueueBackend
