module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.AuditedTimedCompilation
public import VegasExperiments.OddsEvensBlockService
public import Vegas.Pending.ServiceRosterAsync
public import Vegas.Pending.ReactiveMonitoring
public import Vegas.Game.SourceServiceFacts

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

open Vegas Vegas.Examples Vegas.EventGraphRuntime Vegas.SourceProgram
  Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Enforcement

abbrev Player := OddsEvens.Player
abbrev graph := OddsEvens.setup.dataflowGraph
abbrev compiled := OddsEvens.compiled
abbrev timeouts := rosterTimeouts graph
abbrev Observation := OddsEvensBlockService.Observation
abbrev Packet := Message Player (WitnessedPacket compiled)
abbrev app (observe : Observation) := reactiveApplication timeouts observe

/-- The first binding polls only its owner. Later events poll both clients
twice, giving both retries and opportunities to process arrived traffic. -/
def roster (event : graph.EventId) : List Player :=
  if event.val = 0 then [false, false] else [true, false, true, false]

abbrev horizon := (rosterPlan graph roster).length
abbrev initial := Vegas.initialDistribution OddsEvens.setup
abbrev inputs := OddsEvens.setup.initialDistribution.map OddsEvens.setup.eventInputs
abbrev menu (observe : Observation) := OddsEvens.bounds.rawMenu timeouts observe

def scheduler (observe : Observation) : (app observe).Scheduler :=
  rosterScheduler graph observe roster (idleNetwork timeouts observe)

theorem roster_coverage : ActorOpportunities graph roster := by
  intro event who owned
  by_cases first : event.val = 0
  · have same : event = ⟨0, by decide⟩ := Fin.ext first
    subst event
    have author : some false = some who := owned
    cases Option.some.inj author
    simp [roster]
  · cases who <;> simp [roster, first]

theorem initial_eq : initial = rosterInitialDistribution graph inputs :=
  serviceInitialDistribution_eq_inputs OddsEvens.setup

theorem contract (observe : Observation) :
    AsyncContract timeouts observe initial horizon (scheduler observe)
      (fun event => event.val) (fun _ => 0) := by
  rw [initial_eq]
  exact rosterScheduler_asyncContract graph inputs observe roster (idleNetwork timeouts observe)
    roster_coverage

instance (observe : Observation) [observe.FiniteSupport] :
    (app observe).FiniteNature initial (scheduler observe) := by
  rw [initial_eq]
  let : Fact inputs.support.Finite := ⟨by
    rw [show inputs = OddsEvens.setup.initialDistribution.map OddsEvens.setup.eventInputs from rfl,
      PMF.support_map]
    exact OddsEvens.setup.initialDistribution_support_finite.image _⟩
  exact rosterScheduler_finiteNature graph inputs observe roster (idleNetwork timeouts observe)

def specification (observe : Observation) [observe.FiniteSupport] :=
  OddsEvensBlockService.specificationFor observe timeouts horizon (scheduler observe)
    (contract observe) (rosterScheduler_asyncTimely graph)

/-- Dedicated ingress routes make an envelope available only to a recipient
connected to that route. Admission and the builder's event lanes are
independent of player reception. -/
def gossip (routed : Player → Packet → Bool) : Observation :=
  fun who pending => PMF.pure ((pending.filter (routed who)).map Message.id).toFinset

instance (routed : Player → Packet → Bool) : (gossip routed).FiniteSupport where
  support_finite _ _ := by simp [gossip]

abbrev peerGossip := gossip (fun who packet => packet.sender != who)

abbrev certain (observe : Observation) [observe.FiniteSupport] :=
  AuditedTimedCompilation.certainSpec (specification observe)

/-- The same source compiler and the same bounded response menu certify a
gossip-and-retention backend, with a separately delivered local settlement.
The result includes all source assessments accepted by the main compiler. -/
theorem preserves (observe : Observation) [observe.FiniteSupport]
    (window : LocalCountSettlement.Window compiled)
    (intended : OddsEvens.setup.intendedModel.BehavioralAssessment)
    (equilibrium : OddsEvens.setup.IntendedSequentialEquilibrium (fun _ => ())
      OddsEvens.sourceUtility intended) :
    ∃ implementation : ClientCompilation (certain observe) intended,
      implementation.assessment.IsSequentialEquilibrium
        ((menu observe).decisionInformationAntichain initial horizon (scheduler observe))
        ((menu observe).bounded initial horizon (scheduler observe)).wellFoundedHistories
        (fun who h => AuditedTimedCompilation.payoff (specification observe) window
          who h.state) ∧
      IsNash (((menu observe).information initial horizon (scheduler observe)).toBehavioralGameForm
        (2 * horizon + 1))
        (euPreference (fun h who => AuditedTimedCompilation.payoff
          (specification observe) window who h.state)) implementation.assessment.strategy ∧
      ((menu observe).run initial horizon (scheduler observe)
        implementation.assessment.strategy).bind
          (fun h => AuditedTimedCompilation.observation (specification observe) window h.state) =
          (OddsEvens.setup.intendedModel.runBehavioral intended.strategy
            (instructionCount OddsEvens.setup.program + 1)).map
            (intendedReadoutExclusion OddsEvens.setup (fun _ => ()) OddsEvens.sourceUtility
              (fun _ => 0)) :=
  AuditedTimedCompilation.native_preserves (specification observe) window intended equilibrium

/-- In the reserved lane only the packets tagged for this event and author
are needed. Inclusion and priority within the lane are unchanged by the
contents of other queues. -/
def eventInbox (event : compiled.EventId) (owner : Player) (packets : List Packet) :
    List Packet :=
  packets.filter fun message =>
    decide (message.sender = owner ∧ message.payload.call.event? compiled = some event)

theorem selection_from_event_inbox (observe : Observation)
    (event : compiled.EventId) (owner : Player) (view : (app observe).EnvironmentView) :
    reactiveLatest timeouts observe event owner
      { view with network := { view.network with
          pending := eventInbox event owner view.network.pending } } =
      reactiveLatest timeouts observe event owner view := by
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
theorem scheduled_include_addressed (observe : Observation)
    (past : List (app observe).EnvironmentEntry) (view : (app observe).EnvironmentView)
    (id : MessageId Player)
    (selected : (ReactiveApplication.Command.include id : (app observe).Command) ∈
      (scheduler observe past view).support) :
    ∃ packet ∈ view.network.pending, packet.id = id ∧
      (packet.payload.call.event? compiled).isSome := by
  unfold scheduler at selected
  cases planned : (rosterPlan graph roster)[past.length]? with
  | none =>
    simp [rosterScheduler, planned] at selected
  | some pair =>
    obtain ⟨event, entry⟩ := pair
    cases entry with
    | player who => simp [planned, rosterScheduler, interactionInstruction] at selected
    | wire =>
      exact (rosterPlan_no_wire graph roster event (List.mem_of_getElem? planned)).elim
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
theorem pending_unaddressed_environment (observe : Observation)
    (execution next : (app observe).Execution) (command : (app observe).Command)
    (selected : command ∈ (scheduler observe execution.environmentRecall
      (execution.observeEnvironment (app observe))).support)
    (moved : next ∈ (execution.environmentStep (app observe) command).support)
    (unique : execution.network.UniqueIds) (packet : Packet)
    (member : packet ∈ execution.network.pending)
    (unaddressed : packet.payload.call.event? compiled = none) :
    packet ∈ next.network.pending := by
  refine (app observe).environmentStep_cases execution next command moved
    (predicate := fun current next =>
      current ∈ (scheduler observe execution.environmentRecall
        (execution.observeEnvironment (app observe))).support →
        packet ∈ next.network.pending) (fun _ => member) (fun _ _ _ _ => member) ?_
          (fun _ _ _ _ => member) selected
  intro included picked
  by_cases same : packet.id = included
  · obtain ⟨other, present, id, addressed⟩ :=
      scheduled_include_addressed observe _ _ _ picked
    have equal := (unique.pending other present).pending packet member (same.trans id.symm)
    rw [← equal, unaddressed] at addressed
    contradiction
  · change packet ∈ (execution.includePending (app observe) included).network.pending
    rw [(app observe).includePending_network]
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
theorem unaddressed_pending (observe : Observation)
    (control : (app observe).Control)
    (trace : ((app observe).protocol initial horizon (scheduler observe)).Trace
      (some control))
    (packet : Packet) (authored : packet ∈ control.execution.network.inputs)
    (untagged : packet.payload.call.event? compiled = none) :
    packet ∈ control.execution.network.pending := by
  let physical := app observe
  let scheduled := scheduler observe
  let identity := physical.messageIdentityInvariant scheduled
  let valid (execution : physical.Execution) :=
    (execution.network.SerialsBeforeNext ∧ execution.network.UniqueIds) ∧
      ∀ p ∈ execution.network.inputs, p.payload.call.event? compiled = none →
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
      exact pending_unaddressed_environment observe execution next command chosen reached
        earlier.1.2 p (earlier.2 p entered noEvent) noEvent }
  have retention := (invariant.history initial horizon (fun _ _ =>
    ⟨⟨MessageNetwork.SerialsBeforeNext.empty, MessageNetwork.UniqueIds.empty⟩,
      fun _ impossible _ => (List.not_mem_nil impossible).elim⟩) trace).2
  exact retention packet authored untagged

end VegasExperiments.RetainedQueueBackend
