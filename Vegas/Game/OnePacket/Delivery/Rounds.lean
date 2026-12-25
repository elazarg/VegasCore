module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveMessageReadout
public import Vegas.Game.OnePacket.Delivery.Acceptance
public import Vegas.Game.OnePacket.Delivery.Passages
public import Vegas.Game.OnePacket.History.ReplayExists

@[expose] public section

/-! # Scheduler rounds move the delivery record

At a history that stands somewhere, a scheduler round of the one-packet game changes the
place as `Vegas.ServiceRecord.passage` says (`Vegas.Stands.round_law`). Most commands
leave the contract alone. The others are:

* including the packet for the open event in time, which completes the event with the
  choice that the program has already made (`Vegas.Stands.included`);
* letting the open event expire, after which somebody has failed;
* executing a sample, which the program does too, with the same law
  (`Vegas.Stands.sampled`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x y : setup.intendedProtocol.History}
  {point : ProtocolState setup.program}

variable (setup timeouts leaks bounds horizon scheduler) in
/-- The history stands at the program history `y`: its completed events replay to `x`,
and the choice already sent for the open event leads from `x` to `y`. -/
structure Stands (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (control : (application setup timeouts leaks).Control) (x : setup.intendedProtocol.History)
    (point : ProtocolState setup.program) (y : setup.intendedProtocol.History) : Prop
    extends Replayed setup timeouts leaks bounds horizon scheduler h control x point where
  sent : withSent timeouts leaks x (some control) = some y

theorem place_eq_some (wellFormed : setup.WellFormed) (current : h.state = some control)
    {d : DeliveryRecord setup timeouts leaks}
    (placed : place setup timeouts leaks bounds horizon scheduler h = some (y, d)) :
    d = .of (some (serviceRecord setup timeouts leaks control)) y.state ∧
      ∃ x point, Stands setup timeouts leaks bounds horizon scheduler h control x point y := by
  unfold place stand at placed
  obtain ⟨z, moved, same⟩ := Option.map_eq_some_iff.mp placed
  cases same
  obtain ⟨x, replay, sent⟩ := Option.bind_eq_some_iff.mp moved
  rw [current] at sent ⊢
  obtain ⟨point, stands⟩ := replayed_of_replay wellFormed current replay
  exact ⟨rfl, x, point, stands, sent⟩

/-- A history stands nowhere once somebody has failed. -/
theorem place_eq_none_of_defaulted (wellFormed : setup.WellFormed)
    (current : h.state = some control)
    (failed : control.execution.application.config.defaulted ≠ ∅) :
    place setup timeouts leaks bounds horizon scheduler h = none := by
  cases placed : place setup timeouts leaks bounds horizon scheduler h with
  | none => rfl
  | some found =>
      obtain ⟨_, _, _, stands⟩ := place_eq_some wellFormed current placed
      exact (failed stands.clear).elim

omit [Fintype Player] in
/-- The values that the program shows are the public values of the contract. -/
theorem publicStore_shown {early : Prop} {config : setup.informationGraph.Config}
    (decoded : decodedPoint setup config = some point) :
    setup.informationGraph.publicStore (shownStore (shown setup early (some point))) =
      setup.informationGraph.publicStore config.store := by
  classical
  funext field
  have same : config.store field = pointStore setup point field := decodedPoint_store decoded field
  unfold EventGraph.publicStore
  split
  · rename_i isPublic
    rw [same]
    exact ite_eq_left (Or.inl isPublic)
  · rfl

omit [Fintype Player] in
/-- **The public view after a clean completion** depends on the values that the program
shows, and not on hidden ones. -/
theorem Completes.publicView {state native : EventGraphRuntime.State setup.informationGraph}
    {event : setup.informationGraph.EventId} {choice : Option (OwnAction Player L)}
    {handle : Option (Handle setup.informationGraph)}
    (completes : Completes state native event choice handle)
    (clear : native.config.defaulted = ∅) {early : Prop}
    (decoded : decodedPoint setup native.config = some point) :
    native.publicView =
      state.publicView.complete event handle (shownStore (shown setup early (some point))) := by
  obtain ⟨⟨ready, action, _, member⟩, clock, activated, accepted⟩ := completes
  unfold EventGraph.Config.step at member
  obtain ⟨value, _, config⟩ := (PMF.mem_support_map_iff _ _ _).mp member
  rw [State.publicView_complete config.symm clock activated handle accepted clear,
    ← PublicView.complete_publicStore, ← publicStore_shown (early := early) decoded,
    PublicView.complete_publicStore]

namespace Replayed

variable (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
include stands

/-- A pending packet has been submitted. -/
theorem input_of_pending {message : Message Player (WitnessedPacket setup.informationGraph)}
    (pending : message ∈ control.execution.network.pending) :
    message ∈ control.execution.network.inputs := by
  obtain ⟨entry, member, _, _, emitted, _⟩ := stands.facts.provenance.pending message pending
  have output : message ∈ (application setup timeouts leaks).outputs
      (control.execution.logs message.sender) := List.mem_filterMap.mpr ⟨entry, member, emitted⟩
  rw [← stands.facts.inputs message.sender] at output
  exact (List.mem_filter.mp output).1

/-- The packet for the open event is the only one that names a ready event. -/
theorem openPacket_eq {message : Message Player (WitnessedPacket setup.informationGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.informationGraph.EventId}
    (named : message.payload.call.event? setup.informationGraph = some event)
    (ready : control.execution.application.config.cut.Ready event) :
    openPacket control.execution.network.inputs control.execution.application.publicView =
      some message := by
  have opened := (control.execution.application.publicView_eventReady event).mpr ready
  cases first : openPacket control.execution.network.inputs
      control.execution.application.publicView with
  | none => exact (openPacket_eq_none.mp first message input event named opened).elim
  | some other =>
      obtain ⟨member, name, otherNamed, otherReady⟩ := openPacket_names first
      have same := setup.informationGraph.sequentialize_ready_unique _
        ((control.execution.application.publicView_eventReady name).mp otherReady) ready
      subst same
      rw [stands.input_unique member input otherNamed named]

/-- Nobody sends a packet for a sample. -/
theorem openPacket_sample {event : setup.informationGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event)
    (chance : setup.informationGraph.actor? event = none) :
    openPacket control.execution.network.inputs control.execution.application.publicView =
      none := by
  refine openPacket_eq_none.mpr fun message input name named opened => ?_
  have same := setup.informationGraph.sequentialize_ready_unique _
    ((control.execution.application.publicView_eventReady name).mp opened) ready
  subst same
  have verdict := (countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)
  have owned := verdict.2.1.actor named
  rw [chance] at owned
  cases owned

/-- The program draws by itself where a sample is open. -/
theorem isChance {event : setup.informationGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event)
    (chance : setup.informationGraph.actor? event = none) :
    setup.intendedProtocol.IsChance x.state := by
  rw [stands.state]
  refine ⟨decodedPoint_not_terminal ready stands.decoded, fun who acts => ?_⟩
  have acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) =
      some who := acts
  rw [decodedPoint_actor who ready stands.decoded, chance] at acting
  cases acting

/-- **The contract draws a sample with the program's law.** -/
theorem sample_law {event : setup.informationGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event)
    (chance : setup.informationGraph.actor? event = none)
    (action : setup.informationGraph.Action event) :
    (control.execution.application.config.step event ready action).map
        (fun config => extendIntended? setup x none (decodedPoint setup config)) =
      (x.follow setup.intendedProtocol.noop).map some := by
  obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler stands.trace control rfl
  have here := Option.some.inj ((decodedPoint_eq residual).symm.trans stands.decoded)
  have legal : setup.intendedProtocol.Legal x.state setup.intendedProtocol.noop :=
    setup.intendedProtocol.noop_isLegal (stands.isChance ready chance).1
      (stands.isChance ready chance).2
  have joint : actingJoint setup x.state none = setup.intendedProtocol.noop := by
    rw [stands.state]
    funext who
    exact ite_self _
  have native : (control.execution.application.config.step event ready action).map
      (decodedPoint setup) = setup.protocolStep x.state setup.intendedProtocol.noop := by
    have law := residual.step_distribution event ready action
    rw [here, decodeEventAction_chance chance] at law
    rw [← joint, stands.state, protocolStep_actingJoint, ← law]
    refine map_congr_on_support _ fun config member => ?_
    obtain ⟨next, _⟩ := residual.step event ready action config member
    exact decodedPoint_eq_of_isPrefix next.checkpoint.ordered
  rw [x.follow_map_eq legal some (extendIntended? setup x none) fun target reached =>
    (extendIntended?_of_reached joint legal reached).symm]
  exact (PMF.map_comp (decodedPoint setup) _ (extendIntended? setup x none)).symm.trans
    (congrArg (PMF.map (extendIntended? setup x none)) native)

/-- **After a completion, nothing has been sent for the next event.** -/
theorem openPacket_completed {after : EventGraphRuntime.State setup.informationGraph}
    {event : setup.informationGraph.EventId} {choice : Option (OwnAction Player L)}
    {handle : Option (Handle setup.informationGraph)}
    (completes : Completes control.execution.application after event choice handle) :
    openPacket control.execution.network.inputs after.publicView = none := by
  obtain ⟨⟨ready, action, _, member⟩, _, _, _⟩ := completes
  have cut := control.execution.application.config.step_cut event ready action _ member
  refine openPacket_eq_none.mpr fun message input name named opened => ?_
  have opened := (after.publicView_eventReady name).mp opened
  rw [cut] at opened
  have whole := (EventOrder.Cut.mem_complete _ _ ready name)
  rcases stands.input_open input named with completed | open_
  · exact opened.1 (whole.mpr (Or.inr completed))
  · exact opened.1 (whole.mpr (Or.inl
      (setup.informationGraph.sequentialize_ready_unique _ open_ ready)))

end Replayed

/-- A constant image of a law is certain. -/
private theorem map_eq_pure {α β : Type*} {law : PMF α} {f : α → β} {b : β}
    (all : ∀ a ∈ law.support, f a = b) : law.map f = PMF.pure b :=
  (map_congr_on_support law all).trans (PMF.map_const law b)

omit [Fintype Player] in
variable (timeouts leaks) in
/-- The place after a round, given what the round leaves. -/
abbrev roundPlace (x : setup.intendedProtocol.History) (remaining : Nat)
    (execution : (application setup timeouts leaks).Execution)
    (command : (application setup timeouts leaks).Command)
    (next : (application setup timeouts leaks).Execution) :
    Option (setup.intendedProtocol.History × DeliveryRecord setup timeouts leaks) :=
  stand setup timeouts leaks (advanceIntended? setup timeouts leaks x
      (some ⟨remaining + 1, none, execution⟩)
      (some ⟨remaining, command.actor? (application setup timeouts leaks), next⟩))
    (some ⟨remaining, command.actor? (application setup timeouts leaks), next⟩)

omit [Fintype Player] in
/-- When an open event with an owner expires, the owner has failed. -/
theorem expired_defaulted {execution next : (application setup timeouts leaks).Execution}
    {event : setup.informationGraph.EventId} {who : Player}
    (opened : execution.application.publicView.EventReady event)
    (due : execution.application.publicView.Due timeouts event)
    (acts : setup.informationGraph.actor? event = some who)
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      (.application (.expire event))).support) :
    who ∈ next.application.config.defaulted := by
  have inner : (application setup timeouts leaks).environment execution.application
      (.expire event) = PMF.pure (expire timeouts execution.application event).drain :=
    PMF.pure_map _ _
  simp only [ReactiveApplication.Execution.environmentStep, inner, PMF.pure_map] at reached
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
  obtain ⟨ready, failed⟩ := State.expire_failed timeouts execution.application event opened due
  change who ∈ (expire timeouts execution.application event).drain.config.defaulted
  rw [failed, State.drain_defaulted, State.completeFailure_defaulted _ _ _ who acts]
  exact Finset.mem_insert_self _ _

namespace Replayed

variable (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
include stands

/-- What a command that does nothing to the contract leaves. -/
theorem environmentStep_idle (command : EnvironmentCommand setup.informationGraph)
    (inner : (environmentStep timeouts control.execution.application command) =
      PMF.pure control.execution.application)
    {next : (application setup timeouts leaks).Execution}
    (reached : next ∈ (control.execution.environmentStep (application setup timeouts leaks)
      (.application command)).support) :
    next = { control.execution with
      environmentRecall := control.execution.environmentRecall ++
        [⟨control.execution.observeEnvironment (application setup timeouts leaks),
          .application command⟩] } := by
  have still : (application setup timeouts leaks).environment control.execution.application
      command = PMF.pure control.execution.application := by
    refine (congrArg (PMF.map State.drain) inner).trans ?_
    exact (PMF.pure_map _ _).trans (congrArg PMF.pure (State.drain_eq_of_empty _ stands.clear))
  simp only [ReactiveApplication.Execution.environmentStep, still, PMF.pure_map] at reached
  exact (PMF.mem_support_pure_iff _ _).mp reached

/-- What a tick of the clock leaves. -/
theorem environmentStep_clock {next : (application setup timeouts leaks).Execution}
    (reached : next ∈ (control.execution.environmentStep (application setup timeouts leaks)
      (.application .advanceClock)).support) :
    next = { control.execution with
      application := { control.execution.application with
        clock := control.execution.application.clock + 1 }
      environmentRecall := control.execution.environmentRecall ++
        [⟨control.execution.observeEnvironment (application setup timeouts leaks),
          .application .advanceClock⟩] } := by
  have inner : (application setup timeouts leaks).environment control.execution.application
      .advanceClock = PMF.pure { control.execution.application with
        clock := control.execution.application.clock + 1 } := by
    refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
    exact State.drain_eq_of_empty _ stands.clear
  simp only [ReactiveApplication.Execution.environmentStep, inner, PMF.pure_map] at reached
  exact (PMF.mem_support_pure_iff _ _).mp reached

end Replayed

namespace Stands

variable {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
  (stands : Stands setup timeouts leaks bounds horizon scheduler h
    ⟨remaining + 1, none, execution⟩ x point y)
include stands

/-- A round that leaves the contract alone changes the service record only. -/
theorem undisturbed {command : (application setup timeouts leaks).Command}
    {next : (application setup timeouts leaks).Execution}
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      command).support)
    (config : next.application.config = execution.application.config)
    (candidates : next.application.candidates = execution.application.candidates)
    (inputs : next.network.inputs = execution.network.inputs) :
    roundPlace timeouts leaks x remaining execution command next =
      some (y, .of (some ((serviceRecord setup timeouts leaks
      ⟨remaining + 1, none, execution⟩).round command
        (next.observeEnvironment (application setup timeouts leaks)) next.network.leaked))
          y.state) := by
  have moved := stand_undisturbed (before := ⟨remaining + 1, none, execution⟩)
    (after := ⟨remaining, command.actor? (application setup timeouts leaks), next⟩)
    ⟨config, candidates, inputs⟩ (some x)
  rw [Option.bind_some, Option.bind_some, stands.sent, Option.map_some,
    serviceRecord_round (actor := none) reached] at moved
  exact moved

/-- **A round that completes the open event with the packet sent for it** keeps the
program history. -/
theorem completed (wellFormed : setup.WellFormed)
    {command : (application setup timeouts leaks).Command}
    {next : (application setup timeouts leaks).Execution}
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      command).support)
    {message : Message Player (WitnessedPacket setup.informationGraph)}
    (input : message ∈ execution.network.inputs)
    {event : setup.informationGraph.EventId}
    (named : message.payload.call.event? setup.informationGraph = some event)
    {native : EventGraphRuntime.State setup.informationGraph}
    (handled : handle timeouts execution.application ⟨message.id, message.payload.call⟩ =
      some native)
    (drained : next.application = native.drain)
    (inputs : next.network.inputs = execution.network.inputs) :
    roundPlace timeouts leaks x remaining execution command next =
      some (y, .of (some ((serviceRecord setup timeouts leaks
      ⟨remaining + 1, none, execution⟩).round command
        (next.observeEnvironment (application setup timeouts leaks)) next.network.leaked))
          y.state) ∧
      next.application.publicView = execution.application.publicView.complete event
        message.payload.call.handle? (shownStore (shown setup True y.state)) := by
  have completes := completes_of_handle named handled
  have ready := completes.step.choose
  have packet := stands.openPacket_eq input named ready
  have verdict := (countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)
  have acts := verdict.2.1.actor named
  have moved : ahead? setup x (callContent setup execution.application message.payload.call) =
      some y := by
    have sent := stands.sent
    simp only [withSent, sentChoice?, packet, Option.map_some, Option.elim_some] at sent
    exact sent
  obtain ⟨advanced, ends⟩ := stands.advance_eq_ahead
    (after := ⟨remaining, command.actor? (application setup timeouts leaks), next⟩) acts
    completes drained wellFormed
  obtain ⟨same, clear, point, decoded, state⟩ := ends y moved
  have same : next.application = native := same
  have unsent : sentChoice? (setup := setup) (timeouts := timeouts) (leaks := leaks)
      ⟨remaining, command.actor? (application setup timeouts leaks), next⟩ = none := by
    unfold sentChoice?
    change Option.map _ (openPacket next.network.inputs next.application.publicView) = none
    rw [inputs, same, stands.openPacket_completed completes]
    rfl
  constructor
  · unfold roundPlace
    rw [advanced, moved]
    simp only [stand, Option.bind_some, withSent, unsent, Option.elim_none, Option.map_some]
    rw [serviceRecord_round (actor := none) reached]
  · rw [same, state]
    exact completes.publicView clear decoded

/-- **Including a packet.** The packet for the open event completes it in time. Any other
packet is rejected. -/
theorem included (wellFormed : setup.WellFormed) (id : MessageId Player)
    {next : (application setup timeouts leaks).Execution}
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      (.include id)).support) :
    roundPlace timeouts leaks x remaining execution (.include id) next =
      some (y, .of (some ((serviceRecord setup timeouts leaks
        ⟨remaining + 1, none, execution⟩).round (.include id)
          ((serviceRecord setup timeouts leaks ⟨remaining + 1, none, execution⟩).included
            (shown setup (serviceRecord setup timeouts leaks
              ⟨remaining + 1, none, execution⟩).Sent y.state) id) execution.network.leaked))
          y.state) := by
  classical
  have whole := reached
  rw [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
  have same := (PMF.mem_support_pure_iff _ _).mp reached
  unfold ServiceRecord.included
  rw [serviceRecord_network]
  cases found : execution.network.lookup id with
  | none =>
      have still : execution.includePending (application setup timeouts leaks) id = execution := by
        simp [ReactiveApplication.Execution.includePending, MessageNetwork.includePending, found]
      rw [still] at same
      subst same
      exact stands.undisturbed whole rfl rfl rfl
  | some message =>
      have pending : message ∈ execution.network.pending := List.mem_of_find?_eq_some found
      have named_ : message.id = id := by simpa using List.find?_some found
      have input : message ∈ execution.network.inputs := stands.input_of_pending pending
      have valid := ((countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)).1
      have network : (execution.network.includePending id).1 = some message := by
        simp [MessageNetwork.includePending, found]
      have kept : (execution.network.includePending id).2.leaked = execution.network.leaked := by
        simp [MessageNetwork.includePending, found]
      have inputs : (execution.network.includePending id).2.inputs = execution.network.inputs := by
        simp [MessageNetwork.includePending, found]
      have verdict : (application setup timeouts leaks).handle execution.application message =
          (handle timeouts execution.application ⟨message.id, message.payload.call⟩).map
            State.drain := ite_eq_left valid
      dsimp only
      split
      · rename_i event chosen
        obtain ⟨named, conditions⟩ := Option.filter_eq_some_iff.mp chosen
        obtain ⟨opened, timely⟩ := of_decide_eq_true conditions
        have ready := (execution.application.publicView_eventReady event).mp opened
        obtain ⟨native, handled⟩ := stands.handle_isSome input named ready
          ((State.timely_iff timeouts execution.application event).mp timely)
        have included : execution.includePending (application setup timeouts leaks) id =
            { execution with
              network := (execution.network.includePending id).2
              application := native.drain
              receipts := execution.receipts ++ [(id, true)] } := by
          simp only [ReactiveApplication.Execution.includePending, network, verdict, handled,
            Option.map_some, Option.getD_some, Option.isSome_some]
        rw [included] at same
        subst same
        obtain ⟨placed, observed⟩ := stands.completed wellFormed whole input named handled rfl
          inputs
        have sent : (serviceRecord setup timeouts leaks
            ⟨remaining + 1, none, execution⟩).Sent = True := eq_true (by
          change (openPacket _ _).isSome
          exact Option.isSome_iff_exists.mpr ⟨_, stands.openPacket_eq input named ready⟩)
        rw [placed, sent]
        exact congrArg (fun r => some (y, DeliveryRecord.of (some r) y.state))
          (congrArg₂ (ServiceRecord.round _ _)
            (congrArg (fun view => ReactiveApplication.EnvironmentView.mk _ view _) observed) kept)
      · rename_i chosen
        have rejected : handle timeouts execution.application ⟨message.id, message.payload.call⟩ =
            none := by
          cases handled : handle timeouts execution.application
              ⟨message.id, message.payload.call⟩ with
          | none => rfl
          | some native =>
              obtain ⟨event, named, ready, timely⟩ := open_of_handle handled
              have absent := Option.filter_eq_none_iff.mp chosen event named
              exact (absent (decide_eq_true
                ⟨(execution.application.publicView_eventReady event).mpr ready,
                  (State.timely_iff timeouts execution.application event).mpr timely⟩)).elim
        have included : execution.includePending (application setup timeouts leaks) id =
            { execution with
              network := (execution.network.includePending id).2
              receipts := execution.receipts ++ [(id, false)] } := by
          simp only [ReactiveApplication.Execution.includePending, network, verdict, rejected,
            Option.map_none, Option.getD_none, Option.isSome_none]
        rw [included] at same
        subst same
        rw [stands.undisturbed whole rfl rfl inputs]
        exact congrArg (fun r => some (y, DeliveryRecord.of (some r) y.state))
          (congrArg (ServiceRecord.round _ _ _) kept)

/-- **Executing a sample** moves the program, and nothing is sent yet for what comes
next. -/
theorem sampled (wellFormed : setup.WellFormed) {event : setup.informationGraph.EventId}
    (ready : execution.application.config.cut.Ready event)
    (chance : setup.informationGraph.actor? event = none) :
    (execution.environmentStep (application setup timeouts leaks)
        (.application (.executeSample event))).map
      (roundPlace timeouts leaks x remaining execution (.application (.executeSample event))) =
      (y.follow setup.intendedProtocol.noop).map fun z => some (z,
        .of (some ((serviceRecord setup timeouts leaks ⟨remaining + 1, none, execution⟩).round
          (.application (.executeSample event))
          { execution.observeEnvironment (application setup timeouts leaks) with
            application := execution.application.publicView.complete event none
              (shownStore (shown setup True z.state)) }
          execution.network.leaked)) z.state) := by
  have unsent : openPacket execution.network.inputs execution.application.publicView = none :=
    stands.openPacket_sample ready chance
  have stay : x = y := by
    have sent := stands.sent
    simp only [withSent, sentChoice?, unsent, Option.map_none, Option.elim_none,
      Option.some.injEq] at sent
    exact sent
  subst stay
  obtain ⟨action, law⟩ := execution.application.executeSample_step event ready chance
  obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler stands.trace
      ⟨remaining + 1, none, execution⟩ rfl
  have legal : setup.intendedProtocol.Legal x.state setup.intendedProtocol.noop :=
    setup.intendedProtocol.noop_isLegal (stands.isChance ready chance).1
      (stands.isChance ready chance).2
  have joint : actingJoint setup x.state none = setup.intendedProtocol.noop := by
    rw [stands.state]
    funext who
    exact ite_self _
  -- The place after the sample, as a function of the drawn configuration.
  let record : setup.intendedProtocol.History → Option (setup.intendedProtocol.History ×
      DeliveryRecord setup timeouts leaks) := fun z => some (z,
    .of (some ((serviceRecord setup timeouts leaks ⟨remaining + 1, none, execution⟩).round
      (.application (.executeSample event))
      { execution.observeEnvironment (application setup timeouts leaks) with
        application := execution.application.publicView.complete event none
          (shownStore (shown setup True z.state)) }
      execution.network.leaked)) z.state)
  let drawn : setup.informationGraph.Config → (application setup timeouts leaks).Execution :=
    fun config => { execution with
      application := State.drain { execution.application with
        config
        activatedAt := State.refreshActivated config execution.application.clock
          execution.application.activatedAt }
      environmentRecall := execution.environmentRecall ++
        [⟨execution.observeEnvironment (application setup timeouts leaks),
          .application (.executeSample event)⟩] }
  have steps : execution.environmentStep (application setup timeouts leaks)
      (.application (.executeSample event)) =
        (execution.application.config.step event ready action).map drawn := by
    have inner : (application setup timeouts leaks).environment execution.application
        (.executeSample event) = (executeSample execution.application event).map State.drain :=
      rfl
    simp only [ReactiveApplication.Execution.environmentStep, inner, law, PMF.map_comp]
    rfl
  have extended := stands.sample_law ready chance action
  rw [steps, PMF.map_comp]
  calc _ = ((execution.application.config.step event ready action).map fun config =>
          extendIntended? setup x none (decodedPoint setup config)).map
            (fun found => found.bind record) := by
        rw [PMF.map_comp]
        refine map_congr_on_support _ fun config member => ?_
        let native : EventGraphRuntime.State setup.informationGraph :=
          { execution.application with
            config
            activatedAt := State.refreshActivated config execution.application.clock
              execution.application.activatedAt }
        have completes : Completes execution.application native event none none :=
          ⟨⟨ready, action, decodeEventAction_chance chance action, member⟩, rfl, rfl, rfl⟩
        obtain ⟨here, next, hereEq, nextEq, reached⟩ :=
          decodedPoint_step residual event ready action config member
        obtain rfl := Option.some.inj (hereEq.symm.trans stands.decoded)
        rw [decodeEventAction_chance chance] at reached
        have target : (some next : setup.ProtocolState) ∈
            (setup.intendedProtocol.step x.state ⟨_, legal⟩).support := by
          change _ ∈ (setup.protocolStep x.state setup.intendedProtocol.noop).support
          rw [← joint, stands.state, protocolStep_actingJoint]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, rfl⟩
        have clear : native.config.defaulted = ∅ := defaulted_eq_empty_of_decodedIntended nextEq
          (intended_of_history wellFormed (x.extend legal target).trace next rfl)
        have quiet : native.drain = native := native.drain_eq_of_empty clear
        obtain ⟨completion, appended, decision⟩ := history_of_step
          (setup := setup) (fun who owns => by rw [chance] at owns; cases owns) member
        rw [decodeEventAction_chance chance] at decision
        have member' : drawn config ∈ (execution.environmentStep (application setup timeouts leaks)
            (.application (.executeSample event))).support := by
          rw [steps]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨config, member, rfl⟩
        have same : (drawn config).application = native := quiet
        have advanced := advanceIntended?_single (x := x)
          (before := ⟨remaining + 1, none, execution⟩)
          (after := (⟨remaining, none, drawn config⟩ : (application setup timeouts leaks).Control))
          (completion := completion) (by
            change (drawn config).application.config.history = _
            rw [same]
            exact appended)
        have afterwards : decodedPoint setup (drawn config).application.config = some next := by
          rw [same]
          exact nextEq
        have extends_ := extendIntended?_of_reached joint legal target
        rw [decision, afterwards, extends_] at advanced
        have quiet : sentChoice? (⟨remaining, none, drawn config⟩ :
            (application setup timeouts leaks).Control) = none := by
          unfold sentChoice?
          change Option.map _ (openPacket execution.network.inputs
            (drawn config).application.publicView) = none
          rw [same, stands.openPacket_completed completes]
          rfl
        have observed : (drawn config).observeEnvironment (application setup timeouts leaks) =
            { execution.observeEnvironment (application setup timeouts leaks) with
              application := execution.application.publicView.complete event none
                (shownStore (shown setup True (some next))) } :=
          congrArg (fun view => ReactiveApplication.EnvironmentView.mk _ view _)
            ((congrArg State.publicView same).trans (completes.publicView clear nextEq))
        have recorded := serviceRecord_round (remaining := remaining) (actor := none) member'
        change stand setup timeouts leaks (advanceIntended? setup timeouts leaks x _
          (some ⟨remaining, none, drawn config⟩)) (some ⟨remaining, none, drawn config⟩) =
          (extendIntended? setup x none (decodedPoint setup config)).bind record
        rw [advanced, nextEq, extends_]
        simp only [stand, Option.bind_some, withSent, quiet, Option.elim_none, Option.map_some]
        refine congrArg (fun r => some (_, DeliveryRecord.of (some r) _)) ?_
        refine recorded.trans ?_
        rw [observed]
        rfl
    _ = _ := by
        rw [extended, PMF.map_comp]
        rfl

/-- A command that does nothing to the contract. -/
theorem idle (command : EnvironmentCommand setup.informationGraph)
    (inner : (environmentStep timeouts execution.application command) =
      PMF.pure execution.application) :
    (execution.environmentStep (application setup timeouts leaks) (.application command)).map
        (roundPlace timeouts leaks x remaining execution (.application command)) =
      PMF.pure (some (y, .of (some ((serviceRecord setup timeouts leaks
        ⟨remaining + 1, none, execution⟩).round (.application command)
          (execution.observeEnvironment (application setup timeouts leaks))
          execution.network.leaked)) y.state)) := by
  refine map_eq_pure fun next reached => ?_
  have whole := reached
  obtain rfl := stands.environmentStep_idle command inner reached
  exact stands.undisturbed whole rfl rfl rfl

/-- **A scheduler round is a passage of the service record.** -/
theorem round_law (wellFormed : setup.WellFormed)
    (command : (application setup timeouts leaks).Command)
    (ends : ∀ event who, command = .application (.expire event) →
      execution.application.publicView.EventReady event →
      execution.application.publicView.Due timeouts event →
      setup.informationGraph.actor? event = some who →
        ∀ next ∈ (execution.environmentStep (application setup timeouts leaks) command).support,
          roundPlace timeouts leaks x remaining execution command next = none) :
    (execution.environmentStep (application setup timeouts leaks) command).map
        (roundPlace timeouts leaks x remaining execution command) =
      ((serviceRecord setup timeouts leaks ⟨remaining + 1, none, execution⟩).passage
        (shown setup (serviceRecord setup timeouts leaks
          ⟨remaining + 1, none, execution⟩).Sent y.state) command).bind
            fun p => p.arrive y (y.follow setup.intendedProtocol.noop) := by
  cases command with
  | wait =>
      unfold ServiceRecord.passage
      dsimp only
      rw [PMF.pure_bind]
      refine map_eq_pure fun next reached => ?_
      have whole := reached
      rw [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
      exact stands.undisturbed whole rfl rfl rfl
  | activate who =>
      unfold ServiceRecord.passage
      dsimp only
      rw [ReactiveApplication.Execution.activation_samples, PMF.map_comp, PMF.bind_map,
        ← PMF.bind_pure_comp]
      refine bind_congr_on_support _ fun selected member => congrArg PMF.pure ?_
      refine stands.undisturbed ?_ rfl rfl rfl
      rw [ReactiveApplication.Execution.activation_samples]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨selected, member, rfl⟩
  | «include» id =>
      unfold ServiceRecord.passage
      dsimp only
      rw [PMF.pure_bind]
      exact map_eq_pure fun next reached => stands.included wellFormed id reached
  | application command =>
      cases command with
      | advanceClock =>
          unfold ServiceRecord.passage
          dsimp only
          rw [PMF.pure_bind]
          refine map_eq_pure fun next reached => ?_
          have whole := reached
          obtain rfl := stands.environmentStep_clock reached
          exact stands.undisturbed whole rfl rfl rfl
      | expire event =>
          unfold ServiceRecord.passage
          dsimp only
          rw [PMF.pure_bind]
          split
          · rename_i failing
            obtain ⟨opened, due, owned⟩ := failing
            obtain ⟨who, acts⟩ := Option.isSome_iff_exists.mp owned
            exact map_eq_pure (ends event who rfl opened due acts)
          · rename_i still
            exact stands.idle _ (congrArg PMF.pure
              (State.expire_still timeouts execution.application event still))
      | executeSample event =>
          unfold ServiceRecord.passage
          dsimp only
          rw [PMF.pure_bind]
          split
          · rename_i samples
            exact stands.sampled wellFormed
              ((execution.application.publicView_eventReady event).mp samples.1) samples.2
          · rename_i still
            exact stands.idle _ (State.executeSample_still execution.application event still)

end Stands

end Vegas
