module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Recall.MessageReadout
public import Vegas.Game.OnePacket.Delivery.Acceptance
public import Vegas.Game.OnePacket.Delivery.Passages
public import Vegas.Game.OnePacket.History.OwnerSettled

@[expose] public section

/-! # Builder rounds move the delivery record

At a history that stands somewhere, a builder round of the one-packet game changes the
place as `Vegas.RunRecord.passage` says (`Vegas.Stands.round_law`). Most commands
leave the contract alone. The others are:

* including the packet for the open event in time, which completes the event with the
  choice that the program has already made (`Vegas.Stands.included`);
* letting the open event expire, which completes the event as if its player had left the
  program (`Vegas.Stands.expired`), or fails if the program does not offer that;
* executing a sample, which the program does too, with the same law
  (`Vegas.Stands.sampled`).

Every completion leads to the point that the program reaches, with nothing sent yet for what comes
next (`Vegas.Replayed.completed`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {h : (onePacketProtocol setup deadlines leaks bounds horizon builder).History}
  {control : (application setup deadlines leaks).Control}
  {x y : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}

variable (O) in
/-- The history stands at the program history `y`, and its completed events replay to `x`. -/
structure Stands (h : (onePacketProtocol setup deadlines leaks bounds horizon builder).History)
    (control : (application setup deadlines leaks).Control)
    (x : (setup.offeredProtocol omits).History) (point : ProtocolState setup.program)
    (y : (setup.offeredProtocol omits).History) : Prop extends Replayed h control x point where
  placed : place O h = some (y, deliveryRecord setup deadlines leaks (some control))

/-- The choice already sent for the open event leads from `x` to `y`. -/
theorem Stands.sent (stands : Stands O h control x point y) :
    withSent O x (some control) = some y := by
  have found := History.read_of_readAll stands.placed
  rw [stands.current, stand_of_played stands.orderly stands.played] at found
  obtain ⟨_, sent, same⟩ := Option.map_eq_some_iff.mp found
  cases same
  exact sent

/-- If a state stands somewhere, then its completed events replay. -/
theorem stand_eq_some (current : h.state = some control) {d : DeliveryRecord setup deadlines leaks}
    (found : stand O (some control) = some (y, d)) :
    d = deliveryRecord setup deadlines leaks (some control) ∧
      ∃ x point, Replayed h control x point ∧ withSent O x (some control) = some y := by
  unfold stand at found
  split at found
  · rename_i orderly
    obtain ⟨z, moved, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    obtain ⟨x, replay, sent⟩ := Option.bind_eq_some_iff.mp moved
    obtain ⟨point, stands⟩ := replayed_of_played (O := O) current orderly
      ((historyAt?_eq_some setup.offered_state_injective).mp replay)
    exact ⟨rfl, x, point, stands, sent⟩
  · cases found

theorem place_eq_some (current : h.state = some control) {d : DeliveryRecord setup deadlines leaks}
    (placed : place O h = some (y, d)) :
    d = deliveryRecord setup deadlines leaks (some control) ∧
      ∃ x point, Stands O h control x point y := by
  obtain ⟨rfl, x, point, stands, _⟩ :=
    stand_eq_some current (current ▸ History.read_of_readAll placed)
  exact ⟨rfl, x, point, stands, placed⟩

omit [Fintype Player] in
/-- If nobody may omit an action, then a state stands nowhere once somebody has failed. -/
theorem stand_eq_none_of_disqualified (O : ProgramOutline setup false)
    (decoded : decodedPoint setup control.execution.application.config = some point) {who : Player}
    (failed : who ∈ control.execution.application.config.disqualified) :
    stand O (some control) = none := by
  unfold stand
  split
  · rw [Option.map_eq_none_iff, Option.bind_eq_none_iff]
    intro x found
    have played := (historyAt?_eq_some setup.offered_state_injective).mp found
    exact (ProtocolState.not_disqualified_of_regular who _ point (setup.regular_of_history
      O.wellFormed x.trace point (played.trans decoded))
        ((mem_disqualified_of_decoded decoded).mpr failed)).elim
  · rfl

omit [Fintype Player] in
/-- **The public view after a completion** depends on what the public observes at the program
point reached, and not on hidden values. -/
theorem Completes.publicView {state onLedger : Ledger.State setup.programOrderGraph}
    {event : setup.programOrderGraph.EventId} {choice : Option (OwnAction Player L)}
    {handle : Option (Handle setup.programOrderGraph)}
    (completes : Completes state onLedger event choice handle)
    {inputs : setup.programOrderGraph.Inputs} (invariant : state.Invariant inputs)
    (decoded : decodedPoint setup onLedger.drain.config = some point) :
    onLedger.drain.publicView = .justOpened (pointObservation setup point)
      (state.publicView.accept event handle) state.publicView.clock := by
  obtain ⟨⟨ready, action, _, member⟩, clock, activated, accepted⟩ := completes
  have alone : ∀ (config : setup.programOrderGraph.Config) {event other},
      config.cut.Ready event → config.cut.Ready other → event = other :=
    fun config => setup.programOrderGraph.sequentialize_ready_unique config.cut
  have after := (invariant.refreshStep event ready action _ member).copy (after := onLedger) rfl
    clock activated
  have renewed := State.renewed_of_step alone invariant ready member
    (activated.trans (by rw [clock]))
  obtain ⟨accepted', _, clock'⟩ := onLedger.drain_tables
  rw [(renewed.drain alone after).publicView,
    publicObserve_eq_of_decoded after.drain.reachable decoded, accepted', clock', accepted, clock]
  rfl

omit [Fintype Player] in
/-- The record when the contract reaches the program, given the point. -/
theorem reaching_of_state
    {r : setup.programOrderGraph.PublicObservation → RunRecord setup deadlines leaks}
    (state : y.state = some point) :
    reaching r y = ⟨some (r (pointObservation setup point)), toOpen setup point⟩ := by
  simp only [reaching, shown, state, Option.map_some, Option.bind_some]

namespace Ends

variable (ends : Ends h control)
include ends

/-- A pending packet has been submitted. -/
theorem input_of_pending {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (pending : message ∈ control.execution.network.pending) :
    message ∈ control.execution.network.inputs := by
  obtain ⟨entry, member, _, _, emitted, _⟩ := ends.facts.provenance.pending message pending
  have output : message ∈ (application setup deadlines leaks).outputs
      (control.execution.logs message.sender) := List.mem_filterMap.mpr ⟨entry, member, emitted⟩
  rw [← ends.facts.inputs message.sender] at output
  exact (List.mem_filter.mp output).1

/-- The packet for the open event is the only one that names a ready event. -/
theorem openPacket_eq {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.programOrderGraph.EventId}
    (named : message.payload.packet.event? setup.programOrderGraph = some event)
    (ready : control.execution.application.config.cut.Ready event) :
    openPacket control.execution.network.inputs control.execution.application.publicView =
      some message := by
  have opened := (control.execution.application.publicView_eventReady event).mpr ready
  cases first : openPacket control.execution.network.inputs
      control.execution.application.publicView with
  | none => exact (openPacket_eq_none.mp first message input event named opened).elim
  | some other =>
      obtain ⟨member, name, otherNamed, otherReady⟩ := openPacket_names first
      have same := setup.programOrderGraph.sequentialize_ready_unique _
        ((control.execution.application.publicView_eventReady name).mp otherReady) ready
      subst same
      rw [ends.input_unique member input otherNamed named]

/-- Nobody sends a packet for a sample. -/
theorem openPacket_sample {event : setup.programOrderGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event)
    (chance : setup.programOrderGraph.actor? event = none) :
    openPacket control.execution.network.inputs control.execution.application.publicView =
      none := by
  refine openPacket_eq_none.mpr fun message input name named opened => ?_
  have same := setup.programOrderGraph.sequentialize_ready_unique _
    ((control.execution.application.publicView_eventReady name).mp opened) ready
  subst same
  have verdict := (countPermits_eq_true_iff _ _).mp (ends.clean.2 message input)
  have owned := verdict.2.1.actor named
  rw [chance] at owned
  cases owned

end Ends

namespace Replayed

variable (stands : Replayed h control x point)
include stands

/-- The program draws by itself where a sample is open. -/
theorem isChance {event : setup.programOrderGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event)
    (chance : setup.programOrderGraph.actor? event = none) :
    (setup.offeredProtocol omits).IsChance x.state := by
  rw [stands.state]
  refine ⟨decodedPoint_not_terminal ready stands.decoded, fun who acts => ?_⟩
  have acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) =
      some who := acts
  rw [decodedPoint_actor who ready stands.decoded, chance] at acting
  cases acting

/-- **The contract draws a sample with the program's law.** -/
theorem sample_law {event : setup.programOrderGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event)
    (chance : setup.programOrderGraph.actor? event = none)
    (action : setup.programOrderGraph.Action event) :
    (control.execution.application.config.step event ready action).map
        (fun config => (setup.offeredProtocol omits).historyAt? (decodedPoint setup config)) =
      (x.follow (setup.offeredProtocol omits).noop).map some := by
  obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu deadlines leaks) horizon builder stands.trace control rfl
  have here := Option.some.inj ((decodedPoint_eq residual).symm.trans stands.decoded)
  have still := stands.isChance ready chance
  have onLedger : (control.execution.application.config.step event ready action).map
      (decodedPoint setup) = setup.protocolStep x.state (setup.offeredProtocol omits).noop := by
    have law := residual.step_distribution event ready action
    rw [here, decodeEventAction_chance chance] at law
    rw [stands.state]
    refine (map_congr_on_support _ fun config member => ?_).trans law
    obtain ⟨next, _⟩ := residual.step event ready action config member
    exact decodedPoint_eq_of_isPrefix next.reads.checkpoint.ordered
  rw [x.follow_map_some setup.offered_state_injective
    ((setup.offeredProtocol omits).noop_isLegal still.1 still.2)]
  exact (PMF.map_comp (decodedPoint setup) _ (setup.offeredProtocol omits).historyAt?).symm.trans
    (congrArg (PMF.map (setup.offeredProtocol omits).historyAt?) onLedger)

/-- **After a completion, nothing has been sent for the next event.** -/
theorem openPacket_completed {onLedger : Ledger.State setup.programOrderGraph}
    {event : setup.programOrderGraph.EventId} {choice : Option (OwnAction Player L)}
    {handle : Option (Handle setup.programOrderGraph)}
    (completes : Completes control.execution.application onLedger event choice handle) :
    openPacket control.execution.network.inputs onLedger.drain.publicView = none := by
  obtain ⟨⟨ready, action, _, member⟩, _, _, _⟩ := completes
  have cut := control.execution.application.config.step_cut event ready action _ member
  refine openPacket_eq_none.mpr fun message input name named opened => ?_
  refine ((onLedger.drain.publicView_eventReady name).mp opened).1
    (onLedger.drainFuel_completed_subset _ ?_)
  rw [cut]
  exact (EventOrder.Cut.mem_complete _ _ ready name).mpr
    ((stands.input_open input named).symm.imp_left fun open_ =>
      setup.programOrderGraph.sequentialize_ready_unique _ open_ ready)

end Replayed

/-- A constant image of a law is certain. -/
private theorem map_eq_pure {α β : Type*} {law : PMF α} {f : α → β} {b : β}
    (all : ∀ a ∈ law.support, f a = b) : law.map f = PMF.pure b :=
  (map_congr_on_support law all).trans (PMF.map_const law b)

omit [Fintype Player] in
variable (O) in
/-- The place after a round, given what the round leaves. -/
abbrev roundPlace (remaining : Nat) (command : (application setup deadlines leaks).Command)
    (next : (application setup deadlines leaks).Execution) :
    Option ((setup.offeredProtocol omits).History × DeliveryRecord setup deadlines leaks) :=
  stand O (some ⟨remaining, command.actor? (application setup deadlines leaks), next⟩)

omit [Fintype Player] in
/-- Nobody sends anything in a builder round. -/
theorem Orderly.round {remaining : Nat} {actor : Option Player}
    {execution next : (application setup deadlines leaks).Execution}
    {command : (application setup deadlines leaks).Command}
    (orderly : Orderly setup deadlines leaks (some ⟨remaining + 1, actor, execution⟩))
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      command).support) :
    Orderly setup deadlines leaks
      (some ⟨remaining, command.actor? (application setup deadlines leaks), next⟩) := by
  rintro _ ⟨⟩
  rw [runRecord_round (actor := actor) reached]
  exact orderly (runRecord setup deadlines leaks ⟨remaining + 1, actor, execution⟩) rfl

omit [Fintype Player] in
/-- What the expiry of an open event leaves. -/
theorem environmentStep_expire {execution next : (application setup deadlines leaks).Execution}
    {event : setup.programOrderGraph.EventId}
    (opened : execution.application.publicView.EventReady event)
    (due : execution.application.publicView.Due deadlines event)
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      (.application (.expire event))).support) :
    ∃ ready, next = { execution with
      application := (execution.application.completeFailure event ready).drain
      environmentRecall := execution.environmentRecall ++
        [⟨execution.observeEnvironment (application setup deadlines leaks),
          .application (.expire event)⟩] } := by
  obtain ⟨ready, failed⟩ := State.expire_failed deadlines execution.application event opened due
  have inner : (application setup deadlines leaks).environment execution.application
      (.expire event) =
        PMF.pure (execution.application.completeFailure event ready).drain := by
    rw [← failed]
    exact PMF.pure_map _ _
  simp only [ReactiveApplication.Execution.environmentStep, inner, PMF.pure_map] at reached
  exact ⟨ready, (PMF.mem_support_pure_iff _ _).mp reached⟩

omit [Fintype Player] in
/-- When an open event with an owner expires, the owner has failed. -/
theorem expired_disqualified {execution next : (application setup deadlines leaks).Execution}
    {event : setup.programOrderGraph.EventId} {who : Player}
    (opened : execution.application.publicView.EventReady event)
    (due : execution.application.publicView.Due deadlines event)
    (acts : setup.programOrderGraph.actor? event = some who)
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      (.application (.expire event))).support) :
    who ∈ next.application.config.disqualified := by
  obtain ⟨ready, rfl⟩ := environmentStep_expire opened due reached
  change who ∈ (execution.application.completeFailure event ready).drain.config.disqualified
  rw [State.drain_disqualified, State.completeFailure_disqualified _ _ _ who acts]
  exact Finset.mem_insert_self _ _

namespace Ends

variable (ends : Ends h control)
include ends

/-- What a command that does nothing to the contract leaves. -/
theorem environmentStep_idle (command : EnvironmentCommand setup.programOrderGraph)
    (inner : (environmentStep deadlines control.execution.application command) =
      PMF.pure control.execution.application)
    {next : (application setup deadlines leaks).Execution}
    (reached : next ∈ (control.execution.environmentStep (application setup deadlines leaks)
      (.application command)).support) :
    next = { control.execution with
      environmentRecall := control.execution.environmentRecall ++
        [⟨control.execution.observeEnvironment (application setup deadlines leaks),
          .application command⟩] } := by
  have still : (application setup deadlines leaks).environment control.execution.application
      command = PMF.pure control.execution.application := by
    refine (congrArg (PMF.map State.drain) inner).trans ?_
    exact (PMF.pure_map _ _).trans
      (congrArg PMF.pure (State.drain_eq_of_clear _ ends.facts.quiescent))
  simp only [ReactiveApplication.Execution.environmentStep, still, PMF.pure_map] at reached
  exact (PMF.mem_support_pure_iff _ _).mp reached

/-- What a tick of the clock leaves. -/
theorem environmentStep_clock {next : (application setup deadlines leaks).Execution}
    (reached : next ∈ (control.execution.environmentStep (application setup deadlines leaks)
      (.application .advanceClock)).support) :
    next = { control.execution with
      application := { control.execution.application with
        clock := control.execution.application.clock + 1 }
      environmentRecall := control.execution.environmentRecall ++
        [⟨control.execution.observeEnvironment (application setup deadlines leaks),
          .application .advanceClock⟩] } := by
  have inner : (application setup deadlines leaks).environment control.execution.application
      .advanceClock = PMF.pure { control.execution.application with
        clock := control.execution.application.clock + 1 } := by
    refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
    exact State.drain_eq_of_clear _ ends.facts.quiescent
  simp only [ReactiveApplication.Execution.environmentStep, inner, PMF.pure_map] at reached
  exact (PMF.mem_support_pure_iff _ _).mp reached

end Ends

/-- **A round that completes the open event** leads to the point that the program reaches. Nothing
has been sent yet for what comes next. -/
theorem Replayed.completed {remaining : Nat}
    {execution : (application setup deadlines leaks).Execution}
    (stands : Replayed h ⟨remaining + 1, none, execution⟩ x point)
    {command : (application setup deadlines leaks).Command}
    {next : (application setup deadlines leaks).Execution}
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      command).support)
    {event : setup.programOrderGraph.EventId} {choice : Option (OwnAction Player L)}
    {handle : Option (Handle setup.programOrderGraph)}
    {onLedger : Ledger.State setup.programOrderGraph}
    (completes : Completes execution.application onLedger event choice handle)
    (drained : next.application = onLedger.drain)
    (inputs : next.network.inputs = execution.network.inputs)
    (leaked : next.network.leaked = execution.network.leaked)
    (state : y.state = decodedPoint setup onLedger.drain.config) :
    roundPlace O remaining command next =
      some (y, reaching ((runRecord setup deadlines leaks
        ⟨remaining + 1, none, execution⟩).completing command next.network.publicView
          (execution.application.publicView.accept event handle) next.receipts) y) := by
  have unsent : sentChoice? (setup := setup) (deadlines := deadlines) (leaks := leaks)
      ⟨remaining, command.actor? (application setup deadlines leaks), next⟩ = none := by
    unfold sentChoice?
    change Option.map _ (openPacket next.network.inputs next.application.publicView) = none
    rw [inputs, drained, stands.openPacket_completed completes]
    rfl
  obtain ⟨point', decoded⟩ : ∃ point, decodedPoint setup onLedger.drain.config = some point := by
    obtain ⟨⟨ready, action, _, member⟩, _, _, _⟩ := completes
    obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
      (bounds.onePacketMenu deadlines leaks) horizon builder stands.trace
        ⟨remaining + 1, none, execution⟩ rfl
    obtain ⟨after, _⟩ := residual.step event ready action onLedger.config member
    obtain ⟨_, ⟨residual⟩⟩ := after.exists_drain
    exact ⟨_, decodedPoint_eq residual⟩
  have played : y.state = ledgerDecodedState setup deadlines leaks
      (some ⟨remaining, command.actor? (application setup deadlines leaks), next⟩) :=
    state.trans (congrArg (fun onLedger => decodedPoint setup onLedger.config) drained).symm
  obtain ⟨_, invariant⟩ := invariant_of_trace stands.rawTrace
  have view := (congrArg State.publicView drained).trans (completes.publicView invariant decoded)
  rw [roundPlace, stand_of_played (stands.orderly.round reached) played, withSent, unsent,
    Option.elim_none, Option.map_some, reaching_of_state (state.trans decoded)]
  refine congrArg (fun r => some (y, r)) (DeliveryRecord.ext (congrArg some ?_)
    (congrArg (Option.bind · (toOpen setup)) (played.symm.trans (state.trans decoded))))
  refine (runRecord_round (actor := none) reached).trans ?_
  unfold RunRecord.completing
  rw [leaked]
  exact congrArg (fun view => RunRecord.round _ _ (ReactiveApplication.EnvironmentView.mk _
    view _) _) view


namespace Stands

omit [Fintype Player] in
/-- As long as nothing is sent for the open event, the contract has reached the program. -/
theorem eq_of_unsent (sent : withSent O x (some control) = some y)
    (unsent : openPacket control.execution.network.inputs
      control.execution.application.publicView = none) : x = y := by
  simp only [withSent, sentChoice?, unsent, Option.map_none, Option.elim_none,
    Option.some.injEq] at sent
  exact sent

omit [Fintype Player] in
/-- What was sent for the open event moved the program ahead. -/
theorem ahead_of_sent (sent : withSent O x (some control) = some y)
    {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (packet : openPacket control.execution.network.inputs
      control.execution.application.publicView = some message) :
    ahead? O x (packetContent setup control.execution.application.bindingResult
      message.payload.packet) = some y := by
  simpa only [withSent, sentChoice?, packet, Option.map_some, Option.elim_some] using sent

variable {remaining : Nat} {execution : (application setup deadlines leaks).Execution}
  (stands : Stands O h ⟨remaining + 1, none, execution⟩ x point y)
include stands

/-- A round that leaves the contract alone changes the run record only. -/
theorem undisturbed {command : (application setup deadlines leaks).Command}
    {next : (application setup deadlines leaks).Execution}
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      command).support)
    (config : next.application.config = execution.application.config)
    (candidates : next.application.candidates = execution.application.candidates)
    (inputs : next.network.inputs = execution.network.inputs) :
    roundPlace O remaining command next =
      some (y, ⟨some ((runRecord setup deadlines leaks
        ⟨remaining + 1, none, execution⟩).round command
          (next.observeEnvironment (application setup deadlines leaks)) next.network.leaked),
        toOpen setup point⟩) := by
  rw [← runRecord_round (actor := none) reached]
  exact stands.stand_undisturbed stands.sent ⟨config, candidates, inputs⟩
    (stands.orderly.round reached)

/-- **Including a packet.** The packet for the open event completes it in time. Any other
packet is rejected. -/
theorem included (id : MessageId Player)
    {next : (application setup deadlines leaks).Execution}
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      (.include id)).support) :
    ((runRecord setup deadlines leaks ⟨remaining + 1, none, execution⟩).including
        (toOpen setup point) id).arrive y (O.outline.advance y (setup.offeredProtocol omits).noop) =
      PMF.pure (roundPlace O remaining (.include id) next) := by
  classical
  have whole := reached
  rw [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
  have same := (PMF.mem_support_pure_iff _ _).mp reached
  unfold RunRecord.including
  rw [runRecord_network]
  cases found : execution.network.lookup id with
  | none =>
      have still : execution.includePending (application setup deadlines leaks) id = execution := by
        simp [ReactiveApplication.Execution.includePending, MessageNetwork.includePending, found]
      rw [still] at same
      subst same
      rw [stands.undisturbed whole rfl rfl rfl]
      rfl
  | some message =>
      have pending : message ∈ execution.network.pending := List.mem_of_find?_eq_some found
      have named_ : message.id = id := by simpa using List.find?_some found
      have input : message ∈ execution.network.inputs := stands.input_of_pending pending
      obtain ⟨valid, correct, _⟩ := (countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)
      have network : (execution.network.includePending id).1 = some message := by
        simp [MessageNetwork.includePending, found]
      have kept : (execution.network.includePending id).2.leaked = execution.network.leaked := by
        simp [MessageNetwork.includePending, found]
      have inputs : (execution.network.includePending id).2.inputs = execution.network.inputs := by
        simp [MessageNetwork.includePending, found]
      have verdict : (application setup deadlines leaks).handle execution.application message =
          (handle deadlines execution.application ⟨message.id, message.payload.packet⟩).map
            State.drain := ite_eq_left valid
      dsimp only
      split
      · rename_i event chosen
        obtain ⟨named, conditions⟩ := Option.filter_eq_some_iff.mp chosen
        obtain ⟨opened, meets⟩ := of_decide_eq_true conditions
        have ready := (execution.application.publicView_eventReady event).mp opened
        obtain ⟨onLedger, handled⟩ := stands.handle_isSome input named ready
          ((State.timely_iff deadlines execution.application event).mp meets)
        have included : execution.includePending (application setup deadlines leaks) id =
            { execution with
              network := (execution.network.includePending id).2
              application := onLedger.drain
              receipts := execution.receipts ++ [(id, true)] } := by
          simp only [ReactiveApplication.Execution.includePending, network, verdict, handled,
            Option.map_some, Option.getD_some, Option.isSome_some]
        rw [included] at same
        subst same
        have completes := completes_of_handle named handled
        rw [stands.completed whole completes rfl inputs kept (stands.completes_ahead
          (correct.actor named) completes (ahead_of_sent stands.sent
            (stands.openPacket_eq input named ready)))]
        rfl
      · rename_i chosen
        have rejected : handle deadlines execution.application
          ⟨message.id, message.payload.packet⟩ =
            none := by
          cases handled : handle deadlines execution.application
              ⟨message.id, message.payload.packet⟩ with
          | none => rfl
          | some onLedger =>
              obtain ⟨event, named, ready, meets⟩ := open_of_handle handled
              have absent := Option.filter_eq_none_iff.mp chosen event named
              exact (absent (decide_eq_true
                ⟨(execution.application.publicView_eventReady event).mpr ready,
                  (State.timely_iff deadlines execution.application event).mpr meets⟩)).elim
        have included : execution.includePending (application setup deadlines leaks) id =
            { execution with
              network := (execution.network.includePending id).2
              receipts := execution.receipts ++ [(id, false)] } := by
          simp only [ReactiveApplication.Execution.includePending, network, verdict, rejected,
            Option.map_none, Option.getD_none, Option.isSome_none]
        rw [included] at same
        subst same
        rw [stands.undisturbed whole rfl rfl inputs]
        exact congrArg (fun leaked => PMF.pure (some (y, DeliveryRecord.mk (some
          (RunRecord.round _ _ _ leaked)) _))) kept.symm

/-- **Letting the open event expire** completes it as if its player had left the program before it
sent anything. If the program does not offer that, then the history stands nowhere. -/
theorem expired {event : setup.programOrderGraph.EventId}
    (opened : execution.application.publicView.EventReady event)
    (due : execution.application.publicView.Due deadlines event) {who : Player}
    (owned : setup.programOrderGraph.actor? event = some who)
    {next : (application setup deadlines leaks).Execution}
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      (.application (.expire event))).support) :
    roundPlace O remaining (.application (.expire event)) next =
      if omits then some (O.left x, reaching ((runRecord setup deadlines leaks
        ⟨remaining + 1, none, execution⟩).completing (.application (.expire event))
          execution.network.publicView execution.application.publicView.accepted
            execution.receipts) (O.left x))
      else none := by
  obtain ⟨ready, rfl⟩ := environmentStep_expire opened due reached
  obtain ⟨_, _, completes⟩ := completes_of_failure execution.application ready owned
  split
  · rename_i may
    exact stands.completed reached completes rfl rfl rfl (stands.expires_left may ready owned)
  · rename_i never
    obtain rfl := Bool.eq_false_iff.mpr never
    obtain ⟨⟨_, action, _, member⟩, _, _, _⟩ := completes
    obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
      (bounds.onePacketMenu deadlines leaks) horizon builder stands.trace
        ⟨remaining + 1, none, execution⟩ rfl
    obtain ⟨after, _⟩ := residual.step event ready action _ member
    obtain ⟨_, ⟨residual⟩⟩ := after.exists_drain
    refine stand_eq_none_of_disqualified O (decodedPoint_eq residual) (who := who) ?_
    change who ∈ (execution.application.completeFailure event ready).drain.config.disqualified
    rw [State.drain_disqualified, State.completeFailure_disqualified _ _ _ who owned]
    exact Finset.mem_insert_self _ _

open Classical in
/-- What is known of the contract tells where the program was before the open event. -/
theorem before_eq : (if (runRecord setup deadlines leaks ⟨remaining + 1, none, execution⟩).Sent
    then O.before y else y) = x := by
  cases packet : openPacket execution.network.inputs execution.application.publicView with
  | none =>
      have unsent : ¬ (runRecord setup deadlines leaks
          ⟨remaining + 1, none, execution⟩).Sent := by
        intro sent
        cases (congrArg Option.isSome packet).symm.trans sent
      rw [ite_eq_right unsent]
      exact (eq_of_unsent stands.sent packet).symm
  | some message =>
      have sent : (runRecord setup deadlines leaks ⟨remaining + 1, none, execution⟩).Sent :=
        congrArg Option.isSome packet
      rw [ite_eq_left sent]
      exact O.before_eq stands.rests (moves_of_ahead? (fun _ => sent_of_callContent)
        (ahead_of_sent stands.sent packet))

/-- **Executing a sample** moves the program, and nothing is sent yet for what comes
next. -/
theorem sampled {event : setup.programOrderGraph.EventId}
    (ready : execution.application.config.cut.Ready event)
    (chance : setup.programOrderGraph.actor? event = none) :
    (execution.environmentStep (application setup deadlines leaks)
        (.application (.executeSample event))).map
      (roundPlace O remaining (.application (.executeSample event))) =
      (O.outline.advance y (setup.offeredProtocol omits).noop).map fun z => some (z,
        reaching ((runRecord setup deadlines leaks ⟨remaining + 1, none, execution⟩).completing
          (.application (.executeSample event)) execution.network.publicView
            execution.application.publicView.accepted execution.receipts) z) := by
  obtain rfl := eq_of_unsent stands.sent (stands.openPacket_sample ready chance)
  obtain ⟨action, law⟩ := execution.application.executeSample_step event ready chance
  obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu deadlines leaks) horizon builder stands.trace
      ⟨remaining + 1, none, execution⟩ rfl
  -- The place after the sample, given the program history that the draw leads to.
  let record : (setup.offeredProtocol omits).History →
      Option ((setup.offeredProtocol omits).History ×
        DeliveryRecord setup deadlines leaks) := fun first => some (O.outline.settle first,
    reaching ((runRecord setup deadlines leaks ⟨remaining + 1, none, execution⟩).completing
      (.application (.executeSample event)) execution.network.publicView
        execution.application.publicView.accepted execution.receipts) (O.outline.settle first))
  let onLedger : setup.programOrderGraph.Config → Ledger.State setup.programOrderGraph :=
    fun config => { execution.application with
      config
      readySince := State.refreshReady config execution.application.clock
        execution.application.readySince }
  let drawn : setup.programOrderGraph.Config → (application setup deadlines leaks).Execution :=
    fun config => { execution with
      application := (onLedger config).drain
      environmentRecall := execution.environmentRecall ++
        [⟨execution.observeEnvironment (application setup deadlines leaks),
          .application (.executeSample event)⟩] }
  have steps : execution.environmentStep (application setup deadlines leaks)
      (.application (.executeSample event)) =
        (execution.application.config.step event ready action).map drawn := by
    have inner : (application setup deadlines leaks).environment execution.application
        (.executeSample event) = (executeSample execution.application event).map State.drain :=
      rfl
    simp only [ReactiveApplication.Execution.environmentStep, inner, law, PMF.map_comp]
    rfl
  have extended := stands.sample_law ready chance action
  rw [steps, PMF.map_comp]
  calc _ = ((execution.application.config.step event ready action).map fun config =>
          (setup.offeredProtocol omits).historyAt? (decodedPoint setup config)).map
            (fun found => found.bind record) := by
        rw [PMF.map_comp]
        refine map_congr_on_support _ fun config member => ?_
        obtain ⟨first, _, found⟩ := (PMF.mem_support_map_iff _ _ _).mp
          (extended ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨config, member, rfl⟩ :
            (setup.offeredProtocol omits).historyAt? (decodedPoint setup config) ∈ _)
        have state := (historyAt?_eq_some setup.offered_state_injective).mp found.symm
        obtain ⟨after, _⟩ := residual.step event ready action config member
        have member' : drawn config ∈ (execution.environmentStep (application setup deadlines leaks)
            (.application (.executeSample event))).support := by
          rw [steps]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨config, member, rfl⟩
        change roundPlace O remaining _ (drawn config) =
          ((setup.offeredProtocol omits).historyAt? (decodedPoint setup config)).bind record
        rw [← found, Option.bind_some]
        exact stands.completed member' (onLedger := onLedger config) (handle := none)
          ⟨⟨ready, action, decodeEventAction_chance chance action, member⟩, rfl, rfl, rfl⟩
          rfl rfl rfl (O.drain_settles (onLedger := onLedger config) after state)
    _ = _ := by
        rw [extended, PMF.map_comp, Outline.advance, PMF.map_comp]
        rfl

/-- A command that does nothing to the contract. -/
theorem idle (command : EnvironmentCommand setup.programOrderGraph)
    (inner : (environmentStep deadlines execution.application command) =
      PMF.pure execution.application) :
    (execution.environmentStep (application setup deadlines leaks) (.application command)).map
        (roundPlace O remaining (.application command)) =
      PMF.pure (some (y, ⟨some ((runRecord setup deadlines leaks
        ⟨remaining + 1, none, execution⟩).round (.application command)
          (execution.observeEnvironment (application setup deadlines leaks))
          execution.network.leaked), toOpen setup point⟩)) := by
  refine map_eq_pure fun next reached => ?_
  have whole := reached
  obtain rfl := stands.environmentStep_idle command inner reached
  exact stands.undisturbed whole rfl rfl rfl

/-- **A builder round is a passage of the run record.** -/
theorem round_law (command : (application setup deadlines leaks).Command) :
    (execution.environmentStep (application setup deadlines leaks) command).map
        (roundPlace O remaining command) =
      ((runRecord setup deadlines leaks ⟨remaining + 1, none, execution⟩).passage O
        (toOpen setup point) command).bind
            fun p => p.arrive y (O.outline.advance y (setup.offeredProtocol omits).noop) := by
  cases command with
  | wait =>
      unfold RunRecord.passage
      dsimp only
      rw [PMF.pure_bind]
      refine map_eq_pure fun next reached => ?_
      have whole := reached
      rw [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
      exact stands.undisturbed whole rfl rfl rfl
  | activate who =>
      unfold RunRecord.passage
      dsimp only
      rw [ReactiveApplication.Execution.activation_samples, PMF.map_comp, PMF.bind_map,
        ← PMF.bind_pure_comp]
      refine bind_congr_on_support _ fun selected member => congrArg PMF.pure ?_
      refine stands.undisturbed ?_ rfl rfl rfl
      rw [ReactiveApplication.Execution.activation_samples]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨selected, member, rfl⟩
  | «include» id =>
      unfold RunRecord.passage
      dsimp only
      rw [PMF.pure_bind]
      obtain ⟨next, reached⟩ := (execution.environmentStep (application setup deadlines leaks)
        (.include id)).support_nonempty
      rw [stands.included id reached]
      refine map_eq_pure fun other reached' => ?_
      rw [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached reached'
      rw [(PMF.mem_support_pure_iff _ _).mp reached, (PMF.mem_support_pure_iff _ _).mp reached']
  | application command =>
      cases command with
      | advanceClock =>
          unfold RunRecord.passage
          dsimp only
          rw [PMF.pure_bind]
          refine map_eq_pure fun next reached => ?_
          have whole := reached
          obtain rfl := stands.environmentStep_clock reached
          exact stands.undisturbed whole rfl rfl rfl
      | expire event =>
          unfold RunRecord.passage
          dsimp only
          rw [PMF.pure_bind]
          split
          · rename_i failing
            obtain ⟨opened, due, owned⟩ := failing
            obtain ⟨who, acts⟩ := Option.isSome_iff_exists.mp owned
            unfold RunRecord.expiring
            by_cases may : omits = true
            · rw [ite_eq_left may]
              refine map_eq_pure fun next reached => ?_
              rw [stands.expired opened due acts reached, ite_eq_left may]
              dsimp only
              rw [stands.before_eq]
              rfl
            · rw [ite_eq_right may]
              refine map_eq_pure fun next reached => ?_
              rw [stands.expired opened due acts reached, ite_eq_right may]
          · rename_i still
            exact stands.idle _ (congrArg PMF.pure
              (State.expire_still deadlines execution.application event still))
      | executeSample event =>
          unfold RunRecord.passage
          dsimp only
          rw [PMF.pure_bind]
          split
          · rename_i samples
            exact stands.sampled
              ((execution.application.publicView_eventReady event).mp samples.1) samples.2
          · rename_i still
            exact stands.idle _ (State.executeSample_still execution.application event still)

end Stands

end Vegas
