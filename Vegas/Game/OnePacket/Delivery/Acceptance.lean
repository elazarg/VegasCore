module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Draining
public import Vegas.Game.OnePacket.Delivery.Place
public import Vegas.Game.OnePacket.History.OwnSubmissions
public import Vegas.Game.OnePacket.History.SentPackets

@[expose] public section

/-! # The packet for the open event is accepted

At a history that replays to a program history, every submitted packet for the open
event is accepted until the deadline (`Vegas.Replayed.handle_isSome`). It completes the
event with the choice in the packet. So the contract neither loses nor changes a choice
that was sent in time.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {h : (onePacketProtocol setup deadlines leaks bounds horizon builder).History}
  {control : (application setup deadlines leaks).Control}
    {x : (setup.offeredProtocol omits).History}
  {point : ProtocolState setup.program}

omit [Fintype Player] in
/-- What it takes to complete an event with a choice of the program: one step of the
graph with the action that decodes to the choice, and the handle that was accepted. -/
structure Completes (state onLedger : Ledger.State setup.programOrderGraph)
    (event : setup.programOrderGraph.EventId) (choice : Option (OwnAction Player L))
    (handle : Option (Handle setup.programOrderGraph)) : Prop where
  step : ∃ (ready : state.config.cut.Ready event) (action : setup.programOrderGraph.Action event),
    decodeEventAction setup.program event action = choice ∧
      onLedger.config ∈ (state.config.step event ready action).support
  clock : onLedger.clock = state.clock
  activated : onLedger.readySince =
    State.refreshReady onLedger.config state.clock state.readySince
  accepted : onLedger.accepted = handle.elim state.accepted fun handle =>
    Function.update state.accepted (.inr event) (some handle)

omit [Fintype Player] in
/-- An accepted packet completes the event it names with the choice in the packet. -/
theorem completes_of_handle {state onLedger : Ledger.State setup.programOrderGraph}
    {id : MessageId Player} {call : Packet setup.programOrderGraph}
    {event : setup.programOrderGraph.EventId}
    (named : call.event? setup.programOrderGraph = some event)
    (handled : handle deadlines state ⟨id, call⟩ = some onLedger) :
    Completes state onLedger event (packetContent setup state.bindingResult call) call.handle? := by
  obtain ⟨clock, activated⟩ := handle_clock_readySince deadlines state onLedger _ handled
  cases call with
  | malformed raw => cases named
  | commitment other candidate =>
      obtain rfl := Option.some.inj named
      obtain ⟨active, ready, _, owner, payload, outputEq, codeEq, view, sender, _, _, _, same⟩ :=
        (handle_commitment_iff deadlines state onLedger id other candidate).mp handled
      refine ⟨⟨ready, cast (congrArg EventGraph.EventField.Action outputEq.symm)
          (some (state.bindingResult candidate payload)), ?_, ?_⟩, clock, activated,
        (handle_commitment_tables deadlines state onLedger id other candidate handled).2.1⟩
      · simp only [packetContent, view]
      · have law := state.config.step_eq_map_of_code other ready outputEq (.bind owner payload)
          codeEq (some (state.bindingResult candidate payload))
          (PMF.pure (state.bindingResult candidate payload)) (by
            rw [sender] at active
            simp [EventGraph.EventCode.effectiveAction, EventGraph.EventCode.actor, active])
        rw [same, law, PMF.pure_map]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
  | opening other candidate raw =>
      obtain rfl := Option.some.inj named
      obtain ⟨ready, action, member, _, _, owner, payload, binding, checks, outputEq, codeEq, view,
        same⟩ := handle_opening_config_step deadlines state onLedger id other candidate raw handled
      refine ⟨⟨ready, action, ?_, member⟩, clock, activated,
        (handle_resolution_tables deadlines state onLedger _ (by intro _ _ same; cases same)
          handled).1⟩
      rw [same]
      simp only [packetContent, view]

omit [Fintype Player] in
/-- An accepted packet names a ready event within its deadline. -/
theorem open_of_handle {state onLedger : Ledger.State setup.programOrderGraph}
    {message : Message Player (Packet setup.programOrderGraph)}
    (handled : handle deadlines state message = some onLedger) :
    ∃ event, message.payload.event? setup.programOrderGraph = some event ∧
      state.config.cut.Ready event ∧ state.WithinDeadline deadlines event := by
  obtain ⟨id, call⟩ := message
  cases call with
  | malformed raw => simp [handle] at handled
  | commitment event candidate =>
      obtain ⟨_, ready, meets, _⟩ :=
        (handle_commitment_iff deadlines state onLedger id event candidate).mp handled
      exact ⟨event, rfl, ready, meets⟩
  | opening event candidate raw =>
      obtain ⟨_, ready, meets, _⟩ :=
        (handle_opening_iff deadlines state onLedger id event candidate raw).mp handled
      exact ⟨event, rfl, ready, meets⟩

namespace Ends

variable (ends : Ends h control)
include ends

/-- The history as a trace that ends in the control state. -/
def trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace
    (some control) := ends.current ▸ h.trace

/-- The same trace in the game without a menu. -/
def rawTrace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
    builder).Trace (some control) :=
  (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup) horizon builder
    ends.trace

theorem facts : LegalFacts deadlines leaks control.execution :=
  legalFacts _ leaks _ horizon builder control ends.rawTrace

theorem clean : CountClean deadlines leaks control.execution :=
  (bounds.onePacketMenu_countClean deadlines leaks builder).history (initialDistribution setup)
    horizon (fun state _ => countClean_initial deadlines leaks state) ends.trace

theorem signed : SignedCommitments deadlines leaks control.execution :=
  signedCommitments_history deadlines leaks (initialDistribution setup)
    (ledgerInitialDistribution_initialized setup) horizon builder ends.rawTrace

/-- The owner of the open event has not failed. -/
theorem active {event : setup.programOrderGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event) {who : Player}
    (owned : setup.programOrderGraph.actor? event = some who) :
    who ∉ control.execution.application.config.disqualified :=
  State.active_of_ready_owned _ ends.facts.quiescent ready owned

/-- At most one packet is submitted for an event. -/
theorem input_unique {first second : Message Player (EnvelopeContent setup.programOrderGraph)}
    (firstInput : first ∈ control.execution.network.inputs)
    (secondInput : second ∈ control.execution.network.inputs)
    {event : setup.programOrderGraph.EventId}
    (firstNamed : first.payload.packet.event? setup.programOrderGraph = some event)
    (secondNamed : second.payload.packet.event? setup.programOrderGraph = some event) :
    first = second := by
  have verdict := fun message input => (countPermits_eq_true_iff _ _).mp
    (ends.clean.2 message input)
  have senders : first.sender = second.sender := Option.some.inj
    (((verdict first firstInput).2.1.actor firstNamed).symm.trans
      ((verdict second secondInput).2.1.actor secondNamed))
  rcases lt_trichotomy first.id.2 second.id.2 with earlier | same | later
  · exact ((verdict second secondInput).2.2 first ⟨firstInput, senders, earlier⟩
      (firstNamed.trans secondNamed.symm)).elim
  · exact (ends.facts.unique.inputs second secondInput).inputs first firstInput
      (Prod.ext senders same)
  · exact ((verdict first firstInput).2.2 second ⟨secondInput, senders.symm, later⟩
      (secondNamed.trans firstNamed.symm)).elim

end Ends

namespace Replayed

variable (stands : Replayed h control x point)
include stands

include O in
/-- If players may not omit actions, then nobody fails. -/
theorem clear (never : omits = false) : control.execution.application.config.disqualified = ∅ :=
  Finset.eq_empty_of_forall_notMem fun who gone => by
    rw [← mem_disqualified_of_decoded stands.decoded,
      O.disqualified_eq_empty never stands.state] at gone
    exact Finset.notMem_empty who gone

/-- The owner of the open event is the player who acts in the program. -/
theorem acting {event : setup.programOrderGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event) {who : Player}
    (owned : setup.programOrderGraph.actor? event = some who) :
    ProtocolView.actor who setup.program (ProtocolState.observe who _ point) = some who := by
  rw [decodedPoint_actor who ready stands.decoded, owned]
  simp [Option.filter_some, stands.active ready owned]

/-- **The value to be opened at the open event** was bound with a handle that opens to
it. -/
theorem openBinding {event : setup.programOrderGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event) {owner : Player}
    {payload : L.Ty}
    {binding : EventGraph.FieldRef setup.programOrderGraph.layout (.binding owner payload)}
    {checks : List (EventGraph.GuardCheck setup.programOrderGraph.layout payload)}
    {outputEq : setup.programOrderGraph.outputLayout event = .publication payload}
    (codeEq : cast (congrArg (EventGraph.EventCode setup.programOrderGraph.layout) outputEq)
      (setup.programOrderGraph.nodes event) = .resolve owner payload binding checks) :
    ∃ handle value, control.execution.application.accepted binding.field = some handle ∧
      handle.1 = owner ∧
      control.execution.application.candidates.lookup handle = .openable ⟨payload, value⟩ ∧
      binding.get? control.execution.application.config.store = some (.success value) := by
  classical
  have available := control.execution.application.config.read_available ready
      (field := binding.field) (by
    rw [← EventGraph.EventCode.readFields_cast outputEq (setup.programOrderGraph.nodes event),
      codeEq]
    exact Finset.mem_insert_self _ _)
  obtain ⟨value, stored⟩ : ∃ value,
      binding.get? control.execution.application.config.store = some (.success value) := by
    have same : control.execution.application.config.store = pointStore setup point :=
      funext (decodedPoint_store stands.decoded)
    rw [same] at available ⊢
    exact pointStore_binding_success (stands.sound owner fun gone => stands.active ready
      (nodeView_resolve_actor outputEq codeEq)
        ((mem_disqualified_of_decoded stands.decoded).mp gone))
      binding available
  obtain ⟨handle, accepted, handleOwner, openable⟩ :=
    stands.facts.binding.success_provenance binding value stored
  exact ⟨handle, value, accepted, handleOwner, openable, stored⟩

/-- **A packet for the open event is accepted** until the deadline. -/
theorem handle_isSome {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.programOrderGraph.EventId}
    (named : message.payload.packet.event? setup.programOrderGraph = some event)
    (ready : control.execution.application.config.cut.Ready event)
    (meets : control.execution.application.WithinDeadline deadlines event) :
    ∃ onLedger, handle deadlines control.execution.application ⟨message.id, message.payload.packet⟩
      = some onLedger := by
  obtain ⟨valid, correct, _⟩ := (countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)
  have active : message.sender ∉ control.execution.application.config.disqualified :=
    stands.active ready (correct.actor named)
  unfold CountPacketCorrect at correct
  cases call : message.payload.packet with
  | malformed raw => rw [call] at correct; exact correct.elim
  | commitment other candidate =>
      rw [call] at named correct
      obtain rfl := Option.some.inj named
      obtain ⟨owned, _, handleOwner, ⟨serial, prepared⟩, _⟩ := correct
      unfold bindingOwnedBy at owned
      cases view : nodeView setup.programOrderGraph other with
      | resolve owner payload binding checks outputEq codeEq => rw [outputEq] at owned; cases owned
      | sample payload law outputEq codeEq => rw [outputEq] at owned; cases owned
      | bind owner payload outputEq codeEq =>
          rw [outputEq] at owned
          have sender : owner = message.sender := of_decide_eq_true owned
          have vacant : control.execution.application.accepted (.inr other) = none := by
            cases accepted : control.execution.application.accepted (.inr other) with
            | none => rfl
            | some handle =>
                exact (ready.1 (stands.facts.binding.accepted_complete _ _ accepted)).elim
          have unused : control.execution.application.HandleUnused candidate := by
            intro field accepted
            cases field with
            | inl input =>
                have initial := stands.signed.inputHandles input candidate accepted
                rw [prepared] at initial
                cases initial
            | inr earlier =>
                obtain ⟨first, output, firstPacket⟩ :=
                  stands.signed.acceptedSigned earlier candidate accepted
                have same := commitment_unique_of_trace (deadlines := deadlines) bounds
                  stands.trace first (output_mem_inputs_of_trace (deadlines := deadlines) bounds
                    stands.trace _ first output) message input earlier other candidate
                    firstPacket call
                subst same
                rw [vacant] at accepted
                cases accepted
          exact ⟨_, handle_commitment_eq deadlines _ message.id other candidate owner payload
            outputEq codeEq view ready meets active sender.symm (handleOwner.trans sender.symm)
            vacant unused⟩
  | opening other candidate raw =>
      rw [call] at named correct
      obtain rfl := Option.some.inj named
      obtain ⟨certified, resolves⟩ := correct
      cases view : nodeView setup.programOrderGraph other with
      | bind owner payload outputEq codeEq => rw [view] at resolves; exact resolves.elim
      | sample payload law outputEq codeEq => rw [view] at resolves; exact resolves.elim
      | resolve owner payload binding checks outputEq codeEq =>
          rw [view] at resolves
          obtain ⟨sender, typed, signedBinding⟩ := resolves
          obtain ⟨handle, value, accepted, handleOwner, openable, stored⟩ :=
            stands.openBinding ready (outputEq := outputEq) codeEq
          have signed : candidate = handle := by
            cases field : binding.field with
            | inl input =>
                rw [field] at signedBinding accepted
                rw [signedBinding]
                exact Prod.ext (sender.trans handleOwner.symm)
                  (stands.signed.inputHandles input handle accepted).symm
            | inr earlier =>
                rw [field] at signedBinding accepted
                obtain ⟨first, ⟨firstInput, _, _⟩, firstPacket⟩ := signedBinding
                obtain ⟨second, output, secondPacket⟩ :=
                  stands.signed.acceptedSigned earlier handle accepted
                have same := stands.input_unique firstInput
                  (output_mem_inputs_of_trace (deadlines := deadlines) bounds stands.trace _
                    second output) (event := earlier) (by rw [firstPacket]; rfl)
                  (by rw [secondPacket]; rfl)
                subst same
                exact (Packet.commitment.inj (firstPacket.symm.trans secondPacket)).2
          subst signed
          obtain ⟨_, _, _, _, packet⟩ := (certifiedOpening_iff _).mp certified
          have evidence : message.payload.certificate = some ⟨candidate, raw⟩ := by
            have calls := congrArg EnvelopeContent.packet packet
            rw [call] at calls
            cases calls
            exact congrArg EnvelopeContent.certificate packet
          have holds := stands.facts.evidence.inputs message input ⟨candidate, raw⟩
            (by
              change _ ∈ message.payload.certificate.toList
              rw [evidence]
              exact Option.mem_toList.mpr rfl)
          have value_ : raw = ⟨payload, value⟩ :=
            CommitmentCandidate.openable.inj (holds.symm.trans openable)
          subst value_
          obtain ⟨result, resolved⟩ := Option.isSome_iff_exists.mp
            (EventGraph.EventCode.resolveOutput?_isSome binding checks true
              control.execution.application.config.store fun field member =>
                control.execution.application.config.read_available ready (by
                  rw [← EventGraph.EventCode.readFields_cast outputEq
                    (setup.programOrderGraph.nodes other), codeEq]
                  exact member))
          exact ⟨_, (handle_opening_iff deadlines _ _ message.id other candidate _).mpr
            ⟨active, ready, meets, owner, payload, binding, checks, outputEq, codeEq, value,
              result, view, sender, handleOwner, accepted, rfl, openable, stored, resolved, rfl⟩⟩

/-- A packet that a player emitted was submitted, at a turn of the player at the event it
names. -/
theorem emitted_at_turn {who : Player} {entry : (application setup deadlines leaks).PlayerEntry}
    (member : entry ∈ control.execution.logs who)
    {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (emitted : entry.emitted = some message) :
    message ∈ control.execution.network.inputs ∧ message.sender = who ∧
      ∃ event, message.payload.packet.event? setup.programOrderGraph = some event ∧
        entry.beforeView.application.publicView.ownTurn? who = some event := by
  have output : message ∈ (application setup deadlines leaks).outputs
      (control.execution.logs who) := List.mem_filterMap.mpr ⟨entry, member, emitted⟩
  rw [← stands.facts.inputs who] at output
  obtain ⟨input, sender⟩ := List.mem_filter.mp output
  exact ⟨input, by simpa using sender, stands.orderly _ rfl who _
    (List.mem_map.mpr ⟨entry, member, rfl⟩) message emitted⟩

/-- A submitted packet was sent at a turn of its sender at the event it names. -/
theorem exists_turn_of_input {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.programOrderGraph.EventId}
    (named : message.payload.packet.event? setup.programOrderGraph = some event) :
    ∃ entry ∈ control.execution.logs message.sender, entry.emitted = some message ∧
      entry.beforeView.application.publicView.ownTurn? message.sender = some event := by
  have output : message ∈ (application setup deadlines leaks).outputs
      (control.execution.logs message.sender) := by
    rw [← stands.facts.inputs message.sender]
    exact List.mem_filter.mpr ⟨input, by simp⟩
  obtain ⟨entry, member, emitted⟩ := List.mem_filterMap.mp output
  obtain ⟨_, _, other, named', turn⟩ := stands.emitted_at_turn member emitted
  obtain rfl := Option.some.inj (named'.symm.trans named)
  exact ⟨entry, member, emitted, turn⟩

/-- **A packet names an event that has been open**: it is completed, or open now. -/
theorem input_open {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.programOrderGraph.EventId}
    (named : message.payload.packet.event? setup.programOrderGraph = some event) :
    event ∈ control.execution.application.config.cut.completed ∨
      control.execution.application.config.cut.Ready event := by
  by_cases completed : event ∈ control.execution.application.config.cut.completed
  · exact Or.inl completed
  · obtain ⟨entry, member, _, turn⟩ := stands.exists_turn_of_input input named
    obtain ⟨opened, _⟩ := entry.beforeView.application.publicView.ownTurn?_spec _ _ turn
    obtain ⟨extra, order, _⟩ := stands.facts.eventStable _ entry member event opened completed
    exact Or.inr (ready_of_eventReady_extends order opened completed)

omit stands in
omit [Fintype Player] in
/-- An action at a chance event stands for no choice. -/
theorem _root_.Vegas.decodeEventAction_chance {event : setup.programOrderGraph.EventId}
    (chance : setup.programOrderGraph.actor? event = none)
    (action : setup.programOrderGraph.Action event) :
    decodeEventAction setup.program event action = none := by
  have owner := decodeEventAction_owner setup.program event action
  rw [eventOwner?_eq_actor] at owner
  exact Option.map_eq_none_iff.mp (owner.trans chance)

/-- The next step of the program matters. -/
theorem rests : ¬ O.outline.skips x := by
  obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu deadlines leaks) horizon builder stands.trace control rfl
  rw [O.skips_iff, stands.state]
  intro skips
  obtain ⟨event, eligible⟩ := (skips_iff_automaticReady residual stands.decoded).mp skips
  exact stands.facts.quiescent event eligible

/-- Completing the open event is moving ahead by a choice that does the same. -/
private theorem completes_as {event : setup.programOrderGraph.EventId} {who : Player}
    (owned : setup.programOrderGraph.actor? event = some who)
    {choice other : Option (OwnAction Player L)} {handle : Option (Handle setup.programOrderGraph)}
    {onLedger : Ledger.State setup.programOrderGraph}
    (completes : Completes control.execution.application onLedger event choice handle)
    (same : ProtocolState.step setup.program point (fun _ => choice) =
      ProtocolState.step setup.program point fun _ => other)
    {y : (setup.offeredProtocol omits).History} (moved : ahead? O x other = some y) :
    y.state = decodedPoint setup onLedger.drain.config := by
  obtain ⟨⟨ready, action, decode, member⟩, _, _, _⟩ := completes
  obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu deadlines leaks) horizon builder stands.trace control rfl
  obtain ⟨here, next, hereEq, nextEq, reached⟩ :=
    decodedPoint_step residual event ready action onLedger.config member
  obtain rfl := Option.some.inj (hereEq.symm.trans stands.decoded)
  rw [decode, same] at reached
  obtain ⟨first, state, rfl⟩ := ahead?_state stands.state (stands.acting ready owned) moved reached
  obtain ⟨after, _⟩ := residual.step event ready action onLedger.config member
  exact O.drain_settles after (state.trans nextEq.symm)

/-- **Completing the open event is moving ahead by its choice.** If the program offers the choice,
then the contract arrives at the point that the program is moved to. -/
theorem completes_ahead {event : setup.programOrderGraph.EventId} {who : Player}
    (owned : setup.programOrderGraph.actor? event = some who) {choice : Option (OwnAction Player L)}
    {handle : Option (Handle setup.programOrderGraph)}
    {onLedger : Ledger.State setup.programOrderGraph}
    (completes : Completes control.execution.application onLedger event choice handle)
    {y : (setup.offeredProtocol omits).History} (moved : ahead? O x choice = some y) :
    y.state = decodedPoint setup onLedger.drain.config :=
  stands.completes_as owned completes rfl moved

omit stands in
omit [Fintype Player] in
/-- Expiry completes the open event with an omission. -/
theorem _root_.Vegas.completes_of_failure (state : Ledger.State setup.programOrderGraph)
    {event : setup.programOrderGraph.EventId} (ready : state.config.cut.Ready event) {who : Player}
    (owned : setup.programOrderGraph.actor? event = some who) :
    ∃ action : OwnAction Player L, action.sent = none ∧
      Completes state (state.completeFailure event ready) event (some action) none := by
  let failure := (setup.programOrderGraph.nodes event).failureAction who owned
  have owner := decodeEventAction_owner setup.program event failure
  rw [eventOwner?_eq_actor,
    show setup.programOrderGraph.actor? event = some who from owned] at owner
  obtain ⟨action, decode, _⟩ := Option.map_eq_some_iff.mp owner
  exact ⟨action, (decodeEventAction_sent _ _ _ decode).mpr
      (EventGraph.EventCode.failureAction_omits _ _ _),
    ⟨ready, failure, decode, state.completeFailure_step event ready owned⟩,
    (state.completeFailure_tables event ready).2.2,
    state.completeFailure_readySince event ready owned,
    (state.completeFailure_tables event ready).1⟩

/-- **If the open event expires, then the program goes on as if its player had left.** -/
theorem expires_left (may : omits = true) {event : setup.programOrderGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event) {who : Player}
    (owned : setup.programOrderGraph.actor? event = some who) :
    (O.left x).state = decodedPoint setup
      (control.execution.application.completeFailure event ready).drain.config := by
  have acting := stands.acting ready owned
  have acts : (setup.offeredProtocol omits).active x.state who := stands.state ▸ acting
  obtain ⟨⟨choice, offered⟩, _, ⟨action, chosen, fails⟩, law⟩ := O.left_spec may acts
  rw [setup.offered_info who x.trace] at offered
  obtain ⟨other, fails', completes⟩ := completes_of_failure _ ready owned
  obtain ⟨y, moved, law'⟩ := ahead?_of_offered (O := O) stands.state acting offered
  have same : O.left x ∈ (PMF.pure y).support := by
    rw [← law', law]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  rw [(PMF.mem_support_pure_iff _ _).mp same]
  exact stands.completes_as owned completes
    (ProtocolState.step_of_failures acting rfl fails' chosen fails) moved

end Replayed

end Vegas
