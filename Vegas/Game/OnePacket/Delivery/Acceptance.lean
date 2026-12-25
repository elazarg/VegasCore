module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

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
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x : setup.intendedProtocol.History}
  {point : ProtocolState setup.program}

omit [Fintype Player] in
/-- What it takes to complete an event with a choice of the program: one step of the
graph with the action that decodes to the choice, and the handle that was accepted. -/
structure Completes (state native : EventGraphRuntime.State setup.informationGraph)
    (event : setup.informationGraph.EventId) (choice : Option (OwnAction Player L))
    (handle : Option (Handle setup.informationGraph)) : Prop where
  step : ∃ (ready : state.config.cut.Ready event) (action : setup.informationGraph.Action event),
    decodeEventAction setup.program event action = choice ∧
      native.config ∈ (state.config.step event ready action).support
  clock : native.clock = state.clock
  activated : native.activatedAt =
    State.refreshActivated native.config state.clock state.activatedAt
  accepted : native.accepted = handle.elim state.accepted fun handle =>
    Function.update state.accepted (.inr event) (some handle)

omit [Fintype Player] in
/-- An accepted packet completes the event it names with the choice in the packet. -/
theorem completes_of_handle {state native : EventGraphRuntime.State setup.informationGraph}
    {id : MessageId Player} {call : Payload setup.informationGraph}
    {event : setup.informationGraph.EventId}
    (named : call.event? setup.informationGraph = some event)
    (handled : handle timeouts state ⟨id, call⟩ = some native) :
    Completes state native event (callContent setup state call) call.handle? := by
  obtain ⟨clock, activated⟩ := handle_clock_activated timeouts state native _ handled
  cases call with
  | malformed raw => cases named
  | commitment other candidate =>
      obtain rfl := Option.some.inj named
      obtain ⟨active, ready, _, owner, payload, outputEq, codeEq, view, sender, _, _, _, same⟩ :=
        (handle_commitment_iff timeouts state native id other candidate).mp handled
      refine ⟨⟨ready, cast (congrArg EventGraph.EventField.Action outputEq.symm)
          (some (state.bindingResult candidate payload)), ?_, ?_⟩, clock, activated,
        (handle_commitment_tables timeouts state native id other candidate handled).2.1⟩
      · simp only [callContent, view]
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
        same⟩ := handle_opening_config_step timeouts state native id other candidate raw handled
      refine ⟨⟨ready, action, ?_, member⟩, clock, activated,
        (handle_resolution_tables timeouts state native _ (by intro _ _ same; cases same)
          handled).1⟩
      rw [same]
      simp only [callContent, view]

omit [Fintype Player] in
/-- An accepted packet names a ready event within its deadline. -/
theorem open_of_handle {state native : EventGraphRuntime.State setup.informationGraph}
    {message : Message Player (Payload setup.informationGraph)}
    (handled : handle timeouts state message = some native) :
    ∃ event, message.payload.event? setup.informationGraph = some event ∧
      state.config.cut.Ready event ∧ state.WithinDeadline timeouts event := by
  obtain ⟨id, call⟩ := message
  cases call with
  | malformed raw => simp [handle] at handled
  | commitment event candidate =>
      obtain ⟨_, ready, timely, _⟩ :=
        (handle_commitment_iff timeouts state native id event candidate).mp handled
      exact ⟨event, rfl, ready, timely⟩
  | opening event candidate raw =>
      obtain ⟨_, ready, timely, _⟩ :=
        (handle_opening_iff timeouts state native id event candidate raw).mp handled
      exact ⟨event, rfl, ready, timely⟩

omit [Fintype Player] in
open Classical in
/-- At a point of the intended game a stored commitment holds a value. -/
theorem pointStore_binding_success (intended : ProtocolState.Intended setup.program point)
    {owner : Player} {payload : L.Ty}
    (binding : EventGraph.FieldRef setup.informationGraph.layout (.binding owner payload))
    {name : VarId} (cell : fieldCell setup binding.field = (name, .commitment owner payload))
    (available : (pointStore setup point binding.field).isSome) :
    ∃ value, binding.get? (pointStore setup point) = some (.success value) := by
  have read : ∀ (target : VarId × CellTy Player L) (_ : target = (name, .commitment owner payload))
      (layoutEq : setup.informationGraph.layout binding.field = cellField target.2)
      (stored : Option (setup.informationGraph.layout binding.field).Value),
      stored = (ProtocolState.cell? setup.program point target.1 target.2).map (fun value =>
        cast (congrArg EventGraph.EventField.Value layoutEq.symm) (cellValue value)) →
      cast (congrArg (fun kind => Option (EventGraph.EventField.Value kind)) binding.layout_eq)
        stored = ProtocolState.cell? setup.program point name (.commitment owner payload) := by
    rintro _ rfl layoutEq stored same
    rw [cast_eq_iff_heq]
    generalize setup.informationGraph.layout binding.field = field at layoutEq stored same ⊢
    subst layoutEq
    rw [same]
    refine heq_of_eq ?_
    cases ProtocolState.cell? setup.program point name (.commitment owner payload) <;> rfl
  have found := read _ cell (layout_fieldCell setup binding.field) _ rfl
  have present : (ProtocolState.cell? setup.program point (fieldCell setup binding.field).1
      (fieldCell setup binding.field).2).isSome := Option.isSome_map.symm.trans available
  rw [cell] at present
  obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨success, rfl⟩ := ProtocolState.cell?_commitment_success intended held
  exact ⟨success, found.trans held⟩

namespace Replayed

variable (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
include stands

/-- The history as a trace that ends in the control state. -/
def trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
    (some control) := stands.current ▸ h.trace

/-- The same trace in the game without a menu. -/
def rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace (some control) :=
  (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
    stands.trace

theorem facts : LegalFacts timeouts leaks control.execution :=
  legalFacts setup leaks horizon scheduler control stands.rawTrace

theorem clean : (CountClean timeouts) leaks control.execution :=
  (bounds.onePacketMenu_countClean timeouts leaks scheduler).history (initialDistribution setup)
    horizon (fun state _ => (countClean_initial timeouts) leaks state) stands.trace

theorem signed : SignedCommitments timeouts leaks control.execution :=
  signedCommitments_history timeouts leaks (initialDistribution setup)
    (serviceInitialDistribution_initialized setup) horizon scheduler stands.rawTrace

/-- Nobody has failed. -/
theorem clear : control.execution.application.config.defaulted = ∅ :=
  defaulted_eq_empty_of_decodedIntended stands.decoded stands.intended

/-- **The value to be opened at the open event** was bound with a handle that opens to
it. -/
theorem openBinding {event : setup.informationGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event) {owner : Player}
    {payload : L.Ty}
    {binding : EventGraph.FieldRef setup.informationGraph.layout (.binding owner payload)}
    {checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload)}
    {outputEq : setup.informationGraph.outputLayout event = .publication payload}
    (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .resolve owner payload binding checks) :
    ∃ handle value, control.execution.application.accepted binding.field = some handle ∧
      handle.1 = owner ∧
      control.execution.application.candidates.lookup handle = .openable ⟨payload, value⟩ ∧
      binding.get? control.execution.application.config.store = some (.success value) := by
  classical
  have available := control.execution.application.config.read_available ready
      (field := binding.field) (by
    rw [← EventGraph.EventCode.readFields_cast outputEq (setup.informationGraph.nodes event),
      codeEq]
    exact Finset.mem_insert_self _ _)
  obtain ⟨name, _, _, cell⟩ := fieldCell_resolveBinding outputEq codeEq
  obtain ⟨value, stored⟩ : ∃ value,
      binding.get? control.execution.application.config.store = some (.success value) := by
    have same : control.execution.application.config.store = pointStore setup point :=
      funext (decodedPoint_store stands.decoded)
    rw [same] at available ⊢
    exact pointStore_binding_success stands.intended binding cell available
  obtain ⟨handle, accepted, handleOwner, openable⟩ :=
    stands.facts.binding.success_provenance binding value stored
  exact ⟨handle, value, accepted, handleOwner, openable, stored⟩

/-- At most one packet is submitted for an event. -/
theorem input_unique {first second : Message Player (WitnessedPacket setup.informationGraph)}
    (firstInput : first ∈ control.execution.network.inputs)
    (secondInput : second ∈ control.execution.network.inputs)
    {event : setup.informationGraph.EventId}
    (firstNamed : first.payload.call.event? setup.informationGraph = some event)
    (secondNamed : second.payload.call.event? setup.informationGraph = some event) :
    first = second := by
  have verdict := fun message input => (countPermits_eq_true_iff _ _).mp
    (stands.clean.2 message input)
  have senders : first.sender = second.sender := Option.some.inj
    (((verdict first firstInput).2.1.actor firstNamed).symm.trans
      ((verdict second secondInput).2.1.actor secondNamed))
  rcases lt_trichotomy first.id.2 second.id.2 with earlier | same | later
  · exact ((verdict second secondInput).2.2 first ⟨firstInput, senders, earlier⟩
      (firstNamed.trans secondNamed.symm)).elim
  · exact (stands.facts.unique.inputs second secondInput).inputs first firstInput
      (Prod.ext senders same)
  · exact ((verdict first firstInput).2.2 second ⟨secondInput, senders.symm, later⟩
      (secondNamed.trans firstNamed.symm)).elim

/-- **A packet for the open event is accepted** until the deadline. -/
theorem handle_isSome {message : Message Player (WitnessedPacket setup.informationGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.informationGraph.EventId}
    (named : message.payload.call.event? setup.informationGraph = some event)
    (ready : control.execution.application.config.cut.Ready event)
    (timely : control.execution.application.WithinDeadline timeouts event) :
    ∃ native, handle timeouts control.execution.application ⟨message.id, message.payload.call⟩ =
      some native := by
  obtain ⟨valid, correct, _⟩ := (countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)
  have active : ∀ who : Player, who ∉ control.execution.application.config.defaulted :=
    fun who => by rw [stands.clear]; exact Finset.notMem_empty who
  unfold CountCallCorrect at correct
  cases call : message.payload.call with
  | malformed raw => rw [call] at correct; exact correct.elim
  | commitment other candidate =>
      rw [call] at named correct
      obtain rfl := Option.some.inj named
      obtain ⟨owned, _, handleOwner, ⟨serial, prepared⟩, _⟩ := correct
      unfold bindingOwnedBy at owned
      cases view : nodeView setup.informationGraph other with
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
                obtain ⟨first, output, firstCall⟩ :=
                  stands.signed.acceptedSigned earlier candidate accepted
                have same := commitment_unique_of_trace (timeouts := timeouts) bounds
                  stands.trace first (output_mem_inputs_of_trace (timeouts := timeouts) bounds
                    stands.trace _ first output) message input earlier other candidate
                    firstCall call
                subst same
                rw [vacant] at accepted
                cases accepted
          exact ⟨_, handle_commitment_eq timeouts _ message.id other candidate owner payload
            outputEq codeEq view ready timely (active _) sender.symm (handleOwner.trans sender.symm)
            vacant unused⟩
  | opening other candidate raw =>
      rw [call] at named correct
      obtain rfl := Option.some.inj named
      obtain ⟨certified, resolves⟩ := correct
      cases view : nodeView setup.informationGraph other with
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
                obtain ⟨first, ⟨firstInput, _, _⟩, firstCall⟩ := signedBinding
                obtain ⟨second, output, secondCall⟩ :=
                  stands.signed.acceptedSigned earlier handle accepted
                have same := stands.input_unique firstInput
                  (output_mem_inputs_of_trace (timeouts := timeouts) bounds stands.trace _
                    second output) (event := earlier) (by rw [firstCall]; rfl)
                  (by rw [secondCall]; rfl)
                subst same
                exact (Payload.commitment.inj (firstCall.symm.trans secondCall)).2
          subst signed
          obtain ⟨_, _, _, _, packet⟩ := (certifiedOpening_iff _).mp certified
          have evidence : message.payload.evidence = some ⟨candidate, raw⟩ := by
            have calls := congrArg WitnessedPacket.call packet
            rw [call] at calls
            cases calls
            exact congrArg WitnessedPacket.evidence packet
          have holds := stands.facts.evidence.inputs message input ⟨candidate, raw⟩
            (by
              change _ ∈ message.payload.evidence.toList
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
                    (setup.informationGraph.nodes other), codeEq]
                  exact member))
          exact ⟨_, (handle_opening_iff timeouts _ _ message.id other candidate _).mpr
            ⟨active _, ready, timely, owner, payload, binding, checks, outputEq, codeEq, value,
              result, view, sender, handleOwner, accepted, rfl, openable, stored, resolved, rfl⟩⟩

/-- A packet that a player emitted was submitted, at a turn of the player at the event it
names. -/
theorem emitted_at_turn {who : Player} {entry : (application setup timeouts leaks).PlayerEntry}
    (member : entry ∈ control.execution.logs who)
    {message : Message Player (WitnessedPacket setup.informationGraph)}
    (emitted : entry.emitted = some message) :
    message ∈ control.execution.network.inputs ∧ message.sender = who ∧
      ∃ event, message.payload.call.event? setup.informationGraph = some event ∧
        entry.beforeView.application.publicView.ownTurn? who = some event := by
  have output : message ∈ (application setup timeouts leaks).outputs
      (control.execution.logs who) := List.mem_filterMap.mpr ⟨entry, member, emitted⟩
  rw [← stands.facts.inputs who] at output
  obtain ⟨input, sender⟩ := List.mem_filter.mp output
  have verdict := (countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)
  obtain ⟨event, named, _⟩ := (WitnessedPacket.tokenValid_iff _).mp verdict.1
  refine ⟨input, by simpa using sender, event, named, ?_⟩
  have decoded := stands.decoded
  unfold decodedPoint at decoded
  split at decoded
  · rename_i ordered
    exact onePacket_ownSubmissionsAtTurn (timeouts := timeouts) bounds stands.trace
      ordered.choose_spec point decoded stands.intended who entry member event (by
        rw [submittedEvent_eq_recalled_emission timeouts leaks _ _ _ stands.rawTrace _ entry
          member, emitted]
        exact named)
  · cases decoded

/-- A submitted packet was sent at a turn of its sender at the event it names. -/
theorem exists_turn_of_input {message : Message Player (WitnessedPacket setup.informationGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.informationGraph.EventId}
    (named : message.payload.call.event? setup.informationGraph = some event) :
    ∃ entry ∈ control.execution.logs message.sender, entry.emitted = some message ∧
      entry.beforeView.application.publicView.ownTurn? message.sender = some event := by
  have output : message ∈ (application setup timeouts leaks).outputs
      (control.execution.logs message.sender) := by
    rw [← stands.facts.inputs message.sender]
    exact List.mem_filter.mpr ⟨input, by simp⟩
  obtain ⟨entry, member, emitted⟩ := List.mem_filterMap.mp output
  obtain ⟨_, _, other, named', turn⟩ := stands.emitted_at_turn member emitted
  obtain rfl := Option.some.inj (named'.symm.trans named)
  exact ⟨entry, member, emitted, turn⟩

/-- **A packet names an event that has been open**: it is completed, or open now. -/
theorem input_open {message : Message Player (WitnessedPacket setup.informationGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.informationGraph.EventId}
    (named : message.payload.call.event? setup.informationGraph = some event) :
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
theorem _root_.Vegas.decodeEventAction_chance {event : setup.informationGraph.EventId}
    (chance : setup.informationGraph.actor? event = none)
    (action : setup.informationGraph.Action event) :
    decodeEventAction setup.program event action = none := by
  have owner := decodeEventAction_owner setup.program event action
  rw [eventOwner?_eq_actor] at owner
  exact Option.map_eq_none_iff.mp (owner.trans chance)

omit stands in
omit [Fintype Player] in
/-- A step of the graph appends one completion, with the choice that was made. -/
theorem _root_.Vegas.history_of_step {before after : setup.informationGraph.Config}
    {event : setup.informationGraph.EventId} {ready : before.cut.Ready event}
    {action : setup.informationGraph.Action event}
    (active : ∀ who, setup.informationGraph.actor? event = some who → who ∉ before.defaulted)
    (member : after ∈ (before.step event ready action).support) :
    ∃ completion : setup.informationGraph.Completion,
      after.history = before.history ++ [completion] ∧
        completion.decision.bind (decodeEventAction setup.program completion.event) =
          decodeEventAction setup.program event action := by
  obtain ⟨value, _, history⟩ := before.step_completion event ready action after member
  refine ⟨_, history, ?_⟩
  change (before.actualDecision event action).bind _ = _
  cases acts : setup.informationGraph.actor? event with
  | none =>
      rw [decodeEventAction_chance acts action]
      have ownerless : (setup.informationGraph.nodes event).actor = none := acts
      simp only [EventGraph.Config.actualDecision, EventGraph.EventCode.actualDecision, ownerless]
      rfl
  | some who =>
      rw [before.actualDecision_of_active event who acts (active who acts)]
      rfl

/-- **Completing the open event is moving ahead by its choice.** If the intended game
offers the choice, then nobody fails, and the contract is at the point that the program
is moved to. -/
theorem advance_eq_ahead {after : (application setup timeouts leaks).Control}
    {event : setup.informationGraph.EventId} {who : Player}
    (acts : setup.informationGraph.actor? event = some who) {choice : Option (OwnAction Player L)}
    {handle : Option (Handle setup.informationGraph)}
    {native : EventGraphRuntime.State setup.informationGraph}
    (completes : Completes control.execution.application native event choice handle)
    (drained : after.execution.application = native.drain) (wellFormed : setup.WellFormed) :
    advanceIntended? setup timeouts leaks x (some control) (some after) = ahead? setup x choice ∧
      ∀ y, ahead? setup x choice = some y → after.execution.application = native ∧
        native.config.defaulted = ∅ ∧ ∃ next, decodedPoint setup native.config = some next ∧
          y.state = some next := by
  obtain ⟨⟨ready, action, decode, member⟩, _, _, _⟩ := completes
  obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler stands.trace control rfl
  obtain ⟨here, next, hereEq, nextEq, reached⟩ :=
    decodedPoint_step residual event ready action native.config member
  obtain rfl := Option.some.inj (hereEq.symm.trans stands.decoded)
  rw [decode] at reached
  have active : who ∉ control.execution.application.config.defaulted := by
    rw [stands.clear]
    exact Finset.notMem_empty who
  have acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ here) =
      some who := by
    rw [decodedPoint_actor who ready stands.decoded, acts]
    simp [Option.filter_some, active]
  have extended := extendIntended?_eq_ahead stands.state acting reached
  have ends : ∀ y, ahead? setup x choice = some y → after.execution.application = native ∧
      native.config.defaulted = ∅ ∧ ∃ next, decodedPoint setup native.config = some next ∧
        y.state = some next := by
    intro y moved
    have state := extendIntended?_state (extended.trans moved)
    have clear := defaulted_eq_empty_of_decodedIntended nextEq
      (setup.intended_of_history wellFormed y.trace next state)
    exact ⟨drained.trans (native.drain_eq_of_empty clear), clear, next, nextEq, state⟩
  refine ⟨?_, ends⟩
  obtain ⟨completion, appended, decision⟩ := history_of_step (fun other owns =>
    Option.some.inj (acts.symm.trans owns) ▸ active) member
  obtain ⟨extra, whole⟩ := EventGraph.Config.Step.path_history_prefix native.drain_graph_steps
  have history : after.execution.application.config.history.drop
      control.execution.application.config.history.length = completion :: extra := by
    rw [drained, ← whole, appended, List.append_assoc, List.drop_left]
    rfl
  cases extra with
  | nil =>
      have same : after.execution.application.config = native.config := by
        rw [drained]
        exact EventGraph.Config.Step.path_eq_of_history_length_le native.drain_graph_steps
          (by rw [← whole]; simp)
      simp only [advanceIntended?, history, decision, decode]
      rw [same, nextEq, extended]
  | cons first rest =>
      simp only [advanceIntended?, history]
      cases moved : ahead? setup x choice with
      | none => rfl
      | some y =>
          rw [← (ends y moved).1.symm.trans drained] at whole
          simp at whole

end Replayed

end Vegas
