module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.Opening
public import Vegas.Game.OnePacket.Choice.SlotResponse
public import Vegas.Game.OnePacket.Choice.ProgramTurn
public import Vegas.Game.OnePacket.Delivery.Responses
public import Vegas.Game.OnePacket.History.OperationalReads
public import Vegas.Game.OnePacket.History.Retention
public import Vegas.Ledger.Response.RecordedBinding

@[expose] public section

/-! # Sending a choice of the program

At its turn a player can send every choice that the program offers and that is not an omission, with
any candidate that is free (`Vegas.AtTurn.carries`). The packet is the one that the delivery
record computes, so it does not reveal the choice. Conversely, every packet that moves
the program is sent in this way (`Vegas.AtTurn.carried`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction Ledger

section Response

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))

/-- What a player who is activated knows about the delivery. It sees the value that it opens. -/
def turnKey (who : Player) (past : List (application setup deadlines leaks).PlayerEntry)
    (view : (application setup deadlines leaks).PlayerView) : TurnKey setup deadlines leaks where
  owner := who
  seen := operationalView setup deadlines leaks view
  turns := past.map fun entry => (operationalView setup deadlines leaks entry.beforeView,
    entry.emitted)
  toOpen := (view.application.publicView.ownTurn? who).bind
    (openedBy view.application.observation.store)

theorem turnKey_outputs (who : Player)
    (past : List (application setup deadlines leaks).PlayerEntry)
    (view : (application setup deadlines leaks).PlayerView) :
    (turnKey setup deadlines leaks who past view).outputs =
      (application setup deadlines leaks).outputs past := List.filterMap_map

/-- **The response that carries a choice** of the program at the open event, with the
candidate that the number means. -/
def carrying (who : Player) (past : List (application setup deadlines leaks).PlayerEntry)
    (view : (application setup deadlines leaks).PlayerView) (number : Nat)
    (choice : Option (OwnAction Player L)) : (application setup deadlines leaks).Action :=
  match view.application.publicView.ownTurn? who with
  | none => ⟨none⟩
  | some event => slotResponse setup deadlines leaks who past view event
      ((turnKey setup deadlines leaks who past view).slot number) choice

end Response

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {h : (onePacketProtocol setup deadlines leaks bounds horizon builder).History}
  {control : (application setup deadlines leaks).Control}
    {x : (setup.offeredProtocol omits).History}
  {point : ProtocolState setup.program} {who : Player}

namespace AtTurn

variable {event : setup.programOrderGraph.EventId}
  (turn : AtTurn O h control x point who event)
include turn

/-- The player acts in the program too. -/
theorem acts : ProtocolView.actor who setup.program (ProtocolState.observe who setup.program
    point) = some who :=
  turn.toReplayed.acting turn.ready turn.owned

/-- An offered choice that is not an omission is an action, and it encodes at the open event. -/
theorem encodes {choice : Option (OwnAction Player L)}
    (offered : choice ∈ (setup.offeredModel omits).menu who (setup.protocolObserve who x.state))
    (sends : ∀ action ∈ choice, action.sent ≠ none) :
    ∃ source action, choice = some source ∧ source.CommitsValue ∧
      (∀ owner name, source ≠ .reveal owner name false) ∧
      encodeEventAction? setup.program event source = some action := by
  rw [turn.state] at offered
  change ProtocolView.offeredMenu omits who setup.program
    (ProtocolState.observe who setup.program point)
    choice at offered
  cases choice with
  | none => exact (offered turn.acts).elim
  | some source =>
      have offered := offered.2
      obtain ⟨commits, attempts⟩ := commitsValue_of_offered (sends source rfl) _ _ offered
      obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
        (bounds.onePacketMenu deadlines leaks) horizon builder turn.trace control rfl
      have here := Option.some.inj ((decodedPoint_eq residual).symm.trans turn.decoded)
      obtain ⟨action, encoded⟩ := Option.isSome_iff_exists.mp
        (encodeEventAction?_isSome_of_offered (deadlines := deadlines) (leaks := leaks) who
          control.execution rank residual.reads.checkpoint.ordered point
          (here ▸ residual.decode) event
          turn.own source offered)
      exact ⟨source, action, rfl, commits, attempts, encoded⟩

/-- The player has not sent a packet for the event. -/
theorem unnamed {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (output : message ∈ (application setup deadlines leaks).outputs (control.execution.logs who)) :
    message.payload.packet.event? setup.programOrderGraph ≠ some event := fun named => by
  rw [← turn.facts.inputs who] at output
  exact openPacket_eq_none.mp turn.unsent message (List.mem_filter.mp output).1 event named
    ((control.execution.application.publicView_eventReady event).mpr turn.ready)

theorem unrecorded : eventRecorded deadlines leaks (control.execution.logs who) event = false :=
  Bool.eq_false_iff.mpr fun recorded =>
    let ⟨_, output, named⟩ := (history_eventRecorded_iff turn.rawTrace who event).mp recorded
    turn.unnamed output named

/-- The candidate that an honest player uses is read from the record. -/
theorem canonicalSlot_eq {serial : Nat}
    (selected : canonicalFreshSlot who (control.execution.observe (application setup deadlines
      leaks) who).application = some serial) :
    (turnKey setup deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who)).canonicalSlot =
        serial := by
  rw [history_canonicalFreshSlot turn.rawTrace who] at selected
  unfold TurnKey.canonicalSlot
  rw [turnKey_outputs]
  exact congrArg (Option.getD · 0) selected

/-- The candidate that a number means is free. -/
theorem slot_free (number : Nat) :
    control.execution.application.candidates.lookup (who, .prepared
      ((turnKey setup deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who)).slot number)) =
      .fresh := by
  have free : ∀ serial, ¬ SlotCommitted ((application setup deadlines leaks).outputs
      (control.execution.logs who)) who serial →
        control.execution.application.candidates.lookup (who, .prepared serial) = .fresh :=
    fun serial unused => (preparedFresh_history horizon builder turn.rawTrace who serial).mpr
      fun used => unused ((history_slotCommitted_iff turn.rawTrace who serial).mp used)
  unfold TurnKey.slot
  rw [turnKey_outputs]
  split
  · obtain ⟨serial, selected⟩ := onePacket_canonicalFreshSlot_exists turn.trace who
    rw [turn.canonicalSlot_eq selected]
    exact canonicalFreshSlot_spec who _ serial selected
  · exact free _ ‹_›

/-- A free candidate is meant by its own number. -/
theorem slot_of_free {number : Nat}
    (free : control.execution.application.candidates.lookup (who, .prepared number) = .fresh) :
    (turnKey setup deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who)).slot number =
        number := by
  unfold TurnKey.slot
  rw [turnKey_outputs]
  exact ite_eq_right fun used => (preparedFresh_history horizon builder turn.rawTrace who
    number).mp free ((history_slotCommitted_iff turn.rawTrace who number).mpr used)

/-- A first commitment with a free candidate is permitted. -/
theorem permits_commitment {payload : L.Ty}
    (outputEq : setup.programOrderGraph.outputLayout event = .binding who payload) {slot : Nat}
    (free : control.execution.application.candidates.lookup (who, .prepared slot) = .fresh) :
    CountPermits ((application setup deadlines leaks).outputs (control.execution.logs who))
      (slotEnvelope setup deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) event slot) := by
  have opened := (control.execution.application.publicView_eventReady event).mpr turn.ready
  refine ⟨(EnvelopeContent.credentialValid_iff _).mpr ⟨event, rfl, ?_⟩,
    ⟨?_, rfl, rfl, ⟨slot, rfl⟩, ?_⟩, fun other earlier => turn.unnamed earlier.1⟩
  · exact (PublicView.readinessCredential?_eq_some_iff _ event ⟨event⟩).mpr ⟨rfl, opened.2⟩
  · unfold bindingOwnedBy
    rw [outputEq]
    exact decide_eq_true rfl
  · intro other earlier named call
    refine (preparedFresh_history horizon builder turn.rawTrace who slot).mp free ?_
    exact (history_slotCommitted_iff turn.rawTrace who slot).mpr
      ⟨other, earlier.1, earlier.2.1, named, call⟩

/-- **A binding choice is sent as a commitment** with a free candidate. -/
theorem carrying_binding {payload : L.Ty}
    {outputEq : setup.programOrderGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.programOrderGraph.layout) outputEq)
      (setup.programOrderGraph.nodes event) = .bind who payload}
    (node : nodeView setup.programOrderGraph event = .bind who payload outputEq codeEq)
    {choice : Option (OwnAction Player L)}
    {action : setup.programOrderGraph.Action event} {value : L.Val payload}
    (encoded : choice.bind (encodeEventAction? setup.program event) = some action)
    (commits : action = cast (congrArg EventGraph.EventField.Action outputEq.symm)
      (some (PublicationResult.success value))) (number : Nat) :
    carrying setup deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) number choice =
      ⟨some ⟨⟨.commitment event (who, .prepared ((turnKey setup deadlines leaks who
        (control.execution.logs who) (control.execution.observe (application setup deadlines leaks)
          who)).slot number)), some ⟨payload, value⟩⟩, .none⟩⟩ := by
  have free := turn.slot_free number
  unfold carrying
  rw [show (control.execution.observe (application setup deadlines leaks)
    who).application.publicView = control.execution.application.publicView from rfl, turn.own]
  dsimp only
  rw [slotResponse_of_bind setup deadlines leaks who _ _ event node _ choice
    action encoded, commits]
  simp only [cast_cast, cast_eq]
  rw [reactiveBinding_normal_of_fresh deadlines leaks who _ _ event payload _ _ free]
  rfl

/-- **An opening choice is sent as an opening** of the value that was bound, with its
certificate. -/
theorem carrying_opening {payload : L.Ty}
    {binding : EventGraph.FieldRef setup.programOrderGraph.layout (.binding who payload)}
    {checks : List (EventGraph.GuardCheck setup.programOrderGraph.layout payload)}
    {outputEq : setup.programOrderGraph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.programOrderGraph.layout) outputEq)
      (setup.programOrderGraph.nodes event) = .resolve who payload binding checks}
    (node : nodeView setup.programOrderGraph event = .resolve who payload binding checks outputEq
      codeEq) {choice : Option (OwnAction Player L)}
    {action : setup.programOrderGraph.Action event}
    (encoded : choice.bind (encodeEventAction? setup.program event) = some action)
    (opens : action = cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
    (number : Nat) :
    ∃ (handle : Handle setup.programOrderGraph) (value : L.Val payload) (submission : _),
      control.execution.application.accepted binding.field = some handle ∧
      binding.get? control.execution.application.config.store = some (.success value) ∧
      submission.prepared.packet = .opening event handle ⟨payload, value⟩ ∧
      carrying setup deadlines leaks who (control.execution.logs who)
          (control.execution.observe (application setup deadlines leaks) who) number choice =
        ⟨some submission⟩ ∧
      canonicalResponse deadlines leaks who (control.execution.logs who)
          (control.execution.observe (application setup deadlines leaks) who) event
          (cast (congrArg EventGraph.EventField.Action outputEq.symm) true) =
            ⟨some submission⟩ := by
  obtain ⟨handle, value, accepted, own, openable, stored⟩ := turn.openBinding turn.ready
    (outputEq := outputEq) codeEq
  have view : (control.execution.observe (application setup deadlines leaks)
      who).application.publicView = control.execution.application.publicView := rfl
  have seen : binding.get? (control.execution.observe (application setup deadlines leaks)
      who).application.observation.store = some (.success value) :=
    (EventGraph.FieldRef.get?_playerStore binding who _ rfl).trans stored
  have active : who ∉ (control.execution.observe (application setup deadlines leaks)
      who).application.publicView.observation.disqualified := by
    rw [show (control.execution.observe (application setup deadlines leaks)
      who).application.publicView.observation.disqualified =
        control.execution.application.config.disqualified from rfl]
    exact turn.active turn.ready turn.owned
  have packet : reactiveResolutionPacket who event payload binding checks outputEq
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
      (control.execution.observe (application setup deadlines leaks) who).application =
        some (.opening event handle ⟨payload, value⟩) := by
    unfold reactiveResolutionPacket
    rw [ite_eq_right active, seen]
    simp only [cast_cast, cast_eq, ↓reduceIte]
    rw [show (control.execution.observe (application setup deadlines leaks)
      who).application.publicView.accepted binding.field = some handle from accepted]
    exact ite_eq_left own
  obtain ⟨submission, sends⟩ : ∃ submission, (canonicalResponse deadlines leaks who
      (control.execution.logs who) (control.execution.observe (application setup deadlines leaks)
        who) event (cast (congrArg EventGraph.EventField.Action outputEq.symm)
          true)).transmission = some submission := by
    unfold canonicalResponse
    simp only [canonicalAction, ite_eq_right active, node, packet, Option.map_some,
      ReactiveApplication.SubmissionNormalization.action]
    exact ⟨_, rfl⟩
  obtain ⟨handle', value', accepted', _, openable', normal⟩ :=
    attempt_normal_form turn.rawTrace who event node submission sends
  obtain rfl := Option.some.inj (accepted'.symm.trans accepted)
  obtain rfl : value' = value := by
    have same := openable'.symm.trans openable
    cases same
    rfl
  refine ⟨handle', value', _, accepted, stored, rfl, ?_, normal⟩
  rw [← normal]
  unfold carrying slotResponse
  rw [view, turn.own]
  dsimp only
  rw [encoded, opens]
  simp only [node]

/-- The value to be opened is read from the contract. -/
theorem opens : toOpen setup point = openedBy control.execution.application.config.store event :=
  toOpen_of_ready turn.ready turn.decoded fun _ owned gone =>
    turn.active turn.ready owned ((mem_disqualified_of_decoded turn.decoded).mp gone)

/-- **The player knows the value that it opens.** -/
theorem toOpen_eq : (turnKey setup deadlines leaks who (control.execution.logs who)
    (control.execution.observe (application setup deadlines leaks) who)).toOpen =
      toOpen setup point := by
  refine (congrArg (Option.bind · _) turn.own).trans ((openedBy_congr fun field opens => ?_).trans
    turn.opens.symm)
  exact ite_eq_left (visible_of_opens turn.owned opens)

/-- Whatever way the player chooses to send, it sends a packet for the open event. -/
theorem packet_names (number : Nat) : ∃ content,
    (turnKey setup deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who)).packet number =
        some content ∧ content.packet.event? setup.programOrderGraph = some event := by
  have here : (turnKey setup deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who)).event? =
        some event := turn.own
  unfold TurnKey.packet
  rw [here, Option.bind_some]
  cases node : nodeView setup.programOrderGraph event with
  | sample payload law outputEq codeEq =>
      cases turn.owned.symm.trans (nodeView_sample_actor outputEq codeEq)
  | bind => exact ⟨_, rfl, rfl⟩
  | resolve owner payload binding checks outputEq codeEq =>
      obtain rfl : owner = who :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans turn.owned)
      obtain ⟨handle, value, accepted, _, _, stored⟩ := turn.openBinding turn.ready
        (outputEq := outputEq) codeEq
      simp only
      rw [show (turnKey setup deadlines leaks owner (control.execution.logs owner)
        (control.execution.observe (application setup deadlines leaks) owner)).seen.1.accepted
          binding.field = some handle from accepted, turn.toOpen_eq,
        turn.opens, openedBy_resolve node stored]
      exact ⟨_, rfl, rfl⟩

/-- **Every offered choice that is not an omission can be sent**, with every number whose candidate
is within the bounds. The response says the choice, and the packet is the one that the delivery
record computes. -/
theorem carries (covers : bounds.CoversOutputValues) {choice : Option (OwnAction Player L)}
    (offered : choice ∈ (setup.offeredModel omits).menu who (setup.protocolObserve who x.state))
    (sends : ∀ action ∈ choice, action.sent ≠ none)
    {number : Nat} (within : (turnKey setup deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who)).slot number <
        bounds.candidateCount) :
    carrying setup deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) number choice ∈
      bounds.onePacketActions deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) ∧
    ∃ submission, carrying setup deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) number choice =
          ⟨some submission⟩ ∧
      submission.prepared.packet.event? setup.programOrderGraph = some event ∧
      packetContent setup (answered setup deadlines leaks control who
        ⟨some submission⟩).execution.application.bindingResult submission.prepared.packet = choice ∧
      spoken setup deadlines leaks ⟨some submission⟩ = choice ∧
      emitted control.execution who ⟨some submission⟩ =
        (turnKey setup deadlines leaks who (control.execution.logs who)
          (control.execution.observe (application setup deadlines leaks) who)).packet number := by
  obtain ⟨source, action, rfl, commits, attempts, encoded⟩ := turn.encodes offered sends
  have decoded := decodeEventAction_encodeEventAction?_eq_some setup.program event source action
    encoded
  have here : (turnKey setup deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who)).event? =
        some event := turn.own
  cases node : nodeView setup.programOrderGraph event with
  | sample payload law outputEq codeEq =>
      have ownerless := nodeView_sample_actor outputEq codeEq
      rw [turn.owned] at ownerless
      cases ownerless
  | bind owner payload outputEq codeEq =>
      obtain rfl : owner = who :=
        Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans turn.owned)
      obtain ⟨value, commitsValue⟩ := encodeEventAction?_commitsValue setup.program event source
        commits action encoded owner payload outputEq
      have sent := turn.carrying_binding node (choice := some source) encoded commitsValue number
      have free := turn.slot_free number
      have values := covers event
      rw [outputEq] at values
      refine ⟨?_, _, sent, rfl, ?_, ?_, ?_⟩
      · have member := (slotResponse_mem_onePacket_iff setup deadlines leaks bounds owner
          (control.execution.logs owner)
          (control.execution.observe (application setup deadlines leaks) owner) event node _ within
          (some source) ⟨action, encoded, fun other otherPayload otherEq _ _ => by
            obtain ⟨rfl, rfl⟩ := EventGraph.EventField.binding.inj (outputEq.symm.trans otherEq)
            exact ⟨value, by rw [commitsValue]; simp, values value⟩⟩).mpr
          ((countPermits_eq_true_iff _ _).mpr (turn.permits_commitment outputEq free))
        unfold carrying
        rw [show (control.execution.observe (application setup deadlines leaks)
          owner).application.publicView = control.execution.application.publicView from rfl,
          turn.own]
        exact member
      · have result := submitted_bindingResult deadlines leaks control.execution owner event payload
          _ (some ⟨payload, value⟩) free
        simp only [packetContent, node]
        rw [← decoded, commitsValue]
        refine congrArg _ (congrArg _ (congrArg some (Eq.trans result ?_)))
        simp [Raw.as?]
      · rw [← decoded, commitsValue]
        simp only [spoken, Option.bind_some, packetContent, node, Option.elim_some, Raw.as?_mk]
      · rw [turn.emitted_eq]
        unfold TurnKey.packet
        rw [here, Option.bind_some]
        simp only [node]
        rfl
  | resolve owner payload binding checks outputEq codeEq =>
      obtain rfl : owner = who :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans turn.owned)
      have opens : action = cast (congrArg EventGraph.EventField.Action outputEq.symm) true := by
        rw [← encodeEventAction?_attempts setup.program event source attempts action encoded
          payload outputEq]
        simp
      obtain ⟨handle, value, submission, accepted, stored, packet, sent, normal⟩ :=
        turn.carrying_opening node (choice := some source) encoded opens number
      have member := onePacket_attempt_offered covers turn.trace owner event turn.own
        turn.unrecorded node submission (by rw [normal])
      rw [normal] at member
      obtain ⟨_, _, _, permitted⟩ := turn.atTurn_of_submits
        (turn.active turn.ready turn.owned) turn.acting member rfl
      refine ⟨sent ▸ member, submission, sent, by rw [packet]; rfl, ?_, ?_, ?_⟩
      · rw [packet]
        simp only [packetContent, node]
        rw [← decoded, opens]
      · simp only [spoken, Option.bind_some, packet, packetContent, node]
        rw [← decoded, opens]
      · have certified := permitted.2.1
        unfold CountPacketCorrect at certified
        rw [show (localEnvelope deadlines leaks owner (control.execution.logs owner)
          (control.execution.observe (application setup deadlines leaks) owner)
            submission).payload.packet = .opening event handle ⟨payload, value⟩ from packet]
          at certified
        obtain ⟨_, _, _, credential, envelope⟩ := (certifiedOpening_iff _).mp certified.1
        have call := (congrArg EnvelopeContent.packet envelope).symm.trans packet
        cases call
        have credentialEq := congrArg EnvelopeContent.credential envelope
        change control.execution.application.publicView.credentialFor submission.prepared.packet =
          credential at credentialEq
        rw [turn.emitted_eq, envelope, ← credentialEq, packet]
        unfold TurnKey.packet
        rw [here, Option.bind_some]
        simp only [node]
        rw [show (turnKey setup deadlines leaks owner (control.execution.logs owner)
          (control.execution.observe (application setup deadlines leaks) owner)).seen.1.accepted
            binding.field = some handle from accepted, turn.toOpen_eq,
          turn.opens, openedBy_resolve node stored]
        rfl

/-- **Every packet that moves the program carries an offered choice**, and is sent as
such a choice is. -/
theorem carried (positive : 0 < bounds.candidateCount)
    {submission : (application setup deadlines leaks).Submission}
    (member : (⟨some submission⟩ : (application setup deadlines leaks).Action) ∈
      bounds.onePacketActions deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who))
    (named : submission.prepared.packet.event? setup.programOrderGraph = some event)
    {choice : Option (OwnAction Player L)}
    (content : packetContent setup (answered setup deadlines leaks control who
      ⟨some submission⟩).execution.application.bindingResult submission.prepared.packet = choice)
    (offered : choice ∈ (setup.offeredModel omits).menu who (setup.protocolObserve who x.state)) :
    ∃ number < bounds.candidateCount, carrying setup deadlines leaks who
      (control.execution.logs who) (control.execution.observe (application setup deadlines leaks)
        who) number choice = ⟨some submission⟩ := by
  obtain ⟨source, action, rfl, commits, attempts, encoded⟩ := turn.encodes offered
    fun _ same => sent_of_callContent (content ▸ same)
  obtain ⟨_, _, _, permitted⟩ := turn.atTurn_of_submits
    (turn.active turn.ready turn.owned) turn.acting member rfl
  have correct := permitted.2.1
  unfold CountPacketCorrect at correct
  rw [show (localEnvelope deadlines leaks who (control.execution.logs who)
    (control.execution.observe (application setup deadlines leaks) who)
      submission).payload.packet = submission.prepared.packet from rfl] at correct
  cases node : nodeView setup.programOrderGraph event with
  | sample payload law outputEq codeEq =>
      have ownerless := nodeView_sample_actor outputEq codeEq
      rw [turn.owned] at ownerless
      cases ownerless
  | bind owner payload outputEq codeEq =>
      obtain rfl : owner = who :=
        Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans turn.owned)
      obtain ⟨serial, packet⟩ : ∃ serial,
          submission.prepared.packet = .commitment event (owner, .prepared serial) := by
        cases packet : submission.prepared.packet with
        | malformed raw => rw [packet] at correct; exact correct.elim
        | opening other candidate raw =>
            rw [packet] at correct named
            obtain rfl := Option.some.inj named
            simp only [node] at correct
            exact correct.2.elim
        | commitment other candidate =>
            rw [packet] at correct named
            obtain rfl := Option.some.inj named
            obtain ⟨_, _, sender, ⟨serial, prepared⟩, _⟩ := correct
            exact ⟨serial, congrArg _ (Prod.ext sender prepared)⟩
      obtain ⟨free, evidence⟩ := onePacket_commitment_fresh turn.trace owner _ member submission
        rfl packet
      have within := offered_commitment_capacity owner _ _ _
        ((bounds.mem_onePacketActions deadlines leaks owner _ _ _).mp member).1
          submission rfl packet
      obtain ⟨⟨call, opening⟩, request⟩ := submission
      change call = _ at packet
      change request = _ at evidence
      subst packet evidence
      have result := submitted_bindingResult deadlines leaks control.execution owner event payload
        serial opening free
      obtain ⟨value, commitsValue⟩ := encodeEventAction?_commitsValue setup.program event source
        commits action encoded owner payload outputEq
      have opened : opening = some ⟨payload, value⟩ := by
        simp only [packetContent, node] at content
        have same := Option.some.inj (encoded.symm.trans
          (encodeEventAction?_decodeEventAction_eq_some setup.program event _ source content))
        have same := eq_of_heq ((cast_heq _ _).symm.trans
          ((heq_of_eq (commitsValue.symm.trans same)).trans (cast_heq _ _)))
        have read := (Option.some.inj same).trans result
        cases reads : opening.bind fun raw => raw.as? payload with
        | none => rw [reads] at read; cases read
        | some other =>
            rw [reads] at read
            cases read
            obtain ⟨raw, rfl, reads⟩ := Option.bind_eq_some_iff.mp reads
            exact congrArg some (Raw.eq_of_as?_eq_some reads)
      subst opened
      refine ⟨serial, within, ?_⟩
      rw [turn.carrying_binding node (choice := some source) encoded commitsValue serial,
        turn.slot_of_free free]
  | resolve owner payload binding checks outputEq codeEq =>
      obtain rfl : owner = who :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans turn.owned)
      have opens : action = cast (congrArg EventGraph.EventField.Action outputEq.symm) true := by
        rw [← encodeEventAction?_attempts setup.program event source attempts action encoded
          payload outputEq]
        simp
      obtain ⟨_, _, attempted, _, _, _, sent, normal⟩ :=
        turn.carrying_opening node (choice := some source) encoded opens 0
      refine ⟨0, positive, sent.trans (normal.symm.trans ?_)⟩
      exact (onePacket_opening_eq_attempt turn.trace owner event node attempted (by rw [normal])
        _ member submission rfl named).symm

end AtTurn

end Vegas
