module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.CanonicalPermits
public import Vegas.Game.OnePacket.History.OwnerView
public import Vegas.Game.OnePacket.History.SentPackets
public import Vegas.Game.OnePacket.Protocol
public import Vegas.Game.Replay.Variables

@[expose] public section

/-! # A player who follows the rules is settled

Take a history of the one-packet game whose decoded point is on the abstract play of a player.
Then nothing of the player has failed (`Vegas.ownerSettled_of_trace`): its commitments hold values,
and a failed reveal would have disqualified it.

If, moreover, an event is ready for which the player has sent nothing, then every slot that
the packets of the player name holds the value stored for its event
(`Vegas.stored_of_named`). On the sequential graph the ready event is the only one that is
not complete, so the named event is. Its binding holds a success, and only that commitment
can name the accepted handle.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

section Settled

omit [Fintype Player] in
private theorem get?_of_some {kind : EventGraph.EventField Player L}
    (ref : EventGraph.FieldRef setup.programOrderGraph.layout kind)
    {store : EventGraph.Store setup.programOrderGraph.layout} {value :
      (setup.programOrderGraph.layout ref.field).Value}
    (stored : store ref.field = some value) :
    ref.get? store = some (cast (congrArg EventGraph.EventField.Value ref.layout_eq) value) := by
  rcases ref with ⟨field, layoutEq⟩
  subst layoutEq
  simp [EventGraph.FieldRef.get?, stored]

omit [Fintype Player] in
/-- A field private to `who` is a binding or a private input of `who`. -/
private theorem privateTo_cases {who : Player} {field : setup.programOrderGraph.Field}
    (privateTo : PrivateTo who field) :
    (∃ payload, setup.programOrderGraph.layout field = .binding who payload) ∨
      ∃ payload, setup.programOrderGraph.layout field = .privateInput who payload := by
  obtain ⟨visible, notPublic⟩ := privateTo
  unfold EventGraph.fieldVisibleTo at visible
  unfold EventGraph.fieldPublic at notPublic
  generalize setup.programOrderGraph.layout field = kind at visible notPublic ⊢
  cases kind with
  | publicData | publication => exact (notPublic trivial).elim
  | binding owner payload =>
      change owner = who at visible
      exact Or.inl ⟨payload, by rw [visible]⟩
  | privateInput owner payload =>
      change owner = who at visible
      exact Or.inr ⟨payload, by rw [visible]⟩

omit [Fintype Player] in
/-- The contract state of a history satisfies the ledger invariant. -/
theorem invariant_of_trace
    {control : (application setup deadlines leaks).Control}
    (trace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace
      (some control)) :
    ∃ inputs, control.execution.application.Invariant inputs := by
  have onLedger := trace
  change ((reactiveApplication deadlines leaks).protocol (initialDistribution setup)
    horizon builder).Trace (some control) at onLedger
  obtain ⟨inputs, _supported, valid⟩ := reactive_history_invariant deadlines leaks
    (setup.initialDistribution.map setup.eventInputs) horizon builder onLedger
  exact ⟨inputs, valid⟩

omit [Fintype Player] in
/-- **No private field of a player who follows the rules stores a failure.** -/
theorem noFailure_of_regularFor {config : setup.programOrderGraph.Config}
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point)
    {who : Player} (kept : ProtocolState.RegularFor who setup.program point) :
    ∀ field, PrivateTo who field → ∀ value, config.store field = some value →
      ¬ (setup.programOrderGraph.layout field).IsFailure value := by
  classical
  intro field privateTo value stored failed
  rcases privateTo_cases privateTo with ⟨payload, layoutEq⟩ | ⟨payload, layoutEq⟩
  · have general : ∀ (kind : EventGraph.EventField Player L)
        (kindEq : kind = .binding who payload) (current : kind.Value), kind.IsFailure current →
          cast (congrArg EventGraph.EventField.Value kindEq) current = .failure := by
      rintro _ rfl current isFailure
      exact isFailure
    rw [decodedPoint_store decoded] at stored
    let ref : EventGraph.FieldRef setup.programOrderGraph.layout (.binding who payload) :=
      ⟨field, layoutEq⟩
    obtain ⟨_, read⟩ := pointStore_binding_success kept ref (Option.isSome_iff_exists.mpr
      ⟨value, stored⟩)
    cases (general _ layoutEq value failed).symm.trans
      (Option.some.inj ((get?_of_some ref stored).symm.trans read))
  · have general : ∀ (kind : EventGraph.EventField Player L)
        (_ : kind = .privateInput who payload) (current : kind.Value),
          ¬ kind.IsFailure current := by
      rintro _ rfl current isFailure
      exact isFailure
    exact general _ layoutEq value failed

omit [Fintype Player] in
/-- Every completed reveal of a player that has not failed retains an actual attempt. -/
theorem attempted_of_active {inputs : setup.programOrderGraph.Inputs}
    {config : setup.programOrderGraph.Config} (reachable : config.Reachable inputs) {who : Player}
    (active : who ∉ config.disqualified) : ∀ completion ∈ config.history,
      setup.programOrderGraph.actor? completion.event = some who → ∀ payload
      (outputEq : setup.programOrderGraph.outputLayout completion.event = .publication payload),
        completion.decision.map (cast (congrArg EventGraph.EventField.Action outputEq)) =
          some true := by
  intro record member owned payload outputEq
  have completed := (config.history_exact record.event).mp
    (List.mem_map_of_mem (f := EventCompletion.event) member)
  obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp
    ((config.output_available record.event).mpr completed)
  let ref : EventGraph.FieldRef setup.programOrderGraph.layout (.publication payload) :=
    ⟨.inr record.event, outputEq⟩
  have read := get?_of_some ref (store := config.store) stored
  cases typed : cast (congrArg EventGraph.EventField.Value outputEq) value with
  | failure =>
      have general : ∀ kind : EventGraph.EventField Player L,
          ∀ same : kind = .publication payload, ∀ current : kind.Value,
          cast (congrArg EventGraph.EventField.Value same) current = .failure →
            kind.IsPublication ∧ kind.FailedValue current := by
        rintro _ rfl current failed
        exact ⟨trivial, congrArg PublicationResult.isFailure failed⟩
      obtain ⟨publication, failed⟩ := general _ outputEq value typed
      exact (active (reachable.disqualified_of_failed_publication record.event who owned publication
        ⟨value, stored, failed⟩)).elim
  | success published =>
      rw [typed] at read
      cases node : nodeView setup.programOrderGraph record.event with
      | sample sampled law sampleEq codeEq => cases sampleEq.symm.trans outputEq
      | bind owner bindingPayload bindingEq codeEq => cases bindingEq.symm.trans outputEq
      | resolve owner resolved binding checks publicationEq codeEq =>
          have same := EventGraph.EventField.publication.inj (publicationEq.symm.trans outputEq)
          subst resolved
          exact reachable.publication_decision_of_success record member owner payload binding checks
            publicationEq codeEq published read

/-- **A player who follows the rules is settled.** -/
theorem ownerSettled_of_trace {control : (application setup deadlines leaks).Control}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace (some control))
    {point : ProtocolState setup.program}
    (decoded : decodedPoint setup control.execution.application.config = some point) {who : Player}
    (kept : ProtocolState.RegularFor who setup.program point) :
    OwnerSettled who control.execution.application := by
  obtain ⟨inputs, ⟨reachable, _, _⟩⟩ := invariant_of_trace (deadlines := deadlines)
    ((bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup) horizon builder
      trace)
  exact {
    noFailure := noFailure_of_regularFor decoded kept
    bindAction := fun completion member owner payload outputEq codeEq =>
      reachable.binding_output completion member owner payload outputEq codeEq
    attempted := attempted_of_active reachable fun gone =>
      ProtocolState.not_disqualified_of_regularFor who setup.program point kept
        ((mem_disqualified_of_decoded decoded).mpr gone) }

/-- **One own packet per event.** Two packets a player recalls emitting that
name one event are the same packet. -/
theorem ownOutput_eq_of_event {control : (application setup deadlines leaks).Control}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace (some control))
    (who : Player) (event : setup.programOrderGraph.EventId)
    {first second : Message Player (EnvelopeContent setup.programOrderGraph)}
    (firstMember : first ∈ (application setup deadlines leaks).outputs (control.execution.logs who))
    (secondMember : second ∈ (application setup deadlines leaks).outputs (control.execution.logs
      who))
    (firstNamed : first.payload.packet.event? setup.programOrderGraph = some event)
    (secondNamed : second.payload.packet.event? setup.programOrderGraph = some event) : first =
      second := by
  have rawTrace := (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup)
    horizon builder trace
  have clean := (bounds.onePacketMenu_countClean deadlines leaks builder).history
    (initialDistribution setup) horizon (fun state _ => countClean_initial deadlines leaks state)
    trace
  have signed := signedCommitments_history deadlines leaks (initialDistribution setup)
    (ledgerInitialDistribution_initialized setup) horizon builder rawTrace
  obtain ⟨firstEntry, firstEntryMember, firstEmitted⟩ := List.mem_filterMap.mp firstMember
  obtain ⟨secondEntry, secondEntryMember, secondEmitted⟩ := List.mem_filterMap.mp secondMember
  have firstSender := (signed.emissions who firstEntry firstEntryMember first firstEmitted).1
  have secondSender := (signed.emissions who secondEntry secondEntryMember second
    secondEmitted).1
  have sameId : second.id = first.id := by
    by_contra different
    exact onePacket_not_emitsOtherFor (deadlines := deadlines) bounds trace who event first
      firstMember firstNamed
      secondEntry secondEntryMember
      ⟨second, secondEmitted, secondSender.trans firstSender.symm, secondNamed, different⟩
  have firstInput := output_mem_inputs_of_trace (deadlines := deadlines) bounds trace who first
    firstMember
  have secondInput := output_mem_inputs_of_trace (deadlines := deadlines) bounds trace who second
    secondMember
  have nodup := (clean.1.2.2 who) ▸ List.nodup_range
  exact List.inj_on_of_nodup_map nodup
    (List.mem_filter.mpr ⟨firstInput, by simpa using firstSender⟩)
    (List.mem_filter.mpr ⟨secondInput, by simpa using secondSender⟩)
    (congrArg Prod.snd sameId).symm

end Settled

section Openable

/-- **A named slot of a late player who follows the rules holds the value that its event stored.**
Along a history whose decoded point is on the abstract play of `who`, and at which some ready event
is named by none of `who`'s packets, the slot that a commitment of `who` names opens to the value of
the committed event. -/
theorem stored_of_named {control : (application setup deadlines leaks).Control}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace (some control))
    {point : ProtocolState setup.program}
    (decoded : decodedPoint setup control.execution.application.config = some point) {who : Player}
    (kept : ProtocolState.RegularFor who setup.program point)
    (pending : ∃ event, control.execution.application.config.cut.Ready event ∧
      ∀ message ∈ (application setup deadlines leaks).outputs (control.execution.logs who),
        message.payload.packet.event? setup.programOrderGraph ≠ some event)
    {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (output : message ∈ (application setup deadlines leaks).outputs (control.execution.logs who))
    {event : setup.programOrderGraph.EventId} {serial : Nat}
    (packet : message.payload.packet = .commitment event (who, .prepared serial)) :
    ∃ payload, ∃ layoutEq : setup.programOrderGraph.outputLayout event = .binding who payload,
      ∃ value, (⟨.inr event, layoutEq⟩ : EventGraph.FieldRef setup.programOrderGraph.layout
          (.binding who payload)).get? control.execution.application.config.store =
            some (.success value) ∧
        control.execution.application.candidates.lookup (who, .prepared serial) =
          .openable ⟨payload, value⟩ := by
  have rawTrace := (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup)
    horizon builder trace
  have clean := (bounds.onePacketMenu_countClean deadlines leaks builder).history
    (initialDistribution setup) horizon (fun state _ => countClean_initial deadlines leaks state)
    trace
  have signed := signedCommitments_history deadlines leaks (initialDistribution setup)
    (ledgerInitialDistribution_initialized setup) horizon builder rawTrace
  obtain ⟨entry, entryMember, entryEmitted⟩ := List.mem_filterMap.mp output
  obtain ⟨sender, submission, transmitted, _⟩ :=
    signed.emissions who entry entryMember message entryEmitted
  -- The committed event is complete.
  have input := output_mem_inputs_of_trace (deadlines := deadlines) bounds trace who message output
  have permitted := (countPermits_eq_true_iff _ _).mp (clean.2 message input)
  obtain ⟨credentialEvent, credentialNamed, credentialEq⟩ := (EnvelopeContent.credentialValid_iff
    _).mp permitted.1
  rw [packet] at credentialNamed
  cases Option.some.inj credentialNamed
  obtain ⟨emittedMessage, emittedEq, _, credentials⟩ := ownedRequestsEmitted_history (deadlines :=
    deadlines) bounds trace who entry entryMember submission transmitted
  cases Option.some.inj (entryEmitted.symm.trans emittedEq)
  have done : event ∈ control.execution.application.config.cut.completed := by
    by_contra notDone
    obtain ⟨pendingEvent, pendingReady, unsent⟩ := pending
    have same := setup.programOrderGraph.sequentialize_ready_unique
      control.execution.application.config.cut ⟨notDone, credentials event credentialEq⟩
      pendingReady
    apply unsent message output
    rw [packet, ← same]
    rfl
  -- The committed event is a binding of `who` storing a success.
  have correct := permitted.2.1
  unfold CountPacketCorrect at correct
  rw [packet] at correct
  have owned := correct.1
  rw [sender] at owned
  obtain ⟨payload, layoutEq⟩ : ∃ payload,
      setup.programOrderGraph.outputLayout event = .binding who payload := by
    unfold bindingOwnedBy at owned
    revert owned
    cases setup.programOrderGraph.outputLayout event with
    | binding owner payload =>
        intro owned
        exact ⟨payload, by rw [of_decide_eq_true owned]⟩
    | publicData | privateInput | publication => intro owned; cases owned
  have present := (control.execution.application.config.output_available event).mpr done
  obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp present
  have notFailed := noFailure_of_regularFor decoded kept (.inr event)
    (privateTo_of_binding layoutEq) value stored
  let ref : EventGraph.FieldRef setup.programOrderGraph.layout (.binding who payload) :=
    ⟨.inr event, layoutEq⟩
  have read := get?_of_some ref (store := control.execution.application.config.store) stored
  have general : ∀ (kind : EventGraph.EventField Player L)
      (kindEq : kind = .binding who payload) (current : kind.Value),
        ¬ kind.IsFailure current → ∃ bound,
          cast (congrArg EventGraph.EventField.Value kindEq) current = .success bound := by
    rintro _ rfl current notFailure
    cases current with
    | failure => exact (notFailure rfl).elim
    | success bound => exact ⟨bound, rfl⟩
  obtain ⟨bound, success⟩ := general _ layoutEq value notFailed
  change ref.get? control.execution.application.config.store =
    some (cast (congrArg EventGraph.EventField.Value layoutEq) value) at read
  rw [success] at read
  have valid : control.execution.application.BindingInvariant :=
    (reactiveBindingInvariant deadlines leaks).history (initialDistribution setup) horizon
      builder (fun state member => by
        obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ member
        exact State.initial_bindingInvariant _) rawTrace
  obtain ⟨handle, accepted, handleOwner, lookup⟩ := valid.success_provenance ref bound read
  obtain ⟨committed, committedOutput, committedPacket⟩ :=
    signed.acceptedSigned event handle accepted
  rw [handleOwner] at committedOutput
  have sameMessage := ownOutput_eq_of_event (deadlines := deadlines) trace who event output
    committedOutput (by rw [packet]; rfl) (by rw [committedPacket]; rfl)
  subst sameMessage
  rw [packet] at committedPacket
  cases committedPacket
  exact ⟨payload, layoutEq, bound, read, lookup⟩

end Openable

end Vegas
