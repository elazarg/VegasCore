module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.CanonicalPermits
public import Vegas.Game.OnePacket.History.OwnerView
public import Vegas.Game.OnePacket.History.SentPackets
public import Vegas.Game.OnePacket.Protocol
public import Vegas.Game.DecodedCells

@[expose] public section

/-! # A player who follows the rules is settled

Take a history of the one-packet game whose decoded point is on the intended play of a player.
Then nothing of the player has failed (`Vegas.ownerSettled_of_trace`): its commitments hold values,
and a failed reveal would have excluded it.

If, moreover, an event is ready for which the player has sent nothing, then every slot that
the packets of the player name holds the value stored for its event
(`Vegas.stored_of_named`). On the sequential graph the ready event is the only one that is
not complete, so the named event is. Its binding holds a success, and only that commitment
can name the accepted handle.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

section Settled

omit [Fintype Player] in
private theorem get?_of_some {kind : EventGraph.EventField Player L}
    (ref : EventGraph.FieldRef setup.informationGraph.layout kind)
    {store : EventGraph.Store setup.informationGraph.layout} {value :
      (setup.informationGraph.layout ref.field).Value}
    (stored : store ref.field = some value) :
    ref.get? store = some (cast (congrArg EventGraph.EventField.Value ref.layout_eq) value) := by
  rcases ref with ⟨field, layoutEq⟩
  subst layoutEq
  simp [EventGraph.FieldRef.get?, stored]

omit [Fintype Player] in
/-- A field private to `who` is a binding or a private input of `who`. -/
private theorem privateTo_cases {who : Player} {field : setup.informationGraph.Field}
    (privateTo : PrivateTo who field) :
    (∃ payload, setup.informationGraph.layout field = .binding who payload) ∨
      ∃ payload, setup.informationGraph.layout field = .privateInput who payload := by
  obtain ⟨visible, notPublic⟩ := privateTo
  unfold EventGraph.fieldVisibleTo at visible
  unfold EventGraph.fieldPublic at notPublic
  generalize setup.informationGraph.layout field = kind at visible notPublic ⊢
  cases kind with
  | publicData | publication => exact (notPublic trivial).elim
  | binding owner payload =>
      change owner = who at visible
      exact Or.inl ⟨payload, by rw [visible]⟩
  | privateInput owner payload =>
      change owner = who at visible
      exact Or.inr ⟨payload, by rw [visible]⟩

omit [Fintype Player] in
/-- The contract state of a history satisfies the runtime invariant. -/
theorem invariant_of_trace
    {control : (application setup timeouts leaks).Control}
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control)) :
    ∃ inputs, control.execution.application.Invariant inputs := by
  have native := trace
  change (((reactiveApplication timeouts) leaks).protocol (initialDistribution setup)
    horizon scheduler).Trace (some control) at native
  rw [initialDistribution, serviceInitialDistribution_eq_inputs
    (deps := setup.informationDependencies) setup]
    at native
  obtain ⟨inputs, _supported, valid⟩ := (reactive_history_invariant timeouts) leaks
    (setup.initialDistribution.map setup.eventInputs) horizon scheduler native
  exact ⟨inputs, valid⟩

omit [Fintype Player] in
/-- **No private field of a player who follows the rules stores a failure.** -/
theorem noFailure_of_intendedFor {config : setup.informationGraph.Config}
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point)
    {who : Player} (kept : ProtocolState.IntendedFor who setup.program point) :
    ∀ field, PrivateTo who field → ∀ value, config.store field = some value →
      ¬ (setup.informationGraph.layout field).IsFailure value := by
  classical
  intro field privateTo value stored failed
  rcases privateTo_cases privateTo with ⟨payload, layoutEq⟩ | ⟨payload, layoutEq⟩
  · have general : ∀ (kind : EventGraph.EventField Player L)
        (kindEq : kind = .binding who payload) (current : kind.Value), kind.IsFailure current →
          cast (congrArg EventGraph.EventField.Value kindEq) current = .failure := by
      rintro _ rfl current isFailure
      exact isFailure
    rw [decodedPoint_store decoded] at stored
    let ref : EventGraph.FieldRef setup.informationGraph.layout (.binding who payload) :=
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
/-- Every completed reveal of a player that has not failed retains an actual disclosure. -/
theorem disclosed_of_active {inputs : setup.informationGraph.Inputs}
    {config : setup.informationGraph.Config} (reachable : config.Reachable inputs) {who : Player}
    (active : who ∉ config.defaulted) : ∀ completion ∈ config.history,
      setup.informationGraph.actor? completion.event = some who → ∀ payload
      (outputEq : setup.informationGraph.outputLayout completion.event = .publication payload),
        completion.decision.map (cast (congrArg EventGraph.EventField.Action outputEq)) =
          some true := by
  intro record member owned payload outputEq
  have completed := (config.history_exact record.event).mp
    (List.mem_map_of_mem (f := EventCompletion.event) member)
  obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp
    ((config.output_available record.event).mpr completed)
  let ref : EventGraph.FieldRef setup.informationGraph.layout (.publication payload) :=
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
      exact (active (reachable.defaulted_of_failed_publication record.event who owned publication
        ⟨value, stored, failed⟩)).elim
  | success published =>
      rw [typed] at read
      cases node : nodeView setup.informationGraph record.event with
      | sample sampled law sampleEq codeEq => cases sampleEq.symm.trans outputEq
      | bind owner bindingPayload bindingEq codeEq => cases bindingEq.symm.trans outputEq
      | resolve owner resolved binding checks publicationEq codeEq =>
          have same := EventGraph.EventField.publication.inj (publicationEq.symm.trans outputEq)
          subst resolved
          exact reachable.publication_decision_of_success record member owner payload binding checks
            publicationEq codeEq published read

/-- **A player who follows the rules is settled.** -/
theorem ownerSettled_of_trace {control : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    {point : ProtocolState setup.program}
    (decoded : decodedPoint setup control.execution.application.config = some point) {who : Player}
    (kept : ProtocolState.IntendedFor who setup.program point) :
    OwnerSettled who control.execution.application := by
  obtain ⟨inputs, ⟨reachable, _, _⟩⟩ := invariant_of_trace (timeouts := timeouts)
    ((bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace)
  exact {
    noFailure := noFailure_of_intendedFor decoded kept
    bindAction := fun completion member owner payload outputEq codeEq =>
      reachable.binding_output completion member owner payload outputEq codeEq
    disclosed := disclosed_of_active reachable fun gone =>
      ProtocolState.not_excluded_of_intendedFor who setup.program point kept
        ((mem_defaulted_of_decoded decoded).mpr gone) }

/-- **One own packet per event.** Two packets a player recalls emitting that
name one event are the same packet. -/
theorem ownOutput_eq_of_event {control : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId)
    {first second : Message Player (WitnessedPacket setup.informationGraph)}
    (firstMember : first ∈ (application setup timeouts leaks).outputs (control.execution.logs who))
    (secondMember : second ∈ (application setup timeouts leaks).outputs (control.execution.logs
      who))
    (firstNamed : first.payload.call.event? setup.informationGraph = some event)
    (secondNamed : second.payload.call.event? setup.informationGraph = some event) : first = second
      := by
  have rawTrace := (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup)
    horizon scheduler trace
  have clean := (bounds.onePacketMenu_countClean timeouts leaks scheduler).history
    (initialDistribution setup) horizon (fun state _ => (countClean_initial timeouts) leaks state)
    trace
  have signed := signedCommitments_history timeouts leaks (initialDistribution setup)
    (serviceInitialDistribution_initialized setup) horizon scheduler rawTrace
  obtain ⟨firstEntry, firstEntryMember, firstEmitted⟩ := List.mem_filterMap.mp firstMember
  obtain ⟨secondEntry, secondEntryMember, secondEmitted⟩ := List.mem_filterMap.mp secondMember
  have firstSender := (signed.emissions who firstEntry firstEntryMember first firstEmitted).1
  have secondSender := (signed.emissions who secondEntry secondEntryMember second
    secondEmitted).1
  have sameId : second.id = first.id := by
    by_contra different
    exact onePacket_not_emitsOtherFor (timeouts := timeouts) bounds trace who event first
      firstMember firstNamed
      secondEntry secondEntryMember
      ⟨second, secondEmitted, secondSender.trans firstSender.symm, secondNamed, different⟩
  have firstInput := output_mem_inputs_of_trace (timeouts := timeouts) bounds trace who first
    firstMember
  have secondInput := output_mem_inputs_of_trace (timeouts := timeouts) bounds trace who second
    secondMember
  have nodup := (clean.1.2.2 who) ▸ List.nodup_range
  exact List.inj_on_of_nodup_map nodup
    (List.mem_filter.mpr ⟨firstInput, by simpa using firstSender⟩)
    (List.mem_filter.mpr ⟨secondInput, by simpa using secondSender⟩)
    (congrArg Prod.snd sameId).symm

end Settled

section Openable

/-- **A named slot of a late player who follows the rules holds the value that its event stored.**
Along a history whose decoded point is on the intended play of `who`, and at which some ready event
is named by none of `who`'s packets, the slot that a commitment of `who` names opens to the value of
the committed event. -/
theorem stored_of_named {control : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    {point : ProtocolState setup.program}
    (decoded : decodedPoint setup control.execution.application.config = some point) {who : Player}
    (kept : ProtocolState.IntendedFor who setup.program point)
    (pending : ∃ event, control.execution.application.config.cut.Ready event ∧
      ∀ message ∈ (application setup timeouts leaks).outputs (control.execution.logs who),
        message.payload.call.event? setup.informationGraph ≠ some event)
    {message : Message Player (WitnessedPacket setup.informationGraph)}
    (output : message ∈ (application setup timeouts leaks).outputs (control.execution.logs who))
    {event : setup.informationGraph.EventId} {serial : Nat}
    (call : message.payload.call = .commitment event (who, .prepared serial)) :
    ∃ payload, ∃ layoutEq : setup.informationGraph.outputLayout event = .binding who payload,
      ∃ value, (⟨.inr event, layoutEq⟩ : EventGraph.FieldRef setup.informationGraph.layout
          (.binding who payload)).get? control.execution.application.config.store =
            some (.success value) ∧
        control.execution.application.candidates.lookup (who, .prepared serial) =
          .openable ⟨payload, value⟩ := by
  have rawTrace := (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup)
    horizon scheduler trace
  have clean := (bounds.onePacketMenu_countClean timeouts leaks scheduler).history
    (initialDistribution setup) horizon (fun state _ => (countClean_initial timeouts) leaks state)
    trace
  have signed := signedCommitments_history timeouts leaks (initialDistribution setup)
    (serviceInitialDistribution_initialized setup) horizon scheduler rawTrace
  obtain ⟨entry, entryMember, entryEmitted⟩ := List.mem_filterMap.mp output
  obtain ⟨sender, submission, transmitted, _⟩ :=
    signed.emissions who entry entryMember message entryEmitted
  -- The committed event is complete.
  have input := output_mem_inputs_of_trace (timeouts := timeouts) bounds trace who message output
  have permitted := (countPermits_eq_true_iff _ _).mp (clean.2 message input)
  obtain ⟨tokenEvent, tokenNamed, tokenEq⟩ := (WitnessedPacket.tokenValid_iff _).mp permitted.1
  rw [call] at tokenNamed
  cases Option.some.inj tokenNamed
  obtain ⟨emittedMessage, emittedEq, _, tokens⟩ := ownedRequestsEmitted_history (timeouts :=
    timeouts) bounds trace who entry entryMember submission transmitted
  cases Option.some.inj (entryEmitted.symm.trans emittedEq)
  have done : event ∈ control.execution.application.config.cut.completed := by
    by_contra notDone
    obtain ⟨pendingEvent, pendingReady, unsent⟩ := pending
    have same := setup.informationGraph.sequentialize_ready_unique
      control.execution.application.config.cut ⟨notDone, tokens event tokenEq⟩ pendingReady
    apply unsent message output
    rw [call, ← same]
    rfl
  -- The committed event is a binding of `who` storing a success.
  have correct := permitted.2.1
  unfold CountCallCorrect at correct
  rw [call] at correct
  have owned := correct.1
  rw [sender] at owned
  obtain ⟨payload, layoutEq⟩ : ∃ payload,
      setup.informationGraph.outputLayout event = .binding who payload := by
    unfold bindingOwnedBy at owned
    revert owned
    cases setup.informationGraph.outputLayout event with
    | binding owner payload =>
        intro owned
        exact ⟨payload, by rw [of_decide_eq_true owned]⟩
    | publicData | privateInput | publication => intro owned; cases owned
  have present := (control.execution.application.config.output_available event).mpr done
  obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp present
  have notFailed := noFailure_of_intendedFor decoded kept (.inr event)
    (privateTo_of_binding layoutEq) value stored
  let ref : EventGraph.FieldRef setup.informationGraph.layout (.binding who payload) :=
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
    ((reactiveBindingInvariant timeouts) leaks).history (initialDistribution setup) horizon
      scheduler (fun state member => by
        obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ member
        exact State.initial_bindingInvariant _) rawTrace
  obtain ⟨handle, accepted, handleOwner, lookup⟩ := valid.success_provenance ref bound read
  obtain ⟨committed, committedOutput, committedCall⟩ := signed.acceptedSigned event handle accepted
  rw [handleOwner] at committedOutput
  have sameMessage := ownOutput_eq_of_event (timeouts := timeouts) trace who event output
    committedOutput (by rw [call]; rfl) (by rw [committedCall]; rfl)
  subst sameMessage
  rw [call] at committedCall
  cases committedCall
  exact ⟨payload, layoutEq, bound, read, lookup⟩

end Openable

end Vegas
