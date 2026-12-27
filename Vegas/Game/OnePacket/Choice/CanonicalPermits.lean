module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Menu.GuardedResponse
public import Vegas.Ledger.Audit.OnePacketMenu
public import Vegas.Ledger.Response.OpeningWindow

@[expose] public section

/-! # Canonical decisions are permitted

The count rule accepts one well-formed packet of a player per event. At its turn, for an event it
has not submitted for, the canonical decision of a player transmits a packet that the rule permits
(`Vegas.canonicalResponse_countPermits`): it carries the credential of the event, a commitment
names a fresh slot, and an opening opens the accepted handle with its certificate. Some slot is
always fresh (`Vegas.onePacket_canonicalFreshSlot_exists`). Conversely, a player of the one-packet
game never sends two packets for one event (`Vegas.onePacket_not_emitsOtherFor`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability Interaction GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Permits

variable (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph) {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph setup deps)))

/-- The ledger's initial law consists of initial ledger states. -/
theorem ledgerInitialDistribution_initialized (state : Ledger.State
    (compiledGraph setup deps))
    (supported : state ∈ (ledgerInitialDistribution setup deps).support) :
    ∃ inputs, state = Ledger.State.initial inputs := by
  obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
  exact ⟨_, rfl⟩

variable {setup deadlines leaks}

/-- An own output is an earlier own packet of every packet the owner emits
next. -/
theorem earlierOwnPacket_of_output {horizon : Nat}
    {builder : (ledgerApplication setup deps duration leaks).Builder}
    {control : (ledgerApplication setup deps duration leaks).Control}
    (trace : ((ledgerApplication setup deps duration leaks).protocol
      (ledgerInitialDistribution setup deps) horizon builder).Trace (some control))
    (who : Player) (payload : EnvelopeContent (compiledGraph setup deps))
    (other : Message Player (EnvelopeContent (compiledGraph setup deps)))
    (member : other ∈ (ledgerApplication setup deps duration leaks).outputs
      (control.execution.logs who)) :
    EarlierOwnPacket ((ledgerApplication setup deps duration leaks).outputs
        (control.execution.logs who))
      ⟨(who, control.execution.network.nextSerial who), payload⟩ other := by
  have recalled := (countRecall_history (ledgerDeadlines setup deps duration)) leaks trace
  have signed := signedCommitments_history (ledgerDeadlines setup deps duration) leaks
    (ledgerInitialDistribution setup deps) (ledgerInitialDistribution_initialized setup) horizon
      builder trace
  obtain ⟨entry, entryMember, emitted⟩ := List.mem_filterMap.mp member
  have sender := (signed.emissions who entry entryMember other emitted).1
  have input : other ∈ control.execution.network.inputs := by
    rw [← recalled.1 who] at member
    exact (List.mem_filter.mp member).1
  refine ⟨member, sender, ?_⟩
  have lower := recalled.2.2.serial_lt input
  rw [sender] at lower
  exact lower

/-- The packet any own output carries names the event its recalled
submission named. -/
theorem output_event {horizon : Nat}
    {builder : (ledgerApplication setup deps duration leaks).Builder}
    {control : (ledgerApplication setup deps duration leaks).Control}
    (trace : ((ledgerApplication setup deps duration leaks).protocol
      (ledgerInitialDistribution setup deps) horizon builder).Trace (some control))
    (who : Player) (event : (compiledGraph setup deps).EventId)
    (unsent : (eventRecorded (ledgerDeadlines setup deps duration)) leaks
      (control.execution.logs who) event = false)
    (other : Message Player (EnvelopeContent (compiledGraph setup deps)))
    (member : other ∈ (ledgerApplication setup deps duration leaks).outputs
      (control.execution.logs who)) :
    other.payload.packet.event? (compiledGraph setup deps) ≠ some event := by
  have signed := signedCommitments_history (ledgerDeadlines setup deps duration) leaks
    (ledgerInitialDistribution setup deps) (ledgerInitialDistribution_initialized setup) horizon
      builder trace
  obtain ⟨entry, entryMember, emitted⟩ := List.mem_filterMap.mp member
  obtain ⟨_, material, transmission, call⟩ := signed.emissions who entry entryMember other emitted
  have notSubmitted : (submittedEvent? (ledgerDeadlines setup deps duration)) leaks entry.action ≠
      some event := by
    intro submitted
    have recorded : (eventRecorded (ledgerDeadlines setup deps duration)) leaks
        (control.execution.logs who) event = true :=
      List.any_eq_true.mpr ⟨entry, entryMember, by simp [submitted]⟩
    rw [unsent] at recorded
    cases recorded
  intro named
  apply notSubmitted
  unfold Ledger.submittedEvent?
  rw [transmission]
  change material.prepared.packet.event? (compiledGraph setup deps) = some event
  rw [← call]
  exact named

/-- **A canonical decision is a permitted first packet.** At every history of
the ledger, under arbitrary responses and builder choices, the
canonical decision of `who` at its turn `event`, for which its recall has not
submitted, transmits a packet whose local envelope the count verdict permits
against `who`'s earlier packets. -/
theorem canonicalResponse_countPermits {horizon : Nat}
    {builder : (ledgerApplication setup deps duration leaks).Builder}
    {control : (ledgerApplication setup deps duration leaks).Control}
    (trace : ((ledgerApplication setup deps duration leaks).protocol
      (ledgerInitialDistribution setup deps) horizon builder).Trace (some control))
    (who : Player) (event : (compiledGraph setup deps).EventId)
    (turn : control.execution.application.publicView.ownTurn? who = some event)
    (unsent : (eventRecorded (ledgerDeadlines setup deps duration)) leaks
      (control.execution.logs who) event = false)
    (action : (compiledGraph setup deps).Action event)
    (material : (ledgerApplication setup deps duration leaks).Submission)
    (submits : ((canonicalResponse (ledgerDeadlines setup deps duration)) leaks who
      (control.execution.logs who)
      (control.execution.observe (ledgerApplication setup deps duration leaks) who) event
      action).transmission = some material) :
    countPermits ((ledgerApplication setup deps duration leaks).outputs
        (control.execution.logs who))
      ((localEnvelope (ledgerDeadlines setup deps duration)) leaks who (control.execution.logs who)
        (control.execution.observe (ledgerApplication setup deps duration leaks) who)
        material) = true := by
  have recalled := (countRecall_history (ledgerDeadlines setup deps duration)) leaks trace
  have signed := signedCommitments_history (ledgerDeadlines setup deps duration) leaks
    (ledgerInitialDistribution setup deps) (ledgerInitialDistribution_initialized setup) horizon
      builder trace
  have bindingValid := ((reactiveBindingInvariant (ledgerDeadlines setup deps duration))
    leaks).history
    (ledgerInitialDistribution setup deps) horizon builder (fun state member => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ member
      exact State.initial_bindingInvariant _) trace
  have readyView := (PublicView.ownTurn?_spec _ who event turn).1
  have owned := (PublicView.ownTurn?_spec _ who event turn).2
  have ready := (control.execution.application.publicView_eventReady event).mp readyView
  have activeView := (canonicalResponse_active (ledgerDeadlines setup deps duration)) leaks
    who (control.execution.logs who)
    (control.execution.observe (ledgerApplication setup deps duration leaks) who)
    event action material submits
  have active : who ∉ control.execution.application.config.disqualified := activeView
  rw [(localEnvelope_eq_of_recall (ledgerDeadlines setup deps duration)) leaks control.execution
    recalled.1 recalled.2.1 who material]
  -- The transmitted packet names the event.
  have named : material.prepared.packet.event? (compiledGraph setup deps) = some event := by
    rcases (canonicalResponse_cases (ledgerDeadlines setup deps duration)) leaks who
        (control.execution.logs who)
        (control.execution.observe (ledgerApplication setup deps duration leaks) who) event
        action with silent | submitted
    · rw [silent] at submits
      cases submits
    · unfold Ledger.submittedEvent? at submitted
      rw [submits] at submitted
      exact submitted
  have emittedPacket : ((ledgerApplication setup deps duration leaks).packet
      ((ledgerApplication setup deps duration leaks).submit control.execution.application who
        material) who (control.execution.network.known who) material).packet =
      material.prepared.packet := rfl
  have credential : ((ledgerApplication setup deps duration leaks).packet
      ((ledgerApplication setup deps duration leaks).submit control.execution.application who
        material) who (control.execution.network.known who) material).credential = some
        ⟨event⟩ := by
    rw [(reactiveApplication_packet_credential (ledgerDeadlines setup deps duration)) leaks]
    exact control.execution.application.publicView_credentialFor_of_ready _ event named ready
  apply (countPermits_eq_true_iff _ _).mpr
  refine ⟨(EnvelopeContent.credentialValid_iff _).mpr
    ⟨event, emittedPacket ▸ named, credential⟩, ?_, ?_⟩
  rotate_left
  · intro other earlier
    change other.payload.packet.event? (compiledGraph setup deps) ≠
      ((ledgerApplication setup deps duration leaks).packet
        ((ledgerApplication setup deps duration leaks).submit control.execution.application who
          material) who (control.execution.network.known who) material).packet.event?
        (compiledGraph setup deps)
    rw [emittedPacket, named]
    exact output_event trace who event unsent other earlier.1
  cases node : nodeView (compiledGraph setup deps) event with
  | sample payload law outputEq codeEq =>
      have none := nodeView_sample_actor outputEq codeEq
      rw [owned] at none
      cases none
  | bind actor payload outputEq codeEq =>
      have actorEq : actor = who :=
        Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
      subst actorEq
      obtain ⟨choice, rfl⟩ : ∃ choice : Option (PublicationResult (L.Val payload)),
          action = cast (congrArg EventGraph.EventField.Action outputEq.symm) choice :=
        ⟨cast (congrArg EventGraph.EventField.Action outputEq) action, by simp⟩
      cases choice with
      | none =>
          rw [(canonicalResponse_binding_none (ledgerDeadlines setup deps duration)) leaks
            actor _ _ event actor payload outputEq codeEq node] at submits
          cases submits
      | some choice =>
        cases selected : canonicalFreshSlot actor
            (control.execution.observe (ledgerApplication setup deps duration leaks)
              actor).application with
        | none =>
            simp only [Ledger.canonicalResponse,
              Ledger.canonicalAction, ite_eq_right activeView,
              node, cast_cast, cast_eq, Option.bind_some, selected, Option.map_none,
              ReactiveApplication.SubmissionNormalization.action] at submits
            cases submits
        | some serial =>
            have fresh := canonicalFreshSlot_spec actor _ serial selected
            rw [(canonicalResponse_binding (ledgerDeadlines setup deps duration)) leaks actor
              (control.execution.logs actor)
              (control.execution.observe (ledgerApplication setup deps duration leaks) actor) event
              payload outputEq codeEq node activeView serial selected choice] at submits
            cases Option.some.inj submits
            rw [reactiveApplication_packet_none]
            refine ⟨?_, rfl, rfl, ⟨serial, rfl⟩, ?_⟩
            · have layout : setup.dataflowGraph.outputLayout event = .binding actor payload :=
                outputEq
              simp [bindingOwnedBy, layout, Message.sender]
            · intro other earlier named samePacket
              exact signed.ownFixed actor other earlier.1 named (.prepared serial) samePacket fresh
  | resolve actor payload binding checks outputEq codeEq =>
      have actorEq : actor = who :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      subst actorEq
      rw [(canonicalResponse_eq_of_not_bind (ledgerDeadlines setup deps duration)) leaks
        actor
        (control.execution.logs actor)
        (control.execution.observe (ledgerApplication setup deps duration leaks) actor) event
        action
        (fun _ _ _ _ bind => by rw [node] at bind; cases bind)] at submits
      unfold Ledger.clientResponse Ledger.clientAction at submits
      simp only [ite_eq_right activeView, node] at submits
      rcases reactiveResolutionPacket_shape actor event payload binding checks outputEq action
          (control.execution.observe (ledgerApplication setup deps duration leaks)
              actor).application with ⟨candidate, raw, packet⟩ | packet
      · obtain ⟨_, isTrue, _, value, localStored, associated, handleOwner, rawEq⟩ :=
          reactiveResolutionPacket_opening_spec actor event payload binding checks outputEq action
            (control.execution.observe (ledgerApplication setup deps duration leaks)
                actor).application event candidate raw packet
        subst rawEq
        have stored : binding.get? control.execution.application.config.store =
            some (.success value) := by
          change binding.get? ((compiledGraph setup deps).playerStore actor
            control.execution.application.config.store) = _ at localStored
          rwa [binding.get?_playerStore actor control.execution.application.config.store rfl]
            at localStored
        obtain ⟨handle, associatedHandle, _, fixed⟩ :=
          bindingValid.success_provenance binding value stored
        have handleEq : handle = candidate := by
          have same : control.execution.application.accepted binding.field = some candidate :=
              associated
          rw [associatedHandle] at same
          exact Option.some.inj same
        subst handleEq
        have actionEq : action =
            cast (congrArg EventGraph.EventField.Action outputEq.symm) true := by
          rw [← isTrue, cast_cast, cast_eq]
        subst actionEq
        have decision := (clientResponse_authentic_opening (ledgerDeadlines setup deps duration))
            leaks control.execution recalled.1 actor event payload binding checks outputEq codeEq
                node
            handle value associatedHandle handleOwner fixed active stored
        have materialEq : material =
            (attemptSubmission (.opening event handle ⟨payload, value⟩)).normalizeReactive
              actor ((ledgerApplication setup deps duration leaks).observePlayer
                  control.execution.application actor)
              (control.execution.network.known actor) := by
          have transmission := congrArg ReactiveApplication.Action.transmission decision
          unfold Ledger.clientResponse Ledger.clientAction
            at transmission
          simp only [ite_eq_right activeView, node] at transmission
          rw [transmission] at submits
          cases submits
          rfl
        subst materialEq
        have packetEq : (ledgerApplication setup deps duration leaks).packet
            ((ledgerApplication setup deps duration leaks).submit control.execution.application
              actor
            ((attemptSubmission (.opening event handle ⟨payload, value⟩)).normalizeReactive
              actor ((ledgerApplication setup deps duration leaks).observePlayer
                  control.execution.application actor)
              (control.execution.network.known actor)))
            actor (control.execution.network.known actor)
            ((attemptSubmission (.opening event handle ⟨payload, value⟩)).normalizeReactive
              actor ((ledgerApplication setup deps duration leaks).observePlayer
                  control.execution.application actor)
              (control.execution.network.known actor)) =
              ⟨.opening event handle ⟨payload, value⟩, some ⟨handle, ⟨payload, value⟩⟩,
                control.execution.application.publicView.credentialFor
                  (.opening event handle ⟨payload, value⟩)⟩ := by
          have emitted := Submission.normalizeReactive_emit
              (ledgerDeadlines setup deps duration) leaks control.execution.application actor
              (control.execution.network.known actor)
              (attemptSubmission (.opening event handle ⟨payload, value⟩))
          have packet := (windowOpening_packet (ledgerDeadlines setup deps duration)) leaks actor
            event
              handle ⟨payload, value⟩ control.execution.application
                  (control.execution.network.known actor)
              handleOwner fixed
          exact emitted.trans packet
        rw [packetEq]
        refine ⟨by simp only [certifiedOpening, decide_true], ?_⟩
        simp only [node]
        refine ⟨by trivial, by trivial, ?_⟩
        cases field : binding.field with
        | inl input =>
            rw [field] at associatedHandle
            have slot := signed.inputHandles input handle associatedHandle
            change handle = (actor, .initial input)
            rw [← handleOwner, ← slot]
        | inr bindEvent =>
            rw [field] at associatedHandle
            obtain ⟨other, member, call⟩ := signed.acceptedSigned bindEvent handle associatedHandle
            rw [handleOwner] at member
            exact ⟨other, earlierOwnPacket_of_output trace actor _ other member, call⟩
      · rw [packet] at submits
        cases submits

end Permits

section

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph} {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph setup deps))}

section OnePacket

variable [Fintype Player] {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  (bounds : MessageBounds setup.programOrderGraph)

/-- **One packet per event.** At a history of the one-packet game of the
supplied ledger, under any builder, no entry of a player's recall emits a
packet for an event other than a given own packet for that event. -/
theorem onePacket_not_emitsOtherFor {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder} {control : (application setup
      deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (who : Player) (event : setup.programOrderGraph.EventId)
    (message : Message Player (EnvelopeContent setup.programOrderGraph))
    (member : message ∈ (application setup deadlines leaks).outputs (control.execution.logs who))
    (named : message.payload.packet.event? setup.programOrderGraph = some event)
    (entry : (application setup deadlines leaks).PlayerEntry) (_ : entry ∈ control.execution.logs
      who) :
    ¬ EmitsOtherFor deadlines leaks entry event message.id := by
  rintro ⟨other, emitted, sender, otherNamed, different⟩
  have rawTrace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
    builder).Trace
      (some control) :=
    (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup) horizon builder
      trace
  have clean := (bounds.onePacketMenu_countClean deadlines leaks builder).history
    (initialDistribution setup) horizon (fun state _ => countClean_initial deadlines leaks state)
    trace
  have recalled := clean.1
  have signed := signedCommitments_history deadlines leaks (initialDistribution setup)
    (ledgerInitialDistribution_initialized setup) horizon builder rawTrace
  -- Both packets are inputs of the network, signed by `who`.
  have messageSender : message.sender = who := by
    obtain ⟨recorded, recordedMember, recordedEmitted⟩ := List.mem_filterMap.mp member
    exact (signed.emissions who recorded recordedMember message recordedEmitted).1
  have otherMember : other ∈ (application setup deadlines leaks).outputs (control.execution.logs
    who) :=
    List.mem_filterMap.mpr ⟨entry, by assumption, emitted⟩
  have inputOf (packet : Message Player (EnvelopeContent setup.programOrderGraph))
      (output : packet ∈ (application setup deadlines leaks).outputs (control.execution.logs who)) :
      packet ∈ control.execution.network.inputs := by
    rw [← recalled.1 who] at output
    exact (List.mem_filter.mp output).1
  have otherSender : other.sender = who := sender.trans messageSender
  have serials : other.id.2 ≠ message.id.2 := by
    intro same
    apply different
    exact Prod.ext (otherSender.trans messageSender.symm) same
  -- The later of the two packets is not first for the event.
  have firstFor (packet earlierPacket : Message Player (EnvelopeContent setup.programOrderGraph))
      (packetInput : packet ∈ control.execution.network.inputs)
      (earlierInput : earlierPacket ∈ control.execution.network.inputs)
      (sameSender : earlierPacket.sender = packet.sender)
      (lower : earlierPacket.id.2 < packet.id.2) :
      earlierPacket.payload.packet.event? setup.programOrderGraph ≠
        packet.payload.packet.event? setup.programOrderGraph := by
    have permitted := (countPermits_eq_true_iff _ _).mp (clean.2 packet packetInput)
    exact permitted.2.2 earlierPacket ⟨earlierInput, sameSender, lower⟩
  rcases Nat.lt_or_gt_of_ne serials with lower | higher
  · exact firstFor message other (inputOf message member) (inputOf other otherMember)
      (otherSender.trans messageSender.symm) lower (otherNamed.trans named.symm)
  · exact firstFor other message (inputOf other otherMember) (inputOf message member)
      (messageSender.trans otherSender.symm) higher (named.trans otherNamed.symm)

end OnePacket

end

section FreshSlot

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  [Fintype Player] {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

/-- **The canonical slot exists.** Along every history of the one-packet game,
every player has a canonical slot. -/
theorem onePacket_canonicalFreshSlot_exists {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (who : Player) :
    ∃ serial, canonicalFreshSlot who
      (control.execution.observe (application setup deadlines leaks) who).application = some serial
        := by
  have rawTrace := (bounds.onePacketMenu deadlines leaks).toRawTrace
    (initialDistribution setup) horizon
    builder trace
  have recalled := candidateRecall_history deadlines leaks
    (setup.initialDistribution.map setup.eventInputs)
    horizon builder rawTrace
  obtain ⟨serial, _bound, fresh⟩ := reactiveFreshSlot_le_recall deadlines leaks
    control.execution who recalled
  exact canonicalFreshSlot_isSome who _ serial fresh

end FreshSlot

end Vegas
