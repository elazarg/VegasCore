module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Audit.SettledContent
public import Vegas.Ledger.Audit.CanonicalConformance
public import Vegas.Ledger.Audit.SettledFacts
public import Vegas.Ledger.Event.PacketSettlement
public import Interaction.Packet.Receipts

@[expose] public section

/-! # Settled packets of one prescribed player

One player follows its turn policy and the others respond arbitrarily. The packets of this player
settle with the content that the contract records, and later steps keep that content.
-/

noncomputable section

namespace Vegas

open Interaction Ledger EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- A completed event accepts the selected owner's protected sole packet.
All conformance and once-per-event premises concern that owner alone. -/
theorem owner_packet_accepted {horizon : Nat}
    {builder : (app).Builder}
    {bound : graph.EventId → Nat}
    (inclusion : InclusionBound deadlines leaks
        (inputs.map State.initial) horizon builder bound)
    {control : (app).Control}
    (trace : ((app).protocol (inputs.map State.initial) horizon builder).Trace (some control))
    (who : Player) (calls : OwnFreshPackets bound control.execution who)
    (conform : FreshPacketsConform control.execution who)
    (once : OnePacketPerEvent control.execution who)
    (message : Message Player (EnvelopeContent graph))
    (authored : message.sender = who)
    (emitted : Emitted control.execution message)
    (event : graph.EventId)
    (ownerSolitary : graph.OwnerSolitary event)
    (named : message.payload.packet.event? graph = some event)
    (completed : event ∈ control.execution.application.config.cut.completed) :
    (message.id, true) ∈ control.execution.receipts := by
  have facts := legalFacts deadlines leaks inputs _ _ control trace
  obtain ⟨entry, entryMember, material, transmission, entryEmitted, state, known, packet⟩ :=
    facts.provenance.inputs message emitted
  change entry ∈ control.execution.logs message.id.1 at entryMember
  change message.id.1 = who at authored
  rw [authored] at entryMember
  have fresh := conform entry entryMember material message transmission entryEmitted
  obtain ⟨freshEvent, freshNamed, readyView, owned⟩ :=
    (freshEnvelope_owned deadlines) _ message fresh
  rw [named] at freshNamed
  cases Option.some.inj freshNamed
  change graph.actor? event = some message.id.1 at owned
  rw [authored] at owned
  obtain ⟨packetEvent, issued, issuedEq, _, _, entryEvent, fits⟩ :=
    calls entry entryMember material transmission
  rw [entryEmitted] at issuedEq
  cases Option.some.inj issuedEq
  have packetEventEq : packetEvent = event := by
    rw [submittedEvent_of_issued transmission packet, named] at entryEvent
    exact Option.some.inj entryEvent.symm
  subst packetEvent
  obtain ⟨earlier, later, split⟩ := List.mem_iff_append.mp entryMember
  have call : FreshPacket
    deadlines leaks who event bound entry message := {
    fresh := ⟨material, transmission⟩
    emitted := entryEmitted
    authored := authored
    addressed := named
    ready := readyView
    fits := fits
    conforming := freshEnvelope.acceptable
        deadlines fresh }
  have sole : ∀ other ∈ earlier ++ later,
      ¬ EmitsOtherFor deadlines leaks other event message.id := by
    intro other otherMember ⟨second, emittedOther, secondAuthor, secondAddressed, differentId⟩
    have otherRecall : other ∈ control.execution.logs who := by
      rw [split]
      rcases List.mem_append.mp otherMember with inside | inside
      · exact List.mem_append_left _ inside
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ inside)
    have output : second ∈ (app).outputs (control.execution.logs who) :=
      List.mem_filterMap.mpr ⟨other, otherRecall, emittedOther⟩
    rw [← facts.inputs who] at output
    have secondMember := (List.mem_filter.mp output).1
    obtain ⟨issuer, issuerMember, _, issuerTransmission, issuerEmitted, _, _, issuerPacket⟩ :=
      facts.provenance.inputs second secondMember
    change issuer ∈ control.execution.logs second.id.1 at issuerMember
    change second.id.1 = message.id.1 at secondAuthor
    rw [secondAuthor, authored] at issuerMember
    have issuerEvent : submittedEvent? deadlines leaks issuer.action =
        some event := by
      rw [submittedEvent_of_issued issuerTransmission issuerPacket]
      exact secondAddressed
    exact differentId (once issuer issuerMember entry entryMember event _ _ issuerEvent
      entryEvent issuerEmitted entryEmitted)
  have settles : SettlesFreshPackets
    deadlines leaks who event bound control.execution :=
    settlesFreshPackets_history deadlines leaks inclusion who event ownerSolitary owned trace
  exact (settles earlier entry later message split call sole).1 completed

/-- A ledger command preserves good content for a packet of one prescribed
owner, without any conformance premise on foreign packets. -/
theorem SettledGood.owner_environment (serial : graph.ActorSerial)
    {horizon : Nat}
    {builder : (app).Builder}
    {bound : graph.EventId → Nat}
    (inclusion : InclusionBound deadlines leaks
        (inputs.map State.initial) horizon builder bound)
    {execution next : (app).Execution}
    {command : (app).Command}
    (facts : SettledFacts execution)
    (reached : next ∈ (execution.environmentStep (app) command).support)
    {remaining : Nat}
    (trace :
        ((app).protocol (inputs.map State.initial) horizon builder).Trace
        (some ⟨remaining, command.actor? (app), next⟩))
    (who : Player) (calls : OwnFreshPackets bound next who)
    (conform : FreshPacketsConform next who)
    (once : OnePacketPerEvent next who)
    {message : Message Player (EnvelopeContent graph)}
    (authored : message.sender = who)
    (emitted : Emitted execution message)
    (good : SettledGood execution message) :
    SettledGood next message := by
  obtain ⟨inputsEq, _, _⟩ := environmentStep_shape execution next command reached
  have nextEmitted : Emitted next message := by
    unfold Emitted at emitted ⊢
    rw [inputsEq]
    exact emitted
  have path := (reactiveApplication_graphSteps deadlines
    leaks).environmentStep execution next command reached
  have prefixOf := (app).environmentStep_receipts_prefix execution next command reached
  obtain ⟨event, named, ⟨ready, unaccepted, pending⟩ | ⟨accepted, completed, content⟩⟩ := good
  · by_cases completedNext : event ∈ next.application.config.cut.completed
    · have acceptedNow := owner_packet_accepted inclusion trace who calls conform once
        message authored nextEmitted event (serial event) named completedNext
      obtain ⟨after, handled, applicationEq⟩ := (app).environmentStep_newly_accepted
        execution next command facts.unique reached emitted unaccepted acceptedNow
      obtain ⟨onLedger, ledgerHandle, drained⟩ := reactiveHandle_packet handled
      obtain ⟨stepEvent, stepNamed, stepReady, stepAction, stepMember⟩ := handle_config_mem_step
        deadlines execution.application onLedger _ ledgerHandle
      have sameEvent : stepEvent = event := Option.some.inj (stepNamed.symm.trans named)
      subst stepEvent
      have ledgerDone : event ∈ onLedger.config.cut.completed := by
        rw [execution.application.config.step_cut event stepReady stepAction onLedger.config
          stepMember]
        exact Finset.mem_insert_self _ _
      have ledgerContent := settledContent_of_pending execution.application onLedger next.receipts
        message event named stepReady stepAction stepMember pending
      have retained := (State.settledContent_iff_of_path onLedger.drain_graph_steps next.receipts
        next.receipts message event named ledgerDone).mpr ledgerContent
      refine ⟨event, named, Or.inr ⟨acceptedNow, completedNext, ?_⟩⟩
      unfold settledRecord
      rw [applicationEq, ← drained]
      exact retained
    · have owned : graph.actor? event = some message.sender := by
        have legal := legalFacts deadlines leaks inputs horizon builder _ trace
        obtain ⟨issuer, issuerMember, material, transmission, issuerEmitted, _, _, _⟩ :=
          legal.provenance.inputs message nextEmitted
        rw [authored] at issuerMember
        have conforming := conform issuer issuerMember material message transmission issuerEmitted
        obtain ⟨named', namedEq, _, actor⟩ :=
          (freshEnvelope_owned deadlines) _ message conforming
        rw [named] at namedEq
        cases Option.some.inj namedEq
        exact actor
      refine ⟨event, named, Or.inl ⟨?_, ?_,
        pendingContent_of_path (serial event) owned ready path completedNext pending⟩⟩
      · exact ⟨completedNext, fun predecessor member =>
          EventGraph.Config.Step.path_completed_mono path (ready.2 member)⟩
      · intro acceptedNow
        obtain ⟨after, handled, applicationEq⟩ := (app).environmentStep_newly_accepted
          execution next command facts.unique reached emitted unaccepted acceptedNow
        obtain ⟨_, acceptedEvent, acceptedNamed, _, done, _⟩ :=
          accepted_inclusion execution.application after message handled
        rw [named] at acceptedNamed
        cases Option.some.inj acceptedNamed
        rw [← applicationEq] at done
        exact completedNext done
  · refine ⟨event, named, Or.inr ⟨prefixOf.subset accepted,
      EventGraph.Config.Step.path_completed_mono path completed, ?_⟩⟩
    exact (State.settledContent_iff_of_path path execution.receipts next.receipts message event
      named completed).mpr content

/-- An arbitrary response preserves prior good packets of the selected owner;
only a fresh response authored by that owner needs a conformance premise. -/
theorem owner_good_response {execution : (app).Execution}
    (facts : SettledFacts execution) (who responder : Player)
    (response : (app).Action)
    (prior : ∀ message, message.sender = who → Emitted execution message →
      SettledGood execution message)
    (fresh : responder = who → ∀ material, response.transmission = some material →
      (freshEnvelope deadlines) execution.application.publicView
        ⟨(responder, execution.network.nextSerial responder),
          (app).packet
          ((app).submit execution.application responder
              material) responder (execution.network.known responder) material⟩) :
    ∀ message, message.sender = who →
      Emitted
          (execution.respond (app) responder response)
          message →
      SettledGood
          (execution.respond (app) responder response)
        message := by
  obtain ⟨configEq, publicEq⟩ := reactive_respond_application deadlines leaks execution responder
      response
  intro message authored emitted
  rcases respond_emitted facts responder response message emitted with before |
      ⟨material, submitted, rfl⟩
  · exact (prior message authored before).respond responder response
  · have conforms := fresh authored material submitted
    obtain ⟨event, named, readyView⟩ :=
      (freshEnvelope_ready deadlines) _ _ conforms
    refine ⟨event, named, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rw [configEq]
      exact (execution.application.publicView_eventReady event).mp readyView
    · rw [(app).respond_receipts execution responder response]
      intro accepted
      obtain ⟨other, otherMember, same⟩ := List.mem_map.mp (facts.receipt_published accepted)
      have bound := facts.serials.ledger other otherMember
      rw [same] at bound
      exact Nat.lt_irrefl _ bound
    · exact pendingContent_congr (congrArg PublicView.observation publicEq)
        (pendingContent_of_fresh execution.application _ conforms)

/-- Every actual packet of the selected owner is either pending with stable
content or accepted with the content checked by the actual record. -/
theorem turnPolicy_settledGood
    (serial : graph.ActorSerial) {horizon : Nat}
    {builder : (app).Builder}
    {delay bound : graph.EventId → Nat}
    (timely : TimelyBuilder deadlines leaks
        (inputs.map State.initial) horizon builder delay bound)
    (players : Player → (app).Policy) (who : Player)
    {turns : Nat} (timing : TurnTiming graph turns) (reference : graph.BehavioralProfile)
    (follows : players who = turnPolicy deadlines leaks bound turns timing reference who)
    (count : Nat) (within : count ≤ horizon)
    (execution : (app).Execution)
    (reached : execution ∈
        ((app).roundsFrom (inputs.map State.initial) builder players count).support) :
    ∀ message, message.sender = who → Emitted execution message →
      SettledGood execution message := by
  induction count generalizing execution with
  | zero =>
      obtain ⟨state, _, supported⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      cases (PMF.mem_support_pure_iff _ _).mp supported
      intro message _ emitted
      simp only [Emitted, ReactiveApplication.Execution.initial, MessageNetwork.empty] at emitted
      cases emitted
  | succ count ih =>
      have fullReached := reached
      rw [(app).roundsFrom_succ (inputs.map State.initial) builder players count]
        at reached
      obtain ⟨prior, priorMem, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      have good := ih (by omega) prior priorMem
      obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon
          builder players count (by omega) prior priorMem
      rw [show horizon - count = (horizon - (count + 1)) + 1 by omega] at trace
      have facts := settledFacts_history serial (inputs.map State.initial) horizon
        builder trace
      obtain ⟨calls, once⟩ := turnPolicy_freshPackets builder players who
        timing
        reference follows count prior priorMem
      have conform : FreshPacketsConform prior who :=
        fun entry member material message transmission emitted =>
          turnPolicy_freshEnvelope serial builder players who
            timing reference
            follows count prior priorMem entry member material transmission message emitted
      obtain ⟨command, selected, middle, observed, effect⟩ := round_cases deadlines leaks moved
      obtain ⟨middleTrace⟩ := (app).raw_trace_environment (inputs.map State.initial)
        horizon
          builder (horizon - (count + 1)) prior middle command trace selected observed
      have recallEq := (app).environmentStep_recall prior middle command observed
      have packetsMiddle : OwnFreshPackets bound middle who := by
        unfold OwnFreshPackets
        rw [recallEq]
        exact calls
      have onceMiddle : OnePacketPerEvent middle who := by
        unfold OnePacketPerEvent
        rw [recallEq]
        exact once
      have conformMiddle : FreshPacketsConform middle who := by
        unfold FreshPacketsConform
        rw [recallEq]
        exact conform
      have middleGood : ∀ message, message.sender = who → Emitted middle message →
          SettledGood middle message := by
        intro message authored emitted
        have emittedBefore : Emitted prior message := by
          unfold Emitted at emitted ⊢
          rw [← (app).environmentStep_inputs prior middle command observed]
          exact emitted
        exact (good message authored emittedBefore).owner_environment serial timely.inclusion
          facts observed middleTrace who packetsMiddle conformMiddle onceMiddle authored
          emittedBefore
      rcases effect with ⟨_, rfl⟩ | ⟨responder, active, response, chosen, rfl⟩
      · exact middleGood
      · apply owner_good_response
            (settledFacts_history serial (inputs.map State.initial) horizon builder middleTrace)
            who
            responder response middleGood
        intro same material submitted
        subst responder
        let message : Message Player (EnvelopeContent graph) :=
          ⟨(who, middle.network.nextSerial who),
            (app).packet ((app).submit middle.application who material) who
              (middle.network.known who) material⟩
        let entry : (app).PlayerEntry := ⟨middle.observe app who, response, some message⟩
        have entryMember : entry ∈ (middle.respond app who response).logs who := by
          cases response
          cases submitted
          simp only [ReactiveApplication.Execution.respond, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        exact turnPolicy_freshEnvelope serial builder players who
          timing reference
          follows (count + 1) _ fullReached entry entryMember material submitted message rfl

/-- Owner-local verdict soundness at every supported completed builder round.
No assumption constrains another player's response policy. -/
theorem turnPolicy_owner_settled
    (serial : graph.ActorSerial) {horizon : Nat}
    {builder : (app).Builder}
    {delay bound : graph.EventId → Nat}
    (timely : TimelyBuilder deadlines leaks
        (inputs.map State.initial) horizon builder delay bound)
    (players : Player → (app).Policy) (who : Player)
    {turns : Nat} (timing : TurnTiming graph turns) (reference : graph.BehavioralProfile)
    (follows : players who = turnPolicy deadlines leaks bound turns timing reference who)
    (count : Nat) (within : count ≤ horizon)
    (execution : (app).Execution)
    (reached : execution ∈
        ((app).roundsFrom (inputs.map State.initial) builder players count).support) :
    ∀ record ∈ (app).executionTraffic execution,
      record.envelope.sender = who →
        (settledRecord deadlines leaks execution).permits
        record.envelope = true := by
  obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon
    builder
      players count within execution reached
  have inputs := (app).stateTraffic_inputs (inputs.map State.initial) horizon builder
    trace
  change ((app).executionTraffic execution).map ReactiveApplication.TrafficRecord.envelope =
    execution.network.inputs at inputs
  intro record member authored
  have emitted : Emitted execution record.envelope := by
    unfold Emitted
    rw [← inputs]
    exact List.mem_map.mpr ⟨record, member, rfl⟩
  exact (turnPolicy_settledGood serial timely players who timing reference
    follows count
    within execution reached record.envelope authored emitted).permits

end Vegas
