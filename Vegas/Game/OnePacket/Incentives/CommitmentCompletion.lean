module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.EventSuccess
public import Vegas.Game.OnePacket.History.FreshSlots

@[expose] public section

/-! # Fresh slots and the acceptance invariant after a one-packet commitment

**One-packet commitments use fresh slots.** A transmission of the one-packet
menu committing an event to a prepared slot of the player carries no evidence,
and the slot is fresh before the response: no earlier packet of the player
commits to it (`Vegas.onePacket_commitment_fresh`).

**The acceptance invariant after a commitment.** After such a response whose
meaning after the submission is a successful value at a binding of the player's
turn, the acceptance invariant holds, and the meaning of the slot is that value
(`Vegas.acceptanceInvariant_respond_commitment`). Sent at the first activation,
the packet is a fresh call (`Vegas.onePacket_commitment_freshCall`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **One-packet commitments use fresh slots.** At a history of the one-packet
game, a transmission of the one-packet menu committing an event to a prepared
slot of the player carries no evidence, and the slot is fresh before the
response. -/
theorem onePacket_commitment_fresh {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (response : (application setup timeouts leaks).Action)
    (member : response ∈ bounds.onePacketActions timeouts leaks who
      (control.execution.logs who) (control.execution.observe (application setup timeouts leaks)
        who))
    (material : (application setup timeouts leaks).Submission)
    (sends : response.transmission = some material) {event : setup.informationGraph.EventId}
    {serial : Nat} (packet : material.call.packet = .commitment event (who, .prepared serial)) :
    control.execution.application.candidates.lookup (who, .prepared serial) = .fresh ∧
      material.evidence = .none := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have recalled := (countRecall_history timeouts) leaks rawTrace
  obtain ⟨effective, permitted⟩ := (bounds.mem_onePacketActions timeouts leaks who _ _
    response).mp member
  have verdict : CountPermits ((application setup timeouts leaks).outputs (control.execution.logs
    who))
      ((localEnvelope timeouts) leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) material) := by
    rcases permitted with silent | ⟨other, otherSends, counted⟩
    · rw [sends] at silent
      cases silent
    · rw [sends] at otherSends
      cases Option.some.inj otherSends
      exact (countPermits_eq_true_iff _ _).mp counted
  have callEq : ((localEnvelope timeouts) leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) material).payload.call =
      material.call.packet := rfl
  have correct := verdict.2.1
  unfold CountCallCorrect at correct
  rw [callEq, packet] at correct
  obtain ⟨_, evidenceNone, _, _, unused⟩ := correct
  refine ⟨?_, ?_⟩
  · refine ((preparedFresh_history (timeouts := timeouts) horizon scheduler rawTrace) who
      serial).mpr ?_
    rintro ⟨message, input, sender, committed, call⟩
    have output : message ∈ (application setup timeouts leaks).outputs (control.execution.logs
      who) := by
      rw [← recalled.1 who]
      exact List.mem_filter.mpr ⟨input, by simp [sender]⟩
    have earlier := earlierOwnPacket_of_output rawTrace who
      ((application setup timeouts leaks).packet ((application setup timeouts leaks).submit
        control.execution.application who material) who (control.execution.network.known who)
          material) message output
    rw [← (localEnvelope_eq_of_recall timeouts) leaks control.execution recalled.1
      recalled.2.1 who material] at earlier
    exact unused message earlier committed call
  · have normal := ((reactiveNormalization timeouts) leaks).menu_normal
      (bounds.rawMenu timeouts leaks) who _ _ response effective
    have materialNormal : material.normalizeReactive who
        (control.execution.observe (application setup timeouts leaks) who).application
        (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who)) = material := by
      have transmitted := congrArg ReactiveApplication.Action.transmission normal
      rcases response with ⟨transmission⟩
      change transmission = some material at sends
      subst sends
      exact Option.some.inj transmitted
    have evidence := congrArg WitnessedSubmission.evidence materialNormal
    change EvidenceRequest.canonical (ReactiveApplication.ResponseMenu.knownPackets
      (control.execution.logs who) (control.execution.observe (application setup timeouts leaks)
        who))
      (material.evidence.resolve who (material.call.candidateAfter who
        (control.execution.observe (application setup timeouts leaks) who).application.candidates)
        (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who))) = material.evidence
      at evidence
    rw [show material.evidence.resolve who (material.call.candidateAfter who
        (control.execution.observe (application setup timeouts leaks) who).application.candidates)
        (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who)) = none
      from evidenceNone] at evidence
    exact evidence.symm

/-- **The acceptance invariant after a commitment.** At a decision of who at
its turn at a binding event in the one-packet game, a transmission of the
one-packet menu committing the event to a prepared slot of who whose meaning
after the submission is a successful value leaves the acceptance invariant at
the state it reaches, and the slot's meaning there is that value. -/
theorem acceptanceInvariant_respond_commitment {remaining : Nat} {who : Player}
    {execution : (application setup timeouts leaks).Execution}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some ⟨remaining, some who, execution⟩))
    (event : setup.informationGraph.EventId)
    (turn : execution.application.publicView.ownTurn? who = some event)
    {payload : L.Ty} (outputEq : setup.informationGraph.outputLayout event = .binding who payload)
    (response : (application setup timeouts leaks).Action)
    (member : response ∈ bounds.onePacketActions timeouts leaks who
      (execution.logs who) (execution.observe (application setup timeouts leaks) who))
    (material : (application setup timeouts leaks).Submission)
    (sends : response.transmission = some material) {serial : Nat}
    (packet : material.call.packet = .commitment event (who, .prepared serial))
    {value : L.Val payload}
    (after : material.call.candidateAfter who
      (execution.observe (application setup timeouts leaks) who).application.candidates
      (.prepared serial) = .openable ⟨payload, value⟩)
    (afterTrace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup)
      horizon scheduler).Trace (some ⟨remaining, none,
        execution.respond (application setup timeouts leaks) who response⟩)) :
    AcceptanceInvariant setup timeouts leaks bounds horizon scheduler who
        (respondEntry timeouts leaks execution who response)
        (sentEnvelope timeouts leaks execution who material) event
          execution.application.config
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) (some (.success value)))
        (cast (congrArg EventGraph.EventField.Value outputEq.symm) (.success value))
        (some ⟨remaining, none, execution.respond (application setup timeouts leaks) who
          response⟩) ∧
      (execution.respond (application setup timeouts leaks) who
        response).application.candidates.lookup
        (who, .prepared serial) = .openable ⟨payload, value⟩ := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some ⟨remaining, some who, execution⟩) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have ready := (execution.application.publicView_eventReady event).mp
    (PublicView.ownTurn?_spec _ who event turn).1
  have evidenceNone := (onePacket_commitment_fresh (timeouts := timeouts) trace who response member
    material sends
    packet).2
  have respondApplication : (execution.respond (application setup timeouts leaks) who
      response).application =
      (application setup timeouts leaks).submit execution.application who material := by
    unfold ReactiveApplication.Execution.respond
    rw [sends]
  have sameConfig : ((application setup timeouts leaks).submit execution.application who
      material).config = execution.application.config := by
    change (submitStep (material.call.register execution.application who) who
      material.call.packet).config = _
    rw [submitStep_config]
    unfold Submission.register
    split
    · split <;> rfl
    · rfl
  have lookupAfter : (execution.respond (application setup timeouts leaks) who
      response).application.candidates.lookup (who, .prepared serial) =
      .openable ⟨payload, value⟩ := by
    rw [respondApplication]
    change (submitStep (material.call.register execution.application who) who
      material.call.packet).candidates.lookup (who, .prepared serial) = _
    rw [Submission.candidateAfter_eq]
    exact after
  have bindingResult : (execution.respond (application setup timeouts leaks) who
      response).application.bindingResult (who, .prepared serial) payload = .success value := by
    simp only [State.bindingResult, lookupAfter, Raw.as?_mk, Option.elim_some]
  have serials := (application setup timeouts leaks).serialsBeforeNext_history scheduler
    (initialDistribution setup) horizon rawTrace
  have identifiers := (application setup timeouts leaks).receipt_identifiers_history
    (initialDistribution setup) horizon scheduler _ rawTrace
  have callEq : (sentEnvelope timeouts leaks execution who material).payload.call =
      .commitment event (who, .prepared serial) := by
    rcases material with ⟨call, evidence⟩
    change evidence = .none at evidenceNone
    subst evidenceNone
    unfold EventGraphRuntime.sentEnvelope
    rw [reactiveApplication_packet_none]
    exact packet
  have witness : AcceptanceWitness event (sentEnvelope timeouts leaks execution who material)
      execution.application.config
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) (some (.success value)))
      (cast (congrArg EventGraph.EventField.Value outputEq.symm) (.success value))
      (execution.respond (application setup timeouts leaks) who response).application := by
    left
    refine ⟨(who, .prepared serial), who, payload, outputEq, callEq, ?_, ?_, ?_⟩
    · rw [lookupAfter]
      intro impossible
      cases impossible
    · rw [bindingResult]
    · rw [bindingResult]
  refine ⟨⟨⟨afterTrace⟩, recordsEntry_respond (timeouts := timeouts) execution who _ remaining none,
    by rw [respondEntry_of_transmission (timeouts := timeouts) execution who _ material sends],
      ready,
    witness, fun _ => ?_, fun receipt => ?_⟩, lookupAfter⟩
  · change (execution.respond (application setup timeouts leaks) who
    response).application.config = _
    rw [respondApplication]
    exact sameConfig
  · exfalso
    change (_, true) ∈ execution.receipts at receipt
    have member : (who, execution.network.nextSerial who) ∈ execution.receipts.map Prod.fst :=
      List.mem_map.mpr ⟨_, receipt, rfl⟩
    rw [identifiers] at member
    obtain ⟨ledgerMessage, inLedger, sameId⟩ := List.mem_map.mp member
    have lower := serials.ledger ledgerMessage inLedger
    rw [sameId] at lower
    exact Nat.lt_irrefl _ lower

/-- A count-permitted commitment sent while its protected inclusion window fits
is recorded as a fresh call. Only the actual window is needed. -/
theorem onePacket_commitment_freshCall {bound : setup.informationGraph.EventId → Nat}
    {remaining : Nat} {who : Player} {execution : (application setup timeouts leaks).Execution}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some ⟨remaining, some who, execution⟩))
    (event : setup.informationGraph.EventId)
    (turn : execution.application.publicView.ownTurn? who = some event)
    (fits : execution.application.publicView.InclusionFitsDeadline timeouts bound event)
    {payload : L.Ty} {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (node : nodeView setup.informationGraph event = .bind who payload outputEq codeEq)
    (response : (application setup timeouts leaks).Action)
    (member : response ∈ bounds.onePacketActions timeouts leaks who
      (execution.logs who) (execution.observe (application setup timeouts leaks) who))
    (material : (application setup timeouts leaks).Submission)
    (sends : response.transmission = some material) {serial : Nat}
    (packet : material.call.packet = .commitment event (who, .prepared serial)) :
    FreshCall timeouts leaks who event bound (respondEntry timeouts leaks execution who response)
      (sentEnvelope timeouts leaks execution who material) := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some ⟨remaining, some who, execution⟩) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have facts := legalFacts setup leaks horizon scheduler _ rawTrace
  have readyView := (PublicView.ownTurn?_spec _ who event turn).1
  have ready := (execution.application.publicView_eventReady event).mp readyView
  obtain ⟨fresh, evidenceNone⟩ := onePacket_commitment_fresh (timeouts := timeouts) trace who
    response member material
    sends packet
  have inTime : (match execution.application.activatedAt event with
      | none => False
      | some entered => execution.application.clock - entered <
          timeouts.duration event) := fits.withinDeadline
  have vacant : execution.application.accepted (.inr event) = none := by
    cases associated : execution.application.accepted (.inr event) with
    | none => rfl
    | some candidate =>
        exact False.elim (ready.1
          (facts.binding.toAssociationInvariant.accepted_complete event candidate associated))
  have active := execution.application.active_of_ready_owned facts.quiescent ready
    (PublicView.ownTurn?_spec _ who event turn).2
  have unused : ∀ field, execution.application.accepted field ≠ some (who, .prepared serial) :=
    fun field associated => facts.binding.accepted_fixed field _ associated fresh
  rcases material with ⟨⟨sentPacket, opening⟩, sentEvidence⟩
  change sentPacket = _ at packet
  change sentEvidence = .none at evidenceNone
  subst packet evidenceNone
  refine
    { fresh := ⟨_, sends⟩
      emitted := respondEntry_of_transmission (timeouts := timeouts) execution who response _ sends
        ▸ rfl
      authored := rfl
      addressed := ?_
      ready := readyView
      fits := fits
      conforming := ?_ }
  · unfold EventGraphRuntime.sentEnvelope
    rw [reactiveApplication_packet_none]
    rfl
  · change (freshServiceAcceptable timeouts) execution.application.publicView
      ⟨(who, execution.network.nextSerial who), (application setup timeouts leaks).packet
        ((application setup timeouts leaks).submit execution.application who _) who
        (execution.network.known who) _⟩
    rw [reactiveApplication_packet_none,
      execution.application.publicView_tokenFor_of_ready _ event rfl ready]
    refine ⟨?_, rfl⟩
    simp only [PublicView.BindingIncludable, node]
    exact ⟨active, readyView, inTime, by trivial, by trivial, vacant, unused⟩

end Vegas
