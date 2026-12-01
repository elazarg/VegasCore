module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.SlotContent
public import Vegas.Game.OnePacket.History.ContentSupport
public import Vegas.Game.OnePacket.History.OwnSubmissions
public import Vegas.Game.OnePacket.Choice.IntendedProjection

@[expose] public section

/-! # Zero-content responses are commitments at the player's turn

Along every history of the one-packet game, a transmitting response of a player
who owes no failure at the decoded point names the event of its turn
(`Vegas.onePacket_submission_atTurn`). At a reveal every offered packet decodes
to the disclosure, which as-if-honest play supports, so its content is
positive. Hence a transmitting response of content factor zero naming the event
of the player's turn commits at a binding of that turn
(`Vegas.zeroContent_binding_of_turn`), and so does every such response of a
player who owes no failure (`Vegas.zeroContent_binding`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **A zero-content response at the player's turn commits at a binding.** Along
every history of the one-packet game, a transmitting response of content factor
zero whose packet names the event of the player's turn commits at a binding
event of that turn. -/
theorem zeroContent_binding_of_turn (assessment : setup.intendedModel.BehavioralAssessment)
    {remaining : Nat} {who : Player} {execution : (application setup timeouts leaks).Execution}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some ⟨remaining, some who, execution⟩))
    (response : (application setup timeouts leaks).Action)
    (member : response ∈ bounds.onePacketActions timeouts leaks who (execution.logs who)
      (execution.observe (application setup timeouts leaks) who))
    (transmits : response.transmission ≠ none)
    (zero : contentFactor setup timeouts leaks assessment who execution
      (execution.respond (application setup timeouts leaks) who response) response = 0)
    (atTurn : ∀ named, (submittedEvent? timeouts) leaks response = some named →
      execution.application.publicView.ownTurn? who = some named) :
    ∃ (event : setup.informationGraph.EventId) (payload : L.Ty)
      (outputEq : setup.informationGraph.outputLayout event = .binding who payload)
      (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
        (setup.informationGraph.nodes event) = .bind who payload),
      execution.application.publicView.ownTurn? who = some event ∧
      nodeView setup.informationGraph event = .bind who payload outputEq codeEq := by
  obtain ⟨material, sends⟩ := Option.ne_none_iff_exists'.mp transmits
  obtain ⟨named, _, packetEvent, _, _⟩ := onePacket_sentSourceAction (timeouts := timeouts) who _ _
    response member
    material sends (execution.respond (application setup timeouts leaks) who response)
  have submitted : (submittedEvent? timeouts) leaks response = some named := by
    unfold EventGraphRuntime.submittedEvent?
    rw [sends]
    exact packetEvent
  have turn : execution.application.publicView.ownTurn? who = some named :=
    atTurn named submitted
  have owned := (PublicView.ownTurn?_spec _ who named turn).2
  cases node : nodeView setup.informationGraph named with
  | sample payload law outputEq codeEq =>
      rw [nodeView_sample_actor outputEq codeEq] at owned
      cases owned
  | bind owner payload outputEq codeEq =>
      have ownerEq : owner = who :=
        Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
      subst ownerEq
      exact ⟨named, payload, outputEq, codeEq, turn, node⟩
  | resolve owner payload binding checks outputEq codeEq =>
      exfalso
      obtain ⟨source, supported⟩ := (asIfHonestProfile setup timeouts leaks assessment who
        (some (execution.logs who,
          execution.observe (application setup timeouts leaks) who))).support_nonempty
      have discloses := onePacket_honest_discloses (timeouts := timeouts) assessment trace who named
        turn outputEq source
        supported
      cases source with
      | none => cases discloses
      | some action =>
          have decoded := decodeEventAction_encodeEventAction?_eq_some setup.program named action
            _ discloses
          -- The response is an opening of the reveal.
          obtain ⟨_, permitted⟩ := (bounds.mem_onePacketActions timeouts leaks who _ _
            response).mp member
          have verdict : CountPermits ((application setup timeouts leaks).outputs (execution.logs
            who))
              ((localEnvelope timeouts) leaks who (execution.logs who)
                (execution.observe (application setup timeouts leaks) who) material) := by
            rcases permitted with silent | ⟨other, otherSends, counted⟩
            · rw [sends] at silent
              cases silent
            · rw [sends] at otherSends
              cases Option.some.inj otherSends
              exact (countPermits_eq_true_iff _ _).mp counted
          have correct := verdict.2.1
          unfold CountCallCorrect at correct
          have callEq : ((localEnvelope timeouts) leaks who (execution.logs who)
              (execution.observe (application setup timeouts leaks) who) material).payload.call =
              material.call.packet := rfl
          rw [callEq] at correct
          unfold contentFactor sentSourceAction at zero
          rw [sends] at zero
          simp only [Option.bind_some] at zero
          generalize material.call.packet = packet at correct packetEvent zero
          cases packet with
          | malformed => exact correct.elim
          | commitment event candidate =>
              cases Option.some.inj packetEvent
              obtain ⟨ownedBy, _⟩ := correct
              unfold bindingOwnedBy at ownedBy
              rw [outputEq] at ownedBy
              cases ownedBy
          | opening event candidate raw =>
              cases Option.some.inj packetEvent
              simp only [callContent, node] at zero
              rw [decoded] at zero
              have positive := (PMF.mem_support_iff _ _).mp supported
              exact positive ((ENNReal.toReal_eq_zero_iff _).mp zero |>.resolve_right
                (PMF.apply_ne_top _ _))

/-- **A zero-content response commits at a binding of the player's turn.** Along
every history of the one-packet game, at a response of a player who owes no
failure at the decoded point, a transmitting response of content factor zero
commits at a binding event of the player's turn. -/
theorem zeroContent_binding (assessment : setup.intendedModel.BehavioralAssessment)
    {remaining : Nat} {who : Player} {execution : (application setup timeouts leaks).Execution}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some ⟨remaining, some who, execution⟩))
    (notOwed : ∀ point, decodedPoint setup execution.application.config = some point →
      ¬ ProtocolState.OwesFailure who setup.program point)
    (response : (application setup timeouts leaks).Action)
    (member : response ∈ bounds.onePacketActions timeouts leaks who (execution.logs who)
      (execution.observe (application setup timeouts leaks) who))
    (transmits : response.transmission ≠ none)
    (zero : contentFactor setup timeouts leaks assessment who execution
      (execution.respond (application setup timeouts leaks) who response) response = 0) :
    ∃ (event : setup.informationGraph.EventId) (payload : L.Ty)
      (outputEq : setup.informationGraph.outputLayout event = .binding who payload)
      (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
        (setup.informationGraph.nodes event) = .bind who payload),
      execution.application.publicView.ownTurn? who = some event ∧
      nodeView setup.informationGraph event = .bind who payload outputEq codeEq := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some ⟨remaining, some who, execution⟩) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (timeouts := timeouts) (failureProfile
    setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler trace ⟨remaining, some who,
      execution⟩ rfl
  refine zeroContent_binding_of_turn (timeouts := timeouts) assessment trace response member
    transmits zero
    fun named submitted => ?_
  rcases onePacket_submission_atTurn (timeouts := timeouts) bounds (failureProfile setup.program)
    rawTrace residual
      response member named submitted with turn | owes
  · exact turn
  · exact (notOwed _ (decodedPoint_eq residual) (owes _ residual.decode)).elim

end Vegas
