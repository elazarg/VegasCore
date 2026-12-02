module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.DisclosureResolves
public import Vegas.Game.OnePacket.Choice.IntendedProjection
public import Vegas.Game.OnePacket.Choice.HonestDecision
public import Vegas.Game.RevealServiceCalendarState

@[expose] public section

/-! # The player's own disclosure resolves at its debt-free forced states

For a well-formed setup, along every history of the one-packet game at a state
forced for a player at which the player owes no failure at the decoded point,
the player's canonical disclosure at its pending reveal transmits: the decoded
point is intended for the player and shows no failed reveal of it, and its
disclosure there publishes a value (`Vegas.disclosureResolves_of_debtFree`).

A transmitting response of the one-packet menu that opens an event opens a
reveal of the responder, since the count verdict checks the call
(`Vegas.onePacket_opening_node`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

omit [Fintype Player] in
/-- **Resolving disclosures transmit canonically.** When the canonical
disclosure of `who` at its pending reveal transmits, so do the canonical
decisions of every encoded source action at it other than a refusal. -/
theorem canonicalTransmitsAt_of_disclosureResolves {who : Player}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (resolves : DisclosureResolves setup
      timeouts leaks who
      past view) {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who (some (past, view)) = some event) {payload :
      L.Ty}
    {binding : EventGraph.FieldRef setup.informationGraph.layout (.binding who payload)}
    {checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload)}
    {outputEq : setup.informationGraph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .resolve who payload binding checks}
    (node : nodeView setup.informationGraph event = .resolve who payload binding checks outputEq
      codeEq) :
    CanonicalTransmitsAt setup timeouts leaks who past view event := by
  intro action graphAction encoded _ discloses
  have disclose := encodeEventAction?_discloses setup.program event action discloses
    graphAction encoded payload outputEq
  have graphEq : graphAction = cast (congrArg EventGraph.EventField.Action outputEq.symm) true := by
    rw [← disclose]
    simp
  rw [graphEq]
  exact resolves event pending who payload binding checks outputEq codeEq node

/-- **The own disclosure resolves at debt-free forced states.** For a
well-formed setup, along every history of the one-packet game at a state forced
for a player at which the player owes no failure at the decoded point, the
player's canonical disclosure at its pending reveal transmits. -/
theorem disclosureResolves_of_debtFree (wellFormed : setup.WellFormed)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (forced : ForcedState setup timeouts leaks who (some control))
    (notOwed : ∀ point, decodedPoint setup control.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure who setup.program point) :
    DisclosureResolves setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) := by
  obtain ⟨rank, point, ordered, decoded, forcedPoint⟩ := forced
  exact disclosureResolves_of_decoded_debtFree wellFormed trace who ordered decoded
    (notOwed point ((decodedPoint_eq_of_isPrefix ordered).trans decoded)) forcedPoint.1

/-- **One-packet openings open reveals.** A transmitting response of the
one-packet menu that opens an event opens a reveal of the responder: the count
verdict checks the call. -/
theorem onePacket_opening_node {who : Player}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {response : (application setup timeouts
      leaks).Action}
    (member : response ∈ bounds.onePacketActions timeouts leaks who past view)
    {material : (application setup timeouts leaks).Submission}
    (sends : response.transmission = some material) {event : setup.informationGraph.EventId}
    {handle : Handle setup.informationGraph} {raw : Raw L}
    (packet : material.call.packet = .opening event handle raw) :
    ∃ (payload : L.Ty) (binding : EventGraph.FieldRef setup.informationGraph.layout (.binding who
      payload))
      (checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload))
      (outputEq : setup.informationGraph.outputLayout event = .publication payload)
      (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
        (setup.informationGraph.nodes event) = .resolve who payload binding checks),
      nodeView setup.informationGraph event = .resolve who payload binding checks outputEq codeEq
        := by
  obtain ⟨_, either⟩ := (bounds.mem_onePacketActions timeouts leaks who past view
    response).mp member
  rcases either with silent | ⟨material', transmits, permitted⟩
  · rw [silent] at sends
    cases sends
  have same : material' = material := Option.some.inj (transmits.symm.trans sends)
  subst same
  obtain ⟨_, correct, _⟩ := (countPermits_eq_true_iff _ _).mp permitted
  unfold CountCallCorrect at correct
  have callEq : ((localEnvelope timeouts) leaks who past view material').payload.call =
      .opening event handle raw := packet
  rw [callEq] at correct
  obtain ⟨_, opens⟩ := correct
  cases node : nodeView setup.informationGraph event with
  | bind owner payload outputEq codeEq =>
      rw [node] at opens
      exact opens.elim
  | resolve owner payload binding checks outputEq codeEq =>
      rw [node] at opens
      obtain ⟨ownerEq, _, _⟩ := opens
      change who = owner at ownerEq
      subst ownerEq
      exact ⟨payload, binding, checks, outputEq, codeEq, rfl⟩
  | sample payload law outputEq codeEq =>
      rw [node] at opens
      exact opens.elim

end Vegas
