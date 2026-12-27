module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.HonestResponse

@[expose] public section

/-! # Committing at a chosen slot

A commitment names a prepared slot. `Vegas.slotResponse` is the response that commits the encoded
value at a given slot, and the canonical decision at any other event. The packet shows the slot
and not the value (`Vegas.slotEnvelope`). So whether the one-packet menu offers the response does
not depend on the value (`Vegas.slotResponse_mem_onePacket_iff`). An offered commitment is within
capacity (`Vegas.offered_commitment_capacity`). At the canonical slot this is the canonical packet
of the choice (`Vegas.choiceResponse_eq_slotResponse`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Response

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

/-- The response that makes a source choice at a given slot. At a binding it commits
the encoded value at the slot, normalized as a canonical decision is. At any other event
it is the canonical decision of the encoded action. Omission and actions that do not
encode give silence. -/
def slotResponse (who : Player) (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView)
    (event : setup.informationGraph.EventId) (slot : Nat)
    (choice : Option (OwnAction Player L)) : (application setup timeouts leaks).Action :=
  match choice.bind (encodeEventAction? setup.program event) with
  | none => ⟨none⟩
  | some action =>
      match nodeView setup.informationGraph event with
      | .bind _ payload outputEq _ =>
          match cast (congrArg EventGraph.EventField.Action outputEq) action with
          | none => ⟨none⟩
          | some value =>
              (reactiveNormalization timeouts leaks).action who past view
                (reactiveBinding timeouts leaks who event payload value slot)
      | .resolve .. | .sample .. =>
          canonicalResponse timeouts leaks who past view event action

end Response

section Envelope

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

/-- The local envelope of a commitment of `who` for `event` at a prepared
slot: no evidence and the event's readiness token from the view. -/
def slotEnvelope (who : Player) (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
    (slot : Nat) : Message Player (WitnessedPacket setup.informationGraph) :=
  ⟨(who, (application setup timeouts leaks).submissionCount past),
    ⟨.commitment event (who, .prepared slot), none,
      view.application.publicView.tokenFor (.commitment event (who, .prepared slot))⟩⟩

/-- At a binding, the response at a slot is silence on omission and otherwise the
normalized commitment at the slot. -/
theorem slotResponse_of_bind (who : Player) (past : List (application setup timeouts
  leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
    {owner : Player} {payload : L.Ty}
    {outputEq : setup.informationGraph.outputLayout event = .binding owner payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind owner payload}
    (node : nodeView setup.informationGraph event = .bind owner payload outputEq codeEq) (slot :
      Nat)
    (choice : Option (OwnAction Player L)) (action : setup.informationGraph.Action event)
    (encoded : choice.bind (encodeEventAction? setup.program event) = some action) :
    slotResponse setup timeouts leaks who past view event slot choice =
      match cast (congrArg EventGraph.EventField.Action outputEq) action with
      | none => ⟨none⟩
      | some result => (reactiveNormalization timeouts leaks).action who past view
          (reactiveBinding timeouts leaks who event payload result slot) := by
  unfold slotResponse
  rw [encoded]
  simp only [node]

/-- **The envelope does not depend on the value.** A choice encoded at a
binding, committed at a slot, transmits a packet whose local envelope is the
slot's envelope. -/
theorem slotResponse_transmission (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
    {owner : Player} {payload : L.Ty}
    {outputEq : setup.informationGraph.outputLayout event = .binding owner payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind owner payload}
    (node : nodeView setup.informationGraph event = .bind owner payload outputEq codeEq) (slot :
      Nat)
    (choice : Option (OwnAction Player L)) (action : setup.informationGraph.Action event)
    (encoded : choice.bind (encodeEventAction? setup.program event) = some action)
    (present : (cast (congrArg EventGraph.EventField.Action outputEq) action).isSome = true) :
    ∃ material, (slotResponse setup timeouts leaks who past view event slot choice).transmission =
        some material ∧
      localEnvelope timeouts leaks who past view material =
        slotEnvelope setup timeouts leaks who past view event slot := by
  rw [slotResponse_of_bind setup timeouts leaks who past view event node slot choice action encoded]
  cases result : cast (congrArg EventGraph.EventField.Action outputEq) action with
  | none => simp [result] at present
  | some value => exact ⟨_, rfl, rfl⟩

variable [Fintype Player] (bounds : MessageBounds setup.informationGraph)

/-- A source choice encodes, at a binding event, to a successful binding value
the message bounds contain. -/
def CoveredBinding (event : setup.informationGraph.EventId) (choice : Option (OwnAction Player L)) :
    Prop :=
  ∃ action, choice.bind (encodeEventAction? setup.program event) = some action ∧
    ∀ owner payload outputEq codeEq,
      nodeView setup.informationGraph event = .bind owner payload outputEq codeEq →
        ∃ value, (cast (congrArg EventGraph.EventField.Action outputEq) action :
            Option (PublicationResult (L.Val payload))) = some (.success value) ∧
          (⟨payload, value⟩ : Raw L) ∈ bounds.values

/-- **Acceptance depends on the slot alone.** At a binding, a covered choice
committed at a slot within the candidate capacity lies in the one-packet menu
exactly when the count verdict permits the slot's envelope against the
player's earlier packets. -/
theorem slotResponse_mem_onePacket_iff (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
    {owner : Player} {payload : L.Ty}
    {outputEq : setup.informationGraph.outputLayout event = .binding owner payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind owner payload}
    (node : nodeView setup.informationGraph event = .bind owner payload outputEq codeEq) (slot :
      Nat)
    (capacity : slot < bounds.candidateCount) (choice : Option (OwnAction Player L))
    (covered : CoveredBinding setup bounds event choice) :
    slotResponse setup timeouts leaks who past view event slot choice ∈
        bounds.onePacketActions timeouts leaks who past view ↔
      countPermits ((application setup timeouts leaks).outputs past)
        (slotEnvelope setup timeouts leaks who past view event slot) = true := by
  obtain ⟨action, encoded, values⟩ := covered
  obtain ⟨value, successful, included⟩ := values owner payload outputEq codeEq node
  obtain ⟨material, transmits, envelope⟩ :=
    slotResponse_transmission setup timeouts leaks who past view event node slot choice action
      encoded (by rw [successful]; rfl)
  rw [bounds.mem_onePacketActions]
  constructor
  · rintro ⟨_, silent | ⟨other, otherTransmits, permitted⟩⟩
    · rw [transmits] at silent
      cases silent
    · rw [transmits] at otherTransmits
      cases Option.some.inj otherTransmits
      rwa [envelope] at permitted
  · intro permitted
    refine ⟨?_, Or.inr ⟨material, transmits, by rwa [envelope]⟩⟩
    rw [slotResponse_of_bind setup timeouts leaks who past view event node slot choice action
      encoded, successful]
    apply bounds.binding_normalized_available timeouts leaks who past view event payload
      _ slot capacity
    intro chosen same
    cases same
    exact included

end Envelope

section Offered

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  [Fintype Player] (bounds : MessageBounds setup.informationGraph)

omit [Fintype Player] in
/-- At a binding event of an active player whose canonical slot is fresh, the
canonical packet of a choice is the response at that slot. -/
theorem choiceResponse_eq_slotResponse (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
    {payload : L.Ty} {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (node : nodeView setup.informationGraph event = .bind who payload outputEq codeEq) (serial :
      Nat)
    (active : who ∉ view.application.publicView.observation.disqualified)
    (selected : canonicalFreshSlot who view.application = some serial) :
    choiceResponse setup timeouts leaks who past view event =
      slotResponse setup timeouts leaks who past view event serial := by
  have fresh := canonicalFreshSlot_spec who view.application serial selected
  funext choice
  unfold choiceResponse
  cases encoded : choice.bind (encodeEventAction? setup.program event) with
  | none =>
      unfold slotResponse
      rw [encoded]
  | some action =>
      obtain ⟨result, rfl⟩ : ∃ result : Option (PublicationResult (L.Val payload)),
          action = cast (congrArg EventGraph.EventField.Action outputEq.symm) result :=
        ⟨cast (congrArg EventGraph.EventField.Action outputEq) action, by simp⟩
      rw [slotResponse_of_bind setup timeouts leaks who past view event node serial choice _
        encoded]
      simp only [cast_cast, cast_eq]
      cases result with
      | none =>
          exact canonicalResponse_binding_none timeouts leaks who past view event
            who payload outputEq codeEq node
      | some value =>
          dsimp only
          rw [reactiveBinding_normal_of_fresh timeouts leaks who past view event payload _
            serial fresh]
          exact canonicalResponse_binding timeouts leaks who past view event payload
            outputEq codeEq node active serial selected value

omit [Fintype Player] in
/-- At an opening, the canonical packet of a choice is the response at every slot. -/
theorem choiceResponse_eq_slotResponse_of_resolve (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
    {owner : Player} {payload binding checks outputEq codeEq}
    (node : nodeView setup.informationGraph event =
      .resolve owner payload binding checks outputEq codeEq) (serial : Nat) :
    choiceResponse setup timeouts leaks who past view event =
      slotResponse setup timeouts leaks who past view event serial := by
  funext choice
  unfold choiceResponse slotResponse
  rw [node]
  cases choice.bind (encodeEventAction? setup.program event) <;> rfl

variable (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
  (builder : (application setup timeouts leaks).Builder)

variable {setup timeouts leaks bounds}

/-- An offered commitment at a prepared slot is within the candidate
capacity. -/
theorem offered_commitment_capacity (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (response : (application setup timeouts
      leaks).Action)
    (member : response ∈ (bounds.menu timeouts leaks).actions who past view)
    (material : (application setup timeouts leaks).Submission)
    (sends : response.transmission = some material) {event : setup.informationGraph.EventId}
    {owner : Player} {slot : Nat}
    (packet : material.call.packet = .commitment event (owner, .prepared slot)) :
    slot < bounds.candidateCount := by
  obtain ⟨original, rawMember, normalized⟩ :=
    ((reactiveNormalization timeouts leaks).menu_mem
      (bounds.rawMenu timeouts leaks) who past view response).mp member
  rcases original with ⟨_ | originalMaterial⟩
  · subst normalized
    cases sends
  · subst normalized
    change some _ = some material at sends
    cases Option.some.inj sends
    have allowed := ((bounds.submissions_mem _ _).mp
      ((ReactiveApplication.ResponseMenu.fromSubmissions_mem _ who past view _).mp
        rawMember)).1.1
    change originalMaterial.call.packet = _ at packet
    rw [packet] at allowed
    exact allowed

end Offered

end Vegas
