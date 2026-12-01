module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.SlotMasses
public import GameTheoryExtensions.Math.Probability.Uniform

@[expose] public section

/-! # Masses of the as-if-honest, slot and silence laws at offered commitments

At a binding of the player's turn whose canonical slot is fresh, the as-if-honest
response is the slot tier's response at the canonical slot
(`Vegas.honestResponse_eq_slotResponse`). Where every source choice as-if-honest
play supports is covered and every permitted prepared slot is fresh
(`Vegas.CoveredPendingBinding`), distinct covered source choices at slots within
capacity give distinct offered choices (`Vegas.slotChoiceOf_injective`). There
an offered slot-tier choice of a supported source choice has as-if-honest mass
its source mass at the canonical slot and zero elsewhere
(`Vegas.honestChoice_slotChoiceOf_apply`), slot-tier mass the uniform slot
mass times its source mass (`Vegas.slotChoice_slotChoiceOf_apply`), and
silence mass zero (`Vegas.silence_slotChoiceOf_apply`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  [Fintype Player] (bounds : MessageBounds setup.informationGraph)

omit [Fintype Player] in
/-- At an active player's binding turn whose canonical slot is fresh, the
as-if-honest response is the slot tier's response at the canonical slot. -/
theorem honestResponse_eq_slotResponse (assessment : setup.intendedModel.BehavioralAssessment)
    (who : Player) (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
    (turn : view.application.publicView.ownTurn? who = some event) {payload : L.Ty}
    {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (node : nodeView setup.informationGraph event = .bind who payload outputEq codeEq) (serial :
      Nat)
    (active : who ∉ view.application.publicView.observation.defaulted)
    (selected : canonicalFreshSlot who view.application = some serial) :
    honestResponse setup timeouts leaks assessment who past view =
      (asIfHonestProfile setup timeouts leaks assessment who (some (past, view))).map
        (slotResponse setup timeouts leaks who past view event serial) := by
  have fresh := canonicalFreshSlot_spec who view.application serial selected
  unfold honestResponse
  rw [turn]
  refine congrArg (fun response =>
    (asIfHonestProfile setup timeouts leaks assessment who (some (past, view))).map response)
    (funext fun choice => ?_)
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
          exact (canonicalServiceDecision_binding_none timeouts) leaks who past view event
            who payload outputEq codeEq node
      | some value =>
          dsimp only
          rw [(reactiveBinding_normal_of_fresh timeouts) leaks who past view event payload _
            serial fresh]
          exact (canonicalServiceDecision_binding timeouts) leaks who past view event payload
            outputEq codeEq node active serial selected value

variable (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

/-- The one-packet choice of the slot tier's response at a slot to a source
choice. -/
abbrev slotChoiceOf (who : Player) (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
      (slot :
      Nat)
    (choice : Option (OwnAction Player L)) :
    (onePacketModel setup timeouts leaks bounds initial horizon scheduler).Choice who (some (past,
      view)) :=
  responseChoice setup timeouts leaks bounds initial horizon scheduler who (some (past, view))
    (slotResponse setup timeouts leaks who past view event slot choice)

/-- **Distinct offered slot-tier choices.** At a binding of the player's turn,
where every prepared slot the count verdict permits is fresh, an offered
slot-tier choice of a covered source choice at a slot within capacity is the
slot-tier choice of no other covered source choice or slot within capacity. -/
theorem slotChoiceOf_injective (who : Player) (past : List (application setup timeouts
  leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
    {owner : Player} {payload : L.Ty}
    {outputEq : setup.informationGraph.outputLayout event = .binding owner payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind owner payload}
    (node : nodeView setup.informationGraph event = .bind owner payload outputEq codeEq)
    (freshOfPermitted : ∀ slot, countPermits ((application setup timeouts leaks).outputs past)
      (slotEnvelope setup timeouts leaks who past view event slot) = true →
        view.application.candidates (.prepared slot) = .fresh)
    {slot other : Nat} (slotCapacity : slot < bounds.candidateCount)
    (otherCapacity : other < bounds.candidateCount) {first second : Option (OwnAction Player L)}
    (firstCovered : CoveredBinding setup bounds event first)
    (secondCovered : CoveredBinding setup bounds event second)
    (offered : slotResponse setup timeouts leaks who past view event slot first ∈
      bounds.onePacketActions timeouts leaks who past view)
    (same : slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event
      other
        second =
      slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event slot
        first) :
    other = slot ∧ second = first := by
  classical
  obtain ⟨firstAction, firstEncoded, firstValues⟩ := firstCovered
  obtain ⟨_, firstSuccess, _⟩ := firstValues owner payload outputEq codeEq node
  obtain ⟨material, transmits, _⟩ := slotResponse_transmission setup timeouts leaks who past view
    event
    node slot first firstAction firstEncoded (by rw [firstSuccess]; rfl)
  have values := congrArg Subtype.val same
  have firstValue : (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past
    view event
      slot first).1 = some (slotResponse setup timeouts leaks who past view event slot first) := by
    simp only [slotChoiceOf, responseChoice, offered, ↓reduceDIte]
  rw [firstValue] at values
  by_cases otherOffered : slotResponse setup timeouts leaks who past view event other second ∈
      bounds.onePacketActions timeouts leaks who past view
  · have secondValue : (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past
      view
        event other second).1 = some (slotResponse setup timeouts leaks who past view event other
          second) :=
      by simp only [slotChoiceOf, responseChoice, otherOffered, ↓reduceDIte]
    rw [secondValue] at values
    have responses := Option.some.inj values
    have slotFresh := freshOfPermitted slot ((slotResponse_mem_onePacket_iff setup timeouts leaks
      bounds who
      past view event node slot slotCapacity first ⟨firstAction, firstEncoded, firstValues⟩).mp
        offered)
    have otherFresh := freshOfPermitted other ((slotResponse_mem_onePacket_iff setup timeouts leaks
      bounds
      who past view event node other otherCapacity second secondCovered).mp otherOffered)
    obtain ⟨slotEq, encodedEq⟩ := slotResponse_injective setup timeouts leaks bounds who past view
      event
      node other slot otherFresh slotFresh second first secondCovered
      ⟨firstAction, firstEncoded, firstValues⟩ responses
    obtain ⟨secondAction, secondEncoded, _⟩ := secondCovered
    rw [secondEncoded, firstEncoded] at encodedEq
    cases Option.some.inj encodedEq
    exact ⟨slotEq, encode_injective setup event secondEncoded firstEncoded⟩
  · have secondValue : (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past
      view
        event other second).1 = some ⟨none⟩ := by
      simp only [slotChoiceOf, responseChoice, otherOffered, ↓reduceDIte]
    rw [secondValue] at values
    have silent := congrArg ReactiveApplication.Action.transmission (Option.some.inj values)
    rw [transmits] at silent
    cases silent

/-- **A pending binding with covered as-if-honest play.** The active player's turn is a
binding of the player; every source choice as-if-honest play supports encodes
to a covered value; the candidate capacity is at least one; and every prepared
slot the count verdict permits is fresh. -/
structure CoveredPendingBinding (assessment : setup.intendedModel.BehavioralAssessment)
    (who : Player) (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (event : setup.informationGraph.EventId)
    (payload : L.Ty) (outputEq : setup.informationGraph.outputLayout event = .binding who payload)
    (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload) : Prop where
  turn : view.application.publicView.ownTurn? who = some event
  active : who ∉ view.application.publicView.observation.defaulted
  node : nodeView setup.informationGraph event = .bind who payload outputEq codeEq
  covered : ∀ choice ∈ (asIfHonestProfile setup timeouts leaks assessment who (some (past,
    view))).support,
    CoveredBinding setup bounds event choice
  capacity : 1 ≤ bounds.candidateCount
  freshOfPermitted : ∀ slot, countPermits ((application setup timeouts leaks).outputs past)
    (slotEnvelope setup timeouts leaks who past view event slot) = true →
      view.application.candidates (.prepared slot) = .fresh

omit [Fintype Player] in
/-- The tremble slots are the slots within capacity, when it is at least one. -/
theorem mem_trembleSlots_iff (capacity : 1 ≤ bounds.candidateCount) (slot : Nat) :
    slot ∈ trembleSlots setup bounds ↔ slot < bounds.candidateCount := by
  unfold trembleSlots
  rw [Finset.mem_range, max_eq_right capacity]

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
    (((reactiveNormalization timeouts) leaks).menu_mem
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


/-- **The as-if-honest mass of an offered commitment.** At a covered pending
binding with canonical slot `serial`, the as-if-honest choice gives an offered
slot-tier choice of a supported source choice its as-if-honest mass at the
canonical slot, and nothing at another slot. -/
theorem honestChoice_slotChoiceOf_apply {assessment : setup.intendedModel.BehavioralAssessment}
    {who : Player} {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {event : setup.informationGraph.EventId}
    {payload : L.Ty} {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (site : CoveredPendingBinding setup timeouts leaks bounds assessment who past view event payload
      outputEq codeEq) {serial : Nat}
    (selected : canonicalFreshSlot who view.application = some serial) {slot : Nat}
    {choice : Option (OwnAction Player L)}
    (supported : choice ∈ (asIfHonestProfile setup timeouts leaks assessment who
      (some (past, view))).support) (slotCapacity : slot < bounds.candidateCount)
    (offered : slotResponse setup timeouts leaks who past view event slot choice ∈
      bounds.onePacketActions timeouts leaks who past view) :
    honestChoice setup timeouts leaks bounds initial horizon scheduler assessment who (some (past,
      view))
        (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event slot
          choice) =
      if slot = serial then
        asIfHonestProfile setup timeouts leaks assessment who (some (past, view)) choice
      else 0 := by
  change (honestResponse setup timeouts leaks assessment who past view).map _ _ = _
  rw [honestResponse_eq_slotResponse setup timeouts leaks assessment who past view event site.turn
    site.node serial site.active selected, PMF.map_comp]
  split
  · rename_i same
    subst same
    exact map_apply_of_injOn _ (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler
      who past
      view event slot) choice fun other otherSupported equal =>
        (slotChoiceOf_injective setup timeouts leaks bounds initial horizon scheduler who past view
          event
          site.node site.freshOfPermitted slotCapacity
            slotCapacity (site.covered choice supported)
          (site.covered other otherSupported) offered equal).2
  · rename_i different
    apply map_apply_eq_zero_of_forall_ne
    intro other otherSupported equal
    change slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event
      serial
      other = slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view
        event slot
      choice at equal
    by_cases serialCapacity : serial < bounds.candidateCount
    · exact different (slotChoiceOf_injective setup timeouts leaks bounds initial horizon scheduler
        who past
        view event site.node site.freshOfPermitted
          slotCapacity serialCapacity
        (site.covered choice supported) (site.covered
          other otherSupported) offered equal).1.symm
    · exfalso
      obtain ⟨action, encoded, values⟩ := site.covered choice supported
      obtain ⟨_, successful, _⟩ := values who payload outputEq codeEq site.node
      obtain ⟨material, transmits, _⟩ := slotResponse_transmission setup timeouts leaks who past
        view
        event site.node slot choice action encoded (by rw [successful]; rfl)
      have values := congrArg Subtype.val equal
      have offeredValue : (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who
        past view
          event slot choice).1 = some (slotResponse setup timeouts leaks who past view event slot
            choice) :=
        by simp only [slotChoiceOf, responseChoice, offered, ↓reduceDIte]
      rw [offeredValue] at values
      by_cases otherOffered : slotResponse setup timeouts leaks who past view event serial other ∈
          bounds.onePacketActions timeouts leaks who past view
      · obtain ⟨otherAction, otherEncoded, otherValues⟩ := site.covered other
          otherSupported
        obtain ⟨_, otherSuccess, _⟩ := otherValues who payload outputEq codeEq site.node
        obtain ⟨otherMaterial, otherTransmits, otherEnvelope⟩ := slotResponse_transmission setup
          timeouts
          leaks who past view event site.node serial other otherAction
            otherEncoded (by rw [otherSuccess]; rfl)
        have effective := ((bounds.mem_onePacketActions timeouts leaks who past view
          _).mp otherOffered).1
        have packetEq : otherMaterial.call.packet = .commitment event (who, .prepared serial) :=
          congrArg (fun message : Message Player (WitnessedPacket setup.informationGraph) =>
            message.payload.call) otherEnvelope
        exact serialCapacity (offered_commitment_capacity who past view _
          effective
          otherMaterial otherTransmits packetEq)
      · have otherValue : (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who
          past view
            event serial other).1 = some ⟨none⟩ := by
          simp only [slotChoiceOf, responseChoice, otherOffered, ↓reduceDIte]
        rw [otherValue] at values
        have silent := congrArg ReactiveApplication.Action.transmission (Option.some.inj values)
        rw [transmits] at silent
        cases silent

/-- At the player's turn, the slot tier as a law over one-packet choices is the
slot-tier choice of a uniform slot and an independent as-if-honest choice. -/
theorem slotChoice_eq_map {assessment : setup.intendedModel.BehavioralAssessment}
    {who : Player} {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {event : setup.informationGraph.EventId}
    (turn : view.application.publicView.ownTurn? who = some event) :
    slotChoice setup timeouts leaks bounds initial horizon scheduler assessment who (some (past,
      view)) =
      (slotPairs setup timeouts leaks bounds assessment who past view).map fun pair =>
        slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event
          pair.1
          pair.2 := by
  have tier : slotTierResponse setup timeouts leaks bounds assessment who past view =
      (slotPairs setup timeouts leaks bounds assessment who past view).map fun pair =>
        slotResponse setup timeouts leaks who past view event pair.1 pair.2 := by
    simp only [slotTierResponse, turn]
  rw [slotChoice, tier, PMF.map_comp]
  congr 1

/-- **The slot-tier mass of an offered commitment.** At a covered pending
binding, the slot tier gives an offered slot-tier choice of a supported source
choice at a tremble slot the uniform slot mass times its as-if-honest mass. -/
theorem slotChoice_slotChoiceOf_apply {assessment : setup.intendedModel.BehavioralAssessment}
    {who : Player} {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {event : setup.informationGraph.EventId}
    {payload : L.Ty} {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (site : CoveredPendingBinding setup timeouts leaks bounds assessment who past view event payload
      outputEq codeEq) {slot : Nat} {choice : Option (OwnAction Player L)}
    (supported : choice ∈ (asIfHonestProfile setup timeouts leaks assessment who
      (some (past, view))).support) (slotCapacity : slot < bounds.candidateCount)
    (offered : slotResponse setup timeouts leaks who past view event slot choice ∈
      bounds.onePacketActions timeouts leaks who past view) :
    slotChoice setup timeouts leaks bounds initial horizon scheduler assessment who (some (past,
      view))
        (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event slot
          choice) =
      uniformOn (trembleSlots setup bounds) (trembleSlots_nonempty setup bounds) slot *
        asIfHonestProfile setup timeouts leaks assessment who (some (past, view)) choice := by
  rw [slotChoice_eq_map (timeouts := timeouts) initial horizon scheduler site.turn]
  have injective : ∀ pair ∈ (slotPairs setup timeouts leaks bounds assessment who past
    view).support,
      slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event pair.1
          pair.2 =
        slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event slot
          choice → pair = (slot, choice) := by
    intro pair pairSupported equal
    obtain ⟨pairSlot, slotDrawn, inner⟩ := (PMF.mem_support_bind_iff _ _ _).mp pairSupported
    obtain ⟨pairChoice, choiceDrawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp inner
    dsimp only at equal
    have pairCapacity : pairSlot < bounds.candidateCount :=
      (mem_trembleSlots_iff setup bounds site.capacity pairSlot).mp
        ((mem_support_uniformOn_iff _ _).mp slotDrawn)
    obtain ⟨slotEq, choiceEq⟩ := slotChoiceOf_injective setup timeouts leaks bounds initial horizon
      scheduler who past view event site.node site.freshOfPermitted slotCapacity pairCapacity
      (site.covered choice supported) (site.covered
        pairChoice choiceDrawn) offered equal
    rw [slotEq, choiceEq]
  have mapped := map_apply_of_injOn _ (fun pair : Nat × Option (OwnAction Player L) =>
    slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event pair.1
      pair.2)
    (slot, choice) injective
  dsimp only at mapped
  rw [mapped]
  exact slotPairs_apply setup timeouts leaks bounds assessment who past view slot choice

/-- An offered transmitting choice is not silence. -/
theorem silence_slotChoiceOf_apply {assessment : setup.intendedModel.BehavioralAssessment}
    {who : Player} {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {event : setup.informationGraph.EventId}
    {payload : L.Ty} {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (site : CoveredPendingBinding setup timeouts leaks bounds assessment who past view event payload
      outputEq codeEq) {slot : Nat} {choice : Option (OwnAction Player L)}
    (supported : choice ∈ (asIfHonestProfile setup timeouts leaks assessment who
      (some (past, view))).support)
    (offered : slotResponse setup timeouts leaks who past view event slot choice ∈
      bounds.onePacketActions timeouts leaks who past view) :
    PMF.pure (silenceChoice setup timeouts leaks bounds initial horizon scheduler who (some (past,
      view)))
        (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past view event slot
          choice) = 0 := by
  classical
  refine PMF.pure_apply_of_ne _ _ fun same => ?_
  obtain ⟨action, encoded, values⟩ := site.covered choice supported
  obtain ⟨_, successful, _⟩ := values who payload outputEq codeEq site.node
  obtain ⟨material, transmits, _⟩ := slotResponse_transmission setup timeouts leaks who past view
    event
    site.node slot choice action encoded (by rw [successful]; rfl)
  have values := congrArg Subtype.val same
  have offeredValue : (slotChoiceOf setup timeouts leaks bounds initial horizon scheduler who past
    view
      event slot choice).1 = some (slotResponse setup timeouts leaks who past view event slot
        choice) := by
    simp only [slotChoiceOf, responseChoice, offered, ↓reduceDIte]
  have silenceValue : (silenceChoice setup timeouts leaks bounds initial horizon scheduler who
      (some (past, view))).1 = some ⟨none⟩ := by
    simp only [silenceChoice, responseChoice]
    split <;> rfl
  rw [offeredValue, silenceValue] at values
  have silent := congrArg ReactiveApplication.Action.transmission (Option.some.inj values)
  rw [transmits] at silent
  cases silent

end Vegas
