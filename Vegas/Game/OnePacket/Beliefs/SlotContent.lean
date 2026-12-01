module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.LateMasses
public import Vegas.Game.OnePacket.Choice.BindingSite
public import Vegas.Pending.ReactiveUnusableBinding

@[expose] public section

/-! # The content of a slot-tier response

Along every history of the one-packet game, at a binding of the player's turn,
committing a covered source choice at a slot the one-packet menu offers sends
a packet whose content factor is the as-if-honest mass of that choice
(`Vegas.contentFactor_slotResponse_bind`): the menu's count verdict leaves the
slot fresh, so the submitted value is the binding the packet commits, and it
decodes back to the choice.

So a transmitting choice of content factor zero is the slot-tier choice of no
supported source choice (`Vegas.slotChoiceOf_ne_of_zeroContent`), and the
as-if-honest choice, the slot tier, every late option and silence give it no
mass (`Vegas.tierMasses_of_zeroContent`).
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

/-- **The content of a slot-tier commitment.** Along every history of the
one-packet game, at a binding of the player's turn, an offered commitment of a
covered source choice at a slot has content factor the as-if-honest mass of the
choice. -/
theorem contentFactor_slotResponse_bind
    (assessment : setup.intendedModel.BehavioralAssessment)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId) {payload : L.Ty}
    {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (node : nodeView setup.informationGraph event = .bind who payload outputEq codeEq)
    (slot : Nat) (choice : Option (OwnAction Player L))
    (covered : CoveredBinding setup bounds event choice)
    (member : slotResponse setup timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) event slot choice ∈
      bounds.onePacketActions timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who)) :
    contentFactor setup timeouts leaks assessment who control.execution
        (control.execution.respond (application setup timeouts leaks) who
          (slotResponse setup timeouts leaks who (control.execution.logs who)
            (control.execution.observe (application setup timeouts leaks) who) event slot choice))
        (slotResponse setup timeouts leaks who (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who) event slot choice) =
      (asIfHonestProfile setup timeouts leaks assessment who (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who)) choice).toReal := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have recalled := (countRecall_history timeouts) leaks rawTrace
  obtain ⟨action, encoded, values⟩ := covered
  obtain ⟨value, successful, _⟩ := values who payload outputEq codeEq node
  obtain ⟨material, transmits, envelope⟩ := slotResponse_transmission setup timeouts leaks who
    (control.execution.logs who) (control.execution.observe (application setup timeouts leaks) who)
    event node slot choice action encoded (by rw [successful]; rfl)
  -- The count verdict leaves the slot fresh.
  obtain ⟨_, permitted⟩ := (bounds.mem_onePacketActions timeouts leaks who _ _ _).mp member
  have verdict : CountPermits ((application setup timeouts leaks).outputs (control.execution.logs
    who))
      ((localEnvelope timeouts) leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) material) := by
    rcases permitted with silent | ⟨other, otherSends, counted⟩
    · rw [transmits] at silent
      cases silent
    · rw [transmits] at otherSends
      cases Option.some.inj otherSends
      exact (countPermits_eq_true_iff _ _).mp counted
  rw [envelope] at verdict
  have correct := verdict.2.1
  unfold CountCallCorrect at correct
  dsimp only [slotEnvelope] at correct
  obtain ⟨_, _, _, _, unused⟩ := correct
  have freshState : control.execution.application.candidates.lookup (who, .prepared slot) =
      .fresh := by
    refine ((preparedFresh_history (timeouts := timeouts) horizon scheduler rawTrace) who
      slot).mpr ?_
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
      recalled.2.1 who material, envelope] at earlier
    exact unused message earlier committed call
  have fresh : (control.execution.observe (application setup timeouts leaks)
    who).application.candidates
      (.prepared slot) = .fresh := freshState
  -- The response commits the value at the slot.
  have responseEq : slotResponse setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) event slot choice =
      ⟨some ⟨⟨.commitment event (who, .prepared slot), some ⟨payload, value⟩⟩, .none⟩⟩ := by
    rw [slotResponse_of_bind setup timeouts leaks who _ _ event node slot choice action encoded,
      successful]
    dsimp only
    rw [(reactiveBinding_normal_of_fresh timeouts) leaks who _ _ event payload _ slot fresh]
    rfl
  have result := submitted_bindingResult timeouts leaks control.execution who event payload
    slot (some ⟨payload, value⟩) freshState
  have decoded : decodeEventAction setup.program event action = choice := by
    cases choice with
    | none => cases encoded
    | some source =>
        exact decodeEventAction_encodeEventAction?_eq_some setup.program event source action
          encoded
  have actionEq : action = cast (congrArg EventGraph.EventField.Action outputEq.symm)
      (some (.success value) : Option (PublicationResult (L.Val payload))) := by
    rw [← successful]
    simp
  let committed : (application setup timeouts leaks).Action :=
    ⟨some ⟨⟨.commitment event (who, .prepared slot), some ⟨payload, value⟩⟩, .none⟩⟩
  have sourceEq : sentSourceAction setup timeouts leaks
      (control.execution.respond (application setup timeouts leaks) who committed) committed =
        choice := by
    change callContent setup
      (control.execution.respond (application setup timeouts leaks) who committed).application
      (.commitment event (who, .prepared slot)) = choice
    simp only [callContent, node]
    rw [result]
    simp only [Option.bind_some, Raw.as?_mk, Option.elim_some]
    rw [← actionEq, decoded]
  rw [responseEq]
  change ((asIfHonestProfile setup timeouts leaks assessment who
    (some (control.execution.logs who,
      control.execution.observe (application setup timeouts leaks) who)))
        (sentSourceAction setup timeouts leaks
          (control.execution.respond (application setup timeouts leaks) who committed)
          committed)).toReal = _
  rw [sourceEq]

/-- **A zero-content commitment is no slot-tier choice of a supported source
choice.** At a covered pending binding of the player's turn, a transmitting
choice whose content factor is zero is the slot-tier choice of no source choice
as-if-honest play supports, at any slot. -/
theorem slotChoiceOf_ne_of_zeroContent
    (assessment : setup.intendedModel.BehavioralAssessment)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId) {payload : L.Ty}
    {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (site : CoveredPendingBinding setup timeouts leaks bounds assessment who
      (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) event payload outputEq
        codeEq)
    (response : (application setup timeouts leaks).Action) (transmits : response.transmission ≠
      none)
    (zero : contentFactor setup timeouts leaks assessment who control.execution
      (control.execution.respond (application setup timeouts leaks) who response) response = 0)
    (choice : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).Choice who
      (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who)))
    (chosen : choice.1 = some response) (slot : Nat) (source : Option (OwnAction Player L))
    (supported : source ∈ (asIfHonestProfile setup timeouts leaks assessment who
      (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who))).support) :
    slotChoiceOf setup timeouts leaks bounds (initialDistribution setup) horizon scheduler who
      (control.execution.logs who) (control.execution.observe (application setup timeouts leaks)
        who)
      event slot source ≠ choice := by
  intro equal
  have values := congrArg Subtype.val equal
  rw [chosen] at values
  by_cases offered : slotResponse setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) event slot source ∈
      bounds.onePacketActions timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who)
  · have offeredValue : (slotChoiceOf setup timeouts leaks bounds
      (initialDistribution setup) horizon
      scheduler who
        (control.execution.logs who) (control.execution.observe (application setup timeouts
          leaks) who)
        event slot source).1 = some (slotResponse setup timeouts leaks who
          (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who) event slot source)
            := by
      simp only [slotChoiceOf, responseChoice, offered, ↓reduceDIte]
    rw [offeredValue] at values
    have responseEq := Option.some.inj values
    rw [← responseEq, contentFactor_slotResponse_bind (timeouts := timeouts) assessment trace who
      event site.node slot
      source (site.covered source supported) offered] at zero
    have positive := (PMF.mem_support_iff _ _).mp supported
    exact positive ((ENNReal.toReal_eq_zero_iff _).mp zero |>.resolve_right
      (PMF.apply_ne_top _ _))
  · have silentValue : (slotChoiceOf setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler who
        (control.execution.logs who) (control.execution.observe (application setup timeouts
          leaks) who)
        event slot source).1 = some ⟨none⟩ := by
      simp only [slotChoiceOf, responseChoice, offered, ↓reduceDIte]
    rw [silentValue] at values
    have responseEq := Option.some.inj values
    rw [← responseEq] at transmits
    exact transmits rfl

/-- **Zero-content commitments have no prescribed mass.** At a covered pending
binding of the player's turn, a transmitting choice of content factor zero has
no mass under the as-if-honest choice, the slot tier, any late option, or
silence. -/
theorem tierMasses_of_zeroContent
    (assessment : setup.intendedModel.BehavioralAssessment)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId) {payload : L.Ty}
    {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (site : CoveredPendingBinding setup timeouts leaks bounds assessment who
      (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) event payload outputEq
        codeEq)
    (response : (application setup timeouts leaks).Action) (transmits : response.transmission ≠
      none)
    (zero : contentFactor setup timeouts leaks assessment who control.execution
      (control.execution.respond (application setup timeouts leaks) who response) response = 0)
    (choice : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).Choice who
      (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who)))
    (chosen : choice.1 = some response) :
    honestChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
      assessment who _
      choice =
        0 ∧
      slotChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
        assessment who _
        choice =
        0 ∧
      (∀ {slots : Nat} (option : LateOption slots),
        lateChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
          assessment who
          _ option
          choice = 0) ∧
      PMF.pure (silenceChoice setup timeouts leaks bounds (initialDistribution setup) horizon
        scheduler
        who _)
        choice = 0 := by
  have avoided := slotChoiceOf_ne_of_zeroContent (timeouts := timeouts) assessment trace who event
    site response
    transmits zero choice chosen
  have silenceNe : silenceChoice setup timeouts leaks bounds (initialDistribution setup) horizon
    scheduler who
      (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who)) ≠ choice := by
    intro equal
    have values := congrArg Subtype.val equal
    rw [chosen] at values
    have silentValue : (silenceChoice setup timeouts leaks bounds
      (initialDistribution setup) horizon
      scheduler who
        (some (control.execution.logs who,
          control.execution.observe (application setup timeouts leaks) who))).1 = some ⟨none⟩ := by
      simp only [silenceChoice, responseChoice,
        bounds.silence_onePacket timeouts leaks who, ↓reduceDIte]
    rw [silentValue] at values
    have responseEq := Option.some.inj values
    rw [← responseEq] at transmits
    exact transmits rfl
  obtain ⟨canonical, selected⟩ := onePacket_canonicalFreshSlot_exists (timeouts := timeouts)
    trace who
  refine ⟨?_, ?_, fun option => ?_, PMF.pure_apply_of_ne _ _ silenceNe.symm⟩
  · change (honestResponse setup timeouts leaks assessment who _ _).map _ choice = 0
    rw [honestResponse_eq_slotResponse setup timeouts leaks assessment who _ _ event site.turn
      site.node
      canonical site.active selected, PMF.map_comp]
    exact map_apply_eq_zero_of_forall_ne _ _ _ fun source supported =>
      avoided canonical source supported
  · rw [slotChoice_eq_map (timeouts := timeouts) (initialDistribution setup) horizon scheduler
      site.turn]
    refine map_apply_eq_zero_of_forall_ne _ _ _ fun pair pairSupported => ?_
    obtain ⟨pairSlot, _, inner⟩ := (PMF.mem_support_bind_iff _ _ _).mp pairSupported
    obtain ⟨pairSource, sourceSupported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp inner
    exact avoided pairSlot pairSource sourceSupported
  · cases option with
    | none =>
        rw [lateChoice_none]
        exact PMF.pure_apply_of_ne _ _ silenceNe.symm
    | some slot =>
        rw [lateChoice_some_eq_map (timeouts := timeouts) assessment who _ _ event site.turn slot]
        exact map_apply_eq_zero_of_forall_ne _ _ _ fun source supported =>
          avoided slot.val source supported

end Vegas
