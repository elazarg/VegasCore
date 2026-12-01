module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.StepFactors

@[expose] public section

/-! # Masses of a response step

Along every history of the one-packet game, the key's pending event is the
player's pending event (`Vegas.LateKey.ofView_pending`), and the key is a late
delivery exactly when the information state is (`Vegas.LateKey.ofView_isLate`).

The late options give a realized response with positive content its content
factor times the late-option factor: without a pending event
(`Vegas.onePacket_settled_lateChoice`) and at a pending binding
(`Vegas.onePacket_pendingBinding_lateChoice`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- Laws pushed along maps agreeing on the support agree. -/
private theorem map_congr_support {α β : Type} (law : PMF α) {f g : α → β}
    (agree : ∀ x ∈ law.support, f x = g x) : law.map f = law.map g := by
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases supported : x ∈ law.support
  · rw [agree x supported]
  · simp [(PMF.apply_eq_zero_iff law x).mpr supported]

private theorem map_fun_const {α β : Type} (law : PMF α) (b : β) :
    law.map (fun _ => b) = PMF.pure b :=
  PMF.map_const law b

section Reads

variable {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
  {control : (application setup timeouts leaks).Control}

/-- Along every history, the key's pending event is the player's pending
event. -/
theorem LateKey.ofView_pending
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control))
    (who : Player) :
    (LateKey.ofView setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).pending =
      pendingEvent setup timeouts leaks who (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who)) := by
  classical
  unfold LateKey.pending pendingEvent
  change (control.execution.application.publicView.ownTurn? who).filter _ =
    (control.execution.application.publicView.ownTurn? who).filter _
  congr 1
  funext event
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not,
    LateKey.ofView_recorded (timeouts := timeouts) trace who event]
  cases (eventRecorded timeouts) leaks (control.execution.logs who) event <;> simp

/-- Along every history, the key is a late delivery exactly when the
information state is. -/
theorem LateKey.ofView_isLate
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control))
    (who : Player) :
    (LateKey.ofView setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).IsLate (timeouts :=
        timeouts) ↔
      LateDelivery setup timeouts leaks who (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who)) := by
  unfold LateKey.IsLate LateDelivery
  rw [LateKey.ofView_pending trace who]
  constructor
  · rintro ⟨event, pending, entry, member, turn⟩
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    exact ⟨_, _, event, rfl, pending, original, originalMember, turn⟩
  · rintro ⟨past, view, event, same, pending, entry, member, turn⟩
    cases same
    exact ⟨event, pending, _, List.mem_map.mpr ⟨entry, member, rfl⟩, turn⟩

end Reads

section Late

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **Late options without a pending event.** Along every history of the
one-packet game, without a pending event, every late option is silence. -/
theorem onePacket_settled_lateChoice (assessment : setup.intendedModel.BehavioralAssessment)
    {slots : Nat} {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player)
    (settled : pendingEvent setup timeouts leaks who (some (control.execution.logs who,
      control.execution.observe (application setup timeouts leaks) who)) = none)
    (option : LateOption slots) :
    lateChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler assessment
      who
        (some (control.execution.logs who,
          control.execution.observe (application setup timeouts leaks) who)) option
        (silenceChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler who
          (some (control.execution.logs who,
            control.execution.observe (application setup timeouts leaks) who))) = 1 := by
  cases option with
  | none =>
      rw [lateChoice_none]
      exact PMF.pure_apply_self _
  | some slot =>
      cases turn : control.execution.application.publicView.ownTurn? who with
      | none =>
          change (lateResponse setup timeouts leaks assessment who _ _ (some slot)).map _ _ = 1
          unfold lateResponse
          rw [show (control.execution.observe (application setup timeouts leaks)
            who).application.publicView.ownTurn? who = none from turn]
          dsimp only
          rw [PMF.pure_map]
          exact PMF.pure_apply_self _
      | some event =>
          have recorded : (eventRecorded timeouts) leaks (control.execution.logs who)
              event = true := by
            unfold pendingEvent at settled
            change (control.execution.application.publicView.ownTurn? who).filter _ = none
              at settled
            rw [turn, Option.filter_some] at settled
            by_contra unrecorded
            simp [unrecorded] at settled
          rw [lateChoice_some_eq_map (timeouts := timeouts) assessment who _ _ event turn slot,
            map_congr_support (g := fun _ => silenceChoice setup timeouts leaks bounds
              (initialDistribution
              setup)
              horizon scheduler who (some (control.execution.logs who,
                control.execution.observe (application setup timeouts leaks) who))) _
              fun choice _ => onePacket_responseChoice_of_recorded (timeouts := timeouts) trace who
                event recorded _
                (slotResponse_names (timeouts := timeouts) who _ _ event slot.val choice),
            map_fun_const]
          exact PMF.pure_apply_self _

open Classical in
/-- **Late options at a pending binding.** Along every history of the one-packet
game, at a binding of the player's turn its recall has not submitted for, a late
option gives a realized response with positive content its content factor times
the late-option factor. -/
theorem onePacket_pendingBinding_lateChoice
    (assessment : setup.intendedModel.BehavioralAssessment)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId)
    (turn : control.execution.application.publicView.ownTurn? who = some event)
    (unsent : (eventRecorded timeouts) leaks (control.execution.logs who) event = false)
    {payload : L.Ty} {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (node : nodeView setup.informationGraph event = .bind who payload outputEq codeEq)
    (response : (application setup timeouts leaks).Action)
    (member : response ∈ bounds.onePacketActions timeouts leaks who
      (control.execution.logs who) (control.execution.observe (application setup timeouts leaks)
        who))
    (positive : 0 < contentFactor setup timeouts leaks assessment who control.execution
      (control.execution.respond (application setup timeouts leaks) who response) response)
    (choice : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).Choice who
      (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who)))
    (chosen : choice.1 = some response) {slots : Nat} (option : LateOption slots) :
    (lateChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
      assessment who _
      option
        choice).toReal =
      contentFactor setup timeouts leaks assessment who control.execution
          (control.execution.respond (application setup timeouts leaks) who response) response *
        lateOptionFactor (timeouts := timeouts) bounds
          (LateKey.ofView setup timeouts leaks who (control.execution.logs who)
            (control.execution.observe (application setup timeouts leaks) who))
          (LateKey.ofView setup timeouts leaks who
            ((control.execution.respond (application setup timeouts leaks) who response).logs who)
            ((control.execution.respond (application setup timeouts leaks) who response).observe
              (application setup timeouts leaks) who)) option := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have capacityOne : 1 ≤ bounds.candidateCount :=
    Nat.one_le_iff_ne_zero.mpr fun zero => by
      have := capacity who
      omega
  have pending : (LateKey.ofView setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).pending = some event := by
    rw [LateKey.ofView_pending rawTrace who]
    unfold pendingEvent
    change (control.execution.application.publicView.ownTurn? who).filter _ = _
    rw [turn, Option.filter_some, unsent]
    rfl
  have site := onePacket_coveredPendingBinding (timeouts := timeouts) assessment covers capacityOne
    trace who event turn
    node
  cases option with
  | none =>
      rw [lateChoice_none]
      exact (onePacket_pendingBinding_operational_masses (timeouts := timeouts) assessment covers
        capacity trace who
        event turn unsent node response member positive choice chosen).2.1
  | some slot =>
      unfold lateOptionFactor
      rw [pending]
      dsimp only
      rw [node]
      dsimp only
      rw [lateChoice_some_eq_map (timeouts := timeouts) assessment who _ _ event turn slot]
      cases sends : response.transmission with
      | none =>
          have silent : response = ⟨none⟩ := by
            rcases response with ⟨transmission⟩
            change transmission = none at sends
            rw [sends]
          subst silent
          have choiceEq := choice_eq_silenceChoice (timeouts := timeouts) who _ _ choice chosen
          subst choiceEq
          have contentOne : contentFactor setup timeouts leaks assessment who control.execution
              (control.execution.respond (application setup timeouts leaks) who ⟨none⟩) ⟨none⟩ = 1
                := rfl
          have lastNone : ((LateKey.ofView setup timeouts leaks who
              ((control.execution.respond (application setup timeouts leaks) who ⟨none⟩).logs who)
              ((control.execution.respond (application setup timeouts leaks) who ⟨none⟩).observe
                (application setup timeouts leaks) who)).lastEmitted.map fun
                  message =>
                  message.payload.call : Option (Payload setup.informationGraph)) = none := by
            rw [LateKey.respond_lastEmitted]
            rfl
          rw [contentOne, one_mul, lastNone]
          dsimp only
          rw [LateKey.ofView_slotPermitted (timeouts := timeouts) rawTrace who event slot.val]
          by_cases open_ : slot.val < bounds.candidateCount ∧
              countPermits ((application setup timeouts leaks).outputs (control.execution.logs
                who))
                (slotEnvelope setup timeouts leaks who (control.execution.logs who)
                  (control.execution.observe (application setup timeouts leaks) who) event
                    slot.val) = true
          · simp only [open_, and_self, ↓reduceIte]
            rw [map_apply_eq_zero_of_forall_ne, ENNReal.toReal_zero]
            intro other supported same
            have covered := onePacket_honest_covered (timeouts := timeouts) assessment covers trace
              who event turn other
              supported
            have offered := (slotResponse_mem_onePacket_iff setup timeouts leaks bounds who _ _
              event node
              slot.val open_.1 other covered).mpr open_.2
            obtain ⟨action, encoded, values⟩ := covered
            obtain ⟨value, successful, _⟩ := values who payload outputEq codeEq node
            obtain ⟨material, transmits, _⟩ := slotResponse_transmission setup timeouts leaks who
              (control.execution.logs who)
              (control.execution.observe (application setup timeouts leaks) who) event node
                slot.val other
              action encoded (by rw [successful]; rfl)
            have values := congrArg Subtype.val same
            simp only [slotChoiceOf, responseChoice, offered, silenceChoice,
              bounds.silence_onePacket timeouts leaks who, ↓reduceDIte] at values
            have silent := congrArg ReactiveApplication.Action.transmission
              (Option.some.inj values)
            rw [transmits] at silent
            cases silent
          · simp only [open_, ↓reduceIte]
            rw [map_congr_support (g := fun _ => silenceChoice setup timeouts leaks bounds
                (initialDistribution setup) horizon scheduler who (some (control.execution.logs who,
                  control.execution.observe (application setup timeouts leaks) who))) _
                fun other supported => by
                  apply responseChoice_of_not_offered (timeouts := timeouts)
                  intro offered
                  have covered := onePacket_honest_covered (timeouts := timeouts) assessment covers
                    trace who event turn
                    other supported
                  obtain ⟨action, encoded, values⟩ := covered
                  obtain ⟨value, successful, _⟩ := values who payload outputEq codeEq node
                  obtain ⟨material, transmits, envelope⟩ := slotResponse_transmission setup
                    timeouts leaks
                    who (control.execution.logs who)
                    (control.execution.observe (application setup timeouts leaks) who) event node
                      slot.val
                    other action encoded (by rw [successful]; rfl)
                  have packetEq : material.call.packet =
                      .commitment event (who, .prepared slot.val) :=
                    congrArg (fun message : Message Player (WitnessedPacket setup.informationGraph)
                      =>
                      message.payload.call) envelope
                  have slotCapacity := offered_commitment_capacity (timeouts := timeouts) who _ _ _
                    ((bounds.mem_onePacketActions timeouts leaks who _ _ _).mp offered).1
                    material transmits packetEq
                  exact open_ ⟨slotCapacity, (slotResponse_mem_onePacket_iff setup timeouts leaks
                    bounds
                    who _ _ event node slot.val slotCapacity other
                    (onePacket_honest_covered (timeouts := timeouts) assessment covers trace who
                      event turn other
                      supported)).mp offered⟩,
              map_fun_const, PMF.pure_apply_self, ENNReal.toReal_one]
      | some material =>
          obtain ⟨serial, value, slotCapacity, responseEq, contentEq⟩ :=
            onePacket_commitment_realized (timeouts := timeouts) assessment trace who event turn
              node response member
              material sends positive
          have supported : sourceOfValue setup event outputEq value ∈ (asIfHonestProfile setup
            timeouts
              leaks assessment who (some (control.execution.logs who,
                control.execution.observe (application setup timeouts leaks) who))).support := by
            rw [contentEq] at positive
            exact (PMF.mem_support_iff _ _).mpr (ENNReal.toReal_pos_iff.mp positive).1.ne'
          have offered : slotResponse setup timeouts leaks who (control.execution.logs who)
              (control.execution.observe (application setup timeouts leaks) who) event serial
              (sourceOfValue setup event outputEq value) ∈ bounds.onePacketActions
                timeouts leaks who (control.execution.logs who)
                (control.execution.observe (application setup timeouts leaks) who) :=
            responseEq ▸ member
          have choiceEq : choice = slotChoiceOf setup timeouts leaks bounds
            (initialDistribution setup)
            horizon
              scheduler who (control.execution.logs who)
              (control.execution.observe (application setup timeouts leaks) who) event serial
              (sourceOfValue setup event outputEq value) := by
            apply Subtype.ext
            rw [chosen, responseEq]
            simp only [slotChoiceOf, responseChoice, offered, ↓reduceDIte]
          obtain ⟨delivered, transmits, envelope⟩ := slotResponse_transmission setup timeouts leaks
            who
            (control.execution.logs who) (control.execution.observe (application setup timeouts
              leaks)
              who) event node serial (sourceOfValue setup event outputEq value) _
            (sourceOfValue_encoded setup event outputEq codeEq value) (by simp)
          rw [← responseEq, sends] at transmits
          cases Option.some.inj transmits
          have packetEq : material.call.packet = .commitment event (who, .prepared serial) :=
            congrArg (fun message : Message Player (WitnessedPacket setup.informationGraph) =>
              message.payload.call) envelope
          have lastCall : ((LateKey.ofView setup timeouts leaks who
              ((control.execution.respond (application setup timeouts leaks) who response).logs
                who)
              ((control.execution.respond (application setup timeouts leaks) who response).observe
                (application setup timeouts leaks) who)).lastEmitted.map fun
                  message =>
                  message.payload.call : Option (Payload setup.informationGraph)) =
              some (.commitment event (who, .prepared serial)) := by
            rw [LateKey.respond_lastEmitted, sends]
            exact congrArg some packetEq
          rw [lastCall]
          dsimp only
          subst choiceEq
          rw [map_slotChoiceOf_apply (timeouts := timeouts) site slot.val supported slotCapacity
            offered, contentEq]
          split
          · rw [mul_one]
          · rw [ENNReal.toReal_zero, mul_zero]

end Late

end Vegas
