module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.SlotDistributionForced
public import Vegas.Game.OnePacket.Beliefs.IrregularBound

@[expose] public section

/-! # Responses have positive step response

A transmission gives the slot tier a positive factor: one without a pending
event, the uniform slot mass at a pending binding, and one at a pending reveal
(`Vegas.slotTierFactor_pos_of_transmits`); silence has silence factor one. With
a tremble scale strictly between zero and one, the step response of every
response is therefore positive (`Vegas.stepResponse_pos_of_respond`), and so is
the operational mass of the certificate's steps at every response
(`Vegas.certificate_mass_pos`). Irregular responses are then bounded by their
response mass over the operational mass
(`Vegas.IrregularStepBound.ofResponseMass`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime Filter

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  (bounds : MessageBounds setup.informationGraph)

omit [Fintype Player] in
/-- **A transmission has a positive slot-tier factor.** -/
theorem slotTierFactor_pos_of_transmits (before after : LateKey setup timeouts leaks)
    (sent : after.lastEmitted ≠ none) : 0 < slotTierFactor (timeouts :=
      timeouts) bounds before after := by
  have slotsPos : (0 : ℝ) < (trembleSlots setup bounds).card := by
    exact_mod_cast (trembleSlots_nonempty setup bounds).card_pos
  unfold slotTierFactor
  split
  · norm_num
  · split
    · unfold pendingBindingSlotFactor
      cases emitted : after.lastEmitted with
      | none => exact absurd emitted sent
      | some _ => exact one_div_pos.mpr slotsPos
    · unfold transmitFactor silenceFactor
      simp [sent]

variable {bounds} {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}

omit [Fintype Player] in
/-- **Every response has positive step response** under a tremble scale strictly
between zero and one. -/
theorem stepResponse_pos_of_respond {slots : Nat}
    (keyLaw : Option (LateKey setup timeouts leaks) → PMF (LateOption slots)) {scale : ℝ}
    (positive : 0 < scale) (lt_one : scale < 1) (control next : (application setup timeouts
      leaks).Control)
    {actor : Player} (acting : control.actor = some actor)
    (response : (application setup timeouts leaks).Action)
    (nextEq : next.execution = control.execution.respond (application setup timeouts leaks) actor
      response) :
    0 < stepResponse (timeouts := timeouts) bounds keyLaw scale (operationalState setup timeouts
      leaks (some control))
      (operationalState setup timeouts leaks (some next)) := by
  set before := LateKey.ofView setup timeouts leaks actor (control.execution.logs actor)
    (control.execution.observe (application setup timeouts leaks) actor)
  set after := LateKey.ofView setup timeouts leaks actor
    ((control.execution.respond (application setup timeouts leaks) actor response).logs actor)
    ((control.execution.respond (application setup timeouts leaks) actor response).observe
      (application setup timeouts leaks) actor)
  have form : stepResponse (timeouts := timeouts) bounds keyLaw scale (operationalState setup
    timeouts leaks (some control))
      (operationalState setup timeouts leaks (some next)) =
      slotCombination scale (mainFactor (timeouts := timeouts) bounds (keyLaw (some before)) before
        after)
        (silenceFactor (timeouts := timeouts) after) (slotTierFactor (timeouts := timeouts) bounds
          before after) := by
    unfold stepResponse operationalState
    dsimp only
    rw [acting]
    dsimp only
    rw [nextEq]
    rfl
  rw [form]
  obtain ⟨mainNonneg, _⟩ := mainFactor_mem (timeouts := timeouts) bounds (keyLaw (some before))
    before after
  obtain ⟨silenceNonneg, _⟩ := silenceFactor_mem (timeouts := timeouts) after
  obtain ⟨slotNonneg, _⟩ := slotTierFactor_mem (timeouts := timeouts) bounds before after
  have cube : scale ^ 3 < 1 := pow_lt_one₀ positive.le lt_one (by norm_num)
  have square : scale ^ 2 < 1 := pow_lt_one₀ positive.le lt_one (by norm_num)
  have squarePos : 0 < scale ^ 2 := pow_pos positive 2
  unfold slotCombination
  by_cases sent : after.lastEmitted = none
  · have silenceOne : silenceFactor (timeouts := timeouts) after = 1 := by
      unfold silenceFactor
      simp [sent]
    rw [silenceOne]
    have inner : 0 < scale * 1 + (1 - scale) * mainFactor (timeouts := timeouts) bounds (keyLaw
      (some before)) before
        after := by nlinarith
    have outer : 0 < scale ^ 2 * slotTierFactor (timeouts := timeouts) bounds before after + (1 -
      scale ^ 2) *
        (scale * 1 + (1 - scale) * mainFactor (timeouts := timeouts) bounds (keyLaw (some before))
          before after) := by
      nlinarith
    exact mul_pos (by linarith) outer
  · have slotPos := slotTierFactor_pos_of_transmits (timeouts := timeouts) bounds before after sent
    have rest : 0 ≤ (1 - scale ^ 2) * (scale * silenceFactor (timeouts := timeouts) after + (1 -
      scale) *
        mainFactor (timeouts := timeouts) bounds (keyLaw (some before)) before after) := by
      apply mul_nonneg (by linarith)
      nlinarith
    exact mul_pos (by linarith) (by nlinarith [mul_pos squarePos slotPos])

variable [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)]

/-- **The certificate's operational mass is positive at every response** whose
step is irregular, so irregular responses are bounded by their response mass
over the operational mass. -/
theorem certificate_mass_pos (wellFormed : setup.WellFormed)
    (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (scale : ℕ → ℝ) (scale_pos : ∀ n, 0 < scale n) (scale_le_one : ∀ n, scale n ≤ 1)
    (small : ∀ n, scale n ≤ 1 / 4) (floor : ℕ → ℝ) (floor_pos : ∀ n, 0 < floor n)
    [Finite (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History]
    (floored : ∀ n, floor n ≤ contentFloor setup timeouts leaks bounds horizon scheduler (sequence
      n))
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (who : Player)
    (error_tendsto : Tendsto (fun n => slotError (scale n) (floor n)
      (trembleSlots setup bounds).card) atTop (nhds 0)) :
    ∀ n {before after : (application setup timeouts leaks).ProtocolState}
      (_ : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace before) joint
        legal
      (_ : after ∈ ((onePacketProtocol setup timeouts leaks bounds horizon scheduler).step before
        ⟨joint, legal⟩).support) (control next : (application setup timeouts leaks).Control),
      before = some control → after = some next →
      ¬ RegularStep setup timeouts leaks bounds horizon scheduler (sequence n) who before joint
        after →
      0 < responseMass setup timeouts leaks bounds horizon scheduler
        (certificateProfile setup timeouts leaks bounds horizon scheduler sequence scale scale_pos
          scale_le_one weights n) control joint →
      0 < (certificateOperationalSteps (timeouts := timeouts) wellFormed sequence scale scale_pos
        scale_le_one small
        floor floor_pos floored covers capacity weights who error_tendsto).mass n
          (operationalState setup timeouts leaks before) (operationalState setup timeouts leaks
            after) := by
  intro n before after prior joint legal realized control next initialized reached irregular _
  cases acting : control.actor with
  | none =>
      exfalso
      subst initialized reached
      exact irregular fun actor acted => by
        rw [acting] at acted
        cases acted
  | some actor =>
      obtain ⟨response, _, _, nextEq, _⟩ :=
        onePacket_response_step (timeouts := timeouts) prior joint legal realized control next
          initialized reached acting
      subst initialized reached
      change roundOrResponseMass (timeouts := timeouts) (scheduler := scheduler) _ (operationalState
        setup timeouts leaks
        (some control)) (operationalState setup timeouts leaks (some next)) > 0
      unfold roundOrResponseMass
      change 0 < if control.actor = none then _ else _
      rw [acting]
      simp only [reduceCtorEq, ↓reduceIte]
      exact stepResponse_pos_of_respond (timeouts := timeouts) _ (scale_pos n)
        (lt_of_le_of_lt (small n) (by norm_num)) control next acting response nextEq

end Vegas
