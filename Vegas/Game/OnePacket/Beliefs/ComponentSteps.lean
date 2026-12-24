module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.EnvironmentSteps
public import Vegas.Game.OnePacket.Choice.SlotTrembles

@[expose] public section

/-! # Responses under slot-trembled components

The mass of a response step of the one-packet game is the responder's choice
mass (`Vegas.response_stepProb`). Under a slot-trembled component, a choice's
mass is the full-menu uniform tremble, at most the cube of the scale, plus a
combination of the main, alternative and slot-tier masses. When those three
masses at the realized choice are its content factor times factors `main`,
`alternative` and `slot`, the choice mass is the content factor times
`(1 - s³)(s² slot + (1 - s²)(s alternative + (1 - s) main))` up to at most `s³`
(`Vegas.slotTrembledChoice_near`).

**Component steps from slot-trembled components.** Suppose that at every
regular response of another player the responder plays a slot-trembled
component; that at the realized choice its main, alternative and slot-tier
laws give the content factor times factors whose combination is a function of
the operational states before and after the response; and that the cube of the
scale is at most the error times the content factor times that combination.
Then the operational steps of the factorization hold
(`Vegas.OperationalSteps.ofSlotComponents`). The choice-level factorization of
the three laws is where menu adequacy and the injectivity of the honest
realization enter: the slot tier draws the value by the as-if-honest law and
the slot uniformly and independently (`Vegas.slotPairs_apply`), and the main
and alternative laws send the as-if-honest response at the canonical slot. The
floor holds along a tremble sequence once the content factor is bounded below
by the intended step floor and the scale is negligible against it.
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
  [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **The mass of a response step.** It is the responder's mass, at its
information, of the choice it made. -/
theorem response_stepProb
    (profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    {before after : (application setup timeouts leaks).ProtocolState}
    (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace before)
    (joint : Player → Option (application setup timeouts leaks).Action)
    (legal : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Legal before joint)
    (realized : after ∈ ((onePacketProtocol setup timeouts leaks bounds horizon scheduler).step
      before
      ⟨joint, legal⟩).support) (control : (application setup timeouts leaks).Control)
    (initialized : before = some control) {actor : Player} (acting : control.actor = some actor) :
    InformationModel.stepProb (onePacketInformation setup timeouts leaks bounds horizon scheduler)
        profile prior ⟨joint, legal⟩ after =
      (profile actor _ (InformationModel.choicesOfLegal
        (onePacketInformation setup timeouts leaks bounds horizon scheduler) prior ⟨joint, legal⟩
          actor)).toReal := by
  subst initialized
  have active : (application setup timeouts leaks).actor (some control) = some actor := acting
  rw [stepProb_of_actor (timeouts := timeouts) profile prior joint legal active]
  change _ ∈ ((application setup timeouts leaks).transition
    (initialDistribution setup) horizon scheduler
    (some control) joint).support at realized
  rw [transition_respond (timeouts := timeouts) control acting joint] at realized ⊢
  rw [(PMF.mem_support_pure_iff _ _).mp realized, PMF.pure_apply_self, ENNReal.toReal_one,
    mul_one]

/-- The combination of main, alternative and slot-tier factors that a
slot-trembled component gives a choice outside its full-menu tremble. -/
def slotCombination (scale main alternative slot : ℝ) : ℝ :=
  scale ^ 2 * slot + (1 - scale ^ 2) * (scale * alternative + (1 - scale) * main)

omit [DecidableEq Player] [Fintype Player] in
theorem slotCombination_nonneg {scale main alternative slot : ℝ} (nonnegative : 0 ≤ scale)
    (le_one : scale ≤ 1) (mainNonneg : 0 ≤ main) (alternativeNonneg : 0 ≤ alternative)
    (slotNonneg : 0 ≤ slot) : 0 ≤ slotCombination scale main alternative slot := by
  unfold slotCombination
  have square : scale ^ 2 ≤ 1 := pow_le_one₀ nonnegative le_one
  have : 0 ≤ 1 - scale := by linarith
  positivity

section Choice

variable (setup timeouts leaks bounds) (initial : PMF (application setup timeouts leaks).State)
  (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler) {scale : ℝ}
  (nonnegative : 0 ≤ scale) (le_one : scale ≤ 1) (who : Player)
  (info : (application setup timeouts leaks).Info)
  (main alternative slot :
    PMF ((onePacketModel setup timeouts leaks bounds initial horizon scheduler).Choice who info))
  (choice : (onePacketModel setup timeouts leaks bounds initial horizon scheduler).Choice who info)
  {content mainFactor alternativeFactor slotFactor : ℝ}
  (mainMass : (main choice).toReal = content * mainFactor)
  (alternativeMass : (alternative choice).toReal = content * alternativeFactor)
  (slotMass : (slot choice).toReal = content * slotFactor)

include mainMass alternativeMass slotMass

/-- **A slot-trembled choice by its content.** If the main, alternative and
slot-tier laws give a choice its content factor times given factors, the
component gives it the uniform tier's mass and, off that tier, the content
factor times their slot combination. -/
theorem slotTrembledChoice_eq_content :
    (slotTrembledChoice setup timeouts leaks bounds initial horizon scheduler scale nonnegative
      le_one
        who info main alternative slot choice).toReal =
      scale ^ uniformTierPower horizon * ((bounds.onePacketMenu timeouts leaks).uniformPolicy
          initial horizon scheduler who info choice).toReal +
        (1 - scale ^ uniformTierPower horizon) *
          (content * slotCombination scale mainFactor alternativeFactor slotFactor) := by
  rw [slotTrembledChoice_apply_toReal, mainMass, alternativeMass, slotMass]
  unfold slotCombination
  ring

include nonnegative le_one in
/-- The content factor times the slot combination is a mass: at most one. -/
theorem content_mul_slotCombination_le_one :
    content * slotCombination scale mainFactor alternativeFactor slotFactor ≤ 1 := by
  have unit : ∀ law : PMF ((onePacketModel setup timeouts leaks bounds initial horizon
      scheduler).Choice who info), (law choice).toReal ≤ 1 := fun law =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one law choice)
  have combined : content * slotCombination scale mainFactor alternativeFactor slotFactor =
      scale ^ 2 * (slot choice).toReal + (1 - scale ^ 2) *
        (scale * (alternative choice).toReal + (1 - scale) * (main choice).toReal) := by
    rw [mainMass, alternativeMass, slotMass]
    unfold slotCombination
    ring
  have square : 0 ≤ 1 - scale ^ 2 := by linarith [pow_le_one₀ (n := 2) nonnegative le_one]
  have complement : 0 ≤ 1 - scale := by linarith
  have inner : scale * (alternative choice).toReal + (1 - scale) * (main choice).toReal ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (unit alternative) nonnegative,
      mul_le_mul_of_nonneg_left (unit main) complement]
  rw [combined]
  nlinarith [mul_le_mul_of_nonneg_left (unit slot) (sq_nonneg scale),
    mul_le_mul_of_nonneg_left inner square]

/-- **A slot-trembled choice near its content.** The component's mass of the
choice is the content factor times the slot combination, up to at most the cube
of the scale. -/
theorem slotTrembledChoice_near
    (combinationNonneg :
      0 ≤ content * slotCombination scale mainFactor alternativeFactor slotFactor) :
    |(slotTrembledChoice setup timeouts leaks bounds initial horizon scheduler scale nonnegative
      le_one
        who info main alternative slot choice).toReal -
      content * slotCombination scale mainFactor alternativeFactor slotFactor| ≤ scale ^ 3 := by
  have rest := content_mul_slotCombination_le_one setup timeouts leaks bounds initial horizon
    scheduler nonnegative le_one who info main alternative slot choice mainMass alternativeMass
    slotMass
  rw [slotTrembledChoice_eq_content setup timeouts leaks bounds initial horizon scheduler
    nonnegative le_one who info main alternative slot choice mainMass alternativeMass slotMass]
  refine le_trans ?_ (uniformTier_le_cube horizon nonnegative le_one)
  set uniform := ((bounds.onePacketMenu timeouts leaks).uniformPolicy initial horizon
    scheduler who info choice).toReal
  set combination := content * slotCombination scale mainFactor alternativeFactor slotFactor
  have uniformNonneg : 0 ≤ uniform := ENNReal.toReal_nonneg
  have uniformLe : uniform ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have difference : scale ^ uniformTierPower horizon * uniform +
      (1 - scale ^ uniformTierPower horizon) * combination - combination =
      scale ^ uniformTierPower horizon * (uniform - combination) := by ring
  rw [difference, abs_mul, abs_of_nonneg (pow_nonneg nonnegative _)]
  exact mul_le_of_le_one_right (pow_nonneg nonnegative _)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

end Choice

/-- **Operational steps from slot-trembled components.** Suppose that at every
regular response of another player, the responder's policy at its information
is a slot-trembled component whose main, alternative and slot-tier laws give
the realized choice its content factor times nonnegative factors; that their
slot combination is the response mass of the operational states before and
after; and that the cube of the scale is at most the error times the content
factor times that mass. Then the operational steps hold. -/
def OperationalSteps.ofSlotComponents
    {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
    {profiles : ℕ → ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player}
    {who : Player}
    (response : ℕ → Option (OperationalState setup timeouts leaks) →
      Option (OperationalState setup timeouts leaks) → ℝ)
    (error : ℕ → ℝ) (response_nonneg : ∀ n before after, 0 ≤ response n before after)
    (error_nonneg : ∀ n, 0 ≤ error n) (error_tendsto : Filter.Tendsto error Filter.atTop (nhds 0))
    (slotLaw : ∀ n {before after}
      (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace before)
        joint legal
      (_ : after ∈ ((onePacketProtocol setup timeouts leaks bounds horizon scheduler).step before
        ⟨joint, legal⟩).support) (control next : (application setup timeouts leaks).Control)
      (actor : Player), before = some control → after = some next →
      control.actor = some actor → actor ≠ who →
      forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
        (initialDistribution setup)
        horizon
        scheduler actor ((application setup timeouts leaks).observe actor (some control)) →
      ForcedState setup timeouts leaks who (some control) →
      0 < contentFactor setup timeouts leaks (sequence n) actor control.execution next.execution
        ((joint actor).getD ⟨none⟩) →
      ∃ (scale : ℝ) (nonnegative : 0 ≤ scale) (le_one : scale ≤ 1)
        (main alternative slot : PMF ((onePacketInformation setup timeouts leaks bounds horizon
          scheduler).Choice actor
            ((onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf actor
              prior)))
        (mainFactor alternativeFactor slotFactor : ℝ),
        profiles n actor ((onePacketInformation setup timeouts leaks bounds horizon
          scheduler).infoOf
            actor prior) =
          slotTrembledChoice setup timeouts leaks bounds (initialDistribution setup) horizon
            scheduler scale
            nonnegative le_one actor _ main alternative slot ∧
        (main (InformationModel.choicesOfLegal _ prior ⟨joint, legal⟩ actor)).toReal =
          contentFactor setup timeouts leaks (sequence n) actor control.execution next.execution
            ((joint actor).getD ⟨none⟩) * mainFactor ∧
        (alternative (InformationModel.choicesOfLegal _ prior ⟨joint, legal⟩ actor)).toReal =
          contentFactor setup timeouts leaks (sequence n) actor control.execution next.execution
            ((joint actor).getD ⟨none⟩) * alternativeFactor ∧
        (slot (InformationModel.choicesOfLegal _ prior ⟨joint, legal⟩ actor)).toReal =
          contentFactor setup timeouts leaks (sequence n) actor control.execution next.execution
            ((joint actor).getD ⟨none⟩) * slotFactor ∧
        slotCombination scale mainFactor alternativeFactor slotFactor =
          response n (operationalState setup timeouts leaks before) (operationalState setup timeouts
            leaks after) ∧
        scale ^ 3 ≤ error n * (contentFactor setup timeouts leaks (sequence n) actor
          control.execution
            next.execution ((joint actor).getD ⟨none⟩) *
          response n (operationalState setup timeouts leaks before) (operationalState setup timeouts
            leaks after))) :
    OperationalSteps setup timeouts leaks bounds horizon scheduler sequence profiles who :=
  OperationalSteps.ofComponents (timeouts := timeouts) response error response_nonneg error_nonneg
    error_tendsto
    fun n before after prior joint legal realized control next actor initialized reached acting
      other forced observerForced positive => by
    obtain ⟨scale, nonnegative, le_one, main, alternative, slot, mainFactor, alternativeFactor,
      slotFactor, policyEq, mainMass, alternativeMass, slotMass, combination, floor⟩ :=
      slotLaw n prior joint legal realized control next actor initialized reached acting other
        forced observerForced positive
    rw [response_stepProb (timeouts := timeouts) (profiles n) prior joint legal realized control
      initialized acting,
      ← combination]
    have near := slotTrembledChoice_near setup timeouts leaks bounds
      (initialDistribution setup) horizon
      scheduler
      nonnegative le_one actor _ main alternative slot
      (InformationModel.choicesOfLegal _ prior ⟨joint, legal⟩ actor) mainMass alternativeMass
      slotMass (combination ▸ mul_nonneg (contentFactor_nonneg (timeouts := timeouts) _ _ _ _ _)
        (response_nonneg _ _ _))
    rw [← policyEq] at near
    rw [combination] at near ⊢
    exact near.trans floor

end Vegas
