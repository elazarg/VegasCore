module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.ComponentSteps
public import Vegas.Game.OnePacket.Choice.SlotTrembles

@[expose] public section

/-! # The mass of a response

A step at which a player responds has the mass the responder's policy, at its
recall and view, gives the response (`Vegas.responseMass`,
`Vegas.stepProb_eq_responseMass`); it reads the responder's state and the joint
action only. Under a slot-trembled component, a response outside its main,
alternative and slot tiers has at most the mass of the uniform tier
(`Vegas.responseMass_le_of_slotTrembled`).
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

variable (setup timeouts leaks bounds horizon scheduler) in
/-- **The response mass** of a joint action at a control state: the mass the
acting player's policy, at its recall and view, gives its response; one when
nobody acts. -/
def responseMass (profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    (control : (application setup timeouts leaks).Control)
    (joint : Player → Option (application setup timeouts leaks).Action) : ℝ :=
  match control.actor with
  | some actor => (((profile actor (some (control.execution.logs actor,
      control.execution.observe (application setup timeouts leaks) actor))).map Subtype.val)
        (joint actor)).toReal
  | none => 1

theorem responseMass_nonneg (profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    (control : (application setup timeouts leaks).Control)
    (joint : Player → Option (application setup timeouts leaks).Action) :
    0 ≤ responseMass setup timeouts leaks bounds horizon scheduler profile control joint := by
  unfold responseMass
  split
  · exact ENNReal.toReal_nonneg
  · exact zero_le_one

/-- **A response step has its response mass.** -/
theorem stepProb_eq_responseMass (profile : ∀ player,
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
      responseMass setup timeouts leaks bounds horizon scheduler profile control joint := by
  rw [response_stepProb (timeouts := timeouts) profile prior joint legal realized control
    initialized acting]
  unfold responseMass
  rw [acting]
  have general : ∀ info (_ : info = some (control.execution.logs actor,
      control.execution.observe (application setup timeouts leaks) actor))
      (choice : (onePacketInformation setup timeouts leaks bounds horizon scheduler).Choice actor
        info),
      choice.1 = joint actor →
      (profile actor info choice).toReal =
        (((profile actor (some (control.execution.logs actor,
          control.execution.observe (application setup timeouts leaks) actor))).map Subtype.val)
            (joint actor)).toReal := by
    rintro info rfl choice value
    rw [← value, pmf_map_apply_of_injective _ Subtype.val_injective]
  apply general
  · rw [onePacket_infoOf]
    subst initialized
    simp only [ReactiveApplication.observe, acting, ↓reduceIte]
  · rfl

/-- **A response outside every prescribed tier is in the full-menu tremble.**
If the acting player's policy at its recall and view is a slot-trembled
component whose main, alternative and slot-tier laws give the response no
mass, its response mass is at most the mass of the uniform tier. -/
theorem responseMass_le_of_slotTrembled
    (profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    (control : (application setup timeouts leaks).Control) {actor : Player}
    (acting : control.actor = some actor)
    (joint : Player → Option (application setup timeouts leaks).Action) {scale : ℝ}
    (nonnegative : 0 ≤ scale) (le_one : scale ≤ 1)
    (main alternative slot : PMF ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).Choice actor (some (control.execution.logs actor,
        control.execution.observe (application setup timeouts leaks) actor))))
    (component : profile actor (some (control.execution.logs actor,
        control.execution.observe (application setup timeouts leaks) actor)) =
      slotTrembledChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
        scale
        nonnegative le_one actor _ main alternative slot)
    (outside : ∀ choice : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).Choice actor (some (control.execution.logs actor,
          control.execution.observe (application setup timeouts leaks) actor)),
      choice.1 = joint actor → main choice = 0 ∧ alternative choice = 0 ∧ slot choice = 0) :
    responseMass setup timeouts leaks bounds horizon scheduler profile control joint ≤
      scale ^ uniformTierPower horizon := by
  unfold responseMass
  rw [acting]
  simp only
  by_cases found : ∃ choice : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).Choice actor (some (control.execution.logs actor,
        control.execution.observe (application setup timeouts leaks) actor)), choice.1 = joint actor
  · obtain ⟨choice, value⟩ := found
    rw [← value, pmf_map_apply_of_injective _ Subtype.val_injective, component]
    obtain ⟨mainZero, alternativeZero, slotZero⟩ := outside choice value
    exact slotTrembledChoice_le_of_unprescribed setup timeouts leaks bounds
      (initialDistribution setup)
      horizon
      scheduler nonnegative le_one actor _ main alternative slot choice mainZero alternativeZero
      slotZero
  · have zero : ((profile actor (some (control.execution.logs actor,
        control.execution.observe (application setup timeouts leaks) actor))).map Subtype.val)
          (joint actor) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun choice => ?_
      split_ifs with same
      · exact (found ⟨choice, same.symm⟩).elim
      · rfl
    rw [zero, ENNReal.toReal_zero]
    exact pow_nonneg nonnegative _

end Vegas
