module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.BeliefWiring
public import Vegas.Game.OnePacket.Beliefs.DebtFreeRegular
public import Vegas.Game.OnePacket.Beliefs.FirstIrregular
public import Vegas.Game.OnePacket.Beliefs.OwnIntended
public import GameTheory.Analysis.Protocol.CounterfactualReach

@[expose] public section

/-! # Irregular histories are negligible at a site

Fix an observer and a decision site at its own turn at which it owes no
failure. The histories of the site share the observer's own play, so they
compare by the mass of everybody else's steps, their counterfactual reach.

*Upper bound.* Before the first irregular response of another player the play
is regular, so the state decodes to a point of the intended game
(`Vegas.intended_of_regular`) and every player is forced there. The irregular
response then has only the mass of the uniform tier, and all other steps have
mass at most one. So an irregular history has counterfactual reach at most the
mass of the uniform tier (`Vegas.counterfactualReach_le_of_irregular`).

*Lower bound.* Along a fixed history regular at every stage, every step of
everybody else has mass at least a constant times the cube of the scale: a
scheduler round has a fixed positive mass, and a regular response keeps the
mass of its slot tier. So the counterfactual reach is at least a constant times
the scale to three times the length
(`Vegas.exists_le_counterfactualReach_of_regular`).

A history has at most `2 * horizon + 1` steps, and the power of the scale on
the uniform tier is one more than three times that number. Hence irregular
histories have vanishing reach relative to one regular history of the site.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction
  EventGraphRuntime Filter

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "onePacketI" =>
  onePacketInformation setup timeouts leaks bounds horizon scheduler

section Steps

variable
  (profile : ∀ player,
    (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
  {before after : (application setup timeouts leaks).ProtocolState}
  (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace before)
  (joint : Player → Option (application setup timeouts leaks).Action)
  (legal : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Legal before joint)

private theorem pmf_toReal_le_one {α : Type*} (law : PMF α) (a : α) : (law a).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one law a)

/-- Everybody else's part of one step has mass at most one. -/
theorem counterfactualStepProb_le_one (who : Player) :
    (onePacketI).counterfactualStepProb profile who prior ⟨joint, legal⟩ after ≤ 1 := by
  unfold InformationModel.counterfactualStepProb InformationModel.opponentsStepProb
  exact (mul_le_of_le_one_left ENNReal.toReal_nonneg
    (Finset.prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg)
      fun _ _ => pmf_toReal_le_one _ _)).trans (pmf_toReal_le_one _ _)

theorem counterfactualStepProb_nonneg (who : Player) :
    0 ≤ (onePacketI).counterfactualStepProb profile who prior ⟨joint, legal⟩ after := by
  unfold InformationModel.counterfactualStepProb InformationModel.opponentsStepProb
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- Everybody else's part of a history has mass at most one. -/
theorem counterfactualReach_le_one (who : Player) :
    ∀ {state} (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      state), (onePacketI).counterfactualReachProbability profile who trace ≤ 1
  | _, .start => le_rfl
  | _, .extend prior joint legal _ =>
      (mul_le_of_le_one_left (counterfactualStepProb_nonneg profile prior joint legal who)
        (counterfactualReach_le_one who prior)).trans
        (counterfactualStepProb_le_one profile prior joint legal who)

/-- At a step at which the observer does not act, everybody else's part is the
whole step. -/
theorem counterfactualStepProb_eq_stepProb {who : Player}
    (idle : (application setup timeouts leaks).actor before ≠ some who) :
    (onePacketI).counterfactualStepProb profile who prior ⟨joint, legal⟩ after =
      (onePacketI).stepProb profile prior ⟨joint, legal⟩ after := by
  have split := InformationModel.stepProb_eq_player_mul_counterfactual (onePacketI) profile who
    prior ⟨joint, legal⟩ after
  have one : (onePacketI).playerStepProb profile who prior ⟨joint, legal⟩ = 1 :=
    idle_choice_mass who (profile who) prior idle _
  rw [one, one_mul] at split
  exact split.symm

/-- The observer's own response is no part of anybody else's play. -/
theorem counterfactualStepProb_eq_one_of_own {who : Player}
    {control : (application setup timeouts leaks).Control} (initialized : before = some control)
    (acting : control.actor = some who)
    (realized : after ∈ ((onePacketProtocol setup timeouts leaks bounds horizon scheduler).step
      before ⟨joint, legal⟩).support) :
    (onePacketI).counterfactualStepProb profile who prior ⟨joint, legal⟩ after = 1 := by
  subst initialized
  have opponents : (onePacketI).opponentsStepProb profile who prior ⟨joint, legal⟩ = 1 := by
    refine (InformationModel.opponentsStepProb_eq_prod_univ (onePacketI) profile who prior
      ⟨joint, legal⟩).trans (Finset.prod_eq_one fun other member =>
        idle_choice_mass other (profile other) prior ?_ _)
    change control.actor ≠ some other
    rw [acting]
    exact fun same => Finset.ne_of_mem_erase member (Option.some.inj same).symm
  unfold InformationModel.counterfactualStepProb
  rw [opponents, one_mul]
  change after ∈ ((application setup timeouts leaks).transition
    (initialDistribution setup) horizon scheduler (some control) joint).support at realized
  change ((application setup timeouts leaks).transition
    (initialDistribution setup) horizon scheduler (some control) joint after).toReal = 1
  rw [transition_respond (timeouts := timeouts) control acting joint] at realized ⊢
  rw [(PMF.mem_support_pure_iff _ _).mp realized, PMF.pure_apply_self, ENNReal.toReal_one]

end Steps

variable [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)]
  (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
  (scale : ℕ → ℝ) (scale_pos : ∀ n, 0 < scale n) (scale_le_one : ∀ n, scale n ≤ 1)
  {slots : Nat}
  (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
    horizon scheduler slots p))

/-- **Irregular histories are rare for everybody else.** Along a history whose
final state shows no excluded player other than `who` and along which `who`'s
own completions are intended, an irregular response of another player leaves
everybody else at most the mass of the uniform tier. -/
theorem counterfactualReach_le_of_irregular (wellFormed : setup.WellFormed)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (who : Player) (n : ℕ) :
    ∀ {state} (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      state),
      (∀ control, state = some control → PublicRecord setup timeouts who control) →
      OwnCompletionsIntended (timeouts := timeouts) (bounds := bounds) (horizon := horizon)
        (scheduler := scheduler) who trace →
      ¬ RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who trace →
      (onePacketI).counterfactualReachProbability
          (certificateProfile setup timeouts leaks bounds horizon scheduler sequence scale scale_pos
            scale_le_one weights n) who trace ≤ scale n ^ uniformTierPower horizon
  | _, .start, _, _, irregular => (irregular trivial).elim
  | _, .extend (source := before) (target := after) prior joint legal realized, record, own,
      irregular => by
      set profile := certificateProfile setup timeouts leaks bounds horizon scheduler sequence scale
        scale_pos scale_le_one weights n
      have recordPrior : ∀ control, before = some control →
          PublicRecord setup timeouts who control := by
        rintro control rfl
        obtain ⟨next, rfl, _⟩ := (application setup timeouts leaks).transition_recall_prefix
          (initialDistribution setup) horizon scheduler control after joint realized
        exact publicRecord_of_transition (timeouts := timeouts) (horizon := horizon) joint realized
          (record next rfl)
      change (onePacketI).counterfactualReachProbability profile who prior *
        (onePacketI).counterfactualStepProb profile who prior ⟨joint, legal⟩ after ≤ _
      have priorNonneg := (onePacketI).counterfactualReachProbability_nonneg profile who prior
      have stepNonneg :=
        counterfactualStepProb_nonneg profile prior joint legal (after := after) who
      by_cases regular : RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
          prior
      · refine (mul_le_of_le_one_left stepNonneg
          (counterfactualReach_le_one profile who prior)).trans ?_
        have irregularStep : ¬ RegularStep setup timeouts leaks bounds horizon scheduler
            (sequence n) who before joint after := fun step => irregular ⟨regular, step⟩
        cases before with
        | none => exact (irregularStep trivial).elim
        | some control =>
            obtain ⟨next, rfl, _⟩ := (application setup timeouts leaks).transition_recall_prefix
              (initialDistribution setup) horizon scheduler control after joint realized
            obtain ⟨actor, acting, other⟩ : ∃ actor, control.actor = some actor ∧ actor ≠ who := by
              by_contra none_
              exact irregularStep fun actor acting other => (none_ ⟨actor, acting, other⟩).elim
            obtain ⟨point, decoded, intended⟩ := intended_of_regular (timeouts := timeouts)
              wellFormed (sequence n) who prior control rfl (recordPrior control rfl) regular own.1
            have forced : ∀ player, ForcedState setup timeouts leaks player (some control) :=
              fun player => (forcedState_iff_decodedPoint (timeouts := timeouts) control).mpr
                ⟨point, decoded, forcedPoint_of_intended player intended⟩
            have forcedActor := forcedAgent_of_history (timeouts := timeouts)
              ⟨some control, prior⟩ (forced actor)
            rw [onePacket_infoOf] at forcedActor
            rw [counterfactualStepProb_eq_stepProb profile prior joint legal (by
                change control.actor ≠ some who
                rw [acting]
                exact fun same => other (Option.some.inj same)),
              stepProb_eq_responseMass (timeouts := timeouts) profile prior joint legal realized
                control rfl acting]
            exact certificate_responseMass_le_uniform (timeouts := timeouts) sequence scale
              scale_pos scale_le_one weights covers capacity who n prior joint legal realized
              control next actor rfl rfl acting other (forced who) forcedActor irregularStep
      · exact (mul_le_of_le_one_right priorNonneg
          (counterfactualStepProb_le_one profile prior joint legal who)).trans
          (counterfactualReach_le_of_irregular wellFormed covers capacity who n prior recordPrior
            own.1 regular)

/-- **A regular history keeps its share.** Along a history regular for `who` at
every stage, everybody else's play has mass at least a positive constant times
the scale to three times the length. -/
theorem exists_le_counterfactualReach_of_regular (wellFormed : setup.WellFormed)
    (small : ∀ n, scale n ≤ 1 / 4) (floor : ℕ → ℝ) (floor_pos : ∀ n, 0 < floor n)
    [Finite (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History]
    (floored : ∀ n, floor n ≤ contentFloor setup timeouts leaks bounds horizon scheduler (sequence
      n))
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (error : ℝ) (bounded : ∀ n, slotError (scale n) (floor n) (trembleSlots setup bounds).card ≤
      error)
    (who : Player) :
    ∀ {state} (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      state),
      (∀ n, RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who trace) →
      ∃ share : ℝ, 0 < share ∧ ∀ n, share * scale n ^ (3 * trace.length) ≤
        (onePacketI).counterfactualReachProbability
          (certificateProfile setup timeouts leaks bounds horizon scheduler sequence scale scale_pos
            scale_le_one weights n) who trace
  | _, .start, _ => ⟨1, one_pos, fun _ => by
      simp [ExecutionProtocol.Trace.length]⟩
  | _, .extend (source := before) (target := after) prior joint legal realized, regular => by
      obtain ⟨share, sharePos, priorShare⟩ := exists_le_counterfactualReach_of_regular wellFormed
        small floor floor_pos floored covers capacity error bounded who prior
        fun n => (regular n).1
      set profile := fun n => certificateProfile setup timeouts leaks bounds horizon scheduler
        sequence scale scale_pos scale_le_one weights n
      suffices step : ∃ part : ℝ, 0 < part ∧ ∀ n, part * scale n ^ 3 ≤
          (onePacketI).counterfactualStepProb (profile n) who prior ⟨joint, legal⟩ after by
        obtain ⟨part, partPos, stepShare⟩ := step
        refine ⟨share * part, mul_pos sharePos partPos, fun n => ?_⟩
        calc share * part * scale n ^ (3 * (prior.length + 1))
            = share * scale n ^ (3 * prior.length) * (part * scale n ^ 3) := by ring
          _ ≤ _ := mul_le_mul (priorShare n) (stepShare n)
              (mul_nonneg partPos.le (pow_nonneg (scale_pos n).le _))
              ((onePacketI).counterfactualReachProbability_nonneg (profile n) who prior)
      have cubeLe : ∀ n, scale n ^ 3 ≤ 1 := fun n => pow_le_one₀ (scale_pos n).le (scale_le_one n)
      by_cases idle : (application setup timeouts leaks).actor before = none
      · refine ⟨_, ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp realized)
          (PMF.apply_ne_top _ _), fun n => ?_⟩
        rw [counterfactualStepProb_eq_stepProb (profile n) prior joint legal (by
            rw [idle]; exact (Option.some_ne_none _).symm),
          stepProb_of_idle (timeouts := timeouts) (profile n) prior joint legal idle]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (cubeLe n)
      · cases before with
        | none => exact (idle rfl).elim
        | some control =>
            obtain ⟨actor, acting⟩ := Option.ne_none_iff_exists'.mp idle
            change control.actor = some actor at acting
            by_cases owner : actor = who
            · subst owner
              refine ⟨1, one_pos, fun n => ?_⟩
              rw [counterfactualStepProb_eq_one_of_own (profile n) prior joint legal rfl acting
                realized, one_mul]
              exact cubeLe n
            · obtain ⟨next, rfl, _⟩ := (application setup timeouts leaks).transition_recall_prefix
                (initialDistribution setup) horizon scheduler control after joint realized
              have widened : 0 < max error 1 := lt_max_of_lt_right one_pos
              refine ⟨1 / (2 * max error 1), by positivity, fun n => ?_⟩
              obtain ⟨⟨forcedActor, forcedWho⟩, positive⟩ := (regular n).2 actor acting owner
              obtain ⟨main, alternative, slot, mainFactor', alternativeFactor, slotFactor, policyEq,
                mainMass, alternativeMass, slotMass, combination, kept⟩ :=
                certificate_slotDistribution_forced (timeouts := timeouts) wellFormed sequence scale
                  scale_pos scale_le_one small floor floor_pos floored covers capacity weights who n
                  prior joint legal realized control next actor rfl rfl acting owner forcedActor
                  forcedWho positive
              rw [counterfactualStepProb_eq_stepProb (profile n) prior joint legal (by
                  change control.actor ≠ some who
                  rw [acting]
                  exact fun same => owner (Option.some.inj same)),
                response_stepProb (timeouts := timeouts) (profile n) prior joint legal realized
                  control rfl acting]
              have mass := slotTrembledChoice_eq_content setup timeouts leaks bounds
                (initialDistribution setup) horizon scheduler (scale_pos n).le (scale_le_one n)
                actor _ main alternative slot
                (InformationModel.choicesOfLegal _ prior ⟨joint, legal⟩ actor) mainMass
                alternativeMass slotMass
              rw [← policyEq, combination] at mass
              rw [mass]
              set content := contentFactor setup timeouts leaks (sequence n) actor control.execution
                next.execution ((joint actor).getD ⟨none⟩) *
                  stepResponse (timeouts := timeouts) bounds (keyWeights setup timeouts leaks bounds
                    horizon scheduler (weights n)) (scale n)
                    (operationalState setup timeouts leaks (some control))
                    (operationalState setup timeouts leaks (some next))
              have cubePos : 0 < scale n ^ 3 := pow_pos (scale_pos n) 3
              have errorNonneg := slotError_nonneg (scale_pos n).le (floor_pos n)
                (trembleSlots setup bounds).card
              have contentPos : 0 < content := by
                by_contra none_
                have := mul_nonpos_of_nonneg_of_nonpos errorNonneg (not_lt.mp none_)
                linarith
              have rare : scale n ^ uniformTierPower horizon ≤ 1 / 2 :=
                (uniformTier_le_cube horizon (scale_pos n).le (scale_le_one n)).trans
                  ((pow_le_pow_left₀ (scale_pos n).le (small n) 3).trans (by norm_num))
              have uniformNonneg : 0 ≤ scale n ^ uniformTierPower horizon *
                  ((bounds.onePacketMenu timeouts leaks).uniformPolicy (initialDistribution setup)
                    horizon scheduler actor _
                    (InformationModel.choicesOfLegal _ prior ⟨joint, legal⟩ actor)).toReal :=
                mul_nonneg (pow_nonneg (scale_pos n).le _) ENNReal.toReal_nonneg
              have wide : scale n ^ 3 ≤ max error 1 * content :=
                kept.trans (mul_le_mul_of_nonneg_right ((bounded n).trans (le_max_left _ _))
                  contentPos.le)
              calc 1 / (2 * max error 1) * scale n ^ 3
                  ≤ 1 / (2 * max error 1) * (max error 1 * content) :=
                    mul_le_mul_of_nonneg_left wide (by positivity)
                _ = 1 / 2 * content := by field_simp
                _ ≤ (1 - scale n ^ uniformTierPower horizon) * content :=
                    mul_le_mul_of_nonneg_right (by linarith) contentPos.le
                _ ≤ _ := le_add_of_nonneg_left uniformNonneg

local notation "onePacketN" =>
  onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon scheduler

/-- **A debt-free witness.** At a site whose agent is forced and owes no failure,
some history of the site decodes to a point at which nobody owes a failure. -/
theorem exists_debtFree_witness {who : Player} {site : (onePacketN).InformationSite who}
    (forced : ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt site))
    (notOwing : ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt
      site)) :
    ∃ (witness : (onePacketN).InformationHistory who site.1)
      (control : (application setup timeouts leaks).Control) (w : ProtocolState setup.program),
      witness.1.state = some control ∧
        decodedPoint setup control.execution.application.config = some w ∧
        ∀ player, ¬ ProtocolState.OwesFailure player setup.program w := by
  have isForced : forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
    (initialDistribution setup)
      horizon scheduler who site.1 :=
    forcedAgent_of_not_free setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler forced
  obtain ⟨history, info, forcedState⟩ := isForced
  obtain ⟨state, trace⟩ := history
  cases state with
  | none => exact forcedState.elim
  | some control =>
      obtain ⟨point, decoded, forcedPoint⟩ := (forcedState_iff_decodedPoint (timeouts := timeouts)
        control).mp forcedState
      refine ⟨⟨⟨some control, trace⟩, info⟩, control, point, rfl, decoded, fun player owes => ?_⟩
      by_cases same : player = who
      · subst same
        exact notOwing ⟨⟨⟨some control, trace⟩, info⟩, point, decoded, owes⟩
      · exact (forcedPoint.2 player same).2 owes

variable [Finite setup.intendedProtocol.History]

open Classical in
/-- **Irregular histories are negligible.** At a forced own-turn site at which
the player owes no failure, along profiles assembled from the certificate's
components at the tremble scale over the combined floor, some fixed regular
history has, up to a positive constant, the scale times the reach of every
irregular history. -/
theorem exists_irregularReachBound (wellFormed : setup.WellFormed)
    {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
    (sourceMixed : ∀ n, (sequence n).IsFullyMixed)
    {scale : ℕ → ℝ} (scale_pos : ∀ n, 0 < scale n) (scale_le_one : ∀ n, scale n ≤ 1) (depth : ℕ)
    (scaleEq : ∀ n, scale n = trembleScale
      (combinedFloor setup timeouts leaks bounds horizon scheduler (sequence n)) depth n)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    {targetSequence : ℕ → (onePacketN).BehavioralAssessment}
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      scale_pos scale_le_one weights targetSequence)
    {who : Player} {site : (onePacketN).InformationSite who}
    (notFree : ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt site))
    (notOwing : ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt site))
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (atSite : site.1 = some (past, view))
    {event : setup.informationGraph.EventId}
    (turn : view.application.publicView.ownTurn? who = some event) :
    ∃ share : ℝ, 0 < share ∧ ∀ n, IrregularReachBound setup timeouts leaks bounds horizon scheduler
      (sequence n) (targetSequence n).strategy site (scale n / share) := by
  have floorPos := fun n => combinedFloor_pos setup timeouts leaks bounds horizon scheduler
    (sequence n)
  have floorLe := fun n => combinedFloor_le_one setup timeouts leaks bounds horizon scheduler
    (sequence n)
  have errors : Tendsto (fun n => slotError (scale n)
      (combinedFloor setup timeouts leaks bounds horizon scheduler (sequence n))
      (trembleSlots setup bounds).card) atTop (nhds 0) := by
    simp only [scaleEq]
    exact tendsto_slotError _ floorPos floorLe depth _
  obtain ⟨error, bounded⟩ := errors.bddAbove_range
  obtain ⟨witness, control, point, state, decoded, free⟩ :=
    exists_debtFree_witness (timeouts := timeouts) notFree notOwing
  have regular : ∀ n, RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
      witness.1.trace := by
    intro n
    obtain ⟨current, currentState, viewEq⟩ :=
      state_of_decision (timeouts := timeouts) witness atSite
    obtain ⟨⟨reached, trace⟩, info⟩ := witness
    change reached = some control at state
    subst state
    cases Option.some.inj currentState
    exact regularTrace_of_debtFree (timeouts := timeouts) wellFormed (sourceMixed n) who trace
      (fun found foundDecoded => by
        rw [decoded, Option.some.injEq] at foundDecoded
        exact foundDecoded ▸ free) (viewEq ▸ turn)
  obtain ⟨share, sharePos, kept⟩ := exists_le_counterfactualReach_of_regular (timeouts := timeouts)
    sequence scale scale_pos scale_le_one weights wellFormed
    (fun n => (scaleEq n).trans_le (trembleScale_le_quarter (floorPos n).le (floorLe n))) _ floorPos
    (fun n => combinedFloor_le_contentFloor setup timeouts leaks bounds horizon scheduler
      (sequence n)) covers capacity error (fun n => bounded ⟨n, rfl⟩) who witness.1.trace regular
  refine ⟨share, sharePos, fun n => ⟨div_nonneg (scale_pos n).le sharePos.le, witness, regular n,
    fun history irregular => ?_⟩⟩
  rw [show (targetSequence n).strategy = certificateProfile setup timeouts leaks bounds horizon
    scheduler sequence scale scale_pos scale_le_one weights n from assembled n]
  set profile := certificateProfile setup timeouts leaks bounds horizon scheduler sequence scale
    scale_pos scale_le_one weights n
  have own := ownCompletionsIntended_of_siteNotOwes (timeouts := timeouts) wellFormed
    (siteDebtFree_of_not_owing setup timeouts leaks bounds horizon scheduler notOwing) history
  have forced := forcedAgent_of_not_free setup timeouts leaks bounds (initialDistribution setup)
    horizon scheduler notFree
  have rare := counterfactualReach_le_of_irregular (timeouts := timeouts) sequence scale scale_pos
    scale_le_one weights wellFormed covers capacity who n history.1.trace
    (fun control current => publicRecord_of_forced_information (timeouts := timeouts) atSite forced
      history current) own irregular
  have length : witness.1.trace.length ≤ 2 * horizon + 1 := by
    have := trace_length_le (timeouts := timeouts) witness.1.trace
    omega
  have compared : (onePacketN).counterfactualReachProbability profile who history.1.trace ≤
      scale n / share * (onePacketN).counterfactualReachProbability profile who
        witness.1.trace := by
    calc _ ≤ scale n ^ uniformTierPower horizon := rare
      _ = scale n * scale n ^ (3 * (2 * horizon + 1)) := by rw [uniformTierPower, pow_succ']
      _ ≤ scale n * scale n ^ (3 * witness.1.trace.length) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (scale_pos n).le (scale_le_one n)
            (by omega)) (scale_pos n).le
      _ = scale n / share * (share * scale n ^ (3 * witness.1.trace.length)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (kept n) (div_nonneg (scale_pos n).le sharePos.le)
  have sameOwn := (onePacketN).playerReachProbability_eq_of_decisionRecall
    ((bounds.onePacketMenu timeouts leaks).decisionRecall (initialDistribution setup) horizon
      scheduler) profile who site history witness
  have factored := fun other : (onePacketN).InformationHistory who site.1 =>
    (onePacketN).historyReachProbability_eq_player_mul_counterfactual profile who other.1.trace
  refine (factored history).trans_le ?_
  rw [sameOwn]
  refine (mul_le_mul_of_nonneg_left compared ?_).trans_eq ?_
  · exact InformationModel.playerReachProbability_nonneg _ _ _ _
  · refine Eq.trans ?_ (congrArg (scale n / share * ·) (factored witness)).symm
    ring

/-- **Rare irregular histories from the certificate.** At a forced own-turn site
at which the player owes no failure, irregular histories have a vanishing ratio
of the reach of a regular one. -/
def OnePacketIrregularInputs.ofAssembled (wellFormed : setup.WellFormed)
    {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
    (sourceMixed : ∀ n, (sequence n).IsFullyMixed)
    {scale : ℕ → ℝ} (scale_pos : ∀ n, 0 < scale n) (scale_le_one : ∀ n, scale n ≤ 1) (depth : ℕ)
    (scaleEq : ∀ n, scale n = trembleScale
      (combinedFloor setup timeouts leaks bounds horizon scheduler (sequence n)) depth n)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    {targetSequence : ℕ → (onePacketN).BehavioralAssessment}
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      scale_pos scale_le_one weights targetSequence)
    {who : Player} {site : (onePacketN).InformationSite who}
    (notFree : ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt site))
    (notOwing : ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt site))
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (atSite : site.1 = some (past, view))
    {event : setup.informationGraph.EventId}
    (turn : view.application.publicView.ownTurn? who = some event) :
    OnePacketIrregularInputs setup timeouts leaks bounds horizon scheduler sequence targetSequence
      site :=
  have bound := exists_irregularReachBound (timeouts := timeouts) wellFormed sourceMixed scale_pos
    scale_le_one depth scaleEq covers capacity weights assembled notFree notOwing atSite turn
  { ratio := fun n => scale n / bound.choose
    vanishing := by
      have limit : Tendsto scale atTop (nhds 0) := by
        rw [funext scaleEq]
        exact tendsto_trembleScale _
          (fun n => combinedFloor_pos setup timeouts leaks bounds horizon scheduler (sequence n))
          (fun n => combinedFloor_le_one setup timeouts leaks bounds horizon scheduler (sequence n))
      simpa using limit.div_const bound.choose
    irregular := bound.choose_spec.2 }

end Vegas
