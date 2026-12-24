module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.SwapFiberSum
public import GameTheoryExtensions.Math.Probability.NearDecorrelation

@[expose] public section

/-! # Records and hidden points are decorrelated at an own turn

At a debt-free forced turn of `who`, every function of the operational record has
the same sum over the regular histories replaying any intended history of the
projected site (`Vegas.OwnTurnSite.fiber_sum_eq`).

The reach of a regular history is, up to the factorization error, the intended
reach of its replay times the operational weight of its record, and its decoded
point is the end point of its replay. The weights `intended reach × operational
weight` therefore make the record and the decoded point uncorrelated, and the
Bayes belief at the site, within the factorization error and the irregular
ratio of these weights, decorrelates the record from the decoded point
(`Vegas.ForcedBeliefInputs.beliefDecorrelated`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction
  EventGraphRuntime Finset

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph} [Fintype Player]
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

section Belief

variable {who : Player}
  {site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite who}
  {sourceSite : setup.intendedModel.InformationSite who}
  {past : List (application setup timeouts leaks).PlayerEntry} {view : (application setup timeouts
    leaks).PlayerView}
  {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
  {profiles : ℕ → ∀ player,
    (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player}
  {steps : OperationalSteps setup timeouts leaks bounds horizon scheduler sequence profiles who}
  [Fintype ((onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationHistory
    who
    site.1)]
  [DecidableEq (setup.intendedModel.InformationHistory who sourceSite.1)]
  {ratio : ℕ → ℝ} {n : ℕ}

open Classical in
/-- The product weight of a native history of the site: the intended reach of
its replay times its projected operational weight when it is regular, and zero
otherwise. -/
def ForcedBeliefInputs.productWeight {decision : site.1 = some (past, view)}
    {projected : sourceSite.1 = projectView setup timeouts leaks who site.1}
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite (replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
        decision
        projected) ratio n)
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1) : ℝ :=
  if RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who history.1.trace
    then
    (setup.intendedModel.historyReachWeight (sequence n).strategy
      (replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
        projected
        history).1).toReal * inputs.projectedOperational past history
  else 0

theorem ForcedBeliefInputs.productWeight_nonneg {decision : site.1 = some (past, view)}
    {projected : sourceSite.1 = projectView setup timeouts leaks who site.1}
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite (replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
        decision
        projected) ratio n)
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1) :
    0 ≤ inputs.productWeight history := by
  unfold ForcedBeliefInputs.productWeight
  split_ifs
  · exact mul_nonneg ENNReal.toReal_nonneg (inputs.projectedOperational_nonneg (timeouts :=
      timeouts) past history)
  · exact le_rfl

open Classical in
/-- **Product weights factor.** At an own-turn forced decision site whose regular
histories replay intended histories, the sum of the product weights times a
function of the record and a function of the decoded point factors into a sum
over the intended site of the intended reach times the function of the end
point, and a common sum over the regular histories replaying a fixed `base`
of the operational weight times the function of the record. -/
theorem ForcedBeliefInputs.sum_productWeight_mul
    [Fintype (setup.intendedModel.InformationHistory who sourceSite.1)]
    (wellFormed : setup.WellFormed)
    (atTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site sourceSite past view)
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite (replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
        atTurn.decision atTurn.projected) ratio n)
    (mixed : (sequence n).IsFullyMixed) (covered : BindingFieldsCovered bounds)
    (first : List (Option (OperationalState setup timeouts leaks)) → ℝ)
    (second : setup.ProtocolState → ℝ)
    (base : setup.intendedModel.InformationHistory who sourceSite.1) :
    ∑ history, inputs.productWeight history *
        (first (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) *
          second (nativeDecodedState setup timeouts leaks history.1.state)) =
      (∑ point : setup.intendedModel.InformationHistory who sourceSite.1,
          (setup.intendedModel.historyReachWeight (sequence n).strategy point.1).toReal *
          second point.1.state) *
        (ownerMass setup timeouts leaks bounds horizon scheduler (profiles n who) past /
            inputs.sourceScale *
          ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
              history.1.trace ∧
              replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
                atTurn.decision atTurn.projected history = base,
            operationalWeight setup timeouts leaks who (steps.mass n)
                (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) *
              first (operationalRecord setup timeouts leaks bounds horizon scheduler
                history.1.trace)) := by
  have hidden : ∀ history, RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n)
    who
      history.1.trace →
      nativeDecodedState setup timeouts leaks history.1.state = (replayProjection setup timeouts
        leaks bounds
        horizon scheduler sourceSite site atTurn.decision
          atTurn.projected history).1.state := by
    intro history regular
    obtain ⟨_, _, _, _, _, _, replayed, _, same⟩ := atTurn.replay wellFormed history regular
    rw [← intendedHistory?_state (timeouts := timeouts) history.1.trace replayed, same]
  have fiber := fun point => atTurn.fiber_sum_eq wellFormed mixed covered
    (fun record => operationalWeight setup timeouts leaks who (steps.mass n)
      record * first record)
    point base
  rw [sum_mul]
  calc ∑ history, inputs.productWeight history *
        (first (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) *
          second (nativeDecodedState setup timeouts leaks history.1.state))
      = ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
          history.1.trace,
        (setup.intendedModel.historyReachWeight (sequence n).strategy
            (replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
            atTurn.decision atTurn.projected history).1).toReal * inputs.projectedOperational past
              history *
          (first (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) *
            second (nativeDecodedState setup timeouts leaks history.1.state)) := by
        rw [sum_filter]
        refine sum_congr rfl fun history _ => ?_
        unfold ForcedBeliefInputs.productWeight
        split_ifs <;> simp
    _ = ∑ point, ∑ history ∈ ({history | RegularTrace setup timeouts leaks bounds horizon scheduler
          (sequence n) who history.1.trace} : Finset _) with replayProjection setup timeouts leaks
            bounds
          horizon scheduler sourceSite site atTurn.decision
          atTurn.projected history = point,
        (setup.intendedModel.historyReachWeight (sequence n).strategy
            (replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
            atTurn.decision atTurn.projected history).1).toReal * inputs.projectedOperational past
              history *
          (first (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) *
            second (nativeDecodedState setup timeouts leaks history.1.state)) :=
        (sum_fiberwise _ _ _).symm
    _ = _ := by
      refine sum_congr rfl fun point _ => ?_
      rw [filter_filter, ← fiber point, mul_sum, mul_sum]
      refine sum_congr rfl fun history member => ?_
      obtain ⟨regular, same⟩ := (mem_filter.mp member).2
      rw [hidden history regular, same]
      unfold ForcedBeliefInputs.projectedOperational
      ring

open Classical in
/-- **The record and the decoded point are decorrelated at an own turn.** At an
own-turn forced decision site of `who` whose regular histories replay intended
histories, under a Bayes consistent native assessment playing the stage-`n`
profile at a site of positive mass, with bounds covering every binding field,
the Bayes belief at the site decorrelates the operational record from the
decoded point, up to an explicit bound in the factorization error and the
irregular ratio. -/
theorem ForcedBeliefInputs.beliefDecorrelated
    [Finite (setup.intendedModel.InformationHistory who sourceSite.1)]
    (wellFormed : setup.WellFormed)
    (atTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site sourceSite past view)
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite (replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
        atTurn.decision atTurn.projected) ratio n)
    (mixed : (sequence n).IsFullyMixed) (covered : BindingFieldsCovered bounds)
    {target : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).BehavioralAssessment}
    {antichain : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).DecisionInformationAntichain}
    (played : target.strategy = profiles n)
    (bayes : BehavioralAssessment.IsBayesConsistent _ target antichain)
    (positive : 0 < (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).informationMass
      target.strategy who site)
    (factorSmall : (1 + steps.error n) ^ (2 * horizon + 1) - 1 < 1) :
    BeliefDecorrelated (target.belief who site)
      (fun history => operationalRecord setup timeouts leaks bounds horizon scheduler
        history.1.trace)
      (fun history => nativeDecodedState setup timeouts leaks history.1.state)
      (3 * (2 * (((1 + steps.error n) ^ (2 * horizon + 1) - 1) +
          Fintype.card ((onePacketInformation setup timeouts leaks bounds horizon
            scheduler).InformationHistory who site.1) * ratio n *
            (1 + ((1 + steps.error n) ^ (2 * horizon + 1) - 1))) /
        (1 - ((1 + steps.error n) ^ (2 * horizon + 1) - 1)))) := by
  have := Fintype.ofFinite (setup.intendedModel.InformationHistory who sourceSite.1)
  set error := (1 + steps.error n) ^ (2 * horizon + 1) - 1 with errorEq
  set share := (Fintype.card ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1) : ℝ) * ratio n
    with ratioEq
  have errorNonneg : 0 ≤ error := by
    have := one_le_pow₀ (n := 2 * horizon + 1)
      (show (1 : ℝ) ≤ 1 + steps.error n by linarith [steps.error_nonneg n])
    linarith
  have ratioNonneg : 0 ≤ share :=
    mul_nonneg (Nat.cast_nonneg _) inputs.irregular.ratio_nonneg
  have vZero : ∀ history, ¬ RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n)
    who
      history.1.trace → inputs.productWeight history = 0 := fun history
        irregular => by
    unfold ForcedBeliefInputs.productWeight
    simp [irregular]
  have regClose : ∀ history, RegularTrace setup timeouts leaks bounds horizon scheduler (sequence
    n) who
      history.1.trace →
      |((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
          target.strategy history.1).toReal - inputs.productWeight history| ≤
        error * inputs.productWeight history := fun history regular => by
    unfold ForcedBeliefInputs.productWeight
    simp only [regular, ↓reduceIte]
    rw [played]
    exact inputs.factor_close atTurn.decision history regular
  have vSum : ∑ history, inputs.productWeight history =
      ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with
        RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
        history.1.trace, inputs.productWeight history := by
    rw [← sum_filter_add_sum_filter_not univ (fun history : (onePacketInformation setup timeouts
      leaks
      bounds horizon scheduler).InformationHistory who site.1 => RegularTrace setup timeouts leaks
        bounds
        horizon scheduler (sequence n) who history.1.trace),
      sum_eq_zero (fun history member => vZero history (mem_filter.mp member).2), add_zero]
  have regUpper : ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with
        RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n)
      who history.1.trace,
        ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
          target.strategy history.1).toReal ≤
      (1 + error) * ∑ history, inputs.productWeight history := by
    rw [vSum, mul_sum]
    refine sum_le_sum fun history member => ?_
    have close := regClose history (mem_filter.mp member).2
    rw [abs_sub_le_iff] at close
    linarith [close.1]
  have regLower : (1 - error) * ∑ history, inputs.productWeight history ≤
      ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with
        RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n)
        who history.1.trace,
        ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
          target.strategy history.1).toReal := by
    rw [vSum, mul_sum]
    refine sum_le_sum fun history member => ?_
    have close := regClose history (mem_filter.mp member).2
    rw [abs_sub_le_iff] at close
    linarith [close.2]
  have irregular : ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with
        ¬ RegularTrace setup timeouts leaks bounds horizon scheduler
      (sequence n) who history.1.trace,
        ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
          target.strategy history.1).toReal ≤
      share * ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with
        RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n)
        who history.1.trace,
        ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
          target.strategy history.1).toReal := by
    rw [played]
    exact inputs.irregular.sum_le
  have split := (sum_filter_add_sum_filter_not univ (fun history : (onePacketInformation setup
    timeouts
    leaks bounds horizon scheduler).InformationHistory who site.1 => RegularTrace setup timeouts
      leaks
      bounds horizon scheduler (sequence n) who history.1.trace)
    (fun history => ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).historyReachWeight
      target.strategy history.1).toReal)).symm
  have massEq : ((onePacketInformation setup timeouts leaks bounds horizon
    scheduler).informationMass
      target.strategy who site).toReal =
      ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1,
        ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
          target.strategy history.1).toReal :=
    informationMass_toReal_eq_sum _
  have massPos : 0 < ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1, ((onePacketInformation setup timeouts leaks bounds
        horizon scheduler).historyReachWeight target.strategy history.1).toReal := by
    rw [← massEq]
    exact ENNReal.toReal_pos positive.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((onePacketInformation setup timeouts leaks bounds horizon scheduler).informationMass_le_one
        target.strategy who site (antichain who site)))
  have irregularNonneg : 0 ≤ ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with
        ¬ RegularTrace setup timeouts leaks bounds horizon scheduler
      (sequence n) who history.1.trace,
        ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
          target.strategy history.1).toReal :=
    sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have vNonneg : 0 ≤ ∑ history, inputs.productWeight history :=
    sum_nonneg fun history _ => inputs.productWeight_nonneg history
  have vPos : 0 < ∑ history, inputs.productWeight history := by
    rcases vNonneg.lt_or_eq with positiveSum | zero
    · exact positiveSum
    · rw [← zero, mul_zero] at regUpper
      rw [split] at massPos
      nlinarith
  have base := sourceSite.2.choose
  have weights := fun first second => inputs.sum_productWeight_mul wellFormed atTurn
    mixed covered first second base
  refine beliefDecorrelated_of_close_weights _ _ _
    (fun history => ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).historyReachWeight
      target.strategy history.1).toReal)
    (fun history => by
      rw [belief_toReal_eq_div bayes positive history, massEq])
    inputs.productWeight inputs.productWeight_nonneg
      vPos (fun first second => ?_) ?_
    (sub_pos.mpr factorSmall) ?_
  · have full := weights first second
    have onlyFirst := weights first fun _ => 1
    have onlySecond := weights (fun _ => 1) second
    have neither := weights (fun _ => 1) fun _ => 1
    simp only [mul_one, one_mul] at onlyFirst onlySecond neither
    rw [full, onlyFirst, onlySecond, neither]
    ring
  · rw [← sum_filter_add_sum_filter_not univ (fun history : (onePacketInformation setup timeouts
      leaks
      bounds horizon scheduler).InformationHistory who site.1 => RegularTrace setup timeouts leaks
        bounds
        horizon scheduler (sequence n) who history.1.trace)]
    have regularPart : ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with
        RegularTrace setup timeouts leaks bounds horizon scheduler
        (sequence n) who history.1.trace,
          |((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
            target.strategy history.1).toReal - inputs.productWeight history| ≤
        error * ∑ history, inputs.productWeight history := by
      rw [vSum, mul_sum]
      exact sum_le_sum fun history member => regClose history (mem_filter.mp member).2
    have irregularPart : ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with
        ¬ RegularTrace setup timeouts leaks bounds horizon scheduler
        (sequence n) who history.1.trace,
          |((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
            target.strategy history.1).toReal - inputs.productWeight history| =
        ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with
        ¬ RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
          history.1.trace,
          ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
            target.strategy history.1).toReal := by
      refine sum_congr rfl fun history member => ?_
      rw [vZero history (mem_filter.mp member).2, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [irregularPart]
    have chain := mul_le_mul_of_nonneg_left regUpper ratioNonneg
    nlinarith
  · rw [split]
    linarith

end Belief

end Vegas
