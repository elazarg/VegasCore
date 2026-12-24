module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.SwapFiberSum
public import Vegas.Game.OnePacket.Beliefs.DebtFreeRegular
public import Vegas.Game.OnePacket.History.KeyedRecords
public import Vegas.Game.OnePacket.Incentives.OwnerInfoSite

@[expose] public section

/-! # Agreeing base laws at two late sites with one key

At a debt-free forced turn, the source weight of a regular history is the
counterfactual reach of the intended history it replays
(`Vegas.OwnTurnSite.othersSourceWeight_eq`), and every function of the
operational record has one sum over the histories replaying each intended
history. So the sum over the regular histories of the source weight times a
function of the record is the total counterfactual reach of the projected site
times one sum of that function (`Vegas.OwnTurnSite.sum_base_mul`).

At two late deliveries with one key, the owner swap between their views carries
the first information state to the second, so that one sum is the same at both
sites. The total counterfactual reaches cancel on normalizing: the two base laws
give every payoff of the record the same expectation, whatever the law of the
initial draw (`Vegas.baseExpectationAgrees_of_late`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel Interaction EventGraphRuntime Finset

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph} [Fintype Player]
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

section Site

variable {who : Player}
  {site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite who}
  {sourceSite : setup.intendedModel.InformationSite who}
  {past : List (application setup timeouts leaks).PlayerEntry}
  {view : (application setup timeouts leaks).PlayerView}
  {assessment : setup.intendedModel.BehavioralAssessment}

/-- **The source weight of a regular history** at a debt-free forced turn is the
counterfactual reach of the intended history it replays. -/
theorem OwnTurnSite.othersSourceWeight_eq
    (atTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site sourceSite past view)
    (wellFormed : setup.WellFormed)
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1)
    (regular : RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
      history.1.trace) :
    othersSourceWeight setup timeouts leaks bounds horizon scheduler assessment who
        history.1.trace =
      setup.intendedModel.counterfactualReachProbability assessment.strategy who
        (replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
          atTurn.decision atTurn.projected history).1.trace := by
  obtain ⟨control, replay, point, stateEq, viewEq, forced, replayed, -, same⟩ :=
    atTurn.replay wellFormed history regular
  obtain ⟨event, turn⟩ := atTurn.turn
  rw [same]
  obtain ⟨⟨state, trace⟩, info⟩ := history
  change state = some control at stateEq
  subst stateEq viewEq
  have matching := actorCompletionsMatch_of_forced (timeouts := timeouts) assessment who trace
    control rfl forced
  rw [othersSourceWeight_eq_replay (timeouts := timeouts) assessment who trace replayed
      (replayMatches_of_actorCompletions (timeouts := timeouts) assessment who trace matching),
    unsettledContent_eq_one_of_ownTurn (timeouts := timeouts) assessment who trace forced turn,
    mul_one]

open Classical in
/-- **Regular base sums factor.** At a debt-free forced turn, the sum over the
regular histories of the source weight times functions of the record is the total
counterfactual reach of the projected site times the sum of these functions over
the regular histories replaying any one intended history. -/
theorem OwnTurnSite.sum_base_mul
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1)]
    [Fintype (setup.intendedModel.InformationHistory who sourceSite.1)]
    (atTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site sourceSite past view)
    (wellFormed : setup.WellFormed) (mixed : assessment.IsFullyMixed)
    (covered : BindingFieldsCovered bounds)
    (weight payoff : List (Option (OperationalState setup timeouts leaks)) → ℝ)
    (y : setup.intendedModel.InformationHistory who sourceSite.1) :
    ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1,
      (if RegularTrace setup timeouts leaks bounds horizon scheduler assessment who history.1.trace
        then othersSourceWeight setup timeouts leaks bounds horizon scheduler assessment who
          history.1.trace *
            weight (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace)
        else 0) *
        payoff (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) =
    (∑ x : setup.intendedModel.InformationHistory who sourceSite.1,
      setup.intendedModel.counterfactualReachProbability assessment.strategy who x.1.trace) *
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
          atTurn.decision atTurn.projected history = y,
      weight (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) *
        payoff (operationalRecord setup timeouts leaks bounds horizon scheduler
          history.1.trace) := by
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, ← sum_fiberwise _ (fun history => replayProjection setup timeouts leaks bounds
    horizon scheduler sourceSite site atTurn.decision atTurn.projected history), sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_filter, atTurn.fiber_sum_eq wellFormed mixed covered
    (fun record => weight record * payoff record) y x, mul_sum]
  refine sum_congr rfl fun history member => ?_
  obtain ⟨regular, same⟩ := (mem_filter.mp member).2
  rw [atTurn.othersSourceWeight_eq wellFormed history regular, same, mul_assoc]

end Site

open Classical in
/-- **Agreeing base laws at two late sites with one key.** At two late deliveries
of `who` with one late-delivery key, forced and without debt, under a fully mixed
intended assessment, the source weights times a function of the record give every
payoff of the record the same normalized expectation. -/
theorem baseExpectationAgrees_of_late
    [Finite (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History]
    [Finite setup.intendedProtocol.History]
    (wellFormed : setup.WellFormed)
    {assessment : setup.intendedModel.BehavioralAssessment} (mixed : assessment.IsFullyMixed)
    (covered : BindingFieldsCovered bounds)
    (weight : List (Option (OperationalState setup timeouts leaks)) → ℝ) {who : Player}
    {site₁ site₂ : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationSite who}
    {sourceSite₁ sourceSite₂ : setup.intendedModel.InformationSite who}
    {past₁ past₂ : List (application setup timeouts leaks).PlayerEntry}
    {view₁ view₂ : (application setup timeouts leaks).PlayerView}
    (first : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₁ sourceSite₁ past₁
      view₁)
    (second : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₂ sourceSite₂ past₂
      view₂)
    (sameKey : lateKey setup timeouts leaks who site₁.1 = lateKey setup timeouts leaks who site₂.1)
    (firstLate : LateDelivery setup timeouts leaks who site₁.1)
    (secondLate : LateDelivery setup timeouts leaks who site₂.1)
    (payoff : List (Option (OperationalState setup timeouts leaks)) → ℝ) :
    BaseExpectationAgrees (timeouts := timeouts)
      (fun history => othersSourceWeight setup timeouts leaks bounds horizon scheduler
        assessment who history.trace *
          weight (operationalRecord setup timeouts leaks bounds horizon scheduler history.trace))
      (fun history => RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.trace) site₁ site₂ payoff := by
  have carried := ownerSwap_info (timeouts := timeouts) first.decision second.decision sameKey
    first.debtFree second.debtFree firstLate secondLate
  let := Fintype.ofFinite ((onePacketInformation setup timeouts leaks bounds horizon
    scheduler).InformationHistory who site₁.1)
  let := Fintype.ofFinite ((onePacketInformation setup timeouts leaks bounds horizon
    scheduler).InformationHistory who site₂.1)
  let := Fintype.ofFinite (setup.intendedModel.InformationHistory who sourceSite₁.1)
  let := Fintype.ofFinite (setup.intendedModel.InformationHistory who sourceSite₂.1)
  have reachPos : ∀ sourceSite : setup.intendedModel.InformationSite who,
      ∀ [Fintype (setup.intendedModel.InformationHistory who sourceSite.1)],
      ∑ x : setup.intendedModel.InformationHistory who sourceSite.1,
        setup.intendedModel.counterfactualReachProbability assessment.strategy who x.1.trace ≠ 0 :=
    fun sourceSite _ => (sum_pos (fun x _ => counterfactualReach_pos_of_mixed mixed who x.1)
      ⟨sourceSite.2.choose, mem_univ _⟩).ne'
  let x := sourceSite₁.2.choose
  let y := sourceSite₂.2.choose
  have common := fun value : List (Option (OperationalState setup timeouts leaks)) → ℝ =>
    fiber_sum_eq_between first second sameKey carried wellFormed mixed covered
      (fun record => weight record * value record) x y
  have firstSum := fun value => first.sum_base_mul wellFormed mixed covered weight value x
  have secondSum := fun value => second.sum_base_mul wellFormed mixed covered weight value y
  have firstTotal := firstSum fun _ => 1
  have secondTotal := secondSum fun _ => 1
  have total := common fun _ => 1
  simp only [mul_one] at firstTotal secondTotal total
  unfold BaseExpectationAgrees
  simp only [div_mul_eq_mul_div]
  rw [← sum_div, ← sum_div, firstSum payoff, secondSum payoff, firstTotal, secondTotal,
    common payoff, total, mul_div_mul_left _ _ (reachPos sourceSite₁),
    mul_div_mul_left _ _ (reachPos sourceSite₂)]

end Vegas
