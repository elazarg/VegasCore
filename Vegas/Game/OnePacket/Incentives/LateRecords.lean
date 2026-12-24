module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.LateBaseLaws
public import Vegas.Game.OnePacket.Beliefs.BaseAssembly
public import GameTheoryExtensions.Math.Probability.ApproximateLumping

@[expose] public section

/-! # Record laws at late deliveries with a common key

At two late deliveries of `who` with the same late-delivery key, neither free
nor owing, the beliefs' laws of operational records give every unit payoff of
the record expectations within twice the irregular ratio's share of the final
mass plus twice the factorization error over one less it: the reach of a regular history is its
factored weight, the owner mass of the site's recall times a base weight, the
base laws of the two sites agree by the exchange of all hidden values between
their histories, and the irregular histories carry little reach
(`Vegas.keyedRecord_near`). So the law of records at a fixed late delivery of each
key serves every late delivery with that key, up to a vanishing drift
(`Vegas.OnePacketBaseInputs.lateRecords_of_keyed`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime
  Filter Finset

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)
  [Finite setup.intendedProtocol.History]

local notation "onePacketN" =>
  onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon scheduler

variable {setup timeouts leaks bounds horizon scheduler} in
open Classical in
/-- **Record laws at two late deliveries with one key.** At two late deliveries
of `who` with the same late-delivery key, forced and without debt, under fully
mixed intended and Bayes assessments at stage `n` with operational steps and a bound
on irregular histories at both sites, and a factorization error below one, the
beliefs' laws of operational records give every unit payoff of the record expectations
within `2 ρ / (1 + ρ) + 2 ε / (1 - ε)`, where `ρ` is the sum of the sites'
irregular ratios and `ε` is the factorization error. -/
theorem keyedRecord_near
    [Finite ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).History]
    (wellFormed : setup.WellFormed)
    (covered : BindingFieldsCovered bounds)
    {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
    {targetSequence : ℕ → (onePacketN).BehavioralAssessment} (n : ℕ)
    (sourceMixed : (sequence n).IsFullyMixed)
    (mixed : (targetSequence n).IsFullyMixed)
    {antichain : (onePacketN).DecisionInformationAntichain}
    (bayes : BehavioralAssessment.IsBayesConsistent (onePacketN) (targetSequence n) antichain)
    {who : Player}
    {site₁ site₂ : (onePacketN).InformationSite who}
    {sourceSite₁ sourceSite₂ : setup.intendedModel.InformationSite who}
    {past₁ past₂ : List (application setup timeouts leaks).PlayerEntry}
    {view₁ view₂ : (application setup timeouts leaks).PlayerView}
    (firstTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₁ sourceSite₁ past₁
      view₁)
    (secondTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₂ sourceSite₂ past₂
      view₂)
    (sameKey : lateKey setup timeouts leaks who site₁.1 = lateKey setup timeouts leaks who site₂.1)
    (firstLate : LateDelivery setup timeouts leaks who site₁.1)
    (secondLate : LateDelivery setup timeouts leaks who site₂.1)
    (steps : OperationalSteps setup timeouts leaks bounds horizon scheduler sequence
      (fun n => (targetSequence n).strategy) who)
    (first : OnePacketIrregularInputs setup timeouts leaks bounds horizon scheduler sequence
      targetSequence site₁)
    (second : OnePacketIrregularInputs setup timeouts leaks bounds horizon scheduler sequence
      targetSequence site₂)
    (small : (1 + steps.error n) ^ (2 * horizon + 1) - 1 < 1)
    (payoff : List (Option (OperationalState setup timeouts leaks)) → ℝ)
    (unit : ∀ record, 0 ≤ payoff record ∧ payoff record ≤ 1) :
    |expect (((targetSequence n).belief who site₁).map fun history =>
        operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) payoff -
      expect (((targetSequence n).belief who site₂).map fun history =>
        operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) payoff| ≤
      let ρ : ℝ := Nat.card ((onePacketN).InformationHistory who site₁.1) *
          first.ratio n +
        Nat.card ((onePacketN).InformationHistory who site₂.1) *
          second.ratio n
      2 * ρ / (1 + ρ) +
      2 * ((1 + steps.error n) ^ (2 * horizon + 1) - 1) /
        (1 - ((1 + steps.error n) ^ (2 * horizon + 1) - 1)) := by
  let menu := bounds.onePacketMenu timeouts leaks
  let ε := (1 + steps.error n) ^ (2 * horizon + 1) - 1
  have εNonneg : 0 ≤ ε := by
    have := one_le_pow₀ (n := 2 * horizon + 1)
      (show (1 : ℝ) ≤ 1 + steps.error n by linarith [steps.error_nonneg n])
    simp only [ε]
    linarith
  let reach := fun history : (menu.protocol (initialDistribution setup) horizon scheduler).History
    =>
    ((onePacketN).historyReachWeight (targetSequence n).strategy history).toReal
  let base := fun history : (menu.protocol (initialDistribution setup) horizon scheduler).History =>
    othersSourceWeight setup timeouts leaks bounds horizon scheduler (sequence n) who
      history.trace *
      operationalWeight setup timeouts leaks who (steps.mass n)
        (operationalRecord setup timeouts leaks bounds horizon scheduler history.trace)
  let regular := fun history : (menu.protocol (initialDistribution setup) horizon
    scheduler).History =>
    RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who history.trace
  have baseNonneg : ∀ history, 0 ≤ base history := fun history =>
    mul_nonneg (othersSourceWeight_nonneg (timeouts := timeouts) _ _ history.trace)
      (operationalWeight_nonneg setup timeouts leaks (steps.mass_nonneg n) _)
  let scaleOf := fun past : List (application setup timeouts leaks).PlayerEntry =>
    ownerMass setup timeouts leaks bounds horizon scheduler ((targetSequence n).strategy who) past
  have scaleNonneg : ∀ past, 0 ≤ scaleOf past := fun past =>
    ownerMassFrom_nonneg setup timeouts leaks bounds horizon scheduler _ _ _
  -- The reach of a regular history is its factored weight.
  have closeAt : ∀ (site : (onePacketN).InformationSite who)
      {past : List (application setup timeouts leaks).PlayerEntry}
      {view : (application setup timeouts leaks).PlayerView}, site.1 = some (past, view) →
      ∀ history : (onePacketN).InformationHistory who site.1, regular history.1 →
      |reach history.1 - scaleOf past * base history.1| ≤ ε * (scaleOf past * base history.1) := by
    intro site past view atSite history isRegular
    have recalled : ownerRecall setup timeouts leaks who history.1.state = past := by
      apply ownerRecall_eq_of_infoOf setup timeouts leaks (view := view)
      rw [← onePacket_infoOf (timeouts := timeouts) who history.1.trace, history.2, atSite]
    have factored := (onePacketReachFactorization (timeouts := timeouts) steps).2 n history.1.trace
      isRegular
    have weightEq : factoredWeight (timeouts := timeouts) sequence (fun n => (targetSequence
      n).strategy) steps n
        history.1.trace = scaleOf past * base history.1 := by
      unfold factoredWeight
      rw [recalled]
      simp only [scaleOf, base]
      ring
    rw [weightEq] at factored
    exact factored
  -- Each site has positive mass, carried by its regular histories.
  have positiveAt : ∀ site : (onePacketN).InformationSite who,
      0 < (onePacketN).informationMass (targetSequence n).strategy who site := fun site =>
    InformationModel.informationMass_pos_of_fullSupport _ _ mixed who site
  have bayesAt : ∀ (site : (onePacketN).InformationSite who)
      (history : (onePacketN).InformationHistory who site.1), site = site₁ ∨ site = site₂ →
      ((targetSequence n).belief who site history).toReal = reach history.1 /
        ∑' other : (onePacketN).InformationHistory who site.1, reach other.1 := by
    intro site history _
    let := Fintype.ofFinite ((onePacketN).InformationHistory who site.1)
    rw [belief_toReal_eq_div bayes (positiveAt site) history,
      informationMass_toReal_eq_sum, tsum_fintype]
  -- The irregular reach is small against the regular reach.
  have irregularAt : ∀ (site : (onePacketN).InformationSite who)
      (inputs : OnePacketIrregularInputs setup timeouts leaks bounds horizon scheduler sequence
        targetSequence site),
      ∑' history : (onePacketN).InformationHistory who site.1,
          (if regular history.1 then 0 else reach history.1) ≤
        (Nat.card ((onePacketN).InformationHistory who site.1) *
          inputs.ratio n) *
        ∑' history : (onePacketN).InformationHistory who site.1,
          if regular history.1 then reach history.1 else 0 := by
    intro site inputs
    let := Fintype.ofFinite ((onePacketN).InformationHistory who site.1)
    have bound := (inputs.irregular n).sum_le
    rw [Nat.card_eq_fintype_card, tsum_fintype, tsum_fintype]
    simp only [sum_filter] at bound
    refine le_of_eq_of_le (sum_congr rfl fun history _ => (ite_not _ _ _).symm)
      (bound.trans_eq ?_)
    exact congrArg _ (sum_congr rfl fun history _ => rfl)
  -- Hence the regular base weights have positive total.
  have positiveBase : ∀ (site : (onePacketN).InformationSite who)
      {past : List (application setup timeouts leaks).PlayerEntry}
      {view : (application setup timeouts leaks).PlayerView}, site.1 = some (past, view) →
      (inputs : OnePacketIrregularInputs setup timeouts leaks bounds horizon scheduler sequence
        targetSequence site) →
      0 < scaleOf past ∧ 0 < ∑' history : (onePacketN).InformationHistory who site.1,
        (if regular history.1 then base history.1 else 0) := by
    intro site past view atSite inputs
    let := Fintype.ofFinite ((onePacketN).InformationHistory who site.1)
    have irregular := irregularAt site inputs
    rw [tsum_fintype, tsum_fintype] at irregular
    rw [tsum_fintype]
    set ratio := (Nat.card ((onePacketN).InformationHistory who site.1) : ℝ) *
      inputs.ratio n
    have ratioNonneg : 0 ≤ ratio :=
      mul_nonneg (Nat.cast_nonneg _) (inputs.irregular n).ratio_nonneg
    have mass := positiveAt site
    have massPos : 0 < ∑ history : (onePacketN).InformationHistory who site.1,
        reach history.1 := by
      rw [← informationMass_toReal_eq_sum]
      exact ENNReal.toReal_pos mass.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
        ((onePacketN).informationMass_le_one _ who site (antichain who site)))
    have split : ∑ history : (onePacketN).InformationHistory who site.1, reach history.1 =
        (∑ history : (onePacketN).InformationHistory who site.1,
            if regular history.1 then reach history.1 else 0) +
          ∑ history : (onePacketN).InformationHistory who site.1,
            if regular history.1 then 0 else reach history.1 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun history _ => by split_ifs <;> simp
    have regularPos : 0 < ∑ history : (onePacketN).InformationHistory who site.1,
        if regular history.1 then reach history.1 else 0 := by
      by_contra notPos
      have regularNonneg : 0 ≤ ∑ history : (onePacketN).InformationHistory who site.1,
          if regular history.1 then reach history.1 else 0 :=
        sum_nonneg fun history _ => by split_ifs <;> simp [reach]
      have zero : ∑ history : (onePacketN).InformationHistory who site.1,
          (if regular history.1 then reach history.1 else 0) = 0 := by linarith
      rw [zero, mul_zero] at irregular
      have irregularNonneg : 0 ≤ ∑ history : (onePacketN).InformationHistory who site.1,
          if regular history.1 then 0 else reach history.1 :=
        sum_nonneg fun history _ => by split_ifs <;> simp [reach]
      linarith
    have regularLe : ∑ history : (onePacketN).InformationHistory who site.1,
        (if regular history.1 then reach history.1 else 0) ≤
        (1 + ε) * (scaleOf past * ∑ history : (onePacketN).InformationHistory who site.1,
          if regular history.1 then base history.1 else 0) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun history _ => ?_
      split_ifs with isRegular
      · have := closeAt site atSite history isRegular
        rw [abs_le] at this
        nlinarith [this.2]
      · simp
    have product : 0 < scaleOf past * ∑ history : (onePacketN).InformationHistory who site.1,
        if regular history.1 then base history.1 else 0 := by
      have : 0 < (1 + ε) * (scaleOf past * ∑ history : (onePacketN).InformationHistory who
          site.1, if regular history.1 then base history.1 else 0) :=
        lt_of_lt_of_le regularPos regularLe
      exact pos_of_mul_pos_right this (by linarith)
    have baseSumNonneg : 0 ≤ ∑ history : (onePacketN).InformationHistory who site.1,
        if regular history.1 then base history.1 else 0 :=
      sum_nonneg fun history _ => by split_ifs <;> simp [baseNonneg]
    exact ⟨pos_of_mul_pos_left product baseSumNonneg, pos_of_mul_pos_right product
      (scaleNonneg past)⟩
  obtain ⟨scale₁Pos, base₁Pos⟩ := positiveBase site₁ firstTurn.decision first
  obtain ⟨scale₂Pos, base₂Pos⟩ := positiveBase site₂ secondTurn.decision second
  set ρ₁ := (Nat.card ((onePacketN).InformationHistory who site₁.1) : ℝ) *
    first.ratio n
  set ρ₂ := (Nat.card ((onePacketN).InformationHistory who site₂.1) : ℝ) *
    second.ratio n
  have ρ₁Nonneg : 0 ≤ ρ₁ :=
    mul_nonneg (Nat.cast_nonneg _) (first.irregular n).ratio_nonneg
  have ρ₂Nonneg : 0 ≤ ρ₂ :=
    mul_nonneg (Nat.cast_nonneg _) (second.irregular n).ratio_nonneg
  have widen : ∀ (site : (onePacketN).InformationSite who) (ratio : ℝ), ratio ≤ ρ₁ + ρ₂ →
      ∑' history : (onePacketN).InformationHistory who site.1,
          (if regular history.1 then 0 else reach history.1) ≤
        ratio * ∑' history : (onePacketN).InformationHistory who site.1,
          (if regular history.1 then reach history.1 else 0) →
      ∑' history : (onePacketN).InformationHistory who site.1,
          (if regular history.1 then 0 else reach history.1) ≤
        (ρ₁ + ρ₂) * ∑' history : (onePacketN).InformationHistory who site.1,
          (if regular history.1 then reach history.1 else 0) := by
    intro site ratio le bound
    refine bound.trans (mul_le_mul_of_nonneg_right le ?_)
    exact tsum_nonneg fun history => by split_ifs <;> simp [reach]
  have agree := baseExpectationAgrees_of_late (timeouts := timeouts) wellFormed sourceMixed covered
    (operationalWeight setup timeouts leaks who (steps.mass n)) firstTurn secondTurn sameKey
    firstLate secondLate payoff
  exact record_expectations_close_of_baseExpectationAgrees (timeouts := timeouts)
    (targetSequence n) site₁ site₂ reach base
    regular
    (fun _ => ENNReal.toReal_nonneg) (fun history _ => baseNonneg history) bayesAt
    (scaleOf past₁) (scaleOf past₂) ε (ρ₁ + ρ₂) scale₁Pos scale₂Pos small
    (closeAt site₁ firstTurn.decision) (closeAt site₂ secondTurn.decision)
    (widen site₁ ρ₁ (by linarith) (irregularAt site₁ first))
    (widen site₂ ρ₂ (by linarith) (irregularAt site₂ second)) payoff unit base₁Pos base₂Pos agree

variable [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)]

open Classical in
/-- At debt-free forced late deliveries, one law of operational records at each key
approximates every record payoff in `[0, 1]`, with the same uniformly vanishing error. -/
theorem OnePacketBaseInputs.lateRecords_of_keyed
    {sequence : ℕ → setup.intendedModel.BehavioralAssessment} {slots : Nat}
    (inputs : OnePacketBaseInputs setup timeouts leaks bounds horizon scheduler sequence slots)
    (wellFormed : setup.WellFormed)
    (sourceMixed : ∀ n, (sequence n).IsFullyMixed)
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (targetSequence : ℕ → (onePacketN).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence
      inputs.scale
      inputs.scale_pos inputs.scale_le_one weights
        targetSequence)
    (mixed : ∀ n, (targetSequence n).IsFullyMixed)
    (bayes : ∀ n, BehavioralAssessment.IsBayesConsistent (onePacketN) (targetSequence n)
      ((bounds.onePacketMenu timeouts leaks).decisionRecall
        (initialDistribution setup) horizon scheduler).decisionInformationAntichain) :
    ∃ beliefDrift : ℕ → ℝ, Tendsto beliefDrift atTop (nhds 0) ∧
      ∀ n who, ∃ recordLaw : LateKey setup timeouts leaks →
          PMF (List (Option (OperationalState setup timeouts leaks))),
        ∀ (site : (onePacketN).InformationSite who),
          ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
            ((onePacketN).agentAt site) →
          ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
            ((onePacketN).agentAt site) →
          ownedKeyed (FreeAgent setup timeouts leaks bounds
            (initialDistribution setup) horizon scheduler)
            (LateDeliveryAgent setup timeouts leaks bounds
              (initialDistribution setup) horizon scheduler)
            ((onePacketN).agentAt site) →
          ∀ key, lateKey setup timeouts leaks who site.1 = some key →
          ∀ payoff : List (Option (OperationalState setup timeouts leaks)) → ℝ,
            (∀ record, 0 ≤ payoff record ∧ payoff record ≤ 1) →
            |expect (((targetSequence n).belief who site).map fun history =>
                operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace)
                payoff - expect (recordLaw key) payoff| ≤ beliefDrift n := by
  let LateSite := fun {who : Player} (site : (onePacketN).InformationSite who) =>
    ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt site) ∧
      ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt site) ∧
      ownedKeyed (FreeAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler)
        (LateDeliveryAgent setup timeouts leaks bounds (initialDistribution setup) horizon
          scheduler)
        ((onePacketN).agentAt site)
  -- One site of each key.
  let recordLaw := fun (n : ℕ) (who : Player) (key : LateKey setup timeouts leaks) =>
    if found : ∃ site : (onePacketN).InformationSite who, LateSite site ∧
        lateKey setup timeouts leaks who site.1 = some key then
      ((targetSequence n).belief who found.choose).map fun history =>
        operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace
    else PMF.pure []
  obtain ⟨beliefDrift, limit, holds⟩ := exists_uniform_of_sites setup timeouts leaks bounds horizon
    scheduler
    (fun n who site error => ∀ key, lateKey setup timeouts leaks who site.1 = some key →
      ∀ payoff : List (Option (OperationalState setup timeouts leaks)) → ℝ,
        (∀ record, 0 ≤ payoff record ∧ payoff record ≤ 1) →
        |expect (((targetSequence n).belief who site).map fun history =>
            operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace)
              payoff -
          expect (recordLaw n who key) payoff| ≤ error)
    (fun _ _ _ _ _ le bound key siteKey payoff unit =>
      (bound key siteKey payoff unit).trans le)
    (fun who site => LateSite site)
    (fun who site late => by
      obtain ⟨notFree, notOwing, keyed⟩ := late
      obtain ⟨⟨past, view⟩, atSite, event, turn⟩ := lateDelivery_input setup timeouts leaks keyed.1
      have forced := forcedAgent_of_not_free setup timeouts leaks bounds (initialDistribution setup)
        horizon scheduler notFree
      have debtFree := siteDebtFree_of_not_owing setup timeouts leaks bounds horizon scheduler
        notOwing
      have decision := projectedDecision_of_forcedAgent (timeouts := timeouts) wellFormed forced
        atSite turn debtFree
      let own := inputs.ownInputs weights targetSequence assembled mixed
        bayes who site notFree
        notOwing atSite turn decision
      let first := inputs.irregularInputs weights targetSequence assembled
        mixed bayes who
        site notFree notOwing atSite turn
      obtain ⟨key, siteKey⟩ : ∃ key, lateKey setup timeouts leaks who site.1 = some key :=
        ⟨_, by rw [atSite]; rfl⟩
      have found : ∃ site' : (onePacketN).InformationSite who, LateSite site' ∧
          lateKey setup timeouts leaks who site'.1 = some key := ⟨site, ⟨notFree, notOwing, keyed⟩,
            siteKey⟩
      obtain ⟨⟨notFree', notOwing', keyed'⟩, foundKey⟩ := found.choose_spec
      obtain ⟨⟨past', view'⟩, atSite', event', turn'⟩ := lateDelivery_input setup timeouts leaks
        keyed'.1
      have decision' := projectedDecision_of_forcedAgent (timeouts := timeouts) wellFormed
        (forcedAgent_of_not_free setup timeouts leaks bounds (initialDistribution setup) horizon
          scheduler notFree') atSite' turn'
        (siteDebtFree_of_not_owing setup timeouts leaks bounds horizon scheduler notOwing')
      let second := inputs.irregularInputs weights targetSequence assembled
        mixed bayes who
        found.choose notFree' notOwing' atSite' turn'
      let ε := fun n => (1 + own.steps.error n) ^ (2 *
        horizon + 1) - 1
      let ρ := fun n => (Nat.card ((onePacketN).InformationHistory who site.1) : ℝ) *
          first.ratio n +
        (Nat.card ((onePacketN).InformationHistory who found.choose.1) : ℝ) *
          second.ratio n
      let formula := fun n => 2 * ρ n / (1 + ρ n) + 2 * ε n / (1 - ε n)
      have εLimit : Tendsto ε atTop (nhds 0) := (onePacketReachFactorization (timeouts := timeouts)
        own.steps).1
      have ρLimit : Tendsto ρ atTop (nhds 0) := by
        simpa using (first.vanishing.const_mul _).add (second.vanishing.const_mul _)
      have formulaLimit : Tendsto formula atTop (nhds 0) := by
        have contamination := (ρLimit.const_mul 2).div (tendsto_const_nhds.add ρLimit)
          (by norm_num : (1 : ℝ) + 0 ≠ 0)
        have quotient := (εLimit.const_mul 2).div (tendsto_const_nhds.sub εLimit)
          (by norm_num : (1 : ℝ) - 0 ≠ 0)
        simpa using contamination.add quotient
      have small : ∀ᶠ n in atTop, ε n < 1 :=
        εLimit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      refine ⟨fun n => if ε n < 1 then formula n else 1, ?_, fun n key' siteKey' payoff unit => ?_⟩
      · refine formulaLimit.congr' ?_
        filter_upwards [small] with n smallAt
        simp only [smallAt, ↓reduceIte]
      · rw [siteKey, Option.some.injEq] at siteKey'
        subst siteKey'
        have lawEq : recordLaw n who key = ((targetSequence n).belief who found.choose).map
            fun history => operationalRecord setup timeouts leaks bounds horizon scheduler
              history.1.trace := by
          simp only [recordLaw, found, ↓reduceDIte]
        rw [lawEq]
        by_cases smallAt : ε n < 1
        · simp only [smallAt, ↓reduceIte]
          exact keyedRecord_near (timeouts := timeouts) wellFormed
            (bindingFieldsCovered_of_covers inputs.covers inputs.coversInputs) n (sourceMixed n)
            (mixed n) (bayes n)
            (ownTurnSite_of_not_owing (sourceSite := projectedSite setup timeouts leaks decision)
              notFree notOwing atSite rfl turn)
            (ownTurnSite_of_not_owing (sourceSite := projectedSite setup timeouts leaks decision')
              notFree' notOwing' atSite' rfl turn')
            (siteKey.trans foundKey.symm) keyed.1 keyed'.1 own.steps first second smallAt payoff
            unit
        · simp only [smallAt, ↓reduceIte]
          have := expect_mem_unit (((targetSequence n).belief who site).map
            fun history => operationalRecord setup timeouts leaks bounds horizon scheduler
              history.1.trace) payoff unit
          have := expect_mem_unit (((targetSequence n).belief who
            found.choose).map fun history => operationalRecord setup timeouts leaks bounds horizon
              scheduler history.1.trace) payoff unit
          rw [abs_le]
          constructor <;> linarith)
  exact ⟨beliefDrift, limit, fun n who => ⟨recordLaw n who, fun site notFree notOwing keyed =>
    holds n who site ⟨notFree, notOwing, keyed⟩⟩⟩

end Vegas
