module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.Factorization
public import GameTheoryExtensions.Analysis.Protocol.ProjectedBeliefTransport

@[expose] public section

/-! # Forced beliefs of the one-packet game are honest

Fix an information site of a player `who` in the one-packet game, a site of the
intended game, and a map `project` from the native site's histories to the
intended site's: the projection of a native history to the source history of
its committed values, draws and publications. Along a sequence of intended
assessments and native profiles, the inputs at stage `n` are
(`Vegas.ForcedBeliefInputs`):

* *Source weights.* At a regular history the source weight of
  `Vegas.othersSourceWeight` is the intended reach of the projection, divided
  by a positive constant of the site: the observer's own intended choice masses,
  which its recall fixes.
* *Common operational fibers.* The operational weights of the regular
  histories projecting to each intended history sum to one common mass. The
  scheduler and the observation rule read only operational data, and
  well-formed bindings carry no evidence and are opaque, so exchanging the
  other players' hidden values leaves the operational record unchanged. This
  needs that no reveal is pending at the site: a pending reveal puts its
  owner's opened value into the owner's late-delivery key, which the record
  carries.
* *Rare irregular histories.* An irregular history (a bad binding or a value
  outside the as-if-honest support of another player) has at most a ratio of
  the reach of one regular history of the site
  (`Vegas.IrregularReachBound`).

Each input quantifies only over what the proofs read: the regular histories
of the site, the irregular histories of the site, and the intended histories
of the intended site. The common fibers force every intended history of the
intended site to have regular preimages at the native site, which holds when
the two sites differ only in values hidden from `who`. The inputs are meant at
own-turn sites with no pending reveal; elsewhere the fibers need not be
common.

**Negligible irregular histories.** The irregular reach is at most the number
of the site's histories times the ratio times the regular reach
(`Vegas.IrregularReachBound.sum_le`).

**Honest beliefs.** With the uniform operational factorization of
`Vegas.onePacketReachFactorization`, under which the observer's own mass is
constant on a decision site (`Vegas.ownerRecall_eq_of_infoOf`), the native
Bayes belief pushed forward along `project` is within an explicit bound of the
intended Bayes belief at the same stage
(`Vegas.ForcedBeliefInputs.sum_abs_projectedBelief_sub_le`). When the ratio vanishes,
so does the distance (`Vegas.tendsto_projectedBelief_sub`). The claims
concern the other players' values only: the observer's own commitments are
fixed by its information.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction
  EventGraphRuntime Filter Finset

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

omit [Fintype Player] in
/-- The observer's recall at every history of a decision site is the recall of
the site. -/
theorem ownerRecall_eq_of_infoOf {who : Player} {past : List (application setup timeouts
  leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {state : (application setup timeouts
      leaks).ProtocolState}
    (seen : (application setup timeouts leaks).observe who state = some (past, view)) :
    ownerRecall setup timeouts leaks who state = past := by
  cases state with
  | none => cases seen
  | some control =>
      by_cases active : control.actor = some who
      · simp only [ReactiveApplication.observe, active, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at seen
        exact seen.1
      · simp only [ReactiveApplication.observe, active, ↓reduceIte, reduceCtorEq] at seen

/-- **A bound on irregular histories.** Some regular history of the site has
reach that, times `ratio`, is at least the reach of every irregular one. -/
structure IrregularReachBound (assessment : setup.intendedModel.BehavioralAssessment)
    (profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    {who : Player}
    (site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite
      who) (ratio : ℝ) : Prop where
  ratio_nonneg : 0 ≤ ratio
  dominated : ∃ regular : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1,
    RegularTrace setup timeouts leaks bounds horizon scheduler assessment who regular.1.trace ∧
    ∀ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1,
      ¬ RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.1.trace →
      ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
        profile history.1).toReal ≤
        ratio * ((onePacketInformation setup timeouts leaks bounds horizon
          scheduler).historyReachWeight profile regular.1).toReal

open Classical in
/-- The irregular reach is at most the number of the site's histories times the
ratio times the regular reach. -/
theorem IrregularReachBound.sum_le {assessment : setup.intendedModel.BehavioralAssessment}
    {profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player}
    {who : Player}
    {site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite
      who}
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1)] {ratio : ℝ}
    (bound : IrregularReachBound setup timeouts leaks bounds horizon scheduler assessment profile
      site ratio) :
    ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site.1 with ¬ RegularTrace setup timeouts leaks bounds
          horizon scheduler assessment who history.1.trace,
      ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
        profile history.1).toReal ≤
      (Fintype.card ((onePacketInformation setup timeouts leaks bounds horizon
          scheduler).InformationHistory who site.1) * ratio) *
      ∑ history : (onePacketInformation setup timeouts leaks bounds horizon
          scheduler).InformationHistory who site.1 with RegularTrace setup timeouts leaks bounds
            horizon scheduler assessment who history.1.trace,
        ((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
          profile history.1).toReal := by
  obtain ⟨regular, isRegular, dominated⟩ := bound.dominated
  have total := sum_reach_le_of_counterpart profile
    (fun history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1 =>
      ¬ RegularTrace setup timeouts leaks bounds horizon scheduler assessment who history.1.trace)
    (fun _ => regular)
    (Fintype.card ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1))
    bound.ratio_nonneg (fun _ _ => not_not.mpr isRegular) (fun _ _ => Finset.card_le_univ _)
    dominated
  simpa only [not_not] using total

open Classical in
/-- **The inputs of honest forced beliefs at one stage.** For a site `site` of
`who` in the one-packet game, an intended site sourceSite at its projected
view, and the projection `project` of native histories to intended ones, at
stage `n` of the intended sequence `sequence`, the native profiles `profiles`
and the operational steps `steps`:

* `sourceWeight`: at every regular history, the source weight times the
  positive constant `sourceScale` is the intended reach of the projection;
* `fiber`: the operational weights of the regular histories projecting to each
  intended history sum to a common mass;
* `irregular`: irregular histories have at most `ratio n` times the reach of one
  regular history. -/
structure ForcedBeliefInputs (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (profiles : ℕ → ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    {who : Player} (steps : OperationalSteps setup timeouts leaks bounds horizon scheduler sequence
      profiles who)
    (site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite
      who)
    (sourceSite : setup.intendedModel.InformationSite who)
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1)]
    [DecidableEq (setup.intendedModel.InformationHistory who sourceSite.1)]
    (project : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1 → setup.intendedModel.InformationHistory who sourceSite.1)
    (ratio : ℕ → ℝ) (n : ℕ) where
  /-- The site is forced for its owner. -/
  forced : forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
    (initialDistribution
    setup) horizon
    scheduler who site.1
  /-- The intended site is at the projected view. -/
  projected : sourceSite.1 = projectView setup timeouts leaks who site.1
  /-- The constant relating source weights to intended reach. -/
  sourceScale : ℝ
  sourceScale_pos : 0 < sourceScale
  sourceWeight : ∀ history, RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n)
    who
      history.1.trace →
    othersSourceWeight setup timeouts leaks bounds horizon scheduler (sequence n) who
      history.1.trace *
        sourceScale =
      (setup.intendedModel.historyReachWeight (sequence n).strategy (project history).1).toReal
  /-- The common operational mass of the fibers. -/
  fiberMass : ℝ
  fiber : ∀ point, ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler
    (sequence n)
      who history.1.trace ∧ project history = point,
    operationalWeight setup timeouts leaks who (steps.mass n)
      (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) = fiberMass
  /-- Irregular histories carry little reach. -/
  irregular : IrregularReachBound setup timeouts leaks bounds horizon scheduler (sequence n)
    (profiles n) site (ratio n)

variable {setup timeouts leaks bounds horizon scheduler}

section Stage

variable {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
  {profiles : ℕ → ∀ player,
    (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player}
  {who : Player}
  {steps : OperationalSteps setup timeouts leaks bounds horizon scheduler sequence profiles who}
  {site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite who}
  {sourceSite : setup.intendedModel.InformationSite who}
  [Fintype ((onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationHistory
    who
    site.1)]
  [DecidableEq (setup.intendedModel.InformationHistory who sourceSite.1)]
  {project : (onePacketInformation setup timeouts leaks bounds horizon
    scheduler).InformationHistory who
    site.1 → setup.intendedModel.InformationHistory who sourceSite.1}
  {ratio : ℕ → ℝ} {n : ℕ}

/-- The operational weight of a regular history at stage `n`: its operational
weight times the observer's own mass at the site's recall, divided by the
source scale. -/
def ForcedBeliefInputs.projectedOperational
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite project ratio n)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1) : ℝ :=
  operationalWeight setup timeouts leaks who (steps.mass n)
      (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) *
    ownerMass setup timeouts leaks bounds horizon scheduler (profiles n who) past /
      inputs.sourceScale

theorem ForcedBeliefInputs.projectedOperational_nonneg
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite project ratio n)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1) :
    0 ≤ inputs.projectedOperational past history :=
  div_nonneg (mul_nonneg (operationalWeight_nonneg setup timeouts leaks (steps.mass_nonneg n) _)
    (ownerMassFrom_nonneg setup timeouts leaks bounds horizon scheduler _ _ _))
      inputs.sourceScale_pos.le

/-- At a decision site with recall `past`, the factored weight of a regular
history is the intended reach of its projection times its projected
operational weight. -/
theorem ForcedBeliefInputs.factoredWeight_eq
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite project ratio n)
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (decision : site.1 = some (past, view))
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1)
    (regular : RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
      history.1.trace) :
    factoredWeight (timeouts := timeouts) sequence profiles steps n history.1.trace =
      (setup.intendedModel.historyReachWeight (sequence n).strategy (project history).1).toReal *
        inputs.projectedOperational past history := by
  have recalled : ownerRecall setup timeouts leaks who history.1.state = past := by
    apply ownerRecall_eq_of_infoOf setup timeouts leaks (view := view)
    rw [← onePacket_infoOf (timeouts := timeouts) who history.1.trace, history.2, decision]
  unfold factoredWeight ForcedBeliefInputs.projectedOperational
  rw [recalled, ← inputs.sourceWeight history regular]
  field_simp [inputs.sourceScale_pos.ne']

/-- At a decision site, the regular reach at stage `n` is within the uniform
factorization error of the intended reach of the projection times the
projected operational weight. -/
theorem ForcedBeliefInputs.factor_close
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite project ratio n)
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (decision : site.1 = some (past, view))
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1)
    (regular : RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
      history.1.trace) :
    |((onePacketInformation setup timeouts leaks bounds horizon scheduler).historyReachWeight
      (profiles n)
        history.1).toReal -
      (setup.intendedModel.historyReachWeight (sequence n).strategy (project history).1).toReal *
        inputs.projectedOperational past history| ≤
      ((1 + steps.error n) ^ (2 * horizon + 1) - 1) *
        ((setup.intendedModel.historyReachWeight (sequence n).strategy
          (project history).1).toReal * inputs.projectedOperational past
            history) := by
  rw [← inputs.factoredWeight_eq decision history regular]
  exact (onePacketReachFactorization (timeouts := timeouts) steps).2 n history.1.trace regular

open Classical in
/-- The projected operational weights of each fiber sum to the common mass
times the observer's own mass divided by the source scale. -/
theorem ForcedBeliefInputs.fiber_sum
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite project ratio n)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (point : setup.intendedModel.InformationHistory who sourceSite.1) :
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
        history.1.trace ∧ project history = point,
      inputs.projectedOperational past history =
    inputs.fiberMass * ownerMass setup timeouts leaks bounds horizon scheduler
      (profiles n who) past /
      inputs.sourceScale := by
  unfold ForcedBeliefInputs.projectedOperational
  rw [← sum_div, ← sum_mul, inputs.fiber point]

open Classical in
theorem ForcedBeliefInputs.fiberMass_nonneg
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite project ratio n) :
    0 ≤ inputs.fiberMass := by
  obtain ⟨point, _⟩ := sourceSite.2
  rw [← inputs.fiber point]
  exact sum_nonneg fun _ _ => operationalWeight_nonneg setup timeouts leaks (steps.mass_nonneg n) _

open Classical in
/-- **Honest beliefs at one stage.** At a decision site of `who` with recall
`past`, under a Bayes consistent native assessment playing the stage-`n` profile
and a Bayes consistent intended assessment at stage `n`, both at sites of
positive mass, the native belief pushed forward along `project` is within
`projectionErrorBound` of the factorization error, zero, and the irregular
ratio of the intended belief, in `ℓ¹`. -/
theorem ForcedBeliefInputs.sum_abs_projectedBelief_sub_le
    [Fintype (setup.intendedModel.InformationHistory who sourceSite.1)]
    (inputs : ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence profiles
      steps site
      sourceSite project ratio n)
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (decision : site.1 = some (past, view))
    {target : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).BehavioralAssessment}
    {antichain : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).DecisionInformationAntichain}
    {sourceAntichain : setup.intendedModel.DecisionInformationAntichain}
    (played : target.strategy = profiles n)
    (bayes : BehavioralAssessment.IsBayesConsistent _ target antichain)
    (sourceBayes : BehavioralAssessment.IsBayesConsistent _ (sequence n) sourceAntichain)
    (positive : 0 < (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).informationMass
      target.strategy who site)
    (sourcePositive : 0 < setup.intendedModel.informationMass (sequence n).strategy who sourceSite)
    (factorSmall : (1 + steps.error n) ^ (2 * horizon + 1) - 1 < 1) :
    ∑ point, |(((target.belief who site).map project) point).toReal -
        ((sequence n).belief who sourceSite point).toReal| ≤
      projectionErrorBound ((1 + steps.error n) ^ (2 * horizon + 1) - 1) 0
        (Fintype.card ((onePacketInformation setup timeouts leaks bounds horizon
            scheduler).InformationHistory who site.1) * ratio n) := by
  have factorNonneg : 0 ≤ (1 + steps.error n) ^ (2 * horizon + 1) - 1 := by
    have := one_le_pow₀ (n := 2 * horizon + 1)
      (show (1 : ℝ) ≤ 1 + steps.error n by linarith [steps.error_nonneg n])
    linarith
  refine InformationModel.sum_abs_projectedBelief_sub_le bayes sourceBayes positive
    sourcePositive project
    (fun history => RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
      history.1.trace)
    (inputs.projectedOperational past)
    (inputs.fiberMass * ownerMass setup timeouts leaks bounds horizon
      scheduler (profiles n who) past /
      inputs.sourceScale)
    (inputs.projectedOperational_nonneg past)
    (div_nonneg (mul_nonneg inputs.fiberMass_nonneg
      (ownerMassFrom_nonneg setup timeouts leaks bounds horizon scheduler _ _ _))
      inputs.sourceScale_pos.le)
    factorNonneg factorSmall le_rfl (by norm_num) (fun history regular => ?_)
    (fun point => ?_) ?_
  · rw [played]
    exact inputs.factor_close decision history regular
  · rw [inputs.fiber_sum past point, sub_self, abs_zero, zero_mul]
  · rw [played]
    exact inputs.irregular.sum_le

end Stage

section Sequence

variable {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
  {profiles : ℕ → ∀ player,
    (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player}
  {who : Player}
  {steps : OperationalSteps setup timeouts leaks bounds horizon scheduler sequence profiles who}
  {site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite who}
  {sourceSite : setup.intendedModel.InformationSite who}
  [Fintype ((onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationHistory
    who
    site.1)]
  [DecidableEq (setup.intendedModel.InformationHistory who sourceSite.1)]
  {project : (onePacketInformation setup timeouts leaks bounds horizon
    scheduler).InformationHistory who
    site.1 → setup.intendedModel.InformationHistory who sourceSite.1}
  {ratio : ℕ → ℝ}

open Classical in
/-- **Honest forced beliefs.** At a decision site of `who`, along native
assessments playing the native profiles and intended assessments of the
intended sequence, all fully mixed and Bayes consistent, with the inputs at
every stage and a vanishing ratio, the native beliefs pushed forward along
`project` approach the intended beliefs in `ℓ¹`. -/
theorem tendsto_projectedBelief_sub [Fintype (setup.intendedModel.InformationHistory who
      sourceSite.1)]
    (inputs : ∀ n, ForcedBeliefInputs setup timeouts leaks bounds horizon scheduler sequence
      profiles steps
      site sourceSite project ratio n)
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (decision : site.1 = some (past, view))
    {targetSequence : ℕ →
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralAssessment}
    {antichain : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).DecisionInformationAntichain}
    {sourceAntichain : setup.intendedModel.DecisionInformationAntichain}
    (played : ∀ n, (targetSequence n).strategy = profiles n)
    (mixed : ∀ n, (targetSequence n).IsFullyMixed)
    (bayes : ∀ n, BehavioralAssessment.IsBayesConsistent _ (targetSequence n) antichain)
    (sourceMixed : ∀ n, (sequence n).IsFullyMixed)
    (sourceBayes : ∀ n, BehavioralAssessment.IsBayesConsistent _ (sequence n) sourceAntichain)
    (vanishing : Tendsto ratio atTop (nhds 0)) :
    Tendsto (fun n => ∑ point, |((((targetSequence n).belief who site).map project)
        point).toReal - ((sequence n).belief who sourceSite point).toReal|) atTop (nhds 0) :=
  InformationModel.tendsto_sum_abs_projectedBelief_sub bayes sourceBayes
    (fun n => InformationModel.informationMass_pos_of_fullSupport _ _ (mixed n) who site)
    (fun n => InformationModel.informationMass_pos_of_fullSupport _ _ (sourceMixed n) who
      sourceSite)
    project
    (fun n history => RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
      history.1.trace)
    (fun n => (inputs n).projectedOperational past)
    (fun n => (inputs n).fiberMass *
      ownerMass setup timeouts leaks bounds horizon scheduler (profiles n who) past / (inputs
        n).sourceScale)
    (fun n => (inputs n).projectedOperational_nonneg past)
    (fun n => div_nonneg (mul_nonneg (inputs n).fiberMass_nonneg
      (ownerMassFrom_nonneg setup timeouts leaks bounds horizon scheduler _ _ _))
      (inputs n).sourceScale_pos.le)
    (fun n => by
      have := one_le_pow₀ (n := 2 * horizon + 1)
        (show (1 : ℝ) ≤ 1 + steps.error n by linarith [steps.error_nonneg n])
      linarith)
    (fun _ => le_rfl) (onePacketReachFactorization (timeouts := timeouts) steps).1
      tendsto_const_nhds
    (by simpa using vanishing.const_mul (Fintype.card ((onePacketInformation setup timeouts leaks
      bounds horizon scheduler).InformationHistory who site.1) : ℝ))
    (fun n history regular => by
      rw [played n]
      exact (inputs n).factor_close decision history regular)
    (fun n point => by rw [(inputs n).fiber_sum past point, sub_self,
      abs_zero, zero_mul])
    (fun n => by
      rw [played n]
      exact (inputs n).irregular.sum_le)

end Sequence

end Vegas
