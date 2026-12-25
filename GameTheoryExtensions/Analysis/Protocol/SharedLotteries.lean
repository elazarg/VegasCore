module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.ComponentCompletion
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Sites that share a lottery

At some decision sites of a game the player only picks one of finitely many ways to
act, and each way is a fixed law over the site's choices. Sites with a common key use
one lottery over the ways, so the lottery reveals nothing but the key. At every other
site the player is free.

Such a game has a consistent assessment in which every free site is optimal and no
other way is better for a key: a way that is at least as good as the shared lottery at
every site of the key is not better at any of them
(`GameTheory.Protocol.InformationModel.exists_shared_lottery_completion`). The
assessment is a limit of fully mixed ones that share lotteries in the same way.
-/

noncomputable section

namespace GameTheory.Protocol

namespace InformationModel

open ExecutionProtocol Math.Probability Filter

/-- A mixture that gives weight to a fully supported law is fully supported. -/
theorem _root_.GameTheory.Math.Probability.FullSupport.mix {α : Type*} {first : PMF α}
    (full : FullSupport first) (second : PMF α) {weight : ℝ} (positive : 0 < weight)
    (small : weight ≤ 1) : FullSupport (mix weight positive.le small first second) := by
  intro value
  rw [PMF.mem_support_iff, mix_apply]
  exact (add_pos_of_pos_of_nonneg (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr positive).ne'
    ((PMF.mem_support_iff _ _).mp (full value))) zero_le).ne'

variable {ι : Type*} [DecidableEq ι] {E : ExecutionProtocol ι} [E.FiniteMovers]
  {N : InformationModel E} [∀ i, DecidableEq (N.InfoState i)]

/-- What the player gains at a site by using another law there once. -/
def BehavioralAssessment.gain (assessment : N.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) (law : PMF (N.Choice i site.1)) : ℝ :=
  (assessment.continuationContext ends site (payoff i)).value
      ((assessment.strategy i).withLaw site.1 law) -
    (assessment.continuationContext ends site (payoff i)).value (assessment.strategy i)

/-- Gains are continuous in the assessment and in the law. -/
theorem BehavioralAssessmentConvergesPointwise.gain [Finite E.History]
    {sequence : ℕ → N.BehavioralAssessment} {limit : N.BehavioralAssessment}
    (converges : BehavioralAssessmentConvergesPointwise sequence limit)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) {laws : ℕ → PMF (N.Choice i site.1)}
    {law : PMF (N.Choice i site.1)} (lawsConverge : PMFConvergesPointwise laws law) :
    Tendsto (fun n => (sequence n).gain ends payoff site (laws n)) atTop
      (nhds (limit.gain ends payoff site law)) := by
  let _ : Fintype E.History := Fintype.ofFinite _
  let total : ℝ := ∑ history : E.History, |payoff i history|
  have bounded (history : E.History) : |payoff i history| ≤ total :=
    Finset.single_le_sum (fun other _ => abs_nonneg (payoff i other)) (Finset.mem_univ history)
  have value (replacement : ℕ → N.BehavioralPolicy i) (target : N.BehavioralPolicy i)
      (replaced : ∀ decision : N.InformationSite i,
        PMFConvergesPointwise (fun n => replacement n decision.1) (target decision.1)) :=
    N.continuationContext_value_tendsto_of_bounded_terminal ends
      (fun j decision => converges.strategy j decision) i site (converges.belief i site)
      replaced (payoff i) total ((abs_nonneg _).trans (bounded E.initHistory))
      (fun final _ => bounded final)
  refine (value _ _ fun decision => ?_).sub (value _ _ (converges.strategy i))
  by_cases same : decision = site
  · subst decision
    simpa only [BehavioralPolicy.withLaw_self] using lawsConverge
  · have different : decision.1 ≠ site.1 := fun equal => same (Subtype.ext equal)
    simpa only [BehavioralPolicy.withLaw_of_ne _ _ _ different] using
      converges.strategy i decision

section Completion

variable {ι : Type*} [Finite ι] [DecidableEq ι] {E : ExecutionProtocol ι} [E.FiniteMovers]
  (N : InformationModel E) [Finite E.History] [∀ i, DecidableEq (N.InfoState i)]

/-- **Completion with shared lotteries.** `shared` gives the key of a site, or `none`
if the player is free there. `component n` are fully supported laws of the ways, which
converge pointwise. -/
theorem exists_shared_lottery_completion (remembers : N.DecisionRecall)
    (fallback : (i : ι) → N.Policy i) (ends : E.WellFoundedHistories)
    (payoff : ι → E.History → ℝ) {Key Way : Type*} [Finite Way] [Nonempty Way]
    (shared : ∀ i, N.InfoState i → Option Key)
    (component : ℕ → ∀ i info, Way → PMF (N.Choice i info))
    (limitComponent : ∀ i info, Way → PMF (N.Choice i info))
    (full : ∀ n i info, (shared i info).isSome → ∀ way, FullSupport (component n i info way))
    (tends : ∀ i info, (shared i info).isSome → ∀ way,
      PMFConvergesPointwise (fun n => component n i info way) (limitComponent i info way)) :
    ∃ (index : ℕ → ℕ) (lotteries : ℕ → Key → PMF Way) (lottery : Key → PMF Way)
      (sequence : ℕ → N.BehavioralAssessment) (limit : N.BehavioralAssessment),
      StrictMono index ∧ (∀ n, (sequence n).IsFullyMixed) ∧
      (∀ n, BehavioralAssessment.IsBayesConsistent N (sequence n)
        remembers.decisionInformationAntichain) ∧
      BehavioralAssessmentConvergesPointwise sequence limit ∧
      limit.IsSequentiallyConsistent remembers.decisionInformationAntichain ∧
      (∀ key, PMFConvergesPointwise (fun n => lotteries n key) (lottery key)) ∧
      (∀ n i (site : N.InformationSite i) key, shared i site.1 = some key →
        (sequence n).strategy i site.1 =
          (lotteries n key).bind (component (index n) i site.1)) ∧
      (∀ i (site : N.InformationSite i) key, shared i site.1 = some key →
        limit.strategy i site.1 = (lottery key).bind (limitComponent i site.1)) ∧
      (∀ i (site : N.InformationSite i), shared i site.1 = none → ∀ choice,
        limit.gain ends payoff site (PMF.pure choice) ≤ 0) ∧
      ∀ key way,
        (∀ i (site : N.InformationSite i), shared i site.1 = some key →
          0 ≤ limit.gain ends payoff site (limitComponent i site.1 way)) →
        ∀ i (site : N.InformationSite i), shared i site.1 = some key →
          limit.gain ends payoff site (limitComponent i site.1 way) ≤ 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite _
  let _ : Fintype E.History := Fintype.ofFinite _
  let Agent := N.InformationAgent N.playedInformation
  let _ (agent : Agent) : Finite (N.Choice agent.1 agent.2.1) :=
    N.finite_choice_of_played agent.2.2
  let _ (agent : Agent) : Fintype (N.Choice agent.1 agent.2.1) := Fintype.ofFinite _
  have inhabited (agent : Agent) : Nonempty (N.Choice agent.1 agent.2.1) :=
    N.nonempty_choice_of_played agent.2.2
  let Part := (Σ agent : Agent, N.Choice agent.1 agent.2.1) ⊕ Way
  let group (agent : Agent) : Agent ⊕ Key := (shared agent.1 agent.2.1).elim (.inl agent) .inr
  let choiceOf (agent : Agent) : Part → N.Choice agent.1 agent.2.1
    | .inl chosen => if same : chosen.1 = agent then same ▸ chosen.2 else Classical.arbitrary _
    | .inr _ => Classical.arbitrary _
  let wayOf : Part → Way
    | .inl _ => Classical.arbitrary _
    | .inr way => way
  let weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have positive (n : ℕ) : 0 < weight n := by dsimp only [weight]; positivity
  have small (n : ℕ) : weight n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have vanishes : Tendsto weight atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let law (n : ℕ) (agent : Agent) (part : Part) : PMF (N.Choice agent.1 agent.2.1) :=
    if (shared agent.1 agent.2.1).isSome then component n agent.1 agent.2.1 (wayOf part) else
      mix (weight n) (positive n).le (small n) (uniformLaw _)
        (PMF.pure (choiceOf agent part))
  let limitLaw (agent : Agent) (part : Part) : PMF (N.Choice agent.1 agent.2.1) :=
    if (shared agent.1 agent.2.1).isSome then limitComponent agent.1 agent.2.1 (wayOf part) else
      PMF.pure (choiceOf agent part)
  have lawFull (n : ℕ) (agent : Agent) (part : Part) : FullSupport (law n agent part) := by
    dsimp only [law]
    split_ifs with keyed
    · exact full n _ _ keyed _
    · exact FullSupport.mix mem_support_uniformLaw _ (positive n) (small n)
  have lawTends (agent : Agent) (part : Part) :
      PMFConvergesPointwise (fun n => law n agent part) (limitLaw agent part) := by
    dsimp only [law, limitLaw]
    split_ifs with keyed
    · exact tends _ _ keyed _
    · exact pmfConvergesPointwise_mix_zero weight _ small vanishes _ _
  obtain ⟨weights, sequence, limit, index, played, mixed, bayes, increasing, converges,
      consistent, optimal, _⟩ :=
    N.exists_consistent_completion_with_shared_mixture_weights remembers fallback ends payoff
      (WeightGroup := Set.range group) (fun agent => ⟨group agent, agent, rfl⟩)
      (Part := fun _ => Part) law lawFull
  obtain ⟨limitWeights, inner, innerIncreasing, weightsConverge⟩ :=
    exists_subseq_pmfConvergesPointwise_pi fun n => weights (index n)
  let lotteryOf (laws : Set.range group → PMF Part) (key : Key) : PMF Way :=
    if used : .inr key ∈ Set.range group then (laws ⟨.inr key, used⟩).map wayOf
    else PMF.pure (Classical.arbitrary _)
  have at' (n : ℕ) (agent : Agent) : (sequence n).strategy agent.1 agent.2.1 =
      (weights n ⟨group agent, agent, rfl⟩).bind (law n agent) := by
    rw [played]
    exact N.agentBehavior_at N.playedInformation fallback _ agent
  have groupOf {agent : Agent} {key : Key} (keyed : shared agent.1 agent.2.1 = some key) :
      group agent = .inr key := by simp only [group, keyed, Option.elim_some]
  have mixture {agent : Agent} {key : Key} (keyed : shared agent.1 agent.2.1 = some key)
      (laws : Set.range group → PMF Part)
      (kernel : ∀ i info, Way → PMF (N.Choice i info)) :
      (laws ⟨group agent, agent, rfl⟩).bind
          (fun part => kernel agent.1 agent.2.1 (wayOf part)) =
        (lotteryOf laws key).bind (kernel agent.1 agent.2.1) := by
    have used : .inr key ∈ Set.range group := ⟨agent, groupOf keyed⟩
    have same : (⟨group agent, agent, rfl⟩ : Set.range group) = ⟨.inr key, used⟩ :=
      Subtype.ext (groupOf keyed)
    simp only [lotteryOf, used, ↓reduceDIte, PMF.bind_map, same]
    rfl
  have converges' := fun (i : ι) (site : N.InformationSite i) =>
    (converges.strategy i site).subseq innerIncreasing
  have limitAt (i : ι) (site : N.InformationSite i) : limit.strategy i site.1 =
      (limitWeights ⟨group (N.agentAt site), N.agentAt site, rfl⟩).bind
        (limitLaw (N.agentAt site)) := by
    refine (converges' i site).unique ?_
    have joined := (weightsConverge ⟨group (N.agentAt site), N.agentAt site, rfl⟩).bind
      (kernel := fun n => law (index (inner n)) (N.agentAt site))
      fun part => (lawTends (N.agentAt site) part).subseq (increasing.comp innerIncreasing)
    exact (funext fun n => at' (index (inner n)) (N.agentAt site)) ▸ joined
  have total (block : Set.range group) (part : Part) :
      ∑ agent ∈ Finset.univ.filter (fun agent : Agent => (⟨group agent, agent, rfl⟩ :
          Set.range group) = block),
        (if decision : N.IsDecisionInfo agent.1 agent.2.1 then
          limit.gain ends payoff ⟨agent.2.1, decision⟩ (limitLaw agent part) else 0) ≤ 0 := by
    refine le_of_tendsto' (x := atTop) ?_
      fun n => optimal (index n) (fun _ => PMF.pure part) block
    refine tendsto_finsetSum _ fun agent _ => ?_
    by_cases decision : N.IsDecisionInfo agent.1 agent.2.1
    · simp only [decision, ↓reduceDIte, PMF.pure_bind]
      exact converges.gain ends payoff ⟨agent.2.1, decision⟩
        ((lawTends agent part).subseq increasing)
    · simp only [decision, ↓reduceDIte]
      exact tendsto_const_nhds
  refine ⟨index ∘ inner, fun n => lotteryOf (weights (index (inner n))), lotteryOf limitWeights,
    fun n => sequence (index (inner n)), limit, increasing.comp innerIncreasing,
    fun n => mixed _, fun n => bayes _,
    ⟨converges', fun i site => (converges.belief i site).subseq innerIncreasing⟩, consistent,
    fun key => ?_, fun n i site key keyed => ?_, fun i site key keyed => ?_,
    fun i site unkeyed choice => ?_, fun key way better i site keyed => ?_⟩
  · dsimp only [lotteryOf]
    split_ifs with used
    · exact (weightsConverge _).map _
    · exact pmfConvergesPointwise_const _
  · refine (at' _ (N.agentAt site)).trans
      (Eq.trans ?_ (mixture (agent := N.agentAt site) keyed _ _))
    exact congrArg _ (funext fun part =>
      ite_eq_left (Option.isSome_iff_exists.mpr ⟨key, keyed⟩))
  · refine (limitAt i site).trans (Eq.trans ?_ (mixture (agent := N.agentAt site) keyed _ _))
    exact congrArg _ (funext fun part =>
      ite_eq_left (Option.isSome_iff_exists.mpr ⟨key, keyed⟩))
  · have sum := total ⟨group (N.agentAt site), N.agentAt site, rfl⟩ (.inl ⟨N.agentAt site, choice⟩)
    have own (agent : Agent) (same : (⟨group agent, agent, rfl⟩ : Set.range group) =
        ⟨group (N.agentAt site), N.agentAt site, rfl⟩) : agent = N.agentAt site := by
      have same := congrArg Subtype.val same
      have mine : group (N.agentAt site) = .inl (N.agentAt site) := by
        exact congrArg (fun found : Option Key => found.elim (Sum.inl (N.agentAt site)) .inr)
          unkeyed
      replace same : group agent = .inl (N.agentAt site) := same.trans mine
      dsimp only [group] at same
      cases found : shared agent.1 agent.2.1 with
      | none =>
          rw [found] at same
          exact Sum.inl.inj same
      | some key =>
          rw [found] at same
          cases same
    rw [show (Finset.univ.filter fun agent : Agent => (⟨group agent, agent, rfl⟩ :
        Set.range group) = ⟨group (N.agentAt site), N.agentAt site, rfl⟩) = {N.agentAt site} from
      Finset.ext fun agent => by
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun inside => own agent inside.2, fun same => same ▸ ⟨Finset.mem_univ _, rfl⟩⟩,
      Finset.sum_singleton] at sum
    have decision : N.IsDecisionInfo (N.agentAt site).1 (N.agentAt site).2.1 := site.2
    rw [dite_eq_left decision] at sum
    have chosen : limitLaw (N.agentAt site) (.inl ⟨N.agentAt site, choice⟩) = PMF.pure choice := by
      dsimp only [limitLaw]
      rw [ite_eq_right (Option.not_isSome_iff_eq_none.mpr unkeyed)]
      simp only [choiceOf, ↓reduceDIte]
    rw [chosen] at sum
    exact sum
  · have used : .inr key ∈ Set.range group :=
      ⟨N.agentAt site, groupOf (agent := N.agentAt site) keyed⟩
    have sum := total ⟨.inr key, used⟩ (.inr way)
    have member (agent : Agent) (inside : agent ∈ Finset.univ.filter fun agent : Agent =>
        (⟨group agent, agent, rfl⟩ : Set.range group) = ⟨.inr key, used⟩) :
        shared agent.1 agent.2.1 = some key := by
      have same : group agent = .inr key := congrArg Subtype.val (Finset.mem_filter.mp inside).2
      dsimp only [group] at same
      cases found : shared agent.1 agent.2.1 with
      | none =>
          rw [found] at same
          cases same
      | some other =>
          rw [found] at same
          exact congrArg some (Sum.inr.inj same)
    have single := (Finset.single_le_sum (fun agent inside => ?_) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ (N.agentAt site),
        Subtype.ext (groupOf (agent := N.agentAt site) keyed)⟩)).trans sum
    · have decision : N.IsDecisionInfo (N.agentAt site).1 (N.agentAt site).2.1 := site.2
      rw [dite_eq_left decision] at single
      have chosen : limitLaw (N.agentAt site) (.inr way) = limitComponent i site.1 way :=
        ite_eq_left (Option.isSome_iff_exists.mpr ⟨key, keyed⟩)
      rw [chosen] at single
      exact single
    · split_ifs with decision
      · have keyed' := member agent inside
        have chosen : limitLaw agent (.inr way) = limitComponent agent.1 agent.2.1 way :=
          ite_eq_left (Option.isSome_iff_exists.mpr ⟨key, keyed'⟩)
        rw [chosen]
        exact better agent.1 ⟨agent.2.1, decision⟩ keyed'
      · exact le_rfl

end Completion

end InformationModel

end GameTheory.Protocol
