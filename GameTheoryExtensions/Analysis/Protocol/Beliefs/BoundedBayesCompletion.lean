module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Beliefs.Perturbation
public import GameTheory.Analysis.Protocol.CounterfactualReach
public import GameTheory.Math.Probability.Convergence
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Consistent beliefs in bounded protocols

A common vanishing mixture with a fully mixed profile assigns each history
a lowest order, the number of actions that have zero prescribed probability.
Normalize by the lowest order at the site. A uniform bound on the number
of moves gives a summable bound on these rescaled weights even for infinite
history fibers. One common tremble sequence therefore gives Bayes limits
at every site.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol Filter
open scoped ENNReal

variable {Player : Type} {E : ExecutionProtocol Player}
  [E.FiniteMovers] (M : InformationModel E)

private def degree (prescribed : ℝ) : Nat :=
  if prescribed = 0 then 1 else 0

private def coefficient (prescribed reference weight : ℝ) : ℝ :=
  if prescribed = 0 then reference else (1 - weight) * prescribed + weight * reference

private theorem factor_choice (prescribed reference weight : ℝ) :
    (1 - weight) * prescribed + weight * reference =
      weight ^ degree prescribed * coefficient prescribed reference weight := by
  by_cases zero : prescribed = 0 <;> simp [degree, coefficient, zero]

private theorem coefficient_nonneg {prescribed reference weight : ℝ}
    (p : 0 ≤ prescribed) (r : 0 ≤ reference) (w : 0 ≤ weight) (small : weight ≤ 1) :
    0 ≤ coefficient prescribed reference weight := by
  unfold coefficient
  split
  · exact r
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr small) p) (mul_nonneg w r)

private theorem coefficient_le_sum {prescribed reference weight : ℝ}
    (p : 0 ≤ prescribed) (r : 0 ≤ reference) (w : 0 ≤ weight) (small : weight ≤ 1) :
    coefficient prescribed reference weight ≤ prescribed + reference := by
  unfold coefficient
  split
  · linarith
  · exact add_le_add (mul_le_of_le_one_left p (by linarith))
      (mul_le_of_le_one_left r small)

variable (profile : ∀ who, M.BehavioralPolicy who) (reference : M.BehavioralAssessment)

/-- The number of realized choices that have zero probability under the
given profile. Chance transitions are already supported by the trace. -/
def unsupportedChoiceCount : ∀ {state}, E.Trace state → Nat
  | _, .start => 0
  | _, .extend (source := prior) parent joint legal _ =>
      unsupportedChoiceCount parent + ∑ who ∈ E.movers prior,
        if M.playerStepProb profile who parent ⟨joint, legal⟩ = 0 then 1 else 0

private def traceCoefficient (weight : ℝ) : ∀ {state}, E.Trace state → ℝ
  | _, .start => 1
  | target, .extend (source := prior) parent joint legal _ =>
      traceCoefficient weight parent *
        (∏ who ∈ E.movers prior,
          coefficient (M.playerStepProb profile who parent ⟨joint, legal⟩)
            (M.playerStepProb reference.strategy who parent ⟨joint, legal⟩) weight) *
        ((E.step prior ⟨joint, legal⟩) target).toReal

private theorem traceCoefficient_nonneg (weight : ℝ) (positive : 0 ≤ weight)
    (small : weight ≤ 1) {state} (trace : E.Trace state) :
    0 ≤ traceCoefficient M profile reference weight trace := by
  induction trace with
  | start => exact zero_le_one
  | extend prior joint legal realized induction =>
      rw [traceCoefficient]
      exact mul_nonneg (mul_nonneg induction (Finset.prod_nonneg (fun _ _ =>
        coefficient_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg positive small)))
        ENNReal.toReal_nonneg

private theorem traceCoefficient_zero_pos (mixed : reference.IsFullyMixed)
    {state} (trace : E.Trace state) : 0 < traceCoefficient M profile reference 0 trace := by
  induction trace with
  | start => exact zero_lt_one
  | @extend before target prior joint legal realized induction =>
      rw [traceCoefficient]
      refine mul_pos (mul_pos induction (Finset.prod_pos ?_)) (pmf_toReal_pos_iff.mpr realized)
      intro who _
      have full : 0 < M.playerStepProb reference.strategy who prior ⟨joint, legal⟩ :=
        pmf_toReal_pos_iff.mpr
          (mixed.support_at_history ⟨before, prior⟩ legal.1 who
            (M.choicesOfLegal prior ⟨joint, legal⟩ who))
      unfold coefficient
      split
      · exact full
      · rename_i nonzero
        have nonneg : 0 ≤ M.playerStepProb profile who prior ⟨joint, legal⟩ :=
          ENNReal.toReal_nonneg
        simpa only [sub_zero, one_mul, zero_mul, add_zero] using
          lt_of_le_of_ne nonneg (Ne.symm nonzero)

private theorem continuous_traceCoefficient {state} (trace : E.Trace state) :
    Continuous (fun weight => traceCoefficient M profile reference weight trace) := by
  induction trace with
  | start => exact continuous_const
  | @extend before target prior joint legal realized induction =>
      simp only [traceCoefficient]
      apply Continuous.mul _ continuous_const
      apply induction.mul
      apply continuous_finsetProd
      intro who _
      unfold coefficient
      split
      · exact continuous_const
      · fun_prop

omit [E.FiniteMovers] in
private theorem mixed_playerStepProb (weight : ℝ) (positive : 0 ≤ weight)
    (small : weight ≤ 1) {state} (trace : E.Trace state)
    (joint : {joint // E.Legal state joint}) (who : Player) :
    M.playerStepProb (reference.perturb profile weight positive small).strategy who trace joint =
      (1 - weight) * M.playerStepProb profile who trace joint +
        weight * M.playerStepProb reference.strategy who trace joint := by
  unfold playerStepProb BehavioralAssessment.perturb
  rw [BehavioralAssessment.ofStrategy_strategy, mix_apply_toReal]
  ring

private theorem historyReachWeight_factor (weight : ℝ) (positive : 0 ≤ weight)
    (small : weight ≤ 1) {state} (trace : E.Trace state) :
    (M.historyReachWeight (reference.perturb profile weight positive small).strategy
      ⟨state, trace⟩).toReal =
      weight ^ unsupportedChoiceCount M profile trace *
        traceCoefficient M profile reference weight trace := by
  induction trace with
  | start =>
      simp [unsupportedChoiceCount, traceCoefficient, historyReachWeight, runBehavioral,
        runBehavioralFrom, Trace.length, ExecutionProtocol.runRandomizedFor_zero,
        ExecutionProtocol.initHistory]
  | @extend before target prior joint legal realized induction =>
      rw [M.historyReachProbability_extend, induction, stepProb,
        M.behavioralJoint_prob_eq_prod]
      change _ = weight ^ (_ + ∑ who ∈ E.movers before,
        degree (M.playerStepProb profile who prior ⟨joint, legal⟩)) * _
      simp_rw [show ∀ who, (((reference.perturb profile weight positive small).strategy who
          (M.infoOf who prior)) (M.choicesOfLegal prior ⟨joint, legal⟩ who)).toReal =
          weight ^ degree (M.playerStepProb profile who prior ⟨joint, legal⟩) *
            coefficient (M.playerStepProb profile who prior ⟨joint, legal⟩)
              (M.playerStepProb reference.strategy who prior ⟨joint, legal⟩) weight from
        fun who => (mixed_playerStepProb M profile reference weight positive small
          prior ⟨joint, legal⟩ who).trans (factor_choice _ _ _)]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, traceCoefficient]
      ring

private theorem traceCoefficient_bound (moves : Nat)
    (moverBound : ∀ state, (E.movers state).card ≤ moves) (weight : ℝ) (positive : 0 ≤ weight)
    (small : weight ≤ 1) {state} (trace : E.Trace state) :
    traceCoefficient M profile reference weight trace ≤
      (2 : ℝ) ^ (moves * trace.length) *
        (M.historyReachWeight (reference.perturb profile (1 / 2) (by norm_num)
          (by norm_num)).strategy ⟨state, trace⟩).toReal := by
  let mid := (reference.perturb profile (1 / 2) (by norm_num) (by norm_num)).strategy
  induction trace with
  | start =>
      simp [traceCoefficient, Trace.length, historyReachWeight, runBehavioral, runBehavioralFrom,
        ExecutionProtocol.runRandomizedFor_zero, ExecutionProtocol.initHistory]
  | @extend before target prior joint legal realized induction =>
      have localBound :
          (∏ who ∈ E.movers before, coefficient (M.playerStepProb profile who prior ⟨joint, legal⟩)
            (M.playerStepProb reference.strategy who prior ⟨joint, legal⟩) weight) ≤
            (2 : ℝ) ^ moves *
              ∏ who ∈ E.movers before, M.playerStepProb mid who prior ⟨joint, legal⟩ := by
        calc
          _ ≤ ∏ who ∈ E.movers before, 2 * M.playerStepProb mid who prior ⟨joint, legal⟩ := by
            apply Finset.prod_le_prod₀
            · intro who _
              exact coefficient_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg positive small
            · intro who _
              have upper := coefficient_le_sum
                (prescribed := M.playerStepProb profile who prior ⟨joint, legal⟩)
                (reference := M.playerStepProb reference.strategy who prior ⟨joint, legal⟩)
                ENNReal.toReal_nonneg ENNReal.toReal_nonneg positive small
              have expanded := mixed_playerStepProb M profile reference (1 / 2) (by norm_num)
                (by norm_num) prior ⟨joint, legal⟩ who
              change M.playerStepProb mid who prior ⟨joint, legal⟩ = _ at expanded
              linarith
          _ = (2 : ℝ) ^ (E.movers before).card *
              ∏ who ∈ E.movers before, M.playerStepProb mid who prior ⟨joint, legal⟩ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (moverBound before))
            (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      have grows : traceCoefficient M profile reference weight
          (Trace.extend prior joint legal realized) ≤
          ((2 : ℝ) ^ (moves * prior.length) *
            (M.historyReachWeight mid ⟨before, prior⟩).toReal) *
          ((2 : ℝ) ^ moves *
            ∏ who ∈ E.movers before, M.playerStepProb mid who prior ⟨joint, legal⟩) *
          ((E.step before ⟨joint, legal⟩) target).toReal := by
        rw [traceCoefficient]
        apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
        exact mul_le_mul induction localBound (Finset.prod_nonneg fun _ _ =>
          coefficient_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg positive small)
          (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      refine grows.trans_eq ?_
      change _ = (2 : ℝ) ^ (moves * (prior.length + 1)) *
        (M.historyReachWeight mid ⟨target, Trace.extend prior joint legal realized⟩).toReal
      rw [M.historyReachProbability_extend, stepProb, M.behavioralJoint_prob_eq_prod,
        Nat.mul_add, Nat.mul_one, pow_add]
      simp only [playerStepProb]
      ring

omit [E.FiniteMovers] in
private def normalizeReal {α : Type*} (weights : α → ℝ)
    (nonneg : ∀ value, 0 ≤ weights value) (summable : Summable weights)
    (positive : 0 < ∑' value, weights value) : PMF α :=
  PMF.normalize (fun value => ENNReal.ofReal (weights value))
    (by
      rw [← ENNReal.ofReal_tsum_of_nonneg nonneg summable]
      exact (ENNReal.ofReal_pos.mpr positive).ne')
    summable.tsum_ofReal_ne_top

omit [E.FiniteMovers] in
private theorem normalizeReal_toReal {α : Type*} (weights : α → ℝ)
    (nonneg : ∀ value, 0 ≤ weights value) (summable : Summable weights)
    (positive : 0 < ∑' value, weights value) (value : α) :
    (normalizeReal weights nonneg summable positive value).toReal =
      weights value / (∑' value, weights value) := by
  rw [normalizeReal, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← ENNReal.ofReal_tsum_of_nonneg nonneg summable, ENNReal.toReal_ofReal (nonneg value),
    ENNReal.toReal_ofReal positive.le, div_eq_mul_inv]

/-- A least-tremble history has the minimum number of unsupported choices
among histories at this information site. -/
def MinimizesUnsupportedChoices (who : Player) (site : M.InformationSite who)
    (history : M.InformationHistory who site.1) : Prop :=
  ∀ other : M.InformationHistory who site.1,
    unsupportedChoiceCount M profile history.1.trace ≤
      unsupportedChoiceCount M profile other.1.trace

private theorem site_belief_limit
    (moves : Nat) (moverBound : ∀ state, (E.movers state).card ≤ moves)
    {horizon : Nat} (bounded : E.BoundedHorizon horizon)
    (mixed : reference.IsFullyMixed) (antichain : M.DecisionInformationAntichain)
    (scale : Nat → ℝ) (positive : ∀ n, 0 < scale n) (small : ∀ n, scale n ≤ 1)
    (vanishing : Tendsto scale atTop (nhds 0))
    (who : Player) (site : M.InformationSite who) :
    ∃ belief : PMF (M.InformationHistory who site.1),
      PMFConvergesPointwise
        (fun n => (M.bayesAssessment
          (reference.perturb profile (scale n) (positive n).le (small n)).strategy
          (reference.perturb_fullyMixed mixed profile (scale n)
            (positive n).le (small n) (positive n)) antichain).belief who site) belief ∧
      (belief.support = {history | MinimizesUnsupportedChoices M profile who site history}) := by
  classical
  let History := M.InformationHistory who site.1
  let rank (history : History) := unsupportedChoiceCount M profile history.1.trace
  have someRank : ∃ grade, ∃ history : History, rank history = grade :=
    ⟨_, Classical.choose site.2, rfl⟩
  let minimum := Nat.find someRank
  obtain ⟨witness, atMinimum⟩ := Nat.find_spec someRank
  have min_le (history : History) : minimum ≤ rank history :=
    Nat.find_min' someRank ⟨history, rfl⟩
  let weights (weight : ℝ) (history : History) :=
    weight ^ (rank history - minimum) *
      traceCoefficient M profile reference weight history.1.trace
  let mid := (reference.perturb profile (1 / 2) (by norm_num) (by norm_num)).strategy
  let bound (history : History) :=
    (2 : ℝ) ^ (moves * horizon) * (M.historyReachWeight mid history.1).toReal
  have summableBound : Summable bound :=
    (ENNReal.summable_toReal (f := fun history : History => M.historyReachWeight mid history.1)
      (ne_of_lt ((M.informationMass_le_one mid who site (antichain who site)).trans_lt
        ENNReal.one_lt_top))).mul_left _
  have nonnegative (weight : ℝ) (nonneg : 0 ≤ weight) (small : weight ≤ 1)
      (history : History) : 0 ≤ weights weight history :=
    mul_nonneg (pow_nonneg nonneg _) (traceCoefficient_nonneg M profile reference weight
      nonneg small history.1.trace)
  have dominated (weight : ℝ) (nonneg : 0 ≤ weight) (small : weight ≤ 1)
      (history : History) : ‖weights weight history‖ ≤ bound history := by
    rw [Real.norm_eq_abs, abs_of_nonneg (nonnegative weight nonneg small history)]
    have length : history.1.trace.length ≤ horizon := by
      rcases history.1 with ⟨state, trace⟩
      cases trace with
      | start => exact Nat.zero_le _
      | extend prior joint legal reached =>
          have short : prior.length < horizon :=
            lt_of_not_ge fun past => legal.1 (bounded _ prior past)
          exact Nat.succ_le_of_lt short
    calc
      weights weight history ≤ traceCoefficient M profile reference weight history.1.trace :=
        mul_le_of_le_one_left
          (traceCoefficient_nonneg M profile reference weight nonneg small history.1.trace)
          (pow_le_one₀ nonneg small)
      _ ≤ _ := (traceCoefficient_bound M profile reference moves moverBound weight nonneg small
        history.1.trace).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ length)) ENNReal.toReal_nonneg)
  have summable (weight : ℝ) (nonneg : 0 ≤ weight) (small : weight ≤ 1) :
      Summable (weights weight) := summableBound.of_norm_bounded (dominated weight nonneg small)
  have limitPositive : 0 < ∑' history : History, weights 0 history := by
    have positive : 0 < weights 0 witness := by
      dsimp only [weights]
      rw [show rank witness = minimum from atMinimum, Nat.sub_self, pow_zero, one_mul]
      exact traceCoefficient_zero_pos M profile reference mixed witness.1.trace
    exact positive.trans_le ((summable 0 (by norm_num) (by norm_num)).le_tsum witness
      (fun history _ => nonnegative 0 (by norm_num) (by norm_num) history))
  let belief := normalizeReal (weights 0) (nonnegative 0 (by norm_num) (by norm_num))
    (summable 0 (by norm_num) (by norm_num)) limitPositive
  refine ⟨belief, pmfConvergesPointwise_iff_toReal.mpr ?_, ?_⟩
  swap
  · ext history
    change history ∈ belief.support ↔ ∀ other : History, rank history ≤ rank other
    rw [← pmf_toReal_pos_iff, show (belief history).toReal =
      weights 0 history / (∑' earlier : History, weights 0 earlier) from
      normalizeReal_toReal _ _ _ _ history]
    have lowest : (∀ other : History, rank history ≤ rank other) ↔ rank history = minimum :=
      ⟨fun compared => le_antisymm (compared witness |>.trans_eq atMinimum) (min_le history),
        fun same other => same.symm ▸ min_le other⟩
    rw [lowest]
    by_cases same : rank history = minimum
    · rw [iff_true_intro same, iff_true]
      apply div_pos _ limitPositive
      dsimp only [weights]
      rw [same, Nat.sub_self, pow_zero, one_mul]
      exact traceCoefficient_zero_pos M profile reference mixed history.1.trace
    · rw [iff_false_intro same]
      have positiveRank : 0 < rank history - minimum :=
        Nat.sub_pos_of_lt (lt_of_le_of_ne (min_le history) (Ne.symm same))
      simp [weights, zero_pow positiveRank.ne']
  have atomLimit (history : History) :
      Tendsto (fun n => weights (scale n) history) atTop (nhds (weights 0 history)) :=
    (((continuous_id.pow (rank history - minimum)).mul
      (continuous_traceCoefficient M profile reference history.1.trace)).tendsto 0).comp vanishing
  have totalLimit := tendsto_tsum_of_dominated_convergence summableBound atomLimit
    (Eventually.of_forall fun n => dominated (scale n) (positive n).le (small n))
  intro history
  rw [show (belief history).toReal =
    weights 0 history / (∑' earlier : History, weights 0 earlier) from
    normalizeReal_toReal _ _ _ _ history]
  apply (atomLimit history).div totalLimit limitPositive.ne' |>.congr'
  apply Eventually.of_forall
  intro n
  let strategy := (reference.perturb profile (scale n) (positive n).le (small n)).strategy
  have factor (visited : History) :
      (M.historyReachWeight strategy visited.1).toReal =
        scale n ^ minimum * weights (scale n) visited := by
    rw [historyReachWeight_factor M profile reference (scale n) (positive n).le (small n)]
    dsimp only [weights]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (min_le visited)]
  have mass :
      (M.informationMass strategy who site).toReal =
        scale n ^ minimum * ∑' visited : History, weights (scale n) visited := by
    calc
      _ = ∑' visited : History, (M.historyReachWeight strategy visited.1).toReal :=
        ENNReal.tsum_toReal_eq (f := fun visited : History =>
          M.historyReachWeight strategy visited.1) (fun _ => PMF.apply_ne_top _ _)
      _ = ∑' visited : History, scale n ^ minimum * weights (scale n) visited :=
        tsum_congr factor
      _ = _ := tsum_mul_left
  have reachable := M.informationMass_pos_of_fullSupport strategy
    (reference.perturb_fullyMixed mixed profile (scale n) (positive n).le (small n)
      (positive n)) who site
  change weights (scale n) history / (∑' visited : History, weights (scale n) visited) =
    (M.bayesBelief strategy who site (antichain who site) reachable history).toReal
  rw [M.bayesBelief_apply, ENNReal.toReal_div, factor history, mass]
  exact (mul_div_mul_left _ _ (pow_pos (positive n) minimum).ne').symm

/-- Every strategy of a bounded protocol with a uniform bound on movers
per step and a fully mixed reference has consistent beliefs. Its Bayes assessments converge
along one common perturbation, including on infinite decision fibers. -/
theorem BehavioralAssessment.exists_consistent_completion_of_bounded
    (moves : Nat) (moverBound : ∀ state, (E.movers state).card ≤ moves)
    {horizon : Nat} (bounded : E.BoundedHorizon horizon)
    (mixed : reference.IsFullyMixed) (antichain : M.DecisionInformationAntichain) :
    ∃ assessment : M.BehavioralAssessment, assessment.strategy = profile ∧
      assessment.IsSequentiallyConsistent antichain ∧
      ∀ who site, (assessment.belief who site).support =
        {history | MinimizesUnsupportedChoices M profile who site history} := by
  let scale (n : Nat) : ℝ := 1 / ((n : ℝ) + 1)
  have positive (n : Nat) : 0 < scale n := by dsimp [scale]; positivity
  have small (n : Nat) : scale n ≤ 1 :=
    by
    dsimp only [scale]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have vanishing : Tendsto scale atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let sequence (n : Nat) :=
    M.bayesAssessment (reference.perturb profile (scale n) (positive n).le (small n)).strategy
      (reference.perturb_fullyMixed mixed profile (scale n)
        (positive n).le (small n) (positive n)) antichain
  have limits (who : Player) (site : M.InformationSite who) :=
    site_belief_limit M profile reference moves moverBound bounded mixed antichain
      scale positive small vanishing who site
  let assessment : M.BehavioralAssessment := ⟨profile, fun who site => (limits who site).choose⟩
  refine ⟨assessment, rfl, ⟨sequence, ?_, ?_⟩, fun who site => (limits who site).choose_spec.2⟩
  · intro n
    exact ⟨bayesAssessment_isFullyMixed _ _ _ _,
      M.bayesAssessment_isBayesConsistent _ _ _⟩
  · exact ⟨fun who site => reference.perturb_strategy_converges profile scale
      (fun n => (positive n).le) small vanishing who site.1,
      fun who site => (limits who site).choose_spec.1⟩

omit [E.FiniteMovers] in
private theorem exists_fullSupportLaw (α : Type*) [Nonempty α] [Countable α] :
    ∃ law : PMF α, FullSupport law := by
  obtain ⟨enumerate, covers⟩ := exists_surjective_nat α
  let weight (n : Nat) : ℝ := (1 / 2) ^ n
  have positive (n : Nat) : 0 < weight n := by dsimp only [weight]; positivity
  have summable : Summable weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have mass : 0 < ∑' n, weight n := (positive 0).trans_le
    (summable.le_tsum 0 (fun n _ => (positive n).le))
  let indexLaw := normalizeReal weight (fun n => (positive n).le) summable mass
  refine ⟨indexLaw.map enumerate, ?_⟩
  intro value
  obtain ⟨index, rfl⟩ := covers value
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨index, ?_, rfl⟩
  rw [pmf_toReal_pos_iff.symm, show (indexLaw index).toReal = _ from
    normalizeReal_toReal _ _ _ _ index]
  exact div_pos (positive index) mass

/-- Countable legal menus supply a fully mixed reference on their own.
No finiteness of the histories or information fibers is required. -/
theorem BehavioralAssessment.exists_consistent_completion_of_countable_menus
    [∀ who info, Countable (M.Choice who info)]
    (moves : Nat) (moverBound : ∀ state, (E.movers state).card ≤ moves)
    {horizon : Nat} (bounded : E.BoundedHorizon horizon)
    (antichain : M.DecisionInformationAntichain) :
    ∃ assessment : M.BehavioralAssessment, assessment.strategy = profile ∧
      assessment.IsSequentiallyConsistent antichain ∧
      ∀ who site, (assessment.belief who site).support =
        {history | MinimizesUnsupportedChoices M profile who site history} := by
  have laws (who : Player) (info : M.InfoState who) :
      ∃ law : PMF (M.Choice who info), FullSupport law := by
    let : Nonempty (M.Choice who info) := ⟨(profile who info).support_nonempty.choose⟩
    exact exists_fullSupportLaw _
  let reference := BehavioralAssessment.ofStrategy (fun who info => (laws who info).choose)
  exact BehavioralAssessment.exists_consistent_completion_of_bounded M profile reference
    moves moverBound bounded (fun who site => (laws who site.1).choose_spec) antichain

/-- Full mixing in an ordinary PMF cannot assign positive mass to an
uncountable legal menu at a reachable decision site. -/
theorem BehavioralAssessment.IsSequentiallyConsistent.countable_choice
    {assessment : M.BehavioralAssessment} {antichain : M.DecisionInformationAntichain}
    (consistent : assessment.IsSequentiallyConsistent antichain)
    (who : Player) (site : M.InformationSite who) : Countable (M.Choice who site.1) := by
  obtain ⟨sequence, approximates, _⟩ := consistent
  have support : ((sequence 0).strategy who site.1).support = Set.univ :=
    Set.eq_univ_of_forall ((approximates 0).1 who site)
  exact Set.countable_univ_iff.mp (support ▸ PMF.support_countable _)

end GameTheory.Protocol.InformationModel
