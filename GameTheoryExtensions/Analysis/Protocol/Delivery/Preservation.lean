module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Equilibrium
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash

@[expose] public section

/-! # Sequential equilibria survive delivery

A sequential equilibrium of a program gives one of the delivered game, in which players
send at their first opportunity, choose their other ways by lotteries that depend on
their keys, and carry the choices of the program
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_sequentialEquilibrium`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability Filter
open scoped ENNReal

/-- A positive number below finitely many positive bounds. -/
private theorem exists_pos_le {α : Type*} [Finite α] [Nonempty α] (bound : α → ℝ≥0∞)
    (positive : ∀ a, bound a ≠ 0) {cap : ℝ} (capPositive : 0 < cap) :
    ∃ weight : ℝ, 0 < weight ∧ weight ≤ cap ∧ ∀ a, ENNReal.ofReal weight ≤ bound a := by
  obtain ⟨least, isLeast⟩ := Finite.exists_min bound
  have finite : min (bound least) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have nonzero : min (bound least) 1 ≠ 0 := by
    rcases min_choice (bound least) 1 with same | same <;> rw [same]
    · exact positive least
    · exact one_ne_zero
  refine ⟨min cap (min (bound least) 1).toReal,
    lt_min capPositive (ENNReal.toReal_pos nonzero finite), min_le_left _ _, fun a => ?_⟩
  calc _ ≤ ENNReal.ofReal (min (bound least) 1).toReal :=
        ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = min (bound least) 1 := ENNReal.ofReal_toReal finite
    _ ≤ _ := (min_le_left _ _).trans (isLeast a)

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}

omit [T.FiniteMovers] in
/-- At a turn the player has a decision. -/
theorem Laws.isDecisionInfo' (laws : D.Laws) {i : ι} {info : N.InfoState i}
    (own : D.Own i info) : N.IsDecisionInfo i info := by
  obtain ⟨h, x, d, acts, rfl⟩ := own
  obtain ⟨going, active, _⟩ := laws.acting acts
  obtain ⟨site, same⟩ := N.exists_informationSite_of_active i h going active
  rw [← same]
  exact site.2

omit [DecidableEq ι] [T.FiniteMovers] [E.FiniteMovers] in
/-- Fully mixed lotteries and programs carry every choice that is not stray. -/
theorem mem_carry_support {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF D.Way}
    {i : ι} {info : N.InfoState i} (full : FullSupport (lottery (D.key i info)))
    (mixed : FullSupport (program i (D.view i info))) {choice : N.Choice i info}
    (regular : ¬ D.Stray i info choice) : choice ∈ (D.carry program lottery i info).support := by
  obtain ⟨way, carried, same⟩ : ∃ way carried, D.play i info way carried = choice := by
    simpa only [Stray, not_forall, not_not] using regular
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨way, full way,
    (PMF.mem_support_map_iff _ _ _).mpr ⟨carried, mixed carried, same⟩⟩

/-- With fully mixed play, every regular place is reached. -/
theorem Laws.chainLaw_ne_zero [Finite E.History] (laws : D.Laws)
    {program : (i : ι) → M.BehavioralPolicy i}
    (mixed : ∀ i (site : M.InformationSite i), FullSupport (program i site.1))
    {lottery : D.Key → PMF D.Way} (full : ∀ key, FullSupport (lottery key)) {h : E.History}
    {place : T.History × D.Record} (placed : D.place h = some place) :
    D.chainLaw program lottery h.trace.length (some place) ≠ 0 := by
  classical
  let _ : Fintype E.History := Fintype.ofFinite _
  have positive : (0 : ℝ) < 1 / 2 := by norm_num
  have small : (1 / 2 : ℝ) < 1 := by norm_num
  let even (i : ι) (info : N.InfoState i) (finite : Finite (N.Choice i info)) :
      PMF (N.Choice i info) :=
    let _ := Fintype.ofFinite (N.Choice i info)
    let _ : Nonempty (N.Choice i info) := (D.carry program lottery i info).support_nonempty.nonempty
    uniformLaw (N.Choice i info)
  let base (i : ι) (info : N.InfoState i) : PMF (N.Choice i info) :=
    if D.Own i info then D.carry program lottery i info
    else if finite : Finite (N.Choice i info) then even i info finite
    else D.carry program lottery i info
  let profile : (i : ι) → N.BehavioralPolicy i := fun i info =>
    D.tremble (1 / 2) positive.le small.le i info (base i info)
  have trembles : D.Trembles (1 / 2) positive.le small.le profile program lottery :=
    fun i info own => congrArg (D.tremble (1 / 2) positive.le small.le i info)
      (show base i info = D.carry program lottery i info from ite_eq_left own)
  have fully : ∀ i (site : N.InformationSite i), FullSupport (profile i site.1) := by
    intro i site
    have finite : Finite (N.Choice i site.1) :=
      N.finite_choice_of_played (N.site_mem_playedInformation site)
    refine tremble_fullSupport positive small fun choice regular => ?_
    by_cases own : D.Own i site.1
    · rw [show base i site.1 = D.carry program lottery i site.1 from ite_eq_left own]
      exact mem_carry_support (full _) (mixed i ⟨_, laws.isDecisionInfo own⟩) regular
    · rw [show base i site.1 = even i site.1 finite from
        (ite_eq_right own).trans (dite_eq_left finite)]
      exact @mem_support_uniformLaw _ (_) (_) _
  have reached : h ∈ (N.runBehavioral profile h.trace.length).support :=
    (PMF.mem_support_iff _ _).mpr (N.historyReachWeight_pos_of_fullSupport profile fully h).ne'
  have here : some place ∈ (D.placeLaw profile h.trace.length).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨h, reached, placed⟩
  exact fun zero => here (nonpos_iff_eq_zero.mp
    ((laws.placeLaw_le trembles h.trace.length place).trans_eq zero))

omit [T.FiniteMovers] in
/-- A turn is reached at least as often as any one of its places. -/
theorem Laws.placeLaw_le_mass (laws : D.Laws) {assessment : N.BehavioralAssessment}
    {antichain : N.DecisionInformationAntichain}
    (bayes : BehavioralAssessment.IsBayesConsistent N assessment antichain) {horizon : ℕ}
    (bounded : E.BoundedHorizon horizon) {i : ι} {site : N.InformationSite i}
    (reached : 0 < N.informationMass assessment.strategy i site)
    {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
    (here : N.infoOf i h.trace = site.1) :
    D.placeLaw assessment.strategy h.trace.length (some (x, d)) ≤
      N.informationMass assessment.strategy i site := by
  calc _ ≤ D.visits assessment.strategy horizon (x, d) := by
        refine Finset.single_le_sum
          (f := fun n => D.placeLaw assessment.strategy n (some (x, d)))
          (fun _ _ => zero_le) (Finset.mem_range.mpr (not_le.mp fun beyond => ?_))
        exact (laws.acting acts).1 (bounded _ h.trace beyond)
    _ = D.placeBelief assessment site (some (x, d)) *
          N.informationMass assessment.strategy i site :=
        (laws.placeBelief_mul_mass bayes bounded reached acts here rfl acts.2 rfl).symm
    _ ≤ _ := mul_le_of_le_one_left' (PMF.coe_le_one _ _)

variable [Finite ι] [Finite T.History] [Finite E.History] [Finite D.Way] [Nonempty D.Way]

/-- **Sequential equilibria survive delivery.** -/
theorem Laws.exists_sequentialEquilibrium (laws : D.Laws) {payoff : ι → T.History → ℝ}
    {payoff' : ι → E.History → ℝ} {floor : ι → ℝ} (stakes : D.Stakes payoff payoff' floor)
    (remembers : M.DecisionRecall) (remembers' : N.DecisionRecall)
    (fallback : (i : ι) → N.Policy i) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) {source : M.BehavioralAssessment}
    (equilibrium : source.IsSequentialEquilibrium remembers.decisionInformationAntichain ends
      payoff) :
    ∃ (target : N.BehavioralAssessment) (lottery : D.Key → PMF D.Way)
      (hidden : D.Key → PMF D.Record), D.Follows laws source target lottery hidden ∧
      target.IsSequentialEquilibrium remembers'.decisionInformationAntichain ends' payoff' := by
  classical
  let _ : Fintype E.History := Fintype.ofFinite _
  let _ : Fintype D.Way := Fintype.ofFinite _
  obtain ⟨horizon, _, bounded⟩ := E.exists_pos_boundedHorizon
  obtain ⟨⟨programs, regular, tends⟩, optimal⟩ :=
    (source.isSequentialEquilibrium_iff_locallyOptimal M remembers ends payoff).mp equilibrium
  let even : PMF D.Way := uniformLaw D.Way
  let part (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have partPositive (n : ℕ) : 0 < part n := by dsimp only [part]; positivity
  have partSmall (n : ℕ) : part n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have partVanishes : Tendsto part atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let share (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / 2) * ENNReal.ofReal (part n)
  let bound (n : ℕ) (h : E.History) : ℝ≥0∞ := (D.place h).elim 1 fun place =>
    ENNReal.ofReal (part n) * (share n ^ h.trace.length *
      D.chainLaw (programs n).strategy (fun _ => even) h.trace.length (some place))
  have boundPositive (n : ℕ) (h : E.History) : bound n h ≠ 0 := by
    cases placed : D.place h with
    | none => simp [bound, placed]
    | some place =>
        simp only [bound, placed, Option.elim_some]
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr (partPositive n)).ne'
          (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
            (ENNReal.ofReal_pos.mpr (partPositive n)).ne'))
            (laws.chainLaw_ne_zero (regular n).1 (fun _ => mem_support_uniformLaw) placed))
  have _ : Nonempty E.History := ⟨E.initHistory⟩
  choose weight positive small below using fun n =>
    exists_pos_le (bound n) (boundPositive n) (cap := min (1 / 2) (part n))
      (lt_min (by norm_num) (partPositive n))
  have half (n : ℕ) : weight n ≤ 1 / 2 := (small n).trans (min_le_left _ _)
  have lessThanOne (n : ℕ) : weight n < 1 := (half n).trans_lt (by norm_num)
  have vanishes : Tendsto weight atTop (nhds 0) :=
    squeeze_zero (fun n => (positive n).le) (fun n => (small n).trans (min_le_right _ _))
      partVanishes
  let first (key : D.Key) (way : D.Way) : D.Way := (D.prompt key).getD way
  let ways (n : ℕ) (law : PMF D.Way) : PMF D.Way :=
    mix (part n) (partPositive n).le (partSmall n) even law
  let component (n : ℕ) (i : ι) (info : N.InfoState i) (way : D.Way) : PMF (N.Choice i info) :=
    D.tremble (weight n) (positive n).le (lessThanOne n).le i info
      ((ways n (PMF.pure (first (D.key i info) way))).bind fun way =>
        ((programs n).strategy i (D.view i info)).map (D.play i info way))
  let limitComponent (i : ι) (info : N.InfoState i) (way : D.Way) : PMF (N.Choice i info) :=
    (source.strategy i (D.view i info)).map (D.play i info (first (D.key i info) way))
  let shared (i : ι) (info : N.InfoState i) : Option D.Key :=
    if D.Own i info then some (D.key i info) else none
  have shared_iff (i : ι) (info : N.InfoState i) (key : D.Key) :
      shared i info = some key ↔ D.Own i info ∧ D.key i info = key := by
    by_cases own : D.Own i info <;> simp [shared, own]
  have own_of_isSome {i : ι} {info : N.InfoState i} (some' : (shared i info).isSome) :
      D.Own i info := by
    by_contra other
    simp [shared, other] at some'
  obtain ⟨index, lotteries, lottery, sequence, target, increasing, mixed, bayes, converges,
      consistent, _, plays, follows, free, undominated⟩ :=
    N.exists_shared_lottery_completion remembers' fallback ends' payoff' shared
      (fun n _ => component n) limitComponent
      (fun n _ i info own way => by
        have _ : Finite (N.Choice i info) := N.finite_choice_of_played
          (N.site_mem_playedInformation ⟨info, laws.isDecisionInfo' (own_of_isSome own)⟩)
        refine tremble_fullSupport (positive n) (lessThanOne n) fun choice regular' => ?_
        refine mem_carry_support (lottery := fun key => ways n (PMF.pure (first key way)))
          (FullSupport.mix mem_support_uniformLaw _ (partPositive n) (partSmall n))
          ((regular n).1 i ⟨_, laws.isDecisionInfo (own_of_isSome own)⟩) regular')
      (fun _ _ _ _ _ _ _ _ => pmfConvergesPointwise_const _)
      (fun _ i info own way => by
        refine tremble_converges _ _ vanishes ?_
        have drawn := (pmfConvergesPointwise_mix_zero part (fun n => (partPositive n).le) partSmall
          partVanishes even (PMF.pure (first (D.key i info) way))).bind fun way =>
            (tends.strategy i ⟨_, laws.isDecisionInfo (own_of_isSome own)⟩).map
              (D.play i info way)
        rwa [PMF.pure_bind] at drawn)
  let drawn (n : ℕ) (key : D.Key) : PMF D.Way := ways (index n) ((lotteries n key).map (first key))
  have trembles (n : ℕ) : D.Trembles (weight (index n)) (positive (index n)).le
      (lessThanOne (index n)).le (sequence n).strategy (programs (index n)).strategy (drawn n) := by
    intro i info own
    rw [plays n i ⟨info, laws.isDecisionInfo' own⟩ (D.key i info)
      ((shared_iff i info _).mpr ⟨own, rfl⟩), bind_tremble]
    refine congrArg (D.tremble _ _ _ i info) ?_
    rw [← PMF.bind_bind, carry]
    refine congrArg (fun law : PMF D.Way => law.bind _) ?_
    calc _ = ((lotteries n (D.key i info)).map (first (D.key i info))).bind fun way =>
          ways (index n) (PMF.pure way) := (PMF.bind_map _ _ _).symm
      _ = _ := bind_mix_pure _ _ _ _ _
  have rare (n : ℕ) {i : ι} (site : N.InformationSite i) (own : D.Own i site.1) :
      ENNReal.ofReal (weight (index n)) / N.informationMass (sequence n).strategy i site ≤
        ENNReal.ofReal (part (index n)) := by
    obtain ⟨h, x, d, acts, here⟩ := own
    refine ENNReal.div_le_of_le_mul ((below (index n) h).trans ?_)
    simp only [bound, acts.1, Option.elim_some]
    refine mul_le_mul_right ?_ _
    calc _ = ENNReal.ofReal (1 / 2) ^ h.trace.length * (ENNReal.ofReal (part (index n)) ^
            h.trace.length * D.chainLaw (programs (index n)).strategy (fun _ => even)
              h.trace.length (some (x, d))) := by rw [mul_pow, mul_assoc]
      _ ≤ ENNReal.ofReal (1 - weight (index n)) ^ h.trace.length *
            D.chainLaw (programs (index n)).strategy (drawn n) h.trace.length (some (x, d)) := by
          refine mul_le_mul' (pow_le_pow_left₀ zero_le
            (ENNReal.ofReal_le_ofReal (by linarith [half (index n)])) _)
            (chainLaw_le_of_lottery _ (ENNReal.ofReal_le_one.mpr (partSmall _))
              (fun key way => ?_) _ _)
          exact le_add_of_nonneg_right zero_le
      _ ≤ _ := laws.le_placeLaw (trembles n) _ _
      _ ≤ _ := laws.placeLaw_le_mass (bayes n) bounded
          (N.informationMass_pos_of_fullSupport _ (mixed n) i site) acts here
  let approach : Approach D remembers.decisionInformationAntichain
      remembers'.decisionInformationAntichain source target :=
    { program := fun n => programs (index n)
      play := sequence
      weight := fun n => weight (index n)
      lotteries := drawn
      nonnegative := fun n => (positive (index n)).le
      small := fun n => lessThanOne (index n)
      vanishes := vanishes.comp increasing.tendsto_atTop
      programMixed := fun n => (regular (index n)).1
      programBayes := fun n => (regular (index n)).2
      programTends := ⟨fun i site choice => (tends.1 i site choice).comp increasing.tendsto_atTop,
        fun i site h => (tends.2 i site h).comp increasing.tendsto_atTop⟩
      playMixed := mixed
      playBayes := bayes
      playTends := converges
      trembles := trembles
      rare := fun i site own => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.tendsto_ofReal (partVanishes.comp increasing.tendsto_atTop))
        (fun _ => zero_le) fun n => rare n site own }
  obtain ⟨hidden, beliefs⟩ := approach.exists_hidden_belief laws bounded
  have carries : D.Follows laws source target (fun key => (lottery key).map (first key)) hidden :=
    { plays := fun i info own => by
        rw [follows i ⟨info, laws.isDecisionInfo' own⟩ (D.key i info)
          ((shared_iff i info _).mpr ⟨own, rfl⟩), carry, PMF.bind_map]
        rfl
      prompt := fun key way prompted => by
        have constant : first key = Function.const _ way :=
          funext fun other => by simp [first, prompted]
        rw [constant, PMF.map_const]
      belief := beliefs }
  refine ⟨target, _, hidden, carries,
    (target.isSequentialEquilibrium_iff_locallyOptimal N remembers' ends' payoff').mpr
      ⟨consistent, fun i site law => target.continuation_value_le_of_pureChoices N remembers' ends'
        site (payoff' i) (fun choice => sub_nonpos.mp ?_) law⟩⟩
  by_cases own : D.Own i site.1
  · refine carries.gain_nonpos stakes remembers remembers' ends ends'
      (fun i site law => sub_nonpos.mpr (optimal i site law))
      (fun key way prompt better i site own same => ?_) own choice
    have component_eq {j : ι} (site : N.InformationSite j) (same : D.key j site.1 = key) :
        limitComponent j site.1 way =
          (source.strategy j (D.view j site.1)).map (D.play j site.1 way) := by
      simp only [limitComponent, first, same, prompt, Option.getD_none]
    rw [← component_eq site same]
    refine undominated key way (fun j site' shared' => ?_) i site
      ((shared_iff i site.1 key).mpr ⟨own, same⟩)
    obtain ⟨own', same'⟩ := (shared_iff j site'.1 key).mp shared'
    rw [component_eq site' same']
    exact better j site' own' same'
  · exact free i site (ite_eq_right own) choice

end GameTheory.Protocol.InformationModel.Delivery
