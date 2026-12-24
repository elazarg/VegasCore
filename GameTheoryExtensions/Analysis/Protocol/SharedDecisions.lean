module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.SequentialOneShot
public import GameTheory.Analysis.Protocol.AssessmentCompactness
public import GameTheory.Analysis.Protocol.BehavioralBayes
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # Games that differ in forced moves only

Two protocols share their decisions if the decision sites of the first are
decision sites of the second, with the same choices and the same histories, and
every other site of the second offers a single choice. The second protocol may
have more players and more steps.

If strategies that agree at the shared sites give the same reach weights and the
same values there, the two games have the same sequential equilibria: each
assessment of one carries over to the other, with its strategy and its beliefs
(`GameTheory.Protocol.InformationModel.SharedDecisions.exists_right` and
`GameTheory.Protocol.InformationModel.SharedDecisions.exists_left`).

The condition is about forced moves only. Splitting one decision into two real
ones can change the sequential equilibria of a game.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory GameTheory.Math.Probability Filter

open scoped ENNReal

variable {ι κ : Type*} {E : ExecutionProtocol ι} {F : ExecutionProtocol κ}

/-- The sites of `M` are the sites of `N` at which there is something to
decide. -/
structure SharedDecisions (M : InformationModel E) (N : InformationModel F) where
  seat : ι → κ
  seat_injective : Function.Injective seat
  site : ∀ i, M.InformationSite i → N.InformationSite (seat i)
  site_injective : ∀ i, Function.Injective (site i)
  forced : ∀ j (place : N.InformationSite j), Subsingleton (N.Choice j place.1) ∨
    ∃ i own, (⟨seat i, site i own⟩ : Σ j, N.InformationSite j) = ⟨j, place⟩
  choice : ∀ i own, M.Choice i own.1 ≃ N.Choice (seat i) (site i own).1
  history : ∀ i own, M.InformationHistory i own.1 ≃ N.InformationHistory (seat i) (site i own).1

namespace SharedDecisions

variable {M : InformationModel E} {N : InformationModel F} (D : M.SharedDecisions N)

/-- The profiles choose alike at the shared sites. -/
def Agrees (first : (i : ι) → M.BehavioralPolicy i) (second : (j : κ) → N.BehavioralPolicy j) :
    Prop :=
  ∀ i own, (first i own.1).map (D.choice i own) = second (D.seat i) (D.site i own).1

/-- The assessments have the same strategies and beliefs at the shared sites. -/
def Carries (first : M.BehavioralAssessment) (second : N.BehavioralAssessment) : Prop :=
  D.Agrees first.strategy second.strategy ∧ ∀ i own,
    (first.belief i own).map (D.history i own) = second.belief (D.seat i) (D.site i own)

/-- Profiles that agree reach the shared sites with the same probabilities and
have the same values from there on. -/
structure SamePlay [E.FiniteMovers] [F.FiniteMovers] (first : E.WellFoundedHistories)
    (second : F.WellFoundedHistories) (payoff : ι → E.History → ℝ)
    (payoff' : κ → F.History → ℝ) : Prop where
  reach : ∀ {profile profile'}, D.Agrees profile profile' → ∀ i own k,
    M.historyReachWeight profile k.1 = N.historyReachWeight profile' (D.history i own k).1
  value : ∀ {profile profile'}, D.Agrees profile profile' → ∀ i own k,
    expect (M.runBehavioralTerminalFrom first profile k.1) (payoff i) =
      expect (N.runBehavioralTerminalFrom second profile' (D.history i own k).1)
        (payoff' (D.seat i))

variable {D}

private theorem exists_extension {A B : Type*} {P : B → Type*} {f : A → B}
    (injective : Function.Injective f) (value : ∀ a, P (f a)) (rest : ∀ b, P b) :
    ∃ g : ∀ b, P b, ∀ a, g (f a) = value a := by
  classical
  refine ⟨fun b => if found : ∃ a, f a = b then found.choose_spec ▸ value found.choose
    else rest b, fun a => ?_⟩
  have found : ∃ a', f a' = f a := ⟨a, rfl⟩
  have transport : ∀ (a' : A) (same : f a' = f a), same ▸ value a' = value a := by
    intro a' same
    obtain rfl := injective same
    rfl
  exact (dite_eq_left found).trans (transport _ found.choose_spec)

theorem exists_agrees_right (profile : (i : ι) → M.BehavioralPolicy i)
    (rest : (j : κ) → N.BehavioralPolicy j) : ∃ profile', D.Agrees profile profile' := by
  let place (entry : Σ i, M.InformationSite i) : Σ j, N.InfoState j :=
    ⟨D.seat entry.1, (D.site entry.1 entry.2).1⟩
  have injective : Function.Injective place := by
    rintro ⟨i, own⟩ ⟨i', own'⟩ same
    obtain rfl := D.seat_injective (congrArg Sigma.fst same)
    obtain rfl := D.site_injective i (Subtype.ext (eq_of_heq (Sigma.mk.inj same).2))
    rfl
  obtain ⟨extended, agrees⟩ := exists_extension (P := fun entry : Σ j, N.InfoState j =>
    PMF (N.Choice entry.1 entry.2)) injective
    (fun entry => (profile entry.1 entry.2.1).map (D.choice entry.1 entry.2))
    fun entry => rest entry.1 entry.2
  exact ⟨fun j info => extended ⟨j, info⟩, fun i own => (agrees ⟨i, own⟩).symm⟩

theorem exists_agrees_left (rest : (i : ι) → M.BehavioralPolicy i)
    (profile' : (j : κ) → N.BehavioralPolicy j) : ∃ profile, D.Agrees profile profile' := by
  classical
  refine ⟨fun i info => if decision : M.IsDecisionInfo i info then
    (profile' (D.seat i) (D.site i ⟨info, decision⟩).1).map (D.choice i ⟨info, decision⟩).symm
      else rest i info, fun i own => ?_⟩
  refine (congrArg (PMF.map (D.choice i own)) (dite_eq_left own.2)).trans ?_
  rw [PMF.map_comp]
  exact (congrArg (PMF.map · _) (Equiv.self_comp_symm _)).trans (PMF.map_id _)

/-- Changing one shared choice in both profiles keeps them in agreement. -/
theorem Agrees.withLaw [DecidableEq ι] [DecidableEq κ] [∀ i, DecidableEq (M.InfoState i)]
    [∀ j, DecidableEq (N.InfoState j)] {profile : (i : ι) → M.BehavioralPolicy i}
    {profile' : (j : κ) → N.BehavioralPolicy j} (agrees : D.Agrees profile profile') (i : ι)
    (own : M.InformationSite i) (law : PMF (M.Choice i own.1)) :
    D.Agrees (Profile.update (sig := M.behavioralSignature) profile i
        ((profile i).withLaw own.1 law))
      (Profile.update (sig := N.behavioralSignature) profile' (D.seat i)
        ((profile' (D.seat i)).withLaw (D.site i own).1 (law.map (D.choice i own)))) := by
  intro i' own'
  by_cases same : i' = i
  · subst same
    rw [Profile.update_same, Profile.update_same]
    by_cases here : own' = own
    · subst here
      rw [BehavioralPolicy.withLaw_self, BehavioralPolicy.withLaw_self]
    · rw [BehavioralPolicy.withLaw_of_ne _ _ _ fun equal => here (Subtype.ext equal),
        BehavioralPolicy.withLaw_of_ne _ _ _ fun equal =>
          here (D.site_injective _ (Subtype.ext equal))]
      exact agrees _ own'
  · rw [Profile.update_of_ne _ _ same,
      Profile.update_of_ne _ _ fun equal => same (D.seat_injective equal)]
    exact agrees _ own'

variable [E.FiniteMovers] [F.FiniteMovers] {first : E.WellFoundedHistories}
  {second : F.WellFoundedHistories} {payoff : ι → E.History → ℝ} {payoff' : κ → F.History → ℝ}

theorem SamePlay.mass (same : D.SamePlay first second payoff payoff') {profile profile'}
    (agrees : D.Agrees profile profile') (i : ι) (own : M.InformationSite i) :
    M.informationMass profile i own = N.informationMass profile' (D.seat i) (D.site i own) := by
  unfold informationMass
  rw [← (D.history i own).tsum_eq]
  exact tsum_congr fun k => same.reach agrees i own k

/-- Bayes' rule gives the same beliefs. -/
theorem SamePlay.bayes (same : D.SamePlay first second payoff payoff')
    {assessment : M.BehavioralAssessment} {assessment' : N.BehavioralAssessment}
    (agrees : D.Agrees assessment.strategy assessment'.strategy)
    {antichain : M.DecisionInformationAntichain} {antichain' : N.DecisionInformationAntichain}
    (bayes : BehavioralAssessment.IsBayesConsistent M assessment antichain)
    (bayes' : BehavioralAssessment.IsBayesConsistent N assessment' antichain')
    (mixed : assessment.IsFullyMixed) (i : ι) (own : M.InformationSite i) :
    (assessment.belief i own).map (D.history i own) =
      assessment'.belief (D.seat i) (D.site i own) := by
  have positive := M.informationMass_pos_of_fullSupport assessment.strategy mixed i own
  ext reached
  obtain ⟨k, rfl⟩ := (D.history i own).surjective reached
  rw [pmf_map_apply_of_injective _ (D.history i own).injective, bayes i own positive k,
    bayes' _ _ (by rwa [← same.mass agrees]) _, same.mass agrees, same.reach agrees i own k]

variable [DecidableEq ι] [DecidableEq κ] [Finite E.History] [Finite F.History]

/-- A change of one shared choice has the same value in both games. -/
theorem SamePlay.value_withLaw [∀ i, DecidableEq (M.InfoState i)]
    [∀ j, DecidableEq (N.InfoState j)] (same : D.SamePlay first second payoff payoff')
    {assessment : M.BehavioralAssessment} {assessment' : N.BehavioralAssessment}
    (carries : D.Carries assessment assessment') (i : ι) (own : M.InformationSite i)
    (law : PMF (M.Choice i own.1)) :
    (assessment'.continuationContext second (D.site i own) (payoff' (D.seat i))).value
        ((assessment'.strategy (D.seat i)).withLaw (D.site i own).1
          (law.map (D.choice i own))) =
      (assessment.continuationContext first own (payoff i)).value
        ((assessment.strategy i).withLaw own.1 law) := by
  rw [BehavioralAssessment.continuationContext_value,
    BehavioralAssessment.continuationContext_value, expect_bind_of_finite, expect_bind_of_finite,
    ← carries.2 i own, expect_map]
  exact expect_congr_on_support fun k _ => (same.value (carries.1.withLaw i own law) i own k).symm

/-- The value of the prescribed play. -/
theorem SamePlay.value_self (same : D.SamePlay first second payoff payoff')
    {assessment : M.BehavioralAssessment} {assessment' : N.BehavioralAssessment}
    (carries : D.Carries assessment assessment') (i : ι) (own : M.InformationSite i) :
    (assessment'.continuationContext second (D.site i own) (payoff' (D.seat i))).value
        (assessment'.strategy (D.seat i)) =
      (assessment.continuationContext first own (payoff i)).value (assessment.strategy i) := by
  classical
  have changed := same.value_withLaw carries i own (assessment.strategy i own.1)
  rwa [carries.1 i own, BehavioralPolicy.withLaw_eq_self, BehavioralPolicy.withLaw_eq_self]
    at changed

/-- **Every equilibrium of the smaller game is one of the game with forced
moves**, with the same strategies and beliefs. -/
theorem exists_right [Countable κ] [∀ j (place : N.InformationSite j), Finite (N.Choice j place.1)]
    (same : D.SamePlay first second payoff payoff') (recalls : M.DecisionRecall)
    (recalls' : N.DecisionRecall) (rest : (j : κ) → N.BehavioralPolicy j)
    {assessment : M.BehavioralAssessment}
    (equilibrium : assessment.IsSequentialEquilibrium recalls.decisionInformationAntichain first
      payoff) :
    ∃ assessment' : N.BehavioralAssessment, assessment'.IsSequentialEquilibrium
      recalls'.decisionInformationAntichain second payoff' ∧ D.Carries assessment assessment' := by
  classical
  obtain ⟨⟨sequence, approximates, converges⟩, optimal⟩ :=
    (BehavioralAssessment.isSequentialEquilibrium_iff_locallyOptimal _ recalls assessment first
      payoff).mp equilibrium
  choose profiles agrees using fun n => D.exists_agrees_right (sequence n).strategy rest
  have full (n : ℕ) (j : κ) (place : N.InformationSite j) (option : N.Choice j place.1) :
      option ∈ (profiles n j place.1).support := by
    rcases D.forced j place with alone | ⟨i, own, equal⟩
    · obtain ⟨other, used⟩ := (profiles n j place.1).support_nonempty
      exact Subsingleton.elim other option ▸ used
    · obtain ⟨rfl, equal⟩ := Sigma.mk.inj equal
      obtain rfl := eq_of_heq equal
      rw [← agrees n i own]
      exact (PMF.mem_support_map_iff _ _ _).mpr
        ⟨_, (approximates n).1 i own _, (D.choice i own).apply_symm_apply option⟩
  let sequence' (n : ℕ) : N.BehavioralAssessment :=
    N.bayesAssessment (profiles n) (full n) recalls'.decisionInformationAntichain
  have bayes (n : ℕ) := N.bayesAssessment_isBayesConsistent (profiles n) (full n)
    recalls'.decisionInformationAntichain
  obtain ⟨assessment', index, increasing, converges'⟩ :=
    exists_subseq_behavioralAssessmentConvergesPointwise_atSites_of_uniformlyTight sequence'
      (fun _ _ => uniformlyTight_of_finite _) fun _ _ => uniformlyTight_of_finite _
  have carries : D.Carries assessment assessment' := by
    refine ⟨fun i own => ?_, fun i own => ?_⟩
    · refine (((converges.1 i own).subseq increasing).map (D.choice i own)).unique ?_
      have limit := converges'.1 (D.seat i) (D.site i own)
      exact (funext fun n => (agrees (index n) i own).symm) ▸ limit
    · refine (((converges.2 i own).subseq increasing).map (D.history i own)).unique ?_
      have limit := converges'.2 (D.seat i) (D.site i own)
      exact (funext fun n => (same.bayes (assessment' := sequence' (index n)) (agrees (index n))
        (approximates _).2 (bayes _) (approximates _).1 i own).symm) ▸ limit
  refine ⟨assessment', (BehavioralAssessment.isSequentialEquilibrium_iff_locallyOptimal _ recalls'
    assessment' second payoff').mpr ⟨converges'.isSequentiallyConsistent _
      (fun n => full (index n)) fun n => bayes (index n), fun j place law => ?_⟩, carries⟩
  rcases D.forced j place with alone | ⟨i, own, equal⟩
  · obtain ⟨option⟩ : Nonempty (N.Choice j place.1) := inferInstance
    rw [eq_pure_of_subsingleton law option,
      ← eq_pure_of_subsingleton (assessment'.strategy j place.1) option,
      BehavioralPolicy.withLaw_eq_self]
  · obtain ⟨rfl, equal⟩ := Sigma.mk.inj equal
    obtain rfl := eq_of_heq equal
    have bound := optimal i own (law.map (D.choice i own).symm)
    rw [← same.value_withLaw carries, ← same.value_self carries, PMF.map_comp,
      Equiv.self_comp_symm, PMF.map_id] at bound
    exact bound

/-- **Every equilibrium of the game with forced moves comes from the smaller
game**, with the same strategies and beliefs at the shared sites. -/
theorem exists_left (same : D.SamePlay first second payoff payoff') (recalls : M.DecisionRecall)
    (recalls' : N.DecisionRecall) (rest : (i : ι) → M.BehavioralPolicy i)
    {assessment' : N.BehavioralAssessment}
    (equilibrium : assessment'.IsSequentialEquilibrium recalls'.decisionInformationAntichain second
      payoff') :
    ∃ assessment : M.BehavioralAssessment, assessment.IsSequentialEquilibrium
      recalls.decisionInformationAntichain first payoff ∧ D.Carries assessment assessment' := by
  classical
  obtain ⟨⟨sequence', approximates, converges⟩, optimal⟩ :=
    (BehavioralAssessment.isSequentialEquilibrium_iff_locallyOptimal _ recalls' assessment' second
      payoff').mp equilibrium
  choose profiles agrees using fun n => D.exists_agrees_left rest (sequence' n).strategy
  obtain ⟨profile, agreed⟩ := D.exists_agrees_left rest assessment'.strategy
  have back (i : ι) (own : M.InformationSite i) {law : PMF (M.Choice i own.1)}
      {law' : PMF (N.Choice (D.seat i) (D.site i own).1)}
      (equal : law.map (D.choice i own) = law') : law'.map (D.choice i own).symm = law := by
    rw [← equal, PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
  have full (n : ℕ) (i : ι) (own : M.InformationSite i) (option : M.Choice i own.1) :
      option ∈ (profiles n i own.1).support := by
    rw [← back i own (agrees n i own)]
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨_, (approximates n).1 _ _ _, (D.choice i own).symm_apply_apply option⟩
  let sequence (n : ℕ) : M.BehavioralAssessment :=
    M.bayesAssessment (profiles n) (full n) recalls.decisionInformationAntichain
  have bayes (n : ℕ) := M.bayesAssessment_isBayesConsistent (profiles n) (full n)
    recalls.decisionInformationAntichain
  let assessment : M.BehavioralAssessment :=
    ⟨profile, fun i own => (assessment'.belief (D.seat i) (D.site i own)).map
      (D.history i own).symm⟩
  have carries : D.Carries assessment assessment' := ⟨agreed, fun i own => by
    rw [PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]⟩
  have converges' : BehavioralAssessmentConvergesPointwise sequence assessment := by
    refine ⟨fun i own => ?_, fun i own => ?_⟩
    · have limit := (converges.1 (D.seat i) (D.site i own)).map (D.choice i own).symm
      rw [back i own (agreed i own)] at limit
      exact (funext fun n => back i own (agrees n i own)) ▸ limit
    · have limit := (converges.2 (D.seat i) (D.site i own)).map (D.history i own).symm
      have equal (n : ℕ) : ((sequence' n).belief (D.seat i) (D.site i own)).map
          (D.history i own).symm = (sequence n).belief i own := by
        rw [← same.bayes (assessment := sequence n) (agrees n) (bayes n) (approximates n).2
          (full n) i own, PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
      exact funext equal ▸ limit
  refine ⟨assessment, (BehavioralAssessment.isSequentialEquilibrium_iff_locallyOptimal _ recalls
    assessment first payoff).mpr ⟨converges'.isSequentiallyConsistent _ full bayes,
      fun i own law => ?_⟩, carries⟩
  rw [← same.value_withLaw carries, ← same.value_self carries]
  exact optimal _ _ _

end SharedDecisions

end GameTheory.Protocol.InformationModel
