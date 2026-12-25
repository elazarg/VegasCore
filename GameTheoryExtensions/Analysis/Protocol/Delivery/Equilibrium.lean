module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Consistency
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Values
public import GameTheoryExtensions.Analysis.Protocol.SharedLotteries

@[expose] public section

/-! # Optimal play in a delivered game

At a turn, every choice is worth `e + γ (V - e)`, where `V` is a value in the program
and `γ` depends on the way to act and on the key
(`GameTheory.Protocol.InformationModel.Delivery.Follows.exists_factor`). So a player
gains nothing by carrying another choice if it gains nothing in the program, and
nothing by another way if the shared lotteries are undominated
(`GameTheory.Protocol.InformationModel.Delivery.Follows.gain_nonpos`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol Math.Probability

/-- The value at a site of using a law there once. -/
def BehavioralAssessment.onceValue {ι : Type*} [DecidableEq ι] {E : ExecutionProtocol ι}
    [E.FiniteMovers] {N : InformationModel E} [∀ i, DecidableEq (N.InfoState i)]
    (assessment : N.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) {i : ι} (site : N.InformationSite i)
    (law : PMF (N.Choice i site.1)) : ℝ :=
  (assessment.continuationContext ends site payoff).value ((assessment.strategy i).withLaw site.1
    law)

section Once

variable {ι : Type*} [DecidableEq ι] {E : ExecutionProtocol ι} [E.FiniteMovers]
  {N : InformationModel E} [∀ i, DecidableEq (N.InfoState i)] [Finite E.History]

omit [Finite E.History] in
theorem BehavioralAssessment.gain_eq_onceValue_sub (assessment : N.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) (law : PMF (N.Choice i site.1)) :
    assessment.gain ends payoff site law = assessment.onceValue ends (payoff i) site law -
      assessment.onceValue ends (payoff i) site (assessment.strategy i site.1) := by
  rw [gain, onceValue, onceValue, BehavioralPolicy.withLaw_eq_self]

theorem BehavioralAssessment.onceValue_strategy (assessment : N.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : E.History → ℝ) {i : ι}
    (site : N.InformationSite i) :
    assessment.onceValue ends payoff site (assessment.strategy i site.1) =
      expect (assessment.belief i site) fun h =>
        expect (N.runBehavioralTerminalFrom ends assessment.strategy h.1) payoff := by
  rw [onceValue, BehavioralPolicy.withLaw_eq_self, assessment.continuationContext_value,
    Profile.update_eq_self, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]

/-- The player draws once from the law, and play goes on as before. -/
theorem BehavioralAssessment.onceValue_eq (assessment : N.BehavioralAssessment)
    (remembers : N.DecisionRecall) (ends : E.WellFoundedHistories) (payoff : E.History → ℝ)
    (alone : ∀ {state i j}, E.active state i → E.active state j → i = j) {i : ι}
    (site : N.InformationSite i)
    (running : ∀ h ∈ (assessment.belief i site).support, ¬ E.terminal h.1.state)
    (law : PMF (N.Choice i site.1)) :
    assessment.onceValue ends payoff site law = expect (assessment.belief i site) fun h =>
      expect ((law.bind fun choice => h.1.follow (E.singletonJoint i choice.1)).bind
        (N.runBehavioralTerminalFrom ends assessment.strategy)) payoff := by
  rw [onceValue, assessment.continuationContext_value,
    expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
  refine expect_congr_on_support fun h member => ?_
  rw [N.runBehavioralTerminalFrom_update_withLaw remembers ends _ (running h member)
    (InformationSite.active N site h)
    (fun _ other => alone other (InformationSite.active N site h)) h.2]

/-- Drawing a law first is a lottery over its values. -/
theorem BehavioralAssessment.onceValue_bind (assessment : N.BehavioralAssessment)
    (remembers : N.DecisionRecall) (ends : E.WellFoundedHistories) (payoff : E.History → ℝ)
    (alone : ∀ {state i j}, E.active state i → E.active state j → i = j) {i : ι}
    (site : N.InformationSite i)
    (running : ∀ h ∈ (assessment.belief i site).support, ¬ E.terminal h.1.state)
    {α : Type*} (lottery : PMF α) (law : α → PMF (N.Choice i site.1)) :
    assessment.onceValue ends payoff site (lottery.bind law) =
      expect lottery fun option => assessment.onceValue ends payoff site (law option) := by
  have whole (law : PMF (N.Choice i site.1)) : assessment.onceValue ends payoff site law =
      expect (law.bind fun choice => (assessment.belief i site).bind fun h =>
        (h.1.follow (E.singletonJoint i choice.1)).bind
          (N.runBehavioralTerminalFrom ends assessment.strategy)) payoff := by
    rw [assessment.onceValue_eq remembers ends payoff alone site running, PMF.bind_comm,
      expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
    simp only [PMF.bind_bind]
  rw [whole, PMF.bind_bind, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
  simp only [whole]

end Once

namespace Delivery

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}
  [∀ i, DecidableEq (M.InfoState i)] [∀ i, DecidableEq (N.InfoState i)]
  [Finite T.History] [Finite E.History]
  {payoff : ι → T.History → ℝ} {payoff' : ι → E.History → ℝ} {floor : ι → ℝ}

private theorem expect_affine {α : Type*} (law : PMF α) (value : α → ℝ)
    (integrable : PayoffIntegrable law value) (base scale : ℝ) :
    expect law (fun x => base + scale * (value x - base)) =
      base + scale * (expect law value - base) := by
  have constant (c : ℝ) := payoffIntegrable_constant law c
  rw [expect_add (constant _) (payoffIntegrable_const_mul (payoffIntegrable_sub integrable
    (constant _))), expect_const_mul, expect_sub integrable (constant _), expect_constant]

/-- An assessment of the delivered game that follows an assessment of the program: the
player acts by lotteries that depend on the key and carries the program's choices, and
its belief is the program's belief together with a belief about the record that depends
on the key only. -/
structure Follows (D : Delivery M N) (laws : D.Laws) (source : M.BehavioralAssessment)
    (target : N.BehavioralAssessment) (lottery : D.Key → PMF D.Way)
    (hidden : D.Key → PMF D.Record) : Prop where
  plays : D.Plays target.strategy source.strategy lottery
  prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way
  belief : ∀ i (site : N.InformationSite i) (own : D.Own i site.1),
    D.placeBelief target site =
      (programBelief source ⟨_, laws.isDecisionInfo own⟩).bind fun x =>
        (hidden (D.key i site.1)).map fun d => some (x, d)

/-- The value in the program of making the choice at a turn once by the given law. -/
def Laws.turnValue (laws : D.Laws) (source : M.BehavioralAssessment)
    (ends : T.WellFoundedHistories) (payoff : ι → T.History → ℝ) {i : ι}
    {site : N.InformationSite i} (own : D.Own i site.1)
    (choices : PMF (M.Choice i (D.view i site.1))) : ℝ :=
  source.onceValue ends (payoff i) ⟨_, laws.isDecisionInfo own⟩ choices

omit [∀ i, DecidableEq (N.InfoState i)] [Finite E.History] in
theorem Laws.turnValue_strategy (laws : D.Laws) (source : M.BehavioralAssessment)
    (ends : T.WellFoundedHistories) {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) :
    laws.turnValue source ends payoff own (source.strategy i (D.view i site.1)) =
      expect (programBelief source ⟨_, laws.isDecisionInfo own⟩)
        (programValue M ends source.strategy (payoff i)) := by
  rw [programBelief, expect_map]
  exact source.onceValue_strategy ends (payoff i) ⟨_, laws.isDecisionInfo own⟩

omit [∀ i, DecidableEq (N.InfoState i)] [Finite E.History] in
/-- The program is worth at least the payoff after a failure. -/
theorem Laws.floor_le_turnValue (laws : D.Laws) (stakes : D.Stakes payoff payoff' floor)
    (source : M.BehavioralAssessment) (ends : T.WellFoundedHistories) {i : ι}
    {site : N.InformationSite i} (own : D.Own i site.1) :
    floor i ≤ laws.turnValue source ends payoff own (source.strategy i (D.view i site.1)) := by
  rw [laws.turnValue_strategy, ← expect_constant (programBelief source _) (floor i)]
  refine expect_mono (fun x _ => ?_) (payoffIntegrable_constant _ _)
    (payoffIntegrable_of_finite _ _)
  rw [programValue, ← expect_constant (M.runBehavioralTerminalFrom ends source.strategy x)
    (floor i)]
  exact expect_mono (fun final member => stakes.below
    (M.runBehavioralTerminalFrom_support_terminal ends _ x final member))
    (payoffIntegrable_constant _ _) (payoffIntegrable_of_finite _ _)

namespace Follows

variable {laws : D.Laws} {source : M.BehavioralAssessment} {target : N.BehavioralAssessment}
  {lottery : D.Key → PMF D.Way} {hidden : D.Key → PMF D.Record}
  (follows : D.Follows laws source target lottery hidden)
include follows

omit [∀ i, DecidableEq (M.InfoState i)] [∀ i, DecidableEq (N.InfoState i)] [T.FiniteMovers]
  [Finite T.History] [Finite E.History] in
/-- Every pair of a believed history of the program and a believed record is a turn. -/
theorem acting {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) {x : T.History}
    (believed : x ∈ (programBelief source ⟨_, laws.isDecisionInfo own⟩).support) {d : D.Record}
    (possible : d ∈ (hidden (D.key i site.1)).support) :
    ∃ h, D.Acting i h x d ∧ N.infoOf i h.trace = site.1 := by
  refine laws.acting_of_placeBelief (assessment := target) own ?_
  rw [follows.belief i site own, ← PMF.mem_support_iff, PMF.mem_support_bind_iff]
  exact ⟨x, believed, (PMF.mem_support_map_iff _ _ _).mpr ⟨d, possible, rfl⟩⟩

omit [∀ i, DecidableEq (M.InfoState i)] [∀ i, DecidableEq (N.InfoState i)] [T.FiniteMovers]
  [Finite T.History] [Finite E.History] in
/-- At a turn the player believes in turns only. -/
theorem acting_of_belief {i : ι} {site : N.InformationSite i} (own : D.Own i site.1)
    {h : N.InformationHistory i site.1} (member : h ∈ (target.belief i site).support) :
    ∃ x d, D.Acting i h.1 x d := by
  have placed : D.place h.1 ∈ (D.placeBelief target site).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨h, member, rfl⟩
  rw [follows.belief i site own] at placed
  obtain ⟨x, _, placed⟩ := (PMF.mem_support_bind_iff _ _ _).mp placed
  obtain ⟨d, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp placed
  obtain ⟨h₀, x₀, d₀, acts, info⟩ := own
  exact ⟨x, d, same.symm, laws.aware acts same.symm (h.2.trans info.symm)⟩

omit [∀ i, DecidableEq (M.InfoState i)] [∀ i, DecidableEq (N.InfoState i)] [T.FiniteMovers]
  [Finite T.History] in
/-- Expectations at a turn, by the record first. -/
theorem expect_belief {i : ι} {site : N.InformationSite i} (own : D.Own i site.1)
    {value : N.InformationHistory i site.1 → ℝ} {read : T.History → D.Record → ℝ}
    (reads : ∀ h x d, D.Acting i h.1 x d → value h = read x d) :
    expect (target.belief i site) value = expect (hidden (D.key i site.1)) fun d =>
      expect (programBelief source ⟨_, laws.isDecisionInfo own⟩) fun x => read x d := by
  let total : Option (T.History × D.Record) → ℝ := fun place => place.elim 0 fun p => read p.1 p.2
  have mapped : D.placeBelief target site = (hidden (D.key i site.1)).bind fun d =>
      (programBelief source ⟨_, laws.isDecisionInfo own⟩).map fun x => some (x, d) := by
    rw [follows.belief i site own]
    exact PMF.bind_comm _ _ _
  have finite : (D.placeBelief target site).support.Finite := by
    rw [placeBelief, PMF.support_map]
    exact (Set.toFinite _).image _
  calc _ = expect (target.belief i site) (total ∘ fun h => D.place h.1) := by
        refine expect_congr_on_support fun h member => ?_
        obtain ⟨x, d, acts⟩ := follows.acting_of_belief own member
        rw [reads h x d acts, Function.comp_apply, acts.1]
        rfl
    _ = expect (D.placeBelief target site) total := (expect_map _ _ _).symm
    _ = _ := by
        rw [mapped, expect_bind_tower _ _ _
          (mapped ▸ payoffIntegrable_of_finite_support _ _ finite)]
        exact expect_congr_on_support fun d _ => expect_map _ _ _

/-- What the player expects at a turn if it carries a choice in some way, by the record. -/
private theorem exists_turn_value (stakes : D.Stakes payoff payoff' floor)
    (remembers : M.DecisionRecall) (remembers' : N.DecisionRecall) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) :
    ∃ worth : D.Record → D.Way → ℝ, (∀ d way, 0 ≤ worth d way ∧ worth d way ≤ 1) ∧
      ∀ i (site : N.InformationSite i) (own : D.Own i site.1),
        (∀ way, D.prompt (D.key i site.1) = some way →
          ∀ d ∈ (hidden (D.key i site.1)).support, worth d way = 1) ∧
        (∀ way choices,
          target.onceValue ends' (payoff' i) site (choices.map (D.play i site.1 way)) =
            expect (hidden (D.key i site.1)) fun d => floor i + worth d way *
              ((D.act d way).pick (laws.turnValue source ends payoff own
                (source.strategy i (D.view i site.1)))
                  (laws.turnValue source ends payoff own choices) - floor i)) ∧
        ∀ choice, D.Stray i site.1 choice →
          target.onceValue ends' (payoff' i) site (PMF.pure choice) = floor i := by
  classical
  obtain ⟨worth, between, first, plays, strays⟩ :=
    laws.exists_worth stakes ends' ends follows.plays follows.prompt
  refine ⟨worth, between, fun i site own => ?_⟩
  let decision : M.InformationSite i := ⟨_, laws.isDecisionInfo own⟩
  let later (x : T.History) : ℝ := programValue M ends source.strategy (payoff i) x
  have running : ∀ h ∈ (target.belief i site).support, ¬ E.terminal h.1.state :=
    fun h member => by
      obtain ⟨x, d, acts⟩ := follows.acting_of_belief own member
      exact (laws.acting acts).1
  have running' : ∀ x ∈ (source.belief i decision).support, ¬ T.terminal x.1.state :=
    fun x member => by
      obtain ⟨d, possible⟩ := (hidden (D.key i site.1)).support_nonempty
      obtain ⟨h, acts, _⟩ := follows.acting own
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨x, member, rfl⟩) possible
      exact (laws.acting acts).2.2.1
  have value_eq (choices : PMF (M.Choice i (D.view i site.1))) :
      laws.turnValue source ends payoff own choices =
        expect (programBelief source decision) fun x => expect choices fun choice =>
          expect (x.follow (T.singletonJoint i choice.1)) later := by
    refine (source.onceValue_eq remembers ends (payoff i) laws.alone decision running'
      choices).trans ?_
    rw [programBelief, expect_map]
    refine expect_congr_on_support fun x _ => ?_
    rw [PMF.bind_bind, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
    exact expect_congr_on_support fun choice _ =>
      expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)
  have point {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
      (way : D.Way) : ∀ {info : N.InfoState i} (_ : N.infoOf i h.trace = info)
        (choices : PMF (M.Choice i (D.view i info))),
      expect (((choices.map (D.play i info way)).bind fun choice =>
          h.follow (E.singletonJoint i choice.1)).bind
            (N.runBehavioralTerminalFrom ends' target.strategy)) (payoff' i) =
        floor i + worth d way * ((D.act d way).pick (later x) (expect choices fun choice =>
          expect (x.follow (T.singletonJoint i choice.1)) later) - floor i) := by
    rintro _ rfl choices
    rw [PMF.bind_map, PMF.bind_bind, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
    refine (expect_congr_on_support fun choice _ => plays i h x d acts way choice).trans ?_
    cases D.act d way with
    | fails => exact expect_constant _ (floor i + worth d way * (later x - floor i))
    | stays next => exact expect_constant _ (floor i + worth d way * (later x - floor i))
    | moves next =>
        exact expect_affine choices _ (payoffIntegrable_bind_conditionalExpectation choices
          (fun choice => x.follow (T.singletonJoint i choice.1)) later
          (payoffIntegrable_of_finite _ _)) _ _
  refine ⟨fun way prompt d possible => ?_, fun way choices => ?_, fun choice stray => ?_⟩
  · obtain ⟨x, believed⟩ := (programBelief source decision).support_nonempty
    obtain ⟨h, acts, here⟩ := follows.acting own believed possible
    exact first i h x d way acts (by rw [← laws.key_eq acts, here, prompt])
  · rw [target.onceValue_eq remembers' ends' (payoff' i) laws.alone' site running,
      follows.expect_belief own fun h x d acts => point acts way h.2 choices]
    refine expect_congr_on_support fun d _ => ?_
    rw [laws.turnValue_strategy, value_eq]
    cases D.act d way <;> exact expect_affine _ _ (payoffIntegrable_of_finite _ _) _ _
  · rw [target.onceValue_eq remembers' ends' (payoff' i) laws.alone' site running]
    refine (expect_congr_on_support fun h member => ?_).trans (expect_constant _ (floor i))
    obtain ⟨x, d, acts⟩ := follows.acting_of_belief own member
    rw [PMF.pure_bind]
    have moved : ∀ {info : N.InfoState i} (_ : N.infoOf i h.1.trace = info)
        (choice : N.Choice i info), D.Stray i info choice →
        expect ((h.1.follow (E.singletonJoint i choice.1)).bind
          (N.runBehavioralTerminalFrom ends' target.strategy)) (payoff' i) = floor i := by
      rintro _ rfl choice stray
      exact strays i h.1 x d acts choice stray
    exact moved h.2 choice stray

/-- **What a choice is worth at a turn.** There is a factor for each key and way, and
carrying a choice in this way is worth `e + γ (V - e)` for the factor `γ` if the choice
is made as in the program, and at most that if another choice is no better in the
program. A stray choice is worth `e`. -/
theorem exists_factor (stakes : D.Stakes payoff payoff' floor) (remembers : M.DecisionRecall)
    (remembers' : N.DecisionRecall) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) :
    ∃ factor : D.Key → D.Way → ℝ, (∀ key way, 0 ≤ factor key way ∧ factor key way ≤ 1) ∧
      ∀ i (site : N.InformationSite i) (own : D.Own i site.1) (best : ℝ),
        laws.turnValue source ends payoff own (source.strategy i (D.view i site.1)) = best →
        (∀ way, D.prompt (D.key i site.1) = some way → factor (D.key i site.1) way = 1) ∧
        (∀ way, target.onceValue ends' (payoff' i) site
            ((source.strategy i (D.view i site.1)).map (D.play i site.1 way)) =
          floor i + factor (D.key i site.1) way * (best - floor i)) ∧
        (∀ way choice, laws.turnValue source ends payoff own (PMF.pure choice) ≤ best →
          target.onceValue ends' (payoff' i) site (PMF.pure (D.play i site.1 way choice)) ≤
            floor i + factor (D.key i site.1) way * (best - floor i)) ∧
        ∀ choice, D.Stray i site.1 choice →
          target.onceValue ends' (payoff' i) site (PMF.pure choice) = floor i := by
  obtain ⟨worth, between, turns⟩ := follows.exists_turn_value stakes remembers remembers' ends ends'
  have bounded (key : D.Key) (way : D.Way) :
      PayoffIntegrable (hidden key) fun d => worth d way :=
    payoffIntegrable_of_bounded (C := 1) _ _ fun d => by
      rw [abs_of_nonneg (between d way).1]
      exact (between d way).2
  refine ⟨fun key way => expect (hidden key) fun d => worth d way, fun key way =>
    ⟨expect_nonneg _ _ fun d _ => (between d way).1,
      expect_le_const _ _ (bounded key way) _ fun d _ => (between d way).2⟩,
    fun i site own best isBest => ?_⟩
  obtain ⟨first, turn, strays⟩ := turns i site own
  have same (way : D.Way) : (expect (hidden (D.key i site.1)) fun d =>
      floor i + worth d way * (best - floor i)) =
        floor i + (expect (hidden (D.key i site.1)) fun d => worth d way) * (best - floor i) := by
    simp only [mul_comm _ (best - floor i)]
    rw [expect_add (payoffIntegrable_constant _ _) (payoffIntegrable_const_mul (bounded _ way)),
      expect_constant, expect_const_mul]
  refine ⟨fun way prompt => ?_, fun way => ?_, fun way choice worse => ?_, strays⟩
  · exact (expect_congr_on_support (first way prompt)).trans (expect_constant _ 1)
  · rw [turn, isBest, ← same]
    refine expect_congr_on_support fun d _ => ?_
    cases D.act d way <;> rfl
  · rw [← PMF.pure_map, turn, isBest, ← same]
    have small (d : D.Record) (value : ℝ) :
        |worth d way * (value - floor i)| ≤ |value - floor i| := by
      rw [abs_mul, abs_of_nonneg (between d way).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (between d way).2
    refine expect_mono (fun d _ => ?_)
      (payoffIntegrable_add (payoffIntegrable_constant _ _) (payoffIntegrable_of_bounded
        (C := |best - floor i| + |laws.turnValue source ends payoff own (PMF.pure choice) -
          floor i|) _ _ fun d => ?_))
      (payoffIntegrable_add (payoffIntegrable_constant _ _)
        (payoffIntegrable_of_bounded _ _ fun d => small d best))
    · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
        (between d way).1)
      cases D.act d way with
      | moves next => exact worse
      | _ => exact le_rfl
    · refine (small d _).trans ?_
      cases D.act d way with
      | moves next => exact le_add_of_nonneg_left (abs_nonneg _)
      | _ => exact le_add_of_nonneg_right (abs_nonneg _)

/-- **No choice at a turn is a gain**, if none is in the program and the lotteries are
undominated: at a key without a prompt way, a way that is nowhere worse than the lottery
is nowhere better. -/
theorem gain_nonpos (stakes : D.Stakes payoff payoff' floor) (remembers : M.DecisionRecall)
    (remembers' : N.DecisionRecall) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories)
    (optimal : ∀ i (site : M.InformationSite i) law, source.gain ends payoff site law ≤ 0)
    (undominated : ∀ key way, D.prompt key = none →
      (∀ i (site : N.InformationSite i), D.Own i site.1 → D.key i site.1 = key →
        0 ≤ target.gain ends' payoff' site
          ((source.strategy i (D.view i site.1)).map (D.play i site.1 way))) →
      ∀ i (site : N.InformationSite i), D.Own i site.1 → D.key i site.1 = key →
        target.gain ends' payoff' site
          ((source.strategy i (D.view i site.1)).map (D.play i site.1 way)) ≤ 0)
    {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) (choice : N.Choice i site.1) :
    target.gain ends' payoff' site (PMF.pure choice) ≤ 0 := by
  obtain ⟨factor, between, turns⟩ := follows.exists_factor stakes remembers remembers' ends ends'
  have bounded (key : D.Key) : PayoffIntegrable (lottery key) (factor key) :=
    payoffIntegrable_of_bounded (C := 1) _ _ fun way => by
      rw [abs_of_nonneg (between key way).1]
      exact (between key way).2
  have now {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) :
      target.onceValue ends' (payoff' i) site (target.strategy i site.1) =
        floor i + expect (lottery (D.key i site.1)) (factor (D.key i site.1)) *
          (laws.turnValue source ends payoff own (source.strategy i (D.view i site.1)) -
            floor i) := by
    have running : ∀ h ∈ (target.belief i site).support, ¬ E.terminal h.1.state :=
      fun h member => by
        obtain ⟨x, d, acts⟩ := follows.acting_of_belief own member
        exact (laws.acting acts).1
    rw [follows.plays i site.1 own, carry,
      target.onceValue_bind remembers' ends' (payoff' i) laws.alone' site running]
    refine (expect_congr_on_support fun way _ => (turns i site own _ rfl).2.1 way).trans ?_
    simp only [mul_comm _ (laws.turnValue source ends payoff own _ - floor i)]
    rw [expect_add (payoffIntegrable_constant _ _) (payoffIntegrable_const_mul (bounded _)),
      expect_constant, expect_const_mul]
  have gains {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) (way : D.Way) :
      target.gain ends' payoff' site
          ((source.strategy i (D.view i site.1)).map (D.play i site.1 way)) =
        (factor (D.key i site.1) way -
            expect (lottery (D.key i site.1)) (factor (D.key i site.1))) *
          (laws.turnValue source ends payoff own (source.strategy i (D.view i site.1)) -
            floor i) := by
    rw [target.gain_eq_onceValue_sub, now own, (turns i site own _ rfl).2.1 way]
    ring
  have above {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) :=
    sub_nonneg.mpr (laws.floor_le_turnValue stakes source ends own)
  have ways (way : D.Way) : target.gain ends' payoff' site
      ((source.strategy i (D.view i site.1)).map (D.play i site.1 way)) ≤ 0 := by
    by_cases better : factor (D.key i site.1) way ≤
        expect (lottery (D.key i site.1)) (factor (D.key i site.1))
    · rw [gains own way]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr better) (above own)
    · cases prompt : D.prompt (D.key i site.1) with
      | none =>
          refine undominated _ way prompt (fun j other own' same => ?_) i site own rfl
          rw [gains own' way, same]
          exact mul_nonneg (sub_nonneg.mpr (not_le.mp better).le) (above own')
      | some first =>
          refine (better ?_).elim
          rw [follows.prompt _ first prompt, expect_pure, (turns i site own _ rfl).1 first prompt]
          exact (between _ way).2
  by_cases stray : D.Stray i site.1 choice
  · rw [target.gain_eq_onceValue_sub, now own, (turns i site own _ rfl).2.2.2 choice stray]
    linarith [mul_nonneg (expect_nonneg (lottery (D.key i site.1)) _
      fun way _ => (between (D.key i site.1) way).1) (above own)]
  · obtain ⟨way, carried, same⟩ : ∃ way carried, D.play i site.1 way carried = choice := by
      simpa only [Stray, not_forall, not_not] using stray
    subst same
    have worse := optimal i ⟨_, laws.isDecisionInfo own⟩ (PMF.pure carried)
    rw [source.gain_eq_onceValue_sub, sub_nonpos] at worse
    refine le_trans ?_ (ways way)
    rw [target.gain_eq_onceValue_sub, target.gain_eq_onceValue_sub,
      (turns i site own _ rfl).2.1 way]
    exact sub_le_sub_right ((turns i site own _ rfl).2.2.1 way carried worse) _

end Follows

end Delivery

end GameTheory.Protocol.InformationModel
