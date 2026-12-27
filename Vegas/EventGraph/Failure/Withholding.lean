module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Failure.RevealDeviation
public import GameTheory.Math.Probability.ExpectationBind

@[expose] public section

/-! # Withholding buys nothing against a disqualification payoff

Suppose that no result of the game is worse for a player than being disqualified. A
disqualification is final, so the player loses nothing by replacing actions that would disqualify
it (`Vegas.EventGraph.runValue_le_of_replace`). In particular it can open all its commitments
(`Vegas.EventGraph.honestAtPublications_runValue_le`).
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

variable (graph) in
/-- Play the honest kernel at the owner's publications and the given policy elsewhere. -/
def honestAtPublications (who : Player) (policy honest : graph.BehavioralPolicy who) :
    graph.BehavioralPolicy who :=
  fun event actor observation active =>
    if (graph.outputLayout event).IsPublication then honest event actor observation active
    else policy event actor observation active

variable (graph) in
/-- At every publication of an active owner, the policy plays one action, and every other action
there disqualifies the owner. -/
def OpensDecisively (who : Player) (honest : graph.BehavioralPolicy who) : Prop :=
  ∀ (config : graph.Config) (event : graph.EventId) (ready : config.cut.Ready event)
    (actor : graph.actor? event = some who), (graph.outputLayout event).IsPublication →
    ∀ (active : who ∉ config.disqualified),
      ∃ opened, honest event actor (graph.playerObserve who config) active = PMF.pure opened ∧
        ∀ action, action ≠ opened → ∀ next ∈ (config.step event ready action).support,
          who ∈ next.disqualified

/-- Every result of a run keeps the disqualifications already present. -/
theorem runPlan_disqualified_mono (plan : graph.EventPlan) :
    ∀ fuel (config : graph.Config), ∀ result ∈ (graph.runPlan plan fuel config).support,
      config.disqualified ⊆ result.disqualified := by
  intro fuel
  induction fuel with
  | zero =>
      intro config result member
      rw [EventGraph.runPlan, PMF.support_pure, Set.mem_singleton_iff] at member
      rw [member]
  | succ fuel ih =>
      intro config result member
      by_cases terminal : config.cut.Terminal
      · rw [EventGraph.runPlan, dite_eq_left terminal, PMF.support_pure,
          Set.mem_singleton_iff] at member
        rw [member]
      · rw [EventGraph.runPlan, dite_eq_right terminal, PMF.support_bind] at member
        simp only [Set.mem_iUnion] at member
        obtain ⟨choice, _, rest⟩ := member
        rw [PMF.support_bind] at rest
        simp only [Set.mem_iUnion] at rest
        obtain ⟨next, stepped, last⟩ := rest
        exact (config.disqualified_step choice.1.1 choice.1.2 choice.2 next stepped).trans
          (ih next result last)

/-- The value of a payoff from one configuration under a profile and a scheduler. -/
def runValue (profile : graph.BehavioralProfile) (scheduler : graph.PublicScheduler)
    (payoff : graph.Config → ℝ) (config : graph.Config) : ℝ :=
  expect (graph.runPlan (graph.policyPlan profile scheduler) config.remaining config) payoff

theorem runPlan_policyPlan_support_finite (finite : graph.FiniteActions)
    (profile : graph.BehavioralProfile) (scheduler : graph.PublicScheduler) (fuel : Nat)
    (config : graph.Config) :
    (graph.runPlan (graph.policyPlan profile scheduler) fuel config).support.Finite :=
  graph.runPlan_support_finite _
    (graph.policyPlan_support_finite profile (finite.profileFiniteSupport profile) scheduler)
    fuel config

/-- One step of the value recursion. -/
theorem runValue_step (finite : graph.FiniteActions) (profile : graph.BehavioralProfile)
    (scheduler : graph.PublicScheduler) (payoff : graph.Config → ℝ) (config : graph.Config)
    (notTerminal : ¬ config.cut.Terminal) :
    runValue profile scheduler payoff config =
      expect (scheduler (graph.publicObserve config) config.cut.enabled
        (enabled_nonempty_of_not_terminal config notTerminal)) fun selected =>
          expect (eventStep profile config selected.1
            ((EventOrder.Cut.mem_enabled _ _).mp selected.2))
            (runValue profile scheduler payoff) := by
  obtain ⟨rest, restEq⟩ : ∃ rest, config.remaining = rest + 1 := by
    have positive : config.remaining ≠ 0 :=
      fun zero => notTerminal ((config.terminal_iff_remaining_zero).mpr zero)
    exact ⟨config.remaining - 1, by omega⟩
  unfold runValue
  rw [restEq, runPlan_policyPlan_succ profile scheduler rest config notTerminal,
    expect_bind_tower _ _ _ (payoffIntegrable_of_finite_support _ _ (by
      rw [← runPlan_policyPlan_succ profile scheduler rest config notTerminal]
      exact runPlan_policyPlan_support_finite finite profile scheduler _ _))]
  apply expect_congr_on_support
  intro selected _
  rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite_support _ _ (by
    rw [PMF.support_bind]
    exact (eventStep_support_finite profile (finite.profileFiniteSupport profile) config _
      _).biUnion fun next _ => runPlan_policyPlan_support_finite finite profile scheduler rest
        next))]
  apply expect_congr_on_support
  intro next member
  unfold eventStep at member
  rw [PMF.support_bind] at member
  simp only [Set.mem_iUnion] at member
  obtain ⟨action, _, stepped⟩ := member
  have consumed := config.remaining_step _ _ action next stepped
  rw [(by omega : next.remaining = rest)]

/-- A payoff never below the payoff of a disqualified player has value at least the payoff of a
disqualified player. -/
theorem le_runValue (finite : graph.FiniteActions) (profile : graph.BehavioralProfile)
    (scheduler : graph.PublicScheduler) {payoff : graph.Config → ℝ} {disqualifiedPayoff : ℝ}
    (low : ∀ config, disqualifiedPayoff ≤ payoff config) (config : graph.Config) :
    disqualifiedPayoff ≤ runValue profile scheduler payoff config := by
  unfold runValue
  have bound := expect_mono (μ := graph.runPlan (graph.policyPlan profile scheduler)
      config.remaining config) (f := fun _ => disqualifiedPayoff) (g := payoff)
    (fun result _ => low result) (payoffIntegrable_constant _ _)
    (payoffIntegrable_of_finite_support _ _
      (runPlan_policyPlan_support_finite finite profile scheduler _ _))
  rwa [expect_constant] at bound

/-- Once a player is disqualified, its disqualification payoff is the payoff of a disqualified
player. -/
theorem runValue_of_disqualified (profile : graph.BehavioralProfile)
    (scheduler : graph.PublicScheduler) {payoff : graph.Config → ℝ} {disqualifiedPayoff : ℝ}
      {who : Player}
    (atDisqualified : ∀ config, who ∈ config.disqualified → payoff config = disqualifiedPayoff)
    (config : graph.Config) (disqualified : who ∈ config.disqualified) :
    runValue profile scheduler payoff config = disqualifiedPayoff := by
  unfold runValue
  rw [expect_congr_on_support (g := fun _ => disqualifiedPayoff) fun result member =>
    atDisqualified result (runPlan_disqualified_mono _ _ config result member disqualified),
    expect_constant]

theorem actionDistribution_support_finite (finite : graph.FiniteActions)
    (profile : graph.BehavioralProfile) (config : graph.Config) (event : graph.EventId) :
    (actionDistribution profile config event).support.Finite := by
  cases ownerEq : (graph.nodes event).actor with
  | none => rw [actionDistribution_of_ownerless _ _ ownerEq]; simp
  | some owner =>
      rw [actionDistribution_of_actor _ _ ownerEq]
      by_cases inactive : owner ∈ config.disqualified
      · rw [dite_eq_left inactive]; simp
      · rw [dite_eq_right inactive]
        exact finite.profileFiniteSupport profile _ _ _ _ _

/-- **An action that disqualifies its player can be replaced.** Suppose that a policy differs from
the player's own only by replacing actions that would disqualify the player. If the payoff is least
for a disqualified player, then the policy is at least as good from every configuration, under
every public scheduler. -/
theorem runValue_le_of_replace (finite : graph.FiniteActions)
    (profile : graph.BehavioralProfile) (who : Player) (policy : graph.BehavioralPolicy who)
    (scheduler : graph.PublicScheduler) {payoff : graph.Config → ℝ} {disqualifiedPayoff : ℝ}
    (low : ∀ config, disqualifiedPayoff ≤ payoff config)
    (atDisqualified : ∀ config, who ∈ config.disqualified → payoff config = disqualifiedPayoff)
    (replaces : ∀ (config : graph.Config) (event : graph.EventId)
      (ready : config.cut.Ready event) (actor : graph.actor? event = some who)
      (active : who ∉ config.disqualified), ∃ replace : graph.Action event → graph.Action event,
        policy event actor (graph.playerObserve who config) active =
          (profile who event actor (graph.playerObserve who config) active).map replace ∧
        ∀ action, replace action ≠ action →
          ∀ next ∈ (config.step event ready action).support, who ∈ next.disqualified)
    (config : graph.Config) :
    runValue profile scheduler payoff config ≤
      runValue (Profile.update (sig := graph.gameSignature) profile who policy) scheduler payoff
        config := by
  let improved := Profile.update (sig := graph.gameSignature) profile who policy
  suffices bounded : ∀ fuel (config : graph.Config), config.remaining = fuel →
      runValue profile scheduler payoff config ≤ runValue improved scheduler payoff config from
    bounded _ config rfl
  intro fuel
  induction fuel with
  | zero =>
      intro config remaining
      unfold runValue
      rw [remaining]
      simp only [EventGraph.runPlan, expect_pure, le_refl]
  | succ fuel ih =>
      intro config remaining
      by_cases disqualified : who ∈ config.disqualified
      · rw [runValue_of_disqualified profile scheduler atDisqualified config disqualified]
        exact le_runValue finite _ scheduler low config
      have notTerminal : ¬ config.cut.Terminal := fun terminal => by
        have := (config.terminal_iff_remaining_zero).mp terminal
        omega
      rw [runValue_step finite profile scheduler payoff config notTerminal,
        runValue_step finite improved scheduler payoff config notTerminal]
      apply expect_mono _ (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
      intro ⟨event, enabled⟩ _
      have ready : config.cut.Ready event := (EventOrder.Cut.mem_enabled _ _).mp enabled
      have stepIntegrable (action : graph.Action event) (value : graph.Config → ℝ) :
          PayoffIntegrable (config.step event ready action) value :=
        payoffIntegrable_of_finite_support _ _ (config.step_support_finite event ready action)
      have advance (action : graph.Action event) :
          expect (config.step event ready action) (runValue profile scheduler payoff) ≤
            expect (config.step event ready action) (runValue improved scheduler payoff) :=
        expect_mono (fun next member => ih next (by
          have := config.remaining_step event ready action next member
          omega)) (stepIntegrable _ _) (stepIntegrable _ _)
      obtain ⟨replace, law, bad⟩ : ∃ replace : graph.Action event → graph.Action event,
          actionDistribution improved config event =
            (actionDistribution profile config event).map replace ∧
          ∀ action, replace action ≠ action →
            ∀ next ∈ (config.step event ready action).support, who ∈ next.disqualified := by
        by_cases owned : graph.actor? event = some who
        · obtain ⟨replace, law, bad⟩ := replaces config event ready owned disqualified
          refine ⟨replace, ?_, bad⟩
          rw [actionDistribution_of_actor improved config owned,
            actionDistribution_of_actor profile config owned, dite_eq_right disqualified,
            dite_eq_right disqualified]
          simpa only [improved, Profile.update_same] using law
        · refine ⟨id, ?_, fun _ changed => (changed rfl).elim⟩
          rw [PMF.map_id]
          cases ownerEq : (graph.nodes event).actor with
          | none => rw [actionDistribution_of_ownerless _ _ ownerEq,
              actionDistribution_of_ownerless _ _ ownerEq]
          | some owner =>
              rw [actionDistribution_of_actor _ _ ownerEq, actionDistribution_of_actor _ _ ownerEq]
              have other : owner ≠ who := fun same => owned (same ▸ ownerEq)
              simp only [improved, Profile.update_of_ne _ _ other]
      have eventIntegrable (chosen : graph.BehavioralProfile) (value : graph.Config → ℝ) :
          PayoffIntegrable (eventStep chosen config event ready) value :=
        payoffIntegrable_of_finite_support _ _
          (eventStep_support_finite chosen (finite.profileFiniteSupport chosen) config event ready)
      have improvedStep : eventStep improved config event ready =
          (actionDistribution profile config event).bind fun action =>
            config.step event ready (replace action) := by
        unfold eventStep
        rw [law, PMF.bind_map]
        rfl
      have improvedIntegrable := eventIntegrable improved (runValue improved scheduler payoff)
      rw [improvedStep] at improvedIntegrable
      change expect ((actionDistribution profile config event).bind (config.step event ready)) _ ≤
        expect (eventStep improved config event ready) _
      rw [improvedStep, expect_bind_tower _ _ _ (eventIntegrable profile _),
        expect_bind_tower _ _ _ improvedIntegrable]
      have finiteActions := actionDistribution_support_finite finite profile config event
      apply expect_mono _ (payoffIntegrable_of_finite_support _ _ finiteActions)
        (payoffIntegrable_of_finite_support _ _ finiteActions)
      intro action _
      by_cases same : replace action = action
      · rw [same]
        exact advance action
      · rw [expect_congr_on_support (g := fun _ => disqualifiedPayoff) fun next member =>
          runValue_of_disqualified profile scheduler atDisqualified next
            (bad action same next member), expect_constant]
        have bound := expect_mono (μ := config.step event ready (replace action))
          (f := fun _ => disqualifiedPayoff) (g := runValue improved scheduler payoff)
          (fun next _ => le_runValue finite improved scheduler low next)
          (payoffIntegrable_constant _ _) (stepIntegrable _ _)
        rwa [expect_constant] at bound

/-- **Withholding buys nothing.** Opening the commitments at one's own publications, and playing as
before elsewhere, is at least as good from every configuration. -/
theorem honestAtPublications_runValue_le (finite : graph.FiniteActions)
    (profile : graph.BehavioralProfile) (who : Player) (honest : graph.BehavioralPolicy who)
    (decisive : graph.OpensDecisively who honest) (scheduler : graph.PublicScheduler)
    {payoff : graph.Config → ℝ} {disqualifiedPayoff : ℝ}
    (low : ∀ config, disqualifiedPayoff ≤ payoff config)
    (atDisqualified : ∀ config, who ∈ config.disqualified → payoff config = disqualifiedPayoff)
    (config : graph.Config) :
    runValue profile scheduler payoff config ≤
      runValue (Profile.update (sig := graph.gameSignature) profile who
        (graph.honestAtPublications who (profile who) honest)) scheduler payoff config := by
  refine runValue_le_of_replace finite profile who _ scheduler low atDisqualified ?_ config
  intro config event ready actor active
  by_cases publication : (graph.outputLayout event).IsPublication
  · obtain ⟨opened, opens, others⟩ := decisive config event ready actor publication active
    refine ⟨fun _ => opened, ?_, fun action changed => others action (Ne.symm changed)⟩
    rw [pmf_map_fun_const, honestAtPublications, ite_eq_left publication, opens]
  · refine ⟨id, ?_, fun _ changed => (changed rfl).elim⟩
    rw [PMF.map_id, honestAtPublications, ite_eq_right publication]

end Vegas.EventGraph
