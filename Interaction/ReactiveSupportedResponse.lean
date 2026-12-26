module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveLocalContinuation
public import Interaction.ReactiveFiniteAssessment
public import Interaction.ReactiveMenuRationality
public import GameTheory.Analysis.Protocol.SupportedChoices

@[expose] public section

/-! # The value of single responses in a sequential equilibrium

At an information set of a sequentially rational assessment, each response in the support of the
player is as good as the mixture that the player uses, if play continues as prescribed
(`Interaction.ReactiveApplication.ResponseMenu.supported_response_eq`). The values are expected with
the beliefs of the player. So a used response is worth at least as much as any admissible policy,
also at information sets that are reached with probability zero. It is enough to compare the two in
each execution that the player considers possible
(`Interaction.ReactiveApplication.ResponseMenu.lower_le_upper_of_supported`).
-/

noncomputable section
namespace Interaction.ReactiveApplication
open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal]

/-- The state after a player has given a response at its turn. -/
def answered (app : ReactiveApplication Principal) (who : Principal) (response : app.Action) :
    app.ProtocolState → app.ProtocolState :=
  Option.map fun control =>
    ⟨control.remaining, none, control.execution.respond app who response⟩

namespace ResponseMenu

variable [Finite Principal] {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

variable (a : (menu.information initial horizon scheduler).BehavioralAssessment)
  (utility : Principal → app.ProtocolState → ℝ) (who : Principal)
  (site : (menu.information initial horizon scheduler).InformationSite who)

local notation "model" => menu.information initial horizon scheduler

/-- What the player expects at an information set if it gives a response and then play continues
as prescribed. -/
def responseValue (response : app.Action) : ℝ :=
  expect ((a.belief who site).bind fun h => app.finish initial horizon scheduler
    (menu.decodeProfile initial horizon scheduler a.strategy) (app.answered who response h.1.state))
    (utility who)

/-- What the player expects at an information set if it plays as prescribed. -/
def prescribedValue : ℝ :=
  expect ((a.belief who site).bind fun h => app.finish initial horizon scheduler
    (menu.decodeProfile initial horizon scheduler a.strategy) h.1.state) (utility who)

omit [Finite Principal] in
private theorem state_at_site (h : (model).InformationHistory who site.1) :
    ∃ n e, h.1.state = some ⟨n, some who, e⟩ := by
  obtain ⟨⟨n, actor, e⟩, here, active⟩ := app.control_of_active initial horizon scheduler
    (menu.toRawHistory initial horizon scheduler h.1) who
    (InformationModel.InformationSite.active _ site h)
  obtain rfl : actor = some who := active
  exact ⟨n, e, here⟩

private theorem value_of_run
    (profile : (i : Principal) → (model).BehavioralPolicy i)
    (law : (model).InformationHistory who site.1 → PMF app.ProtocolState)
    (projects : ∀ h : (model).InformationHistory who site.1,
      ((model).runBehavioralFrom profile (2 * horizon + 1) h.1).map History.state = law h) :
    expect ((a.belief who site).bind fun h => (model).runBehavioralTerminalFrom
        (menu.bounded initial horizon scheduler).wellFoundedHistories profile h.1)
      (fun h => utility who h.state) = expect ((a.belief who site).bind law) (utility who) := by
  change expect _ (utility who ∘ (fun h : (menu.protocol initial horizon scheduler).History =>
    h.state)) = _
  rw [← expect_map, PMF.map_bind]
  refine congrArg (fun law => expect law (utility who)) (congrArg _ (funext fun h => ?_))
  rw [(model).runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _
    (menu.bounded initial horizon scheduler)]
  exact projects h

open Classical in
private theorem value_of_choice (c : (model).Choice who site.1) :
    (a.continuationContextWith ((model).runBehavioralTerminalFrom
      (menu.bounded initial horizon scheduler).wellFoundedHistories) site
        fun h => utility who h.state).value ((a.strategy who).commit site.1 c) =
      menu.responseValue initial horizon scheduler a utility who site (c.1.getD ⟨none⟩) := by
  classical
  rw [InformationModel.BehavioralAssessment.continuationContextWith_value]
  refine menu.value_of_run initial horizon scheduler a utility who site _ _ fun h => ?_
  obtain ⟨n, e, here⟩ := menu.state_at_site initial horizon scheduler who site h
  have enough := app.trace_bound initial horizon scheduler (menu.toRawTrace _ _ _ h.1.trace)
  have split := menu.run_local_distribution_finish_of_information initial horizon scheduler
    a.strategy h.1 who n e here site.1 h.2 (PMF.pure c) (2 * horizon)
    ((Nat.le_add_left _ _).trans enough)
  rw [here]
  simp only [PMF.pure_map, PMF.pure_bind] at split
  exact split

private theorem value_of_strategy :
    (a.continuationContextWith ((model).runBehavioralTerminalFrom
      (menu.bounded initial horizon scheduler).wellFoundedHistories) site
        fun h => utility who h.state).value (a.strategy who) =
      menu.prescribedValue initial horizon scheduler a utility who site := by
  rw [InformationModel.BehavioralAssessment.continuationContextWith_value, Profile.update_eq_self]
  refine menu.value_of_run initial horizon scheduler a utility who site _ _ fun h => ?_
  rw [menu.run_eq_finish]
  exact (Nat.le_add_left _ _).trans (app.trace_bound initial horizon scheduler
    (menu.toRawTrace _ _ _ h.1.trace))

variable {a utility who site} [app.FiniteNature initial scheduler]
  (rational : a.IsSequentiallyRational
    (menu.bounded initial horizon scheduler).wellFoundedHistories fun who h => utility who h.state)

include rational

/-- **A response in the support is as good as the prescribed mixture.** -/
theorem supported_response_eq {past : List app.PlayerEntry} {view : app.PlayerView}
    (seen : site.1 = some (past, view)) {response : app.Action}
    (chosen : response ∈
      (menu.decodeProfile initial horizon scheduler a.strategy who past view).support) :
    menu.responseValue initial horizon scheduler a utility who site response =
      menu.prescribedValue initial horizon scheduler a utility who site := by
  classical
  change _ ∈ (app.decodePolicy (menu.embedPolicy initial horizon scheduler who (a.strategy who))
    past view).support at chosen
  rw [decodePolicy, embedPolicy, PMF.map_comp, ← seen] at chosen
  obtain ⟨c, supported, rfl⟩ := (PMF.mem_support_map_iff ..).1 chosen
  have same := a.supported_choice_value _ site ((model).runnerFactorsAt_terminal
    (menu.bounded initial horizon scheduler).wellFoundedHistories
    (menu.decisionRecall initial horizon scheduler).actsOnceWhereItMatters
    (menu.informationSite_allNonterminal initial horizon scheduler who site))
    (fun h => utility who h.state) (rational who site)
    (fun _ => payoffIntegrable_of_finite _ _) c supported
  rw [value_of_choice, value_of_strategy] at same
  exact same

/-- **A used response is worth at least as much as any admissible policy.** At a turn of the player,
suppose that a response in the support is worth at most `upper` in every execution that the player
cannot tell from the current one, and that another policy is worth at least `lower` in all of them.
Then `lower` is at most `upper`. The beliefs play no part. -/
theorem lower_le_upper_of_supported {n : ℕ} {e : app.Execution}
    (trace : (menu.protocol initial horizon scheduler).Trace (some ⟨n, some who, e⟩))
    {response : app.Action} (chosen : response ∈
      (menu.decodeProfile initial horizon scheduler a.strategy who (e.logs who)
        (e.observe app who)).support)
    (alternative : app.Policy) (covered : menu.Admissible initial horizon scheduler who alternative)
    {bound lower upper : ℝ} (bounded : ∀ state, |utility who state| ≤ bound)
    (above : ∀ m f, (menu.protocol initial horizon scheduler).Trace (some ⟨m, some who, f⟩) →
      f.logs who = e.logs who → f.observe app who = e.observe app who →
        expect (app.finish initial horizon scheduler
          (menu.decodeProfile initial horizon scheduler a.strategy)
          (some ⟨m, none, f.respond app who response⟩)) (utility who) ≤ upper)
    (below : ∀ m f, (menu.protocol initial horizon scheduler).Trace (some ⟨m, some who, f⟩) →
      f.logs who = e.logs who → f.observe app who = e.observe app who →
        lower ≤ expect (app.finish initial horizon scheduler (Function.update
          (menu.decodeProfile initial horizon scheduler a.strategy) who alternative)
          (some ⟨m, some who, f⟩)) (utility who)) : lower ≤ upper := by
  have active : ¬ app.terminal (some ⟨n, some who, e⟩) := fun stopped => nomatch stopped.2
  obtain ⟨site, seen⟩ := (menu.information initial horizon
    scheduler).exists_informationSite_of_active who ⟨_, trace⟩ active rfl
  have seen : site.1 = some (e.logs who, e.observe app who) :=
    seen.trans ((menu.info initial horizon scheduler who trace).trans (ite_eq_left rfl))
  have same (h : (menu.information initial horizon scheduler).InformationHistory who site.1) :
      ∃ m f, h.1.state = some ⟨m, some who, f⟩ ∧ f.logs who = e.logs who ∧
        f.observe app who = e.observe app who := by
    obtain ⟨m, f, here⟩ := menu.state_at_site initial horizon scheduler who site h
    have info := (menu.info initial horizon scheduler who h.1.trace).symm.trans (h.2.trans seen)
    rw [here] at info
    have pair := Prod.mk.inj (Option.some.inj ((ite_eq_left rfl).symm.trans info))
    exact ⟨m, f, here, pair.1, pair.2⟩
  have average (law : (menu.information initial horizon scheduler).InformationHistory who site.1 →
      PMF app.ProtocolState) : expect ((a.belief who site).bind law) (utility who) =
        expect (a.belief who site) fun h => expect (law h) (utility who) :=
    expect_bind_tower_bounded _ _ _ bounded
  have used := menu.supported_response_eq initial horizon scheduler rational seen chosen
  have best := menu.sequentiallyRational_finish initial horizon scheduler a
    (menu.decodeProfile initial horizon scheduler a.strategy)
    (menu.decodeProfile_admissible initial horizon scheduler a.strategy)
    (fun h i => congrFun (menu.restrict_decode_embedPolicy initial horizon scheduler i
      (a.strategy i)) _) utility
    ((a.isSequentiallyRational_iff_truncated_of_bounded _
      (menu.bounded initial horizon scheduler) _).mp rational) who site alternative covered
  refine le_trans ?_ (best.trans (used.symm.le.trans ?_))
  · rw [average]
    refine (expect_constant (a.belief who site) lower).symm.le.trans (expect_mono (fun h _ => ?_)
      (payoffIntegrable_constant _ _) (payoffIntegrable_of_finite _ _))
    obtain ⟨m, f, here, logs, view⟩ := same h
    rw [here]
    exact below m f (here ▸ h.1.trace) logs view
  · rw [responseValue, average]
    refine expect_le_const _ _ (payoffIntegrable_of_finite _ _) _ fun h _ => ?_
    obtain ⟨m, f, here, logs, view⟩ := same h
    rw [here]
    exact above m f (here ▸ h.1.trace) logs view

/-- If all histories of the information set end in one state, then the beliefs play no part. -/
theorem supported_response_value (n : Nat) (e : app.Execution)
    (seen : site.1 = some (e.logs who, e.observe app who))
    (determined : ∀ h : (model).InformationHistory who site.1,
      h.1.state = some ⟨n, some who, e⟩) (x : app.Action) :
    let p := menu.decodeProfile initial horizon scheduler a.strategy
    x ∈ (p who (e.logs who) (e.observe app who)).support →
      expect (app.finish initial horizon scheduler p (some ⟨n, none, e.respond app who x⟩))
        (utility who) = expect (app.finish initial horizon scheduler p (some ⟨n, some who, e⟩))
          (utility who) := by
  intro p chosen
  have same := menu.supported_response_eq initial horizon scheduler rational seen chosen
  unfold responseValue prescribedValue at same
  simp only [determined, answered, Option.map_some, PMF.bind_const] at same
  exact same

end ResponseMenu

end Interaction.ReactiveApplication
