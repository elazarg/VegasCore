module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveLocalContinuation
public import Interaction.ReactiveFiniteAssessment

@[expose] public section

/-! # A forced choice in terminal recall from every history of an information set -/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Principal : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu) (initial : PMF app.State)
  (horizon : Nat) (scheduler : app.Scheduler)

local notation "model" => menu.information initial horizon scheduler

omit [Finite Principal] in
theorem information_control (who : Principal)
    (site : (menu.information initial horizon scheduler).InformationSite who)
    (past : List app.PlayerEntry) (view : app.PlayerView)
    (seen : site.1 = some (past, view))
    (h : (menu.information initial horizon scheduler).InformationHistory who site.1) :
    ∃ remaining e, h.1.state = some ⟨remaining, some who, e⟩ ∧
      e.logs who = past ∧ e.observe app who = view := by
  obtain ⟨c, state, active⟩ := app.control_of_active initial horizon scheduler
    (menu.toRawHistory _ _ _ h.1) who (InformationModel.InformationSite.active _ site h)
  change h.1.state = some c at state
  obtain ⟨n, actor, e⟩ := c
  change actor = some who at active
  subst actor
  have info := h.2.trans seen
  change (menu.signals _ _ _).infoOf who h.1.trace = _ at info
  rw [menu.info, state, ReactiveApplication.observe, ite_eq_left rfl] at info
  exact ⟨n, e, state, congrArg Prod.fst (Option.some.inj info),
    congrArg Prod.snd (Option.some.inj info)⟩

omit [Finite Principal] in
/-- A supported decoded response at a legal callback comes from an assessed
choice at the actual information site, including off the profile's path. -/
theorem decoded_choice_at_callback (profile : ∀ i, (model).BehavioralPolicy i)
    (who : Principal) (n : Nat) (e : app.Execution)
    (trace : (menu.protocol initial horizon scheduler).Trace (some ⟨n, some who, e⟩))
    (x : app.Action) (chosen : x ∈ (menu.decodeProfile initial horizon scheduler profile who
      (e.logs who) (e.observe app who)).support) :
    ∃ (site : (model).InformationSite who), site.1 = some (e.logs who, e.observe app who) ∧
      ∃ choice ∈ (profile who site.1).support, choice.1 = some x := by
  let info := some (e.logs who, e.observe app who)
  change x ∈ (app.decodePolicy (menu.embedPolicy initial horizon scheduler who (profile who))
    (e.logs who) (e.observe app who)).support at chosen
  rw [decodePolicy, embedPolicy, PMF.map_comp] at chosen
  obtain ⟨c, supported, act⟩ := (PMF.mem_support_map_iff ..).mp chosen
  change c.1.getD ⟨none⟩ = x at act
  obtain ⟨other, legal, eq⟩ := c.2
  rw [eq, Option.getD_some] at act
  subst other
  have actual : (model).IsDecisionInfo who info := by
    refine ⟨⟨⟨_, trace⟩, ?_⟩, ?_, x, x, legal, rfl⟩
    · exact (menu.info initial horizon scheduler who trace).trans (ite_eq_left rfl)
    · intro stopped
      have impossible : some who = none := stopped.2
      cases impossible
  exact ⟨⟨info, actual⟩, rfl, c, supported, eq⟩

open Classical in
private theorem commit_response_at (profile : ∀ i, (model).BehavioralPolicy i)
    (h : (menu.protocol initial horizon scheduler).History) (who : Principal)
    (n : Nat) (e : app.Execution) (current : h.state = some ⟨n, some who, e⟩)
    (record : (model).InfoState who) (same : (model).infoOf who h.trace = record)
    (choice : (model).Choice who record) (response : app.Action) (acts : choice.1 = some response) :
    ((model).runBehavioralFrom (Profile.update (sig := (model).behavioralSignature)
      profile who ((profile who).commit record choice)) 1 h).map History.state =
      PMF.pure (some ⟨n, none, e.respond app who response⟩) := by
  subst record
  exact menu.run_commit_response initial horizon scheduler profile h who n e current choice
    response acts

open Classical in
/-- Every terminal continuation after a forced response retains both the
owner’s earlier recall and its exact response at this call. -/
theorem committed_terminal_recall (profile : ∀ i, (model).BehavioralPolicy i)
    (who : Principal) (site : (model).InformationSite who)
    (choice : (model).Choice who site.1) (response : app.Action)
    (acts : choice.1 = some response) (h : (model).InformationHistory who site.1)
    (n : Nat) (e : app.Execution) (current : h.1.state = some ⟨n, some who, e⟩)
    (final : (menu.protocol initial horizon scheduler).History)
    (supported : final ∈ ((model).runBehavioralTerminalFrom
      (menu.bounded initial horizon scheduler).wellFoundedHistories
      (Profile.update (sig := (model).behavioralSignature) profile who
        ((profile who).commit site.1 choice)) h.1).support) :
    ∃ c, final.state = some c ∧ app.terminal (some c) ∧
      (e.respond app who response).logs who <+: c.execution.logs who := by
  let bound := menu.bounded initial horizon scheduler
  let forced := Profile.update (sig := (model).behavioralSignature) profile who
    ((profile who).commit site.1 choice)
  have stopped := (model).runBehavioralTerminalFrom_support_terminal
    bound.wellFoundedHistories forced h.1 final supported
  change app.terminal final.state at stopped
  cases atEnd : final.state with
  | none => rw [atEnd] at stopped; exact stopped.elim
  | some c =>
    refine ⟨c, rfl, atEnd ▸ stopped, ?_⟩
    rw [(model).runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _ bound,
      Nat.add_comm (2 * horizon) 1, (model).runBehavioralFrom_add] at supported
    obtain ⟨next, first, rest⟩ := (PMF.mem_support_bind_iff ..).mp supported
    have member : next.state ∈ (((model).runBehavioralFrom forced 1 h.1).map
        History.state).support :=
      (PMF.mem_support_map_iff ..).mpr ⟨next, first, rfl⟩
    have forcedStep : ((model).runBehavioralFrom forced 1 h.1).map History.state =
        PMF.pure (some ⟨n, none, e.respond app who response⟩) :=
      commit_response_at menu initial horizon scheduler profile h.1 who n e current site.1 h.2
        choice response acts
    rw [forcedStep, PMF.mem_support_pure_iff] at member
    exact app.reaches_recall_prefix initial horizon scheduler
      (menu.reaches_raw initial horizon scheduler
        ((menu.protocol initial horizon scheduler).runRandomizedFor_reachesWithin
          ((model).randomizedChooser forced) _ next final rest)) _ _ member atEnd who

end Interaction.ReactiveApplication.ResponseMenu
