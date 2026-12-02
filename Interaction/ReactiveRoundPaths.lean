module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveLocalContinuation
public import Interaction.ReactiveRoundReachability

@[expose] public section

/-! # Positive conditional history paths from supported physical rounds -/

noncomputable section
namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Principal : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

variable (profile : ∀ who, (menu.information initial horizon scheduler).BehavioralPolicy who)

/-- A supported environment move can be taken from the supplied raw history. -/
theorem history_environment (root : (menu.protocol initial horizon scheduler).History)
    (n : Nat) (e next : app.Execution)
    (atRoot : root.state = some ⟨n + 1, none, e⟩) (cmd : app.Command)
    (chosen : cmd ∈ (scheduler e.environmentRecall (e.observeEnvironment app)).support)
    (moved : next ∈ (e.environmentStep app cmd).support) :
    ∃ h ∈ ((menu.information initial horizon scheduler).runBehavioralFrom profile 1 root).support,
      h.state = some ⟨n, cmd.actor? app, next⟩ := by
  apply (PMF.mem_support_map_iff History.state _ _).1
  rw [menu.run_map_controlSteps, Function.iterate_one, PMF.pure_bind, atRoot]
  exact (PMF.mem_support_bind_iff ..).2 ⟨cmd, chosen, (PMF.mem_support_map_iff ..).2
    ⟨next, moved, rfl⟩⟩

theorem history_response (root : (menu.protocol initial horizon scheduler).History)
    (n : Nat) (e : app.Execution) (who : Principal)
    (atRoot : root.state = some ⟨n, some who, e⟩) (x : app.Action)
    (played : x ∈ (menu.decodeProfile initial horizon scheduler profile who
      (e.logs who) (e.observe app who)).support) :
    ∃ h ∈ ((menu.information initial horizon scheduler).runBehavioralFrom profile 1 root).support,
      h.state = some ⟨n, none, e.respond app who x⟩ := by
  apply (PMF.mem_support_map_iff History.state _ _).1
  rw [menu.run_one_response initial horizon scheduler profile root who n e atRoot]
  exact (PMF.mem_support_map_iff ..).2 ⟨x, played, rfl⟩

/-- A positive-probability path of whole rounds lifts to a positive-probability
descendant of any history with the specified idle control. Activations consume a
second raw transition, so the raw path length depends on the realized commands. -/
theorem history_runRounds (root : (menu.protocol initial horizon scheduler).History)
    (reserve count : Nat) (e z : app.Execution)
    (atRoot : root.state = some ⟨reserve + count, none, e⟩)
    (path : z ∈ (app.runRounds scheduler
      (menu.decodeProfile initial horizon scheduler profile) count e).support) :
    ∃ fuel, ∃ h ∈ ((menu.information initial horizon scheduler).runBehavioralFrom
      profile fuel root).support,
      h.state = some ⟨reserve, none, z⟩ := by
  induction count generalizing root e with
  | zero =>
    cases (PMF.mem_support_pure_iff ..).1 path
    exact ⟨0, root, (PMF.mem_support_pure_iff ..).2 rfl, atRoot⟩
  | succ count ih =>
    obtain ⟨middle, step, rest⟩ := (PMF.mem_support_bind_iff ..).1 path
    obtain ⟨cmd, chosen, dispatch⟩ := (PMF.mem_support_bind_iff ..).1 step
    obtain ⟨pending, moved, resumed⟩ := (PMF.mem_support_bind_iff ..).1 dispatch
    obtain ⟨h, reached, state⟩ := menu.history_environment initial horizon scheduler profile
      root (reserve + count) e pending atRoot cmd chosen moved
    have after : ∃ n, ∃ k ∈ ((menu.information initial horizon scheduler).runBehavioralFrom
        profile n root).support,
        k.state = some ⟨reserve + count, none, middle⟩ := by
      change middle ∈ (app.resume _ (cmd.actor? app) pending).support at resumed
      cases actor : cmd.actor? app with
      | none =>
        rw [actor, resume, PMF.mem_support_pure_iff] at resumed
        exact ⟨1, h, reached, by rw [state, actor, resumed]⟩
      | some who =>
        rw [actor] at resumed state
        obtain ⟨x, played, rfl⟩ := (PMF.mem_support_map_iff ..).1 resumed
        obtain ⟨k, took, final⟩ := menu.history_response initial horizon scheduler profile
          h _ pending who state x played
        refine ⟨1 + 1, k, ?_, final⟩
        rw [(menu.information initial horizon scheduler).runBehavioralFrom_add]
        exact (PMF.mem_support_bind_iff ..).2 ⟨h, reached, took⟩
    obtain ⟨n, k, first, valid⟩ := after
    obtain ⟨m, last, later, final⟩ := ih k middle valid rest
    refine ⟨n + m, last, ?_, final⟩
    rw [(menu.information initial horizon scheduler).runBehavioralFrom_add]
    exact (PMF.mem_support_bind_iff ..).2 ⟨k, first, later⟩

/-- A supported physical prefix followed by an activation has a corresponding
protocol history of positive reach under the same behavioral strategy. -/
theorem active_history_of_rounds (count reserve : Nat) (budget : reserve + 1 + count = horizon)
    (e next : app.Execution) (who : Principal)
    (reached : e ∈ (app.roundsFrom initial scheduler
      (menu.decodeProfile initial horizon scheduler profile) count).support)
    (chosen : .activate who ∈ (scheduler e.environmentRecall (e.observeEnvironment app)).support)
    (moved : next ∈ (e.environmentStep app (.activate who)).support) :
    ∃ h : (menu.protocol initial horizon scheduler).History,
      h.state = some ⟨reserve, some who, next⟩ ∧
      0 < ((menu.information initial horizon scheduler).historyReachWeight profile h).toReal := by
  let proto := menu.protocol initial horizon scheduler
  let model := menu.information initial horizon scheduler
  obtain ⟨s, initialMass, path⟩ := (PMF.mem_support_bind_iff ..).mp reached
  have first : some (⟨horizon, none, Execution.initial app s⟩ : app.Control) ∈
      ((model.runBehavioralFrom profile 1 proto.initHistory).map History.state).support := by
    rw [menu.run_map_controlSteps, Function.iterate_one, PMF.pure_bind]
    exact (PMF.mem_support_map_iff ..).2 ⟨s, initialMass, rfl⟩
  obtain ⟨root, start, atRoot⟩ := (PMF.mem_support_map_iff ..).mp first
  obtain ⟨k, idle, steps, atIdle⟩ := menu.history_runRounds initial horizon scheduler profile root
    (reserve + 1) count _ e (budget.symm ▸ atRoot) path
  obtain ⟨h, active, atH⟩ := menu.history_environment initial horizon scheduler profile idle
    reserve e next atIdle (.activate who) chosen moved
  change h.state = some ⟨reserve, some who, next⟩ at atH
  refine ⟨h, atH, ?_⟩
  have supported : h ∈
      (model.runBehavioralFrom profile (1 + (k + 1)) proto.initHistory).support := by
    rw [model.runBehavioralFrom_add]
    apply (PMF.mem_support_bind_iff ..).2
    refine ⟨root, start, ?_⟩
    rw [model.runBehavioralFrom_add]
    exact (PMF.mem_support_bind_iff ..).2 ⟨idle, steps, active⟩
  have live : ¬ proto.terminal h.state := by
    rw [atH]
    intro stopped
    have impossible : some who = none := stopped.2
    cases impossible
  have depth := (model.terminal_or_trace_length_eq_of_mem_support_runBehavioralFrom
    profile _ _ _ supported).resolve_left live
  change h.trace.length = 0 + _ at depth
  rw [Nat.zero_add] at depth
  change 0 < (model.runBehavioral profile h.trace.length h).toReal
  rw [depth]
  exact ENNReal.toReal_pos ((PMF.mem_support_iff ..).mp supported) (PMF.apply_ne_top _ _)

end Interaction.ReactiveApplication.ResponseMenu
