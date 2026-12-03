module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.LedgerClient

@[expose] public section

/-! # The first callback of the periodic Odds–Evens service -/

noncomputable section

namespace Vegas.Examples.OddsEvensLedgerClient

open OddsEvens EventGraphRuntime EventGraph Interaction GameTheory.Math.Probability

local notation "schedule" => OddsEvensService.scheduler
local notation "leakRule" => OddsEvensService.leaks
local notation "limits" => OddsEvensService.timeouts
local notation "startLaw" => OddsEvensService.initial

/-- The initial application of the two-binding service. -/
def startingApplication : EventGraphRuntime.State compiled :=
  State.initial (setup.eventInputs (Env.empty (CellVal simpleExpr)))

private theorem startLaw_eq : startLaw = PMF.pure startingApplication := by
  change (PMF.pure _).map _ = _
  rw [PMF.pure_map]
  rfl

/-- Record a scheduler action at its actual pre-command view. -/
def recordCommand (execution : app.Execution) (command : app.Command) : app.Execution :=
  { execution with environmentRecall := execution.environmentRecall ++
    [⟨execution.observeEnvironment app, command⟩] }

theorem recordCommand_length (execution : app.Execution) (command : app.Command) :
    (recordCommand execution command).environmentRecall.length =
      execution.environmentRecall.length + 1 := by
  simp [recordCommand]

theorem scheduled_environment_round (execution : app.Execution)
    (players : Player → app.Policy) (command : EnvironmentCommand compiled)
    (state : EventGraphRuntime.State compiled)
    (selected : schedule execution.environmentRecall (execution.observeEnvironment app) =
      PMF.pure (.application command))
    (result : app.environment execution.application command = PMF.pure state) :
    app.round schedule players execution =
      PMF.pure {recordCommand execution (.application command) with application := state} := by
  simp only [ReactiveApplication.round, selected, PMF.pure_bind, ReactiveApplication.dispatch,
    ReactiveApplication.Execution.environmentStep, result, PMF.pure_map,
    ReactiveApplication.Command.actor?, ReactiveApplication.resume]
  rfl

theorem scheduled_wait_round (execution : app.Execution) (players : Player → app.Policy)
    (selected : schedule execution.environmentRecall (execution.observeEnvironment app) =
      PMF.pure .wait) :
    app.round schedule players execution = PMF.pure (recordCommand execution .wait) := by
  simp only [ReactiveApplication.round, selected, ReactiveApplication.dispatch,
    ReactiveApplication.Execution.environmentStep, PMF.pure_map, PMF.pure_bind,
    ReactiveApplication.Command.actor?, ReactiveApplication.resume]
  rfl

theorem no_automatic_ready (state : EventGraphRuntime.State compiled)
    (alive : state.config.defaulted = ∅) (event : compiled.EventId) :
    ¬ state.AutomaticReady event := by
  intro automatic
  obtain ⟨_, _, defaulted⟩ := automatic.owned
  rw [alive] at defaulted
  exact Finset.notMem_empty _ defaulted

/-- Before the first possible deadline, expiry is idle when no owner has defaulted. -/
theorem early_expiry (state : EventGraphRuntime.State compiled)
    (alive : state.config.defaulted = ∅) (clock : state.clock < 6) (event : compiled.EventId) :
    app.environment state (.expire event) = PMF.pure state := by
  change (environmentStep limits state (.expire event)).map State.drain = _
  have unchanged : environmentStep limits state (.expire event) = PMF.pure state := by
    by_cases ready : state.config.cut.Ready event
    · cases entered : state.activatedAt event with
      | none => exact environmentStep_expire_of_not_activated limits state event ready entered
      | some current =>
        apply environmentStep_expire_of_not_due limits state event ready current entered
        change ¬ 6 ≤ state.clock - current
        omega
    · exact environmentStep_expire_of_not_ready limits state event ready
  rw [unchanged, PMF.pure_map, state.drain_eq_of_clear (no_automatic_ready state alive)]

private theorem initial_not_ready (event : compiled.EventId) (different : event ≠ eventId 0) :
    ¬ startingApplication.config.cut.Ready event := by
  change Fin 4 at event
  fin_cases event
  · exact (different rfl).elim
  all_goals decide

local notation "commandAt" => PeriodicService.command compiled (Equiv.refl Bool) leakRule

/-- Two calendar cycles leave both the slot and the parity of the cycle unchanged. -/
theorem command_two_cycles_later (view : app.EnvironmentView) (cursor : Nat) :
    commandAt (cursor + 142) view = commandAt cursor view := by
  have slot : (cursor + 142) % PeriodicService.width = cursor % PeriodicService.width := by
    change (cursor + 142) % 71 = cursor % 71
    omega
  have parity : (cursor + 142) / PeriodicService.width % 2 =
      cursor / PeriodicService.width % 2 := by
    change (cursor + 142) / 71 % 2 = cursor / 71 % 2
    have cycles : (cursor + 142) / 71 = cursor / 71 + 2 := by omega
    rw [cycles]
    omega
  simp only [PeriodicService.command, PeriodicService.calendarCommand, slot, parity]

/-- Before the first owner callback, an empty queue leaves only waits, expiry
checks, and a single clock advance. This also describes later quiet intervals
at the same slots of an even cycle. -/
theorem quiet_calendar_commands (view : app.EnvironmentView) (cursor : Nat)
    (wait : app.pendingHeadCommand view = .wait) (bound : cursor < 135) :
    (commandAt cursor view = .wait ∧ cursor ≠ 70) ∨
      (∃ event, commandAt cursor view = .application (.expire event) ∧ cursor < 70) ∨
      (commandAt cursor view = .application .advanceClock ∧ cursor = 70) := by
  by_cases beforeQueue : cursor < 64
  · refine Or.inl ⟨?_, by omega⟩
    have selected := PeriodicService.processing_command (graph := compiled)
      (roster := Equiv.refl Bool) (leaks := leakRule) 0 cursor view beforeQueue
    simp only [Nat.zero_mul, Nat.zero_add] at selected
    change commandAt cursor view = app.pendingHeadCommand view at selected
    exact selected.trans wait
  by_cases firstCycle : cursor < 71
  · interval_cases cursor
    · exact Or.inl ⟨rfl, by decide⟩
    · exact Or.inl ⟨rfl, by decide⟩
    · exact Or.inr (Or.inl ⟨eventId 0, rfl, by decide⟩)
    · exact Or.inr (Or.inl ⟨eventId 1, rfl, by decide⟩)
    · exact Or.inr (Or.inl ⟨eventId 2, rfl, by decide⟩)
    · exact Or.inr (Or.inl ⟨eventId 3, rfl, by decide⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · refine Or.inl ⟨?_, by omega⟩
    have within : cursor - 71 < 64 := by omega
    have selected := PeriodicService.processing_command (graph := compiled)
      (roster := Equiv.refl Bool) (leaks := leakRule) 1 (cursor - 71) view within
    change commandAt (71 + (cursor - 71)) view = app.pendingHeadCommand view at selected
    rwa [show 71 + (cursor - 71) = cursor by omega, wait] at selected

theorem wait_of_empty_queue (execution : app.Execution) (pending : execution.network.pending = []) :
    app.pendingHeadCommand (execution.observeEnvironment app) = .wait := by
  simp [ReactiveApplication.pendingHeadCommand,
    ReactiveApplication.Execution.observeEnvironment, MessageNetwork.publicView, pending]

private theorem idle_prefix (cursor : Nat) (bound : cursor ≤ 135) :
    ∃ execution,
      (∀ players, app.roundsFrom startLaw schedule players cursor = PMF.pure execution) ∧
      execution.environmentRecall.length = cursor ∧
      execution.application = {startingApplication with clock := if 70 < cursor then 1 else 0} ∧
      execution.network = .empty ∧ execution.receipts = [] ∧ ∀ who, execution.logs who = [] := by
  induction cursor with
  | zero =>
    refine ⟨ReactiveApplication.Execution.initial app startingApplication, ?_,
      rfl, rfl, rfl, rfl, ?_⟩
    · intro players
      simp only [ReactiveApplication.roundsFrom, startLaw_eq, PMF.pure_bind,
        ReactiveApplication.runRounds]
    · intro who
      rfl
  | succ cursor ih =>
    obtain ⟨execution, law, length, state, network, receipts, logs⟩ := ih (by omega)
    let view := execution.observeEnvironment app
    have commandLaw :
        schedule execution.environmentRecall view = PMF.pure (commandAt cursor view) := by
      rw [OddsEvensService.scheduler, PeriodicService.scheduler, length]
    obtain ⟨selected, beforeTick⟩ | ⟨event, selected, expiry⟩ | ⟨selected, rfl⟩ :=
      quiet_calendar_commands view cursor (wait_of_empty_queue execution (by rw [network]; rfl))
        (by omega)
    all_goals
      have selectedLaw := commandLaw.trans (congrArg PMF.pure selected)
    · refine ⟨recordCommand execution .wait, ?_, ?_, ?_, network, receipts, logs⟩
      · intro players
        rw [ReactiveApplication.roundsFrom_succ, law players, PMF.pure_bind,
          scheduled_wait_round _ _ selectedLaw]
      · rw [recordCommand_length, length]
      · have clock : (if 70 < cursor then (1 : Nat) else 0) =
            (if 70 < cursor + 1 then 1 else 0) := by
          by_cases advanced : 70 < cursor
          · simp only [ite_eq_left advanced, ite_eq_left (show 70 < cursor + 1 by omega)]
          · simp only [ite_eq_right advanced, ite_eq_right (show ¬ 70 < cursor + 1 by omega)]
        exact state.trans (congrArg (fun t => {startingApplication with clock := t}) clock)
    · have before : execution.application = startingApplication := by
        rw [state, ite_eq_right (by omega : ¬ 70 < cursor)]
        rfl
      have unchanged : app.environment execution.application (.expire event) =
          PMF.pure execution.application := by
        rw [before]
        exact early_expiry _ rfl (by decide) _
      refine ⟨recordCommand execution (.application (.expire event)), ?_, ?_, ?_,
        network, receipts, logs⟩
      · intro players
        rw [ReactiveApplication.roundsFrom_succ, law players, PMF.pure_bind,
          scheduled_environment_round _ _ _ _ selectedLaw unchanged]
        rfl
      · rw [recordCommand_length, length]
      · change execution.application = _
        rw [before, ite_eq_right (by omega : ¬ 70 < cursor + 1)]
        rfl
    · have before : execution.application = startingApplication := by
        rw [state, ite_eq_right (by decide : ¬ 70 < 70)]
        rfl
      have changed : app.environment execution.application .advanceClock =
          PMF.pure {startingApplication with clock := 1} := by
        rw [before]
        exact reactiveApplication_tick_eq_pure limits leakRule startingApplication
          (no_automatic_ready _ rfl)
      refine ⟨{recordCommand execution (.application .advanceClock) with
        application := {startingApplication with clock := 1}}, ?_, ?_, rfl,
        network, receipts, logs⟩
      · intro players
        rw [ReactiveApplication.roundsFrom_succ, law players, PMF.pure_bind,
          scheduled_environment_round _ _ _ _ selectedLaw changed]
      · exact (recordCommand_length _ _).trans (congrArg (· + 1) length)

/-- The periodic scheduler's first callback submits Even's commitment with
the fair bit law and an empty preceding response recall. -/
theorem periodic_first_activation :
    ∃ before : app.Execution,
      app.roundsFrom startLaw schedule policy 135 = PMF.pure before ∧
      before.application.clock = 1 ∧ before.network = .empty ∧
      (∀ who, before.logs who = []) ∧
      app.roundsFrom startLaw schedule policy 136 = (uniformLaw Bool).map
        (fun bit =>
          ({before with environmentRecall := before.environmentRecall ++
            [⟨before.observeEnvironment app, .activate even⟩]} : app.Execution).respond
              app even (reactiveBinding limits leakRule even (eventId 0) BaseTy.bool
                (.success bit) 0)) := by
  obtain ⟨before, allPrior, length, state, empty, _, logs⟩ := idle_prefix 135 (by decide)
  have prior := allPrior policy
  let activated : app.Execution := {before with environmentRecall := before.environmentRecall ++
    [⟨before.observeEnvironment app, .activate even⟩]}
  refine ⟨before, prior, ?_, empty, logs, ?_⟩
  · rw [state]
    rfl
  change app.roundsFrom startLaw schedule policy (135 + 1) = (uniformLaw Bool).map
    (fun bit => activated.respond app even
      (reactiveBinding limits leakRule even (eventId 0) BaseTy.bool (.success bit) 0))
  have selected : schedule before.environmentRecall (before.observeEnvironment app) =
      PMF.pure (.activate even) := by
    change PMF.pure (PeriodicService.command compiled (Equiv.refl Bool) leakRule
      before.environmentRecall.length (before.observeEnvironment app)) = _
    rw [length]
    rfl
  rw [ReactiveApplication.roundsFrom_succ, prior, PMF.pure_bind,
    ReactiveApplication.round, selected, PMF.pure_bind]
  have pendingObservation : app.observePending even (before.observationContext _) =
      PMF.pure (∅ : Finset (MessageId Player)) := rfl
  simp only [ReactiveApplication.dispatch, ReactiveApplication.Execution.environmentStep,
    ReactiveApplication.Command.actor?, pendingObservation, PMF.pure_map,
    MessageNetwork.learn_empty, PMF.pure_bind, ReactiveApplication.resume]
  change app.invoke policy even activated = _
  let view := (activated.observe app even).ledgerOnly app
  let past := (activated.logs even).map (ReactiveApplication.PlayerEntry.ledgerOnly app)
  have inactive : even ∉ view.application.publicView.observation.defaulted := by
    change even ∉ before.application.config.defaulted
    rw [state]
    decide
  have turn : view.application.publicView.ownTurn? even = some (eventId 0) := by
    apply PublicView.ownTurn?_of_ownTurn
    refine ⟨?_, rfl, ?_⟩
    · change before.application.publicView.EventReady (eventId 0)
      rw [state]
      decide
    · intro event ready _
      by_contra different
      have notReady := initial_not_ready event different
      apply notReady
      change before.application.publicView.EventReady event at ready
      rw [state] at ready
      exact ⟨Finset.notMem_empty event, by
        intro pred member
        exact (List.not_mem_nil (ready.2 pred member)).elim⟩
  have unrecorded : eventRecorded timeouts leakRule past (eventId 0) = false := by
    change eventRecorded timeouts leakRule
      ((before.logs even).map (ReactiveApplication.PlayerEntry.ledgerOnly app)) (eventId 0) = false
    rw [logs]
    rfl
  have preferred : view.application.candidates
      (.prepared (view.application.publicView.bindingCount even)) = .fresh := by
    change before.application.candidates.lookup
      (even, .prepared (before.application.publicView.bindingCount even)) = .fresh
    rw [state]
    exact State.initial_candidate _ _ _
  have counted : view.application.publicView.bindingCount even = 0 := by
    change before.application.publicView.bindingCount even = 0
    rw [state]
    rfl
  have canonical : canonicalFreshSlot even view.application = some 0 :=
    (canonicalFreshSlot_canonical even _ preferred).trans (congrArg some counted)
  unfold ReactiveApplication.invoke
  change ((respond even past view).map (activated.respond app even)) = _
  simp only [respond, ite_eq_right inactive, turn, unrecorded, Bool.false_eq_true, ↓reduceIte,
    PMF.map_comp, Function.comp_def]
  congr 1
  funext bit
  congr 1
  exact canonicalServiceDecision_binding limits leakRule even past view (eventId 0)
    BaseTy.bool rfl rfl rfl inactive 0 canonical (.success bit)

/-- The execution immediately before the first callback has advanced the
clock once while retaining the initial graph state and network. -/
theorem periodic_before_first_activation (execution : app.Execution)
    (law : app.roundsFrom startLaw schedule policy 135 = PMF.pure execution) :
    execution.environmentRecall.length = 135 ∧
      execution.application =
        {State.initial (graph := compiled)
          (setup.eventInputs (Env.empty (CellVal simpleExpr))) with clock := 1} ∧
      execution.network = .empty ∧ execution.receipts = [] ∧
      ∀ who, execution.logs who = [] := by
  obtain ⟨before, allPrior, length, state, empty, receipts, logs⟩ := idle_prefix 135 (by decide)
  have prior := allPrior policy
  have support : execution ∈ (PMF.pure execution).support :=
    (PMF.mem_support_pure_iff _ _).mpr rfl
  have same : execution = before := (PMF.mem_support_pure_iff _ _).mp
    (prior ▸ law.symm ▸ support)
  subst execution
  exact ⟨length, state, empty, receipts, logs⟩

/-- Before the first scheduled callback, the initialized run is independent
of the players' response policies. -/
theorem periodic_first_activation_prior (players : Player → app.Policy)
    (execution : app.Execution)
    (prior : app.roundsFrom startLaw schedule policy 135 = PMF.pure execution) :
    app.roundsFrom startLaw schedule players 135 = PMF.pure execution := by
  obtain ⟨before, laws, _⟩ := idle_prefix 135 (by decide)
  exact (laws players).trans ((laws policy).symm.trans prior)

end Vegas.Examples.OddsEvensLedgerClient
