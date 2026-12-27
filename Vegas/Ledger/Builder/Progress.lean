module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Builder.Reserved
public import Vegas.Ledger.Contract.Progress
public import Vegas.Ledger.Contract.AutomaticInvariant

@[expose] public section

/-! # Progress under arbitrary reactive player and network policies

The ledger advances the application clock only at explicit ticks. Player
responses and network choices preserve completed events and live ready
times. These laws do not assume prescribed behavior or successful inclusion.
-/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- Zero-time automatic completions preserve the progress already made. -/
theorem State.RunProgress.drain {inputs : graph.Inputs} {ticks : Nat}
    {before after : State graph} (progress : State.RunProgress inputs ticks before after) :
    State.RunProgress inputs ticks before after.drain := by
  have completed := State.drainFuel_completed_subset after.config.remaining after
  refine ⟨progress.invariant.drain, progress.completed.trans completed,
    after.drain_tables.2.2.trans progress.clock, ?_⟩
  intro event entered activated unfinished
  exact progress.invariant.drain_readySince_of_not_completed event entered
    (progress.activated event entered activated (fun done => unfinished (completed done)))
    unfinished

/-- Automatic completion after an accepted packet preserves the clock. -/
theorem reactiveApplication_handle_clock (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state next : State graph) (message : Message Player (EnvelopeContent graph))
    (accepted : (reactiveApplication deadlines leaks).handle state message = some next) :
    next.clock = state.clock := by
  obtain ⟨onLedger, handled, nextEq⟩ := reactiveHandle_packet accepted
  rw [← nextEq, onLedger.drain_tables.2.2]
  exact (handle_clock_readySince deadlines state onLedger ⟨message.id, message.payload.packet⟩
    handled).1

/-- Application time advances only by the ledger command's explicit ticks. -/
theorem reactiveApplication_environment_clock (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state next : State graph) (command : EnvironmentCommand graph)
    (supported : next ∈ ((reactiveApplication deadlines leaks).environment state
      command).support) :
    next.clock = state.clock + command.clockTicks := by
  change next ∈ ((environmentStep deadlines state command).map State.drain).support at supported
  obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ supported
  rw [onLedger.drain_tables.2.2]
  exact environmentStep_clock deadlines state onLedger command moved

theorem reactive_respond_progress (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : graph.Inputs)
    (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (action : (reactiveApplication deadlines leaks).Action)
    (invariant : execution.application.Invariant inputs) :
    State.RunProgress inputs 0 execution.application
      (execution.respond (reactiveApplication deadlines leaks) who action).application := by
  rcases action with ⟨transmission⟩
  cases transmission with
  | none => exact .refl invariant
  | some submission =>
      change State.RunProgress inputs 0 execution.application
        (submitStep (submission.prepared.register execution.application who) who
          submission.prepared.packet)
      have facts := submission.prepared.register_facts who execution.application
      have publicEq : State.publicView
          (submitStep (submission.prepared.register execution.application who) who
            submission.prepared.packet) =
            execution.application.publicView := by
        rw [submitStep_publicView, facts.2]
      have configEq := (submitStep_config
        (submission.prepared.register execution.application who) who
          submission.prepared.packet).trans facts.1
      have clockEq := congrArg PublicView.clock publicEq
      have activationEq := congrArg PublicView.readySince publicEq
      dsimp only [State.publicView] at clockEq activationEq
      refine ⟨invariant.copy configEq clockEq activationEq, ?_, ?_, ?_⟩
      · rw [configEq]
      · simpa only [Nat.add_zero] using clockEq
      · intro event entered activated _
        rw [activationEq]
        exact activated

def reactiveTicks (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) :
      (reactiveApplication deadlines leaks).Command → Nat
  | .application .advanceClock => 1
  | _ => 0

/-- A player response never moves the clock. -/
theorem reactive_respond_clock (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (action : (reactiveApplication deadlines leaks).Action) :
    (execution.respond (reactiveApplication deadlines leaks) who action).application.clock =
      execution.application.clock := by
  rcases action with ⟨transmission⟩
  cases transmission with
  | none => rfl
  | some material =>
      exact congrArg PublicView.clock
        (reactiveApplication_submit_publicView deadlines leaks execution.application who material)

/-- **Only explicit clock commands advance time.** Every builder command
moves the clock by its tick count: one for the application's `EnvironmentCommand.advanceClock`,
zero for activation, inclusion, waiting, sampling and expiry. No invariant is
assumed. -/
theorem reactive_environmentStep_clock (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (reached : next ∈ (execution.environmentStep (reactiveApplication deadlines leaks)
      command).support) :
    next.application.clock = execution.application.clock + reactiveTicks deadlines leaks command
      := by
  cases command with
  | wait =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      rfl
  | activate who =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨selected, _, rfl⟩ := PMF.support_map .. ▸ supported
      rfl
  | «include» id =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      change (execution.includePending (reactiveApplication deadlines leaks)
        id).application.clock =
        execution.application.clock + 0
      unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
      cases found : execution.network.lookup id with
      | none => rfl
      | some message =>
          change (((reactiveApplication deadlines leaks).handle execution.application
            message).getD execution.application).clock = _
          cases accepted : (reactiveApplication deadlines leaks).handle execution.application
              message with
          | none => rfl
          | some state =>
              exact reactiveApplication_handle_clock deadlines leaks execution.application state
                message accepted
  | application command =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨state, changed, rfl⟩ := PMF.support_map .. ▸ supported
      have clock := reactiveApplication_environment_clock deadlines leaks execution.application
        state command changed
      cases command <;> simpa [reactiveTicks, EnvironmentCommand.clockTicks] using clock

theorem reactive_include_progress (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : graph.Inputs)
    (execution : (reactiveApplication deadlines leaks).Execution) (id : MessageId Player)
    (invariant : execution.application.Invariant inputs) :
    State.RunProgress inputs 0 execution.application
      (execution.includePending (reactiveApplication deadlines leaks) id).application := by
  unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
  cases found : execution.network.lookup id with
  | none => exact .refl invariant
  | some message =>
      change State.RunProgress inputs 0 execution.application
        (((reactiveApplication deadlines leaks).handle execution.application
          message).getD execution.application)
      cases accepted : (reactiveApplication deadlines leaks).handle execution.application
          message with
      | none => exact .refl invariant
      | some next =>
          obtain ⟨onLedger, handled, nextEq⟩ := reactiveHandle_packet accepted
          rw [← nextEq]
          exact (handle_progress deadlines inputs _ onLedger
            ⟨message.id, message.payload.packet⟩ invariant handled).drain

theorem reactive_environment_progress (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : graph.Inputs)
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (invariant : execution.application.Invariant inputs)
    (reached : next ∈ (execution.environmentStep (reactiveApplication deadlines leaks)
      command).support) :
    State.RunProgress inputs (reactiveTicks deadlines leaks command)
      execution.application next.application := by
  cases command with
  | wait =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact .refl invariant
  | activate who =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨selected, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact .refl invariant
  | «include» id =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact reactive_include_progress deadlines leaks inputs execution id invariant
  | application command =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨state, changed, rfl⟩ := PMF.support_map .. ▸ supported
      change state ∈ ((environmentStep deadlines execution.application command).map
        State.drain).support at changed
      obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ changed
      apply State.RunProgress.drain
      refine ⟨environmentStep_invariant deadlines execution.application onLedger
        command invariant moved,
        environmentStep_completed_subset deadlines execution.application onLedger command moved,
        ?_, ?_⟩
      · have clock := environmentStep_clock deadlines execution.application onLedger command moved
        cases command <;> simpa [reactiveTicks, EnvironmentCommand.clockTicks] using clock
      · exact environmentStep_readySince_of_not_completed deadlines
          execution.application onLedger command invariant moved

end Vegas.Ledger
