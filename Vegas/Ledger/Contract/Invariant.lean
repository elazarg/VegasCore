module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Basic

@[expose] public section

/-! # Reachability and ready times in the contract

The contract carries an ideal `EventGraph.Config` beside
its public message state.  This module records the small invariant that a proof
about a builder needs: the configuration is graph-reachable, ready times are
present exactly for ready strategic events, and no timestamp lies in the
future.  Candidate provenance and obligations of the builder deliberately do
not belong to this invariant.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction Vegas.EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

namespace Ledger

namespace State

/-- The ledger facts shared by message inclusion, chance execution, and
deadline expiry.  `inputs` fixes the separately supplied setup.informationGraph. -/
structure Invariant (inputs : graph.Inputs) (state : State graph) : Prop where
  reachable : state.config.Reachable inputs
  readySince_iff : ∀ event,
    (state.readySince event).isSome = true ↔
      state.config.cut.Ready event ∧ (graph.actor? event).isSome = true
  readySince_le : ∀ event entered,
    state.readySince event = some entered → entered ≤ state.clock

/-- Fields outside the graph configuration, clock, and activation table are
irrelevant to this invariant. -/
theorem Invariant.copy {inputs : graph.Inputs} {before after : State graph}
    (invariant : before.Invariant inputs)
    (configEq : after.config = before.config)
    (clockEq : after.clock = before.clock)
    (readySinceEq : after.readySince = before.readySince) :
    after.Invariant inputs := by
  refine ⟨?_, ?_, ?_⟩
  · rw [configEq]
    exact invariant.reachable
  · intro event
    rw [readySinceEq, configEq]
    exact invariant.readySince_iff event
  · intro event entered activated
    rw [readySinceEq] at activated
    rw [clockEq]
    exact invariant.readySince_le event entered activated

omit [DecidableEq Player] in
@[simp] theorem refreshReady_isSome (config : graph.Config) (clock : Nat)
    (prior : graph.EventId → Option Nat) (event : graph.EventId) :
    (refreshReady config clock prior event).isSome = true ↔
      config.cut.Ready event ∧ (graph.actor? event).isSome = true := by
  unfold refreshReady
  split
  · rename_i ready
    cases actor : graph.actor? event <;> simp_all
  · simp_all

omit [DecidableEq Player] in
theorem refreshReady_le (config : graph.Config) (clock : Nat)
    (prior : graph.EventId → Option Nat)
    (priorLe : ∀ event entered, prior event = some entered → entered ≤ clock)
    (event : graph.EventId) (entered : Nat)
    (activated : refreshReady config clock prior event = some entered) :
    entered ≤ clock := by
  by_cases ready : config.cut.Ready event
  · rw [refreshReady, dite_eq_left ready] at activated
    cases actor : graph.actor? event with
    | none => simp [actor] at activated
    | some owner =>
        rw [actor] at activated
        cases previous : prior event with
        | none =>
            have same : clock = entered := by simpa [previous] using activated
            omega
        | some previousEntered =>
            have same : previousEntered = entered := by simpa [previous] using activated
            subst previousEntered
            exact priorLe event entered previous
  · simp [refreshReady, ready] at activated

/-- Refreshing activation metadata around one supported graph step preserves
the invariant.  This is the common semantic core of accepted packets, samples,
and due expiries. -/
theorem Invariant.refreshStep {inputs : graph.Inputs} {state : State graph}
    (invariant : state.Invariant inputs) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (action : graph.Action event)
    (config : graph.Config)
    (member : config ∈ (state.config.step event ready action).support) :
    Invariant inputs
      { state with
        config
        readySince := refreshReady config state.clock state.readySince } := by
  refine ⟨EventGraph.Config.Reachable.step invariant.reachable
    event ready action config member, ?_, ?_⟩
  · exact refreshReady_isSome config state.clock state.readySince
  · intro query entered activated
    exact refreshReady_le config state.clock state.readySince
      invariant.readySince_le query entered activated

/-- A supported graph step can only enlarge the completed frontier. -/
theorem completed_subset_of_mem_step
    (config : graph.Config) (event : graph.EventId)
    (ready : config.cut.Ready event) (action : graph.Action event)
    (next : graph.Config) (member : next ∈ (config.step event ready action).support) :
    config.cut.completed ⊆ next.cut.completed := by
  rw [config.step_cut event ready action next member]
  exact config.cut.completed_subset_complete event ready

omit [DecidableEq Player] in
/-- Refreshing retains an existing timestamp whenever the event remains ready
and strategic. -/
theorem refreshReady_eq_of_ready (config : graph.Config) (clock : Nat)
    (prior : graph.EventId → Option Nat) (event : graph.EventId) (entered : Nat)
    (ready : config.cut.Ready event) (actor : (graph.actor? event).isSome = true)
    (activated : prior event = some entered) :
    refreshReady config clock prior event = some entered := by
  unfold refreshReady
  rw [dite_eq_left ready]
  cases actorEq : graph.actor? event with
  | none => simp [actorEq] at actor
  | some owner => simp [activated]

/-- A different completion cannot reset the timestamp of an event that was
ready before the step and is still unfinished afterwards. -/
theorem Invariant.refreshStep_readySince_of_not_completed
    {inputs : graph.Inputs} {state : State graph}
    (invariant : state.Invariant inputs) (completed query : graph.EventId)
    (ready : state.config.cut.Ready completed) (action : graph.Action completed)
    (config : graph.Config)
    (member : config ∈ (state.config.step completed ready action).support)
    (entered : Nat) (activated : state.readySince query = some entered)
    (unfinished : query ∉ config.cut.completed) :
    refreshReady config state.clock state.readySince query = some entered := by
  have queryReady := (invariant.readySince_iff query).mp (by simp [activated]) |>.1
  have actor := (invariant.readySince_iff query).mp (by simp [activated]) |>.2
  have cutEq := state.config.step_cut completed ready action config member
  have different : query ≠ completed := by
    intro same
    subst query
    apply unfinished
    rw [cutEq, EventOrder.Cut.mem_complete]
    exact Or.inl rfl
  have readyAfter : config.cut.Ready query := by
    rw [cutEq]
    exact queryReady.after_complete ready different
  exact refreshReady_eq_of_ready config state.clock state.readySince
    query entered readyAfter actor activated

/-- The initial ledger state satisfies reachability and initializes precisely
the strategic events ready at the empty cut. -/
theorem initial_invariant (inputs : graph.Inputs) :
    (initial inputs).Invariant inputs := by
  refine ⟨EventGraph.Config.Reachable.initial, ?_, ?_⟩
  · intro event
    change (refreshReady (EventGraph.Config.initial inputs) 0
      (fun _ => none) event).isSome = true ↔ _
    exact refreshReady_isSome _ _ _ _
  · intro event entered activated
    change refreshReady (EventGraph.Config.initial inputs) 0
      (fun _ => none) event = some entered at activated
    exact refreshReady_le _ _ _ (by simp) event entered activated

end State

/-- Private commands leave every timing field of the graph and the ledger unchanged. -/
theorem privateStep_facts (state : State graph) (who : Player)
    (command : PrivateCommand graph) :
    (privateStep state who command).config = state.config ∧
      (privateStep state who command).clock = state.clock ∧
      (privateStep state who command).readySince = state.readySince := by
  cases command with
  | prepare serial raw => exact ⟨rfl, rfl, rfl⟩

/-- Accepted pending packets preserve the ledger invariant. -/
theorem handle_invariant {inputs : graph.Inputs} (deadlines : EventDeadlines graph)
    (state next : State graph) (message : Message Player (Packet graph))
    (invariant : state.Invariant inputs)
    (accepted : handle deadlines state message = some next) :
    next.Invariant inputs := by
  obtain ⟨event, _, ready, action, member⟩ :=
    handle_config_mem_step deadlines state next message accepted
  obtain ⟨clockEq, readySinceEq⟩ :=
    handle_clock_readySince deadlines state next message accepted
  let refreshed : State graph :=
    { state with
      config := next.config
      readySince := State.refreshReady next.config state.clock state.readySince }
  have refreshedInvariant : refreshed.Invariant inputs :=
    invariant.refreshStep event ready action next.config member
  apply refreshedInvariant.copy
  · rfl
  · exact clockEq
  · exact readySinceEq

/-- Accepted pending packets can only enlarge the completed frontier. -/
theorem handle_completed_subset (deadlines : EventDeadlines graph)
    (state next : State graph) (message : Message Player (Packet graph))
    (accepted : handle deadlines state message = some next) :
    state.config.cut.completed ⊆ next.config.cut.completed := by
  obtain ⟨_, _, ready, action, member⟩ :=
    handle_config_mem_step deadlines state next message accepted
  exact State.completed_subset_of_mem_step state.config _ ready action next.config member

/-- An accepted packet preserves the timestamp of any event that remains
unfinished. -/
theorem handle_readySince_of_not_completed {inputs : graph.Inputs}
    (deadlines : EventDeadlines graph) (state next : State graph)
    (message : Message Player (Packet graph)) (invariant : state.Invariant inputs)
    (accepted : handle deadlines state message = some next)
    (query : graph.EventId) (entered : Nat)
    (activated : state.readySince query = some entered)
    (unfinished : query ∉ next.config.cut.completed) :
    next.readySince query = some entered := by
  obtain ⟨completed, _, ready, action, member⟩ :=
    handle_config_mem_step deadlines state next message accepted
  obtain ⟨_, readySinceEq⟩ :=
    handle_clock_readySince deadlines state next message accepted
  rw [readySinceEq]
  exact invariant.refreshStep_readySince_of_not_completed completed query ready action
    next.config member entered activated unfinished

/-- Environment commands advance the clock by exactly their declared tick
count.  Sample and expiry commands contribute zero ticks. -/
theorem environmentStep_clock (deadlines : EventDeadlines graph)
    (state next : State graph) (command : EnvironmentCommand graph)
    (member : next ∈ (environmentStep deadlines state command).support) :
    next.clock = state.clock + command.clockTicks := by
  cases command with
  | advanceClock =>
      simp only [environmentStep, PMF.mem_support_pure_iff _ _] at member
      subst next
      rfl
  | executeSample event =>
      obtain ⟨clockEq, _⟩ :=
        environmentStep_executeSample_config_readySince deadlines state next event member
      simpa [EnvironmentCommand.clockTicks] using clockEq
  | expire event =>
      obtain ⟨clockEq, _⟩ :=
        environmentStep_expire_config_readySince deadlines state next event member
      simpa [EnvironmentCommand.clockTicks] using clockEq

/-- Every supported environment command preserves graph reachability and exact
activation metadata. -/
theorem environmentStep_invariant {inputs : graph.Inputs}
    (deadlines : EventDeadlines graph) (state next : State graph)
    (command : EnvironmentCommand graph) (invariant : state.Invariant inputs)
    (member : next ∈ (environmentStep deadlines state command).support) :
    next.Invariant inputs := by
  cases command with
  | advanceClock =>
      simp only [environmentStep, PMF.mem_support_pure_iff _ _] at member
      subst next
      refine ⟨invariant.reachable, invariant.readySince_iff, ?_⟩
      intro event entered activated
      have := invariant.readySince_le event entered activated
      change entered ≤ state.clock + 1
      omega
  | executeSample event =>
      obtain ⟨clockEq, effect⟩ :=
        environmentStep_executeSample_config_readySince deadlines state next event member
      rcases effect with ⟨configEq, readySinceEq⟩ | ⟨ready, action, configMem, readySinceEq⟩
      · exact invariant.copy configEq clockEq readySinceEq
      · let refreshed : State graph :=
        { state with
            config := next.config
            readySince := State.refreshReady next.config state.clock state.readySince }
        have refreshedInvariant : refreshed.Invariant inputs :=
          invariant.refreshStep event ready action next.config configMem
        exact refreshedInvariant.copy rfl clockEq readySinceEq
  | expire event =>
      obtain ⟨clockEq, effect⟩ :=
        environmentStep_expire_config_readySince deadlines state next event member
      rcases effect with ⟨configEq, readySinceEq⟩ | ⟨ready, action, configMem, readySinceEq⟩
      · exact invariant.copy configEq clockEq readySinceEq
      · let refreshed : State graph :=
        { state with
            config := next.config
            readySince := State.refreshReady next.config state.clock state.readySince }
        have refreshedInvariant : refreshed.Invariant inputs :=
          invariant.refreshStep event ready action next.config configMem
        exact refreshedInvariant.copy rfl clockEq readySinceEq

/-- Environment commands cannot undo completed events. -/
theorem environmentStep_completed_subset (deadlines : EventDeadlines graph)
    (state next : State graph) (command : EnvironmentCommand graph)
    (member : next ∈ (environmentStep deadlines state command).support) :
    state.config.cut.completed ⊆ next.config.cut.completed := by
  cases command with
  | advanceClock =>
      simp only [environmentStep, PMF.mem_support_pure_iff _ _] at member
      subst next
      exact Finset.Subset.rfl
  | executeSample event =>
      obtain ⟨_, effect⟩ :=
        environmentStep_executeSample_config_readySince deadlines state next event member
      rcases effect with ⟨configEq, _⟩ | ⟨ready, action, configMem, _⟩
      · rw [configEq]
      · exact State.completed_subset_of_mem_step state.config event ready action
          next.config configMem
  | expire event =>
      obtain ⟨_, effect⟩ :=
        environmentStep_expire_config_readySince deadlines state next event member
      rcases effect with ⟨configEq, _⟩ | ⟨ready, action, configMem, _⟩
      · rw [configEq]
      · exact State.completed_subset_of_mem_step state.config event ready action
          next.config configMem

/-- An environment command preserves the timestamp of every event that stays
unfinished. -/
theorem environmentStep_readySince_of_not_completed {inputs : graph.Inputs}
    (deadlines : EventDeadlines graph) (state next : State graph)
    (command : EnvironmentCommand graph) (invariant : state.Invariant inputs)
    (member : next ∈ (environmentStep deadlines state command).support)
    (query : graph.EventId) (entered : Nat)
    (activated : state.readySince query = some entered)
    (unfinished : query ∉ next.config.cut.completed) :
    next.readySince query = some entered := by
  cases command with
  | advanceClock =>
      simp only [environmentStep, PMF.mem_support_pure_iff _ _] at member
      subst next
      exact activated
  | executeSample event =>
      obtain ⟨_, effect⟩ :=
        environmentStep_executeSample_config_readySince deadlines state next event member
      rcases effect with ⟨_, readySinceEq⟩ | ⟨ready, action, configMem, readySinceEq⟩
      · rw [readySinceEq]
        exact activated
      · rw [readySinceEq]
        exact invariant.refreshStep_readySince_of_not_completed event query ready action
          next.config configMem entered activated unfinished
  | expire event =>
      obtain ⟨_, effect⟩ :=
        environmentStep_expire_config_readySince deadlines state next event member
      rcases effect with ⟨_, readySinceEq⟩ | ⟨ready, action, configMem, readySinceEq⟩
      · rw [readySinceEq]
        exact activated
      · rw [readySinceEq]
        exact invariant.refreshStep_readySince_of_not_completed event query ready action
          next.config configMem entered activated unfinished

/-- A ready strategic event has a concrete ready time. -/
theorem State.Invariant.readySince_eq_some_of_ready_actor
    {inputs : graph.Inputs} {state : State graph}
    (invariant : state.Invariant inputs) (event : graph.EventId)
    (ready : state.config.cut.Ready event)
    (strategic : (graph.actor? event).isSome = true) :
    ∃ entered, state.readySince event = some entered := by
  have present : (state.readySince event).isSome = true :=
    (invariant.readySince_iff event).2 ⟨ready, strategic⟩
  cases activated : state.readySince event with
  | none => simp [activated] at present
  | some entered => exact ⟨entered, rfl⟩

/-! ## A packet takes effect at most once

The contract keeps no record of rejected identifiers: a rejected packet changes
no state, as a reverted transaction does. A chain may include an
already accepted packet again, and the contract rejects it, because acceptance
completes the addressed event and every handler branch requires that event to
be ready. -/

end Ledger
end Vegas
