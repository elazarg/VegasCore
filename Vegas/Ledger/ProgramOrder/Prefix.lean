module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Event.Boundary
public import Vegas.Ledger.Contract.Drain
public import Vegas.Ledger.Execution.StateInvariant
public import Vegas.EventGraph.Canonical.PrefixConfiguration

@[expose] public section

/-! # Actual ledger stops at the successive graph ranks -/

noncomputable section

namespace Vegas.Ledger

open EventGraph Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- If the event at the prefix rank was completed in the drain, going one rank
further into that drain gives the same eventual configuration. -/
theorem drainConfig_rankPrefix_succ (graph : Vegas.EventGraph Player L)
    {origin : graph.sequentialize.Config} (event : graph.EventId)
    (orderedOrigin : origin.cut.IsPrefix event.val)
    (done : event ∈ (State.drainConfig origin).cut.completed) :
    let next := Config.rankPrefix (event.val + 1) (State.drainConfig origin)
    next.cut.IsPrefix (event.val + 1) ∧
      State.drainConfig next = State.drainConfig origin := by
  let state := State.ofConfig origin
  have configEq : state.drain.config = State.drainConfig origin := state.drain_config_eq
  have started : state.config.cut.IsPrefix event.val := orderedOrigin
  have ready : state.config.cut.Ready event := started.ready event.isLt
  rw [← configEq] at done ⊢
  rcases state.drain_trace.cases_head with same | ⟨middle, moved, path⟩
  · exact (ready.1 (same ▸ done)).elim
  · obtain ⟨other, automatic, rfl⟩ := moved
    have unique (query : graph.EventId) (enabled : state.config.cut.Ready query) : query = event :=
      graph.sequentialize_ready_unique _ enabled ready
    have same := unique other automatic.1
    subst other
    let middle := state.completeAutomatic event automatic
    obtain ⟨action, supported⟩ := state.completeAutomatic_step event automatic
    have ordered : middle.config.cut.IsPrefix (event.val + 1) := by
      rw [state.config.step_cut event automatic.1 action middle.config supported]
      exact started.complete_at event automatic.1 rfl
    have recovered := Config.rankPrefix_of_path ordered (State.automatic_path_graph_steps path)
    refine ⟨recovered ▸ ordered, ?_⟩
    rw [recovered, ← middle.drain_config_eq]
    exact congrArg State.config (state.drain_eq_completeAutomatic_of_unique event automatic
      (fun query enabled => unique query enabled)).symm

section StoppedAt

variable {deadlines : EventDeadlines graph.sequentialize}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph.sequentialize)}

local notation "app" => reactiveApplication deadlines leaks

/-- What is known about an execution that is stopped at a rank. The ledger may already have
completed later events for disqualified players, so the completed events may reach further than the
rank. The configuration at the rank determines the actual one. -/
structure StoppedAt (inputs : PMF graph.sequentialize.Inputs) (horizon : Nat)
    (builder : (app).Builder) (players : Player → (app).Policy) (rank : Nat)
    (execution : (app).Execution) : Prop where
  boundary : ∃ actual, rank ≤ actual ∧
    PrefixBoundary (inputs.map State.initial) builder players actual execution
  within : execution.environmentRecall.length ≤ horizon
  ordered : (Config.rankPrefix rank execution.application.config).cut.IsPrefix rank
  drained : execution.application.config =
    State.drainConfig (Config.rankPrefix rank execution.application.config)

namespace StoppedAt

variable {inputs : PMF graph.sequentialize.Inputs} {horizon : Nat}
  {builder : (reactiveApplication deadlines leaks).Builder}
  {players : Player → (reactiveApplication deadlines leaks).Policy}
  {execution : (reactiveApplication deadlines leaks).Execution}

theorem supported {rank : Nat}
    (stopped : StoppedAt inputs horizon builder players rank execution) :
    execution ∈ ((app).roundsFrom (inputs.map State.initial) builder players
      execution.environmentRecall.length).support :=
  stopped.boundary.choose_spec.2.supported

variable {event : graph.sequentialize.EventId}

/-- The next event is ready at the rank. -/
theorem ready
    (stopped : StoppedAt inputs horizon builder players event.val execution) :
    (Config.rankPrefix event.val execution.application.config).cut.Ready event :=
  stopped.ordered.ready event.isLt

/-- If the next event is not complete, then the completed events reach exactly to the rank. -/
theorem prefixBoundary
    (stopped : StoppedAt inputs horizon builder players event.val execution)
    (pending : event ∉ execution.application.config.cut.completed) :
    PrefixBoundary (inputs.map State.initial) builder players event.val execution := by
  obtain ⟨actual, above, boundary⟩ := stopped.boundary
  have atRank : actual = event.val := le_antisymm
    (Nat.le_of_not_lt fun late => pending ((boundary.ordered.2 event).mpr late)) above
  exact atRank ▸ boundary

/-- If the owner of the next event is not disqualified, then the ledger has completed nothing
beyond the rank. -/
theorem config_eq
    (stopped : StoppedAt inputs horizon builder players event.val execution)
    (active : ∀ owner, graph.sequentialize.actor? event = some owner →
      owner ∉ (Config.rankPrefix (graph := graph.sequentialize) event.val
        execution.application.config).disqualified) :
    execution.application.config =
      Config.rankPrefix event.val execution.application.config := by
  let atRank : State graph.sequentialize :=
    State.ofConfig (Config.rankPrefix event.val execution.application.config)
  refine stopped.drained.trans (State.drainConfig_of_quiescent atRank fun other automatic => ?_)
  obtain rfl := graph.sequentialize_ready_unique _ automatic.1 stopped.ready
  obtain ⟨owner, owned, inactive⟩ := automatic.owned
  exact active owner owned inactive

end StoppedAt

end StoppedAt

variable (deadlines : EventDeadlines graph.sequentialize)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph.sequentialize))

local notation "app" => reactiveApplication deadlines leaks

/-- Run the ledger until the next event has completed or the horizon is reached. -/
def boundaryStep (builder : (app).Builder) (players : Player → (app).Policy)
    (horizon rank : Nat) (before : (app).Execution) : PMF (app).Execution :=
  if inside : rank < graph.order.eventCount then
    (app).runUntilHorizon builder players (fun final =>
      (⟨rank, inside⟩ : graph.EventId) ∈ final.application.config.cut.completed) horizon before
  else PMF.pure before

/-- Successively stop the actual ledger at each graph event. Ranks already
completed by automatic completion use the same execution, including its recall. -/
def ledgerPrefix (builder : (app).Builder) (players : Player → (app).Policy)
    (inputs : PMF graph.sequentialize.Inputs) (horizon : Nat) : Nat → PMF (app).Execution
  | 0 => inputs.map fun seed => ReactiveApplication.Execution.initial app (State.initial seed)
  | rank + 1 =>
      (ledgerPrefix builder players inputs horizon rank).bind
        (boundaryStep deadlines leaks builder players horizon rank)

/-- Advancing an in-range rank is one actual stopped ledger phase. -/
theorem ledgerPrefix_succ (builder : (app).Builder) (players : Player → (app).Policy)
    (inputs : PMF graph.sequentialize.Inputs) (horizon : Nat)
    (event : graph.sequentialize.EventId) :
    ledgerPrefix deadlines leaks builder players inputs horizon (event.val + 1) =
      (ledgerPrefix deadlines leaks builder players inputs horizon event.val).bind
        (fun before => (app).runUntilHorizon builder players
          (fun final => event ∈ final.application.config.cut.completed) horizon before) := by
  have inside : event.val < graph.order.eventCount := event.isLt
  rw [ledgerPrefix]
  apply congrArg (PMF.bind _)
  funext before
  simp only [boundaryStep, dite_eq_left inside]
  cases event
  rfl

/-- Every execution in the law of a rank is stopped at this rank. -/
theorem ledgerPrefix_supported (builder : (app).Builder) (players : Player → (app).Policy)
    (inputs : PMF graph.sequentialize.Inputs) (horizon : Nat)
    (completes : CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder)
    (rank : Nat) (bounded : rank ≤ graph.order.eventCount) (execution : (app).Execution)
    (member : execution ∈ (ledgerPrefix deadlines leaks builder players inputs
      horizon rank).support) :
    StoppedAt inputs horizon builder players rank execution := by
  classical
  induction rank generalizing execution with
  | zero =>
      obtain ⟨seed, present, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      let state : State graph.sequentialize := State.initial seed
      have ordered : state.config.cut.IsPrefix 0 := EventOrder.Cut.empty_isPrefix _
      have before := PrefixBoundary.initial (inputs.map State.initial) builder players state
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨seed, present, rfl⟩) ordered
      have recovered : Config.rankPrefix 0 state.config = state.config :=
        Config.rankPrefix_of_path ordered .refl
      have fixed : State.drainConfig state.config = state.config := by
        rw [← state.drain_config_eq]
        exact congrArg State.config (state.drain_eq_of_empty rfl)
      refine ⟨⟨0, le_rfl, before⟩, Nat.zero_le _, ?_, ?_⟩
      · change (Config.rankPrefix 0 state.config).cut.IsPrefix 0
        rwa [recovered]
      · change state.config = State.drainConfig (Config.rankPrefix 0 state.config)
        rw [recovered, fixed]
  | succ rank ih =>
      have inside : rank < graph.order.eventCount := by omega
      let event : graph.sequentialize.EventId := ⟨rank, inside⟩
      let stop := fun final : (app).Execution => event ∈ final.application.config.cut.completed
      change execution ∈ (ledgerPrefix deadlines leaks builder players inputs horizon
        (event.val + 1)).support at member
      rw [ledgerPrefix_succ] at member
      obtain ⟨before, seen, stopped⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
      obtain ⟨⟨actualRank, lower, boundary⟩, within, primary, drained⟩ := ih (by omega) before seen
      by_cases done : stop before
      · unfold ReactiveApplication.runUntilHorizon at stopped
        rw [(app).runUntil_of_stop builder players stop _ before done,
          PMF.mem_support_pure_iff] at stopped
        subst execution
        have later : rank < actualRank := (boundary.ordered.2 event).mp done
        have completed : event ∈ (State.drainConfig
            (Config.rankPrefix rank before.application.config)).cut.completed := by
          rw [← drained]
          exact done
        obtain ⟨ordered, fixed⟩ := drainConfig_rankPrefix_succ graph event primary completed
        rw [← drained] at ordered fixed
        exact ⟨⟨actualRank, later, boundary⟩, within, ordered, fixed.symm⟩
      · have atRank : actualRank = rank := by
          have notLater : ¬ rank < actualRank :=
            fun later => done ((boundary.ordered.2 event).mpr later)
          omega
        subst actualRank
        have ready : before.application.config.cut.Ready event := boundary.ordered.ready inside
        have progress := runUntilHorizon_event_progress completes event before execution
          boundary.supported within done stopped
        obtain ⟨within', nextRank, advances, nextBoundary⟩ := PrefixBoundary.stopped deadlines leaks
          event before boundary within execution stopped progress.2.2.1
        obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon builder
          players before.environmentRecall.length within before boundary.supported
        have quiescent := reactive_history_quiescent deadlines leaks inputs horizon builder trace
        obtain ⟨action, onLedger, moved, completed⟩ := runUntil_completed_primary_drain deadlines
          leaks builder players event (horizon - before.environmentRecall.length) before execution
          ready (fun _ enabled => graph.sequentialize_ready_unique _ enabled ready)
          quiescent stopped progress.2.2.1
        have isPrefix : onLedger.config.cut.IsPrefix (rank + 1) := by
          rw [before.application.config.step_cut event ready action onLedger.config moved]
          exact boundary.ordered.complete_at event ready rfl
        have recovery := Config.rankPrefix_of_path isPrefix onLedger.drain_graph_steps
        rw [← completed] at recovery
        refine ⟨⟨nextRank, advances, nextBoundary⟩, within', recovery ▸ isPrefix, ?_⟩
        rw [recovery, completed, onLedger.drain_config_eq]

/-- Every supported continuation of an actual stop preserves the stop's rank
terminal configuration. The equality also holds when automatic completion has passed that rank. -/
theorem ledgerPrefix_rankPrefix_eq_runToHorizon
    (builder : (app).Builder) (players : Player → (app).Policy)
    (inputs : PMF graph.sequentialize.Inputs) (horizon : Nat)
    (completes : CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder)
    (rank : Nat) (bounded : rank ≤ graph.order.eventCount)
    (stopped : (app).Execution)
    (reached : stopped ∈ (ledgerPrefix deadlines leaks builder players inputs horizon
      rank).support)
    (final : (app).Execution)
    (continued : final ∈ ((app).runToHorizon builder players horizon stopped).support) :
    Config.rankPrefix rank stopped.application.config =
      Config.rankPrefix rank final.application.config := by
  obtain ⟨_, _, ordered, drained⟩ := ledgerPrefix_supported deadlines leaks builder
    players inputs horizon completes rank bounded stopped reached
  let checkpoint := Config.rankPrefix rank stopped.application.config
  have toStop : Relation.ReflTransGen Config.Step checkpoint stopped.application.config := by
    rw [drained]
    exact (State.ofConfig checkpoint).drain_graph_steps
  have toFinal := reactive_runRounds_graph_steps deadlines leaks builder players _ stopped final
    continued
  exact (Config.rankPrefix_of_path ordered (toStop.trans toFinal)).symm

/-- Completing a stopped prefix through the remaining horizon recovers the
entire ledger execution law, for every rank. -/
theorem ledgerPrefix_bind_runToHorizon (builder : (app).Builder)
    (players : Player → (app).Policy) (inputs : PMF graph.sequentialize.Inputs)
    (horizon rank : Nat) :
    (ledgerPrefix deadlines leaks builder players inputs horizon rank).bind
      ((app).runToHorizon builder players horizon) =
      (app).roundsFrom (inputs.map State.initial) builder players horizon := by
  induction rank with
  | zero =>
      rw [ledgerPrefix, PMF.bind_map, ReactiveApplication.roundsFrom, PMF.bind_map]
      rfl
  | succ rank ih =>
      rw [ledgerPrefix, PMF.bind_bind, ← ih]
      apply bind_congr_on_support _
      intro before _
      unfold boundaryStep
      split
      · exact ((app).runToHorizon_eq_runUntilHorizon_bind builder players _ horizon before).symm
      · exact PMF.pure_bind _ _

/-- The last rank stop already has the full terminal configuration law. Any
further ledger traffic has no effect on the completed graph configuration. -/
theorem roundsFrom_config_eq_ledgerPrefix (builder : (app).Builder)
    (players : Player → (app).Policy) (inputs : PMF graph.sequentialize.Inputs) (horizon : Nat)
    (completes : CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder) :
    ((app).roundsFrom (inputs.map State.initial) builder players horizon).map
        (fun final => final.application.config) =
      (ledgerPrefix deadlines leaks builder players inputs horizon graph.order.eventCount).map
        (fun final => final.application.config) := by
  rw [← ledgerPrefix_bind_runToHorizon deadlines leaks builder players inputs horizon
    graph.order.eventCount,
    PMF.map_bind, ← PMF.bind_pure_comp]
  apply bind_congr_on_support _
  intro before present
  obtain ⟨⟨actual, lower, boundary⟩, _⟩ :=
    ledgerPrefix_supported deadlines leaks builder players inputs horizon completes
      graph.order.eventCount le_rfl before present
  have equal : actual = graph.order.eventCount := le_antisymm boundary.ordered.1 lower
  have terminal := (equal ▸ boundary.ordered).terminal
  change ((app).runRounds builder players _ before).map (fun final => final.application.config) =
    PMF.pure before.application.config
  rw [map_congr_on_support _ (g := fun _ => before.application.config) ?_, pmf_map_fun_const]
  intro final reached
  exact Config.Step.path_eq_of_terminal
    (reactive_runRounds_graph_steps deadlines leaks builder players _ before final reached)
    terminal

end Vegas.Ledger
