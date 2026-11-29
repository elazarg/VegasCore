module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerCanonical
public import VegasExperiments.TickLedgerProgress
public import Vegas.EventGraph.SchedulerErasure
public import Vegas.Pending.ReactiveServiceOpportunity

@[expose] public section

/-! # The canonical continuation through an expiry-free clock sweep -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Vegas.EventGraph
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L}

local notation "App" => EventGraphRuntime.State graph

structure ReadyInTime (inputs : graph.Inputs) (state : App) : Prop where
  valid : state.Invariant inputs
  clean : state.config.defaulted = ∅
  recent : ∀ event entered, state.activatedAt event = some entered → state.clock - entered ≤ 1

variable (timeouts : EventTimeouts graph)

private theorem serviceEvent_config_cases (reference : graph.BehavioralProfile)
    (durations : ∀ event owner, graph.actor? event = some owner → 2 ≤ timeouts.duration event)
    (event : graph.EventId) (state : App) {inputs : graph.Inputs}
    (current : ReadyInTime inputs state) :
    (serviceEvent timeouts event state).map State.config = PMF.pure state.config ∨
      ∃ ready : state.config.cut.Ready event, graph.actor? event = none ∧
        (serviceEvent timeouts event state).map State.config =
          eventStep reference state.config event ready := by
  let command : EnvironmentCommand graph := if (graph.actor? event).isSome then
    .expire event else .executeSample event
  have keeps (pure : environmentStep timeouts state command = PMF.pure state) :
      (serviceEvent timeouts event state).map State.config = PMF.pure state.config := by
    change (((environmentStep timeouts state command).map State.drain).map State.config) = _
    rw [pure, PMF.pure_map, PMF.pure_map, state.drain_eq_of_empty current.clean]
  by_cases ready : state.config.cut.Ready event
  · cases owner : graph.actor? event with
    | none =>
        exact Or.inr ⟨ready, rfl,
          serviceEvent_sample_config timeouts reference state event ready owner current.clean⟩
    | some who =>
        apply Or.inl
        apply keeps
        have commandEq : command = .expire event := by simp [command, owner]
        rw [commandEq]
        obtain ⟨entered, stamp⟩ := Option.isSome_iff_exists.mp
          ((current.valid.activated_iff event).mpr ⟨ready, by simp [owner]⟩)
        have recent := current.recent event entered stamp
        have deadline := durations event who owner
        exact environmentStep_expire_of_not_due timeouts state event ready entered stamp (by omega)
  · apply Or.inl
    apply keeps
    cases owner : graph.actor? event with
    | none =>
        have commandEq : command = .executeSample event := by simp [command, owner]
        rw [commandEq]
        exact environmentStep_executeSample_of_not_ready timeouts state event ready
    | some who =>
        have commandEq : command = .expire event := by simp [command, owner]
        rw [commandEq]
        exact environmentStep_expire_of_not_ready timeouts state event ready

private theorem serviceEvent_preserves_readyInTime (reference : graph.BehavioralProfile)
    (durations : ∀ event owner, graph.actor? event = some owner → 2 ≤ timeouts.duration event)
    (event : graph.EventId) (state next : App) {inputs : graph.Inputs}
    (current : ReadyInTime inputs state)
    (reached : next ∈ (serviceEvent timeouts event state).support) :
    ReadyInTime inputs next := by
  have progress := serviceEvent_progress timeouts event state next inputs current.valid reached
  have origin : State.ActivationOrigin state next :=
    (reactiveActivationOrigin timeouts (fun _ _ => PMF.pure ∅)).environment state _ next reached
  have projected : next.config ∈ ((serviceEvent timeouts event state).map State.config).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, rfl⟩
  refine ⟨progress.invariant, ?_, ?_⟩
  · rcases serviceEvent_config_cases timeouts reference durations event state current with
        stay | ⟨ready, ownerless, sampled⟩
    · rw [stay, PMF.mem_support_pure_iff] at projected
      rw [projected]
      exact current.clean
    · rw [sampled, eventStep, actionDistribution_of_ownerless _ _ ownerless,
        PMF.pure_bind] at projected
      exact (state.config.step_defaulted_of_actor_none next.config event ready _ projected
        ownerless).trans current.clean
  · intro query entered stamp
    have ready := (progress.invariant.activated_iff query).mp (by rw [stamp]; rfl)
    rw [progress.clock, Nat.add_zero]
    rcases origin query entered stamp ready.1.1 with retained | new
    · exact current.recent query entered retained
    · omega

/-- When the sole ready event belongs to a player whose timer will still
be live after the tick, the sweep changes only the clock on a clean state. -/
theorem advance_eq_pure_before_owned_deadline (state : App) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (unique : ∀ other,
      state.config.cut.Ready other → other = event)
    (owned : (graph.actor? event).isSome)
    (clean : state.config.defaulted = ∅)
    (entered : Nat) (stamp : state.activatedAt event = some entered)
    (slack : state.clock + 1 - entered < timeouts.duration event) :
    advance timeouts (state.clock + 1) state =
      PMF.pure {state with clock := state.clock + 1} := by
  let bumped : App := {state with clock := state.clock + 1}
  have waits (query : graph.EventId) : serviceEvent timeouts query bumped = PMF.pure bumped := by
    have stays (command : EnvironmentCommand graph)
        (idle : environmentStep timeouts bumped command = PMF.pure bumped) :
        ((environmentStep timeouts bumped command).map State.drain) = PMF.pure bumped := by
      rw [idle, PMF.pure_map, bumped.drain_eq_of_empty clean]
    change ((environmentStep timeouts bumped (if (graph.actor? query).isSome
      then .expire query else .executeSample query)).map State.drain) = _
    by_cases same : query = event
    · subst query
      rw [ite_eq_left owned]
      exact stays _ (environmentStep_expire_of_not_due timeouts bumped event ready entered
        stamp (Nat.not_le_of_gt slack))
    · have absent : ¬ bumped.config.cut.Ready query := fun enabled => same (unique query enabled)
      split
      · exact stays _ (environmentStep_expire_of_not_ready timeouts bumped query absent)
      · exact stays _ (environmentStep_executeSample_of_not_ready timeouts bumped query absent)
  have sweep (events : List graph.EventId) :
      (events.foldl (fun law next => law.bind (serviceEvent timeouts next))
        (PMF.pure bumped)) = PMF.pure bumped := by
    induction events with
    | nil => rfl
    | cons event rest induction => rw [List.foldl_cons, PMF.pure_bind, waits, induction]
  exact sweep _

variable (reference : graph.BehavioralProfile)

/-- The canonical graph executor with fuel for the remaining events. -/
abbrev canonicalContinuation (config : graph.Config) : PMF graph.Config :=
  graph.runPlan (graph.policyPlan reference graph.canonicalScheduler) config.remaining config

local notation "finish" => canonicalContinuation reference

/-- Every supported execution of the remaining reference program ends without
a default. This invariant can be transferred across any physical transition
that preserves the reference continuation law. -/
def CleanContinuation (config : graph.Config) : Prop :=
  ∀ final ∈ (finish config).support, final.defaulted = ∅

theorem CleanContinuation.current {reference : graph.BehavioralProfile} {config : graph.Config}
    (clean : CleanContinuation reference config) : config.defaulted = ∅ := by
  obtain ⟨final, reached⟩ := (canonicalContinuation reference config).support_nonempty
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro who defaulted
  have later := Config.Step.path_defaulted_mono
    (runPlan_graph_steps (graph.policyPlan reference graph.canonicalScheduler)
      config.remaining config final reached) defaulted
  simp only [clean final reached, Finset.notMem_empty] at later

theorem CleanContinuation.transfer {reference : graph.BehavioralProfile}
    {config : graph.Config} {State : Type} {law : PMF State} {project : State → graph.Config}
    (clean : CleanContinuation reference config)
    (continues : law.bind (canonicalContinuation reference ∘ project) =
      canonicalContinuation reference config)
    {next : State} (reached : next ∈ law.support) :
    CleanContinuation reference (project next) := by
  intro final follows
  exact clean final (continues ▸ (PMF.mem_support_bind_iff _ _ _).mpr ⟨next, reached, follows⟩)

private theorem serviceEvent_bind_finish
    (durations : ∀ event owner, graph.actor? event = some owner → 2 ≤ timeouts.duration event)
    (event : graph.EventId) (state : App) {inputs : graph.Inputs}
    (current : ReadyInTime inputs state)
    (least : ∀ config : graph.Config, ∀ first second, config.cut.Ready first →
      config.cut.Ready second → first ≤ second) :
    (serviceEvent timeouts event state).bind (finish ∘ State.config) = finish state.config := by
  rw [← PMF.bind_map]
  rcases serviceEvent_config_cases timeouts reference durations event state current with
      stay | ⟨ready, _, sampled⟩
  · rw [stay, PMF.pure_bind]
  · rw [sampled]
    exact (runPlan_remaining_canonical_step reference state.config event ready
      (fun _ otherReady => least _ _ _ ready otherReady)).symm

/-- When no default has occurred and every live timer was just started, the
clock sweep consumes chance events or waits. The exact canonical continuation
survives the sweep, with enough time for the next ready owner to act. -/
theorem advance_canonical
    (durations : ∀ event owner, graph.actor? event = some owner → 2 ≤ timeouts.duration event)
    (least : ∀ config : graph.Config, ∀ first second, config.cut.Ready first →
      config.cut.Ready second → first ≤ second)
    (state : App) {inputs : graph.Inputs} (valid : state.Invariant inputs)
    (clean : state.config.defaulted = ∅)
    (fresh : ∀ event entered, state.activatedAt event = some entered → entered = state.clock) :
    let law := advance timeouts (state.clock + 1) state
    law.bind (finish ∘ State.config) = finish state.config ∧
      ∀ next ∈ law.support, ReadyInTime inputs next := by
  have sweep (events : List graph.EventId) (law : PMF App)
      (supported : ∀ state ∈ law.support, ReadyInTime inputs state) :
      let next := events.foldl (fun law event => law.bind (serviceEvent timeouts event)) law
      next.bind (finish ∘ State.config) = law.bind (finish ∘ State.config) ∧
        ∀ state ∈ next.support, ReadyInTime inputs state := by
    induction events generalizing law with
    | nil => exact ⟨rfl, supported⟩
    | cons event rest induction =>
        have step : ∀ after ∈ (law.bind (serviceEvent timeouts event)).support,
            ReadyInTime inputs after := by
          intro after drawn
          obtain ⟨before, present, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp drawn
          exact serviceEvent_preserves_readyInTime timeouts reference durations event before
            after (supported before present) moved
        obtain ⟨continues, remains⟩ := induction _ step
        refine ⟨continues.trans ?_, remains⟩
        rw [PMF.bind_bind]
        exact bind_congr_on_support _ fun before drawn =>
          serviceEvent_bind_finish timeouts reference durations event before
            (supported before drawn) least
  have bumped : ReadyInTime inputs {state with clock := state.clock + 1} := by
    refine ⟨⟨valid.reachable, valid.activated_iff, ?_⟩, clean, ?_⟩
    · intro event entered stamp
      exact (valid.activated_le event entered stamp).trans (Nat.le_succ _)
    · intro event entered stamp
      change state.clock + 1 - entered ≤ 1
      rw [fresh event entered stamp]
      omega
  obtain ⟨continues, remains⟩ := sweep _ (PMF.pure {state with clock := state.clock + 1})
    (fun _ drawn => ((PMF.mem_support_pure_iff _ _).mp drawn).symm ▸ bumped)
  exact ⟨continues.trans (PMF.pure_bind _ _), remains⟩

end VegasExperiments.TickLedgerCompiler
