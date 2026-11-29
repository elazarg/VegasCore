module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerSourceSafety

@[expose] public section

/-! # Deadline progress on the compiled tick ledger -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L}

local notation "App" => EventGraphRuntime.State graph

variable (timeouts : EventTimeouts graph)

private theorem applyService_progress (before after : App) (command : EnvironmentCommand graph)
    (inputs : graph.Inputs) (valid : before.Invariant inputs)
    (reached : after ∈ ((eventApplication timeouts).environment before command).support) :
    State.ServiceProgress inputs command.clockTicks before after := by
  change after ∈ ((environmentStep timeouts before command).map State.drain).support at reached
  obtain ⟨native, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  apply State.ServiceProgress.drain
  exact ⟨environmentStep_invariant timeouts before native command valid moved,
    environmentStep_completed_subset timeouts before native command moved,
    environmentStep_clock timeouts before native command moved,
    environmentStep_activatedAt_of_not_completed timeouts before native command valid moved⟩

theorem serviceEvent_progress (event : graph.EventId) (before after : App)
    (inputs : graph.Inputs) (valid : before.Invariant inputs)
    (reached : after ∈ (serviceEvent timeouts event before).support) :
    State.ServiceProgress inputs 0 before after := by
  unfold serviceEvent at reached
  split at reached
  · exact applyService_progress timeouts before after (.expire event) inputs valid reached
  · exact applyService_progress timeouts before after (.executeSample event) inputs valid reached

private theorem sweep_preserves (predicate : App → Prop)
    (stable : ∀ event before after, predicate before →
      after ∈ (serviceEvent timeouts event before).support → predicate after)
    (events : List graph.EventId) (law : PMF App)
    (prior : ∀ current ∈ law.support, predicate current) (after : App)
    (reached : after ∈ (events.foldl (fun law event => law.bind (serviceEvent timeouts event))
      law).support) : predicate after := by
  induction events generalizing law with
  | nil => exact prior _ reached
  | cons event rest induction =>
      refine induction _ (fun current arrived => ?_) reached
      obtain ⟨earlier, member, advanced⟩ := (PMF.mem_support_bind_iff _ _ _).mp arrived
      exact stable event earlier current (prior earlier member) advanced

private theorem sweep_progress (events : List graph.EventId) (inputs : graph.Inputs)
    (ticks : Nat) (before : App) (law : PMF App)
    (prior : ∀ current ∈ law.support, State.ServiceProgress inputs ticks before current)
    (after : App)
    (reached : after ∈ (events.foldl (fun law event => law.bind (serviceEvent timeouts event))
      law).support) : State.ServiceProgress inputs ticks before after :=
  sweep_preserves timeouts (State.ServiceProgress inputs ticks before)
    (fun event current next path moved =>
      path.trans (serviceEvent_progress timeouts event current next inputs path.invariant moved))
    events law prior after reached

/-- A ready, due event is completed by its local service operation. Chance
events have no deadline and complete when the sweep reaches their address. -/
theorem serviceEvent_completes (event : graph.EventId) (before after : App)
    (ready : before.config.cut.Ready event)
    (due : ∀ owner, graph.actor? event = some owner →
      ∃ entered, before.activatedAt event = some entered ∧
        timeouts.duration event ≤ before.clock - entered)
    (reached : after ∈ (serviceEvent timeouts event before).support) :
    event ∈ after.config.cut.completed := by
  cases actor : graph.actor? event with
  | none =>
      simp only [serviceEvent, actor, Option.isSome_none, Bool.false_eq_true, ite_false] at reached
      change after ∈ ((environmentStep timeouts before (.executeSample event)).map
        State.drain).support at reached
      obtain ⟨native, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      exact State.drainFuel_completed_subset _ _ (environmentStep_sample_complete
        timeouts before native event ready actor moved)
  | some owner =>
      obtain ⟨entered, activated, expired⟩ := due owner actor
      simp only [serviceEvent, actor, Option.isSome_some, ite_true] at reached
      change after ∈ ((environmentStep timeouts before (.expire event)).map
        State.drain).support at reached
      obtain ⟨native, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      exact State.drainFuel_completed_subset _ _ (environmentStep_expire_complete
        timeouts before native event ready (by simp [actor]) entered activated expired moved)

private theorem sweep_completes (event : graph.EventId) (events : List graph.EventId)
    (scanned : event ∈ events) (before : App) (inputs : graph.Inputs) (ticks : Nat)
    (ready : before.config.cut.Ready event)
    (due : ∀ owner, graph.actor? event = some owner →
      ∃ entered, before.activatedAt event = some entered ∧
        timeouts.duration event ≤ before.clock + ticks - entered)
    (law : PMF App) (prior : ∀ current ∈ law.support,
      State.ServiceProgress inputs ticks before current)
    (after : App)
    (reached : after ∈ (events.foldl (fun law next => law.bind (serviceEvent timeouts next))
      law).support) : event ∈ after.config.cut.completed := by
  induction events generalizing law with
  | nil => cases scanned
  | cons head rest induction =>
      let updated := law.bind (serviceEvent timeouts head)
      have advanced (current : App) (arrived : current ∈ updated.support) :
          State.ServiceProgress inputs ticks before current := by
        obtain ⟨earlier, member, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp arrived
        have previous := prior earlier member
        exact previous.trans (serviceEvent_progress timeouts head earlier current inputs
          previous.invariant moved)
      rcases List.mem_cons.mp scanned with rfl | scannedLater
      · have holds (current : App) (arrived : current ∈ updated.support) :
            event ∈ current.config.cut.completed := by
          obtain ⟨earlier, member, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp arrived
          have previous := prior earlier member
          have progress := serviceEvent_progress timeouts event earlier current inputs
            previous.invariant moved
          rcases previous.ready_or_completed event ready with completed | readyHere
          · exact progress.completed completed
          · apply serviceEvent_completes timeouts event earlier current readyHere _ moved
            intro owner owned
            obtain ⟨entered, stamp, expires⟩ := due owner owned
            exact ⟨entered, previous.activated event entered stamp readyHere.1,
              by simpa only [previous.clock] using expires⟩
        have finalize := sweep_preserves timeouts
          (fun current => current.Invariant inputs ∧ event ∈ current.config.cut.completed)
          (fun next before after valid moved => by
            have progressed := serviceEvent_progress timeouts next before after inputs
              valid.1 moved
            exact ⟨progressed.invariant, progressed.completed valid.2⟩)
          rest updated (fun current moved => ⟨(advanced current moved).invariant,
            holds current moved⟩) after reached
        exact finalize.2
      · exact induction scannedLater updated advanced reached

include timeouts in
private theorem clockBump_progress (before : App)
    (inputs : graph.Inputs) (valid : before.Invariant inputs) :
    State.ServiceProgress inputs 1 before {before with clock := before.clock + 1} := by
  let next := {before with clock := before.clock + 1}
  have reached : next ∈ (environmentStep timeouts before .advanceClock).support :=
    (PMF.mem_support_pure_iff _ _).mpr rfl
  exact ⟨environmentStep_invariant timeouts before next .advanceClock valid reached,
    Finset.Subset.refl _, rfl, fun _ _ stamp _ => stamp⟩

/-- Clock service always preserves completions and retains a live event's
original activation, including when no proposal was published. -/
theorem advance_progress (before after : App) (inputs : graph.Inputs)
    (valid : before.Invariant inputs)
    (reached : after ∈ (advance timeouts (before.clock + 1) before).support) :
    State.ServiceProgress inputs 1 before after := by
  apply sweep_progress timeouts _ inputs 1 before _ _ after reached
  intro current supported
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
  exact clockBump_progress timeouts before inputs valid

theorem advance_completes (event : graph.EventId) (before after : App)
    (inputs : graph.Inputs) (valid : before.Invariant inputs)
    (ready : before.config.cut.Ready event)
    (due : ∀ owner, graph.actor? event = some owner →
      ∃ entered, before.activatedAt event = some entered ∧
        timeouts.duration event ≤ before.clock + 1 - entered)
    (reached : after ∈ (advance timeouts (before.clock + 1) before).support) :
    event ∈ after.config.cut.completed := by
  apply sweep_completes timeouts event _ (List.mem_finRange event) before inputs 1
    ready due _ _ after reached
  intro current supported
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
  exact clockBump_progress timeouts before inputs valid

variable {Watcher : Type}

/-- The entire pre-tick inclusion phase uses native graph operations with
zero elapsed time, independent of the builder's and transport's decisions. -/
theorem inclusion_progress (initial : PMF App) (origin : App) (inputs : graph.Inputs) :
    (contract (Watcher := Watcher) initial timeouts).InclusionInvariant
      (State.ServiceProgress inputs 0 origin) where
  encode := by
    intro state author known input valid
    cases author with
    | inr _ => exact valid
    | inl who =>
        exact valid.trans (reactive_respond_progress timeouts (fun _ _ => PMF.pure ∅)
          inputs (ReactiveApplication.Execution.initial (eventApplication timeouts) state)
          who ⟨some input⟩
          valid.invariant)
  accept := by
    intro slot state envelope next valid accepted
    obtain ⟨message, _, handled⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨native, moved, rfl⟩ := reactiveHandle_call handled
    exact valid.trans (handle_progress timeouts inputs state native
      ⟨message.id, message.payload.call⟩ valid.invariant moved).drain

variable {Builder : Type} [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

local notation "Ledger" =>
  TickLedger.Service Player Builder Watcher (WitnessedSubmission graph) (WireBody graph)
local notation "World" => TickLedger.State Player Builder Watcher (WireBody graph) App
local notation "Move" => TickLedger.Request Player Watcher (WitnessedSubmission graph)

theorem tick_progress (service : Ledger) (initial : PMF App) (state next : World)
    (joint : Player → Move) (inputs : graph.Inputs) (valid : state.app.Invariant inputs)
    (clock : state.app.clock = state.clock)
    (reached : next ∈ (TickLedger.tick service (contract initial timeouts) state joint).support) :
    State.ServiceProgress inputs 1 state.app next.app := by
  obtain ⟨closed, resolved, advanced⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨after, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp advanced
  have prior := (inclusion_progress timeouts initial state.app inputs).resolveSlot service
    state joint (.refl valid) closed resolved
  change after ∈ (advance timeouts (state.clock + 1) closed.app).support at moved
  have aligned : closed.app.clock = state.clock := prior.clock.trans (by simpa using clock)
  rw [← aligned] at moved
  exact prior.trans (advance_progress timeouts closed.app after inputs prior.invariant moved)

theorem tick_completes (service : Ledger) (initial : PMF App) (state next : World)
    (joint : Player → Move) (inputs : graph.Inputs) (valid : state.app.Invariant inputs)
    (clock : state.app.clock = state.clock)
    (event : graph.EventId) (ready : state.app.config.cut.Ready event)
    (due : ∀ owner, graph.actor? event = some owner →
      ∃ entered, state.app.activatedAt event = some entered ∧
        timeouts.duration event ≤ state.clock + 1 - entered)
    (reached : next ∈ (TickLedger.tick service (contract initial timeouts) state joint).support) :
    event ∈ next.app.config.cut.completed := by
  obtain ⟨closed, resolved, advanced⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨after, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp advanced
  have prior := (inclusion_progress timeouts initial state.app inputs).resolveSlot service
    state joint (.refl valid) closed resolved
  change after ∈ (advance timeouts (state.clock + 1) closed.app).support at moved
  have aligned : closed.app.clock = state.clock := prior.clock.trans (by simpa using clock)
  rw [← aligned] at moved
  rcases prior.ready_or_completed event ready with done | readyHere
  · exact (advance_progress timeouts closed.app after inputs prior.invariant moved).completed done
  · apply advance_completes timeouts event closed.app after inputs prior.invariant readyHere _ moved
    intro owner owned
    obtain ⟨entered, stamp, expires⟩ := due owner owned
    exact ⟨entered, prior.activated event entered stamp readyHere.1,
      by simpa only [aligned] using expires⟩

end VegasExperiments.TickLedgerCompiler
