module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerAdvanceLaw

@[expose] public section

/-! # The canonical continuation through a serviced owned slot -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Vegas.EventGraph Interaction
  GameTheory.Math.Probability

variable {Player Watcher : Type} [DecidableEq Player] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)

local notation "Graph" => setup.informationGraph
local notation "App" => EventGraphRuntime.State Graph
local notation "World" => TickLedger.State Player Unit Watcher (WireBody Graph) App
local notation "Move" => TickLedger.Request Player Watcher (WitnessedSubmission Graph)
local notation "compiled" => compiledContract (Watcher := Watcher) setup timeouts

omit [DecidableEq Watcher] [Fintype Player] [Fintype Watcher] in
private theorem inclusion_origins (before : App) (inputs : (Graph).Inputs) :
    (compiled).InclusionInvariant (fun after =>
      State.ServiceProgress inputs 0 before after ∧ State.ActivationOrigin before after) := by
  let safe := inclusion_progress timeouts (Watcher := Watcher) (compiled).initial before inputs
  let changes := reactiveActivationOrigin timeouts (fun _ _ => PMF.pure ∅)
  constructor
  · intro state author known input invariant
    have progress := safe.encode state author known input invariant.1
    refine ⟨progress, ?_⟩
    cases author with
    | inr _ => exact invariant.2
    | inl who =>
        apply invariant.2.trans (changes.submit state who input)
          (by rw [invariant.1.clock, Nat.add_zero])
        change state.config.cut.completed ⊆
          (submitStep (input.call.register state who) who input.call.packet).config.cut.completed
        rw [submitStep_config, (input.call.register_facts who state).1]
  · intro slot state envelope next invariant accepted
    have progress := safe.accept slot state envelope next invariant.1 accepted
    obtain ⟨message, _, handled⟩ := Option.bind_eq_some_iff.mp accepted
    have growing := (reactiveApplication_graphSteps timeouts (fun _ _ => PMF.pure ∅)).handle
      state message next handled
    exact ⟨progress, invariant.2.trans (changes.handle state message next handled)
      (by rw [invariant.1.clock, Nat.add_zero])
      (EventGraph.Config.Step.path_completed_mono growing)⟩

/-- A successful canonical call in a protected slot preserves the exact
remaining graph law through the clock sweep. Newly ready events get a fresh
timer at inclusion, and a timeout of two or more covers the slot advance. -/
theorem cutoff_tick_canonical
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (durations : ∀ event owner, (Graph).actor? event = some owner → 2 ≤ timeouts.duration event)
    (state : World) (trace : (TickLedger.protocol
      (TickLedger.cutoffService close settle capacity release gossip watch) (compiled)).Trace
      (some state))
    {inputs : (Graph).Inputs} (valid : state.app.Invariant inputs)
    (reference : (Graph).BehavioralProfile)
    (who : Player) (event : (Graph).EventId) (ready : state.app.config.cut.Ready event)
    (owned : (Graph).actor? event = some who) (active : who ∉ state.app.config.defaulted)
    (timely : state.app.WithinDeadline timeouts event)
    (action : (Graph).Action event) (material : WitnessedSubmission Graph)
    (canonical : (canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅) who event
      action (state.app.playerView who)).transmission = some material)
    (joint : Player → Move) (fee : Nat)
    (sends : joint who = .send fee material) (idle : ∀ other, other ≠ who → joint other = .wait)
    (clean : ∀ next ∈ (state.app.config.step event ready action).support, next.defaulted = ∅) :
    let ledger := TickLedger.cutoffService close settle capacity release gossip watch
    let law := TickLedger.tick ledger (compiled) state joint
    (law.bind (fun world => canonicalContinuation reference world.app.config) =
      (state.app.config.step event ready action).bind (canonicalContinuation reference)) ∧
    ∀ next ∈ law.support, ReadyInTime inputs next.app ∧ event ∈ next.app.config.cut.completed := by
  let ledger := TickLedger.cutoffService close settle capacity release gossip watch
  let finish := canonicalContinuation reference
  let resolved := TickLedger.resolveSlot ledger (compiled) state joint
  obtain ⟨native, resolution, graphStep⟩ := cutoff_resolve_canonical setup timeouts
    close settle capacity release gossip watch enough state trace who event ready owned active
    timely action material canonical joint fee sends idle
  have nativeReached : native.config ∈ (state.app.config.step event ready action).support := by
    rw [graphStep]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have clear := clean native.config nativeReached
  have completes : event ∈ native.config.cut.completed := by
    rw [state.app.config.step_cut event ready action _ nativeReached]
    exact (EventOrder.Cut.mem_complete _ _ _ _).mpr (.inl rfl)
  have aligned := typed_clock_eq setup timeouts ledger ⟨some state, trace⟩ state rfl
  have unique {config : (Graph).Config} {left right : (Graph).EventId}
      (rLeft : config.cut.Ready left) (rRight : config.cut.Ready right) : left = right :=
    (Graph).sequentialize_ready_unique config.cut rLeft rRight
  have sweep (closed : World) (reached : closed ∈ resolved.support) :
      let law := advance timeouts (state.clock + 1) closed.app
      (law.bind (finish ∘ State.config) = finish closed.app.config) ∧
      ∀ app ∈ law.support, ReadyInTime inputs app ∧ event ∈ app.config.cut.completed := by
    have frame := (inclusion_origins (Watcher := Watcher) setup timeouts state.app inputs)
      |>.resolveSlot ledger state joint ⟨.refl valid, State.activationOrigin_of_activatedEq rfl⟩
        closed reached
    have after : closed.app = native := by
      have application : closed.app ∈ (resolved.map TickLedger.State.app).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨closed, reached, rfl⟩
      rw [show resolved.map TickLedger.State.app = PMF.pure native.drain from resolution,
        native.drain_eq_of_empty clear, PMF.mem_support_pure_iff] at application
      exact application
    have sameClock : closed.app.clock = state.clock := by
      rw [frame.1.clock, Nat.add_zero, aligned]
    have fresh (event' : (Graph).EventId) (entered : Nat)
        (stamp : closed.app.activatedAt event' = some entered) : entered = closed.app.clock := by
      have liveAfter := ((frame.1.invariant.activated_iff event').mp (by rw [stamp]; rfl)).1
      have new := frame.2 event' entered stamp liveAfter.1
      rcases new with old | started
      · have previously := ((valid.activated_iff event').mp (by rw [old]; rfl)).1
        have identity := unique previously ready
        subst event'
        exact (liveAfter.1 (after.symm ▸ completes)).elim
      · exact le_antisymm (frame.1.invariant.activated_le event' entered stamp)
          (by rwa [sameClock, ← aligned])
    rw [← sameClock]
    obtain ⟨continues, readyNext⟩ := advance_canonical timeouts reference durations
      (fun _ _ _ left right => (unique left right).le) closed.app frame.1.invariant
      (after.symm ▸ clear) fresh
    refine ⟨continues, ?_⟩
    intro app arrived
    have progressed := advance_progress timeouts closed.app app inputs frame.1.invariant arrived
    exact ⟨readyNext app arrived, progressed.completed (after.symm ▸ completes)⟩
  refine ⟨?_, ?_⟩
  · change (TickLedger.tick ledger (compiled) state joint).bind
      (fun world => finish world.app.config) = _
    unfold TickLedger.tick
    rw [PMF.bind_bind]
    calc
      _ = resolved.bind (fun world => finish world.app.config) := by
        apply bind_congr_on_support _
        intro closed reached
        rw [PMF.bind_map]
        exact (sweep closed reached).1
      _ = (resolved.map TickLedger.State.app).bind (finish ∘ State.config) := by
        rw [PMF.bind_map]
        rfl
      _ = _ := by rw [resolution, native.drain_eq_of_empty clear, graphStep, PMF.pure_bind,
          PMF.pure_bind]; rfl
  · intro next reached
    obtain ⟨closed, arrived, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
    obtain ⟨app, advanced, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
    exact (sweep closed arrived).2 app advanced

/-- When the application has no ready owner, an idle player slot leaves
the canonical continuation law unchanged. The clock sweep can still
execute an entire consecutive run of chance events. -/
theorem cutoff_tick_wait_canonical
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (durations : ∀ event owner, (Graph).actor? event = some owner → 2 ≤ timeouts.duration event)
    (state : World) (trace : (TickLedger.protocol
      (TickLedger.cutoffService close settle capacity release gossip watch) (compiled)).Trace
      (some state))
    {inputs : (Graph).Inputs} (valid : state.app.Invariant inputs)
    (reference : (Graph).BehavioralProfile) (clean : state.app.config.defaulted = ∅)
    (noTurn : ∀ event, state.app.config.cut.Ready event → (Graph).actor? event = none) :
    let ledger := TickLedger.cutoffService close settle capacity release gossip watch
    let law := TickLedger.tick ledger (compiled) state (fun _ => .wait)
    (law.bind (fun world => canonicalContinuation reference world.app.config) =
      canonicalContinuation reference state.app.config) ∧
    ∀ next ∈ law.support, ReadyInTime inputs next.app := by
  let ledger := TickLedger.cutoffService close settle capacity release gossip watch
  let finish := canonicalContinuation reference
  let resolved := TickLedger.resolveSlot ledger (compiled) state (fun _ => .wait)
  have aligned := typed_clock_eq setup timeouts ledger ⟨some state, trace⟩ state rfl
  have resolution : resolved.map TickLedger.State.app = PMF.pure state.app :=
    TickLedger.cutoff_resolve_wait (compiled) close settle capacity release gossip watch
      enough (fun _ _ _ _ => rfl) (by
        intro clock app packet watcher belongs
        rcases packet with ⟨⟨author, index⟩, price, data⟩
        change author = .inr watcher at belongs
        subst author
        rfl) state trace
  have fresh (event : (Graph).EventId) (entered : Nat)
      (stamp : state.app.activatedAt event = some entered) : entered = state.app.clock := by
    obtain ⟨ready, actor⟩ := (valid.activated_iff event).mp (by rw [stamp]; rfl)
    rw [noTurn event ready] at actor
    cases actor
  have sweep (closed : World) (reached : closed ∈ resolved.support) :
      let law := advance timeouts (state.clock + 1) closed.app
      (law.bind (finish ∘ State.config) = finish state.app.config) ∧
      ∀ app ∈ law.support, ReadyInTime inputs app := by
    have projected : closed.app ∈ (resolved.map TickLedger.State.app).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨closed, reached, rfl⟩
    rw [resolution, PMF.mem_support_pure_iff] at projected
    rw [projected, ← aligned]
    exact advance_canonical timeouts reference durations
      (fun config _ _ left right =>
        ((Graph).sequentialize_ready_unique config.cut left right).le) state.app valid clean fresh
  refine ⟨?_, ?_⟩
  · change (TickLedger.tick ledger (compiled) state (fun _ => .wait)).bind
      (fun world => finish world.app.config) = _
    unfold TickLedger.tick
    rw [PMF.bind_bind]
    calc
      _ = resolved.bind (fun _ => finish state.app.config) := by
        apply bind_congr_on_support _
        intro closed reached
        rw [PMF.bind_map]
        exact (sweep closed reached).1
      _ = _ := PMF.bind_const _ _
  · intro next reached
    obtain ⟨closed, arrived, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
    obtain ⟨app, advanced, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
    exact (sweep closed arrived).2 app advanced

end VegasExperiments.TickLedgerCompiler
