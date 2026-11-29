module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerBlockEffect
public import VegasExperiments.TickLedgerSourceSafety
public import Vegas.Pending.CanonicalCallExecution

@[expose] public section

/-! # Exact typed effects at the local cutoff -/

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

/-- An emitted, timely canonical action is included and implements its exact
graph transition at the cutoff. The equality measures the application just
before the clock sweep, which can itself execute later events. -/
theorem cutoff_resolve_canonical
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (state : World) (trace : (TickLedger.protocol
      (TickLedger.cutoffService close settle capacity release gossip watch) (compiled)).Trace
      (some state))
    (who : Player) (event : (Graph).EventId) (ready : state.app.config.cut.Ready event)
    (owned : (Graph).actor? event = some who) (active : who ∉ state.app.config.defaulted)
    (timely : state.app.WithinDeadline timeouts event)
    (action : (Graph).Action event) (material : WitnessedSubmission Graph)
    (canonical : (canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅) who event
      action (state.app.playerView who)).transmission = some material)
    (joint : Player → Move) (fee : Nat)
    (sends : joint who = .send fee material) (idle : ∀ other, other ≠ who → joint other = .wait) :
    let reference := TickLedger.cutoffService close settle capacity release gossip watch
    ∃ native : App, (TickLedger.resolveSlot reference (compiled) state joint).map
        TickLedger.State.app = PMF.pure native.drain ∧
      state.app.config.step event ready action = PMF.pure native.config := by
  let reference := TickLedger.cutoffService close settle capacity release gossip watch
  have valid := typed_binding_invariant setup timeouts reference ⟨some state, trace⟩ state rfl
  let known := state.availableEvidence close release (.inl who)
  obtain ⟨native, accepted, move⟩ := canonicalReactiveDecision_accepts timeouts
    (fun _ _ => PMF.pure ∅) state.app valid who (state.serial (.inl who))
    (known.filterMap playerMessage) event ready owned active timely action material canonical
  have cutoff := TickLedger.cutoff_resolve_single_send (compiled)
    close settle capacity release gossip watch enough (fun _ _ _ _ => rfl)
    (by
      intro clock app packet watcher belongs
      rcases packet with ⟨⟨author, index⟩, price, data⟩
      change author = .inr watcher at belongs
      subst author
      rfl)
    state trace joint who fee material sends idle
  let staged := (eventApplication timeouts).submit state.app who material
  let body := (eventApplication timeouts).packet staged who (known.filterMap playerMessage) material
  let packet : TickLedger.Envelope Player Watcher (WireBody Graph) :=
    ⟨(.inl who, state.serial (.inl who)), ⟨fee, some body⟩⟩
  have handles : accept timeouts state.clock staged packet = some native.drain := accepted
  refine ⟨native, ?_, move⟩
  change (TickLedger.resolveSlot reference (compiled) state joint).map TickLedger.State.app = _
  rw [cutoff]
  change PMF.pure ((accept timeouts state.clock staged packet).getD staged) = _
  rw [handles, Option.getD_some]

/-- While the ready owner waits or relays at the cutoff, arbitrary requests
from the other players cannot advance the source graph before the clock sweep. -/
theorem cutoff_resolve_config_eq_of_owner_silent
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (state closed : World) (trace : (TickLedger.protocol
      (TickLedger.cutoffService close settle capacity release gossip watch) (compiled)).Trace
      (some state))
    (who : Player) (event : (Graph).EventId) (ready : state.app.config.cut.Ready event)
    (owned : (Graph).actor? event = some who) (joint : Player → Move)
    (silent : ∀ fee input, joint who ≠ .send fee input)
    (reached : closed ∈ (TickLedger.resolveSlot
      (TickLedger.cutoffService close settle capacity release gossip watch)
      (compiled) state joint).support) : closed.app.config = state.app.config := by
  let ledger := TickLedger.cutoffService close settle capacity release gossip watch
  obtain ⟨submitted, sent, packets, applies, other⟩ :=
    TickLedger.cutoff_resolve_without_sender (compiled) close settle capacity release gossip watch
      enough state closed trace joint who silent reached
  have stays := submit_config_eq timeouts ledger (compiled).initial state submitted joint sent
  rw [applies, ← stays]
  apply applyBlock_config_eq_without_ready_sender timeouts
  intro packet member sender candidate authored before
  have same := (Graph).sequentialize_ready_unique state.app.config.cut (stays ▸ before) ready
  subst candidate
  rw [owned]
  intro actor
  exact other packet member (by rw [authored, Option.some.inj actor])

/-- The reserved cutoff may publish arbitrary foreign traffic during an
owned turn. Only the ready owner's authenticated packets affect block
execution. Packets for events enabled during the block have no usable
token, because all included envelopes were emitted before application. -/
theorem cutoff_resolve_apply_ready_sender
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (state closed : World) (trace : (TickLedger.protocol
      (TickLedger.cutoffService close settle capacity release gossip watch) (compiled)).Trace
      (some state))
    (who : Player) (event : (Graph).EventId) (ready : state.app.config.cut.Ready event)
    (owned : (Graph).actor? event = some who) (joint : Player → Move)
    (reached : closed ∈ (TickLedger.resolveSlot (TickLedger.cutoffService close settle capacity
      release gossip watch) (compiled) state joint).support) :
    let ledger := TickLedger.cutoffService close settle capacity release gossip watch
    ∃ submitted ∈ (ledger.submit (compiled).encode state joint).support, ∃ packets,
      (∀ packet ∈ packets, packet.sender = .inl who) ∧
      closed.app = (TickLedger.applyBlock (compiled) state.clock submitted.app packets).1 := by
  let service := TickLedger.cutoffService close settle capacity release gossip watch
  let keep (packet : TickLedger.Envelope Player Watcher (WireBody Graph)) :=
    decide (packet.sender = .inl who)
  obtain ⟨submitted, sent, packets, application, _, fresh⟩ :=
    TickLedger.cutoff_resolve_fresh_packets (compiled) close settle capacity release gossip watch
      enough state closed trace joint reached
  refine ⟨submitted, sent, packets.filter keep, fun packet inside =>
    of_decide_eq_true (List.mem_filter.mp inside).2, application.trans ?_⟩
  let stable (app : App) := state.app.config.cut.completed ⊆ app.config.cut.completed
  have staged := submit_config_eq timeouts service (compiled).initial state submitted joint sent
  apply TickLedger.applyBlock_filter_app (compiled) state.clock submitted.app packets keep stable
  · intro event member
    exact staged.symm ▸ member
  · intro before packet next preserved accepted item member
    exact EventGraph.Config.Step.path_completed_mono
      (accept_graph_steps timeouts state.clock before next packet accepted) (preserved member)
  · intro before preserved packet included rejected
    obtain ⟨entry, registered, new, same⟩ := fresh packet included
    obtain ⟨emission, author, known, _, input, configEq, sender, encoded, _⟩ :=
      service.newAdmission_encoding (compiled) State.config (encode_config_eq timeouts)
        state submitted joint sent entry registered new
    rw [same] at sender encoded
    rcases packet with ⟨⟨actual, serial⟩, price, body⟩
    change actual = author at sender
    change body = ((compiled).encode emission author known input).2 at encoded
    subst actual
    subst body
    cases verdict : accept timeouts state.clock before
        ⟨(author, serial), ⟨price, ((compiled).encode emission author known input).2⟩⟩ with
    | none => exact verdict
    | some next =>
        cases author with
        | inr watcher => cases verdict
        | inl sender =>
            obtain ⟨event', _, priorReady, _, actor⟩ :=
              admit_ready_of_accept timeouts emission before next
                (fun _ member => preserved (configEq ▸ member)) sender known input
                state.clock serial price verdict
            have same := (Graph).sequentialize_ready_unique _ (configEq ▸ priorReady) ready
            subst event'
            have identity : sender = who := Option.some.inj (actor.symm.trans owned)
            subst sender
            change decide ((Sum.inl who : TickLedger.Author Player Watcher) = .inl who) = false
              at rejected
            simp at rejected

variable {Builder : Type} [DecidableEq Builder]

/-- When the ready owner has no canonical call to retry, the client draws
from the graph policy using the current application view. -/
theorem request_of_no_recorded_submission
    (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
    (reference : setup.informationGraph.BehavioralProfile)
    (fee : Player → Nat) (who : Player) (state :
      TickLedger.State Player Builder Watcher (WireBody Graph) App)
    (event : (Graph).EventId) (owned : (Graph).actor? event = some who)
    (turn : state.app.publicView.ownTurn? who = some event)
    (active : who ∉ state.app.config.defaulted)
    (info : (game setup timeouts service).InfoState who)
    (current : info.1 = TickLedger.localView service (compiled) State.publicView
      State.playerView who (some state))
    (fresh : info.2.findSome? (retrySubmission setup timeouts who event) = none) :
    request setup timeouts service reference fee who info =
      (actionDistribution reference state.app.config event).map (fun action =>
        (canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅) who event action
          (state.app.playerView who)).transmission.elim
            TickLedger.Request.wait (TickLedger.Request.send (fee who))) := by
  rw [actionDistribution_of_actor _ _ owned, dite_eq_right active]
  have same : (state.app.playerView who).who = who := rfl
  have localActive : who ∉ (state.app.playerView who).observation.defaulted := active
  simp only [request, current, TickLedger.localView, Option.map_some, turn, fresh,
    dite_eq_left same, dite_eq_left owned, dite_eq_left localActive]
  rfl

/-- A fresh choice at the ready view has its graph law after the cutoff
whenever every supported choice sends and no choice defaults. -/
theorem cutoff_resolve_fresh_choice
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (state : World) (trace : (TickLedger.protocol
      (TickLedger.cutoffService close settle capacity release gossip watch) (compiled)).Trace
      (some state))
    (reference : (Graph).BehavioralProfile) (fee : Player → Nat)
    (who : Player) (event : (Graph).EventId) (ready : state.app.config.cut.Ready event)
    (owned : (Graph).actor? event = some who) (active : who ∉ state.app.config.defaulted)
    (timely : state.app.WithinDeadline timeouts event)
    (fresh : ((game setup timeouts
      (TickLedger.cutoffService close settle capacity release gossip watch)).infoOf who
        trace).2.findSome? (retrySubmission setup timeouts who event) = none)
    (transmits : ∀ action ∈ (actionDistribution reference state.app.config event).support,
      (canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅)
        who event action (state.app.playerView who)).transmission.isSome)
    (clean : ∀ next ∈ (eventStep reference state.app.config event ready).support,
      next.defaulted = ∅) :
    let ledger := TickLedger.cutoffService close settle capacity release gossip watch
    let info := (game setup timeouts ledger).infoOf who trace
    (((request setup timeouts ledger reference fee who info).bind fun move =>
      TickLedger.resolveSlot ledger (compiled) state
        (Function.update (fun _ => TickLedger.Request.wait) who move)).map
      (fun world => world.app.config)) = eventStep reference state.app.config event ready := by
  let ledger := TickLedger.cutoffService close settle capacity release gossip watch
  let info := (game setup timeouts ledger).infoOf who trace
  let responses (move : Move) := Function.update (fun _ => TickLedger.Request.wait) who move
  let execute (move : Move) := TickLedger.resolveSlot ledger (compiled) state (responses move)
  change ((request setup timeouts ledger reference fee who info).bind execute).map
    (fun world => world.app.config) = _
  rw [request_of_no_recorded_submission setup timeouts ledger reference fee who state event owned
    (ownTurn?_of_ready setup state.app ready owned) active info
      (TickLedger.current_view ledger (compiled) State.publicView State.playerView who trace) fresh,
    PMF.bind_map, PMF.map_bind]
  unfold eventStep
  apply bind_congr_on_support _
  intro action drawn
  obtain ⟨material, sends⟩ := Option.isSome_iff_exists.mp (transmits action drawn)
  change (execute ((canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅)
    who event action (state.app.playerView who)).transmission.elim .wait (.send (fee who)))).map
      (fun world => world.app.config) = _
  rw [sends, Option.elim_some]
  let joint := responses (.send (fee who) material)
  obtain ⟨native, slot, graphStep⟩ := cutoff_resolve_canonical setup timeouts
    close settle capacity release gossip watch enough state trace who event ready owned active
    timely action material sends joint (fee who) (Function.update_self _ _ _)
    (fun other different => Function.update_of_ne different _ _)
  have clear : native.config.defaulted = ∅ := by
    apply clean
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨action, drawn, by
      rw [graphStep]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  change (TickLedger.resolveSlot ledger (compiled) state joint).map
    (State.config ∘ TickLedger.State.app) = _
  rw [← PMF.map_comp, slot, PMF.pure_map, native.drain_eq_of_empty clear, graphStep]

section Chance

variable {graph : EventGraph Player L}

omit [Fintype Player] in
/-- The clock sweep's ready chance command has exactly the graph event law
before any public default. Automatic draining is then inert. -/
theorem serviceEvent_sample_config (timeouts : EventTimeouts graph)
    (reference : graph.BehavioralProfile) (state : EventGraphRuntime.State graph)
    (event : graph.EventId) (ready : state.config.cut.Ready event)
    (ownerless : graph.actor? event = none) (clean : state.config.defaulted = ∅) :
    (serviceEvent timeouts event state).map State.config =
      eventStep reference state.config event ready := by
  cases node : nodeView graph event with
  | bind actor payload outputEq codeEq =>
      have owned := nodeView_bind_actor outputEq codeEq
      rw [ownerless] at owned
      cases owned
  | resolve actor payload binding checks outputEq codeEq =>
      have owned := nodeView_resolve_actor outputEq codeEq
      rw [ownerless] at owned
      cases owned
  | sample payload law outputEq codeEq =>
      let action : graph.Action event := cast (congrArg EventField.Action outputEq.symm) PUnit.unit
      have same : EventCode.actionOfActorNone (graph.nodes event) ownerless = action :=
        EventCode.action_eq_of_actor_none (graph.nodes event) ownerless _ _
      rw [eventStep, actionDistribution_of_ownerless _ _ ownerless, PMF.pure_bind, same]
      let command : EnvironmentCommand graph := if (graph.actor? event).isSome then
        .expire event else .executeSample event
      have samples : command = .executeSample event := by simp [command, ownerless]
      change (((environmentStep timeouts state command).map State.drain).map State.config) = _
      rw [samples, environmentStep_executeSample_eq timeouts state event ready payload law outputEq
        codeEq node, PMF.map_comp, PMF.map_comp]
      conv_rhs => rw [← PMF.map_id (state.config.step event ready action)]
      apply map_congr_on_support _
      intro next reached
      rw [Function.comp_apply, Function.comp_apply, State.drain_eq_of_empty]
      · rfl
      · exact (state.config.step_defaulted_of_actor_none next event ready action reached
          ownerless).trans clean

end Chance

end VegasExperiments.TickLedgerCompiler
