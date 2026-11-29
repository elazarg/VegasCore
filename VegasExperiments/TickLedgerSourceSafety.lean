module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerCompiler
public import VegasExperiments.TickLedgerInvariant
public import Vegas.Pending.ReactiveAssociationEvidence
public import Vegas.Pending.ReactiveServiceProgress

@[expose] public section

/-! # Source execution provenance for the typed tick ledger -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime
  GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L}

theorem graph_reachable_of_steps {inputs : graph.Inputs} {before after : graph.Config}
    (start : before.Reachable inputs) (moves : Relation.ReflTransGen EventGraph.Config.Step
      before after) : after.Reachable inputs := by
  induction moves with
  | refl => exact start
  | tail _ edge induction =>
      obtain ⟨event, ready, action, supported⟩ := edge
      exact .step induction event ready action _ supported

variable (timeouts : EventTimeouts graph)

theorem serviceEvent_graph_steps (event : graph.EventId)
    (before after : EventGraphRuntime.State graph)
    (supported : after ∈ (serviceEvent timeouts event before).support) :
    Relation.ReflTransGen EventGraph.Config.Step before.config after.config :=
  (reactiveApplication_graphSteps timeouts (fun _ _ => PMF.pure ∅)).environment
    before _ after supported

theorem advance_graph_steps (slot : Nat) (before after : EventGraphRuntime.State graph)
    (supported : after ∈ (advance timeouts slot before).support) :
    Relation.ReflTransGen EventGraph.Config.Step before.config after.config := by
  unfold advance at supported
  have propagate (events : List graph.EventId) (start : PMF (EventGraphRuntime.State graph))
      (paths : ∀ first ∈ start.support,
        Relation.ReflTransGen EventGraph.Config.Step before.config first.config)
      (supported : after ∈ (events.foldl
        (fun law event => law.bind (serviceEvent timeouts event)) start).support) :
      Relation.ReflTransGen EventGraph.Config.Step before.config after.config := by
    induction events generalizing start with
    | nil => exact paths after supported
    | cons event rest induction =>
        apply induction _ _ supported
        intro next reached
        obtain ⟨prior, member, stepped⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
        exact (paths prior member).trans
          (serviceEvent_graph_steps timeouts event prior next stepped)
  apply propagate _ _ _ supported
  intro first selected
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp selected
  exact .refl

private theorem serviceEvent_clock (event : graph.EventId)
    (before after : EventGraphRuntime.State graph)
    (supported : after ∈ (serviceEvent timeouts event before).support) :
    after.clock = before.clock := by
  unfold serviceEvent at supported
  split at supported <;>
    (have kept := reactiveApplication_environment_clock timeouts _ before after _ supported
     exact kept.trans (Nat.add_zero _))

theorem advance_clock (slot : Nat) (before after : EventGraphRuntime.State graph)
    (supported : after ∈ (advance timeouts slot before).support) : after.clock = slot := by
  have propagate (events : List graph.EventId) (law : PMF (EventGraphRuntime.State graph))
      (holds : ∀ state ∈ law.support, state.clock = slot)
      (arrived : after ∈ (events.foldl
        (fun law event => law.bind (serviceEvent timeouts event)) law).support) :
      after.clock = slot := by
    induction events generalizing law with
    | nil => exact holds _ arrived
    | cons event remaining induction =>
        refine induction _ (fun next reached => ?_) arrived
        obtain ⟨prior, member, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
        exact (serviceEvent_clock timeouts event prior next moved).trans (holds prior member)
  apply propagate _ _ _ supported
  intro first selected
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp selected
  rfl

/-- A state property survives the tick's event sweep if it survives each
local event command and the initial clock update. -/
theorem advance_preserves (valid : EventGraphRuntime.State graph → Prop)
    (maintain : ∀ event before after, valid before →
      after ∈ (serviceEvent timeouts event before).support → valid after)
    (reclock : ∀ state slot, valid state → valid { state with clock := slot })
    (slot : Nat) (state next : EventGraphRuntime.State graph) (holds : valid state)
    (arrived : next ∈ (advance timeouts slot state).support) : valid next := by
  have along (events : List graph.EventId) (law : PMF (EventGraphRuntime.State graph))
      (supported : ∀ value ∈ law.support, valid value)
      (reached : next ∈ (events.foldl
        (fun law event => law.bind (serviceEvent timeouts event)) law).support) :
      valid next := by
    induction events generalizing law with
    | nil => exact supported next reached
    | cons event rest induction =>
        apply induction _ _ reached
        intro after moved
        obtain ⟨before, drawn, step⟩ := (PMF.mem_support_bind_iff _ _ _).mp moved
        exact maintain event before after (supported before drawn) step
  apply along _ _ _ arrived
  intro stamped drawn
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp drawn
  exact reclock state slot holds

variable {Watcher : Type}

/-- Local invariants of the graph application lift to the tick contract.
The application proof needs a supported initial state and preservation
under the tick clock update. Transport and builder behavior are separate. -/
theorem contractInvariant_of_reactive (initial : PMF (EventGraphRuntime.State graph))
    (valid : EventGraphRuntime.State graph → Prop)
    (application : (eventApplication timeouts).Invariant valid)
    (starts : ∀ state ∈ initial.support, valid state)
    (reclock : ∀ state slot, valid state → valid { state with clock := slot }) :
    (contract (Watcher := Watcher) initial timeouts).Invariant valid where
  initial := starts
  encode := by
    intro state author _ input holds
    cases author with
    | inr _ => exact holds
    | inl who => exact application.submit state who input holds
  accept := by
    intro slot state envelope next holds accepted
    obtain ⟨message, _, handled⟩ := Option.bind_eq_some_iff.mp accepted
    exact application.handle state message next holds handled
  advance := advance_preserves timeouts valid
    (fun _ before after holds moved => application.environment before _ after holds moved) reclock

/-- The application effect of an accepted wire call follows graph steps,
including any automatic drainage after the addressed event. -/
theorem accept_graph_steps (clock : Nat) (state next : EventGraphRuntime.State graph)
    (envelope : TickLedger.Envelope Player Watcher (WireBody graph))
    (accepted : accept timeouts clock state envelope = some next) :
    Relation.ReflTransGen EventGraph.Config.Step state.config next.config := by
  obtain ⟨message, _, valid⟩ := Option.bind_eq_some_iff.mp accepted
  exact (reactiveApplication_graphSteps timeouts (fun _ _ => PMF.pure ∅)).handle
    state message next valid

/-- An application trace retains a graph execution starting at one of the
original typed inputs, even when the ledger fails, reorders or drops calls. -/
theorem graphReachability (initial : PMF (EventGraphRuntime.State graph))
    (seeds : Set graph.Inputs)
    (compatible : ∀ app ∈ initial.support, ∃ inputs ∈ seeds, app.config.Reachable inputs) :
    (contract (Watcher := Watcher) initial timeouts).Invariant
      (fun state => ∃ inputs ∈ seeds, state.config.Reachable inputs) where
  initial := compatible
  encode := by
    intro state author known input reached
    cases author with
    | inr watch => exact reached
    | inl player =>
        obtain ⟨inputs, initial, reachable⟩ := reached
        exact ⟨inputs, initial, graph_reachable_of_steps reachable
          ((reactiveApplication_graphSteps timeouts (fun _ _ => PMF.pure ∅)).submit
            state player input)⟩
  accept := by
    intro slot state envelope next reached accepted
    obtain ⟨inputs, initial, reachable⟩ := reached
    exact ⟨inputs, initial, graph_reachable_of_steps reachable
      (accept_graph_steps timeouts slot state next envelope accepted)⟩
  advance := by
    intro slot before after reached moved
    obtain ⟨inputs, initial, reachable⟩ := reached
    exact ⟨inputs, initial, graph_reachable_of_steps reachable
      (advance_graph_steps timeouts slot before after moved)⟩

theorem encode_config_eq (state : EventGraphRuntime.State graph)
    (author : TickLedger.Author Player Watcher)
    (known : List (TickLedger.Envelope Player Watcher (WireBody graph)))
    (input : WitnessedSubmission graph) :
    ((encode timeouts) state author known input).1.config = state.config := by
  cases author with
  | inl who =>
      change (submitStep (input.call.register state who) who input.call.packet).config = _
      rw [submitStep_config, (input.call.register_facts who state).1]
  | inr watcher => rfl

/-- Authored preparations and relays leave the graph configuration intact.
They can change private catalogues and routing histories. -/
theorem submit_config_eq {Builder : Type}
    [DecidableEq Builder] [DecidableEq Watcher] [Fintype Player] [Fintype Watcher]
    (service : Ledger (Builder := Builder) (Watcher := Watcher) graph)
    (initial : PMF (EventGraphRuntime.State graph))
    (state submitted : TickLedger.State Player Builder Watcher (WireBody graph)
      (EventGraphRuntime.State graph))
    (joint : Player → TickLedger.Request Player Watcher (WitnessedSubmission graph))
    (reached : submitted ∈ (service.submit (contract initial timeouts).encode
      state joint).support) : submitted.app.config = state.app.config := by
  apply service.submit_preserves (contract initial timeouts)
    (fun world => world.app.config = state.app.config) _ state joint rfl submitted reached
  intro world owner request holds
  cases request with
  | wait => exact holds
  | relay =>
      simp only [TickLedger.State.request]
      split <;> exact holds
  | send fee input =>
      exact (encode_config_eq timeouts world.app owner _ input).trans holds

/-- A raw accepted call must name a currently ready event of its authenticated
sender. The token check and the payload validator are both part of acceptance. -/
theorem accept_requires_owned_ready (slot : Nat)
    (state next : EventGraphRuntime.State graph)
    (envelope : TickLedger.Envelope Player Watcher (WireBody graph))
    (accepted : accept timeouts slot state envelope = some next) :
    ∃ who event, envelope.sender = .inl who ∧
      state.config.cut.Ready event ∧ graph.actor? event = some who := by
  obtain ⟨message, decoded, handled⟩ := Option.bind_eq_some_iff.mp accepted
  change (eventApplication timeouts).handle state message = some next at handled
  obtain ⟨native, performed, _⟩ := reactiveHandle_call handled
  obtain ⟨event, named, ready, _, _⟩ := handle_config_mem_step
    timeouts state native ⟨message.id, message.payload.call⟩ performed
  have owned := handle_sender_actor timeouts state native
    ⟨message.id, message.payload.call⟩ performed event named
  cases author : envelope.sender with
  | inr watcher =>
      simp only [playerMessage, author] at decoded
      cases decoded
  | inl who =>
      simp only [playerMessage, author, Option.map_eq_some_iff] at decoded
      obtain ⟨wire, _, rfl⟩ := decoded
      exact ⟨who, event, rfl, ready, owned⟩

/-- A call that is accepted after arbitrary delay was already enabled when
its wire body was issued. The actual handler still checks an open event and
the authenticated sender at inclusion. Relays preserve this issued body. -/
theorem admit_ready_of_accept
    (emission inclusion next : EventGraphRuntime.State graph)
    (monotone : emission.config.cut.completed ⊆ inclusion.config.cut.completed)
    (who : Player) (known : List (TickLedger.Envelope Player Watcher (WireBody graph)))
    (input : WitnessedSubmission graph) (clock serial fee : Nat)
    (accepted : accept (Watcher := Watcher) timeouts clock inclusion
      ⟨(.inl who, serial), ⟨fee, (encode timeouts emission (.inl who) known input).2⟩⟩ =
        some next) :
    ∃ event, input.call.packet.event? graph = some event ∧
      emission.config.cut.Ready event ∧ inclusion.config.cut.Ready event ∧
      graph.actor? event = some who := by
  let staged := (eventApplication timeouts).submit emission who input
  let wire := (eventApplication timeouts).packet staged who
    (known.filterMap playerMessage) input
  have token : wire.token = emission.publicView.tokenFor input.call.packet :=
    reactiveApplication_packet_token timeouts (fun _ _ => PMF.pure ∅) emission who
      (known.filterMap playerMessage) input
  change (eventApplication timeouts).handle inclusion ⟨(who, serial), wire⟩ = some next
    at accepted
  obtain ⟨valid, native, executed, _⟩ := reactiveApplication_handle_eq_some timeouts
    (fun _ _ => PMF.pure ∅) inclusion next ⟨(who, serial), wire⟩ accepted
  obtain ⟨event, named, ready, _, _⟩ := handle_config_mem_step timeouts inclusion native
    ⟨(who, serial), wire.call⟩ executed
  have namedInput : input.call.packet.event? graph = some event := named
  have owned := handle_sender_actor timeouts inclusion native
    ⟨(who, serial), wire.call⟩ executed event named
  obtain ⟨issued, addressed, stamped⟩ := (WitnessedPacket.tokenValid_iff wire).mp valid
  have same : issued = event := Option.some.inj (addressed.symm.trans named)
  subst issued
  rw [token, PublicView.tokenFor, namedInput, Option.bind_some] at stamped
  have predecessors := (emission.publicView.readinessToken?_eq_some_iff event ⟨event⟩).mp stamped
  exact ⟨event, namedInput, ⟨fun done => ready.1 (monotone done), fun prior required =>
    (emission.config.history_exact prior).mp (predecessors.2 prior required)⟩, ready, owned⟩

/-- An authentic opening can enter transport before its publication
prerequisites. This body carries the owned certificate and no readiness
token. The token rule constrains inclusion rather than who learns the value. -/
theorem encode_early_certified_opening
    (state : EventGraphRuntime.State graph) (who : Player)
    (known : List (TickLedger.Envelope Player Watcher (WireBody graph)))
    (event prior : graph.EventId) (required : prior ∈ graph.order.predecessors event)
    (pending : prior ∉ state.config.cut.completed)
    (fact : OpeningFact graph) (owner : fact.handle.1 = who) (authentic : fact.Holds state) :
    (encode timeouts state (.inl who) known
      (disclosureSubmission (.opening event fact.handle fact.raw))).2 =
      some ⟨.opening event fact.handle fact.raw, some fact, none⟩ := by
  have blocked : state.publicView.readinessToken? event = none := by
    unfold PublicView.readinessToken?
    apply ite_eq_right
    intro issued
    exact pending ((state.config.history_exact prior).mp (issued prior required))
  have verifies : state.candidates.verify fact.handle fact.raw = true :=
    (CommitmentCandidates.verify_eq_true_iff _ _ _).mpr authentic
  change some ((disclosureSubmission (.opening event fact.handle fact.raw)).emit
    state who (known.filterMap playerMessage)) = _
  cases fact
  simp_all only [disclosureSubmission, WitnessedSubmission.emit, and_self, ↓reduceIte,
    PublicView.tokenFor, Payload.event?, Option.bind_some]

/-- A block with no packet from a currently ready owner cannot execute a
graph action. This tests the packet's authenticated author, including for
copies relayed by others. -/
theorem applyBlock_config_eq_without_ready_sender (initial : PMF (EventGraphRuntime.State graph))
    (slot : Nat) (state : EventGraphRuntime.State graph)
    (packets : List (TickLedger.Envelope Player Watcher (WireBody graph)))
    (noCall : ∀ packet ∈ packets, ∀ who event, packet.sender = .inl who →
      state.config.cut.Ready event → graph.actor? event ≠ some who) :
    ((TickLedger.applyBlock (contract initial timeouts) slot state packets).1).config =
      state.config := by
  let apply (current : EventGraphRuntime.State graph × List (TickLedger.Receipt Player Watcher))
      (packet : TickLedger.Envelope Player Watcher (WireBody graph)) :=
    let next := (contract initial timeouts).accept slot current.1 packet
    (next.getD current.1, current.2 ++ [⟨packet.id, next.isSome⟩])
  have stays (remaining : List (TickLedger.Envelope Player Watcher (WireBody graph)))
      (subset : remaining ⊆ packets) (current : EventGraphRuntime.State graph ×
        List (TickLedger.Receipt Player Watcher)) (same : current.1.config = state.config) :
      (remaining.foldl apply current).1.config = state.config := by
    induction remaining generalizing current with
    | nil => exact same
    | cons packet rest induction =>
        apply induction (fun packet member => subset (List.mem_cons_of_mem _ member))
        have rejects : accept timeouts slot current.1 packet = none := by
          cases verdict : accept timeouts slot current.1 packet with
          | none => rfl
          | some next =>
              obtain ⟨who, event, authored, ready, owned⟩ := accept_requires_owned_ready
                timeouts slot current.1 next packet verdict
              exact (noCall packet (subset (List.mem_cons_self ..)) who event
                authored (same ▸ ready) owned).elim
        simpa only [apply, contract, rejects, Option.getD_none] using same
  exact stays packets (fun _ member => member) (state, []) rfl

/-- With no ready owner, every authored or relayed call in the slot leaves
the graph configuration intact. The environment sweep can still make progress
after this phase. The result holds under every joint request and service. -/
theorem resolveSlot_config_eq_without_ready_owner {Builder : Type}
    [DecidableEq Builder] [DecidableEq Watcher] [Fintype Player] [Fintype Watcher]
    (service : Ledger (Builder := Builder) (Watcher := Watcher) graph)
    (initial : PMF (EventGraphRuntime.State graph))
    (state closed : TickLedger.State Player Builder Watcher (WireBody graph)
      (EventGraphRuntime.State graph))
    (joint : Player → TickLedger.Request Player Watcher (WitnessedSubmission graph))
    (ownerless : ∀ event, state.app.config.cut.Ready event → graph.actor? event = none)
    (reached : closed ∈ (TickLedger.resolveSlot service (contract initial timeouts)
      state joint).support) : closed.app.config = state.app.config := by
  let valid (app : EventGraphRuntime.State graph) := app.config = state.app.config
  have preserve : (contract (Watcher := Watcher) initial timeouts).InclusionInvariant valid := by
    constructor
    · intro app author known input holds
      exact (encode_config_eq timeouts app author known input).trans holds
    · intro clock app envelope next holds accepted
      obtain ⟨who, event, _, ready, owned⟩ := accept_requires_owned_ready
        timeouts clock app next envelope accepted
      have absent := ownerless event (holds ▸ ready)
      rw [absent] at owned
      cases owned
  exact preserve.resolveSlot service state joint rfl closed reached

variable {Builder : Type} [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

/-- On every legal history, a successful binding has the typed value of
its immutable accepted handle. Local delivery and publication can fail. -/
theorem typed_binding_invariant (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
    (history : History setup timeouts service)
    (world : TickLedger.State Player Builder Watcher (WireBody setup.informationGraph)
      (EventGraphRuntime.State setup.informationGraph))
    (reached : history.state = some world) : world.app.BindingInvariant := by
  have preserved := contractInvariant_of_reactive (Watcher := Watcher) timeouts
    (compiledContract (Watcher := Watcher) setup timeouts).initial
    EventGraphRuntime.State.BindingInvariant
    (reactiveBindingInvariant timeouts (fun _ _ => PMF.pure ∅))
    (fun _ drawn => by
      obtain ⟨initial, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp drawn
      exact EventGraphRuntime.State.initial_bindingInvariant
        (graph := setup.informationGraph) (setup.eventInputs initial))
    (fun _ _ holds => holds.copy rfl rfl rfl)
  exact preserved.trace service history.trace world reached

/-- Every reachable compiled application configuration has a source input
from the actual setup prior and a finite typed graph execution from it. -/
theorem typed_execution_sound (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
    (history : History setup timeouts service)
    (world : TickLedger.State Player Builder Watcher (WireBody setup.informationGraph)
      (EventGraphRuntime.State setup.informationGraph))
    (reached : history.state = some world) :
    ∃ initial ∈ setup.initialDistribution.support,
      EventGraph.Config.Reachable (graph := setup.informationGraph)
        (setup.eventInputs initial) world.app.config := by
  let seeds : Set setup.informationGraph.Inputs :=
    (fun initial => setup.eventInputs initial) '' setup.initialDistribution.support
  have starting : ∀ app ∈ (compiledContract (Watcher := Watcher) setup timeouts).initial.support,
      ∃ inputs ∈ seeds, app.config.Reachable inputs := by
    intro app supported
    obtain ⟨initial, drawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
    exact ⟨setup.eventInputs initial, ⟨initial, drawn, rfl⟩, .initial⟩
  obtain ⟨_, ⟨initial, drawn, rfl⟩, path⟩ :=
    (graphReachability (Watcher := Watcher) timeouts _ seeds starting).trace
      service history.trace world reached
  exact ⟨initial, drawn, path⟩

/-- The application enforces deadlines on the canonical tick clock even
after a slot with no published block. -/
theorem typed_clock_eq (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
    (history : History setup timeouts service) :
    ∀ world, history.state = some world → world.app.clock = world.clock := by
  rcases history with ⟨state, trace⟩
  induction trace with
  | start => intro _ impossible; cases impossible
  | @extend before after prior joint legal reached _ =>
      intro world same
      change after = some world at same
      subst after
      cases before with
      | none =>
          obtain ⟨app, drawn, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp drawn
          rfl
      | some before =>
          obtain ⟨next, arrived, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          obtain ⟨closed, _, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp arrived
          obtain ⟨after, advanced, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
          exact advance_clock timeouts _ closed.app after advanced

end VegasExperiments.TickLedgerCompiler
