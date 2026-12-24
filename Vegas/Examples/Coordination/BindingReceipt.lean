module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.DisclosureIncentive
public import Vegas.Examples.OddsEvens.ClientPosterior
public import Interaction.ReactivePendingResult
public import Vegas.Pending.PersistentCountCharge
public import Vegas.Pending.ReactiveSafety

@[expose] public section

/-! # Public inclusion of the certified venue before the receiver can bind -/

noncomputable section
namespace Vegas.Examples.CoordinationService
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability
  OddsEvens OddsEvensService
open OddsEvensLedgerClient (eventId pending_bookkeeping first_handle)

local notation "rt" => OddsEvensService.timeouts
local notation "opera" => ((even, Slot.prepared 0) : Handle compiled)

/-- Public service state and the receiver's outstanding traffic immediately
after inclusion of the first binding. -/
structure BindingReceipt (bit : Bool) (e : app.Execution) : Prop where
  stored : e.application.config.outputs (eventId 0) = some (.success bit)
  activated : e.application.activatedAt (eventId 1) = some 2
  ledger : e.network.ledger = [bindingMessage bit]
  receipted : ((even, 0), true) ∈ e.receipts
  handle : e.application.accepted (.inr (eventId 0)) = some opera
  config : e.application.config = OddsEvensLedgerClient.afterFirstCommitment bit
  clock : e.application.clock = 2
  queue : e.network.pending = app.outputs (e.logs odd)
  early : e.network.pending = [] ∨ ∃ msg, e.network.pending = [msg] ∧
    (∀ later, app.handle later msg = none) ∧ ∀ traffic, countPermits traffic msg = false

/-- For every receiver policy, even one that sends a packet at the callback
immediately after the sender, the first processing slot fixes the disclosed
venue and makes its authentic certificate and successful receipt public. -/
theorem disclosed_binding_receipt (bit : Bool) (p : Player → app.Policy) (e : app.Execution)
    (reached : e ∈ (app.roundsFrom initial scheduler (discloseAtFirst bit p) 143).support) :
    BindingReceipt bit e := by
  let plays := discloseAtFirst bit p
  obtain ⟨sent, first, queued, _, length, clear, config, publicView, locked, oddLog, _⟩ :=
    certified_first_rounds bit
  specialize first plays (by simp [plays, discloseAtFirst])
  change e ∈ (app.roundsFrom initial scheduler plays (136 + 7)).support at reached
  unfold ReactiveApplication.roundsFrom at reached first
  rw [show (initial.bind fun s => app.runRounds scheduler plays (136 + 7)
      (ReactiveApplication.Execution.initial app s)) =
      (initial.bind fun s => app.runRounds scheduler plays 136
        (ReactiveApplication.Execution.initial app s)).bind (app.runRounds scheduler plays 7)
        from by simp only [ReactiveApplication.runRounds_add, PMF.bind_bind]] at reached
  rw [first, PMF.pure_bind] at reached
  obtain ⟨origin, turn, tail⟩ := (PMF.mem_support_bind_iff ..).1 reached
  let active := ({sent with environmentRecall := sent.environmentRecall ++
    [⟨sent.observeEnvironment app, .activate odd⟩]} : app.Execution)
  have selected : scheduler sent.environmentRecall (sent.observeEnvironment app) =
      PMF.pure (.activate odd) := by
    change PMF.pure (PeriodicService.command compiled (Equiv.refl Bool) leaks
      sent.environmentRecall.length _) = _
    rw [length]; rfl
  have activation : sent.environmentStep app (.activate odd) = PMF.pure active := by
    rw [ReactiveApplication.Execution.activation_samples]
    change (PMF.pure (∅ : Finset (MessageId Player))).map _ = _
    rw [PMF.pure_map]
    simp only [ReactiveApplication.Execution.sampledActivation, MessageNetwork.learn_empty]; rfl
  change origin ∈ (app.round scheduler plays sent).support at turn
  rw [ReactiveApplication.round, selected, PMF.pure_bind, ReactiveApplication.dispatch,
    activation, PMF.pure_bind] at turn
  obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 turn
  let origin := active.respond app odd x
  have state := reactive_respond_application rt leaks active odd x
  have publicEq := state.2.trans publicView
  have originLength : origin.environmentRecall.length = 137 := by
    change (active.respond app odd x).environmentRecall.length = _
    rw [app.respond_environmentRecall]
    change (sent.environmentRecall ++ [_]).length = _
    simp [length]
  obtain ⟨current, run, cursor, application, network, priorLogs⟩ := pending_bookkeeping origin
    originLength (state.1.trans config) (congrArg PublicView.activatedAt publicEq)
    (congrArg PublicView.clock publicEq) 5 (by decide)
  change e ∈ (app.runRounds scheduler plays (5 + 1) origin).support at tail
  rw [ReactiveApplication.runRounds_add, run plays, PMF.pure_bind] at tail
  have takeHead := PeriodicService.processing_segment_distribution (graph := compiled)
    (roster := Equiv.refl Bool) (leaks := leaks) plays 2 0 1 current (by decide) cursor
  change app.runRounds scheduler plays 1 current = PMF.pure (app.processPendingHead current)
    at takeHead
  rw [takeHead] at tail
  obtain rfl := (PMF.mem_support_pure_iff ..).1 tail
  have head : ∃ suffix, current.network.pending = bindingMessage bit :: suffix := by
    rw [network]
    rcases x with ⟨_ | m⟩
    · exact ⟨[], queued⟩
    · change ∃ _, active.network.pending ++ [_] = _
      rw [show active.network.pending = [bindingMessage bit] from queued]
      exact ⟨_, rfl⟩
  obtain ⟨suffix, pending⟩ := head
  have fixed := reactive_respond_candidate_fixed rt leaks active odd x opera
    (show active.application.candidates.lookup opera ≠ .fresh from
      by change sent.application.candidates.lookup opera ≠ .fresh; rw [locked]; simp)
  have result : current.application.bindingResult opera BaseTy.bool = .success bit := by
    rw [application]
    change origin.application.bindingResult opera BaseTy.bool = _
    unfold EventGraphRuntime.State.bindingResult
    rw [show origin.application.candidates.lookup opera = .openable ⟨.bool, bit⟩ from
      fixed.trans locked]
    rfl
  obtain ⟨next, accepted, stored, now, ready, handle, postConfig⟩ := first_handle current
    (by rw [application]; exact state.1.trans config)
    (by rw [application]; exact congrArg PublicView.accepted publicEq)
    (by rw [application]; exact congrArg PublicView.activatedAt publicEq)
    (by rw [application]; rfl) bit result (some ⟨opera, ⟨.bool, bit⟩⟩)
  change app.handle current.application (bindingMessage bit) = some next at accepted
  have processed := app.processPendingBatch_result current [] (bindingMessage bit) suffix
    pending (by simp)
  rw [accepted] at processed
  change (app.processPendingHead current).application = next ∧
    ((even, 0), true) ∈ (app.processPendingHead current).receipts at processed
  obtain ⟨after, recorded⟩ := processed
  refine ⟨after ▸ stored, after ▸ ready, ?_, ?_, after ▸ handle,
    after ▸ postConfig, after ▸ now, ?_, ?_⟩
  · rw [app.processPendingHead_ledger, pending, network]
    change (active.respond app odd x).network.ledger ++ [_] = _
    rw [app.respond_ledger]
    change sent.network.ledger ++ [_] = _
    rw [clear]; rfl
  · exact recorded
  · rw [app.processPendingHead_pending, app.processPendingHead_recall, network, priorLogs]
    have beginning : active.logs odd = [] := oddLog
    cases x with | mk packet =>
      cases packet with
      | none =>
        change active.network.pending.tail = app.outputs (Function.update active.logs odd
          (active.logs odd ++ [_]) odd)
        rw [Function.update_self, beginning, show active.network.pending = [_] from queued]
        rfl
      | some m =>
        change (active.network.pending ++ [_]).tail = app.outputs (Function.update active.logs odd
          (active.logs odd ++ [_]) odd)
        rw [Function.update_self, beginning, show active.network.pending = [_] from queued]
        rfl
  · rw [app.processPendingHead_pending, network]
    rcases x with ⟨_ | m⟩
    · left
      change active.network.pending.tail = []
      rw [show active.network.pending = [_] from queued]; rfl
    · right
      refine ⟨sentEnvelope rt leaks active odd m, ?_, ?_⟩
      · change (active.network.pending ++ [_]).tail = _
        rw [show active.network.pending = [_] from queued]; rfl
      · have early : ∀ event, compiled.actor? event = some odd →
            ∃ pred ∈ compiled.order.predecessors event,
              pred ∉ active.application.publicView.observation.completionOrder := by
          have seen : active.application.publicView = _ := publicView
          rw [seen]
          decide
        exact ⟨handle_none_before_owned_events active odd early m,
          count_forbidden_before_owned_events active odd early m⟩

/-- At every legal information history, the public certificate for the accepted
handle determines the immutable binding. This includes histories that have zero
probability under the receiver's assessment. -/
theorem known_certified_venue (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c)) (bit : Bool)
    (published : bindingMessage bit ∈ (c.execution.observe app odd).messages.ledger)
    (handle : (c.execution.observe app odd).application.publicView.accepted
      (.inr (eventId 0)) = some opera) :
    c.execution.application.config.outputs (eventId 0) = some (.success bit) := by
  exact OddsEvensLedgerClient.stored_of_ledger_certificate c trace opera bit handle
    (bindingMessage bit) published rfl

private theorem reached_config (plays : Player → app.Policy) (count : Nat)
    (e : app.Execution) (member : e ∈ (app.roundsFrom initial scheduler plays count).support) :
    ∃ inputs, e.application.config.Reachable inputs := by
  obtain ⟨trace⟩ := app.raw_trace_roundsFrom initial count scheduler plays count le_rfl e member
  have initEq : initial = (setup.initialDistribution.map setup.eventInputs).map
      (State.initial (graph := compiled)) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rw [initEq] at trace
  obtain ⟨inputs, _, inv⟩ := reactive_history_invariant rt leaks _ count scheduler trace
  exact ⟨inputs, inv.reachable⟩

private theorem later_binding (plays : Player → app.Policy) (count : Nat)
    (origin e : app.Execution) (bit : Bool)
    (stored : origin.application.config.outputs (eventId 0) = some (.success bit))
    (reached : e ∈ (app.runRounds scheduler plays count origin).support) :
    e.application.config.outputs (eventId 0) = some (.success bit) :=
  EventGraph.Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps rt leaks scheduler plays count origin e reached)
    (.inr (eventId 0)) (.success bit) stored

/-- Later native traffic and default can leave a failed opening, but every
successful publication by the disclosing sender equals her certified venue. -/
theorem disclosed_publication (bit : Bool) (p : Player → app.Policy) (e : app.Execution)
    (reached : e ∈ (app.roundsFrom initial scheduler (discloseAtFirst bit p) horizon).support)
    (other : Bool) (opened : e.application.config.outputs (eventId 2) = some (.success other)) :
    other = bit := by
  obtain ⟨_, legal⟩ := reached_config (discloseAtFirst bit p) horizon e reached
  have law : app.roundsFrom initial scheduler (discloseAtFirst bit p) horizon =
      (app.roundsFrom initial scheduler (discloseAtFirst bit p) 143).bind
        (app.runRounds scheduler (discloseAtFirst bit p) 2129) := by
    unfold ReactiveApplication.roundsFrom
    change initial.bind (fun s =>
      app.runRounds scheduler (discloseAtFirst bit p) (143 + 2129) _) = _
    simp only [ReactiveApplication.runRounds_add, PMF.bind_bind]
  rw [law] at reached
  obtain ⟨atReceipt, visited, tail⟩ := (PMF.mem_support_bind_iff ..).1 reached
  have first := (disclosed_binding_receipt bit p atReceipt visited).stored
  have kept := later_binding (discloseAtFirst bit p) 2129 atReceipt e bit first tail
  let ref : FieldRef compiled.layout (.binding even .bool) := ⟨.inr (eventId 0), rfl⟩
  let checks : List (GuardCheck compiled.layout .bool) :=
    match (compiled.nodes (eventId 2) : EventCode compiled.layout (.publication .bool)) with
    | .resolve _ _ _ cs => cs
  have fixed := legal.publication_binding (eventId 2) even .bool ref checks rfl rfl other opened
  exact PublicationResult.success.inj (Option.some.inj (fixed.symm.trans kept))

end Vegas.Examples.CoordinationService
