module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Menu.Invariant
public import Interaction.Packet.Publication
public import Vegas.Ledger.Menu.FiniteResponses

@[expose] public section

/-! # Accepted handles stay inside the finite message domain

Every legal response of the bounded instance obeys the packet bounds. Passive
leaks and inclusion retain those bounds; accepted commitments therefore
reference encodable handles, including after arbitrary earlier deviations.
-/

noncomputable section

namespace Vegas.Ledger.MessageBounds

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (bounds : MessageBounds graph)

def AcceptedHandles (state : State graph) : Prop :=
  ∀ field candidate, state.accepted field = some candidate → bounds.AllowsHandle candidate

def ExecutionHandles (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) : Prop :=
  bounds.AcceptedHandles execution.application ∧
    execution.network.Satisfies (fun message => bounds.AllowsPacket message.payload.packet)

theorem acceptedHandles_initial (inputs : graph.Inputs) :
    bounds.AcceptedHandles (State.initial inputs) := by
  intro field candidate accepted
  obtain ⟨input, owner, payload, _, _, rfl⟩ :=
    State.initial_accepted_eq_some inputs field candidate accepted
  trivial

theorem acceptedHandles_handle (deadlines : EventDeadlines graph)
    (state next : State graph) (message : Message Player (Packet graph))
    (valid : bounds.AcceptedHandles state) (packet : bounds.AllowsPacket message.payload)
    (accepted : handle deadlines state message = some next) : bounds.AcceptedHandles next := by
  rcases message with ⟨id, payload⟩
  cases payload with
  | commitment event candidate =>
      have tables := handle_commitment_tables deadlines state next id event candidate accepted
      intro field handle stored
      rw [tables.2.1] at stored
      by_cases current : field = .inr event
      · subst field
        rw [Function.update_self] at stored
        cases Option.some.inj stored
        exact packet
      · rw [Function.update_of_ne current] at stored
        exact valid field handle stored
  | opening event candidate raw =>
      have tables := handle_resolution_tables deadlines state next _ (by intros; simp) accepted
      simpa only [AcceptedHandles, tables.1] using valid
  | malformed raw => simp [handle] at accepted

theorem executionHandles_respond (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (response : (reactiveApplication deadlines leaks).Action)
    (valid : bounds.ExecutionHandles deadlines leaks execution)
    (allowed : ∀ material, response.transmission = some material →
      bounds.AllowsPacket material.prepared.packet) :
    bounds.ExecutionHandles deadlines leaks
      (execution.respond (reactiveApplication deadlines leaks) who response) := by
  rcases response with ⟨transmission⟩
  cases transmission with
  | none => exact valid
  | some material =>
      refine ⟨?_, valid.2.submit who
        (material.emit ((reactiveApplication deadlines leaks).submit execution.application who
          material) who (execution.network.known who)) (allowed material rfl)⟩
      change bounds.AcceptedHandles
        (submitStep (material.prepared.register execution.application who) who
        material.prepared.packet)
      have same := congrArg PublicView.accepted
        (material.prepared.register_facts who execution.application).2
      change (material.prepared.register execution.application who).accepted =
        execution.application.accepted at same
      simpa only [AcceptedHandles, submitStep_accepted, same] using valid.1

theorem executionHandles_environment (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (valid : bounds.ExecutionHandles deadlines leaks execution)
    (reached : next ∈ (execution.environmentStep (reactiveApplication deadlines leaks)
      command).support) : bounds.ExecutionHandles deadlines leaks next := by
  cases command with
  | wait =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact valid
  | activate who =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨selected, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact ⟨valid.1, valid.2.learn who selected⟩
  | «include» id =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      refine ⟨?_, ?_⟩
      · unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
        cases found : execution.network.lookup id with
        | none => exact valid.1
        | some message =>
            change bounds.AcceptedHandles
              (((reactiveApplication deadlines leaks).handle execution.application
                message).getD execution.application)
            cases accepted : (reactiveApplication deadlines leaks).handle execution.application
                message with
            | none => exact valid.1
            | some state =>
                change bounds.AcceptedHandles state
                obtain ⟨onLedger, handled, drained⟩ := reactiveHandle_packet accepted
                rw [← drained]
                simpa only [AcceptedHandles, onLedger.drain_tables.1] using
                  bounds.acceptedHandles_handle deadlines execution.application
                    onLedger ⟨message.id, message.payload.packet⟩ valid.1
                    (valid.2.lookup id message found) handled
      · change (execution.includePending (reactiveApplication deadlines leaks)
        id).network.Satisfies _
        rw [ReactiveApplication.includePending_network]
        exact valid.2.includePending id
  | application command =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨state, changed, rfl⟩ := PMF.support_map .. ▸ supported
      refine ⟨?_, valid.2⟩
      simpa only [AcceptedHandles,
        (reactiveApplication_environment_tables deadlines leaks execution.application state command
          changed).1]
        using valid.1

/-- The same bounds hold before normalization, for every raw response admitted
by the complete finite menu. -/
theorem executionHandles_raw_history [Fintype Player] (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : PMF graph.Inputs) (horizon : Nat)
    (builder : (reactiveApplication deadlines leaks).Builder) :
    ∀ {state} (_trace : ((bounds.rawMenu deadlines leaks).protocol (inputs.map State.initial)
      horizon builder).Trace state),
      ReactiveApplication.runInvariant
        (bounds.ExecutionHandles deadlines leaks) state := by
  have invariant : (bounds.rawMenu deadlines leaks).RunInvariant builder
      (bounds.ExecutionHandles deadlines leaks) := {
    respond := fun execution who response valid legal =>
      bounds.executionHandles_respond deadlines leaks execution who response valid (by
        intro material submitted
        rw [rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem] at legal
        rw [submitted] at legal
        exact ((bounds.submissions_mem _ _).mp legal).1.1)
    environment := fun execution next command valid _ reached =>
      bounds.executionHandles_environment deadlines leaks execution next command valid reached }
  intro state trace
  exact invariant.history (inputs.map State.initial) horizon (by
    intro state supported
    obtain ⟨input, _, rfl⟩ := PMF.support_map .. ▸ supported
    exact ⟨bounds.acceptedHandles_initial input, MessageNetwork.Satisfies.empty⟩) trace

end Vegas.Ledger.MessageBounds
