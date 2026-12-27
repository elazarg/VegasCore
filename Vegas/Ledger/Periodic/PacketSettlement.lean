module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.FailureEvidence
public import Vegas.Ledger.Execution.AcceptedPacket
public import Interaction.Packet.OwnerSelection
public import Vegas.Ledger.Response.AuthenticatedPacket
public import Vegas.Ledger.Periodic.ActivationRecall
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Ledger.Contract.EventOwnership
public import Interaction.Packet.PendingResult

@[expose] public section

/-! # Settlement after a timely periodic activation under arbitrary subsequent play -/

noncomputable section

namespace Vegas.Ledger

/-! ## Packets from a player who owns no ready event are inert -/

open Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {leaks : MessageNetwork.LeakRule Player
    (EnvelopeContent graph)}

/-- If all ready events belong to one player, packets from any other authenticated
sender are inert. This also covers malformed packets and packets without a credential. -/
theorem reactiveHandle_none_of_foreign_sender (deadlines : EventDeadlines graph)
    (state : State graph) (owner : Player)
    (owned : ∀ event, state.config.cut.Ready event →
      graph.actor? event = some owner)
    (message : Message Player (EnvelopeContent graph)) (foreign : message.sender ≠ owner) :
    (reactiveApplication deadlines leaks).handle state message = none :=
  reactiveHandle_none (leaks := leaks) (handle_foreign_sender_none state
    (fun event ready => Or.inr (owned event ready)) ⟨message.id, message.payload.packet⟩ foreign)

end Vegas.Ledger

namespace Vegas.Ledger.Periodic

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {roster : Bool ≃ Player}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputLaw : PMF graph.Inputs}

local notation "rt" => deadlines graph
local notation "app" => reactiveApplication rt leaks
local notation "startLaw" => initial graph leaks inputLaw
local notation "schedule" => builder graph roster leaks

private def Accounted (event : graph.EventId) (message : Message Player (app).Payload)
    (execution : (app).Execution) : Prop :=
  (AcceptedPacket rt message execution ∧ event ∈ execution.application.config.cut.completed) ∨
    (message ∈ execution.network.pending ∧ event ∉ execution.application.config.cut.completed)

private theorem accounted_environment (remaining : Nat) (execution : (app).Execution)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some ⟨remaining, none, execution⟩))
    (owner : Player) (event : graph.EventId) (solitary : graph.Solitary event)
    (actor : graph.actor? event = some owner)
    (entry : (app).PlayerEntry) (recorded : entry ∈ execution.logs owner)
    (message : Message Player (app).Payload)
    (packet : TimelyPacket (deadlines := rt) (leaks := leaks) owner event
      (fun _ => 1) entry message)
    (before : Accounted event message execution)
    (command : (app).Command) (next : (app).Execution)
    (moved : next ∈ (execution.environmentStep (app) command).support) :
    Accounted event message next := by
  rcases before with ⟨receipt, done⟩ | ⟨pending, unfinished⟩
  · obtain ⟨state, onLedger, handled, path⟩ := receipt.2
    exact Or.inl ⟨⟨((app).environmentStep_receipts_prefix _ _ _ moved).subset receipt.1,
      state, onLedger, handled, path.trans
        (completionPath_reactive_environmentStep rt leaks _ _ _ moved)⟩,
      CompletionStep.completed_mono_path
        (completionPath_reactive_environmentStep rt leaks _ _ _ moved) done⟩
  have facts := legalFacts rt leaks inputLaw horizon _ _ trace
  obtain ⟨_, order, _, kept, _⟩ :=
    facts.eventStable owner entry recorded event packet.ready unfinished
  have now := ready_of_eventReady_extends order packet.ready unfinished
  have within : execution.application.WithinDeadline rt event := by
    obtain ⟨entered, activated, room⟩ := packet.fits.exists
    unfold State.WithinDeadline
    rw [kept owner actor entered activated]
    have age := pending_before_block_end _ trace owner entry recorded message packet.emitted pending
    have clock := clock_history _ trace
    change execution.environmentRecall.length <
      (entry.beforeView.application.publicView.clock + 1) * 71 + 64 at age
    change execution.application.clock = execution.environmentRecall.length / 71 at clock
    change _ + 1 < _ at room
    omega
  apply (app).environmentStep_cases execution next command moved
    (predicate := fun _ e => Accounted event message e)
  · exact Or.inr ⟨pending, unfinished⟩
  · exact fun _ _ _ => Or.inr ⟨pending, unfinished⟩
  · intro id
    change Accounted event message (execution.includePending (app) id)
    cases found : execution.network.lookup id with
    | none =>
      simpa only [Accounted, ReactiveApplication.Execution.includePending,
        MessageNetwork.includePending, found] using Or.inr (a := (_ ∧ _)) ⟨pending, unfinished⟩
    | some picked =>
      have member := List.mem_of_find?_eq_some found
      by_cases hit : picked = message
      · subst picked
        obtain ⟨credential, onLedger, handled⟩ := packet.accepted inputLaw horizon schedule _
          trace recorded solitary.ownerSolitary pending unfinished within
        have processed : (app).handle execution.application message = some onLedger.drain := by
          rw [reactiveApplication_handle_of_credentialValid _ _ _ _ credential, handled,
            Option.map_some]
        have same : message.id = id := by
          simpa using List.find?_some found
        obtain ⟨named, identified, ready, action, step⟩ := handle_config_mem_step rt _ _ _ handled
        obtain rfl := Option.some.inj (identified.symm.trans packet.addressed)
        apply Or.inl
        constructor
        · constructor
          · simp only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
              found, processed, Option.isSome_some]
            exact List.mem_append_right _ (List.mem_singleton.mpr (by rw [same]))
          · exact ⟨_, onLedger, handled, by
              simpa only [ReactiveApplication.Execution.includePending,
                MessageNetwork.includePending,
                found, processed, Option.getD_some] using onLedger.drain_completionPath⟩
        simp only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
          found, processed, Option.getD_some, Option.isSome_some]
        apply CompletionStep.completed_mono_path onLedger.drain_completionPath
        rw [execution.application.config.step_cut named ready action _ step]
        exact Finset.mem_insert_self _ _
      · have distinct := (app).pending_senders_nodup _ _ _
          (fun c path who active => pending_sender_ne_at_activation c path who active) trace
        have other : picked.sender ≠ owner := fun eq => hit
          (List.inj_on_of_nodup_map distinct member pending (eq.trans packet.authored.symm))
        have rejected := reactiveHandle_none_of_foreign_sender (leaks := leaks) rt
          execution.application owner (fun query h => solitary _ h now ▸ actor) picked other
        have still := MessagePool.mem_removeFirst_or_found id _ message pending
        have retained := still.resolve_right fun same =>
          hit (Option.some.inj (found.symm.trans same))
        apply Or.inr
        simpa only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
          found, rejected, Option.getD_none] using And.intro retained unfinished
  · intro operation state reached
    obtain ⟨onLedger, moved, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
    have equal := ledger_waiting_config rt execution.application onLedger operation event solitary
      now owner actor within facts.quiescent moved
    exact Or.inr ⟨pending, equal ▸ unfinished⟩

/-- At every initialized history, a timely acceptable packet is either waiting for
inclusion at its still unfinished event or already accepted at a completed event.
Earlier failed submissions to the same event do not impede a retry. -/
private theorem accounted_history {state} (trace : ((app).protocol startLaw horizon schedule).Trace
    state) (owner : Player) (event : graph.EventId) (solitary : graph.Solitary event)
    (actor : graph.actor? event = some owner) :
    state.elim True fun c => ∀ entry ∈ c.execution.logs owner, ∀ message,
      TimelyPacket (deadlines := rt) (leaks := leaks) owner event (fun _ => 1) entry message →
      Accounted event message c.execution := by
  induction trace with
  | start => trivial
  | @extend source target prior joint legal reached ih =>
    change target ∈ ((app).transition startLaw horizon schedule source joint).support at reached
    cases source with
    | none =>
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
      intro entry member
      cases member
    | some c =>
      rcases c with ⟨remaining, active, execution⟩
      cases active with
      | some who =>
        cases (PMF.mem_support_pure_iff ..).mp reached
        let action := (joint who).getD ⟨none⟩
        intro entry member message packet
        have config := (reactive_respond_application rt leaks execution who action).1
        by_cases old : entry ∈ execution.logs owner
        · rcases ih entry old message packet with ⟨seen, done⟩ | ⟨waiting, unfinished⟩
          · exact Or.inl ⟨seen.mono rt (by rw [(app).respond_receipts])
              ((reactiveApplication_completionPath rt leaks).respond execution who action),
              config ▸ done⟩
          · exact Or.inr ⟨(app).respond_pending_mono execution who action waiting,
              config ▸ unfinished⟩
        · obtain ⟨rfl, view⟩ := ((app).respond_entry_origin execution who owner action entry
            member).resolve_left old
          apply Or.inr
          refine ⟨?_, config ▸ ?_⟩
          · change entry ∈ (execution.respond (app) owner action).logs owner at member
            change message ∈ (execution.respond (app) owner action).network.pending
            generalize action = response at member ⊢
            rcases response with ⟨_ | material⟩ <;>
              simp only [ReactiveApplication.Execution.respond, ↓reduceIte, List.mem_append,
                List.mem_singleton, old, false_or] at member
            · subst entry; cases packet.emitted
            · subst entry
              have same := Option.some.inj packet.emitted
              exact List.mem_append_right _ (List.mem_singleton.mpr same.symm)
          · have ready := packet.ready
            rw [view] at ready
            exact ((execution.application.publicView_eventReady event).mp ready).1
      | none =>
        cases remaining with
        | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
        | succ remaining =>
          obtain ⟨cmd, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
          obtain ⟨next, observed, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
          intro entry recorded message packet
          rw [(app).environmentStep_recall execution next cmd observed] at recorded
          exact accounted_environment _ _ prior owner event solitary actor entry recorded message
            packet (ih entry recorded message packet) cmd next observed

/-- Completion of a timely acceptable packet's event identifies its successful
handler invocation, even if the owner made earlier unsuccessful attempts. -/
theorem accepted_packet_of_completed (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (owner : Player) (event : graph.EventId) (solitary : graph.Solitary event)
    (actor : graph.actor? event = some owner)
    (entry : (app).PlayerEntry) (recorded : entry ∈ control.execution.logs owner)
    (message : Message Player (app).Payload)
    (packet : TimelyPacket (deadlines := rt) (leaks := leaks) owner event
      (fun _ => 1) entry message)
    (complete : event ∈ control.execution.application.config.cut.completed) :
    AcceptedPacket rt message control.execution :=
  ((accounted_history trace owner event solitary actor entry recorded message packet).resolve_right
    fun waiting => waiting.2 complete).1

/-- At the next activation of the same owner, a previous timely acceptable
packet has already settled. In particular a ready event cannot have an earlier
such packet from its owner in the activation's recall. -/
theorem accepted_packet_at_owner_activation (c : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some c))
    (owner : Player) (acting : c.actor = some owner) (event : graph.EventId)
    (solitary : graph.Solitary event) (actor : graph.actor? event = some owner)
    (entry : (app).PlayerEntry) (recorded : entry ∈ c.execution.logs owner)
    (message : Message Player (app).Payload)
    (packet : TimelyPacket (deadlines := rt) (leaks := leaks) owner event (fun _ => 1) entry
      message) :
    AcceptedPacket rt message c.execution ∧ event ∈ c.execution.application.config.cut.completed :=
  (accounted_history trace owner event solitary actor entry recorded message packet).resolve_right
    fun waiting =>
      pending_sender_ne_at_activation c trace owner acting message waiting.1 packet.authored

end Vegas.Ledger.Periodic
