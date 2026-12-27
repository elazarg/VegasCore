module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Periodic.PacketSettlement
public import Vegas.Ledger.Execution.DisqualificationEvidence
public import Vegas.Ledger.Execution.FailureEvidence
public import Interaction.Recall.History
public import Vegas.Ledger.Response.OwnerActivation

@[expose] public section

/-! # Surviving an unfinished owned event at its final timely activation -/

noncomputable section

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

/-- Before a due event can expire, the owner actually answered its final
timely activation with that event ready. Silence is also a recorded answer. -/
theorem final_response_before_expiry (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (idle : control.actor = none) (event : graph.EventId) (owner : Player) (entered : Nat)
    (actor : graph.actor? event = some owner)
    (activated : control.execution.application.readySince event = some entered)
    (due : entered + (rt).duration event ≤ control.execution.application.clock) :
    ∃ entry ∈ control.execution.logs owner,
      entry.beforeView.application.publicView.readySince event = some entered ∧
      entry.beforeView.application.publicView.EventReady event ∧
      entry.beforeView.application.publicView.clock =
        lastTimelyCycle (entered + (rt).duration event) := by
  let deadline := entered + (rt).duration event
  have room : 3 ≤ deadline := by change 3 ≤ entered + 6; omega
  have elapsed := lt_of_lt_of_le (lastTimelyCycle_includes deadline room) due
  obtain ⟨offer, recorded, chosen, stamp, ready, clock⟩ := recorded_offer_of_elapsed control trace
    event owner entered (lastTimelyCycle deadline) actor activated
    (activation_lt_lastTimelyCycle entered _ (by change 4 ≤ 6; decide)) (lastTimelyCycle_odd _)
    (by omega)
  obtain ⟨_, _, _, entry, member, _, viewed⟩ := activated_owner_response_prefix rt leaks
    startLaw horizon schedule control trace idle offer recorded owner chosen
  exact ⟨entry, member, viewed ▸ stamp, viewed ▸ ready, viewed ▸ clock⟩

private def AppliedResponse (entry : (app).PlayerEntry) (event : graph.EventId)
    (execution : (app).Execution) : Prop :=
  ∃ message, entry.emitted = some message ∧ message.payload.packet.event? graph = some event ∧
    message.payload.credentialValid = true ∧ AcceptedPacket rt message execution

private theorem appliedResponse_mono (entry : (app).PlayerEntry) (event : graph.EventId)
    {before after : (app).Execution} (old : AppliedResponse entry event before)
    (receipts : before.receipts ⊆ after.receipts)
    (path : Relation.ReflTransGen CompletionStep before.application after.application) :
    AppliedResponse entry event after := by
  obtain ⟨message, emitted, named, credential, applied⟩ := old
  exact ⟨message, emitted, named, credential, applied.mono rt receipts path⟩

private theorem lastResponse_environment (remaining : Nat) (execution : (app).Execution)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some ⟨remaining, none, execution⟩))
    (owner : Player) (event : graph.EventId) (owned : graph.actor? event = some owner)
    (entry : (app).PlayerEntry) (recorded : entry ∈ execution.logs owner)
    (ready : entry.beforeView.application.publicView.EventReady event)
    (entered : Nat)
    (stamp : entry.beforeView.application.publicView.readySince event = some entered)
    (last : entry.beforeView.application.publicView.clock =
      lastTimelyCycle (entered + (rt).duration event))
    (unfinished : event ∉ execution.application.config.cut.completed)
    (command : (app).Command) (next : (app).Execution)
    (chosen : command ∈ (schedule execution.environmentRecall
      (execution.observeEnvironment (app))).support)
    (moved : next ∈ (execution.environmentStep (app) command).support)
    (active : owner ∉ next.application.config.disqualified)
    (done : event ∈ next.application.config.cut.completed) :
    AppliedResponse entry event next := by
  have facts := legalFacts rt leaks inputLaw horizon _ _ trace
  obtain ⟨_, _, _, kept, _⟩ := facts.eventStable owner entry recorded event ready unfinished
  have activation := kept owner owned entered stamp
  cases command with
  | wait =>
    cases (PMF.mem_support_pure_iff ..).mp (by simpa only
      [ReactiveApplication.Execution.environmentStep, PMF.pure_map] using moved)
    exact (unfinished done).elim
  | activate who =>
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
    rename_i branch
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp branch
    exact (unfinished done).elim
  | application op =>
    obtain ⟨_, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
    obtain ⟨updated, changed, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
    change updated ∈ ((environmentStep rt execution.application op).map State.drain).support
      at changed
    obtain ⟨state, ledgerMove, rfl⟩ := (PMF.mem_support_map_iff ..).mp changed
    change owner ∉ state.drain.config.disqualified at active
    rw [State.drain_disqualified] at active
    have ledgerDone := (state.drain_completed_iff_of_active event owner owned active).mp done
    by_cases same : op = .expire event
    · subst op
      exact (active (DisqualificationEvidence.disqualified_of_expiry_completion rt _ _ event owner
        owned
        ledgerMove unfinished ledgerDone)).elim
    · exact (unfinished ((environmentStep_owned_completed_iff rt _ _ op event owner owned
        same ledgerMove).mp ledgerDone)).elim
  | «include» id =>
    simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map,
      PMF.mem_support_pure_iff] at moved
    subst next
    cases found : execution.network.lookup id with
    | none =>
      simp only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
        found] at done
      exact (unfinished done).elim
    | some message =>
      cases result : (app).handle execution.application message with
      | none =>
        simp only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
          found, result, Option.getD_none] at done
        exact (unfinished done).elim
      | some after =>
        simp only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
          found, result, Option.getD_some] at active done
        obtain ⟨credential, onLedger, handled, rfl⟩ :=
          reactiveApplication_handle_eq_some rt leaks _ _ _ result
        have ledgerActive : owner ∉ onLedger.config.disqualified := onLedger.drain_disqualified ▸
            active
        have ledgerDone := (onLedger.drain_completed_iff_of_active event owner owned
            ledgerActive).mp
          done
        obtain ⟨named, addressed, wasReady, action, step⟩ := handle_config_mem_step rt _ _ _ handled
        rw [execution.application.config.step_cut named wasReady action _ step,
          EventOrder.Cut.mem_complete] at ledgerDone
        obtain rfl := ledgerDone.resolve_right unfinished
        have authored := handle_sender_actor rt _ _ _ handled event addressed
        have sender : message.sender = owner := Option.some.inj (authored.symm.trans owned)
        have pending := List.mem_of_find?_eq_some found
        obtain ⟨origin, logged, _, _, emitted, _⟩ := facts.provenance.pending message pending
        rw [sender] at logged
        have within : execution.application.WithinDeadline rt event := by
          cases packet : message.payload.packet with
          | malformed raw => simp [packet, Packet.event?] at addressed
          | commitment named candidate =>
            rw [packet] at handled addressed
            cases Option.some.inj addressed
            exact ((handle_commitment_iff rt ..).mp handled).2.choose_spec.choose
          | opening named candidate raw =>
            rw [packet] at handled addressed
            cases Option.some.inj addressed
            exact ((handle_opening_iff rt ..).mp handled).2.choose_spec.choose
        unfold State.WithinDeadline at within
        rw [activation] at within
        have sameEntry := emission_eq_at_last_activation _ trace id chosen owner entry origin
          recorded logged message emitted pending _ last (by
            change execution.application.clock < _
            omega)
        subst origin
        have sameId : message.id = id := by simpa using List.find?_some found
        refine ⟨message, emitted, addressed, credential, ?_, execution.application, onLedger,
          handled, ?_⟩
        · simp only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
            found, result, Option.isSome_some]
          exact List.mem_append_right _ (List.mem_singleton.mpr (by rw [sameId]))
        · simpa only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
            found, result, Option.getD_some] using onLedger.drain_completionPath

/-- If the owner's event was still ready at the final timely activation and the
owner survives its completion, that activation's own envelope was applied. Its
credential, addressed event and ledger handler update are all identified. -/
theorem last_activation_of_active_completion (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (owner : Player) (event : graph.EventId) (owned : graph.actor? event = some owner)
    (entry : (app).PlayerEntry) (recorded : entry ∈ control.execution.logs owner)
    (ready : entry.beforeView.application.publicView.EventReady event)
    (entered : Nat)
    (stamp : entry.beforeView.application.publicView.readySince event = some entered)
    (last : entry.beforeView.application.publicView.clock =
      lastTimelyCycle (entered + (rt).duration event))
    (active : owner ∉ control.execution.application.config.disqualified)
    (done : event ∈ control.execution.application.config.cut.completed) :
    ∃ message, entry.emitted = some message ∧ message.payload.packet.event? graph = some event ∧
      message.payload.credentialValid = true ∧ AcceptedPacket rt message control.execution := by
  have all {state} (path : ((app).protocol startLaw horizon schedule).Trace state) :
      state.elim True fun c => entry ∈ c.execution.logs owner →
        owner ∉ c.execution.application.config.disqualified →
        event ∈ c.execution.application.config.cut.completed →
        AppliedResponse entry event c.execution := by
    induction path with
    | start => trivial
    | @extend source target prior joint legal reached ih =>
      change target ∈ ((app).transition startLaw horizon schedule source joint).support at reached
      cases source with
      | none =>
        obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
        intro member
        cases member
      | some c =>
        rcases c with ⟨remaining, actor, execution⟩
        cases actor with
        | some who =>
          cases (PMF.mem_support_pure_iff ..).mp reached
          intro member live complete
          let action := (joint who).getD ⟨none⟩
          have config := (reactive_respond_application rt leaks execution who action).1
          rw [config] at live complete
          rcases (app).respond_entry_origin execution who owner action entry member with old |
            ⟨rfl, view⟩
          · exact appliedResponse_mono entry event (ih old live complete)
              (by rw [(app).respond_receipts])
              ((reactiveApplication_completionPath rt leaks).respond execution who action)
          · rw [view] at ready
            exact (((execution.application.publicView_eventReady event).mp ready).1 complete).elim
        | none =>
          cases remaining with
          | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
          | succ remaining =>
            obtain ⟨cmd, chosen, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
            obtain ⟨next, observed, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
            intro member live complete
            rw [(app).environmentStep_recall execution next cmd observed] at member
            by_cases priorDone : event ∈ execution.application.config.cut.completed
            · have steps := completionPath_reactive_environmentStep rt leaks _ _ _ observed
              have liveBefore := fun bad => live (CompletionStep.disqualified_mono_path steps bad)
              exact appliedResponse_mono entry event (ih member liveBefore priorDone)
                ((app).environmentStep_receipts_prefix _ _ _ observed).subset steps
            · exact lastResponse_environment _ _ prior owner event owned entry member ready entered
                stamp last priorDone cmd next chosen observed live complete
  exact all trace recorded active done

end Vegas.Ledger.Periodic
