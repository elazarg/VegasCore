module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.PeriodicServicePending
public import Vegas.Pending.PeriodicServiceOpportunity
public import Interaction.ReactiveProvenance
public import Vegas.Pending.ExecutionFacts

@[expose] public section

/-! # Recalled transmissions at periodic callbacks -/

noncomputable section

namespace Vegas.EventGraphRuntime.PeriodicService

open Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} {roster : Bool ≃ Player}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputLaw : PMF graph.Inputs}

local notation "app" => reactiveApplication (timeouts graph) leaks
local notation "startLaw" => initial graph leaks inputLaw
local notation "schedule" => scheduler graph roster leaks

private def RecallBefore (control : (app).Control) : Prop :=
  ∀ owner, ∀ entry ∈ control.execution.logs owner,
    entry.beforeView.application.publicView.clock * width + ownerSlot (roster := roster) owner + 1 +
      (if control.actor.isSome then 1 else 0) ≤ control.execution.environmentRecall.length

private theorem recallBefore_history {state}
    (history : ((app).protocol startLaw horizon schedule).Trace state) :
    state.elim True (RecallBefore (roster := roster)) := by
  induction history with
  | start => trivial
  | @extend source target prior joint legal reached ih =>
    change target ∈ ((app).transition startLaw horizon schedule source joint).support at reached
    cases source with
    | none =>
      obtain ⟨state, _, rfl⟩ := PMF.support_map .. ▸ reached
      intro owner entry member
      cases member
    | some control =>
      rcases control with ⟨remaining, actor, execution⟩
      cases actor with
      | some called =>
        cases (PMF.mem_support_pure_iff ..).mp reached
        intro owner entry member
        rw [(app).respond_environmentRecall]
        rcases (app).respond_entry_origin _ called owner _ entry member with old | ⟨rfl, view⟩
        · have before := ih owner entry old
          change _ + 1 ≤ execution.environmentRecall.length at before
          change _ + 0 ≤ execution.environmentRecall.length
          omega
        · obtain ⟨cycle, _, clock, cursor⟩ := active_callback _ prior owner rfl
          rw [view]
          change execution.application.clock * width + _ + 1 + 0 ≤ _
          change execution.application.clock = cycle at clock
          exact clock ▸ cursor.ge
      | none =>
        cases remaining with
        | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
        | succ remaining =>
          obtain ⟨selected, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
          obtain ⟨next, observed, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
          intro owner entry member
          rw [(app).environmentStep_recall execution next selected observed] at member
          have before := ih owner entry member
          rw [(app).environmentStep_environmentRecall execution next selected observed,
            List.length_append, List.length_singleton]
          change _ + 0 ≤ execution.environmentRecall.length at before
          split <;> omega

/-- At the owner's callback all of their remembered responses come from earlier
cycles. Each player has just one callback slot in an offered cycle. -/
theorem recalled_clock_lt_at_callback (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (owner : Player) (active : control.actor = some owner)
    (entry : (app).PlayerEntry) (member : entry ∈ control.execution.logs owner) :
    entry.beforeView.application.publicView.clock < control.execution.application.clock := by
  obtain ⟨cycle, _, clock, cursor⟩ := active_callback control trace owner active
  have before := recallBefore_history trace owner entry member
  rw [active, cursor] at before
  rw [clock]
  change _ * 71 + _ + 1 + 1 ≤ cycle * 71 + _ + 1 at before
  omega

/-- When the periodic builder selects an inclusion command, a pending packet
comes from precisely the previous cycle, even if the handler rejects it. -/
theorem processing_clock_of_emission (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (id : MessageId Player) (selected : (.include id) ∈
      (schedule control.execution.environmentRecall
        (control.execution.observeEnvironment (app))).support)
    (who : Player) (entry : (app).PlayerEntry) (recorded : entry ∈ control.execution.logs who)
    (message : Message Player (app).Payload) (emitted : entry.emitted = some message)
    (pending : message ∈ control.execution.network.pending) :
    control.execution.application.clock = entry.beforeView.application.publicView.clock + 1 := by
  let cursor := control.execution.environmentRecall.length
  have block : cursor % width < packetBudget := by
    by_contra outside
    have eq := (PMF.mem_support_pure_iff ..).mp selected
    change (.include id : (app).Command) = command graph roster leaks cursor _ at eq
    simp only [command, ite_eq_right outside, calendarCommand] at eq
    split_ifs at eq
  have before := recallBefore_history trace who entry recorded
  have age := pending_before_block_end control trace who entry recorded message emitted pending
  have slot : packetBudget ≤ ownerSlot (roster := roster) who := by
    unfold ownerSlot
    split <;> decide
  rw [clock_history control trace]
  change cursor / 71 = _ + 1
  change cursor % 71 < 64 at block
  change 64 ≤ _ at slot
  change _ * 71 + ownerSlot (roster := roster) who + 1 + _ ≤ cursor at before
  change cursor < (_ + 1) * 71 + 64 at age
  omega

/-- An owner's recalled decision can be identified by its clock alone, even
when the player has sent indistinguishable packets several times. -/
theorem recalled_clocks_nodup (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control)) (owner : Player) :
    ((control.execution.logs owner).map
      (fun e => e.beforeView.application.publicView.clock)).Nodup := by
  let stamp := fun e : (app).PlayerEntry => e.beforeView.application.publicView.clock
  have all {state} (path : ((app).protocol startLaw horizon schedule).Trace state) :
      state.elim True fun c => ((c.execution.logs owner).map stamp).Nodup := by
    induction path with
    | start => trivial
    | @extend source target prior joint legal reached ih =>
      change target ∈ ((app).transition startLaw horizon schedule source joint).support at reached
      cases source with
      | none =>
        obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
        exact List.nodup_nil
      | some c =>
        rcases c with ⟨remaining, actor, execution⟩
        change ((execution.logs owner).map stamp).Nodup at ih
        cases actor with
        | some called =>
          cases (PMF.mem_support_pure_iff ..).mp reached
          change (((execution.respond (app) called _).logs owner).map stamp).Nodup
          by_cases same : owner = called
          · subst called
            obtain ⟨emitted, entries, _⟩ := respond_recall_self (timeouts graph) leaks execution
              owner ((joint owner).getD ⟨none⟩)
            rw [entries, List.map_append, List.nodup_append_comm]
            apply List.nodup_cons.mpr
            refine ⟨?_, ih⟩
            rintro inside
            obtain ⟨earlier, member, eq⟩ := List.mem_map.mp inside
            exact (recalled_clock_lt_at_callback _ prior owner rfl earlier member).ne eq
          · rwa [(app).respond_recall_other _ _ _ same]
        | none =>
          cases remaining with
          | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
          | succ remaining =>
            obtain ⟨cmd, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
            obtain ⟨next, observed, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
            change ((next.logs owner).map stamp).Nodup
            rwa [(app).environmentStep_recall _ _ _ observed]
  exact all trace

/-- At the inclusion of a packet for an event still ready at its last useful
callback, its uniquely identified submission must be that callback's response. -/
theorem emission_eq_at_last_callback (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (id : MessageId Player) (chosen : (.include id) ∈
      (schedule control.execution.environmentRecall
        (control.execution.observeEnvironment (app))).support)
    (who : Player) (last sent : (app).PlayerEntry)
    (recorded : last ∈ control.execution.logs who) (submitted : sent ∈ control.execution.logs who)
    (message : Message Player (app).Payload) (emitted : sent.emitted = some message)
    (pending : message ∈ control.execution.network.pending)
    (deadline : Nat) (lastCycle : last.beforeView.application.publicView.clock =
      lastTimelyCycle deadline) (timely : control.execution.application.clock < deadline) :
    sent = last := by
  have inclusion := processing_clock_of_emission control trace id chosen who sent submitted
    message emitted pending
  obtain ⟨origin, ⟨legal⟩, active, viewed⟩ :=
    (app).recorded_response_prefix startLaw horizon schedule control trace who sent submitted
  obtain ⟨cycle, odd, clock, _⟩ := active_callback origin legal who active
  have sentClock : sent.beforeView.application.publicView.clock = cycle := viewed ▸ clock
  have earlier := recallBefore_history trace who last recorded
  have here := clock_history control trace
  have order : last.beforeView.application.publicView.clock ≤
      control.execution.application.clock := by
    change _ * 71 + _ + 1 + _ ≤ control.execution.environmentRecall.length at earlier
    change control.execution.application.clock = control.execution.environmentRecall.length / 71
      at here
    omega
  apply List.inj_on_of_nodup_map (recalled_clocks_nodup control trace who) submitted recorded
  rw [sentClock, lastCycle]
  rw [sentClock] at inclusion
  rw [lastCycle] at order
  have bound := ((callback_timely_iff deadline cycle odd).mp (inclusion ▸ timely)).1
  have parity := lastTimelyCycle_odd deadline
  omega

/-- A periodic callback begins with no pending message from its owner, even when
previous calls were malformed or repeatedly targeted the same event. -/
theorem pending_sender_ne_at_callback (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (owner : Player) (active : control.actor = some owner)
    (message : Message Player (app).Payload)
    (member : message ∈ control.execution.network.pending) :
    message.sender ≠ owner := by
  intro same
  obtain ⟨entry, logged, _, _, emitted, _⟩ :=
    ((app).history_provenance startLaw horizon schedule trace).pending message member
  rw [same] at logged
  obtain ⟨cycle, _, clock, cursor⟩ := active_callback control trace owner active
  have processed : cycle * width + packetBudget ≤ control.execution.environmentRecall.length := by
    rw [cursor]
    unfold ownerSlot
    split <;> omega
  have late := pending_entry_clock_ge control trace cycle processed owner entry logged
    message emitted member
  have early := recalled_clock_lt_at_callback control trace owner active entry logged
  omega

end Vegas.EventGraphRuntime.PeriodicService
