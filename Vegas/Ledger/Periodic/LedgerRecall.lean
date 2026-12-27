module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Periodic.ActivationRecall
public import Interaction.ReactivePublication

@[expose] public section

/-! # The sending callback of a published periodic packet -/

noncomputable section
namespace Vegas.EventGraphRuntime.PeriodicService

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {roster : Bool ≃ Player}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputLaw : PMF graph.Inputs}

local notation "rt" => timeouts graph
local notation "app" => reactiveApplication rt leaks
local notation "startLaw" => initial graph leaks inputLaw
local notation "schedule" => scheduler graph roster leaks

private theorem new_ledger (e next : (app).Execution) (cmd : (app).Command)
    (moved : next ∈ (e.environmentStep (app) cmd).support)
    (msg : Message Player (app).Payload) (published : msg ∈ next.network.ledger)
    (fresh : msg ∉ e.network.ledger) :
    ∃ id, cmd = .include id ∧ msg ∈ e.network.pending := by
  apply (app).environmentStep_cases e next cmd moved
    (predicate := fun cmd z => msg ∈ z.network.ledger →
      ∃ id, cmd = .include id ∧ msg ∈ e.network.pending) <;> try exact published
  · intro h; exact (fresh h).elim
  · intro who selected _ h; exact (fresh h).elim
  · intro id h
    change msg ∈ (e.includePending (app) id).network.ledger at h
    rw [(app).includePending_network, MessageNetwork.includePending] at h
    cases found : e.network.lookup id with
    | none => rw [found] at h; exact (fresh h).elim
    | some packet =>
      rw [found] at h
      obtain rfl := List.mem_singleton.mp ((List.mem_append.mp h).resolve_left fresh)
      exact ⟨_, rfl, List.mem_of_find?_eq_some found⟩
  · intro _ _ _ h; exact (fresh h).elim

/-- A public ledger entry was sent at a strictly earlier clock. This strict
inequality includes a receiver's callback after the sender's in the same cycle. -/
theorem ledger_emission_before_clock (c : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some c))
    (msg : Message Player (app).Payload) (published : msg ∈ c.execution.network.ledger) :
    ∃ entry ∈ c.execution.logs msg.sender, entry.emitted = some msg ∧
      entry.beforeView.application.publicView.clock < c.execution.application.clock := by
  have all {s} (history : ((app).protocol startLaw horizon schedule).Trace s) :
      s.elim True fun control => ∀ m ∈ control.execution.network.ledger,
        ∃ entry ∈ control.execution.logs m.sender, entry.emitted = some m ∧
          entry.beforeView.application.publicView.clock < control.execution.application.clock := by
    induction history with
    | start => trivial
    | @extend source target prior joint legal reached ih =>
      change target ∈ ((app).transition startLaw horizon schedule source joint).support at reached
      cases source with
      | none =>
        obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
        intro m member; cases member
      | some before =>
        rcases before with ⟨n, actor, e⟩
        cases actor with
        | some who =>
          cases (PMF.mem_support_pure_iff ..).mp reached
          let x := (joint who).getD ⟨none⟩
          intro m included
          change m ∈ (e.respond (app) who x).network.ledger at included
          rw [(app).respond_ledger] at included
          obtain ⟨entry, log, sent, past⟩ := ih m included
          exact ⟨entry, (app).respond_recall_mono e who m.sender x log, sent,
            (reactive_respond_clock rt leaks e who x).symm ▸ past⟩
        | none =>
          cases n with
          | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
          | succ n =>
            obtain ⟨cmd, selected, worked⟩ := (PMF.mem_support_bind_iff ..).mp reached
            obtain ⟨next, moved, rfl⟩ := (PMF.mem_support_map_iff ..).mp worked
            intro m included
            have logs := (app).environmentStep_recall e next cmd moved
            have clock := reactive_environmentStep_clock rt leaks e next cmd moved
            by_cases old : m ∈ e.network.ledger
            · obtain ⟨entry, log, sent, past⟩ := ih m old
              exact ⟨entry, logs ▸ log, sent, past.trans_le (clock ▸ Nat.le_add_right ..)⟩
            · obtain ⟨id, rfl, pending⟩ := new_ledger e next cmd moved m included old
              obtain ⟨entry, log, _, _, sent, _⟩ :=
                ((app).history_provenance startLaw horizon schedule prior).pending m pending
              have age := processing_clock_of_emission _ prior id selected m.sender entry log m
                sent pending
              refine ⟨entry, logs ▸ log, sent, ?_⟩
              change entry.beforeView.application.publicView.clock < next.application.clock
              change e.application.clock = entry.beforeView.application.publicView.clock + 1 at age
              omega
  exact all trace msg published

end Vegas.EventGraphRuntime.PeriodicService
