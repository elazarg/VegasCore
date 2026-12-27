module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.RecordedCall
public import Vegas.Ledger.Execution.SignedCommitments
public import Interaction.ReactiveRecallInvariant

@[expose] public section

/-! # Recovering the response that wrote a player's recall entry -/

noncomputable section
namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => reactiveApplication timeouts leaks

/-- The parent of a remembered response determines its entire recorded
envelope and the initial segment of the author's recall up to that response. -/
theorem recorded_response_origin (initial : PMF (app).State) (horizon : Nat)
    (scheduler : (app).Scheduler) (c : (app).Control)
    (trace : ((app).protocol initial horizon scheduler).Trace (some c))
    (who : Player) (entry : (app).PlayerEntry) (recorded : entry ∈ c.execution.logs who) :
    ∃ before : (app).Control,
      Nonempty (((app).protocol initial horizon scheduler).Trace (some before)) ∧
      before.actor = some who ∧ entry = respondEntry timeouts leaks before.execution who
        entry.action ∧ before.execution.logs who ++ [entry] <+: c.execution.logs who := by
  have all {state} (history : ((app).protocol initial horizon scheduler).Trace state) :
      state.elim True fun current => ∀ who entry, entry ∈ current.execution.logs who →
        ∃ before : (app).Control,
          Nonempty (((app).protocol initial horizon scheduler).Trace (some before)) ∧
          before.actor = some who ∧ entry = respondEntry timeouts leaks before.execution who
            entry.action ∧ before.execution.logs who ++ [entry] <+: current.execution.logs who := by
    induction history with
    | start => trivial
    | @extend source target prior joint legal reached ih =>
      change target ∈ ((app).transition initial horizon scheduler source joint).support at reached
      cases source with
      | none =>
        obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
        intro _ _ absent; cases absent
      | some current =>
        rcases current with ⟨n, actor, e⟩
        cases actor with
        | some acting =>
          cases (PMF.mem_support_pure_iff ..).mp reached
          let x := (joint acting).getD ⟨none⟩
          intro who entry member
          rcases (app).respond_entry_origin e acting who x entry member with old | ⟨rfl, _⟩
          · obtain ⟨origin, tr, act, eq, previous⟩ := ih who entry old
            exact ⟨origin, tr, act, eq, previous.trans ((app).respond_recall_prefix e acting who x)⟩
          · have log : (e.respond (app) who x).logs who =
                e.logs who ++ [respondEntry timeouts leaks e who x] := by
              rw [respond_recall, ite_eq_left rfl]; rfl
            rw [log] at member
            rcases List.mem_append.mp member with old | last
            · obtain ⟨origin, tr, act, eq, previous⟩ := ih who entry old
              exact ⟨origin, tr, act, eq,
                previous.trans ((app).respond_recall_prefix e who who x)⟩
            · cases List.mem_singleton.mp last
              exact ⟨_, ⟨prior⟩, rfl, rfl, log ▸ List.prefix_refl _⟩
        | none =>
          cases n with
          | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
          | succ n =>
            obtain ⟨cmd, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
            obtain ⟨next, observed, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
            intro who entry member
            have same := (app).environmentStep_recall e next cmd observed
            obtain ⟨origin, tr, act, eq, previous⟩ := ih who entry (same ▸ member)
            exact ⟨origin, tr, act, eq, same ▸ previous⟩
  exact all trace who entry recorded

end Vegas.EventGraphRuntime
