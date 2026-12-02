module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactivePendingProcessing
public import Interaction.ReactivePublication
public import Interaction.ReactiveEnvironmentStep

@[expose] public section

/-! # Application results and receipts during FIFO processing -/

noncomputable section

namespace Interaction.ReactiveApplication

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

/-- Processing the head applies exactly its handler result, retaining the previous
application state if the call is rejected. -/
theorem processPendingHead_application (execution : app.Execution)
    (message : Message Principal app.Payload) (rest : List (Message Principal app.Payload))
    (pending : execution.network.pending = message :: rest) :
    (app.processPendingHead execution).application =
      (app.handle execution.application message).getD execution.application := by
  have found : execution.network.lookup message.id = some message := by
    simp [MessageNetwork.lookup, pending]
  simp [processPendingHead, pending, Execution.includePending, MessageNetwork.includePending, found]

/-- Rejected envelopes ahead of a call cannot change its handler result. At the
call's position in the batch both its state update and its receipt are exact. -/
theorem processPendingBatch_result (execution : app.Execution)
    (ahead : List (Message Principal app.Payload)) (message : Message Principal app.Payload)
    (rest : List (Message Principal app.Payload))
    (pending : execution.network.pending = ahead ++ message :: rest)
    (inert : ∀ other ∈ ahead, app.handle execution.application other = none) :
    let result := app.handle execution.application message
    let after := app.processPendingBatch (ahead.length + 1) execution
    after.application = result.getD execution.application ∧
      (message.id, result.isSome) ∈ after.receipts := by
  induction ahead generalizing execution with
  | nil =>
    change execution.network.pending = message :: rest at pending
    refine ⟨app.processPendingHead_application execution message rest pending, ?_⟩
    change _ ∈ (app.processPendingHead execution).receipts
    simp only [processPendingHead, pending, List.head?_cons]
    rw [(app.includePending_head execution message rest pending).2.2]
    exact List.mem_append_right _ List.mem_cons_self
  | cons first ahead ih =>
    let next := app.processPendingHead execution
    have kept : next.application = execution.application := by
      rw [show next.application = _ from app.processPendingHead_application execution first
        (ahead ++ message :: rest) pending, inert first List.mem_cons_self]
      rfl
    have tail : next.network.pending = ahead ++ message :: rest := by
      rw [show next.network.pending = _ from app.processPendingHead_pending execution, pending]
      rfl
    have step := ih next tail (fun other member =>
      kept ▸ inert other (List.mem_cons_of_mem _ member))
    rw [kept] at step
    simpa only [List.length_cons, Nat.add_one, processPendingBatch, next] using step

/-- A service that clears a sender's pending traffic before calling them again
has at most one pending envelope per sender at every legal history. -/
theorem pending_senders_nodup (initial : PMF app.State) (horizon : Nat)
    (scheduler : app.Scheduler)
    (clear : ∀ (c : app.Control), (app.protocol initial horizon scheduler).Trace (some c) →
      ∀ who, c.actor = some who → ∀ m ∈ c.execution.network.pending, m.sender ≠ who)
    {state} (trace : (app.protocol initial horizon scheduler).Trace state) :
    state.elim True (fun c => (c.execution.network.pending.map Message.sender).Nodup) := by
  induction trace with
  | start => trivial
  | @extend source target prior joint legal reached ih =>
    change target ∈ (app.transition initial horizon scheduler source joint).support at reached
    cases source with
    | none =>
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
      exact List.nodup_nil
    | some c =>
      rcases c with ⟨remaining, actor, execution⟩
      change (execution.network.pending.map Message.sender).Nodup at ih
      cases actor with
      | some who =>
        cases (PMF.mem_support_pure_iff ..).mp reached
        generalize (joint who).getD ⟨none⟩ = action
        rcases action with ⟨_ | material⟩
        · exact ih
        · have absent : who ∉ execution.network.pending.map Message.sender := by
            rintro present
            obtain ⟨m, member, same⟩ := List.mem_map.mp present
            exact clear _ prior who rfl m member same
          change ((execution.network.pending ++ [_]).map Message.sender).Nodup
          rw [List.map_append, List.nodup_append_comm]
          exact List.nodup_cons.mpr ⟨absent, ih⟩
      | none =>
        cases remaining with
        | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
        | succ remaining =>
          obtain ⟨command, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
          obtain ⟨next, observed, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
          apply app.environmentStep_cases execution next command observed
            (predicate := fun _ after => (after.network.pending.map Message.sender).Nodup)
            ih (fun _ _ _ => ih) _ (fun _ _ _ => ih)
          intro id
          change ((execution.includePending app id).network.pending.map Message.sender).Nodup
          rw [app.includePending_network]
          unfold MessageNetwork.includePending
          split
          · exact ih
          · suffices (MessagePool.removeFirst id execution.network.pending).Sublist
                execution.network.pending from ih.sublist (this.map Message.sender)
            generalize execution.network.pending = messages
            induction messages with
            | nil => exact .slnil
            | cons m ms ih =>
              unfold MessagePool.removeFirst
              split
              · exact List.Sublist.cons _ (.refl _)
              · exact List.Sublist.cons_cons _ ih

end Interaction.ReactiveApplication
