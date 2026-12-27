module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveSettledVerdict

@[expose] public section

/-! # The settled content of a packet is fixed once its event is ready

The settled verdict checks a commitment's handle against the author's bindings
completed before the event, and an opening's guards against the public store.
Both are fixed from the moment the event is ready: later completions append to
the completion order after the event, and write only fields that the event's
guards do not read, since every field an event reads is an input or the output
of a predecessor (`Vegas.EventGraph.reads_available`).
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem takeWhile_ne_append_of_mem {α : Type} [DecidableEq α] (first second : List α)
    (target : α) (member : target ∈ first) :
    (first ++ second).takeWhile (· ≠ target) = first.takeWhile (· ≠ target) := by
  induction first with
  | nil => cases member
  | cons head rest ih =>
      by_cases same : head = target
      · subst same
        simp
      · have inside : target ∈ rest := by
          rcases List.mem_cons.mp member with equal | inside
          · exact (same equal.symm).elim
          · exact inside
        simp only [List.cons_append, List.takeWhile_cons, ne_eq, same, not_false_eq_true,
          decide_true, ih inside]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem takeWhile_ne_append_cons_of_not_mem {α : Type} [DecidableEq α]
    (first second : List α) (target : α) (absent : target ∉ first) :
    (first ++ target :: second).takeWhile (· ≠ target) = first := by
  induction first with
  | nil => simp
  | cons head rest ih =>
      have different : head ≠ target := fun same => absent (same ▸ List.mem_cons_self)
      have restAbsent : target ∉ rest := fun inside => absent (List.mem_cons_of_mem _ inside)
      simp only [List.cons_append, List.takeWhile_cons, ne_eq, different, not_false_eq_true,
        decide_true, ih restAbsent, ↓reduceIte]

/-- Completions after a completed event leave the bindings counted before it
unchanged. -/
theorem PublicView.bindingCountBefore_append (first second : PublicView graph) (who : Player)
    (event : graph.EventId) (member : event ∈ first.observation.completionOrder)
    (rest : List graph.EventId)
    (extended : second.observation.completionOrder = first.observation.completionOrder ++ rest) :
    second.bindingCountBefore who event = first.bindingCountBefore who event := by
  unfold PublicView.bindingCountBefore
  rw [extended, takeWhile_ne_append_of_mem _ _ _ member]

/-- Completing an unfinished event fixes the bindings counted before it at the
count when it completed. -/
theorem PublicView.bindingCountBefore_complete (first second : PublicView graph) (who : Player)
    (event : graph.EventId) (absent : event ∉ first.observation.completionOrder)
    (rest : List graph.EventId)
    (extended : second.observation.completionOrder =
      first.observation.completionOrder ++ event :: rest) :
    second.bindingCountBefore who event = first.bindingCount who := by
  unfold PublicView.bindingCountBefore
  rw [extended, takeWhile_ne_append_cons_of_not_mem _ _ _ absent,
    PublicView.bindingCount_eq_countP]

/-- Once a packet's event completes, every finite path of the native graph
executor preserves its settled-content verdict, independently of receipt changes. -/
theorem State.settledContent_iff_of_path {before after : State graph}
    (path : Relation.ReflTransGen EventGraph.Config.Step before.config after.config)
    (beforeReceipts afterReceipts : List (MessageId Player × Bool))
    (message : Message Player (WitnessedPacket graph)) (event : graph.EventId)
    (named : message.payload.call.event? graph = some event)
    (completed : event ∈ before.config.cut.completed) :
    (⟨after.publicView, afterReceipts⟩ : SettledRecord graph).SettledContent message ↔
      (⟨before.publicView, beforeReceipts⟩ : SettledRecord graph).SettledContent message := by
  obtain ⟨suffix, histories⟩ := EventGraph.Config.Step.path_history_prefix path
  have extended : after.publicView.observation.completionOrder =
      before.publicView.observation.completionOrder ++ suffix.map EventCompletion.event := by
    change after.config.history.map EventCompletion.event = _
    rw [← histories, List.map_append]
    rfl
  have member : event ∈ before.publicView.observation.completionOrder :=
    (before.config.history_exact event).mpr completed
  rcases message with ⟨id, ⟨call, evidence, token⟩⟩
  cases call with
  | malformed raw => rfl
  | commitment actual candidate =>
      change some actual = some event at named
      cases Option.some.inj named
      change (_ ∧ candidate = (id.1, .prepared
          (after.publicView.bindingCountBefore id.1 event))) ↔
        (_ ∧ candidate = (id.1, .prepared (before.publicView.bindingCountBefore id.1 event)))
      rw [PublicView.bindingCountBefore_append before.publicView after.publicView id.1 event
        member _ extended]
  | opening actual candidate raw => rfl

end Vegas.EventGraphRuntime
