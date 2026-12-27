module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Builder.Timely
public import Vegas.Ledger.Execution.StateInvariant
public import Interaction.Packet.OwnerSelection
public import Interaction.Recall.Invariant
public import Interaction.Packet.Receipts

@[expose] public section

/-! # Packet selection and receipts in initialized runs

An authored packet with a sole event identifier remains pending until publication,
and the reserved inclusion selects that identifier. Initialized raw histories
supply graph reachability, provenance, recall, packet retention and sound receipts
under arbitrary player responses and builders.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

omit [DecidableEq Player] in
private theorem forall₂_exists_right {α β : Type} {R : α → β → Prop} :
    ∀ {left : List α} {right : List β}, List.Forall₂ R left right →
      ∀ item ∈ left, ∃ partner ∈ right, R item partner
  | _, _, .nil, _, member => by cases member
  | _, _, .cons head tail, item, member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, List.mem_cons_self .., head⟩
      · obtain ⟨partner, inside, related⟩ := forall₂_exists_right tail item later
        exact ⟨partner, List.mem_cons_of_mem _ inside, related⟩

omit [DecidableEq Player] in
/-- A published identifier has a receipt. -/
theorem receipt_of_published {app : ReactiveApplication Player} (execution : app.Execution)
    (sound : execution.ReceiptsSound app (fun _ => True)) (id : MessageId Player)
    (published : id ∈ execution.network.ledger.map Message.id) :
    ∃ accepted, (id, accepted) ∈ execution.receipts := by
  obtain ⟨message, member, rfl⟩ := List.mem_map.mp published
  obtain ⟨receipt, inside, same, _⟩ := forall₂_exists_right sound message member
  refine ⟨receipt.2, ?_⟩
  rw [← same]
  exact inside

section Selection

variable {graph : EventGraph Player L} (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

/-- When every packet of its own an owner emits for an event carries the
identifier of its authored packet, that packet, when unpublished, is pending and its
identifier is exactly what `reactiveLatest` selects: every pending envelope by
that author addressed to the event was emitted by the owner, so it carries that
identifier. -/
theorem reactiveLatest_sole
    (execution : (reactiveApplication deadlines leaks).Execution)
    (origins : execution.Provenance (reactiveApplication deadlines leaks))
    (recalled : execution.InputRecall (reactiveApplication deadlines leaks))
    (retained : execution.network.PendingOrPublished)
    (event : graph.EventId) (owner : Player)
    (earlier later : List (reactiveApplication deadlines leaks).PlayerEntry)
    (entry : (reactiveApplication deadlines leaks).PlayerEntry)
    (message : Message Player (EnvelopeContent graph))
    (split : execution.logs owner = earlier ++ entry :: later)
    (emitted : entry.emitted = some message) (authored : message.sender = owner)
    (addressed : message.payload.packet.event? graph = some event)
    (sole : ∀ other ∈ earlier ++ later, ¬ EmitsOtherFor deadlines leaks other event message.id)
    (unpublished : message.id ∉ execution.network.ledger.map Message.id) :
    message ∈ execution.network.pending ∧
      reactiveLatest deadlines leaks event owner
        (execution.observeEnvironment (reactiveApplication deadlines leaks)) =
          .include message.id := by
  have output : message ∈ (reactiveApplication deadlines leaks).outputs (execution.logs owner) :=
    List.mem_filterMap.mpr ⟨entry, by rw [split]; simp, emitted⟩
  have pending := ((reactiveApplication deadlines leaks).pending_iff_recalled execution owner
    message authored unpublished origins recalled retained).mpr output
  refine ⟨pending, ?_⟩
  unfold reactiveLatest
  split
  · rename_i absent
    exact (List.find?_eq_none.mp absent message (List.mem_reverse.mpr pending)
      (decide_eq_true ⟨authored, addressed, unpublished⟩)).elim
  · rename_i selected found
    have good := List.find?_some found
    simp only [decide_eq_true_eq] at good
    obtain ⟨selectedAuthored, selectedAddressed, selectedUnpublished⟩ := good
    have selectedPending := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
    have selectedOutput := ((reactiveApplication deadlines leaks).pending_iff_recalled execution
      owner selected selectedAuthored selectedUnpublished origins recalled retained).mp
        selectedPending
    obtain ⟨other, member, otherEmitted⟩ := List.mem_filterMap.mp selectedOutput
    rw [split] at member
    have sameId : selected.id = message.id := by
      by_cases same : other = entry
      · subst other
        rw [emitted] at otherEmitted
        cases Option.some.inj otherEmitted
        rfl
      · have outside : other ∈ earlier ++ later := by
          simp only [List.mem_append, List.mem_cons] at member ⊢
          tauto
        by_contra different
        exact sole other outside ⟨selected, otherEmitted, selectedAuthored.trans authored.symm,
          selectedAddressed, different⟩
    rw [sameId]

/-- Including the identifier of a pending envelope records a receipt for it. -/
theorem includePending_receipt_of_pending
    (execution : (reactiveApplication deadlines leaks).Execution)
    (message : Message Player (EnvelopeContent graph))
    (pending : message ∈ execution.network.pending) :
    ∃ accepted, (message.id, accepted) ∈
      (execution.includePending (reactiveApplication deadlines leaks) message.id).receipts := by
  unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
  cases found : execution.network.lookup message.id with
  | none =>
      exact (List.find?_eq_none.mp found message pending (decide_eq_true rfl)).elim
  | some selected =>
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩

end Selection

/-! ## Facts at every legal history -/

/-- Builder-independent facts at every legal roster-ledger history: the
ledger invariant, envelope provenance, input recall, retention of known
envelopes, and receipts for published envelopes. -/
theorem roster_trace_facts {graph : EventGraph Player L} (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : PMF graph.Inputs)
    (horizon : Nat) (builder : (reactiveApplication deadlines leaks).Builder)
    {control : (reactiveApplication deadlines leaks).Control}
    (trace : ((reactiveApplication deadlines leaks).protocol (inputs.map State.initial)
      horizon builder).Trace (some control)) :
    (∃ inputs, control.execution.application.Invariant inputs) ∧
      control.execution.Provenance (reactiveApplication deadlines leaks) ∧
      control.execution.InputRecall (reactiveApplication deadlines leaks) ∧
      control.execution.network.PendingOrPublished ∧
      control.execution.ReceiptsSound (reactiveApplication deadlines leaks) (fun _ => True) := by
  have valid := reactive_history_invariant deadlines leaks inputs horizon builder trace
  have receipts : (reactiveApplication deadlines leaks).RunInvariant builder
      (fun execution => execution.ReceiptsSound (reactiveApplication deadlines leaks)
          (fun _ => True)) :=
    { respond := fun execution who action valid =>
        (reactiveApplication deadlines leaks).receiptsSound_respond _ execution who
        action valid
      environment := fun execution next command valid _ reached =>
        (reactiveApplication deadlines leaks).receiptsSound_environmentStep _ execution
        next command valid (fun _ _ _ => trivial) reached }
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨inputs, _supported, invariant⟩ := valid
    exact ⟨inputs, invariant⟩
  · exact (reactiveApplication deadlines leaks).history_provenance
        (inputs.map State.initial) horizon builder trace
  · exact (reactiveApplication deadlines leaks).history_inputRecall
        (inputs.map State.initial) horizon builder trace
  · exact (reactiveApplication deadlines leaks).pendingOrPublished_history builder
        (inputs.map State.initial) horizon trace
  · exact receipts.history (inputs.map State.initial) horizon
      (fun state _ => (reactiveApplication deadlines leaks).receiptsSound_initial _
          state) trace

end Vegas
