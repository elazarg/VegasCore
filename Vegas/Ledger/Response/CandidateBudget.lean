module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Recall.Provenance
public import Interaction.Invariant.Run
public import Vegas.Ledger.Response.Decision

@[expose] public section

/-! # Finite candidate supply from actual response counts

Only an owner's submission can occupy its prepared candidate. Inclusion
cannot reserve an additional candidate. Counting slots mentioned by the
owner's own responses bounds the least fresh serial, including after deviations.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

def Packet.preparedCommitment? : Packet graph → Option Nat
  | .commitment _ (_, .prepared serial) => some serial
  | _ => none

def responseCandidateSlot (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (response : (reactiveApplication deadlines leaks).Action) : Option Nat :=
  match response.transmission with
  | some material => material.prepared.packet.preparedCommitment?
  | _ => none

def submittedCandidateSlots (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (past : List (reactiveApplication deadlines leaks).PlayerEntry) : List Nat :=
  (past.map ReactiveApplication.PlayerEntry.action).filterMap ((responseCandidateSlot deadlines)
    leaks)

def CandidateRecall (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) : Prop :=
  ∀ who serial, serial ∉ submittedCandidateSlots deadlines leaks (execution.logs who) →
    execution.application.candidates.lookup (who, .prepared serial) = .fresh

theorem submission_candidate_other (state : State graph) (sender observer : Player)
    (serial : Nat) (material : PreparedPacket graph)
    (different : observer ≠ sender ∨ material.packet.preparedCommitment? ≠ some serial) :
    (submitStep (material.register state sender) sender material.packet).candidates.lookup
      (observer, .prepared serial) = state.candidates.lookup (observer, .prepared serial) := by
  rcases material with ⟨packet, opening⟩
  cases packet with
  | commitment event candidate =>
      rcases candidate with ⟨owner, slot⟩
      by_cases owned : owner = sender
      · subst owner
        have apart : (observer, Slot.prepared serial) ≠ (sender, slot) := by
          intro same
          cases slot with
          | initial input => cases congrArg Prod.snd same
          | prepared used =>
              have owners := congrArg Prod.fst same
              have slots := Slot.prepared.inj (congrArg Prod.snd same)
              rcases different with different | different
              · exact different owners
              · exact different (congrArg some slots.symm)
        cases slot with
        | initial input =>
            simp only [PreparedPacket.register, submitStep, ↓reduceIte]
            exact state.candidates.lookup_freeze_other _ _ apart
        | prepared used =>
            cases opening with
            | none =>
                simp only [PreparedPacket.register, submitStep, ↓reduceIte]
                exact state.candidates.lookup_freeze_other _ _ apart
            | some raw =>
                simp only [PreparedPacket.register, submitStep, ↓reduceIte]
                rw [CommitmentCandidates.lookup_freeze_other _ _ _ apart,
                  CommitmentCandidates.lookup_prepare_other _ _ _ _ _ apart]
      · cases slot <;> cases opening <;>
          simp [PreparedPacket.register, submitStep, owned]
  | opening | malformed => cases opening <;> rfl

theorem submittedCandidateSlots_respond (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (response : (reactiveApplication deadlines leaks).Action) :
    submittedCandidateSlots deadlines leaks
        ((execution.respond (reactiveApplication deadlines leaks) who response).logs who) =
      submittedCandidateSlots deadlines leaks (execution.logs who) ++
        (responseCandidateSlot deadlines leaks response).toList := by
  rw [submittedCandidateSlots, ReactiveApplication.respond_actions]
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases responseCandidateSlot deadlines leaks response <;> rfl

theorem candidateRecall_respond (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (response : (reactiveApplication deadlines leaks).Action)
    (valid : CandidateRecall deadlines leaks execution) :
    CandidateRecall deadlines leaks
      (execution.respond (reactiveApplication deadlines leaks) who response) := by
  intro observer serial absent
  have old : serial ∉ submittedCandidateSlots deadlines leaks (execution.logs observer) := by
    intro present
    apply absent
    unfold submittedCandidateSlots at present ⊢
    exact List.filterMap_subset _ (List.map_subset _
      ((reactiveApplication deadlines leaks).respond_recall_mono execution who observer response))
      present
  have fresh := valid observer serial old
  rcases response with ⟨transmission⟩
  cases transmission with
  | none => exact fresh
  | some material =>
      apply Eq.trans (submission_candidate_other execution.application who observer serial
        material.prepared ?_) fresh
      by_cases same : observer = who
      · subst observer
        right
        rw [(submittedCandidateSlots_respond deadlines)] at absent
        intro selected
        apply absent
        apply List.mem_append_right
        change serial ∈ material.prepared.packet.preparedCommitment?.toList
        simp [selected]
      · exact Or.inl same

private theorem candidateRecall_handle (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) (next : State graph)
    (message : Message Player (EnvelopeContent graph))
    (valid : CandidateRecall deadlines leaks execution)
    (issued : execution.Issued (reactiveApplication deadlines leaks) message)
    (accepted : handle deadlines execution.application ⟨message.id, message.payload.packet⟩ = some
      next)
    (who : Player) (serial : Nat)
    (absent : serial ∉ submittedCandidateSlots deadlines leaks (execution.logs who)) :
    next.candidates.lookup (who, .prepared serial) = .fresh := by
  rcases message with ⟨id, packet, evidence, credential⟩
  cases packet with
  | commitment event candidate =>
      obtain ⟨candidates, _, owner⟩ :=
        handle_commitment_tables deadlines _ _ id event candidate accepted
      have different : (who, Slot.prepared serial) ≠ candidate := by
        intro same
        subst candidate
        change who = id.1 at owner
        subst who
        apply absent
        refine ReactiveApplication.Issued.mem_response_keys (reactiveApplication deadlines leaks)
          (responseCandidateSlot deadlines leaks)
          (fun content : EnvelopeContent graph => content.packet.preparedCommitment?) ?_ issued rfl
        intro response material transmitted state sender known
        change responseCandidateSlot deadlines leaks response =
          material.prepared.packet.preparedCommitment?
        simp only [responseCandidateSlot, transmitted]
      rw [candidates, CommitmentCandidates.lookup_freeze_other _ _ _ different]
      exact valid who serial absent
  | opening event candidate raw =>
      rw [(handle_resolution_tables deadlines _ _ _ (by intros; simp) accepted).2]
      exact valid who serial absent
  | malformed raw => simp [handle] at accepted

theorem candidateRecall_environment (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (valid : CandidateRecall deadlines leaks execution)
    (provenance : execution.Provenance (reactiveApplication deadlines leaks))
    (reached : next ∈ (execution.environmentStep (reactiveApplication deadlines leaks)
      command).support) : CandidateRecall deadlines leaks next := by
  intro who serial absent
  rw [ReactiveApplication.environmentStep_recall _ execution next command reached] at absent
  apply (reactiveApplication deadlines leaks).environmentStep_cases execution next command reached
    (predicate := fun _ next => next.application.candidates.lookup (who, .prepared serial) = .fresh)
  · exact valid who serial absent
  · exact fun _ _ _ => valid who serial absent
  · intro id
    unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
    cases found : execution.network.lookup id with
    | none => exact valid who serial absent
    | some message =>
        change (State.candidates (((reactiveApplication deadlines leaks).handle
          execution.application message).getD execution.application)).lookup
            (who, .prepared serial) = _
        cases accepted : (reactiveApplication deadlines leaks).handle execution.application
            message with
        | none => exact valid who serial absent
        | some state =>
            change state.candidates.lookup (who, .prepared serial) = .fresh
            obtain ⟨onLedger, handled, drained⟩ := reactiveHandle_packet accepted
            rw [← drained, onLedger.drain_tables.2.1]
            exact candidateRecall_handle deadlines leaks execution onLedger message valid
              (provenance.pending message (List.mem_of_find?_eq_some found))
              handled who serial absent
  · intro command state changed
    rw [(reactiveApplication_environment_tables deadlines leaks execution.application state command
      changed).2]
    exact valid who serial absent

theorem candidateRecall_history (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : PMF graph.Inputs) (horizon : Nat)
    (builder : (reactiveApplication deadlines leaks).Builder) :
    ∀ {state} (_trace : ((reactiveApplication deadlines leaks).protocol
      (inputs.map State.initial) horizon builder).Trace state),
      ReactiveApplication.runInvariant (CandidateRecall deadlines leaks) state := by
  have invariant : (reactiveApplication deadlines leaks).RunInvariant builder
      (fun execution => CandidateRecall deadlines leaks execution ∧
        execution.Provenance (reactiveApplication deadlines leaks)) := {
    respond := fun execution who action valid =>
      ⟨candidateRecall_respond deadlines leaks execution who action valid.1,
        (reactiveApplication deadlines leaks).respond_provenance execution who action valid.2⟩
    environment := fun execution next command valid _ reached =>
      ⟨candidateRecall_environment deadlines leaks execution next command valid.1 valid.2 reached,
        (reactiveApplication deadlines leaks).environment_provenance execution next command
          valid.2 reached⟩ }
  intro state trace
  have valid := invariant.history (inputs.map State.initial) horizon (by
    intro state supported
    obtain ⟨input, _, rfl⟩ := PMF.support_map .. ▸ supported
    exact ⟨fun who serial _ => State.initial_candidate input who (.prepared serial),
      MessageNetwork.Satisfies.empty⟩) trace
  cases state with
  | none => trivial
  | some control => exact valid.1

/-- The least fresh serial is bounded by the owner's response count, regardless
of the magnitude of the identifiers it previously chose. -/
theorem reactiveFreshSlot_le_recall (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (valid : CandidateRecall deadlines leaks execution) :
    ∃ serial, serial ≤ (execution.logs who).length ∧
      reactiveFreshSlot
        (execution.observe (reactiveApplication deadlines leaks) who).application = some serial
          := by
  classical
  let used := submittedCandidateSlots deadlines leaks (execution.logs who)
  have count : used.toFinset.card ≤ (execution.logs who).length := by
    exact le_trans (List.toFinset_card_le used)
      ((List.length_filterMap_le _ _).trans (List.length_map _).le)
  have more : used.toFinset.card < (Finset.range ((execution.logs who).length + 1)).card := by
    simpa only [Finset.card_range] using Nat.lt_succ_of_le count
  obtain ⟨unused, available, absent⟩ := Finset.exists_mem_notMem_of_card_lt_card more
  have fresh := valid who unused (by simpa only [List.mem_toFinset] using absent)
  have bound : unused ≤ (execution.logs who).length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp available)
  unfold reactiveFreshSlot
  split
  · rename_i existsFresh
    exact ⟨_, le_trans (Nat.find_min' existsFresh fresh) bound, rfl⟩
  · rename_i impossible
    exact (impossible ⟨unused, fresh⟩).elim

end Vegas.Ledger
