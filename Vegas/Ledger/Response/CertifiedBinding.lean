module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.ExecutionFacts

@[expose] public section

/-! # Binding values certified by actual ledger messages -/

noncomputable section

namespace Vegas.Ledger

open EventGraph Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}

/-- A published authentic certificate determines the typed value of the field
that accepted its handle. The packet carrying the certificate may have been
accepted or rejected. -/
theorem LegalFacts.stored_of_ledger_certificate
    {execution : (reactiveApplication deadlines leaks).Execution}
    (facts : LegalFacts deadlines leaks execution)
    {owner : Player} {type : L.Ty} (binding : FieldRef graph.layout (.binding owner type))
    (handle : Handle graph) (value : L.Val type)
    (associated : execution.application.accepted binding.field = some handle)
    (message : Message Player (EnvelopeContent graph))
    (published : message ∈ execution.network.ledger)
    (certified : message.payload.certificate = some ⟨handle, ⟨type, value⟩⟩) :
    binding.get? execution.application.config.store = some (.success value) := by
  have holds := facts.evidence.ledger message published ⟨handle, ⟨type, value⟩⟩ (by
    change _ ∈ message.payload.certificate.toList
    rw [certified]
    exact List.mem_cons_self)
  exact facts.binding.opening_stored binding handle value associated holds

/-- For a fresh slot with no source for a forwarded certificate, a self-certified
commitment identifies the entire private submission, including its opening. -/
theorem submission_of_fresh_binding_certificate (state : State graph) (owner : Player)
    (event : graph.EventId) (serial : Nat) (value : Raw L) (material : Submission graph)
    (fresh : state.candidates.lookup (owner, .prepared serial) = .fresh)
    (call : material.prepared.packet = .commitment event (owner, .prepared serial))
    (certificate : ((reactiveApplication deadlines leaks).packet
      ((reactiveApplication deadlines leaks).submit state owner material) owner []
        material).certificate = some ⟨(owner, .prepared serial), value⟩) :
    material = ⟨⟨.commitment event (owner, .prepared serial), some value⟩,
      .owned ⟨(owner, .prepared serial), value⟩⟩ := by
  rcases material with ⟨⟨packet, preimage⟩, request⟩
  change packet = _ at call
  subst packet
  cases request with
  | none => cases certificate
  | forward id => cases certificate
  | owned fact =>
    change (if _ ∧ _ then some fact else none) = _ at certificate
    split at certificate
    · rename_i authentic
      obtain rfl := Option.some.inj certificate
      have verified := authentic.2
      change decide (_ = _) = true at verified
      have fixed := of_decide_eq_true verified
      let binding : PreparedPacket graph := ⟨.commitment event (owner, .prepared serial), preimage⟩
      have meaning := binding.candidateAfter_eq owner state (.prepared serial)
      have chosen : binding.candidateAfter owner
          (fun slot => state.candidates.lookup (owner, slot)) (.prepared serial) =
            .openable value :=
        meaning.symm.trans fixed
      dsimp only [binding] at chosen
      cases preimage with
      | none =>
        simp [PreparedPacket.candidateAfter, fresh] at chosen
      | some preimage =>
        simp only [PreparedPacket.candidateAfter, fresh] at chosen
        obtain rfl := CommitmentCandidate.openable.inj chosen
        rfl
    · cases certificate

end Vegas.Ledger
