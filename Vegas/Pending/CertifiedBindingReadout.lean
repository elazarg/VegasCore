module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ExecutionFacts

@[expose] public section

/-! # Binding values certified by actual ledger messages -/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

/-- For a fresh slot with no source for forwarded evidence, a self-certified
commitment identifies the entire private submission, including its opening. -/
theorem submission_of_fresh_binding_certificate (state : State graph) (owner : Player)
    (event : graph.EventId) (serial : Nat) (value : Raw L) (material : WitnessedSubmission graph)
    (fresh : state.candidates.lookup (owner, .prepared serial) = .fresh)
    (call : material.call.packet = .commitment event (owner, .prepared serial))
    (certificate : ((reactiveApplication timeouts leaks).packet
      ((reactiveApplication timeouts leaks).submit state owner material) owner [] material).evidence
        = some ⟨(owner, .prepared serial), value⟩) :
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
      let binding : Submission graph := ⟨.commitment event (owner, .prepared serial), preimage⟩
      have meaning := binding.candidateAfter_eq owner state (.prepared serial)
      have chosen : binding.candidateAfter owner
          (fun slot => state.candidates.lookup (owner, slot)) (.prepared serial) =
            .openable value :=
        meaning.symm.trans fixed
      dsimp only [binding] at chosen
      cases preimage with
      | none =>
        simp [Submission.candidateAfter, fresh] at chosen
      | some preimage =>
        simp only [Submission.candidateAfter, fresh] at chosen
        obtain rfl := CommitmentCandidate.openable.inj chosen
        rfl
    · cases certificate

end Vegas.EventGraphRuntime
