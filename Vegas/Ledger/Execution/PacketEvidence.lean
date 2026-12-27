module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Packet.Evidence
public import Vegas.Ledger.Execution.Application
public import Vegas.Ledger.Contract.CommitmentBinding

@[expose] public section

/-! # Certificates in envelopes are sound

All raw responses, passive leaks, forwarding, inclusion failures, and later
continuations preserve the truth of every opening certificate. The fact is
about its candidate, independently of event readiness or accepted association.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem openingFactInvariant (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (fact : OpeningCertificate graph) :
    (reactiveApplication deadlines leaks).Invariant fact.Holds where
  submit state who material valid := by
    have fixed : state.candidates.lookup fact.handle ≠ .fresh := by
      rw [valid]
      simp
    have registered : (material.prepared.register state who).candidates.lookup fact.handle =
        state.candidates.lookup fact.handle := by
      rw [material.prepared.register_eq]
      cases material.prepared.registrationCommand who with
      | none => rfl
      | some command => exact privateStep_lookup_of_not_fresh state who command _ fixed
    exact (submitStep_lookup_of_not_fresh _ who material.prepared.packet fact.handle
      (by rwa [registered])).trans (registered.trans valid)
  handle state message next valid accepted := by
    have fixed : state.candidates.lookup fact.handle ≠ .fresh := by
      rw [valid]
      simp
    obtain ⟨onLedger, handled, nextEq⟩ := reactiveHandle_packet accepted
    change next.candidates.lookup fact.handle = .openable fact.raw
    rw [← nextEq, onLedger.drain_tables.2.1]
    exact (handle_lookup_of_not_fresh deadlines state onLedger
      ⟨message.id, message.payload.packet⟩ fact.handle fixed handled).trans valid
  environment state command next valid reached := by
    change next.candidates.lookup fact.handle = .openable fact.raw
    rw [(reactiveApplication_environment_tables deadlines leaks state next command reached).2]
    exact valid

/-- Issuance and forwarding instantiate the generic all-history evidence theorem. -/
def packetEvidence (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) :
    (reactiveApplication deadlines leaks).PacketEvidence where
  Fact := OpeningCertificate graph
  valid state fact := fact.Holds state
  decode packet := packet.certificate.toList
  persists := openingFactInvariant deadlines leaks
  issued state who known material received fact certified := by
    change fact ∈ (material.emit state who known).certificate.toList at certified
    exact material.emit_sound state who known (by
      intro message member fact evidence
      apply received message member fact
      simp [evidence]) fact (by simpa using certified)

end Vegas.Ledger
