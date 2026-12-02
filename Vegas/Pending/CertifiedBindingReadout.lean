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

/-- A published authentic certificate determines the typed value of the field
that accepted its handle. The packet carrying the certificate may have been
accepted or rejected. -/
theorem LegalFacts.stored_of_ledger_certificate
    {execution : ((reactiveApplication timeouts) leaks).Execution}
    (facts : LegalFacts timeouts leaks execution)
    {owner : Player} {type : L.Ty} (binding : FieldRef graph.layout (.binding owner type))
    (handle : Handle graph) (value : L.Val type)
    (associated : execution.application.accepted binding.field = some handle)
    (message : Message Player (WitnessedPacket graph))
    (published : message ∈ execution.network.ledger)
    (certified : message.payload.evidence = some ⟨handle, ⟨type, value⟩⟩) :
    binding.get? execution.application.config.store = some (.success value) := by
  have holds := facts.evidence.ledger message published ⟨handle, ⟨type, value⟩⟩ (by
    change _ ∈ message.payload.evidence.toList
    rw [certified]
    exact List.mem_cons_self)
  exact facts.binding.opening_stored binding handle value associated holds

end Vegas.EventGraphRuntime
