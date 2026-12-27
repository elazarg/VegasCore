module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Network.Pool

@[expose] public section

/-! # Predicates on every message retained by a pool

Delivery and inclusion move or copy existing messages. They preserve
any predicate that holds throughout the pending inventory, ledger, inboxes,
and sent histories. Submission additionally requires that predicate for the
new message. Application-specific secrecy or validity conditions instantiate
the predicate without giving the pool access to private application state.
-/

namespace Interaction.MessagePool

universe uPrincipal uPayload

variable {Principal : Type uPrincipal} {Payload : Type uPayload}
variable {safe : Message Principal Payload → Prop}
variable {pool : MessagePool Principal Payload}

theorem mem_of_mem_removeFirst [DecidableEq Principal]
    (id : MessageId Principal) (candidate : Message Principal Payload)
    (messages : List (Message Principal Payload)) :
    candidate ∈ removeFirst id messages → candidate ∈ messages := by
  induction messages with
  | nil => simp [removeFirst]
  | cons head tail ih =>
      simp only [removeFirst]
      split
      · exact fun h => List.mem_cons_of_mem head h
      · simp only [List.mem_cons]
        exact fun h => h.elim Or.inl (fun ht => Or.inr (ih ht))

end Interaction.MessagePool
