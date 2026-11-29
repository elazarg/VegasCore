module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.MessagePool

@[expose] public section

/-! # Ledger transport by event order

An execution orders voluntary client requests and service events. Delivery
updates an inbox without calling the recipient. A peek returns the local
view at its position in the execution. The service can include only from
the builder's delivered inbox. The game using these transitions supplies
the ordering law and client opportunities to act.
-/

namespace VegasExperiments.OrderedLedgerTransport

open Interaction

variable {Principal Payload : Type} [DecidableEq Principal]

inductive Event (Principal Payload : Type) where
  | send (sender : Principal) (payload : Payload)
  | peek (reader : Principal)
  | arrive (recipient : Principal) (id : MessageId Principal)
  | include (builder : Principal) (id : MessageId Principal)

/-- Only the named reader receives the result of a peek. Admissions and
public updates can have their own interfaces above this transport layer. -/
def step (pool : MessagePool Principal Payload) (event : Event Principal Payload) :
    MessagePool Principal Payload × Option (Principal × MessagePool.View Principal Payload) :=
  match event with
  | .send sender payload => ((pool.submit sender payload).2, none)
  | .peek reader => (pool, some (reader, pool.observe reader))
  | .arrive recipient id => ((pool.deliver recipient id).state, none)
  | .include builder id =>
    if (pool.inbox builder).any (fun packet => packet.id = id) then
      ((pool.includePending id).state, none)
    else (pool, none)

/-- Moving a genuine arrival across a peek changes the reader's snapshot,
even though the two orders end in the same transport state. -/
theorem peek_after_arrival (pool : MessagePool Principal Payload) (reader : Principal)
    (id : MessageId Principal) (packet : Message Principal Payload)
    (pending : pool.lookup id = some packet) :
    (step (step pool (.arrive reader id)).1 (.peek reader)).2 =
      some (reader, { pool.observe reader with inbox := pool.inbox reader ++ [packet] }) ∧
    (step pool (.peek reader)).2 = some (reader, pool.observe reader) ∧
    (step (step pool (.arrive reader id)).1 (.peek reader)).1 =
      (step (step pool (.peek reader)).1 (.arrive reader id)).1 := by
  simp [step, MessagePool.deliver, pending, MessagePool.observe]

/-- Moving a delivery to somebody else before a peek leaves the result of
that peek unchanged. The reader is given no global event index. -/
theorem peek_after_other_arrival (pool : MessagePool Principal Payload)
    (reader recipient : Principal) (other : reader ≠ recipient) (id : MessageId Principal) :
    (step (step pool (.arrive recipient id)).1 (.peek reader)).2 =
      (step pool (.peek reader)).2 := by
  simp only [step, MessagePool.deliver]
  split <;> simp [MessagePool.Result.invalid, MessagePool.observe, other]

/-- A builder without a local copy cannot include the packet, even while
it is pending at ingress or visible to another principal. -/
theorem include_before_arrival (pool : MessagePool Principal Payload) (builder : Principal)
    (id : MessageId Principal) (missing : ∀ packet ∈ pool.inbox builder, packet.id ≠ id) :
    (step pool (.include builder id)).1 = pool := by
  have absent : (pool.inbox builder).any (fun packet => packet.id = id) = false := by
    simpa only [List.any_eq_false, decide_eq_true_eq] using missing
  simp [step, absent]

/-- A pending packet that reaches the builder before its inclusion attempt
can be included from that local copy. -/
theorem include_after_arrival (pool : MessagePool Principal Payload) (builder : Principal)
    (id : MessageId Principal) (packet : Message Principal Payload)
    (pending : pool.lookup id = some packet) (name : packet.id = id) :
    (step (step pool (.arrive builder id)).1 (.include builder id)).1.ledger =
      pool.ledger ++ [packet] := by
  have found : pool.pending.find? (fun message => message.id = id) = some packet := pending
  simp [step, MessagePool.deliver, MessagePool.includePending, MessagePool.lookup, found, name]

end VegasExperiments.OrderedLedgerTransport
