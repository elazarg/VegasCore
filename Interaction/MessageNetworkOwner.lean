module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.MessageNetwork

@[expose] public section

/-! # Network information for service restricted to one sender's packets -/

namespace Interaction.MessageNetwork
variable {Principal Payload : Type} [DecidableEq Principal]

/-- The network with only the given sender's pending packets, private evidence and
allocation counter. Included envelopes remain public regardless of sender. -/
def ownerNetwork (who : Principal) (network : MessageNetwork Principal Payload) :
    MessageNetwork Principal Payload where
  pending := network.pending.filter (fun m => decide (m.sender = who))
  inputs := network.inputs.filter (fun m => decide (m.sender = who))
  nextSerial := fun p => if p = who then network.nextSerial who else 0
  ledger := network.ledger
  leaked := fun p => if p = who then network.leaked who else []

variable (who : Principal) (network : MessageNetwork Principal Payload)

@[simp] theorem ownerNetwork_observe :
    (ownerNetwork who network).observe who = network.observe who := by
  simp [observe, ownerNetwork]

@[simp] theorem ownerNetwork_known :
    (ownerNetwork who network).known who = network.known who := by
  simp [known, ownerNetwork, List.filter_filter]

@[simp] theorem ownerNetwork_submit (payload : Payload) :
    ownerNetwork who (network.submit who payload).2 = ((ownerNetwork who network).submit who
      payload).2 := by
  simp only [ownerNetwork, Message.sender, submit, List.filter_append, decide_true,
    List.filter_cons_of_pos, List.filter_nil, ↓reduceIte, mk.injEq, true_and]
  funext p
  split <;> simp_all

private theorem find_own (id : MessageId Principal) (author : id.1 = who)
    (messages : List (Message Principal Payload)) :
    (messages.filter (fun m => decide (m.sender = who))).find? (fun m => decide (m.id = id)) =
      messages.find? (fun m => decide (m.id = id)) := by
  induction messages with
  | nil => rfl
  | cons m rest ih =>
    by_cases hit : m.id = id
    · have own : m.sender = who := (congrArg Prod.fst hit).trans author
      simp [own, hit]
    · by_cases own : m.sender = who <;> simp [own, hit, ih]

private theorem remove_own (id : MessageId Principal) (author : id.1 = who)
    (messages : List (Message Principal Payload)) :
    (MessagePool.removeFirst id messages).filter (fun m => decide (m.sender = who)) =
      MessagePool.removeFirst id (messages.filter (fun m => decide (m.sender = who))) := by
  induction messages with
  | nil => rfl
  | cons m rest ih =>
    by_cases hit : m.id = id
    · have own : m.sender = who := (congrArg Prod.fst hit).trans author
      simp [MessagePool.removeFirst, own, hit]
    · by_cases own : m.sender = who <;> simp [MessagePool.removeFirst, own, hit, ih]

theorem ownerNetwork_lookup (id : MessageId Principal) (author : id.1 = who) :
    (ownerNetwork who network).lookup id = network.lookup id :=
  find_own who id author network.pending

theorem ownerNetwork_include (id : MessageId Principal) (author : id.1 = who) :
    (ownerNetwork who network).includePending id =
      ((network.includePending id).1, ownerNetwork who (network.includePending id).2) := by
  unfold includePending
  rw [ownerNetwork_lookup who network id author]
  cases network.lookup id with
  | none => rfl
  | some m => simp only [ownerNetwork, remove_own who id author]

end Interaction.MessageNetwork
