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

/-- Only the named reader receives the result of a peek. Admissions and
public updates can have their own interfaces above this transport layer. -/
def step (pool : MessagePool Principal Payload) (event : Event Principal Payload) :
    MessagePool Principal Payload × Option (Principal × MessagePool.View Principal Payload) :=
  match event with
  | .send sender payload => ((pool.submit sender payload).2, none)
  | .peek reader => (pool, some (reader, pool.observe reader))
  | .arrive recipient id => ((pool.deliver recipient id).state, none)

/-- A nomination can publish only an envelope the builder has received. -/
def publish (pool : MessagePool Principal Payload) (builder : Principal)
    (id : MessageId Principal) : MessagePool Principal Payload :=
  if (pool.inbox builder).any (fun packet => packet.id = id) then
    (pool.includePending id).state
  else pool

/-- A block slot offers one inclusion opportunity. A builder can use the
public slot and its local view to nominate an envelope or leave the slot
empty. Several slots can share one block. -/
abbrev BuilderPolicy (Principal Payload : Type) :=
  Nat → MessagePool.View Principal Payload → Option (MessageId Principal)

/-- Take a local selection after delivery events have run. An attempted
inclusion still checks possession and whether the packet is pending. -/
def cutoff (policy : BuilderPolicy Principal Payload) (slot : Nat) (builder : Principal)
    (pool : MessagePool Principal Payload) : MessagePool Principal Payload :=
  match policy slot (pool.observe builder) with
  | none => pool
  | some id => publish pool builder id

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
    publish pool builder id = pool := by
  have absent : (pool.inbox builder).any (fun packet => packet.id = id) = false := by
    simpa only [List.any_eq_false, decide_eq_true_eq] using missing
  simp [publish, absent]

/-- A pending packet that reaches the builder before its inclusion attempt
can be included from that local copy. -/
theorem include_after_arrival (pool : MessagePool Principal Payload) (builder : Principal)
    (id : MessageId Principal) (packet : Message Principal Payload)
    (pending : pool.lookup id = some packet) (name : packet.id = id) :
    (publish (step pool (.arrive builder id)).1 builder id).ledger =
      pool.ledger ++ [packet] := by
  have found : pool.pending.find? (fun message => message.id = id) = some packet := pending
  simp [step, publish, MessagePool.deliver, MessagePool.includePending, MessagePool.lookup,
    found, name]

/-- Physical availability and builder selection are separate premises for
publication. The pending lookup is over the authentic submission record. -/
theorem cutoff_publishes_of_selected (policy : BuilderPolicy Principal Payload) (slot : Nat)
    (builder : Principal) (pool : MessagePool Principal Payload) (id : MessageId Principal)
    (packet : Message Principal Payload) (pending : pool.lookup id = some packet)
    (delivered : ∃ copy ∈ pool.inbox builder, copy.id = id)
    (selected : policy slot (pool.observe builder) = some id) :
    (cutoff policy slot builder pool).ledger = pool.ledger ++ [packet] := by
  have localCopy : (pool.inbox builder).any (fun copy => copy.id = id) = true := by
    simpa only [List.any_eq_true, decide_eq_true_eq] using delivered
  simp [cutoff, selected, publish, localCopy, MessagePool.includePending, pending]

private theorem publish_ledger (pool : MessagePool Principal Payload) (builder : Principal)
    (selected : MessageId Principal) :
    (publish pool builder selected).ledger = pool.ledger ∨
      ∃ packet, packet.id = selected ∧
        (publish pool builder selected).ledger = pool.ledger ++ [packet] := by
  by_cases delivered : (pool.inbox builder).any (fun packet => packet.id = selected) = true
  · cases found : pool.lookup selected with
    | none =>
        left
        simp [publish, delivered, MessagePool.includePending, found, MessagePool.Result.invalid]
    | some packet =>
        refine Or.inr ⟨packet, ?_, ?_⟩
        · simpa only [decide_eq_true_eq] using List.find?_some found
        · simp [publish, delivered, MessagePool.includePending, found]
  · left
    simp [publish, delivered]

private theorem publish_other_id (pool : MessagePool Principal Payload) (builder : Principal)
    {selected id : MessageId Principal} (other : selected ≠ id) :
    id ∈ (publish pool builder selected).ledger.map Message.id ↔
      id ∈ pool.ledger.map Message.id := by
  rcases publish_ledger pool builder selected with same | ⟨packet, identifies, added⟩
  · rw [same]
  · simp [added, identifies, Ne.symm other]

/-- A cutoff cannot publish a new copy of an envelope missing from the
builder's view, for every local selection policy. -/
theorem cutoff_id_mem_of_missing (policy : BuilderPolicy Principal Payload) (slot : Nat)
    (builder : Principal) (pool : MessagePool Principal Payload) (id : MessageId Principal)
    (missing : ∀ packet ∈ pool.inbox builder, packet.id ≠ id) :
    id ∈ ((cutoff policy slot builder pool).ledger.map Message.id) ↔
      id ∈ pool.ledger.map Message.id := by
  unfold cutoff
  split
  · rfl
  · rename_i selected _
    by_cases same : selected = id
    · subst selected
      rw [include_before_arrival _ _ _ missing]
    · exact publish_other_id pool builder same

/-- Local receipt alone cannot publish an envelope the builder does not
select. Its ledger membership is unchanged regardless of network delays. -/
theorem cutoff_id_mem_of_unselected (policy : BuilderPolicy Principal Payload) (slot : Nat)
    (builder : Principal) (pool : MessagePool Principal Payload) (id : MessageId Principal)
    (unselected : policy slot (pool.observe builder) ≠ some id) :
    id ∈ ((cutoff policy slot builder pool).ledger.map Message.id) ↔
      id ∈ pool.ledger.map Message.id := by
  unfold cutoff
  split
  · rfl
  · rename_i selected chosen
    exact publish_other_id pool builder (fun equal => unselected (equal ▸ chosen))

/-- A player may see a genuine packet before cutoff while every local builder
policy is physically unable to add it to the ledger at that cutoff. -/
theorem player_arrival_can_miss_cutoff (slot : Nat) (player builder : Principal)
    (separate : player ≠ builder) (pool : MessagePool Principal Payload)
    (id : MessageId Principal) (packet : Message Principal Payload)
    (pending : pool.lookup id = some packet)
    (missing : ∀ copy ∈ pool.inbox builder, copy.id ≠ id) :
    let arrived := (step pool (.arrive player id)).1
    packet ∈ arrived.inbox player ∧
      ∀ policy, id ∈ ((cutoff policy slot builder arrived).ledger.map Message.id) ↔
        id ∈ pool.ledger.map Message.id := by
  have inbox : ((step pool (.arrive player id)).1).inbox builder = pool.inbox builder := by
    simp [step, MessagePool.deliver, pending, Ne.symm separate]
  refine ⟨by simp [step, MessagePool.deliver, pending], fun policy => ?_⟩
  rw [cutoff_id_mem_of_missing policy slot builder _ id (by simpa only [inbox] using missing)]
  simp [step, MessagePool.deliver, pending]

/-! ## Ordered execution with independently chosen builder policies -/

inductive LedgerEvent (Principal Payload : Type) where
  | transport (event : Event Principal Payload)
  | build (builder : Principal) (slot : Nat)

variable (policies : Principal → BuilderPolicy Principal Payload)

def advance (pool : MessagePool Principal Payload) :
    LedgerEvent Principal Payload → MessagePool Principal Payload
  | .transport event => (step pool event).1
  | .build builder slot => cutoff (policies builder) slot builder pool

/-- The event ordering law belongs to the game interpreting this runner. -/
def run (pool : MessagePool Principal Payload) (events : List (LedgerEvent Principal Payload)) :
    MessagePool Principal Payload := events.foldl (advance policies) pool

/-- Each usable block opportunity either lacks a local copy or selects a
different packet. The two sources of missed inclusion are independent. -/
inductive MissesCutoffs (id : MessageId Principal) :
    MessagePool Principal Payload → List (LedgerEvent Principal Payload) → Prop where
  | nil (pool) : MissesCutoffs id pool []
  | transport (pool event events) (rest : MissesCutoffs id (step pool event).1 events) :
      MissesCutoffs id pool (.transport event :: events)
  | build (pool builder slot events)
      (blocked : (∀ copy ∈ pool.inbox builder, copy.id ≠ id) ∨
        policies builder slot (pool.observe builder) ≠ some id)
      (rest : MissesCutoffs id (cutoff (policies builder) slot builder pool) events) :
      MissesCutoffs id pool (.build builder slot :: events)

private theorem transport_ledger (pool : MessagePool Principal Payload) (event :
    Event Principal Payload) : (step pool event).1.ledger = pool.ledger := by
  cases event with
  | send => rfl
  | peek => rfl
  | arrive => simp only [step, MessagePool.deliver]; split <;> rfl

/-- Once published, a packet remains in this ordered ledger. -/
theorem run_preserves_publication (id : MessageId Principal)
    (pool : MessagePool Principal Payload) (events : List (LedgerEvent Principal Payload))
    (published : id ∈ pool.ledger.map Message.id) :
    id ∈ (run policies pool events).ledger.map Message.id := by
  induction events generalizing pool with
  | nil => exact published
  | cons first rest ih =>
      change id ∈ (run policies (advance policies pool first) rest).ledger.map Message.id
      apply ih
      cases first with
      | transport event => simpa only [advance, transport_ledger] using published
      | build builder slot =>
          simp only [advance, cutoff]
          split
          · exact published
          · rename_i selected _
            rcases publish_ledger pool builder selected with same | ⟨packet, _, added⟩
            · rwa [same]
            · rw [added, List.map_append]
              exact List.mem_append_left _ published

/-- Receipt and selection at any usable cutoff suffice for publication at
the deadline, including with arbitrary delivery orders before or after it. -/
theorem publication_of_covered_cutoff (initial : MessagePool Principal Payload)
    (earlier later : List (LedgerEvent Principal Payload)) (builder : Principal) (slot : Nat)
    (id : MessageId Principal) (packet : Message Principal Payload) (identified : packet.id = id)
    (pending : (run policies initial earlier).lookup id = some packet)
    (received : ∃ copy ∈ (run policies initial earlier).inbox builder, copy.id = id)
    (selection : policies builder slot ((run policies initial earlier).observe builder) = some id) :
    id ∈ (run policies initial (earlier ++ .build builder slot :: later)).ledger.map Message.id := by
  rw [run, List.foldl_append, List.foldl_cons]
  change id ∈ (run policies (cutoff (policies builder) slot builder
    (run policies initial earlier)) later).ledger.map Message.id
  apply run_preserves_publication
  rw [cutoff_publishes_of_selected _ _ _ _ _ _ pending received selection, List.map_append]
  exact List.mem_append_right _ (by simp [identified])

/-- Across the block opportunities before a deadline, each failure of
receipt or selection independently prevents the required publication. -/
theorem MissesCutoffs.no_publication {id : MessageId Principal}
    {pool : MessagePool Principal Payload} {events : List (LedgerEvent Principal Payload)}
    (misses : MissesCutoffs policies id pool events) (unpublished : id ∉ pool.ledger.map Message.id) :
    id ∉ (run policies pool events).ledger.map Message.id := by
  induction misses with
  | nil => exact unpublished
  | transport _ event _ _ ih =>
      exact ih (by simpa only [transport_ledger] using unpublished)
  | build _ builder slot _ blocked _ ih =>
      apply ih
      rcases blocked with missing | unselected
      · exact fun published => unpublished
          ((cutoff_id_mem_of_missing (policies builder) slot builder _ id missing).mp published)
      · exact fun published => unpublished
          ((cutoff_id_mem_of_unselected (policies builder) slot builder _ id unselected).mp published)

end VegasExperiments.OrderedLedgerTransport
