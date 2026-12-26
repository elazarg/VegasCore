module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.MessageNetworkIdentity
public import Interaction.ReactiveApplication
public import Interaction.ReactiveEnvironmentStep

@[expose] public section

/-! # Including the latest packet of a player

A builder can serve a player by including its latest waiting packet. Right after the player has
sent something, that is the new packet, and it gets a receipt whatever it says
(`Interaction.ReactiveApplication.includeLatest_submit_receipt`). Each such block reduces the
number of waiting packets of the player by one, as long as there are some
(`Interaction.ReactiveApplication.includeLatest_waiting`).
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

/-- Include the latest waiting packet of a player, if there is one. -/
def includeLatest (who : Principal) (view : app.EnvironmentView) : app.Command :=
  match view.network.pending.reverse.find? (fun message => message.sender == who) with
  | none => .wait
  | some message => .include message.id

/-- Nothing is included for a player that has nothing waiting. -/
theorem includeLatest_of_none {who : Principal} {execution : app.Execution}
    (absent : ∀ message ∈ execution.network.pending, message.sender ≠ who) :
    app.includeLatest who (execution.observeEnvironment app) = .wait := by
  unfold includeLatest
  rw [List.find?_eq_none.mpr fun message member => by
    simpa using absent message (List.mem_reverse.mp member)]

/-- Otherwise the command takes a waiting packet of the player. -/
theorem includeLatest_cases (who : Principal) (view : app.EnvironmentView) :
    app.includeLatest who view = .wait ∨ ∃ message ∈ view.network.pending,
      message.sender = who ∧ app.includeLatest who view = .include message.id := by
  unfold includeLatest
  split
  · exact .inl rfl
  · next message found =>
      exact .inr ⟨message, List.mem_reverse.mp (List.mem_of_find?_eq_some found),
        by simpa using List.find?_some found, rfl⟩

/-- A player whose waiting packets all have one identifier gets that one. -/
theorem includeLatest_of_unique {who : Principal} {execution : app.Execution}
    {message : Message Principal app.Payload} (waiting : message ∈ execution.network.pending)
    (owner : message.sender = who)
    (only : ∀ other ∈ execution.network.pending, other.sender = who → other.id = message.id) :
    app.includeLatest who (execution.observeEnvironment app) = .include message.id := by
  unfold includeLatest
  split
  · next none_ =>
      have missing := List.find?_eq_none.mp none_ _ (List.mem_reverse.mpr waiting)
      exact absurd (beq_iff_eq.mpr owner) missing
  · next other found =>
      rw [only other (List.mem_reverse.mp (List.mem_of_find?_eq_some found))
        (by simpa using List.find?_some found)]

/-- The last packet of the pool is the latest one of its author. -/
theorem includeLatest_of_last {who : Principal} {execution : app.Execution}
    (earlier : List (Message Principal app.Payload)) {message : Message Principal app.Payload}
    (pending : execution.network.pending = earlier ++ [message]) (owner : message.sender = who) :
    app.includeLatest who (execution.observeEnvironment app) = .include message.id := by
  unfold includeLatest
  rw [show (execution.observeEnvironment app).network.pending = _ from pending]
  simp [owner]

/-- Right after a submission the latest packet is the new one. -/
theorem includeLatest_after_submit (execution : app.Execution) (who : Principal)
    (submission : app.Submission) :
    app.includeLatest who
        ((execution.respond app who ⟨some submission⟩).observeEnvironment app) =
      .include (who, execution.network.nextSerial who) :=
  app.includeLatest_of_last execution.network.pending
    (message := ⟨(who, execution.network.nextSerial who),
      app.packet (app.submit execution.application who submission) who
        (execution.network.known who) submission⟩) rfl rfl

/-- Including the latest packet right after a submission gives it a receipt, also if the
application rejects it. -/
theorem includeLatest_submit_receipt (execution next : app.Execution) (who : Principal)
    (submission : app.Submission) (serials : execution.network.SerialsBeforeNext)
    (reached : next ∈ ((execution.respond app who ⟨some submission⟩).environmentStep app
      (app.includeLatest who
        ((execution.respond app who ⟨some submission⟩).observeEnvironment app))).support) :
    ∃ accepted, ((who, execution.network.nextSerial who), accepted) ∈ next.receipts := by
  rw [includeLatest_after_submit app execution who submission] at reached
  simp only [Execution.environmentStep, PMF.pure_map] at reached
  cases (PMF.mem_support_pure_iff _ _).mp reached
  change ∃ accepted, ((who, execution.network.nextSerial who), accepted) ∈
    ((execution.respond app who ⟨some submission⟩).includePending app
      (who, execution.network.nextSerial who)).receipts
  have lookup := serials.lookup_submit who
    (app.packet (app.submit execution.application who submission) who
      (execution.network.known who) submission)
  change (execution.respond app who ⟨some submission⟩).network.lookup
    (who, execution.network.nextSerial who) = some _ at lookup
  unfold Execution.includePending
  simp only [MessageNetwork.includePending, lookup]
  simp only [List.mem_append, List.mem_singleton]
  exact ⟨_, Or.inr rfl⟩

/-! ## Counting the waiting packets -/

/-- How many packets of a player are waiting. -/
def _root_.Interaction.MessageNetwork.waiting {Payload : Type}
    (network : MessageNetwork Principal Payload) (who : Principal) : ℕ :=
  network.pending.countP fun message => message.sender = who

theorem _root_.Interaction.MessageNetwork.waiting_eq_zero {Payload : Type}
    {network : MessageNetwork Principal Payload} {who : Principal} :
    network.waiting who = 0 ↔ ∀ message ∈ network.pending, message.sender ≠ who := by
  simp [MessageNetwork.waiting, List.countP_eq_zero]

theorem includePending_waiting (execution : app.Execution) (id : MessageId Principal)
    (who : Principal) : (execution.includePending app id).network.waiting who =
      execution.network.waiting who -
        if (execution.network.lookup id).isSome ∧ id.1 = who then 1 else 0 := by
  unfold Execution.includePending MessageNetwork.includePending
  cases found : execution.network.lookup id with
  | none => simp
  | some message =>
      have same : message.id = id := by simpa using List.find?_some found
      have count := (MessageNetwork.perm_removeFirst id _ message found).countP_eq
        fun message => decide (message.sender = who)
      rw [List.countP_cons] at count
      change List.countP _ (MessagePool.removeFirst id execution.network.pending) =
        List.countP _ execution.network.pending - _
      rw [count]
      simp [Message.sender, same]

/-- The number of waiting packets of a player only grows when the player responds. -/
theorem environmentStep_waiting (execution next : app.Execution) (command : app.Command)
    (reached : next ∈ (execution.environmentStep app command).support) (who : Principal) :
    next.network.waiting who ≤ execution.network.waiting who := by
  apply app.environmentStep_cases execution next command reached
    (predicate := fun _ next => next.network.waiting who ≤ execution.network.waiting who)
  · exact le_rfl
  · exact fun _ _ _ => le_rfl
  · exact fun id => (app.includePending_waiting execution id who).trans_le (Nat.sub_le _ _)
  · exact fun _ _ _ => le_rfl

theorem respond_waiting (execution : app.Execution) (who other : Principal) (action : app.Action) :
    (execution.respond app who action).network.waiting other ≤
      execution.network.waiting other + if other = who then 1 else 0 := by
  rcases action with ⟨_ | material⟩
  · exact Nat.le_add_right _ _
  · change List.countP _ (execution.network.pending ++ [_]) ≤ _
    rw [List.countP_append, List.countP_singleton]
    refine Nat.add_le_add_left ?_ _
    simp [Message.sender, eq_comm]

/-- **A block for a player takes one of its waiting packets**, if there are any. -/
theorem includeLatest_waiting (execution next : app.Execution) (who : Principal)
    (reached : next ∈ (execution.environmentStep app
      (app.includeLatest who (execution.observeEnvironment app))).support) :
    next.network.waiting who = execution.network.waiting who - 1 := by
  unfold includeLatest at reached
  split at reached
  · next none_ =>
      simp only [Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      have absent : execution.network.waiting who = 0 := MessageNetwork.waiting_eq_zero.mpr
        fun message member => by
          simpa using List.find?_eq_none.mp none_ message (List.mem_reverse.mpr member)
      change execution.network.waiting who = _
      rw [absent]
  · next message found =>
      simp only [Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      have waiting : message ∈ execution.network.pending :=
        List.mem_reverse.mp (List.mem_of_find?_eq_some found)
      have owner : message.sender = who := by simpa using List.find?_some found
      have some_ : (execution.network.lookup message.id).isSome := by
        unfold MessageNetwork.lookup
        exact List.find?_isSome.mpr ⟨message, waiting, by simp⟩
      refine (app.includePending_waiting execution message.id who).trans ?_
      rw [ite_eq_left ⟨some_, owner⟩]

end Interaction.ReactiveApplication
