module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.MessageNetworkCounters
public import Interaction.ReactiveApplication

@[expose] public section

/-! # Including the latest packet of a player

A builder can serve a player by including its latest waiting packet. Right after the player has
sent something, that is the new packet, and it gets a receipt whatever it says
(`Interaction.ReactiveApplication.includeLatest_submit_receipt`).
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

end Interaction.ReactiveApplication
