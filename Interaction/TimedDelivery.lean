module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveTrafficState
public import Interaction.ReactiveMessageIdentity
public import Interaction.ReactiveMessageReadout

@[expose] public section

/-! # Local delivery from timed emissions

The transport delivers the original signed envelope after a recipient-specific
delay. The delivered archive is a projection of the actual emission trace,
with the named recipient receiving only its delivered envelopes.
-/

namespace Interaction.ReactiveApplication

variable {Principal Recipient : Type} [DecidableEq Principal]
  (app : ReactiveApplication Principal)

/-- Every envelope delivered to this recipient by the supplied clock, in
emission order. Delivery is independent of whether the envelope is pending
or has been included. -/
def deliveredPackets (clock : app.PublicObservation → Nat)
    (delay : Recipient → Message Principal app.Payload → Nat) (recipient : Recipient)
    (now : Nat) (traffic : List app.TrafficRecord) : List (Message Principal app.Payload) :=
  traffic.filterMap fun record =>
    if clock record.observation + delay recipient record.envelope ≤ now then
      some record.envelope else none

omit [DecidableEq Principal] in
theorem mem_deliveredPackets (clock : app.PublicObservation → Nat)
    (delay : Recipient → Message Principal app.Payload → Nat) (recipient : Recipient)
    (now : Nat) (traffic : List app.TrafficRecord) (message : Message Principal app.Payload) :
    message ∈ app.deliveredPackets clock delay recipient now traffic ↔
      ∃ record ∈ traffic, record.envelope = message ∧
        clock record.observation + delay recipient record.envelope ≤ now := by
  simp only [deliveredPackets, List.mem_filterMap]
  constructor
  · rintro ⟨record, member, delivered⟩
    split at delivered
    · exact ⟨record, member, Option.some.inj delivered, by assumption⟩
    · cases delivered
  · rintro ⟨record, member, equal, timely⟩
    exact ⟨record, member, (ite_eq_left timely).trans (congrArg some equal)⟩

/-- The delivered archive at the actual clock of an execution. -/
def Execution.deliveredArchive (execution : app.Execution)
    (clock : app.PublicObservation → Nat)
    (delay : Recipient → Message Principal app.Payload → Nat) (recipient : Recipient) :
    List (Message Principal app.Payload) :=
  app.deliveredPackets clock delay recipient (clock (app.observePublic execution.application))
    (app.executionTraffic execution)

/-- The activation may reveal a packet only if its ID has been delivered and
is still pending. The network's learning operation also checks possession and
authorship. -/
def Execution.deliveredPendingIds (execution : app.Execution)
    (clock : app.PublicObservation → Nat)
    (delay : Recipient → Message Principal app.Payload → Nat) (recipient : Recipient) :
    Finset (MessageId Principal) :=
  ((execution.deliveredArchive app clock delay recipient).map Message.id).toFinset ∩
    (execution.network.pending.map Message.id).toFinset

/-- Use the delivered pending packets as the sample in an ordinary activation. -/
def Execution.timedActivation (execution : app.Execution)
    (clock : app.PublicObservation → Nat)
    (delay : Principal → Message Principal app.Payload → Nat) (who : Principal) : app.Execution :=
  execution.sampledActivation app who (execution.deliveredPendingIds app clock delay who)

/-- A recipient's delivered archive on a legal history contains authentic
transmissions. A watcher can use the archive without the global input list. -/
theorem deliveredArchive_subset_inputs (clock : app.PublicObservation → Nat)
    (delay : Recipient → Message Principal app.Payload → Nat) (recipient : Recipient)
    (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)
    (control : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some control)) :
    control.execution.deliveredArchive app clock delay recipient ⊆
      control.execution.network.inputs := by
  intro message delivered
  obtain ⟨record, member, equal, _⟩ := (app.mem_deliveredPackets clock delay recipient _ _ _).mp
    delivered
  have inputs := app.stateTraffic_inputs initial horizon scheduler trace
  change (app.executionTraffic control.execution).map TrafficRecord.envelope =
    control.execution.network.inputs at inputs
  rw [← inputs]
  exact List.mem_map.mpr ⟨record, member, equal⟩

/-- A timed activation adds only envelopes delivered to the acting player.
Unchanged identifiers carry the same payload as the authentic archive. -/
theorem mem_archive_of_timedActivation (clock : app.PublicObservation → Nat)
    (delay : Principal → Message Principal app.Payload → Nat) (who : Principal)
    (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)
    (control : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some control))
    (message : Message Principal app.Payload)
    (learned : message ∈ (control.execution.timedActivation app clock delay who).network.leaked who)
    (fresh : message ∉ control.execution.network.leaked who) :
    message ∈ control.execution.deliveredArchive app clock delay who := by
  let selected := control.execution.deliveredPendingIds app clock delay who
  change message ∈ (control.execution.network.learn who selected).leaked who at learned
  simp only [MessageNetwork.learn, ↓reduceIte, List.mem_append] at learned
  obtain ⟨id, chosen, found⟩ := List.mem_filterMap.mp (learned.resolve_left fresh)
  have sample : id ∈ selected := by
    have kept := (List.mem_filter.mp chosen).2
    exact (of_decide_eq_true kept).2.1
  obtain ⟨copy, present, same⟩ := List.mem_map.mp
    (List.mem_toFinset.mp (Finset.mem_inter.mp sample).1)
  have auth := app.deliveredArchive_subset_inputs clock delay who initial horizon scheduler
    control trace present
  have unique := app.uniqueIds_history scheduler initial horizon control trace
  have name : message.id = id := by
    simpa using (List.find?_eq_some_iff_append.mp found).1
  have copyEq := (unique.pending message (List.mem_of_find?_eq_some found)).inputs copy auth
    (same.trans name.symm)
  exact copyEq ▸ present

end Interaction.ReactiveApplication
