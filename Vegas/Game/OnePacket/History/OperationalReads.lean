module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.FreshSlots

@[expose] public section

/-! # What a player's own packets show

Every response of a player that transmits emits its packet, at every history under arbitrary
responses and scheduler choices (`Vegas.transmissionsEmitted_serviceInvariant`). So the packets
that a player has sent determine the events for which it has submitted
(`Vegas.history_eventRecorded_iff`), the slots it has used (`Vegas.history_slotCommitted_iff`)
and, with its number of completed bindings, its canonical slot
(`Vegas.history_canonicalFreshSlot`). None of these reads a value.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- Every transmitting recall entry emitted the packet of its submission. -/
def TransmissionsEmitted (execution : (application setup timeouts leaks).Execution) : Prop :=
  ∀ who, ∀ entry ∈ execution.logs who, ∀ material, entry.action.transmission = some material →
    ∃ message, entry.emitted = some message ∧ message.payload.call = material.call.packet

/-- Transmissions are emitted at every history, under arbitrary responses and
scheduler choices. -/
theorem transmissionsEmitted_serviceInvariant (scheduler : (application setup timeouts
  leaks).Scheduler) :
    (application setup timeouts leaks).ServiceInvariant scheduler (TransmissionsEmitted (timeouts :=
      timeouts) (leaks := leaks))
    where
  respond execution responder action valid := by
    intro who entry member material transmits
    rw [(respond_recall timeouts) leaks execution responder who action] at member
    split at member
    · rename_i same
      subst same
      rcases List.mem_append.mp member with old | new
      · exact valid who entry old material transmits
      · cases List.mem_singleton.mp new
        change action.transmission = some material at transmits
        refine ⟨_, by rw [transmits]; rfl, rfl⟩
    · exact valid who entry member material transmits
  environment execution next command valid _ moved := by
    intro who entry member
    rw [(application setup timeouts leaks).environmentStep_recall
      execution next command moved] at member
    exact valid who entry member

variable {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
  {control : (application setup timeouts leaks).Control}

omit [DecidableEq Player] in
/-- The public canonical slot depends on the traffic only through its committed
slots. -/
theorem publicFreshSlot_congr {graph : EventGraph Player L}
    {left right : List (Message Player (WitnessedPacket graph))} {who : Player}
    (same : ∀ serial, SlotCommitted left who serial ↔ SlotCommitted right who serial)
    (count : Nat) : publicFreshSlot left who count = publicFreshSlot right who count := by
  have committed : SlotCommitted left who = SlotCommitted right who :=
    funext fun serial => propext (same serial)
  unfold publicFreshSlot
  rw [committed]

/-- Along every history of the supplied runtime, a player's recall has submitted
for an event exactly when one of its emitted envelopes names it. -/
theorem history_eventRecorded_iff
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control))
    (who : Player) (event : setup.informationGraph.EventId) :
    (eventRecorded timeouts) leaks (control.execution.logs who) event = true ↔
      ∃ message ∈ (application setup timeouts leaks).outputs (control.execution.logs who),
        message.payload.call.event? setup.informationGraph = some event := by
  have emitted := (transmissionsEmitted_serviceInvariant (timeouts := timeouts) scheduler).history
    (initialDistribution setup)
    horizon (fun _ _ _ _ member => (List.not_mem_nil member).elim) trace
  have signed := signedCommitments_history timeouts leaks (initialDistribution setup)
    (serviceInitialDistribution_initialized setup) horizon scheduler trace
  constructor
  · intro recorded
    obtain ⟨entry, entryMember, submitted⟩ := List.any_eq_true.mp recorded
    have submittedEq := of_decide_eq_true submitted
    unfold EventGraphRuntime.submittedEvent? at submittedEq
    cases transmits : entry.action.transmission with
    | none =>
        rw [transmits] at submittedEq
        cases submittedEq
    | some material =>
        rw [transmits] at submittedEq
        dsimp only at submittedEq
        obtain ⟨message, emits, call⟩ := emitted who entry entryMember material transmits
        refine ⟨message, List.mem_filterMap.mpr ⟨entry, entryMember, emits⟩, ?_⟩
        rw [call]
        exact submittedEq
  · rintro ⟨message, output, named⟩
    obtain ⟨entry, entryMember, emits⟩ := List.mem_filterMap.mp output
    obtain ⟨_, material, sends, call⟩ := signed.emissions who entry entryMember message emits
    refine List.any_eq_true.mpr ⟨entry, entryMember, decide_eq_true ?_⟩
    unfold EventGraphRuntime.submittedEvent?
    rw [sends]
    change material.call.packet.event? setup.informationGraph = some event
    rw [← call]
    exact named

/-- Along every history of the supplied runtime, a player has committed to a
prepared slot exactly when one of its emitted envelopes commits to it. -/
theorem history_slotCommitted_iff
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control))
    (who : Player) (serial : Nat) :
    SlotCommitted control.execution.network.inputs who serial ↔
      SlotCommitted ((application setup timeouts leaks).outputs (control.execution.logs who)) who
        serial := by
  have recalled := (countRecall_history timeouts) leaks trace
  rw [← recalled.1 who]
  constructor
  · rintro ⟨message, input, sender, committed⟩
    exact ⟨message, List.mem_filter.mpr ⟨input, by simp [sender]⟩, sender, committed⟩
  · rintro ⟨message, output, sender, committed⟩
    exact ⟨message, (List.mem_filter.mp output).1, sender, committed⟩

/-- **The canonical slot is operational.** Along every history of the default
runtime, a player's canonical slot is read from its emitted envelopes and its
number of completed bindings. -/
theorem history_canonicalFreshSlot
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control))
    (who : Player) :
    canonicalFreshSlot who (control.execution.observe (application setup timeouts leaks)
      who).application =
      publicFreshSlot ((application setup timeouts leaks).outputs (control.execution.logs who)) who
        (control.execution.application.publicView.bindingCount who) := by
  change canonicalFreshSlot who (control.execution.application.playerView who) = _
  rw [canonicalFreshSlot_eq_publicFreshSlot (preparedFresh_history (timeouts := timeouts) horizon
    scheduler trace)]
  exact publicFreshSlot_congr (history_slotCommitted_iff (timeouts := timeouts) trace who) _

end Vegas
