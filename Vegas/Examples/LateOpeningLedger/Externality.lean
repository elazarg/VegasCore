module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Settlement
public import Interaction.ReactiveRoundTrace
public import Interaction.ReactivePolicyInvariant

@[expose] public section

/-! # A lawful opening packet can be omitted without a traffic charge

When the native lottery can omit the late opening, the omitted branch has a
legal trace. The audit leaves the sender uncharged whenever her only traffic
is the certified opening packet.
-/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

theorem omitted_trace (q : Chance) (canDrop : q.1 < 1)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    Nonempty ((menu.protocol initial horizon (scheduler q)).Trace
      (some ⟨15, none, afterExpiry bit label slot false⟩)) := by
  obtain ⟨initialTrace⟩ := menu.trace_initial initial horizon (scheduler q)
    (initialPhysical bit label) (initialPhysical_supported bit label)
  apply menu.trace_runRounds_of_admissible initial horizon (scheduler q) (latePlayers bit slot)
    (latePlayers_admissible q bit slot) 15 11 (initialExecution bit label) _ initialTrace
  rw [initialized_expiry]
  exact mem_support_mix_right _ _ _ canDrop (by simp)

theorem omitted_inputs (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    (afterExpiry bit label slot false).network.inputs = [openingMessage bit] := by
  fin_cases slot
  · change (beforeBob bit label 0).network.inputs = _
    rw [beforeBob_first_network]
    rfl
  · change [(⟨(alice, 0), app.packet (secondLateDecision bit label 1 false).application alice []
      (disclosureSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩))⟩ :
        Message Player app.Payload)] = _
    rw [secondLate_opening_packet]
    rfl

theorem permitted_opening (bit : Bool) (traffic : List (Message Player app.Payload)) :
    countPermits traffic (openingMessage bit) = true := by
  rw [countPermits_eq_true_iff]
  have noEarlier (packet : Message Player app.Payload) :
      ¬ EarlierOwnPacket traffic (openingMessage bit) packet := fun h => Nat.not_lt_zero _ h.2.2
  refine ⟨rfl, ?_, fun previous earlier => (noEarlier previous earlier).elim⟩
  change certifiedOpening (openingMessage bit).payload = true ∧ _
  exact ⟨(certifiedOpening_iff _).mpr ⟨_, _, _, _, rfl⟩, rfl, rfl, rfl⟩

theorem no_charge_of_single_opening (q : Chance) (bit : Bool) (final : app.Execution)
    (last : (app.protocol initial horizon (scheduler q)).Trace (app.finished final))
    (only : ∀ packet ∈ final.network.inputs, packet.sender = alice → packet = openingMessage bit) :
    TerminalAudit.charge app.stateTraffic
      ((countAudit deadlines) leaks (fun actual => PMF.pure actual))
      (app.finished final) alice = 0 := by
  have inputs := app.stateTraffic_inputs initial horizon (scheduler q)
    last
  change (app.stateTraffic (app.finished final)).map ReactiveApplication.TrafficRecord.envelope =
    final.network.inputs at inputs
  apply app.sampledTrafficAudit_sound _ _ _ _ _ alice
  · intro observed supported
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
    exact List.Subset.refl _
  · intro record present owned
    change countPermits _ record.envelope = true
    have member := List.mem_map_of_mem (f := ReactiveApplication.TrafficRecord.envelope) present
    rw [inputs] at member
    rw [only record.envelope member owned]
    exact permitted_opening bit _

end Vegas.Examples.LateOpeningLedger
