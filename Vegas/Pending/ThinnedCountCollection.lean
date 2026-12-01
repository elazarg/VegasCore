module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveCountAudit
public import Interaction.ThinnedEvidenceService

@[expose] public section

/-! # Imperfect observation and delivery for signed count evidence -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- The count audit's coverage condition follows from the actual capture and
conditional delivery kernels, including evidence for packets never included. -/
theorem thinnedCountEvidence_coverage (capture delivery : Set.Icc (0 : ℝ) 1) :
    CountEvidenceCoverage
      (EvidenceReportService.thinned (Evidence := CountEvidence graph) capture delivery)
      (fun _ => capture.val) (fun _ => delivery.val) := by
  apply countEvidenceCoverage_of_item_bounds
  intro actual evidence member _
  constructor
  · exact (EvidenceReportService.thinned_observation_mass capture delivery
      actual evidence member).symm.le
  · intro seen _ present
    exact (EvidenceReportService.thinned_delivery_mass capture delivery
      seen evidence present).symm.le

/-- One or more forbidden packets cost exactly the product of the capture and delivery
rates. All items in each batch share the same capture and delivery draws. -/
theorem thinnedCountAudit_charge_of_forbidden (capture delivery : Set.Icc (0 : ℝ) 1)
    (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (traffic : List ((reactiveApplication timeouts) leaks).TrafficRecord)
    (record : ((reactiveApplication timeouts) leaks).TrafficRecord) (member : record ∈ traffic)
    (forbidden : countPermits (traffic.map ReactiveApplication.TrafficRecord.envelope)
      record.envelope = false) :
    ((((countAudit timeouts) leaks (EvidenceReportService.thinned capture delivery).sample
      traffic).map (fun verdict => verdict record.envelope.sender)) true).toReal =
        capture.val * delivery.val := by
  unfold countAudit
  rw [ReactiveApplication.sampledTrafficAudit_collection]
  apply EvidenceReportService.thinned_event_mass
  · exact ⟨_, List.mem_map_of_mem member, rfl, forbidden⟩
  · simp

open Classical in
/-- Whole-batch thinning collects the same charge for any positive number of
own violations. Clean own traffic pays zero even amid violations by others. -/
theorem thinnedCountAudit_charge_eq (capture delivery : Set.Icc (0 : ℝ) 1)
    (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (traffic : List ((reactiveApplication timeouts) leaks).TrafficRecord) (who : Player) :
    ((((countAudit timeouts) leaks (EvidenceReportService.thinned capture delivery).sample
      traffic).map (fun verdict => verdict who)) true).toReal =
        if ∃ record ∈ traffic, record.envelope.sender = who ∧
          countPermits (traffic.map ReactiveApplication.TrafficRecord.envelope) record.envelope =
            false
        then capture.val * delivery.val else 0 := by
  classical
  split
  · rename_i caught
    obtain ⟨record, member, owner, bad⟩ := caught
    rw [← owner]
    exact thinnedCountAudit_charge_of_forbidden capture delivery timeouts leaks traffic
      record member bad
  · rename_i clean
    apply countAudit_charge_zero_of_own_permitted
    intro record member owner
    by_contra forbidden
    exact clean ⟨record, member, owner, Bool.eq_false_of_not_eq_true forbidden⟩

open Classical in
/-- On a legal history, the whole-batch expected charge is determined by
the player's own emitted packets. Foreign traffic cannot affect it. -/
theorem thinnedCountAudit_charge_of_recall (capture delivery : Set.Icc (0 : ℝ) 1)
    (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (initial : PMF (State graph)) (horizon : Nat)
    (scheduler : ((reactiveApplication timeouts) leaks).Scheduler)
    (control : ((reactiveApplication timeouts) leaks).Control)
    (trace : (((reactiveApplication timeouts) leaks).protocol initial horizon scheduler).Trace
      (some control)) (who : Player) :
    let app := (reactiveApplication timeouts) leaks
    let own := app.outputs (control.execution.logs who)
    GameTheory.Enforcement.TerminalAudit.charge app.stateTraffic
      ((countAudit timeouts) leaks (EvidenceReportService.thinned capture delivery).sample)
      (some control) who =
      if ∀ message ∈ own, countPermits own message = true
      then 0 else capture.val * delivery.val := by
  intro app own
  unfold GameTheory.Enforcement.TerminalAudit.charge
  rw [thinnedCountAudit_charge_eq]
  have actual := app.stateTraffic_inputs initial horizon scheduler trace
  change (app.stateTraffic (some control)).map ReactiveApplication.TrafficRecord.envelope =
    control.execution.network.inputs at actual
  rw [actual]
  have clean := app.own_verdict_iff_outputs countPermits countPermits_congr control.execution
    (app.history_inputRecall initial horizon scheduler trace) who
  by_cases good : ∀ message ∈ own, countPermits own message = true
  · rw [ite_eq_left good]
    apply ite_eq_right
    rintro ⟨record, present, owner, bad⟩
    have included : record.envelope ∈ control.execution.network.inputs := by
      rw [← actual]
      exact List.mem_map_of_mem present
    rw [clean.mpr good record.envelope included owner] at bad
    cases bad
  · rw [ite_eq_right good]
    apply ite_eq_left
    by_contra quiet
    apply good
    apply clean.mp
    intro message included owner
    rw [← actual] at included
    obtain ⟨record, present, rfl⟩ := List.mem_map.mp included
    by_cases allowed : countPermits control.execution.network.inputs record.envelope = true
    · exact allowed
    · exact (quiet ⟨record, present, owner, Bool.eq_false_of_not_eq_true allowed⟩).elim

end Vegas.EventGraphRuntime
