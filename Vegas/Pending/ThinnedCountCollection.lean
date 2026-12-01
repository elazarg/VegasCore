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

end Vegas.EventGraphRuntime
