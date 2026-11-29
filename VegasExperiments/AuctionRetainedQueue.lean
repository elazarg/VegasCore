module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.RetainedQueueCompiler
public import VegasExperiments.BackendComparison
public import Vegas.Examples.BoundedAuctionService

@[expose] public section

/-! # A private-value auction compiled to the retained queue

This consumer supplies the auction's typed catalogue, bounded utilities
and already-proved truthful source assessment. It uses the generic
retained-queue compiler with one retry per owned event.
-/

noncomputable section

namespace VegasExperiments.AuctionRetainedQueue

open Vegas Vegas.Examples Vegas.SourceProgram Vegas.EventGraphRuntime
  GameTheory.Math.Probability
open BoundedPrivateValueAuction
open CommitRevealAuction (Player)

variable (draw : PMF (Player → Bid))

def source : RetainedQueueBackend.SourceRequirements (setup draw) values utility (fun _ => -6) where
  bounds := bounds
  wellFormed := wellFormed draw
  outputValues := outputValues
  inputValues := inputValues
  capacity := candidateCapacity
  exitBelow := fun _ terminal _ who => (utility_bounds
    ((setup draw).parameterOutcome values terminal) who).1
  lower := fun _ => -6
  upper := fun _ => 6
  payoffBounds := fun terminal who => utility_bounds
    ((setup draw).parameterOutcome values terminal) who

abbrev calendar := RetainedQueueBackend.ownerCalendar (setup draw).dataflowGraph 1
abbrev observation := RetainedQueueBackend.peerGossip (setup draw).dataflowGraph
abbrev builder := RetainedQueueBackend.scheduler (setup draw).dataflowGraph
  (calendar draw) (observation draw)
abbrev steps := RetainedQueueBackend.horizon (setup draw).dataflowGraph (calendar draw)

variable (independentPrior : (setup draw).PrivateInputsIndependentGiven signal)

abbrev specification :=
  RetainedQueueBackend.specification (setup draw) (calendar draw) (observation draw) (source draw)
    (.independent signal independentPrior (fun _ _ _ => rfl))

/-- The truthful prior may vary over all independent private-value priors.
The output contains the selected raw assessment and decoded clients. -/
def compilation (window : LocalCountSettlement.Window (setup draw).informationGraph) :=
  RetainedQueueBackend.compile (setup draw) (calendar draw) (observation draw) (source draw)
    (.independent signal independentPrior (fun _ _ _ => rfl)) window
    (truthfulAssessment draw) (truthfulAssessment_equilibrium draw)

theorem intended_truthful_law :
    (((setup draw).intendedModel.runBehavioral (truthfulAssessment draw).strategy
      (instructionCount program + 1)).map
      (intendedReadoutExclusion (setup draw) values utility (fun _ => -6))) =
        draw.map (fun types => (some (finalConfig types (types .alice) (types .bob)),
          surplus types (types .alice) (types .bob))) := by
  refine Eq.trans ?_ (truthfulAssessment_joint_distribution draw)
  apply map_congr_on_support _
  intro final _
  refine Prod.ext rfl (funext fun who => ?_)
  exact (setup draw).intended_exclusionReadoutUtility (wellFormed draw) values utility
    (fun _ => -6) final who

/-- The decoded physical clients produce the exact truthful typed
configuration and bidder-surplus law under the local audit. -/
theorem truthful_physical_law (window : LocalCountSettlement.Window (setup draw).informationGraph) :
    let result := compilation draw independentPrior window
    ((RetainedQueueBackend.app (setup draw).dataflowGraph (observation draw)).finish
      (Vegas.initialDistribution (setup draw)) (steps draw) (builder draw)
      result.compilation.clients none).bind
        (AuditedTimedCompilation.observation (specification draw independentPrior) window) =
      draw.map (fun types => (some (finalConfig types (types .alice) (types .bob)),
        surplus types (types .alice) (types .bob))) :=
  (AuditedTimedCompilation.NativeCompilation.clients_outcomeDistribution
    (specification draw independentPrior) window
    (compilation draw independentPrior window)).trans (intended_truthful_law draw)

/-- Run the same truthful source assessment on the periodic auction and the
retained queue with one-tick watcher and report propagation. -/
theorem periodic_and_retained_payments :
    let retained := compilation uniformPrior independent
      (LocalCountSettlement.Window.oneTick graph)
    (BoundedAuctionService.app.finish BoundedAuctionService.initialDistribution
      BoundedAuctionService.horizon BoundedAuctionService.scheduler
      BoundedAuctionService.compilation.clients none).bind
        BoundedAuctionService.specification.programPaymentObservation =
      ((RetainedQueueBackend.app (setup uniformPrior).dataflowGraph
        (observation uniformPrior)).finish (Vegas.initialDistribution (setup uniformPrior))
        (steps uniformPrior) (builder uniformPrior) retained.compilation.clients none).bind
          (AuditedTimedCompilation.certainSpec
            (specification uniformPrior independent)).programPaymentObservation :=
  BackendComparison.decoded_payments_eq BoundedAuctionService.compilation _

end VegasExperiments.AuctionRetainedQueue
