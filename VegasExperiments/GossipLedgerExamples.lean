module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.GossipLedgerCompiler
public import VegasExperiments.AgeGossip
public import VegasExperiments.GossipLedgerNash
public import VegasExperiments.AuctionRetainedQueue
public import VegasExperiments.OddsEvensRetainedQueue
public import Vegas.Examples.OddsEvensConcurrentGraph

@[expose] public section

/-! # Source programs compiled to the public gossip service -/

noncomputable section

namespace VegasExperiments.GossipLedgerExamples

open Vegas Vegas.Examples Vegas.SourceProgram Vegas.EventGraphRuntime
  GameTheory GameTheory.Math.Probability RetainedQueueBackend

def half : GossipArrival.Rate := ⟨1 / 2, by norm_num⟩

namespace Auction

open BoundedPrivateValueAuction
open CommitRevealAuction (Player)

variable (draw : PMF (Player → Bid))

def service : GossipLedger.Service (setup draw).dataflowGraph where
  observation := AgeGossip.fixedDelay (fun _ _ => 1)
  observationFinite := inferInstance
  calendar := GossipLedger.publicCalendar (setup draw).dataflowGraph 0

def audit : CountAudit (setup draw).informationGraph :=
  CountAudit.thinned _ half half (by norm_num [half]) (by norm_num [half])

theorem prior : SequentialPriorCondition (setup draw) (rosterTimeouts (setup draw).dataflowGraph)
    (GossipLedger.Service.observation (service draw)) bounds (GossipLedger.horizon (service draw))
    (GossipLedger.scheduler (service draw)) :=
  GossipLedger.correlatedPrior (service draw) bounds (by decide)
    (GossipLedger.publicCalendar_once (setup draw).dataflowGraph)

abbrev spec := GossipLedger.specification (service draw) (AuctionRetainedQueue.source draw)
  (audit draw) (prior draw)

def clients := GossipLedger.compile (service draw) (AuctionRetainedQueue.source draw)
  (audit draw) (prior draw) (truthfulAssessment draw) (truthfulAssessment_equilibrium draw)

/-- The truthful typed and cash law holds for every joint valuation prior,
with incomplete player gossip and probabilistic collection. -/
theorem truthful_law :
    ((application (setup draw) (rosterTimeouts (setup draw).dataflowGraph)
        (GossipLedger.Service.observation (service draw))).finish
        (Vegas.initialDistribution (setup draw))
        (GossipLedger.horizon (service draw)) (GossipLedger.scheduler (service draw))
          (clients draw).clients none).bind (spec draw).observation =
      draw.map (fun types => (some (finalConfig types (types .alice) (types .bob)),
        surplus types (types .alice) (types .bob))) :=
  (GossipLedger.compile_clients_outcome (service draw) (AuctionRetainedQueue.source draw)
    (audit draw) (prior draw) (truthfulAssessment draw) (truthfulAssessment_equilibrium draw)).trans
    (AuctionRetainedQueue.intended_truthful_law draw)

/-- The public gossip target and the periodic ledger implement the same
payments at the periodic auction's prior. -/
theorem periodic_payments :
    (BoundedAuctionService.app.finish BoundedAuctionService.initialDistribution
      BoundedAuctionService.horizon BoundedAuctionService.scheduler
      BoundedAuctionService.compilation.clients none).bind
        BoundedAuctionService.specification.programPaymentObservation =
    ((application (setup uniformPrior) (rosterTimeouts (setup uniformPrior).dataflowGraph)
        (GossipLedger.Service.observation (service uniformPrior))).finish
        (Vegas.initialDistribution (setup uniformPrior))
        (GossipLedger.horizon (service uniformPrior))
        (GossipLedger.scheduler (service uniformPrior))
        (clients uniformPrior).clients none).bind (spec uniformPrior).programPaymentObservation :=
  BackendComparison.decoded_payments_eq BoundedAuctionService.compilation (clients uniformPrior)

end Auction

namespace OddsEvens

open Vegas.Examples.OddsEvens (setup signal independent observable)
open OddsEvensRetainedQueue (source)

def service : GossipLedger.Service Vegas.Examples.OddsEvens.setup.dataflowGraph where
  observation := AgeGossip.onServiceOrder (AgeGossip.fixedDelay (fun _ _ => 2))
  observationFinite := inferInstance
  calendar := GossipLedger.publicCalendar Vegas.Examples.OddsEvens.setup.dataflowGraph 1

local notation "timeout" => rosterTimeouts (Setup.dataflowGraph setup)
local notation "gossip" => GossipLedger.Service.observation service
local notation "steps" => GossipLedger.horizon service
local notation "schedule" => GossipLedger.scheduler service

theorem prior : SequentialPriorCondition setup timeout gossip source.bounds steps schedule :=
  .independent signal independent observable

def audit : CountAudit setup.informationGraph :=
  CountAudit.thinned _ half half (by norm_num [half]) (by norm_num [half])

/-- Repeated submission opportunities are supported as well, using the
conditional independence branch of the source prior condition. -/
def clients (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium (fun _ => ())
      Vegas.Examples.OddsEvens.sourceUtility intended) :=
  GossipLedger.compile service source audit prior intended equilibrium

/-- Fair play has a raw sequential assessment with ordered delivery and
repeated opportunities to respond. -/
def fairClients := clients Vegas.Examples.OddsEvens.uniformAssessment
  Vegas.Examples.OddsEvens.uniformAssessment_equilibrium

/-- With the source forfeit bound, the same gossip service preserves the
fair profile against every native policy. -/
theorem fair_forfeit_nash :
    let duration := (timeout).duration
    let deps := setup.informationDependencies
    IsεNash (serviceGame setup deps duration gossip schedule steps)
      (setup.graphForfeitConfigPayoff deps (fun _ => ())
        Vegas.Examples.OddsEvens.sourceUtility 200) 0
      (GossipLedger.forfeitClients service Vegas.Examples.OddsEvens.uniformAssessment.strategy) :=
  (GossipLedger.forfeitClients_preserve service (fun _ => ()) Vegas.Examples.OddsEvens.sourceUtility
    Vegas.Examples.OddsEvens.finiteBindingTypes Vegas.Examples.OddsEvens.wellFormed
    200 OddsEvensConcurrent.utility_spread Vegas.Examples.OddsEvens.uniformAssessment.strategy
    0 OddsEvensConcurrent.uniform_isNash).1

end OddsEvens

end VegasExperiments.GossipLedgerExamples
