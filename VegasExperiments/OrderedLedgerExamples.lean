module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.OrderedLedgerCompiler
public import VegasExperiments.AuctionRetainedQueue
public import VegasExperiments.OddsEvensRetainedQueue

@[expose] public section

/-! # Typed programs on the same ordered ledger compiler -/

noncomputable section

namespace VegasExperiments.OrderedLedgerExamples

open Vegas Vegas.Examples Vegas.EventGraphRuntime Vegas.SourceProgram
  GameTheory GameTheory.Math.Probability OrderedLedgerRuntime RetainedQueueBackend

/-- Routes may depend on the admission position, even in one ledger tick. -/
def alternatingRoute {Player : Type} : Route Player :=
  fun _ _ sent => some (2 + sent % 2)

namespace Wager

open OddsEvens (setup signal independent observable)
open OddsEvensRetainedQueue (source)

def calendar : Calendar setup.dataflowGraph := GossipLedger.publicCalendar _ 1

theorem prior : SequentialPriorCondition setup (rosterTimeouts setup.dataflowGraph)
    (observation alternatingRoute) source.bounds (horizon calendar)
    (scheduler alternatingRoute calendar) :=
  .independent signal independent observable

def compiled := OrderedLedgerCompiler.compile alternatingRoute calendar source prior
  (LocalCountSettlement.Window.oneTick setup.informationGraph (fun _ => [1, 2]))
  OddsEvens.uniformAssessment OddsEvens.uniformAssessment_equilibrium

end Wager

namespace Auction

open BoundedPrivateValueAuction
open CommitRevealAuction (Player)

variable (draw : PMF (Player → Bid))

def calendar : Calendar (setup draw).dataflowGraph := GossipLedger.publicCalendar _ 0

theorem prior : SequentialPriorCondition (setup draw) (rosterTimeouts (setup draw).dataflowGraph)
    (observation alternatingRoute) bounds (horizon (calendar draw))
    (scheduler alternatingRoute (calendar draw)) :=
  GossipLedger.correlatedPrior (service alternatingRoute (calendar draw)) bounds (by decide)
    (GossipLedger.publicCalendar_once (setup draw).dataflowGraph)

/-- The auction consumes the ordered compiler with its arbitrary joint
valuation prior and one opportunity per client in each ready window. -/
def compiled := OrderedLedgerCompiler.compile alternatingRoute (calendar draw)
  (AuctionRetainedQueue.source draw) (prior draw)
  (LocalCountSettlement.Window.oneTick (setup draw).informationGraph)
  (truthfulAssessment draw) (truthfulAssessment_equilibrium draw)

end Auction

end VegasExperiments.OrderedLedgerExamples
