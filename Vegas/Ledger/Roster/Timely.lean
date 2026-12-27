module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Roster.History
public import Vegas.Ledger.Roster.Contract

@[expose] public section

/-! # The roster builder is timely

All initialized raw histories satisfy one calendar invariant, including ledger
automatic completion. Obsolete blocks retain responses without advancing time.
The resulting reaction, inclusion and completion guarantees hold for arbitrary
player strategies, pending observations and network policies.
-/

noncomputable section

namespace Vegas

open Interaction Ledger GameTheory.Math.Probability GameTheory.Protocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A sole authored response for a ready event receives a receipt before time advances. -/
theorem rosterBuilder_protectedInclusion (graph : EventGraph Player L)
    (inputs : PMF graph.Inputs)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph.sequentialize))
    (rosters : graph.EventId → List Player)
    (network : (NetworkPolicy (rosterTimeouts graph)) leaks) :
    ProtectedInclusion (rosterTimeouts graph) leaks (rosterInitialDistribution graph inputs)
      (rosterPlan graph rosters).length
      (rosterBuilder graph leaks rosters network) (fun _ => 0) :=
  RosterCalendarInvariant.protectedInclusion graph inputs leaks rosters
    (rosterBuilder graph leaks rosters network)
    (fun _ trace => RosterCalendarInvariant.history graph inputs leaks rosters network trace)

/-- The fixed command horizon completes the graph under arbitrary responses. -/
theorem rosterBuilder_completesPlay (graph : EventGraph Player L)
    (inputs : PMF graph.Inputs)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph.sequentialize))
    (rosters : graph.EventId → List Player)
    (network : (NetworkPolicy (rosterTimeouts graph)) leaks) :
    CompletesPlay (rosterTimeouts graph) leaks (rosterInitialDistribution graph inputs)
      (rosterPlan graph rosters).length
      (rosterBuilder graph leaks rosters network) :=
  RosterCalendarInvariant.completesPlay graph inputs leaks rosters
    (rosterBuilder graph leaks rosters network)
    (fun _ trace => RosterCalendarInvariant.history graph inputs leaks rosters network trace)

/-- The roster builder supplies rank-bounded activation, zero-time protected
inclusion and terminal completion. Each event's actor must occur in its roster. -/
theorem rosterBuilder_timely (graph : EventGraph Player L)
    (inputs : PMF graph.Inputs)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph.sequentialize))
    (rosters : graph.EventId → List Player)
    (network : (NetworkPolicy (rosterTimeouts graph)) leaks)
    (opportunities : ActorOpportunities graph rosters) :
    TimelyBuilder (rosterTimeouts graph) leaks (rosterInitialDistribution graph inputs)
      (rosterPlan graph rosters).length
      (rosterBuilder graph leaks rosters network) (fun event => event.val) (fun _ => 0) where
  opportunity := RosterCalendarInvariant.opportunity graph inputs leaks rosters
    (rosterBuilder graph leaks rosters network)
    (fun _ trace => RosterCalendarInvariant.history graph inputs leaks rosters network trace)
    opportunities
  inclusion := rosterBuilder_protectedInclusion graph inputs leaks rosters network
  completes := rosterBuilder_completesPlay graph inputs leaks rosters network

omit [DecidableEq Player] in
/-- Reaction and protected inclusion fit strictly within every rank deadline. -/
theorem rosterBuilder_meetsDeadlines (graph : EventGraph Player L) :
    MeetsDeadlines (rosterTimeouts graph) (fun event => event.val) (fun _ => 0) := by
  intro event _
  change event.val + 0 < event.val + 1
  omega

end Vegas
