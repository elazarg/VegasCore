module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Menu.Compiled
public import Vegas.Ledger.Roster.Timely
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Game.Ledger.Setup
public import Vegas.Game.Ledger.Payoffs
public import Vegas.Ledger.Menu.BoundedValues
public import Vegas.Source.Protocol.Setup

@[expose] public section

/-! # The fixed ledger
The specification packages setup, observation, message bounds and the
public roster builder with their structural compiler conditions. Its basic
information models and terminal configuration do not depend on continuation-comparison proofs.
-/

noncomputable section

namespace Vegas

open SourceProgram
open GameTheory GameTheory.Protocol Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

/-- The fixed ledger: the program setup, passive observation
rule, message bounds, activation rosters and public network policy, together
with the compiler's side conditions on them. -/
structure RosterSetup (Player : Type) [DecidableEq Player] (L : IExpr)
    [IExpr.ResultTypes L] where
  setup : Setup (Player := Player) (L := L)
  leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)
  bounds : MessageBounds setup.programOrderGraph
  rosters : setup.programOrderGraph.EventId → List Player
  network : (NetworkPolicy (rankDeadlines setup)) leaks
  /-- Every binding value the source can choose has a ledger message form. -/
  values : bounds.CoversBindingValues
  /-- Every supported initial binding table fits the candidate catalogue. -/
  initialValues : ∀ state ∈ (initialDistribution setup).support, bounds.CandidateValues state
  /-- The candidate catalogue has a slot for every event. -/
  capacity : setup.programOrderGraph.order.eventCount ≤ bounds.candidateCount
  /-- Every event actor has an activation at its own event. -/
  opportunities : ActorOpportunities setup.dataflowGraph rosters
  /-- The prior over initial states is finitely supported. -/
  initialFinite : setup.FiniteInitialSupport
  /-- The leak rule branches finitely. -/
  leaksFinite : leaks.FiniteSupport

attribute [instance] RosterSetup.initialFinite RosterSetup.leaksFinite

namespace RosterSetup

variable (ledger : RosterSetup Player L)

section InformationModels

variable [Fintype Player]

abbrev planLength : Nat := (rosterPlan ledger.setup.dataflowGraph ledger.rosters).length

abbrev builder :=
  rosterBuilder ledger.setup.dataflowGraph ledger.leaks ledger.rosters ledger.network

end InformationModels

/-- **The calendar instance.** The ledger with a fixed roster is
a ledger with the plan length as horizon, reaction bound `event.val` and
inclusion bound zero. -/
def toAsync : LedgerSetup Player L where
  setup := ledger.setup
  leaks := ledger.leaks
  bounds := ledger.bounds
  values := ledger.values
  initialValues := ledger.initialValues
  capacity := ledger.capacity
  duration := rankDuration ledger.setup ledger.setup.programOrderDependencies
  horizon := ledger.planLength
  builder := ledger.builder
  delay := fun event => event.val
  bound := fun _ => 0
  timely := by
    let inputs := ledger.setup.initialDistribution.map ledger.setup.eventInputs
    exact rosterBuilder_timely ledger.setup.dataflowGraph inputs ledger.leaks
      ledger.rosters ledger.network ledger.opportunities
  meets := rosterBuilder_meetsDeadlines ledger.setup.dataflowGraph
  initialFinite := ledger.initialFinite
  leaksFinite := ledger.leaksFinite
  schedulerFinite := by
    let inputs := ledger.setup.initialDistribution.map ledger.setup.eventInputs
    let : Fact inputs.support.Finite := ⟨by
      rw [show inputs = ledger.setup.initialDistribution.map ledger.setup.eventInputs from rfl,
        PMF.support_map]
      exact ledger.setup.initialDistribution_support_finite.image _⟩
    exact (rosterBuilder_finiteNature ledger.setup.dataflowGraph inputs ledger.leaks
      ledger.rosters ledger.network).builder_finite

@[simp] theorem toAsync_horizon : ledger.toAsync.horizon = ledger.planLength := rfl

@[simp] theorem toAsync_builder : ledger.toAsync.builder = ledger.builder := rfl

end RosterSetup

end Vegas
