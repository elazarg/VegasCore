module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealService
public import Vegas.Pending.ReactiveCompiledMenu
public import Vegas.Pending.ServiceRosterAsync
public import Vegas.Game.SourceServiceFacts
public import Vegas.Game.AsyncServiceSpec
public import Vegas.Game.RevealServicePayoffs
public import Vegas.Pending.ReactiveBoundedValues
public import Vegas.Source.SetupProtocol

@[expose] public section

/-! # The fixed full-source native service

The service specification packages setup, observation, message bounds and the
public roster scheduler with their structural compiler conditions. Its basic
information models and readout do not depend on continuation-comparison proofs.
-/

noncomputable section

namespace Vegas

open SourceProgram
open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

/-- The fixed full-source native service: the program setup, passive observation
rule, message bounds, activation rosters and public network policy, together
with the compiler's side conditions on them. -/
structure SourceServiceSpec (Player : Type) [DecidableEq Player] (L : IExpr)
    [IExpr.ResultTypes L] where
  setup : Setup (Player := Player) (L := L)
  leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)
  bounds : MessageBounds setup.informationGraph
  rosters : setup.informationGraph.EventId → List Player
  network : (NetworkPolicy (timeouts setup)) leaks
  /-- Every binding value the source can choose has a native message form. -/
  values : bounds.CoversBindingValues
  /-- Every supported initial binding table fits the candidate catalogue. -/
  initialValues : ∀ state ∈ (initialDistribution setup).support, bounds.CandidateValues state
  /-- The candidate catalogue has a slot for every event. -/
  capacity : setup.informationGraph.order.eventCount ≤ bounds.candidateCount
  /-- Every event actor has an activation at its own event. -/
  opportunities : ActorOpportunities setup.dataflowGraph rosters
  /-- The prior over initial states is finitely supported. -/
  initialFinite : setup.FiniteInitialSupport
  /-- The leak rule branches finitely. -/
  leaksFinite : leaks.FiniteSupport

attribute [instance] SourceServiceSpec.initialFinite SourceServiceSpec.leaksFinite

namespace SourceServiceSpec

variable (service : SourceServiceSpec Player L)

section InformationModels

variable [Fintype Player]

abbrev menu :
    (application service.setup (timeouts service.setup) service.leaks).ResponseMenu where
  actions := service.bounds.compiledActions (timeouts service.setup) service.leaks
  nonempty := service.bounds.compiledActions_nonempty (timeouts service.setup) service.leaks

abbrev planLength : Nat := (rosterPlan service.setup.dataflowGraph service.rosters).length

abbrev scheduler :=
  rosterScheduler service.setup.dataflowGraph service.leaks service.rosters service.network

/-- The source information model of the service's program, with every binding
value admitted. -/
abbrev sourceModel := service.setup.informationModel
  (CommitmentInterface.values service.setup.program)

/-- The native information model of the retained service. -/
abbrev model := service.menu.information (initialDistribution service.setup) service.planLength
  service.scheduler

/-- The horizon of the standard native continuation comparisons. -/
abbrev fuel : Nat := 2 * service.planLength + 1

/-- The complete source terminal configuration read from a native history. -/
abbrev readout (final : (service.menu.protocol (initialDistribution service.setup)
    service.planLength
    service.scheduler).History) :
    Option (Config Player L service.setup.program.terminalCtx) :=
  sourceReadout service.setup (timeouts service.setup) service.leaks final.state

end InformationModels

/-- **The calendar instance.** The fixed roster service is an asynchronous
service with the plan length as horizon, reaction bound `event.val` and
inclusion bound zero. -/
def toAsync : AsyncServiceSpec Player L where
  setup := service.setup
  leaks := service.leaks
  bounds := service.bounds
  values := service.values
  initialValues := service.initialValues
  capacity := service.capacity
  duration := rankDuration service.setup service.setup.informationDependencies
  horizon := service.planLength
  scheduler := service.scheduler
  delay := fun event => event.val
  bound := fun _ => 0
  contract := by
    let inputs := service.setup.initialDistribution.map service.setup.eventInputs
    have initial : initialDistribution service.setup =
        rosterInitialDistribution service.setup.dataflowGraph inputs :=
      serviceInitialDistribution_eq_inputs service.setup
    rw [initial]
    exact rosterScheduler_asyncContract service.setup.dataflowGraph inputs service.leaks
      service.rosters service.network service.opportunities
  timely := rosterScheduler_asyncTimely service.setup.dataflowGraph
  initialFinite := service.initialFinite
  leaksFinite := service.leaksFinite
  schedulerFinite := by
    let inputs := service.setup.initialDistribution.map service.setup.eventInputs
    let : Fact inputs.support.Finite := ⟨by
      rw [show inputs = service.setup.initialDistribution.map service.setup.eventInputs from rfl,
        PMF.support_map]
      exact service.setup.initialDistribution_support_finite.image _⟩
    exact (rosterScheduler_finiteNature service.setup.dataflowGraph inputs service.leaks
      service.rosters service.network).scheduler_finite

@[simp] theorem toAsync_horizon : service.toAsync.horizon = service.planLength := rfl

@[simp] theorem toAsync_scheduler : service.toAsync.scheduler = service.scheduler := rfl

end SourceServiceSpec

end Vegas
