module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.OrderedLedgerRuntime
public import VegasExperiments.AuditedTimedCompilation
public import VegasExperiments.TimedClientExecution
public import Vegas.Pending.CallSettlement

@[expose] public section

/-! # Compiling typed programs to the ordered ledger service -/

noncomputable section

namespace VegasExperiments.OrderedLedgerRuntime

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction RetainedQueueBackend
  GameTheory GameTheory.Protocol GameTheory.Math.Probability ReactiveApplication

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} (route : Route Player) (calendar : Calendar graph)

local notation "machine" => runtime route (graph := graph)

abbrev rawProtocol (initial : PMF (machine).State) :=
  TimedRuntime.protocol (machine) (driver route calendar) initial (horizon calendar)
    (scheduler route calendar)

/-- A timely, conforming sole submission is protected on every legal
ordered history. There is no branch in which a protected opening is seen
and the event completes without accepting it. -/
theorem freshCalls_settle (inputs : PMF graph.Inputs) {owner : Player}
    {event : graph.sequentialize.EventId} (owned : graph.sequentialize.actor? event = some owner)
    {control : (machine).Control}
    (trace : (rawProtocol route calendar (rosterInitialDistribution graph inputs)).Trace
      (some control)) :
    SettlesFreshCalls (rosterTimeouts graph) (observation route) owner event (fun _ => 0)
      control.execution := by
  let initial := rosterInitialDistribution graph inputs
  have reference := TimedRuntime.recoverRawTrace (machine) (driver route calendar) initial
    (horizon calendar) (scheduler route calendar) (transition_agrees route calendar initial) trace
  exact settlesFreshCalls_history (rosterTimeouts graph) (observation route)
    (GossipLedger.serviceContract (service route calendar) inputs).inclusion owner event
    (graph.sequentialize_solitary event).ownerSolitary owned reference

end VegasExperiments.OrderedLedgerRuntime

namespace VegasExperiments.OrderedLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction RetainedQueueBackend
  OrderedLedgerRuntime GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [Fintype Player] [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  [setup.FiniteInitialSupport] (route : Route Player) (calendar : Calendar setup.dataflowGraph)
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ} {exit : Player → ℝ}
  (source : SourceRequirements setup parameter utility exit)
  (prior : SequentialPriorCondition setup (rosterTimeouts setup.dataflowGraph)
    (observation route) source.bounds (horizon calendar) (scheduler route calendar))
  (window : LocalCountSettlement.Window setup.informationGraph)

local notation "machine" => runtime route (graph := setup.dataflowGraph)
local notation "initial" => initialDistribution setup
local notation "steps" => horizon calendar
local notation "schedule" => scheduler route calendar
local notation "physical" => driver route calendar
local notation "fuel" => (2 * steps + 1)
local notation "menu" => source.bounds.rawMenu
  (rosterTimeouts setup.dataflowGraph) (observation route)

abbrev specification := GossipLedger.specification (service route calendar) source
  (CountAudit.certain setup.informationGraph) prior

abbrev game := TimedRuntime.information (machine) (physical) initial steps (schedule) (menu)
abbrev termination := TimedRuntime.bounded_of_step_agreement (machine) (physical) initial steps
  (schedule) (menu) (transition_agrees route calendar initial)
abbrev decisionRecall := TimedRuntime.decisionRecall_of_step_agreement (machine) (physical)
  initial steps
  (schedule) (menu) (transition_agrees route calendar initial)

local notation "spec" => specification route calendar source prior
local notation "cash" => AuditedTimedCompilation.payoff (spec) window
local notation "readout" => AuditedTimedCompilation.observation (spec) window
local notation "target" => game route calendar source

/-- A typed program's implementation on the actual ordered driver. Its
assessment ranges over the complete bounded raw response menu. -/
structure Compilation (intended : setup.intendedModel.BehavioralAssessment) where
  assessment : (target).BehavioralAssessment
  sequential : assessment.IsSequentialEquilibrium
    (decisionRecall route calendar source).decisionInformationAntichain
    (termination route calendar source).wellFoundedHistories
    (fun who history => (cash) who history.state)
  nash : IsNash ((target).toBehavioralGameForm fuel)
    (euPreference (fun history who => (cash) who history.state)) assessment.strategy
  outcome_eq : ((target).runBehavioral assessment.strategy fuel).bind
      (fun history => (readout) history.state) =
    (setup.intendedModel.runBehavioral intended.strategy
      (instructionCount setup.program + 1)).map
      (intendedReadoutExclusion setup parameter utility exit)

/-- Compile any typed source assessment satisfying the source and prior
conditions. The comparison with the abstract service is proved by replaying
authentic deliveries and local cutoff decisions on every legal prefix. -/
def compile (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    Compilation route calendar source prior window intended := by
  let proof := AuditedTimedCompilation.preserves (spec) window (physical)
    (transition_agrees route calendar initial) intended equilibrium
  let assessment := Classical.choose proof
  exact ⟨assessment, (Classical.choose_spec proof).1, (Classical.choose_spec proof).2.1,
    (Classical.choose_spec proof).2.2⟩

def Compilation.clients {intended : setup.intendedModel.BehavioralAssessment}
    (compiled : Compilation route calendar source prior window intended) :
    Player → (machine).Policy :=
  (menu).decodeProfile initial steps (schedule) compiled.assessment.strategy

/-- Run the decoded policies through the local transport and builder to
settlement. The exact typed result and actual cash law are preserved. -/
theorem Compilation.clients_outcome_eq {intended : setup.intendedModel.BehavioralAssessment}
    (compiled : Compilation route calendar source prior window intended) :
    (TimedRuntime.playClients (machine) (physical) initial steps (schedule)
      (compiled.clients)).bind (readout) =
    (setup.intendedModel.runBehavioral intended.strategy
      (instructionCount setup.program + 1)).map
      (intendedReadoutExclusion setup parameter utility exit) := by
  rw [Compilation.clients, TimedRuntime.playClients_decodeProfile _ _ _ _ _
    (transition_agrees route calendar initial) (menu), PMF.bind_map]
  exact compiled.outcome_eq

end VegasExperiments.OrderedLedgerCompiler
