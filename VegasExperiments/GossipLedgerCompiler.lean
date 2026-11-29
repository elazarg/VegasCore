module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.GossipArrival
public import VegasExperiments.RetainedQueueCompiler
public import VegasExperiments.BackendComparison
public import Vegas.Game.RosterSubmissionOpportunity

@[expose] public section

/-! # Compilation to a protected ledger with public gossip

This service uses bounded submission windows and a history-dependent
arrival law at decision boundaries. Publication uses the guarded roster's owner
lanes. The player transport and the watcher report service are separate.
The compiler carries an actual assessment on the full bounded raw menu.
-/

noncomputable section

namespace VegasExperiments.GossipLedger

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability RetainedQueueBackend

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

/-- The contextual propagation law and the bounded decision calendar.
The protected inclusion layer guarantees arrival at the owner's lane. -/
structure Service (graph : EventGraph Player L) where
  observation : Observation graph
  observationFinite : observation.FiniteSupport
  calendar : Calendar graph

/-- In each ready event's window every client can send or wait. Extra passes
give each client another opportunity after new arrivals. -/
def publicCalendar (graph : EventGraph Player L) [Fintype Player] (retries : Nat) : Calendar graph
    where
  poll _ := (List.replicate (retries + 1) (Finset.univ : Finset Player).toList).flatten
  covers := by
    intro _ who _
    exact List.mem_flatten.mpr ⟨_, List.mem_replicate.mpr ⟨by omega, rfl⟩, by simp⟩

omit [DecidableEq Player] in
theorem publicCalendar_once (graph : EventGraph Player L) [Fintype Player] (event : graph.EventId) :
    ((publicCalendar graph 0).poll event).Nodup := by
  simpa only [publicCalendar, Nat.zero_add, List.replicate_succ, List.replicate_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil] using
      (Finset.univ : Finset Player).nodup_toList

variable {graph : EventGraph Player L} (service : Service graph)

instance : service.observation.FiniteSupport := service.observationFinite

abbrev horizon := RetainedQueueBackend.horizon graph service.calendar

/-- At a builder cutoff the route has delivered the addressed, owner-signed
lane. The selection reads that lane and public receipt data. -/
def scheduler : (app graph (Service.observation service)).Scheduler :=
  fun past view => match (rosterPlan graph service.calendar.poll)[past.length]? with
    | some (_, .includeLatest event owner) =>
      let inbox := eventInbox graph event owner view.network.pending
      PMF.pure (reactiveLatest (rosterTimeouts graph) (Service.observation service) event owner
        { view with network := { view.network with pending := inbox } })
    | _ => readyRosterScheduler graph (Service.observation service) service.calendar.poll
      (idleNetwork (rosterTimeouts graph) (Service.observation service)) past view

/-- The reserved lane supplies all relevant candidates at the cutoff. -/
theorem scheduler_eq : scheduler service =
    readyRosterScheduler graph (Service.observation service) service.calendar.poll
      (idleNetwork (rosterTimeouts graph) (Service.observation service)) := by
  funext past view
  cases entry : (rosterPlan graph service.calendar.poll)[past.length]? with
  | none => simp only [scheduler, entry]
  | some tagged =>
    obtain ⟨event, instruction⟩ := tagged
    cases instruction <;> simp only [scheduler, entry]
    simp only [readyRosterScheduler, rosterScheduler, entry,
      interactionInstruction, selection_from_event_inbox]

theorem serviceContract (inputs : PMF graph.Inputs) :
    AsyncContract (rosterTimeouts graph) (Service.observation service)
      (rosterInitialDistribution graph inputs) (horizon service) (scheduler service)
      (fun event => event.val) (fun _ => 0) := by
  rw [scheduler_eq]
  exact readyRoster_contract graph (Service.observation service) service.calendar.poll inputs
    (idleNetwork (rosterTimeouts graph) (Service.observation service)) service.calendar.covers

variable {setup : Setup (Player := Player) (L := L)}

theorem setupContract (service : Service setup.dataflowGraph) :
    AsyncContract (rosterTimeouts setup.dataflowGraph) (Service.observation service)
      (initialDistribution setup) (horizon service) (scheduler service)
      (fun event => event.val) (fun _ => 0) := by
  have initial_eq : initialDistribution setup =
      rosterInitialDistribution setup.dataflowGraph (setup.initialDistribution.map
        setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rw [initial_eq]
  exact serviceContract service (setup.initialDistribution.map setup.eventInputs)

/-- At most two players can use the correlated-prior branch when their
window offers just one response for each ready event. -/
theorem correlatedPrior [Fintype Player] (service : Service setup.dataflowGraph)
    (bounds : MessageBounds setup.informationGraph) (players : Fintype.card Player ≤ 2)
    (once : ∀ event, (service.calendar.poll event).Nodup) :
    SequentialPriorCondition setup (rosterTimeouts setup.dataflowGraph)
      service.observation bounds (horizon service) (scheduler service) := by
  rw [scheduler_eq]
  exact .singleOpportunity players (readyRoster_singleSubmissionOpportunity_of_nodup
    setup (Service.observation service) service.calendar.poll
    (idleNetwork (rosterTimeouts setup.dataflowGraph) (Service.observation service)) bounds once)

section

variable (service : Service setup.dataflowGraph) [Fintype Player]
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {exit : Player → ℝ}
  (source : SourceRequirements setup parameter utility exit)
  (audit : CountAudit setup.informationGraph)

local notation "timeouts" => rosterTimeouts setup.dataflowGraph
local notation "leaks" => Service.observation service
local notation "builder" => scheduler service
local notation "steps" => horizon service
local notation "initial" => initialDistribution setup
local notation "runtime" => application setup (timeouts) (leaks)
local notation "menu" => source.bounds.rawMenu (timeouts) (leaks)

variable (prior : SequentialPriorCondition setup (rosterTimeouts setup.dataflowGraph)
  (Service.observation service) source.bounds (horizon service) (scheduler service))

def specification [setup.FiniteInitialSupport] :
    ClientSpec setup (timeouts) (leaks) source.bounds steps builder parameter utility exit := by
  let inputs := setup.initialDistribution.map setup.eventInputs
  have initial_eq : initial = rosterInitialDistribution setup.dataflowGraph inputs :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  let : Fact inputs.support.Finite := ⟨by
    rw [PMF.support_map]
    exact setup.initialDistribution_support_finite.image _⟩
  have nature : (runtime).FiniteNature initial builder := by
    rw [initial_eq, scheduler_eq]
    exact readyRoster_finiteNature setup.dataflowGraph (leaks) service.calendar.poll inputs
      (idleNetwork (timeouts) (leaks))
  exact source.fundedSpecification nature (setupContract (setup := setup) service)
    (rosterScheduler_asyncTimely setup.dataflowGraph) prior audit

variable [setup.FiniteInitialSupport]

/-- Compile against the actual gossip law and supplied watcher coverage.
Two compile results may use different routes, priors and collection rates. -/
def compile (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    ClientCompilation (specification service source audit prior) intended :=
  (specification service source audit prior).compile intended equilibrium

theorem compile_nash (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    IsNash (((menu).information initial steps builder).toBehavioralGameForm (2 * steps + 1))
      (euPreference (fun history who =>
        (specification service source audit prior).payoff who history.state))
      (compile service source audit prior intended equilibrium).assessment.strategy :=
  BackendComparison.raw_nash (compile service source audit prior intended equilibrium)

/-- Improvements to the report service affect funding and actual cash
settlement. The physical typed and cash law includes that settlement. -/
theorem compile_clients_outcome (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    ((runtime).finish initial steps builder
      (compile service source audit prior intended equilibrium).clients none).bind
        (specification service source audit prior).observation =
    (setup.intendedModel.runBehavioral intended.strategy (instructionCount setup.program + 1)).map
      (intendedReadoutExclusion setup parameter utility exit) := by
  let result := compile service source audit prior intended equilibrium
  rw [← result.clients_stateDistribution, PMF.bind_map]
  exact result.outcomeDistribution_eq

end

end VegasExperiments.GossipLedger
