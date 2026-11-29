module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.RetainedQueueBackend
public import VegasExperiments.AuditedTimedCompilation
public import Vegas.Game.ClientFunding
public import Vegas.Game.SourceServiceFacts

@[expose] public section

/-! # Compiling source programs to a retained queue

The frontend supplies the typed source, wire catalogue and payoff bounds.
The calendar supplies owner coverage. The adapter checks the service,
calculates a funded deposit and installs local settlement on the selected
raw clients.
-/

noncomputable section

namespace VegasExperiments.RetainedQueueBackend

open Vegas Vegas.EventGraphRuntime Vegas.SourceProgram Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (exit : Player → ℝ)

/-- Source and economic obligations for using this backend. The runtime
and audit obligations are established by the compiler adapter. -/
structure SourceRequirements where
  bounds : MessageBounds setup.informationGraph
  wellFormed : setup.WellFormed
  outputValues : bounds.CoversOutputValues
  inputValues : bounds.CoversInputValues
  capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount
  exitBelow : ∀ (final : setup.intendedProtocol.History) terminal,
    setup.protocolReadout final.state = some terminal →
    ∀ who, exit who ≤ utility (setup.parameterOutcome parameter terminal) who
  lower : Player → ℝ
  upper : Player → ℝ
  payoffBounds : ∀ (terminal : Config Player L setup.program.terminalCtx) who,
    lower who ≤ utility (setup.parameterOutcome parameter terminal) who ∧
      utility (setup.parameterOutcome parameter terminal) who ≤ upper who

variable {setup parameter utility exit}

def SourceRequirements.deposit (source : SourceRequirements setup parameter utility exit)
    (who : Player) : ℝ :=
  max 0 (max (exit who) (source.upper who)) - min 0 (min (exit who) (source.lower who))

/-- An authenticated report service with a strictly positive lower bound
on timely collection for each violating sender. -/
structure CountAudit (graph : EventGraph Player L) where
  reports : EvidenceReportService (CountEvidence graph)
  capture : Player → ℝ
  delivery : Player → ℝ
  capture_pos : ∀ who, 0 < capture who
  delivery_pos : ∀ who, 0 < delivery who
  coverage : CountEvidenceCoverage reports capture delivery

def CountAudit.certain (graph : EventGraph Player L) : CountAudit graph where
  reports := LocalCountSettlement.referenceService
  capture := fun _ => 1
  delivery := fun _ => 1
  capture_pos := fun _ => zero_lt_one
  delivery_pos := fun _ => zero_lt_one
  coverage := thinnedCountEvidence_coverage
    LocalCountSettlement.fullRate LocalCountSettlement.fullRate

/-- A realization with a probabilistic archive and report channel. -/
def CountAudit.thinned (graph : EventGraph Player L) (capture delivery : Set.Icc (0 : ℝ) 1)
    (captured : 0 < capture.val) (delivered : 0 < delivery.val) : CountAudit graph where
  reports := EvidenceReportService.thinned capture delivery
  capture := fun _ => capture.val
  delivery := fun _ => delivery.val
  capture_pos := fun _ => captured
  delivery_pos := fun _ => delivered
  coverage := thinnedCountEvidence_coverage capture delivery

/-- Build the economic certificate from source payoff bounds and actual
report coverage. The required deposit scales with the inverse of the
guaranteed collection probability. -/
def SourceRequirements.fundedSpecification
    (source : SourceRequirements setup parameter utility exit)
    {timeouts : EventTimeouts setup.informationGraph}
    {observe : Observation setup.dataflowGraph} {steps : Nat}
    {builder : (application setup timeouts observe).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (nature : (application setup timeouts observe).FiniteNature (initialDistribution setup) builder)
    (service : AsyncContract timeouts observe (initialDistribution setup) steps builder delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (prior : SequentialPriorCondition setup timeouts observe source.bounds steps builder)
    (audit : CountAudit setup.informationGraph) :
    ClientSpec setup timeouts observe source.bounds steps builder parameter utility exit where
  finiteNature := nature
  wellFormed := source.wellFormed
  prior := prior
  delay := delay
  bound := bound
  opportunity := service.opportunity
  inclusion := service.inclusion
  completes := service.completes
  timely := timely
  exitBelow := source.exitBelow
  outputValues := source.outputValues
  inputValues := source.inputValues
  capacity := source.capacity
  evidenceService := audit.reports
  observationRate := audit.capture
  deliveryRate := audit.delivery
  delivery_nonnegative who := (audit.delivery_pos who).le
  coverage := audit.coverage
  deposit who := source.deposit who / (audit.capture who * audit.delivery who)
  deposit_nonnegative who := div_nonneg
    (sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _)))
    (mul_pos (audit.capture_pos who) (audit.delivery_pos who)).le
  funded compliant deviating who := by
    have collected := mul_pos (audit.capture_pos who) (audit.delivery_pos who)
    rw [mul_comm, div_mul_cancel₀ _ collected.ne']
    exact ClientSpec.basePayoffGap_le_of_readoutBounds
      (setup := setup) (timeouts := timeouts) (leaks := observe) (parameter := parameter)
      (utility := utility) (excludedPayoff := exit) source.lower source.upper
      source.payoffBounds compliant.1.state deviating.1.state who

variable (setup)
variable (calendar : Calendar setup.dataflowGraph) (observe : Observation setup.dataflowGraph)

local notation "graph" => setup.dataflowGraph
local notation "rt" => rosterTimeouts graph
local notation "builder" => scheduler graph calendar observe
local notation "steps" => horizon graph calendar
local notation "initial" => initialDistribution setup

omit [Fintype Player] in
private theorem initial_eq :
    initial = rosterInitialDistribution graph (setup.initialDistribution.map setup.eventInputs) :=
  serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup

omit [Fintype Player] in
/-- The roster contract holds for every legal raw history of the supplied
source and observation law. -/
theorem contract :
    AsyncContract rt observe initial steps builder (fun event => event.val) (fun _ => 0) := by
  rw [initial_eq setup]
  exact rosterScheduler_asyncContract graph
    (setup.initialDistribution.map setup.eventInputs) observe calendar.poll
    (idleNetwork rt observe) calendar.covers

instance [setup.FiniteInitialSupport] [observe.FiniteSupport] :
    (app graph observe).FiniteNature initial builder := by
  rw [initial_eq setup]
  let : Fact (setup.initialDistribution.map setup.eventInputs).support.Finite := ⟨by
    rw [PMF.support_map]
    exact setup.initialDistribution_support_finite.image _⟩
  exact rosterScheduler_finiteNature graph (setup.initialDistribution.map setup.eventInputs)
    observe calendar.poll (idleNetwork rt observe)

variable (source : SourceRequirements setup parameter utility exit)
variable [setup.FiniteInitialSupport] [observe.FiniteSupport]

/-- Assemble a funded compiler input from source-side obligations and the
generic service proof. The deterministic verdict is realized by the local
watcher and report window in the output artifact. -/
def specification
    (prior : SequentialPriorCondition setup rt observe source.bounds steps builder) :
    ClientSpec setup rt observe source.bounds steps builder parameter utility exit :=
  source.fundedSpecification inferInstance (contract setup calendar observe)
    (rosterScheduler_asyncTimely graph) prior (CountAudit.certain setup.informationGraph)

/-- The actual deterministic audit uses the deposit computed from the source's
payoff interval, including exit and incomplete readouts. -/
theorem deposit_eq
    (prior : SequentialPriorCondition setup rt observe source.bounds steps builder) (who : Player) :
    AuditedTimedCompilation.deposit (specification setup calendar observe source prior) who =
      source.deposit who := by
  have nonnegative : 0 ≤ source.deposit who :=
    sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))
  change max 0 (1 * 1 * (source.deposit who / (1 * 1))) = source.deposit who
  simp only [one_mul, div_one, max_eq_right nonnegative]

/-- Compile the supplied assessment to actual raw clients with local
settlement. The output carries the replay, incentive, and readout proofs. -/
def compile
    (prior : SequentialPriorCondition setup rt observe source.bounds steps builder)
    (window : LocalCountSettlement.Window setup.informationGraph)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    AuditedTimedCompilation.NativeCompilation
      (specification setup calendar observe source prior) window intended :=
  AuditedTimedCompilation.compileNative
    (specification setup calendar observe source prior) window intended equilibrium

end VegasExperiments.RetainedQueueBackend
