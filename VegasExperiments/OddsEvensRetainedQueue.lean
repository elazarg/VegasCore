module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.RetainedQueueCompiler
public import VegasExperiments.BackendComparison
public import Vegas.Examples.OddsEvensRawEquilibrium

@[expose] public section

/-! # Odds–Evens on the retained queue -/

noncomputable section

namespace VegasExperiments.OddsEvensRetainedQueue

open Vegas Vegas.Examples Vegas.EventGraphRuntime Vegas.SourceProgram
  Interaction GameTheory GameTheory.Protocol GameTheory.Math.Probability

abbrev Player := OddsEvens.Player
abbrev graph := OddsEvens.setup.dataflowGraph
abbrev compiled := OddsEvens.compiled
abbrev timeouts := rosterTimeouts graph
abbrev Observation := RetainedQueueBackend.Observation graph
abbrev Packet := RetainedQueueBackend.Packet graph
abbrev app (observe : Observation) := RetainedQueueBackend.app graph observe

/-- The first binding polls only its owner. Later events poll both clients
twice, giving both retries and opportunities to process arrived traffic. -/
def roster (event : graph.EventId) : List Player :=
  if event.val = 0 then [false, false] else [true, false, true, false]

abbrev initial := Vegas.initialDistribution OddsEvens.setup
abbrev inputs := OddsEvens.setup.initialDistribution.map OddsEvens.setup.eventInputs
abbrev menu (observe : Observation) := OddsEvens.bounds.rawMenu timeouts observe

theorem roster_coverage : ActorOpportunities graph roster := by
  intro event who owned
  by_cases first : event.val = 0
  · have same : event = ⟨0, by decide⟩ := Fin.ext first
    subst event
    have author : some false = some who := owned
    cases Option.some.inj author
    simp [roster]
  · cases who <;> simp [roster, first]

def calendar : RetainedQueueBackend.Calendar graph where
  poll := roster
  covers := roster_coverage

abbrev horizon := RetainedQueueBackend.horizon graph calendar
abbrev peerGossip := RetainedQueueBackend.peerGossip graph

abbrev scheduler (observe : Observation) := RetainedQueueBackend.scheduler graph calendar observe

theorem initial_eq : initial = rosterInitialDistribution graph inputs :=
  serviceInitialDistribution_eq_inputs OddsEvens.setup

def source : RetainedQueueBackend.SourceRequirements OddsEvens.setup (fun _ => ())
    OddsEvens.sourceUtility (fun _ => 0) where
  bounds := OddsEvens.bounds
  wellFormed := OddsEvens.wellFormed
  outputValues := OddsEvens.outputValues
  inputValues := OddsEvens.inputValues
  capacity := OddsEvens.candidateCapacity
  exitBelow := fun _ terminal _ who => (OddsEvens.sourceUtility_bounds
    (OddsEvens.setup.parameterOutcome (fun _ => ()) terminal) who).1
  lower := fun _ => 0
  upper := fun _ => 200
  payoffBounds := fun terminal who => OddsEvens.sourceUtility_bounds
    (OddsEvens.setup.parameterOutcome (fun _ => ()) terminal) who

theorem prior (observe : Observation) :
    SequentialPriorCondition OddsEvens.setup timeouts observe source.bounds horizon
      (scheduler observe) :=
  .independent OddsEvens.signal OddsEvens.independent OddsEvens.observable

abbrev specification (observe : Observation) [observe.FiniteSupport] :=
  RetainedQueueBackend.specification OddsEvens.setup calendar observe source (prior observe)

def compile (observe : Observation) [observe.FiniteSupport]
    (window : LocalCountSettlement.Window compiled)
    (intended : OddsEvens.setup.intendedModel.BehavioralAssessment)
    (equilibrium : OddsEvens.setup.IntendedSequentialEquilibrium (fun _ => ())
      OddsEvens.sourceUtility intended) :=
  RetainedQueueBackend.compile OddsEvens.setup calendar observe source (prior observe)
    window intended equilibrium

/-- The two compilers agree at the typed cash readout and on executable
program payments, with each selected profile certified on its own menu. -/
theorem periodic_and_retained
    (window : LocalCountSettlement.Window compiled)
    (intended : OddsEvens.setup.intendedModel.BehavioralAssessment)
    (equilibrium : OddsEvens.setup.IntendedSequentialEquilibrium (fun _ => ())
      OddsEvens.sourceUtility intended) :
    let left := OddsEvensRaw.specification.compile intended equilibrium
    let right := compile peerGossip window intended equilibrium
    let periodicMenu := OddsEvens.bounds.rawMenu OddsEvensService.timeouts OddsEvensService.leaks
    ((periodicMenu.run OddsEvensService.initial OddsEvensService.horizon
      OddsEvensService.scheduler left.assessment.strategy).bind
      (fun h => OddsEvensRaw.specification.observation h.state)) =
      (((menu peerGossip).run initial horizon (scheduler peerGossip)
        right.compilation.assessment.strategy).bind (fun h =>
          AuditedTimedCompilation.observation (specification peerGossip) window h.state)) ∧
    (OddsEvensService.app.finish OddsEvensService.initial OddsEvensService.horizon
      OddsEvensService.scheduler left.clients none).bind
        OddsEvensRaw.specification.programPaymentObservation =
      ((app peerGossip).finish initial horizon (scheduler peerGossip)
        right.compilation.clients none).bind
          (AuditedTimedCompilation.certainSpec (specification peerGossip)).programPaymentObservation
        := by
  dsimp only
  exact ⟨(OddsEvensRaw.specification.compile intended equilibrium).outcomeDistribution_eq.trans
    (compile peerGossip window intended equilibrium).outcomeDistribution_eq.symm,
    BackendComparison.decoded_payments_eq _ _⟩

end VegasExperiments.OddsEvensRetainedQueue
