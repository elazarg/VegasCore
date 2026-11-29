module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvensRawEquilibrium
public import Vegas.Pending.PeriodicServiceDelivery

@[expose] public section

/-! # Odds–Evens on a block builder's delivered queue

The envelope queue is delivered at block boundaries. The private observation
law is supplied when using the game as a reference for a timed runtime.
-/

noncomputable section

namespace VegasExperiments.OddsEvensBlockService

open Vegas Vegas.Examples Vegas.EventGraphRuntime Vegas.SourceProgram
  Interaction GameTheory GameTheory.Protocol GameTheory.Math.Probability

abbrev Observation := MessageNetwork.ObservationRule OddsEvens.Player
  (WitnessedPacket OddsEvens.compiled)

abbrev timeouts := PeriodicService.timeouts OddsEvens.compiled
abbrev app (observation : Observation) := reactiveApplication timeouts observation
abbrev horizon := PeriodicService.horizon

def scheduler (observation : Observation) : (app observation).Scheduler :=
  PeriodicService.delayedScheduler OddsEvens.compiled (Equiv.refl Bool) observation

abbrev initial : PMF (State OddsEvens.compiled) := Vegas.initialDistribution OddsEvens.setup

variable (observation : Observation)

instance [observation.FiniteSupport] :
    (app observation).FiniteNature initial (scheduler observation) where
  toFiniteEnvironment := inferInstance
  initial_finite := serviceInitialDistribution_support_finite OddsEvens.setup
    OddsEvens.setup.informationDependencies
  scheduler_finite _ _ := by
    simp only [scheduler, PeriodicService.delayedScheduler, PMF.support_pure]
    exact Set.finite_singleton _

/-- The builder processes the first envelope in its delivered queue. With an
empty queue it waits. The current pending pool may differ across its inputs. -/
theorem builder_from_delivered_queue (past : List (app observation).EnvironmentEntry)
    (view : (app observation).EnvironmentView)
    (processing : past.length % PeriodicService.width < PeriodicService.packetBudget) :
    scheduler observation past view = PMF.pure (PeriodicService.includeDelivered
      (PeriodicService.deliveredQueue past) : (app observation).Command) := by
  simp only [scheduler, PeriodicService.delayedScheduler, processing, ite_true]

/-- Every raw history satisfies the service guarantees under the delivered
queue scheduler, including histories with arbitrary private samples. -/
theorem contract :
    AsyncContract timeouts observation initial horizon (scheduler observation)
      (fun _ => 3) (fun _ => 2) := by
  have service := PeriodicService.delayedContract (graph := OddsEvens.compiled)
    (roster := Equiv.refl Bool) (leaks := observation)
    (OddsEvens.setup.initialDistribution.map OddsEvens.setup.eventInputs)
    (by decide) (by intro event; fin_cases event <;> rfl)
  simpa only [scheduler, PeriodicService.initial, Vegas.initialDistribution,
    serviceInitialDistribution, PMF.map_comp, Function.comp_def] using service

def specification [observation.FiniteSupport] :
    Vegas.ClientSpec OddsEvens.setup timeouts observation OddsEvens.bounds horizon
      (scheduler observation) (fun _ => ()) OddsEvens.sourceUtility (fun _ => 0) where
  finiteNature := inferInstance
  wellFormed := OddsEvens.wellFormed
  prior := .independent OddsEvens.signal OddsEvens.independent OddsEvens.observable
  delay := fun _ => 3
  bound := fun _ => 2
  opportunity := (contract observation).opportunity
  inclusion := (contract observation).inclusion
  completes := (contract observation).completes
  timely := PeriodicService.timely
  exitBelow := fun _ terminal _ who =>
    (OddsEvens.sourceUtility_bounds
      (OddsEvens.setup.parameterOutcome (fun _ => ()) terminal) who).1
  outputValues := OddsEvens.outputValues
  inputValues := OddsEvens.inputValues
  capacity := OddsEvens.candidateCapacity
  evidenceService := OddsEvensRaw.evidenceService
  observationRate := fun _ => OddsEvensRaw.halfRate.val
  deliveryRate := fun _ => OddsEvensRaw.halfRate.val
  delivery_nonnegative := fun _ => by norm_num [OddsEvensRaw.halfRate]
  coverage := thinnedCountEvidence_coverage OddsEvensRaw.halfRate OddsEvensRaw.halfRate
  deposit := fun _ => 800
  deposit_nonnegative := fun _ => by norm_num
  funded compliant deviating who := by
    have compared := ClientSpec.basePayoffGap_le_of_readoutBounds
      (setup := OddsEvens.setup) (timeouts := timeouts) (parameter := fun _ => ())
      (utility := OddsEvens.sourceUtility) (excludedPayoff := fun _ => 0)
      (leaks := observation) (fun _ => 0) (fun _ => 200)
      (fun _ i => OddsEvens.sourceUtility_bounds _ i)
      compliant.1.state deviating.1.state who
    norm_num [OddsEvensRaw.halfRate] at compared ⊢
    exact compared

/-- The delivered builder queue supports the existing end-to-end compiler
under any finitely branching reference observation law. -/
theorem fair_compilation [observation.FiniteSupport] :
    Nonempty (ClientCompilation (specification observation) OddsEvens.uniformAssessment) :=
  intended_raw_sequentialEquilibrium_preserved (specification observation)
    OddsEvens.uniformAssessment OddsEvens.uniformAssessment_equilibrium

end VegasExperiments.OddsEvensBlockService
