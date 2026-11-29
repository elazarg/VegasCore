module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.GossipLedgerCompiler
public import Vegas.Game.PrefixClientNash

@[expose] public section

/-! # Compiling Nash profiles to the public gossip service

The forfeit compiler needs a payoff-spread bound. Its raw policies and
deviations use the same propagation and publication service as the sequential
compiler. It does not need a private-prior condition or an audit guarantee.
-/

noncomputable section

namespace VegasExperiments.GossipLedger

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
  GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Finite Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} [setup.FiniteInitialSupport]
  (service : Service setup.dataflowGraph)

local notation "dependencies" => setup.informationDependencies
local notation "duration" => EventTimeouts.duration (rosterTimeouts setup.dataflowGraph)
local notation "leaks" => Service.observation service
local notation "steps" => horizon service
local notation "build" => scheduler service
local notation "runtime" => serviceApplication setup dependencies duration leaks

omit [Finite Player] [setup.FiniteInitialSupport] in
/-- Use the effective-opening source extension and submit at the first legal
opportunity of the same service, for any intended behavioral profile. -/
def forfeitClients (intended : Profile setup.intendedModel.behavioralSignature) :
    Player → (runtime).Policy :=
  let admission := CommitmentInterface.forfeiture setup.program
  let source := setup.decodeBehavioralProfile admission
    (setup.intendedSourceProfile admission intended)
  turnPolicy (serviceTimeouts setup dependencies duration) leaks (fun _ => 0) 0
    (firstTurnTiming setup 0 dependencies)
    (effectiveOpening (compilePrescribedProfile setup.program dependencies source))

/-- Every intended approximate Nash profile compiles with the same error,
the exact typed/payoff law, and completed honest execution. This forfeit
variant compares against all native policies. -/
theorem forfeitClients_preserve {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (finite : setup.program.FiniteBindingTypes) (formed : setup.WellFormed)
    (forfeit : ℝ) (range : ∀ high low who, utility high who - utility low who ≤ forfeit)
    (intended : Profile setup.intendedModel.behavioralSignature) (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε intended) :
    let clients := forfeitClients service intended
    let law := (runtime).roundsFrom (serviceInitialDistribution setup dependencies) build
      clients steps
    IsεNash (serviceGame setup dependencies duration leaks build steps)
      (setup.graphForfeitConfigPayoff dependencies parameter utility forfeit) ε clients ∧
    (∀ final ∈ law.support,
      final.application.config.cut.Terminal ∧ final.application.config.defaulted = ∅ ∧
        ∃ terminal, serviceRankedReadout setup dependencies duration leaks
          ((runtime).finished final) = some terminal ∧
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
    law.map (fun final => (serviceRankedReadout setup dependencies duration leaks
        ((runtime).finished final), setup.graphForfeitConfigPayoff dependencies parameter utility
          forfeit final.application.config)) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state, fun who =>
          (setup.protocolReadout final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  let admission := CommitmentInterface.forfeiture setup.program
  exact native_compileIntendedExtension_preserved (turns := 0) setup dependencies
    (setup.dataflowGraph.sequentialize_barrierOrdered.revealRelaxedOrdered) finite formed
    parameter utility forfeit range intended (setup.intendedSourceProfile admission intended)
    (setup.intendedSourceProfile_extends admission intended) ε equilibrium duration leaks build
    (fun _ => 0) (setupContract (setup := setup) service)
    (rosterScheduler_asyncTimely setup.dataflowGraph)

end VegasExperiments.GossipLedger
