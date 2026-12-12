module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Implementation
public import Vegas.Game.GraphForfeit
public import Vegas.Game.RevealServiceRankedReadout
public import Vegas.Source.IntendedGame

@[expose] public section

/-! # Nash implementation by native ledger clients -/

noncomputable section

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The intended joint law of the full source configuration and all players' payoffs. -/
def SourceProgram.Setup.intendedReadoutPayoffLaw (setup : Setup (Player := Player) (L := L))
    [Finite Player] {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (intended : Profile setup.intendedModel.behavioralSignature) :
    PMF (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)) :=
  (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
    fun final =>
      let readout := setup.protocolReadout final.state
      (readout, fun who => readout.elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who))

/-- The native ledger observes its actual ranked source readout and forfeited payoffs.
Its Nash condition ranges over all raw unilateral policies. -/
def nativeForfeitNashProblem (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)
    (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler) (horizon : Nat)
    (ε : ℝ) :
    ImplementationProblem (Profile (serviceGame setup deps duration leaks scheduler horizon).sig)
      (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)) where
  law clients :=
    let app := serviceApplication setup deps duration leaks
    (app.roundsFrom (serviceInitialDistribution setup deps) scheduler clients horizon).map
      fun final => (serviceRankedReadout setup deps duration leaks (app.finished final),
        setup.graphForfeitConfigPayoff deps parameter utility forfeit final.application.config)
  equilibrium := IsεNash (serviceGame setup deps duration leaks scheduler horizon)
    (setup.graphForfeitConfigPayoff deps parameter utility forfeit) ε

end Vegas
