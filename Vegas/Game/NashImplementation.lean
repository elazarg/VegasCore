module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Implementation
public import Vegas.Game.PrefixClientDeferral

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

/-- The prescribed first-turn clients implement the intended joint law with the same Nash
error and complete without defaults or failed reveals on every supported run. -/
theorem native_compileIntendedExtension_implements
    (setup : Setup (Player := Player) (L := L)) [Finite Player]
    (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (serviceGraph setup deps).RevealRelaxedOrdered)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)
    (range : ∀ high low who, utility high who - utility low who ≤ forfeit)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (agrees : (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
    (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε intended)
    (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    {horizon turns : Nat}
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat)
    {delay : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
      (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound) :
    let app := serviceApplication setup deps duration leaks
    let source := setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
      target
    let prescribed := turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
      (firstTurnTiming setup turns deps)
      (effectiveOpening (compilePrescribedProfile setup.program deps source))
    (nativeForfeitNashProblem setup deps parameter utility forfeit duration leaks scheduler horizon
      ε).Implements (setup.intendedReadoutPayoffLaw parameter utility intended)
        (fun clients => clients = prescribed ∧
          ∀ final ∈ (app.roundsFrom (serviceInitialDistribution setup deps) scheduler clients
            horizon).support,
            final.application.config.cut.Terminal ∧ final.application.config.defaulted = ∅ ∧
              ∃ terminal, serviceRankedReadout setup deps duration leaks (app.finished final) =
                some terminal ∧ ∀ who,
                  failedReveals setup.program who (publicOutcome setup.program terminal) = 0) := by
  intro app source prescribed
  obtain ⟨nash, clean, law⟩ := native_compileIntendedExtension_preserved (turns := turns)
    setup deps relaxed finite wellFormed parameter utility forfeit range intended target agrees ε
    equilibrium duration leaks scheduler bound contract timely
  exact ⟨prescribed, ⟨rfl, clean⟩, law, nash⟩

/-- The prescribed deferring clients approximate the full joint law within the deferral error.
Their Nash error grows by at most twice the deferral error times the native payoff width. -/
theorem native_compileIntendedExtension_approximates
    (setup : Setup (Player := Player) (L := L)) [Finite Player]
    (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (serviceGraph setup deps).RevealRelaxedOrdered)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)
    (range : ∀ high low who, utility high who - utility low who ≤ forfeit)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (agrees : (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
    (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε intended)
    (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    {horizon turns : Nat}
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat)
    {delay : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
      (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound)
    (timing : TurnTiming setup turns deps) (low : Player → ℝ) (width : ℝ)
    (bounded : ∀ who config,
      setup.graphForfeitConfigPayoff deps parameter utility forfeit config who ∈
        Set.Icc (low who) (low who + width)) :
    let source := setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
      target
    let prescribed := turnPolicy (serviceTimeouts setup deps duration) leaks bound turns timing
      (effectiveOpening (compilePrescribedProfile setup.program deps source))
    let error := timing.deferralError
    (nativeForfeitNashProblem setup deps parameter utility forfeit duration leaks scheduler horizon
      (ε + (error + error) * width)).Approximates
        (setup.intendedReadoutPayoffLaw parameter utility intended)
        (fun clients => clients = prescribed) error := by
  intro source prescribed error
  obtain ⟨nash, law⟩ := native_compileIntendedExtension_deferred setup deps relaxed finite
    wellFormed parameter utility forfeit range intended target agrees ε equilibrium duration leaks
    scheduler bound contract timely timing low width bounded
  exact ⟨prescribed, rfl, law, nash⟩

end Vegas
