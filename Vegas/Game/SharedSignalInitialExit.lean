module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.InitialDrawExit
public import Vegas.Game.ObservedComponentEquilibrium

@[expose] public section

/-! # Initial-draw outside options across privately shared signal components -/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Enforcement Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {Signal : Type*}
  {signal : State L setup.context → Signal}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ} {exit : Parameter → Player → ℝ}

local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "full" => Vegas.initialDistribution setup
local notation "part" k => setup.conditionInitial signal k

/-- If a common terminal observation implements a readout in every shared-signal
component, selecting the component assessment implements the readout under the original prior. -/
theorem SharesInitialSignal.componentAssessment_readout
    (common : setup.SharesInitialSignal signal)
    (supported : ∀ key, key ∈ (setup.initialDistribution.map signal).support)
    (baseKey : Signal) (formed : setup.WellFormed)
    (policy : ∀ who, setup.intendedModel.BehavioralPolicy who)
    (components : ∀ k, ((raw).information (Vegas.initialDistribution (part k)) horizon
      scheduler).BehavioralAssessment)
    {Outcome : Type*} (observation : (app).ProtocolState → PMF Outcome)
    (outcome : Option (Config Player L setup.program.terminalCtx) → Outcome)
    (agrees : ∀ k, (((raw).run (Vegas.initialDistribution (part k)) horizon scheduler
      (components k).strategy).bind fun h => observation h.state) =
      ((part k).intendedModel.runBehavioral
        (fun who => setup.conditionInitial_policy signal k who (policy who))
        (instructionCount setup.program + 1)).map
          (fun final => outcome ((part k).protocolReadout final.state))) :
    let reader := nativeInitialSignal (setup := setup) (timeouts := timeouts)
      (leaks := leaks) signal
    let read := callbackSignal (setup := setup) (timeouts := timeouts) (leaks := leaks)
      baseKey reader
    let A := ledger_componentAssessment (raw) supported read common.native components
    (((raw).run full horizon scheduler A.strategy).bind fun h => observation h.state) =
      (setup.intendedModel.runBehavioral policy (instructionCount setup.program + 1)).map
        (fun final => outcome (setup.protocolReadout final.state)) := by
  intro reader read A
  have mixture := ledger_componentAssessment_stateDistribution (raw) supported read common.native
    reader (fun _ _ _ => rfl) components
  have source := congrArg (PMF.map outcome) (setup.conditionInitial_intendedReadout signal
    formed policy)
  rw [PMF.map_bind] at source
  simp only [PMF.map_comp] at source
  refine Eq.trans ?_ source
  refine (PMF.bind_map _ _ observation).symm.trans ?_
  refine (congrArg (fun p => p.bind observation) mixture).trans ?_
  rw [PMF.bind_bind]
  apply bind_congr_on_support _
  intro k _
  rw [PMF.bind_map]
  exact agrees k

/-- A shared signal selects the compiler component. The outside option may still vary with
unobserved initial data within that component. The ledger uses one actual audit and deposit. -/
theorem SharesInitialSignal.preservesSequentialEquilibrium_initialExit
    (common : setup.SharesInitialSignal signal)
    (supported : ∀ key, key ∈ (setup.initialDistribution.map signal).support)
    (spec : ∀ key, ClientSpec (part key) timeouts leaks bounds horizon scheduler parameter
      (netOfInitialExit utility exit) (fun _ => 0))
    (baseKey : Signal)
    (audit : ∀ key, (spec key).game.evidenceService = (spec baseKey).game.evidenceService)
    (deposits : ∀ key, (spec key).game.deposit = (spec baseKey).game.deposit)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    let base := initialExitBase (timeouts := timeouts) (leaks := leaks) parameter utility exit
    let alarm := (countAudit timeouts) leaks (spec baseKey).game.evidenceService.sample
    ∃ A : ((raw).information full horizon scheduler).BehavioralAssessment,
      A.IsSequentialEquilibrium ((raw).decisionInformationAntichain full horizon scheduler)
        ((raw).bounded full horizon scheduler).wellFoundedHistories
        (fun who h => TerminalAudit.utility base (app).stateTraffic alarm
          (spec baseKey).game.deposit h.state who) ∧
      (((raw).run full horizon scheduler A.strategy).bind fun h =>
        (TerminalAudit.settlement base (app).stateTraffic alarm
          (spec baseKey).game.deposit h.state).map
          fun payoffs => (sourceReadout setup timeouts leaks h.state, payoffs)) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map (fun final =>
            let readout := setup.protocolReadout final.state
            (readout, fun who => readout.elim 0
              (fun result => utility (setup.parameterOutcome parameter result) who))) ∧
      (∀ h ∈ ((raw).run full horizon scheduler A.strategy).support,
        (∀ control, h.state = some control → control.execution.application.config.defaulted = ∅) ∧
        ∀ who, TerminalAudit.charge (app).stateTraffic alarm h.state who = 0) ∧
      ∀ who (source : setup.intendedModel.InformationSite who),
        ∃ site : ((raw).information full horizon scheduler).InformationSite who,
          (A.belief who site).map
            (componentReplay supported (callbackSignal (setup := setup) (timeouts := timeouts)
              (leaks := leaks) baseKey (nativeInitialSignal signal)) common.native site) =
            (intended.belief who source).map (fun h => some h.1) := by
  let inside := fun k => common.sourceFiber k (supported k)
  let reader := nativeInitialSignal (setup := setup) (timeouts := timeouts) (leaks := leaks) signal
  let read := callbackSignal (setup := setup) (timeouts := timeouts) (leaks := leaks) baseKey reader
  choose compiled optimal joint using fun k =>
    intended_raw_sequentialEquilibrium_initialExit (setup := part k) parameter utility exit (spec k)
      (setup.conditionInitial_assessment signal k (supported k) (inside k) intended)
      (setup.conditionInitial_intendedSequentialEquilibrium signal k (supported k) (inside k)
        parameter utility intended equilibrium)
  let components := fun k => (compiled k).assessment
  let A := ledger_componentAssessment (raw) supported read common.native components
  intro base alarm
  refine ⟨A, ⟨?_, ledger_componentAssessment_consistent (raw) supported read common.native
    components (fun k => (optimal k).2)⟩, ?_, ?_, ?_⟩
  · refine ledger_componentAssessment_rational (raw) reader components supported read common.native
      (fun _ _ _ => rfl)
      (fun who state => TerminalAudit.utility base (app).stateTraffic alarm
        (spec baseKey).game.deposit state who) ?_
    intro k
    have localOptimal := (optimal k).1
    rw [audit k, deposits k] at localOptimal
    exact localOptimal
  · let observation := fun state : (app).ProtocolState =>
      (TerminalAudit.settlement base (app).stateTraffic alarm (spec baseKey).game.deposit state).map
        fun payoffs => (sourceReadout setup timeouts leaks state, payoffs)
    let outcome := fun readout : Option (Config Player L setup.program.terminalCtx) =>
      (readout, fun who => readout.elim 0
        (fun result => utility (setup.parameterOutcome parameter result) who))
    refine SharesInitialSignal.componentAssessment_readout common supported baseKey
      (wellFormed_of_conditionInitial (signal := signal) (fun k _ => (spec k).wellFormed))
      intended.strategy components observation outcome ?_
    intro k
    have law := joint k
    rw [audit k, deposits k] at law
    exact law
  · intro h reached
    exact ledger_componentCompilation_clean (setup := setup) (signal := signal) (bounds := bounds)
      (parameter := parameter) (utility := netOfInitialExit utility exit) (exit := fun _ => 0)
      (spec := spec) (intended := fun k =>
        setup.conditionInitial_assessment signal k (supported k) (inside k) intended)
      supported read common.native reader (fun _ _ _ => rfl) compiled
      (spec baseKey).game.evidenceService audit h reached
  · intro who source
    exact componentAssessment_source_belief_covered (setup := setup) (signal := signal)
      (bounds := bounds) (parameter := parameter) (utility := netOfInitialExit utility exit)
      (exit := fun _ => 0) (spec := spec) supported read common.native inside intended
      compiled source

end Vegas.SourceProgram.Setup
