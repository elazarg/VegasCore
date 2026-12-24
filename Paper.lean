module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.PublicationPolicy
public import Vegas.Source.Safety
public import Vegas.Game.IntendedNash
public import Vegas.Game.IntendedEquilibriumExistence
public import Vegas.Game.IntendedLedgerNash
public import Vegas.Game.OnePacket.Beliefs.SplicePoint
public import Vegas.Game.PrefixClientNash
public import Vegas.Game.SourcePrefixCorrespondence
public import Vegas.Game.IntendedSourceProfile
public import Vegas.Game.SourceProtocolNash
public import Vegas.Compile.EventGraphScheduling
public import Vegas.EventGraph.ExecutionOrder
public import Vegas.Game.EventCompilation
public import Interaction.DelayedEvidence
public import Vegas.Pending.CountReportObservation
public import Vegas.Pending.CountReportSelection
public import Vegas.Pending.GraphRefinement
public import Vegas.Game.SourceServiceFirstTurnCompletion
public import Vegas.Game.AsyncDeviationDistribution
public import Vegas.Game.UnrestrictedClientNash
public import Vegas.Game.FirstTurnOnPath
public import Vegas.Game.AsyncServiceRawNash
public import Vegas.Game.AsyncClientObservables
public import Vegas.Game.ProgramPaymentAsyncNash
public import Vegas.Game.InitialDrawExit
public import Vegas.Game.ClientCompiler
public import Vegas.Game.ClientAssessmentFidelity
public import Vegas.Game.PaymentPreservation
public import Vegas.Examples.WithholdingForfeit
public import Vegas.Examples.Coordination.Service
public import Vegas.Examples.Coordination.CompilerBudget
public import Vegas.Examples.OddsEvens.Rounds
public import Vegas.Examples.OddsEvens.ZeroDeposit
public import Vegas.Examples.OddsEvens.RawEquilibrium
public import Vegas.Examples.OddsEvens.ConcurrentNative
public import Vegas.Examples.Auction.BoundedAuctionService
public import Vegas.Examples.OddsEvens.FullSource
public import Vegas.Examples.Auction.CommitRevealAuction
public import Vegas.Examples.ConcurrentRevealOrderDistribution
public import Vegas.Examples.LateLeak
public import Vegas.Examples.LateOpeningLedger.Receipt
public import Vegas.Examples.LateOpeningLedger.Separation
public import Vegas.Examples.ArrivalIncentives
public import Vegas.Game.TwoPlayerSecurity
public import Vegas.Game.AdmittedDeviationReadout
public import Vegas.Game.PrefixClientDeferral
public import Vegas.Examples.Coordination.CoverageBudget
public import Vegas.Examples.CoalitionPrediction.Ledger
public import Vegas.Examples.OffPathAudit.AdaptiveClients
public import GameTheoryExtensions.Analysis.Protocol.FiniteEquilibrium
public import Vegas.Foundation.AlgebraicRow
public import GameTheoryExtensions.Analysis.ObservableEnforcement
public import GameTheoryExtensions.Analysis.Protocol.ObservableSanctionBound
public import GameTheoryExtensions.Analysis.Protocol.DisclosureObstruction
public import Vegas.Game.SharedSignalInitialExit
public import Vegas.Game.ObservedComponentEquilibrium
public import Vegas.Game.ConditionedAssessmentFidelity
public import Vegas.Examples.TwoGuests
public import Vegas.Examples.Auction.BoundedAuctionRoster
public import Vegas.Examples.CorrelatedInitialBits.Equilibrium
public import Vegas.Examples.CorrelatedInitialBits.Retry

@[expose] public section

/-! # Claims of the maintained paper

The definitions below name the observations, payoffs and execution laws used
in the claims. Each theorem has its complete statement and an adjacent guarded
check of its exact standard-axiom dependencies.
-/

noncomputable section

section SourceAndGraph

/-! # Source games, graph execution and the ordinary compiler

A source configuration retains typed cells, the public default history and the
players' own choices. The observation `sourceObserve who state` copies public data
and publication results unchanged. For a commitment or private-input cell it is
`some (state.get cell)` when `cell.owner = who`, and `none` otherwise. A decision
view also carries the public default history and that player's own-choice recall.

A guard is a list of clauses. An obligation retains one clause and references to
its subject and inputs. `Vegas.SourceProgram.Obligation.accepts` applies the decision
`Vegas.SourceClause.accepts` to their published results:
a failed subject or code-read input discharges the obligation; otherwise the
Boolean code of the clause must hold. This is publication safety, independently of
whether the binding was admitted or an owner chose to disclose.
-/


universe u

open Vegas Vegas.SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
open Interaction Vegas.EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Source

variable (setup : Setup (Player := Player) (L := L))

/-- A complete terminal source configuration, including its default record. -/
abbrev Vegas.Paper.TerminalConfig :=
  Config Player L setup.program.terminalCtx

open Vegas.Paper

/-- Every reveal owned by every player succeeded in the public result. -/
def Vegas.Paper.NoFailedReveals
    (terminal : TerminalConfig setup) : Prop :=
  ∀ who, setup.program.failedReveals who (setup.program.publicOutcome terminal) = 0

/-- The terminal revelation references determined by the source syntax. -/
abbrev Vegas.Paper.terminalRevelations :
    Revelations setup.program.terminalCtx :=
  setup.program.finalRevelations (Revelations.initial setup.context)

/-- A retained guard clause accepts the terminal published subject and inputs. -/
def Vegas.Paper.PublishedGuardAccepts
    (terminal : TerminalConfig setup) (obligation : Obligation setup.program.terminalCtx) : Prop :=
  obligation.accepts (terminalRevelations setup) terminal.state = true

/-- A terminal payoff lifted through the protocol's optional readout. -/
def Vegas.Paper.readoutPayoff
    (payoff : TerminalConfig setup → Player → ℝ) (state : setup.ProtocolState) (who : Player) : ℝ :=
  (setup.protocolReadout state).elim 0 (fun terminal => payoff terminal who)

/-- The joint observation of the terminal configuration and each player's payoff. -/
def Vegas.Paper.readoutAndPayoff
    (payoff : TerminalConfig setup → Player → ℝ) (state : setup.ProtocolState) :=
  (setup.protocolReadout state, readoutPayoff setup payoff state)

/-- A source instruction completes once; the extra step draws the initial state. -/
theorem Vegas.Paper.protocol_bounded (admission : CommitmentInterface setup.program) :
    (setup.executionProtocol admission).BoundedHorizon (setup.program.instructionCount + 1) :=
  setup.protocol_bounded admission

/-- info: 'Vegas.Paper.protocol_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.protocol_bounded

/-- Play over source histories has the written-order law, for every legal
protocol profile and every admitted source profile. -/
theorem Vegas.Paper.protocol_readout_distribution_eq [Finite Player]
    (admission : CommitmentInterface setup.program) :
    (∀ profile : Profile (setup.informationModel admission).behavioralSignature,
      ((setup.informationModel admission).runBehavioral profile
          (setup.program.instructionCount + 1)).map
          (fun final => setup.protocolReadout final.state) =
        (setup.run (setup.decodeBehavioralProfile admission profile)).map some) ∧
    (∀ (profile : BehavioralProfile setup.program)
      (permitted : ∀ who, (profile who).Admitted setup.program admission),
      ((setup.informationModel admission).runBehavioral
          (setup.encodeBehavioralProfile admission profile permitted)
          (setup.program.instructionCount + 1)).map
          (fun final => setup.protocolReadout final.state) =
        (setup.run profile).map some) :=
  setup.protocol_readout_distribution_eq admission

/-- info: 'Vegas.Paper.protocol_readout_distribution_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.protocol_readout_distribution_eq

theorem Vegas.Paper.intended_no_failed_reveals (wellFormed : setup.WellFormed)
    (history : setup.intendedProtocol.History) {terminal : TerminalConfig setup}
    (read : setup.protocolReadout history.state = some terminal) :
    NoFailedReveals setup terminal :=
  setup.intended_no_failed_reveals wellFormed history read

/-- info: 'Vegas.Paper.intended_no_failed_reveals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.intended_no_failed_reveals

/-- A game with finitely many histories has a sequential equilibrium. -/
theorem Vegas.Paper.intended_sequentialEquilibrium_exists [Finite Player]
    [Finite setup.intendedProtocol.History] {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) :
    ∃ assessment, setup.IntendedSequentialEquilibrium parameter utility assessment :=
  setup.exists_intendedSequentialEquilibrium parameter utility

/-- info: 'Vegas.Paper.intended_sequentialEquilibrium_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.intended_sequentialEquilibrium_exists

theorem Vegas.Paper.revealed {owner : Player} {payload : L.Ty} {name : VarId}
    (binding : HasVar setup.program.terminalCtx name (.commitment owner payload)) :
    (terminalRevelations setup binding).isRevealed = true :=
  setup.revealed binding

/-- info: 'Vegas.Paper.revealed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.revealed

theorem Vegas.Paper.terminal_guards_hold (profile : BehavioralProfile setup.program)
    (terminal : TerminalConfig setup) (supported : terminal ∈ (setup.run profile).support)
    (obligation : Obligation setup.program.terminalCtx)
    (retained : obligation ∈ setup.program.finalRegistry []) :
    PublishedGuardAccepts setup terminal obligation :=
  setup.terminal_guards_hold profile terminal supported obligation retained

/-- info: 'Vegas.Paper.terminal_guards_hold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.terminal_guards_hold

section Forfeits

variable [Finite Player] {Parameter : Type}
  (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)

/-- The original utility evaluated on the initial parameter and public source result. -/
def Vegas.Paper.sourcePayoff (terminal : TerminalConfig setup) : Player → ℝ :=
  utility (setup.parameterOutcome parameter terminal)

/-- The original utility minus the specified penalty for each failed reveal. -/
def Vegas.Paper.forfeitPayoff (forfeit : ℝ) (terminal : TerminalConfig setup) : Player → ℝ :=
  setup.program.forfeitUtility forfeit utility (setup.parameterOutcome parameter terminal)

variable (finite : setup.program.FiniteBindingTypes) [initialFinite : setup.FiniteInitialSupport]
  (wellFormed : setup.WellFormed) (forfeit : ℝ)

local notation "horizon" => setup.program.instructionCount + 1
local notation "base" => sourcePayoff setup parameter utility
local notation "penalized" => forfeitPayoff setup parameter utility forfeit

include finite wellFormed initialFinite in
/-- When defaults are unprofitable, a profile is an approximate Nash equilibrium of the game
exactly when its extension is one of the game with defaults, under every admission rule. -/
theorem Vegas.Paper.defaults_game_nash_iff (admission : CommitmentInterface setup.program)
    (unprofitable : setup.DefaultsUnprofitable admission parameter utility)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel admission).behavioralSignature)
    (agrees : (setup.intendedRestriction admission).ExtendsProfile intended target) (ε : ℝ) :
    IsεNash (setup.intendedModel.toBehavioralGameForm horizon)
        (fun final => readoutPayoff setup base final.state) ε intended ↔
      IsεNash ((setup.informationModel admission).toBehavioralGameForm horizon)
        (fun final => readoutPayoff setup base final.state) ε target :=
  setup.intended_isεNash_iff_of_defaultsUnprofitable admission finite wellFormed parameter utility
    unprofitable intended target agrees ε

/-- info: 'Vegas.Paper.defaults_game_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.defaults_game_nash_iff

include finite wellFormed initialFinite in
theorem Vegas.Paper.intended_forfeit_sequentialEquilibrium_preserved
    (admission : CommitmentInterface setup.program)
    (range : setup.TerminalPayoffSpread admission parameter utility forfeit)
    (intendedTerminates : setup.intendedProtocol.WellFoundedHistories)
    (sourceTerminates : (setup.executionProtocol admission).WellFoundedHistories)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : intended.IsSequentialEquilibrium setup.intended_decision_antichain
      intendedTerminates (fun who final => readoutPayoff setup base final.state who)) :
    ∃ target : (setup.informationModel admission).BehavioralAssessment,
      target.IsSequentialEquilibrium (setup.decision_antichain admission) sourceTerminates
        (fun who final => readoutPayoff setup penalized final.state who) ∧
      (setup.intendedRestriction admission).ExtendsProfile intended.strategy target.strategy ∧
      (∀ who site, target.belief who ((setup.intendedRestriction admission).site who site) =
        (intended.belief who site).map
          ((setup.intendedRestriction admission).informationHistory who site)) ∧
      (∀ final ∈ ((setup.informationModel admission).runBehavioralTerminalFrom sourceTerminates
          target.strategy (setup.executionProtocol admission).initHistory).support,
        ∀ terminal, setup.protocolReadout final.state = some terminal →
          NoFailedReveals setup terminal) ∧
      ((setup.informationModel admission).runBehavioralTerminalFrom sourceTerminates
          target.strategy (setup.executionProtocol admission).initHistory).map
          (fun final => readoutAndPayoff setup penalized final.state) =
        (setup.intendedModel.runBehavioralTerminalFrom intendedTerminates intended.strategy
          setup.intendedProtocol.initHistory).map
          (fun final => readoutAndPayoff setup base final.state) := by
  exact setup.intended_forfeit_sequentialEquilibrium_preserved admission finite wellFormed
    parameter utility forfeit range intendedTerminates sourceTerminates intended equilibrium

/-- info: 'Vegas.Paper.intended_forfeit_sequentialEquilibrium_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.intended_forfeit_sequentialEquilibrium_preserved

omit [Finite Player] initialFinite in
/-- Subtracting a forfeit that covers the range of the utilities makes failures unprofitable. -/
theorem Vegas.Paper.failures_unprofitable_of_forfeit
    (range : ∀ high low who, utility high who - utility low who ≤ forfeit) :
    setup.FailuresUnprofitable parameter (setup.program.forfeitUtility forfeit utility) :=
  setup.failuresUnprofitable_of_forfeit parameter range

/-- info: 'Vegas.Paper.failures_unprofitable_of_forfeit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.failures_unprofitable_of_forfeit

omit [Finite Player] initialFinite in
/-- When utility is the money received, an exit transfer no larger than the payouts of any outcome
without failed reveals makes failures unprofitable. -/
theorem Vegas.Paper.failures_unprofitable_of_exitTransfers
    (below : ∀ outcome, (∀ other, setup.program.failedReveals other outcome = 0) →
      ∀ who, (setup.exitTransfers who : ℝ) ≤ setup.program.publicTransfers outcome who) :
    setup.FailuresUnprofitable parameter (fun outcome who => setup.transfers outcome.2 who) :=
  setup.failuresUnprofitable_of_exitTransfers parameter below

/-- info: 'Vegas.Paper.failures_unprofitable_of_exitTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.failures_unprofitable_of_exitTransfers

omit [Finite Player] initialFinite in
/-- A fixed payoff after a failed reveal, no larger than any payoff without one, makes failures
unprofitable. -/
theorem Vegas.Paper.failures_unprofitable_of_exit (exit : Player → ℝ)
    (below : ∀ outcome, (∀ other, setup.program.failedReveals other outcome.2 = 0) →
      ∀ who, exit who ≤ utility outcome who) :
    setup.FailuresUnprofitable parameter (fun outcome who =>
      if setup.program.failedReveals who outcome.2 = 0 then utility outcome who else exit who) :=
  setup.failuresUnprofitable_of_exit parameter utility exit below

/-- info: 'Vegas.Paper.failures_unprofitable_of_exit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.failures_unprofitable_of_exit

omit [Finite Player] initialFinite in
include wellFormed in
/-- When failures are unprofitable in all outcomes, defaults are unprofitable in every play. -/
theorem Vegas.Paper.defaults_unprofitable_of_failures
    (admission : CommitmentInterface setup.program)
    (unprofitable : setup.FailuresUnprofitable parameter utility) :
    setup.DefaultsUnprofitable admission parameter utility :=
  unprofitable.defaultsUnprofitable setup wellFormed admission

/-- info: 'Vegas.Paper.defaults_unprofitable_of_failures' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.defaults_unprofitable_of_failures

local notation "forfeiture" => CommitmentInterface.forfeiture setup.program

local notation "relaxedDependencies" =>
  setup.dataflowGraph.bindingDependencies setup.revealDependencies

omit [Finite Player] initialFinite in
/-- The relaxed graph, which orders neither independent bindings nor independent reveals, is a
dependency choice. -/
theorem Vegas.Paper.relaxed_graph_dependency_choice :
    (setup.dataflowGraph.withDependencies relaxedDependencies).RevealRelaxedOrdered :=
  setup.informationGraph.relaxReveals.relaxBindings_revealRelaxedOrdered
    (setup.informationGraph.relaxReveals_revealRelaxedOrdered
      (toInformationGraph_barrierOrdered setup.program).revealRelaxedOrdered)

/-- info: 'Vegas.Paper.relaxed_graph_dependency_choice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.relaxed_graph_dependency_choice

section ConcurrentGraph

variable (deps : setup.dataflowGraph.Dependencies)
  (relaxed : (setup.dataflowGraph.withDependencies deps).RevealRelaxedOrdered)
  (intended : Profile setup.intendedModel.behavioralSignature)
  (target : Profile (setup.informationModel
    (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
  (agrees : (setup.intendedRestriction
    (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
  (disclosing : ∀ who, Disclosing setup.program
    (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program) target who))
  (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler)

local notation "clients" => compilePrescribedProfile setup.program deps
  (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program) target)
local notation "graphGame" => EventGraph.gameForm (setup.dataflowGraph.withDependencies deps)
  (setup.graphInputs deps) scheduler

include finite wellFormed initialFinite relaxed agrees disclosing in
/-- When failures are unprofitable, a profile is an approximate Nash equilibrium of the game
exactly when its translation is one of the graph game, for every dependency choice and public
scheduler and for the same payoffs. -/
theorem Vegas.Paper.concurrent_graph_nash_iff
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound)
    (unprofitable : setup.FailuresUnprofitable parameter utility) (ε : ℝ) :
    IsεNash (setup.intendedModel.toBehavioralGameForm horizon)
        (fun final => readoutPayoff setup base final.state) ε intended ↔
      IsεNash graphGame (setup.graphTerminalPayoff deps parameter utility) ε clients :=
  setup.compileIntendedExtension_isεNash_iff deps relaxed finite wellFormed parameter utility
    intended target agrees disclosing scheduler bounded unprofitable ε

/-- info: 'Vegas.Paper.concurrent_graph_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_graph_nash_iff

include finite wellFormed initialFinite relaxed agrees disclosing in
/-- An approximate Nash equilibrium of the graph game comes from one of the game, even when
failures are profitable. -/
theorem Vegas.Paper.nash_of_concurrent_graph (ε : ℝ)
    (equilibrium : IsεNash graphGame (setup.graphTerminalPayoff deps parameter utility) ε clients) :
    IsεNash (setup.intendedModel.toBehavioralGameForm horizon)
      (fun final => readoutPayoff setup base final.state) ε intended :=
  setup.isεNash_of_compileIntendedExtension deps relaxed finite wellFormed parameter utility
    intended target agrees disclosing scheduler ε equilibrium

/-- info: 'Vegas.Paper.nash_of_concurrent_graph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.nash_of_concurrent_graph

include wellFormed relaxed agrees disclosing in
omit initialFinite in
/-- The translation of every profile keeps its joint law of terminal configuration and payoffs,
and on its plays no player defaults and no reveal fails. -/
theorem Vegas.Paper.concurrent_graph_distribution :
    (∀ outcome ∈ ((graphGame).play clients).support,
      (setup.graphReadout deps outcome).defaulted = ∅ ∧
        NoFailedReveals setup (setup.graphReadout deps outcome)) ∧
      ((graphGame).play clients).map (fun outcome => (some (setup.graphReadout deps outcome),
          setup.graphTerminalPayoff deps parameter utility outcome)) =
        (setup.intendedModel.runBehavioral intended horizon).map
          (fun final => (setup.protocolReadout final.state,
            readoutPayoff setup base final.state)) :=
  ⟨setup.compileIntendedExtension_clean deps relaxed wellFormed intended target agrees disclosing
      scheduler,
    setup.compileIntendedExtension_payoff_distribution deps relaxed wellFormed parameter utility
      intended target agrees disclosing scheduler⟩

/-- info: 'Vegas.Paper.concurrent_graph_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_graph_distribution

end ConcurrentGraph

section ConcurrentLedger

variable (deps : setup.dataflowGraph.Dependencies)
  (relaxed : (serviceGraph setup deps).RevealRelaxedOrdered)
  (intended : Profile setup.intendedModel.behavioralSignature)
  (target : Profile (setup.informationModel
    (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
  (agrees : (setup.intendedRestriction
    (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
  (duration : (serviceGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player
    (WitnessedPacket (serviceGraph setup deps)))
  {ledgerHorizon turns : Nat}
  (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
  (bound : (serviceGraph setup deps).EventId → Nat)
  {delay : (serviceGraph setup deps).EventId → Nat}
  (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
    (serviceInitialDistribution setup deps) ledgerHorizon scheduler delay bound)
  (timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound)

/-- Play of the concurrent ledger under given ledger strategies. -/
abbrev Vegas.Paper.concurrentRun
    (players : Player → (serviceApplication setup deps duration leaks).Policy) :=
  (serviceApplication setup deps duration leaks).roundsFrom (serviceInitialDistribution setup deps)
    scheduler players ledgerHorizon

/-- The terminal configuration decoded from a play, with completions in program order. -/
abbrev Vegas.Paper.concurrentReadout
    (final : (serviceApplication setup deps duration leaks).Execution) :=
  serviceRankedReadout setup deps duration leaks
    ((serviceApplication setup deps duration leaks).finished final)

/-- The prefix clients of a profile, deciding at the turns that `timing` selects. -/
abbrev Vegas.Paper.concurrentClients (timing : TurnTiming setup turns deps) :=
  turnPolicy (serviceTimeouts setup deps duration) leaks bound turns timing
    (effectiveOpening (compilePrescribedProfile setup.program deps
      (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program) target)))

local notation "firstTurn" => firstTurnTiming setup turns deps
local notation "ledgerGame" => serviceGame setup deps duration leaks scheduler ledgerHorizon
local notation "ledgerPayoff" => setup.graphConfigPayoff deps parameter utility

include finite wellFormed initialFinite relaxed agrees contract timely in
/-- When failures are unprofitable, a profile is an approximate Nash equilibrium of the game
exactly when its prefix clients are one of the concurrent ledger game, against arbitrary ledger
strategies and for the same payoffs. -/
theorem Vegas.Paper.concurrent_ledger_nash_iff
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound)
    (unprofitable : setup.FailuresUnprofitable parameter utility) (ε : ℝ) :
    IsεNash (setup.intendedModel.toBehavioralGameForm horizon)
        (fun final => readoutPayoff setup base final.state) ε intended ↔
      IsεNash ledgerGame ledgerPayoff ε
        (concurrentClients setup deps target duration leaks bound firstTurn) :=
  native_compileIntendedExtension_isεNash_iff setup deps duration leaks scheduler bound contract
    relaxed wellFormed timely parameter utility intended target agrees finite bounded unprofitable
    turns ε

/-- info: 'Vegas.Paper.concurrent_ledger_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_ledger_nash_iff

include finite wellFormed initialFinite relaxed agrees contract timely in
/-- An approximate Nash equilibrium of prefix clients comes from one of the game, even when
failures are profitable. -/
theorem Vegas.Paper.nash_of_concurrent_ledger
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound) (ε : ℝ)
    (equilibrium : IsεNash ledgerGame ledgerPayoff ε
      (concurrentClients setup deps target duration leaks bound firstTurn)) :
    IsεNash (setup.intendedModel.toBehavioralGameForm horizon)
      (fun final => readoutPayoff setup base final.state) ε intended :=
  isεNash_of_native_compileIntendedExtension setup deps duration leaks scheduler bound contract
    relaxed wellFormed timely parameter utility intended target agrees finite bounded turns ε
    equilibrium

/-- info: 'Vegas.Paper.nash_of_concurrent_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.nash_of_concurrent_ledger

include wellFormed relaxed agrees contract timely in
omit initialFinite in
/-- The prefix clients of every profile keep its joint law of terminal configuration and payoffs,
and on their plays every event completes, no player defaults and no reveal fails. -/
theorem Vegas.Paper.concurrent_ledger_distribution :
    let run := concurrentRun setup deps duration leaks (ledgerHorizon := ledgerHorizon) scheduler
      (concurrentClients setup deps target duration leaks bound firstTurn)
    (∀ final ∈ run.support,
      final.application.config.cut.Terminal ∧ final.application.config.defaulted = ∅ ∧
        ∃ terminal, concurrentReadout setup deps duration leaks final = some terminal ∧
          NoFailedReveals setup terminal) ∧
      run.map (fun final =>
        (concurrentReadout setup deps duration leaks final,
          (ledgerPayoff) final.application.config)) =
        (setup.intendedModel.runBehavioral intended horizon).map
          (fun final => (setup.protocolReadout final.state,
            readoutPayoff setup base final.state)) :=
  native_compileIntendedExtension_payoff_distribution setup deps duration leaks scheduler bound
    contract relaxed wellFormed timely parameter utility intended target agrees turns

/-- info: 'Vegas.Paper.concurrent_ledger_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_ledger_distribution

include finite wellFormed initialFinite relaxed agrees contract timely in
/-- Prefix clients that defer satisfy both directions up to twice the deferral times the width
of the payoffs, and keep the joint law within the deferral in total variation. -/
theorem Vegas.Paper.concurrent_ledger_deferred
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound)
    (unprofitable : setup.FailuresUnprofitable parameter utility)
    (timing : TurnTiming setup turns deps) (low : Player → ℝ) (width : ℝ)
    (within : ∀ who config,
      (ledgerPayoff) config who ∈ Set.Icc (low who) (low who + width)) (ε : ℝ) :
    let deferring := concurrentClients setup deps target duration leaks bound timing
    let slack := (timing.deferralError + timing.deferralError) * width
    let gameNash := IsεNash (setup.intendedModel.toBehavioralGameForm horizon)
      (fun final => readoutPayoff setup base final.state)
    (gameNash ε intended → IsεNash ledgerGame ledgerPayoff (ε + slack) deferring) ∧
      (IsεNash ledgerGame ledgerPayoff ε deferring → gameNash (ε + slack) intended) ∧
      PMF.WithinTV timing.deferralError
        ((concurrentRun setup deps duration leaks (ledgerHorizon := ledgerHorizon) scheduler
          deferring).map fun final =>
          (concurrentReadout setup deps duration leaks final,
            (ledgerPayoff) final.application.config))
        ((setup.intendedModel.runBehavioral intended horizon).map
          fun final => (setup.protocolReadout final.state,
            readoutPayoff setup base final.state)) := by
  have both := native_compileIntendedExtension_isεNash_approximate setup deps duration leaks
    scheduler bound contract relaxed wellFormed timely parameter utility intended target agrees
    timing finite bounded low width within unprofitable ε
  exact ⟨both.1, both.2, native_compileIntendedExtension_payoff_withinTV setup deps duration leaks
    scheduler bound contract relaxed wellFormed timely parameter utility intended target agrees
    timing⟩

/-- info: 'Vegas.Paper.concurrent_ledger_deferred' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_ledger_deferred

end ConcurrentLedger

omit [Finite Player] initialFinite in
/-- Every intended profile has an extension that opens at every reveal. -/
theorem Vegas.Paper.exists_disclosing_extension
    (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature) :
    ∃ target : Profile (setup.informationModel admission).behavioralSignature,
      (setup.intendedRestriction admission).ExtendsProfile intended target ∧
        ∀ who, Disclosing setup.program (setup.decodeBehavioralProfile admission target who) :=
  setup.exists_disclosing_extension admission intended

/-- info: 'Vegas.Paper.exists_disclosing_extension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.exists_disclosing_extension

end Forfeits
end Source

/-! Complete graph event orders depend only on dependencies. The source-information
compiler additionally imposes the total source order. -/

section Graph

/-- Complete run orders, even at fixed strategies and inputs, are exactly the
topological orderings of the graph's dependencies. -/
theorem Vegas.Paper.event_orders_iff_topological (graph : EventGraph Player L)
    (events : List graph.EventId) (profile : graph.BehavioralProfile) (inputs : graph.Inputs) :
    (∃ (scheduler : graph.PublicScheduler) (final : graph.Config),
      final ∈ (graph.runPolicies scheduler profile inputs).support ∧
        final.history.map EventCompletion.event = events) ↔ graph.order.Topological events :=
  (EventGraph.topological_iff_supported_run events profile inputs).symm

/-- info: 'Vegas.Paper.event_orders_iff_topological' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.event_orders_iff_topological

/-- The same deterministic public scheduler forces a given topological order
for every behavioral profile and initial input. -/
theorem Vegas.Paper.topological_order_forced (graph : EventGraph Player L)
    (events : List graph.EventId) (topological : graph.order.Topological events) :
    ∀ (profile : graph.BehavioralProfile) (inputs : graph.Inputs),
      (graph.runPolicies (EventGraph.orderedScheduler events) profile inputs).map
          (fun config => config.history.map EventCompletion.event) = PMF.pure events :=
  EventGraph.runPolicies_orderedScheduler events topological

/-- info: 'Vegas.Paper.topological_order_forced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.topological_order_forced


variable {Γ : SourceCtx Player L} {openNames : Finset VarId}

/-! Every supported information graph run follows source instruction order
under every public scheduler.
Compiled profiles retain the complete source configuration law. Approximate Nash
equilibrium is preserved and reflected with the same error for every utility of
the public source outcome. -/

theorem Vegas.Paper.toInformationGraph_runs_follow_source_order
    (program : SourceProgram Player L Γ openNames) :
    let infoGraph := toInformationGraph program
    ∀ (scheduler : infoGraph.PublicScheduler) (profile : infoGraph.BehavioralProfile)
      (inputs : infoGraph.Inputs) (final : infoGraph.Config),
      final ∈ (infoGraph.runPolicies scheduler profile inputs).support →
        final.history.map (fun completion => completion.event.val) =
          List.range (eventCount program) :=
  Vegas.toInformationGraph_runs_follow_source_order program

/-- info: 'Vegas.Paper.toInformationGraph_runs_follow_source_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.toInformationGraph_runs_follow_source_order

theorem Vegas.Paper.scheduled_terminalConfig_distribution_eq
    (program : SourceProgram Player L Γ openNames) :
    let infoGraph := toInformationGraph program
    ∀ (scheduler : infoGraph.PublicScheduler) (profile : BehavioralProfile program)
      (state : State L Γ),
      let graphRun := infoGraph.terminalOutcomes scheduler (compileEventProfile program profile)
        (encodeInputs state)
      graphRun.map (terminalConfig program) = program.run profile state :=
  fun scheduler profile state =>
    Vegas.scheduled_terminalConfig_distribution_eq program scheduler profile state

/-- info: 'Vegas.Paper.scheduled_terminalConfig_distribution_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.scheduled_terminalConfig_distribution_eq

theorem Vegas.Paper.eventGame_approximate_nash_iff (setup : Setup (Player := Player) (L := L))
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (scheduler : setup.informationGraph.PublicScheduler)
    (utility : PublicOutcome setup.program → Player → ℝ)
    (ε : ℝ) (profile : BehavioralProfile setup.program) :
    IsεNash (setup.eventGame scheduler)
        (fun outcome who => utility (setup.eventPublicOutcome outcome) who)
        ε (compileEventProfile setup.program profile) ↔
      IsεNash setup.gameForm utility ε profile :=
  setup.eventGame_approximate_nash_iff finite scheduler utility ε profile

/-- info: 'Vegas.Paper.eventGame_approximate_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.eventGame_approximate_nash_iff

/-- Compilation also transports utilities of private terminal state under a public scheduler. -/
theorem Vegas.Paper.eventGame_private_readout_iff {Observation : Type}
    (setup : Setup (Player := Player) (L := L))
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (scheduler : setup.informationGraph.PublicScheduler)
    (read : Config Player L setup.program.terminalCtx → Observation)
    (utility : Observation → Player → ℝ) (ε : ℝ) (profile : BehavioralProfile setup.program) :
    IsεNash (setup.eventGame scheduler)
        (fun outcome who => utility (read (terminalConfig setup.program outcome)) who)
        ε (compileEventProfile setup.program profile) ↔
      IsεNash (setup.observedGameForm read) utility ε profile :=
  setup.observedEventGame_isεNash_iff finite scheduler read utility ε profile

/-- info: 'Vegas.Paper.eventGame_private_readout_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.eventGame_private_readout_iff

end Graph

/-! Relaxing independent reveals does not preserve unrestricted source profiles: in the
commit–reveal auction, a profile whose second reveal depends on the first published bid
has different terminal store laws under two public schedulers of the reveal-relaxed graph. -/

section RevealOrder

open Vegas.Examples.ConcurrentRevealOrderDistribution in
theorem Vegas.Paper.reveal_order_changes_store_distribution :
    let storeDistribution := fun scheduler : graph.PublicScheduler =>
      (graph.runPolicies scheduler compiled initial.inputs).map Vegas.EventGraph.Config.store
    storeDistribution bobFirstScheduler ≠ storeDistribution graph.canonicalScheduler :=
  Vegas.Examples.ConcurrentRevealOrderDistribution.terminal_store_distributions_differ

/-- info: 'Vegas.Paper.reveal_order_changes_store_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.reveal_order_changes_store_distribution

end RevealOrder

/-! A native protocol control exposes a graph configuration. Each raw transition
follows a finite graph path, and initialized histories retain graph reachability.
A service completion guarantee additionally makes every terminal field available. -/

section Runtime

variable {graph : EventGraph Player L}
variable (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

theorem Vegas.Paper.reactive_protocol_graph_refinement
    (inputs : PMF graph.Inputs) (horizon : ℕ)
    (scheduler : ((reactiveApplication timeouts) leaks).Scheduler) :
    let ledger := (reactiveApplication timeouts) leaks
    let initial := inputs.map EventGraphRuntime.State.initial
    let protocol := ledger.protocol initial horizon scheduler
    let configAt := fun control : ledger.Control => control.execution.application.config
    (∀ before after joint,
      some after ∈ (ledger.transition initial horizon scheduler (some before) joint).support →
        Relation.ReflTransGen EventGraph.Config.Step (configAt before) (configAt after)) ∧
    ∀ control, protocol.Trace (some control) →
      (∃ input ∈ inputs.support, (configAt control).Reachable input) ∧
      (CompletesPlay timeouts leaks initial horizon scheduler →
        protocol.terminal (some control) →
        (configAt control).cut.Terminal ∧ ∀ field, ((configAt control).store field).isSome) :=
  Vegas.EventGraphRuntime.reactive_protocol_graph_refinement timeouts leaks inputs horizon scheduler

/-- info: 'Vegas.Paper.reactive_protocol_graph_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.reactive_protocol_graph_refinement

/-- Reporting only the first observed violation per sender preserves the full
charge-vector law under batch capture and delivery and satisfies role coverage. -/
theorem Vegas.Paper.firstCountReports_audit
    (capture delivery : Set.Icc (0 : ℝ) 1) :
    let service := thinnedFirstCountReports (graph := graph) capture delivery
    CountEvidenceCoverage service (fun _ => capture.val) (fun _ => delivery.val) ∧
    (∀ seen who,
      (firstCountReports (graph := graph) seen).filter (fun item => item.2.sender == who) =
        (seen.find? (fun item => item.2.sender == who && !countPermits item.1 item.2)).toList) ∧
    ∀ traffic : List ((reactiveApplication timeouts) leaks).TrafficRecord,
      countAudit timeouts leaks service.sample traffic = countAudit timeouts leaks
        (EvidenceReportService.thinned capture delivery).sample traffic :=
  ⟨thinnedFirstCountReports_coverage capture delivery, filter_firstCountReports_sender,
    thinnedFirstCountReports_audit timeouts leaks capture delivery⟩

/-- info: 'Vegas.Paper.firstCountReports_audit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.firstCountReports_audit

/-- An authentic archive can certify forbidden packets by checking earlier sender serials. -/
theorem Vegas.Paper.observed_count_reports
    (network : MessageNetwork Player (WitnessedPacket graph))
    (unique : network.UniqueIds) (seen : List (Message Player (WitnessedPacket graph)))
    (authentic : seen ⊆ network.inputs) (message : Message Player (WitnessedPacket graph)) :
    message ∈ observedCountReports seen ↔
      message ∈ seen ∧
      (∀ n < message.id.2, (message.sender, n) ∈ seen.map Message.id) ∧
      countPermits network.inputs message = false :=
  mem_observedCountReports network unique seen authentic message

/-- info: 'Vegas.Paper.observed_count_reports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.observed_count_reports

/-- A complete sender stream suffices on every legal prefix. -/
theorem Vegas.Paper.sender_archive_report
    (initial : PMF (EventGraphRuntime.State graph)) (horizon : ℕ)
    (scheduler : ((reactiveApplication timeouts) leaks).Scheduler)
    (control : ((reactiveApplication timeouts) leaks).Control)
    (trace : (((reactiveApplication timeouts) leaks).protocol initial horizon scheduler).Trace
      (some control))
    (sender : Player) (seen : List (Message Player (WitnessedPacket graph)))
    (authentic : seen ⊆ control.execution.network.inputs)
    (complete : ∀ m ∈ control.execution.network.inputs, m.sender = sender → m ∈ seen) :
    ((observedCountReports seen).find? (fun m => m.sender == sender)).isSome ↔
      ∃ m ∈ control.execution.network.inputs, m.sender = sender ∧
        countPermits control.execution.network.inputs m = false :=
  observedCountReports_sender_history timeouts leaks initial horizon scheduler control trace
    sender seen authentic complete

/-- info: 'Vegas.Paper.sender_archive_report' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sender_archive_report

/-- The same observed binding packet has opposite count verdicts across two histories. -/
theorem Vegas.Paper.ambiguous_binding_report
    (sender : Player) (event : graph.EventId)
    (owned : bindingOwnedBy graph sender event = true) (raw : Raw L) :
    ∃ (message first prior : Message Player (WitnessedPacket graph)),
      message.id = (sender, 1) ∧ first.id = (sender, 0) ∧ prior.id = first.id ∧
      message.payload = ⟨.commitment event (sender, .prepared 0), none, some ⟨event⟩⟩ ∧
      first.payload.call = .malformed raw ∧ prior.payload = message.payload ∧
      countPermits [first, message] message = true ∧
      countPermits [prior, message] message = false :=
  binding_countVerdicts_differ sender event owned raw

/-- info: 'Vegas.Paper.ambiguous_binding_report' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.ambiguous_binding_report

/-- An authentic subarchive preserves a permitted event-bound opening precisely
when it contains an earlier matching commitment. -/
theorem Vegas.Paper.opening_report_predecessor
    (actual seen : List (Message Player (WitnessedPacket graph))) (authentic : seen ⊆ actual)
    (message : Message Player (WitnessedPacket graph)) (event binding : graph.EventId)
    (handle : Handle graph) (raw : Raw L) (call : message.payload.call = .opening event handle raw)
    (resolves : match nodeView graph event with
      | .resolve _ _ ref .. => ref.field = .inr binding
      | _ => False)
    (lawful : countPermits actual message = true) :
    countPermits seen message = true ↔ ∃ prior, EarlierOwnPacket seen message prior ∧
      prior.payload.call = .commitment binding handle :=
  opening_permitted_iff_commitment_observed actual seen authentic message event binding handle raw
    call resolves lawful

/-- info: 'Vegas.Paper.opening_report_predecessor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.opening_report_predecessor

/-- A forbidden submission can leave the entire passive observation unchanged. -/
theorem Vegas.Paper.unobserved_submission
    (sender observer : Player) (call : Payload graph) :
    let net : MessageNetwork Player (WitnessedPacket graph) := .empty
    let (message, after) := net.submit sender ⟨call, none, none⟩
    message ∈ after.inputs ∧ countPermits after.inputs message = false ∧
      after.observe observer = net.observe observer :=
  forbiddenSubmission_sameView sender observer call

/-- info: 'Vegas.Paper.unobserved_submission' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unobserved_submission

/-- Extending bounded inclusion to early watcher reports gives conditional delivery rate one. -/
theorem Vegas.Paper.protected_report_delivery
    (service : EvidenceReportService (CountEvidence graph)) (observationRate : Player → ℝ)
    (capture : ∀ actual who, actual ∈ countViolation who → observationRate who ≤
      ((service.observations actual).toOuterMeasure (countViolation who)).toReal)
    (inclusion : ∀ actual, ∀ seen ∈ (service.observations actual).support,
      ∀ reports ∈ (service.reports seen).support, ∀ item ∈ firstCountReports seen,
      ∃ report ∈ reports, report.evidence = item ∧
        report.includedAt ≤ report.submittedAt + service.window.inclusionBound) :
    CountEvidenceCoverage service observationRate (fun _ => 1) :=
  countEvidenceCoverage_of_bounded_report_delay service observationRate capture inclusion

/-- info: 'Vegas.Paper.protected_report_delivery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.protected_report_delivery

/-- With unrestricted inclusion delay, the sharp uniform collection bound is zero. -/
theorem Vegas.Paper.uniform_count_collection_bound
    (window : ChallengeWindow) (actual : List (CountEvidence graph)) (sender : Player)
    (bound : ℝ) :
    (∀ service : EvidenceReportService (CountEvidence graph), service.window = window →
      service.observations actual = PMF.pure actual →
      (∀ reports ∈ (service.reports actual).support,
        reports.map EvidenceReport.evidence = actual ∧ ∀ r ∈ reports, r.submittedAt = 0) →
      bound ≤ ((service.sample actual).toOuterMeasure (countViolation sender)).toReal) ↔
      bound ≤ 0 :=
  EvidenceReportService.uniform_collection_bound_iff window actual (countViolation sender)
    (by simp [countViolation]) bound

/-- info: 'Vegas.Paper.uniform_count_collection_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.uniform_count_collection_bound

end Runtime

/-! The ordinary physical compiler uses actual first-turn clients, including
silent omission and withholding followed by expiry. Its readout law records
the complete typed source state and public default history. The following law
quantifies over every observation of that joint result and every source profile.
`AsyncContract` requires bounded owner opportunities, protected inclusion of an
owner's sole submitted identifier, and completion on initialized legal terminal
histories. `AsyncTimely` requires `delay event + bound event < duration event`
for each owned event; both conditions concern the supplied scheduler and runtime. -/

section OrdinaryCompiler

open Vegas.Paper

theorem Vegas.Paper.sourceServiceClientPolicy_observation_distributions_eq
    {setup : Setup (Player := Player) (L := L)}
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon turns : ℕ} (scheduler : (application setup timeouts leaks).Scheduler)
    (delay bound : setup.informationGraph.EventId → ℕ)
    (contract : AsyncContract timeouts leaks (initialDistribution setup)
      horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (original : BehavioralProfile setup.program) {Outcome : Type u}
    (read : State L setup.program.terminalCtx × DefaultHistory Player → Outcome) :
    let ledger := application setup timeouts leaks
    let clients := serviceClientPolicy setup setup.informationDependencies timeouts.duration
      leaks bound turns (firstTurnTiming setup turns)
      (setup.program.normalizeDisclosureProfile original)
    let ledgerRun := ledger.roundsFrom (initialDistribution setup) scheduler clients horizon
    let readout := fun execution => sourceReadout setup timeouts leaks (ledger.finished execution)
    let observe := fun terminal : TerminalConfig setup => read (terminal.state, terminal.defaults)
    let clientDistribution := (ledgerRun.map readout).map (Option.map observe)
    let sourceDistribution := (setup.run original).map (fun terminal => some (observe terminal))
    let graphRun := (setup.informationGraph.canonicalGame
      (setup.initialDistribution.map setup.eventInputs)).play
        (compileEventProfile setup.program original)
    let graphDistribution :=
      graphRun.map (fun terminal => some (observe (terminalConfig setup.program terminal)))
    clientDistribution = sourceDistribution ∧ clientDistribution = graphDistribution := by
  intro ledger clients ledgerRun readout observe clientDistribution sourceDistribution
    graphRun graphDistribution
  refine ⟨?_, ?_⟩
  · simpa only [clientDistribution, sourceDistribution, ledgerRun, readout, observe, PMF.map_comp,
      Function.comp_def] using
      Vegas.sourceServiceClientPolicy_source_observation_distribution_eq timeouts leaks scheduler
        delay bound original
        contract timely read
  · simpa only [clientDistribution, graphDistribution, ledgerRun, readout, observe, graphRun,
      PMF.map_comp, Function.comp_def] using
      Vegas.sourceServiceClientPolicy_graph_observation_distribution_eq timeouts leaks scheduler
        delay bound original
        contract timely read

/-- info: 'Vegas.Paper.sourceServiceClientPolicy_observation_distributions_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sourceServiceClientPolicy_observation_distributions_eq

/-- Against the first-turn clients of an arbitrary source profile, one source
deviation against the original opponents matches every unilateral native deviation
in the joint law of typed cells and public defaults along the event boundaries, and
at termination. -/
theorem Vegas.Paper.sourceService_deviation_preserves_state_and_defaults [Fintype Player]
    (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (horizon : ℕ) (scheduler : (application setup timeouts leaks).Scheduler)
    (delay bound : setup.informationGraph.EventId → ℕ) (turns : ℕ)
    (contract : AsyncContract timeouts leaks (initialDistribution setup)
      horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (original : BehavioralProfile setup.program)
    (who : Player) (deviation : (application setup timeouts leaks).Policy) :
    let players := Function.update
      (serviceClientPolicy setup setup.informationDependencies timeouts.duration
        leaks bound turns (firstTurnTiming setup turns)
        (setup.program.normalizeDisclosureProfile original)) who deviation
    ∃ policy : BehavioralPolicy who setup.program,
      (∀ count, count ≤ eventCount setup.program →
        boundaryPath (graph := setup.dataflowGraph) timeouts leaks scheduler players
          (setup.initialDistribution.map setup.eventInputs) horizon count (fun i cfg =>
            (sourceServicePrefix? setup i cfg).map (ProtocolState.prefixReadout setup.program)) =
          setup.initialDistribution.bind fun initial =>
            observedPath (fun _ => ProtocolState.behavioralStateStep setup.program
                (Function.update original who policy))
              (fun _ point => some (ProtocolState.prefixReadout setup.program point)) 0 count
              (ProtocolState.entry setup.program (Config.initial initial))) ∧
      ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
        players horizon).map (fun execution =>
          (sourceReadout setup timeouts leaks
            ((application setup timeouts leaks).finished execution)).map
              (fun final => (final.state, final.defaults))) =
        (setup.run (Function.update original who policy)).map
          (fun final => some (final.state, final.defaults)) :=
  Vegas.asyncClientDeviation_path_and_readout_distributions_eq setup timeouts leaks horizon
    scheduler delay bound turns contract timely original who deviation

/-- info: 'Vegas.Paper.sourceService_deviation_preserves_state_and_defaults' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sourceService_deviation_preserves_state_and_defaults

/-- On the information graph, the full source interface and the native ledger
offer exactly the same laws of terminal typed cells and public defaults to a
single deviator facing compiled opponents. -/
theorem Vegas.Paper.unilateral_readout_range_eq
    (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon turns : Nat} (scheduler : (application setup timeouts leaks).Scheduler)
    (delay bound : setup.informationGraph.EventId → Nat)
    (contract : AsyncContract timeouts leaks (initialDistribution setup) horizon scheduler delay
      bound)
    (timely : AsyncTimely timeouts delay bound)
    (original : BehavioralProfile setup.program) (who : Player) :
    let clients := fun profile => serviceClientPolicy setup setup.informationDependencies
      timeouts.duration leaks bound turns (firstTurnTiming setup turns)
      (normalizeDisclosureProfile setup.program profile)
    let app := application setup timeouts leaks
    let target := fun (deviation : app.Policy) =>
      (app.roundsFrom (initialDistribution setup) scheduler
        (Function.update (clients original) who deviation) horizon).map fun execution =>
          (sourceReadout setup timeouts leaks (app.finished execution)).map
            (fun final => (final.state, final.defaults))
    let source := fun (replacement : BehavioralPolicy who setup.program) =>
      (setup.run (Function.update original who replacement)).map
        (fun final => some (final.state, final.defaults))
    Set.range target = Set.range source :=
  Vegas.asyncClientDeviation_readout_range_eq setup timeouts leaks scheduler delay bound contract
    timely original who

/-- info: 'Vegas.Paper.unilateral_readout_range_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unilateral_readout_range_eq

/-- With two players, whenever one runs its first-turn client, the law of typed cells and
public defaults is that of a full-interface source profile keeping its strategy. -/
theorem Vegas.Paper.twoPlayer_client_readout_distribution
    (setup : Setup (Player := Bool) (L := L))
    {duration : setup.informationGraph.EventId → Nat}
    (leaks : MessageNetwork.ObservationRule Bool (WitnessedPacket setup.informationGraph))
    {horizon : Nat} {scheduler : (application setup ⟨duration⟩ leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (contract : AsyncContract ⟨duration⟩ leaks (initialDistribution setup) horizon scheduler
      delay bound)
    (timely : AsyncTimely ⟨duration⟩ delay bound) (turns : Nat)
    (source : BehavioralProfile setup.program) (who : Bool)
    (players : Bool → (application setup ⟨duration⟩ leaks).Policy)
    (usesClient : players who = serviceClientPolicy setup setup.informationDependencies duration
      leaks bound turns (firstTurnTiming setup turns)
      (normalizeDisclosureProfile setup.program source) who) :
    ∃ matched : BehavioralProfile setup.program, matched who = source who ∧
      (((application setup ⟨duration⟩ leaks).roundsFrom (initialDistribution setup) scheduler
        players horizon).map fun e => (sourceReadout setup ⟨duration⟩ leaks
          ((application setup ⟨duration⟩ leaks).finished e)).map fun z => (z.state, z.defaults)) =
        (setup.run matched).map (fun z => some (z.state, z.defaults)) :=
  Vegas.twoPlayer_client_readout_distribution setup leaks contract timely turns source who players
    usesClient

/-- info: 'Vegas.Paper.twoPlayer_client_readout_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoPlayer_client_readout_distribution

end OrdinaryCompiler

end SourceAndGraph

section NativeNash

open Vegas Vegas.SourceProgram GameTheory GameTheory.Protocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Vegas.EventGraphRuntime

section Asynchronous
variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (service : AsyncServiceSpec Player L)
  (admission : CommitmentInterface service.setup.program)
  {Parameter : Type} (parameter : State L service.setup.context → Parameter)
  (utility : Parameter × PublicOutcome service.setup.program → Player → ℝ)
  (sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
    PMF (List (SettledEvidence service.setup service.setup.informationDependencies))) (deposit :
      Player → ℝ)

/-- The bounded raw ledger game, with every response admitted by the message bounds. -/
abbrev Vegas.Paper.ledgerModel :=
  service.rawMenu.information (serviceInitialDistribution service.setup
    service.setup.informationDependencies)
      service.horizon service.scheduler

open Vegas.Paper

/-- Source approximate Nash equilibrium for the declared terminal utility. -/
def Vegas.Paper.sourceNash (ε : ℝ)
    (source : Profile (service.sourceModel admission).behavioralSignature) : Prop :=
  IsεNash ((service.sourceModel admission).toBehavioralGameForm
      (service.setup.program.instructionCount + 1))
      (fun final => readoutPayoff service.setup
        (sourcePayoff service.setup parameter utility) final.state) ε source

/-- Intended approximate Nash equilibrium, before publication failures are admitted. -/
def Vegas.Paper.intendedNash (ε : ℝ)
    (intended : Profile service.setup.intendedModel.behavioralSignature) : Prop :=
  IsεNash (service.setup.intendedModel.toBehavioralGameForm
      (service.setup.program.instructionCount + 1))
      (fun final => readoutPayoff service.setup
        (sourcePayoff service.setup parameter utility) final.state) ε
    intended

/-- The actual evidence audit is applied to the terminal source utility. -/
def Vegas.Paper.ledgerSettlement :=
  TerminalAudit.settlement
      (serviceBaseUtility service.setup service.setup.informationDependencies service.duration
        service.leaks
        (fun terminal => utility (service.setup.parameterOutcome parameter terminal)))
      ((serviceAuditObservation (serviceTimeouts service.setup
        service.setup.informationDependencies service.duration))
        service.leaks)
      (serviceSourceAudit service.setup service.setup.informationDependencies service.duration
        service.leaks sample) deposit

/-- Audited utility on the native state, using the declared terminal payoff. -/
def Vegas.Paper.ledgerUtility :=
  TerminalAudit.utility
      (serviceBaseUtility service.setup service.setup.informationDependencies service.duration
        service.leaks
        (fun terminal => utility (service.setup.parameterOutcome parameter terminal)))
      ((serviceAuditObservation (serviceTimeouts service.setup
        service.setup.informationDependencies service.duration))
        service.leaks)
      (serviceSourceAudit service.setup service.setup.informationDependencies service.duration
        service.leaks sample) deposit

/-- Expected utility under the same audit and bounded raw ledger game. -/
def Vegas.Paper.ledgerNash (ε : ℝ)
    (profile : Profile (ledgerModel service).behavioralSignature) : Prop :=
  IsεNash (service.gameForm service.rawMenu)
      (fun final who => ledgerUtility service parameter utility sample deposit final.state who)
      ε profile

/-- Joint law of terminal cells, public defaults and realized audited payoffs. -/
def Vegas.Paper.ledgerJointDistribution
    (profile : Profile (ledgerModel service).behavioralSignature) :=
  (service.run service.rawMenu profile).bind fun final =>
      (ledgerSettlement service parameter utility sample deposit final.state).map fun payoffs =>
        ((serviceSourceReadout service.setup service.setup.informationDependencies service.duration
          service.leaks
          final.state).map (fun terminal => (terminal.state, terminal.defaults)), payoffs)

/-- The corresponding joint law of the intended game. -/
def Vegas.Paper.intendedJointDistribution
    (intended : Profile service.setup.intendedModel.behavioralSignature) :=
  (service.setup.intendedModel.runBehavioral intended
      (service.setup.program.instructionCount + 1)).map fun final =>
        ((service.setup.protocolReadout final.state).map
            (fun terminal => (terminal.state, terminal.defaults)),
          readoutPayoff service.setup (sourcePayoff service.setup parameter utility) final.state)

variable (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
  (nonnegative : ∀ who, 0 ≤ deposit who)

include authentic nonnegative

/-- Deferral changes the Nash error by at most twice the law error times the payoff range. -/
theorem Vegas.Paper.isεNash_rawClientProfile_approximate
    {turns : Nat} (timing : TurnTiming service.setup turns service.setup.informationDependencies)
    (low : Player → ℝ) (range : ℝ)
    (within : service.SettlementRange parameter utility sample deposit low (fun _ => range))
    (ε : ℝ) (source : Profile (service.sourceModel admission).behavioralSignature) :
    let clients := service.clientProfile admission service.rawMenu timing source
    (sourceNash service admission parameter utility ε source →
      ledgerNash service parameter utility sample deposit
        (ε + 2 * timing.deferralError * range) clients) ∧
    (ledgerNash service parameter utility sample deposit ε clients →
      sourceNash service admission parameter utility
        (ε + 2 * timing.deferralError * range) source) := by
  exact service.isεNash_rawClientProfile_approximate admission parameter utility
    sample authentic deposit nonnegative timing low range within ε source

/-- info: 'Vegas.Paper.isεNash_rawClientProfile_approximate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.isεNash_rawClientProfile_approximate

/-- Acting at the first opportunity preserves and reflects the same Nash error. -/
theorem Vegas.Paper.isεNash_firstTurnClientProfile_iff
    (turns : Nat)
    (ε : ℝ) (source : Profile (service.sourceModel admission).behavioralSignature) :
    ledgerNash service parameter utility sample deposit ε
      (service.clientProfile admission service.rawMenu
        (firstTurnTiming service.setup turns service.setup.informationDependencies) source) ↔
      sourceNash service admission parameter utility ε source := by
  exact service.isεNash_firstTurnClientProfile_iff admission parameter utility
    sample authentic deposit nonnegative turns ε source

/-- info: 'Vegas.Paper.isεNash_firstTurnClientProfile_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.isεNash_firstTurnClientProfile_iff

/-- First-turn Nash correspondence against all physical packet policies. -/
theorem Vegas.Paper.isεNash_physicalClients_iff (turns : Nat) (ε : ℝ)
    (source : Profile (service.sourceModel admission).behavioralSignature) :
    IsεNash service.physicalGame (ledgerUtility service parameter utility sample deposit)
      ε (service.physicalClients admission turns source) ↔
      sourceNash service admission parameter utility ε source :=
  service.isεNash_physicalClients_iff admission parameter utility sample authentic deposit
    nonnegative turns ε source

/-- info: 'Vegas.Paper.isεNash_physicalClients_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.isεNash_physicalClients_iff

omit authentic nonnegative in
/-- First-turn Nash correspondence without an auditor or a deposit. -/
theorem Vegas.Paper.unaudited_physicalClients_iff (turns : Nat) (ε : ℝ)
    (source : Profile (service.sourceModel admission).behavioralSignature) :
    IsεNash service.physicalGame (serviceBaseUtility service.setup
        service.setup.informationDependencies service.duration service.leaks
        (fun state => utility (service.setup.parameterOutcome parameter state)))
      ε (service.physicalClients admission turns source) ↔
      sourceNash service admission parameter utility ε source :=
  service.isεNash_unaudited_physicalClients_iff admission parameter utility turns ε source

/-- info: 'Vegas.Paper.unaudited_physicalClients_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unaudited_physicalClients_iff

omit authentic nonnegative [Fintype Player] in
/-- Under every admission rule, one native deviator and one admitted source deviator
attain the same joint laws of the initial parameter, public cells and defaults. -/
theorem Vegas.Paper.physical_deviation_parameterOutcome_range_eq [Finite Player] (turns : Nat)
    (source : Profile (service.sourceModel admission).behavioralSignature) (who : Player) :
    let clients := service.physicalClients admission turns
    let observe := service.setup.parameterOutcome parameter
    Set.range (fun deviation => (service.physicalGame.play
        (Profile.update (clients source) who deviation)).map fun state =>
        (sourceReadout service.setup ⟨service.duration⟩ service.leaks state).map observe) =
      Set.range (fun replacement => ((service.sourceModel admission).runBehavioral
        (Profile.update source who replacement) (instructionCount service.setup.program + 1)).map
          fun h => (service.setup.protocolReadout h.state).map observe) :=
  service.physical_deviation_parameterOutcome_range_eq admission parameter turns source who

/-- info: 'Vegas.Paper.physical_deviation_parameterOutcome_range_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.physical_deviation_parameterOutcome_range_eq

omit authentic nonnegative in
/-- In a two-player unaudited ledger with bounded readout payoffs, if each source strategy
secures its value and payoffs never sum above the two values, every native Nash equilibrium
pays both players their values. -/
theorem Vegas.Paper.twoPlayer_nash_value
    (pair : AsyncServiceSpec Bool L) (turns : Nat)
    (source : BehavioralProfile pair.setup.program)
    (pay : Option (State L pair.setup.program.terminalCtx × DefaultHistory Bool) → Bool → ℝ)
    (value : Bool → ℝ) (bound : ℝ) (bounded : ∀ z i, |pay z i| ≤ bound)
    (ceiling : ∀ z, pay z false + pay z true ≤ value false + value true)
    (secures : ∀ i (other : BehavioralProfile pair.setup.program), other i = source i →
      value i ≤ expect (pair.setup.run other) (fun t => pay (some (t.state, t.defaults)) i))
    (players : Profile pair.physicalGame.sig) :
    let read := fun state => (sourceReadout pair.setup ⟨pair.duration⟩ pair.leaks
      state).map fun z => (z.state, z.defaults)
    let payoff := fun state => pay (read state)
    IsεNash pair.physicalGame payoff 0 players →
      ∀ i, expect (pair.physicalGame.play players) (payoff · i) = value i :=
  pair.twoPlayer_nash_value turns source pay value bound bounded ceiling secures players

/-- info: 'Vegas.Paper.twoPlayer_nash_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoPlayer_nash_value

omit nonnegative

/-- Every profile retains its joint terminal observation law within the deferral error. -/
theorem Vegas.Paper.clientSettlementDistribution_withinTV
    {turns : Nat} (timing : TurnTiming service.setup turns service.setup.informationDependencies)
    (source : Profile (service.sourceModel admission).behavioralSignature)
    (terminalUtility : State L service.setup.program.terminalCtx × DefaultHistory Player →
      Player → ℝ) :
    PMF.WithinTV timing.deferralError
      (service.clientSettlementDistribution admission timing source sample terminalUtility deposit)
      (service.sourceSettlementDistribution admission source terminalUtility) := by
  exact service.clientSettlementDistribution_withinTV admission timing source sample authentic
    terminalUtility deposit

/-- info: 'Vegas.Paper.clientSettlementDistribution_withinTV' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.clientSettlementDistribution_withinTV

/-- Monetary clients preserve actual receipts jointly with typed cells and public defaults. -/
theorem Vegas.Paper.payment_firstTurnClientProfile_settlement_distribution_eq
    (turns : Nat) (source : Profile (service.sourceModel admission).behavioralSignature) :
    ((service.run service.rawMenu
      (service.clientProfile admission service.rawMenu
        (firstTurnTiming service.setup turns service.setup.informationDependencies) source)).bind
          fun final =>
        (service.paymentSettlement sample deposit final.state).map fun receipts =>
          ((serviceSourceReadout service.setup service.setup.informationDependencies
            service.duration service.leaks
            final.state).map (fun terminal => (terminal.state, terminal.defaults)), receipts)) =
      (service.setup.run (service.setup.decodeBehavioralProfile admission source)).map
        (fun terminal => (some (terminal.state, terminal.defaults),
          service.setup.transfers (service.setup.program.publicOutcome terminal))) := by
  exact service.payment_firstTurnClientProfile_settlement_distribution_eq admission sample authentic
    deposit turns source

/-- info: 'Vegas.Paper.payment_firstTurnClientProfile_settlement_distribution_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.payment_firstTurnClientProfile_settlement_distribution_eq

include nonnegative

section Intended
variable (wellFormed : service.setup.WellFormed)
  (unprofitable : service.setup.DefaultsUnprofitable admission parameter utility)
  (intended : Profile service.setup.intendedModel.behavioralSignature)
  (source : Profile (service.sourceModel admission).behavioralSignature)
  (agrees : (service.setup.intendedRestriction admission).ExtendsProfile intended source)

include agrees

include wellFormed unprofitable in
omit authentic nonnegative in
/-- When defaults are unprofitable, a profile is an approximate Nash equilibrium of the game
exactly when its clients are one of the ledger game with no deposits and no audit, against
arbitrary ledger strategies and for the same payoffs. -/
theorem Vegas.Paper.unaudited_ledger_nash_iff (turns : Nat) (ε : ℝ) :
    IsεNash service.physicalGame
        (serviceBaseUtility service.setup service.setup.informationDependencies service.duration
          service.leaks
          (fun terminal => utility (service.setup.parameterOutcome parameter terminal)))
        ε (service.physicalClients admission turns source) ↔
      intendedNash service parameter utility ε intended :=
  service.intended_unaudited_physicalClients_isεNash_iff admission wellFormed parameter utility
    unprofitable intended source agrees turns ε

/-- info: 'Vegas.Paper.unaudited_ledger_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unaudited_ledger_nash_iff

include wellFormed unprofitable in
/-- The same equivalence for settled payoffs, under an authentic audit and nonnegative deposits. -/
theorem Vegas.Paper.audited_ledger_nash_iff (turns : Nat) (ε : ℝ) :
    IsεNash service.physicalGame (ledgerUtility service parameter utility sample deposit) ε
        (service.physicalClients admission turns source) ↔
      intendedNash service parameter utility ε intended :=
  service.intended_physicalClients_isεNash_iff admission wellFormed parameter utility unprofitable
    sample authentic deposit nonnegative intended source agrees turns ε

/-- info: 'Vegas.Paper.audited_ledger_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.audited_ledger_nash_iff

include wellFormed unprofitable in
/-- The same equivalence when every ledger strategy is confined to the raw menu. -/
theorem Vegas.Paper.raw_menu_nash_iff (turns : Nat) (ε : ℝ) :
    ledgerNash service parameter utility sample deposit ε
        (service.clientProfile admission service.rawMenu
          (firstTurnTiming service.setup turns service.setup.informationDependencies) source) ↔
      intendedNash service parameter utility ε intended :=
  service.intended_firstTurnClientProfile_isεNash_iff admission wellFormed parameter utility
    unprofitable sample authentic deposit nonnegative intended source agrees turns ε

/-- info: 'Vegas.Paper.raw_menu_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.raw_menu_nash_iff

/-- An approximate Nash equilibrium of clients comes from one of the game, even when failures
are profitable. -/
theorem Vegas.Paper.nash_of_ledger_clients (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash service.physicalGame
      (ledgerUtility service parameter utility sample deposit) ε
      (service.physicalClients admission turns source)) :
    intendedNash service parameter utility ε intended :=
  service.intended_isεNash_of_physicalClients admission parameter utility sample authentic deposit
    nonnegative intended source agrees turns ε equilibrium

/-- info: 'Vegas.Paper.nash_of_ledger_clients' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.nash_of_ledger_clients

omit nonnegative in
/-- The clients of every profile keep its joint law of readout and settled payoffs. -/
theorem Vegas.Paper.ledger_clients_distribution (turns : Nat) :
    ledgerJointDistribution service parameter utility sample deposit
        (service.clientProfile admission service.rawMenu
          (firstTurnTiming service.setup turns service.setup.informationDependencies) source) =
      intendedJointDistribution service parameter utility intended :=
  service.intended_firstTurnClientProfile_distribution admission parameter utility sample authentic
    deposit intended source agrees turns

/-- info: 'Vegas.Paper.ledger_clients_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.ledger_clients_distribution

include wellFormed unprofitable in
/-- Clients that defer satisfy both directions up to twice the deferral times the width of the
settled payoffs, and keep the joint law within the deferral in total variation. -/
theorem Vegas.Paper.deferring_ledger_nash {turns : Nat}
    (timing : TurnTiming service.setup turns service.setup.informationDependencies)
    (low : Player → ℝ) (width : ℝ)
    (within : service.SettlementRange parameter utility sample deposit low (fun _ => width))
    (ε : ℝ) :
    let clients := service.clientProfile admission service.rawMenu timing source
    let slack := 2 * timing.deferralError * width
    (intendedNash service parameter utility ε intended →
        ledgerNash service parameter utility sample deposit (ε + slack) clients) ∧
      (ledgerNash service parameter utility sample deposit ε clients →
        intendedNash service parameter utility (ε + slack) intended) ∧
      PMF.WithinTV timing.deferralError
        (ledgerJointDistribution service parameter utility sample deposit clients)
        (intendedJointDistribution service parameter utility intended) := by
  have both := service.intended_rawClientProfile_isεNash_approximate admission wellFormed parameter
    utility unprofitable sample authentic deposit nonnegative intended source agrees timing low
    width within ε
  exact ⟨both.1, both.2, service.intended_rawClientProfile_withinTV admission parameter utility
    sample authentic deposit intended source agrees timing⟩

/-- info: 'Vegas.Paper.deferring_ledger_nash' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.deferring_ledger_nash

end Intended
end Asynchronous

end NativeNash

section PhysicalClients

/-! # Sequential compilation to bounded physical clients

`ClientSpec` packages the source, service, finite message alphabet, payoff bounds
and authentic evidence collection conditions. `ClientCompilation` retains the
selected raw assessment, its sequential equilibrium, absence of public defaults
and charges, and the joint complete source-configuration/settled-payoff law.
Its refinement certificate retains the intended strategy and actual replay
posterior at genuine source decisions. Every source history has an exact replay
preimage at every corresponding native site. The same retained native assessment
is sequentially rational, and matching continuations preserve complete normalized
histories jointly with actual settled payoffs through the audit and raw aliases.
-/


open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement

section ClientRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Parameter : Type} {parameter : Vegas.State L setup.context → Parameter}

local notation "app" => application setup timeouts leaks
local notation "Initial" => initialDistribution setup
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu timeouts leaks) Initial horizon scheduler
local notation "sourceFuel" => instructionCount setup.program + 1

section Equilibrium

variable {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {excludedPayoff : Player → ℝ}

/-- The actual bounded-menu ledger equilibrium with a parameter-dependent outside option.
Funding compares terminal payoffs after subtracting each initial draw's own outside option.
The original audit and deposit settle the unnormalized base payoffs. -/
theorem Vegas.Paper.intended_raw_sequentialEquilibrium_initialExit
    (exit : Parameter → Player → ℝ)
    (spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter
      (netOfInitialExit utility exit) (fun _ => 0))
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    let base := initialExitBase (timeouts := timeouts) (leaks := leaks) parameter utility exit
    let audit := (countAudit timeouts) leaks spec.game.evidenceService.sample
    ∃ compiled : ClientCompilation spec intended,
      compiled.assessment.IsSequentialEquilibrium
        ((raw).decisionInformationAntichain Initial horizon scheduler)
        ((raw).bounded Initial horizon scheduler).wellFoundedHistories
        (fun who final => TerminalAudit.utility base (app).stateTraffic audit spec.game.deposit
          final.state who) ∧
      ((raw).run Initial horizon scheduler compiled.assessment.strategy).bind (fun final =>
        (TerminalAudit.settlement base (app).stateTraffic audit spec.game.deposit final.state).map
          fun payoffs => (sourceReadout setup timeouts leaks final.state, payoffs)) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map (fun final =>
            let readout := setup.protocolReadout final.state
            (readout, fun who => readout.elim 0
              (fun result => utility (setup.parameterOutcome parameter result) who))) :=
  Vegas.intended_raw_sequentialEquilibrium_initialExit parameter utility exit spec
    intended equilibrium

/-- info: 'Vegas.Paper.intended_raw_sequentialEquilibrium_initialExit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.intended_raw_sequentialEquilibrium_initialExit

/-- Changing each player's utility origin preserves the payoff difference used to fund the audit. -/
theorem Vegas.Paper.funding_gap_add_constant
    (completes : CompletesPlay timeouts leaks Initial horizon scheduler)
    (constant : Player → ℝ)
    (compliant : ((bounds.onePacketMenu timeouts leaks).protocol Initial horizon scheduler).History)
    (deviating : ((raw).protocol Initial horizon scheduler).History)
    (hc : ((bounds.onePacketMenu timeouts leaks).protocol Initial horizon scheduler).terminal
      compliant.state)
    (hd : ((raw).protocol Initial horizon scheduler).terminal deviating.state) (who : Player) :
    let shifted := exclusionBase setup timeouts parameter (fun outcome i => utility outcome i +
      constant i) (fun i => excludedPayoff i + constant i) leaks
    let original := exclusionBase setup timeouts parameter utility excludedPayoff leaks
    shifted deviating.state who - shifted compliant.state who =
      original deviating.state who - original compliant.state who := by
  dsimp only
  rw [ClientSpec.terminal_base_add_constant completes constant _ deviating hd who,
    ClientSpec.terminal_base_add_constant completes constant _ compliant hc who]
  ring

/-- info: 'Vegas.Paper.funding_gap_add_constant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.funding_gap_add_constant

/-- In a two-player responder repair, the other player's matching observation
ensures that the original initial draw still supplies every initial cell. -/
theorem Vegas.Paper.two_player_repair_retains_draw [DecidableEq (CellTy Player L)]
    (players : Fintype.card Player ≤ 2) {who responder : Player} (different : responder ≠ who)
    {first other : Vegas.SourceProgram.ProtocolState setup.program}
    (sameView : Vegas.SourceProgram.ProtocolState.observe who setup.program first =
      Vegas.SourceProgram.ProtocolState.observe who setup.program other)
    {initial : Vegas.State L setup.context} (cells : InitialCellsAt initial first) :
    InitialCellsAt initial (Vegas.SourceProgram.ProtocolState.splicePoint setup.program
      responder first other) :=
  initialCellsAt_splicePoint_of_two_players players different sameView cells

/-- info: 'Vegas.Paper.two_player_repair_retains_draw' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.two_player_repair_retains_draw

section OnePacketPreservation

local notation "permittedMenu" => bounds.onePacketMenu timeouts leaks
local notation "permittedModel" => ReactiveApplication.ResponseMenu.information
  (bounds.onePacketMenu timeouts leaks) Initial horizon scheduler
local notation "exitBase" => exclusionBase setup timeouts parameter utility excludedPayoff leaks

/-- In the restricted game the service and source hypotheses suffice to realize the
selected assessment. This statement has no evidence service or deposit parameter. -/
theorem Vegas.Paper.intended_onePacket_preservation
    [Finite setup.intendedProtocol.History]
    [(app).FiniteNature Initial scheduler]
    (wellFormed : setup.WellFormed)
    (prior : SequentialPriorCondition setup timeouts leaks bounds horizon scheduler)
    {delay bound : setup.informationGraph.EventId → Nat}
    (contract : AsyncContract timeouts leaks Initial horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (below : ∀ (h : setup.intendedProtocol.History) terminal,
      setup.protocolReadout h.state = some terminal →
        ∀ who, excludedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (values : bounds.CoversOutputValues) (inputs : bounds.CoversInputValues)
    (slots : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    ∃ native : (permittedModel).BehavioralAssessment,
      OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler intended native ∧
      native.IsSequentialEquilibrium
        ((permittedMenu).decisionInformationAntichain Initial horizon scheduler)
        ((permittedMenu).bounded Initial horizon scheduler).wellFoundedHistories
        (fun who final => exitBase final.state who) ∧
      (∀ h ∈ ((permittedMenu).run Initial horizon scheduler native.strategy).support,
        ∀ control, h.state = some control → control.execution.application.config.defaulted = ∅) ∧
      ((permittedMenu).run Initial horizon scheduler native.strategy).map
          (readoutExclusion setup timeouts leaks bounds Initial horizon scheduler parameter
            utility excludedPayoff) =
        (setup.intendedModel.runBehavioral intended.strategy sourceFuel).map
          (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  obtain ⟨native, fidelity, rational, clean, law⟩ :=
    intended_onePacket_sequentialEquilibrium_preserved parameter utility excludedPayoff
      wellFormed prior contract.opportunity contract.inclusion contract.completes timely below
      intended equilibrium values inputs slots
  exact ⟨native, fidelity, (native.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((permittedMenu).bounded Initial horizon scheduler).wellFoundedHistories
    ((permittedMenu).bounded Initial horizon scheduler) _).2 rational, clean, law⟩

/-- info: 'Vegas.Paper.intended_onePacket_preservation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.intended_onePacket_preservation

/-- A funded audit lifts every equilibrium of the one-packet game. The joint law
retains the normalized terminal state and each player's actual settlement. -/
theorem Vegas.Paper.funded_onePacket_lift
    [(app).FiniteNature Initial scheduler]
    (service : EvidenceReportService (CountEvidence setup.informationGraph))
    (capture delivery deposit : Player → ℝ) (nonneg : ∀ who, 0 ≤ delivery who)
    (coverage : CountEvidenceCoverage service capture delivery)
    (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (funded : ∀ (h : ((permittedMenu).protocol Initial horizon scheduler).TerminalHistory)
      (r : ((raw).protocol Initial horizon scheduler).TerminalHistory) who,
      exitBase r.1.state who - exitBase h.1.state who ≤ capture who * delivery who * deposit who)
    (native : (permittedModel).BehavioralAssessment)
    (rational : native.IsSequentialEquilibrium
      ((permittedMenu).decisionInformationAntichain Initial horizon scheduler)
      ((permittedMenu).bounded Initial horizon scheduler).wellFoundedHistories
      (fun who final => exitBase final.state who)) :
    let audit := (countAudit timeouts) leaks service.sample
    let normalize := ((reactiveNormalization timeouts) leaks).state
    ∃ target : (model).BehavioralAssessment,
      bounds.ExtendsOnePacketAssessment timeouts leaks Initial horizon scheduler native target ∧
      target.IsSequentialEquilibrium ((raw).decisionInformationAntichain Initial horizon scheduler)
        ((raw).bounded Initial horizon scheduler).wellFoundedHistories
        (fun who h => TerminalAudit.utility exitBase (app).stateTraffic audit deposit h.state who) ∧
      (∀ h ∈ ((raw).run Initial horizon scheduler target.strategy).support, ∀ who,
        TerminalAudit.charge (app).stateTraffic audit h.state who = 0) ∧
      ((raw).run Initial horizon scheduler target.strategy).bind (fun h =>
        (TerminalAudit.settlement exitBase (app).stateTraffic audit deposit h.state).map
          (fun payoffs => (normalize h.state, payoffs))) =
        ((permittedMenu).run Initial horizon scheduler native.strategy).map (fun h =>
          (h.state, exitBase h.state)) := by
  obtain ⟨target, extends_, sequential, clean, _, joint⟩ :=
    bounds.onePacket_raw_sequentialEquilibrium timeouts leaks Initial horizon scheduler service
      capture delivery nonneg coverage (exitBase)
      (exclusionBase_normalization setup timeouts parameter utility excludedPayoff leaks)
      deposit deposit_nonnegative funded native rational
  exact ⟨target, extends_, (target.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((raw).bounded Initial horizon scheduler).wellFoundedHistories
    ((raw).bounded Initial horizon scheduler) _).2 sequential, clean, joint⟩

/-- info: 'Vegas.Paper.funded_onePacket_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.funded_onePacket_lift

end OnePacketPreservation

variable (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
    parameter utility excludedPayoff)
  (intended : setup.intendedModel.BehavioralAssessment)
  (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended)

include equilibrium in
theorem Vegas.Paper.intended_raw_sequentialEquilibrium_preserved :
    Nonempty (ClientCompilation spec intended) := by
  exact Vegas.intended_raw_sequentialEquilibrium_preserved spec intended equilibrium

/-- info: 'Vegas.Paper.intended_raw_sequentialEquilibrium_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.intended_raw_sequentialEquilibrium_preserved

theorem Vegas.Paper.compile_correct :
    let compiled := spec.compile intended equilibrium
    Nonempty (ClientAssessmentRefinement setup timeouts leaks bounds horizon scheduler
      intended compiled.assessment) ∧
    compiled.assessment.IsSequentialEquilibrium
      ((raw).decisionInformationAntichain Initial horizon scheduler)
      ((raw).bounded Initial horizon scheduler).wellFoundedHistories
      (fun who final => spec.game.payoff who final.state) ∧
    (∀ who, (raw).restrictPolicy Initial horizon scheduler who (compiled.clients who) =
      compiled.assessment.strategy who) ∧
    ((app).finish Initial horizon scheduler compiled.clients none).bind spec.game.observation =
      (setup.intendedModel.runBehavioral intended.strategy sourceFuel).map
        (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  exact spec.compile_correct intended equilibrium

/-- info: 'Vegas.Paper.compile_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.compile_correct

/-- With no pending delivery, the ledger clients ignore leaked fields and play
the compiled assessment's strategy at every raw decision history. -/
theorem Vegas.Paper.ledgerClients_ignore_leaked_fields_and_match_strategy
    (unobserved : leaks.DeliversNothing) :
    let compiled := spec.compile intended equilibrium
    (∀ who, ReactiveApplication.Policy.IgnoresLeakedFields app (compiled.ledgerClients who)) ∧
    (∀ (history : ((raw).protocol Initial horizon scheduler).History) who,
      (raw).restrictPolicy Initial horizon scheduler who (compiled.ledgerClients who)
        ((model).infoOf who history.trace) =
      compiled.assessment.strategy who ((model).infoOf who history.trace)) := by
  obtain ⟨_, _, ignores, agrees, _⟩ := spec.compile_ledger_correct intended equilibrium unobserved
  exact ⟨ignores, agrees⟩

/-- info: 'Vegas.Paper.ledgerClients_ignore_leaked_fields_and_match_strategy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.ledgerClients_ignore_leaked_fields_and_match_strategy

variable {spec intended} (compiled : ClientCompilation spec intended)

/-- The successful compilation and the first-turn policies induce the same initialized
history laws, up to normalization of raw aliases. -/
theorem Vegas.Paper.firstTurn_history_laws (turns : Nat) :
    let one := bounds.onePacketMenu timeouts leaks
    let first := firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon)
      (scheduler := scheduler) spec.bound turns intended.strategy
    let oneModel := one.information Initial horizon scheduler
    (∀ fuel, oneModel.runBehavioral first fuel =
      oneModel.runBehavioral compiled.refinement.native.strategy fuel) ∧
    ((raw).run Initial horizon scheduler compiled.assessment.strategy).map
        (((reactiveNormalization timeouts) leaks).history (raw)
          (bounds.rawMenu_recall timeouts leaks) Initial horizon scheduler) =
      (one.run Initial horizon scheduler first).map
        (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).history :=
  ⟨compiled.refinement.fidelity.firstTurn_run spec turns,
    compiled.refinement.normalized_run_firstTurn spec turns⟩

/-- info: 'Vegas.Paper.firstTurn_history_laws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.firstTurn_history_laws

/-- At matching raw sites, replay of the actual ledger belief has the supplied
source posterior, even at a later activation or a zero-probability site. -/
theorem Vegas.Paper.raw_belief_replay {who : Player}
    (source : setup.intendedModel.InformationSite who)
    (site : (onePacketModel setup timeouts leaks bounds Initial horizon
      scheduler).InformationSite who)
    (rawSite : (model).InformationSite who)
    (same : ((reactiveNormalization timeouts) leaks).site (raw)
      (bounds.rawMenu_recall timeouts leaks) Initial horizon scheduler who rawSite =
      (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).site who site)
    (projected : source.1 = projectView setup timeouts leaks who site.1)
    (forced : forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
      Initial horizon scheduler who site.1)
    {past : List (app).PlayerEntry} {view : (app).PlayerView}
    (shown : site.1 = some (past, view)) {event : setup.informationGraph.EventId}
    (ownTurn : view.application.publicView.ownTurn? who = some event) :
    (compiled.assessment.belief who rawSite).map (fun history =>
      rawIntendedHistory? setup timeouts leaks bounds horizon scheduler history.1) =
    (intended.belief who source).map (fun history => some history.1) :=
  compiled.raw_belief_replay source site rawSite same projected forced shown ownTurn

/-- info: 'Vegas.Paper.raw_belief_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.raw_belief_replay

/-- Physical continuations at represented clean source boundaries preserve
ordinary source utility jointly with the full source configuration, without
defaults, failed reveals or audit charges, including off-path boundaries. -/
theorem Vegas.Paper.clients_continuation
    (rank : Nat)
    (nativeStart : ((bounds.onePacketMenu timeouts leaks).protocol Initial horizon
      scheduler).History)
    (rawStart : ((raw).protocol Initial horizon scheduler).History)
    (same : ((reactiveNormalization timeouts) leaks).history (raw)
      (bounds.rawMenu_recall timeouts leaks) Initial horizon scheduler rawStart =
      (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).history nativeStart)
    (anchor : (app).Execution)
    (state : nativeStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon scheduler rank anchor)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank anchor.application.config = some point)
    (valid : ProtocolState.Intended setup.program point) :
    ((app).finish Initial horizon scheduler compiled.clients rawStart.state).bind
      spec.game.observation =
      (setup.continuationDistribution (setup.intendedOpeningProfile intended.strategy)
        (some point)).map
        (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal))) ∧
    ∀ outcome ∈ ((app).finish Initial horizon scheduler compiled.clients rawStart.state).support,
      ∃ (control : (app).Control) (terminal : Config Player L setup.program.terminalCtx),
        outcome = some control ∧
        sourceReadout setup timeouts leaks outcome = some terminal ∧
        control.execution.application.config.defaulted = ∅ ∧
        (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
        ∀ who, TerminalAudit.charge (app).stateTraffic
          ((countAudit timeouts) leaks spec.game.evidenceService.sample) outcome who = 0 :=
  compiled.clients_continuation_at_sourceBoundary rank nativeStart rawStart same anchor state
    boundary point decoded valid

/-- info: 'Vegas.Paper.clients_continuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.clients_continuation

theorem Vegas.Paper.clients_sequentiallyRational
    (who : Player) (site : (model).InformationSite who)
    (alternative : (app).Policy)
    (covered : (raw).Admissible Initial horizon scheduler who alternative) :
    expect ((compiled.assessment.belief who site).bind fun history =>
      (app).finish Initial horizon scheduler (Function.update compiled.clients who alternative)
        history.1.state) (spec.game.payoff who) ≤
    expect ((compiled.assessment.belief who site).bind fun history =>
      (app).finish Initial horizon scheduler compiled.clients history.1.state)
        (spec.game.payoff who) := by
  exact compiled.clients_sequentiallyRational who site alternative covered

/-- info: 'Vegas.Paper.clients_sequentiallyRational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.clients_sequentiallyRational

theorem Vegas.Paper.ledgerClients_sequentiallyRational
    (unobserved : leaks.DeliversNothing)
    (who : Player) (site : (model).InformationSite who)
    (alternative : (app).Policy)
    (covered : (raw).Admissible Initial horizon scheduler who alternative) :
    expect ((compiled.assessment.belief who site).bind fun history =>
      (app).finish Initial horizon scheduler
        (Function.update compiled.ledgerClients who alternative) history.1.state)
        (spec.game.payoff who) ≤
    expect ((compiled.assessment.belief who site).bind fun history =>
      (app).finish Initial horizon scheduler compiled.ledgerClients history.1.state)
        (spec.game.payoff who) := by
  exact compiled.ledgerClients_sequentiallyRational unobserved who site alternative covered

/-- info: 'Vegas.Paper.ledgerClients_sequentiallyRational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.ledgerClients_sequentiallyRational

end Equilibrium

/-- The joint law of original inputs, full typed outcome and actual audited cash
under a bounded raw policy profile. Observation, authentic evidence collection
and deposits are those of the client specification; public default uses the
setup's declared exit transfer. -/
def Vegas.Paper.rawProgramPaymentDistribution
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {excludedPayoff : Player → ℝ}
    (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
      parameter utility excludedPayoff)
    (profile : Profile (model).behavioralSignature) : PMF (TerminalObservation setup) :=
  ((raw).run Initial horizon scheduler profile).bind fun final =>
      spec.programPaymentObservation final.state

/-- The actual physical-client execution with the same audited cash observation. -/
def Vegas.Paper.physicalProgramPaymentDistribution
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {excludedPayoff : Player → ℝ}
    (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
      parameter utility excludedPayoff)
    (clients : Player → (app).Policy) : PMF (TerminalObservation setup) :=
  ((app).finish Initial horizon scheduler clients none).bind spec.programPaymentObservation

section Payments

variable (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (exitPayoff : Player → ℝ)

theorem Vegas.Paper.intended_raw_programPayments_preserved
    (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
      parameter utility exitPayoff)
    (intended : setup.intendedModel.BehavioralAssessment)
    (compiled : ClientCompilation spec intended) :
    Vegas.Paper.rawProgramPaymentDistribution spec compiled.assessment.strategy =
        setup.intendedPaymentDistribution intended ∧
      Vegas.Paper.physicalProgramPaymentDistribution spec compiled.clients =
        setup.intendedPaymentDistribution intended := by
  exact ⟨Vegas.intended_raw_programPayments_preserved setup timeouts leaks bounds horizon scheduler
      parameter utility exitPayoff spec intended compiled,
    compiled.clients_programPayments_preserved setup timeouts leaks bounds horizon scheduler
      parameter utility exitPayoff spec intended⟩

/-- info: 'Vegas.Paper.intended_raw_programPayments_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.intended_raw_programPayments_preserved

end Payments
end ClientRuntime

end PhysicalClients

section SharedInitialSignal

/-! # Conditioning on a privately shared initial signal

When every player can compute the same signal from its own initial observation,
the sequential compiler runs on each conditional game and the resulting
assessments combine into one ledger sequential equilibrium.
-/

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {Signal : Type*}
  {signal : Vegas.State L setup.context → Signal}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {scheduler : (application setup timeouts leaks).Scheduler} {horizon : Nat}
  {bounds : MessageBounds setup.informationGraph}
  {Parameter : Type} {parameter : Vegas.State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ} {exit : Player → ℝ}

local notation "raw" => bounds.rawMenu timeouts leaks
local notation "fullInitial" => Vegas.initialDistribution setup

variable (supported : ∀ key, key ∈ (setup.initialDistribution.map signal).support)
  (spec : ∀ key, ClientSpec (setup.conditionInitial signal key) timeouts leaks bounds horizon
    scheduler parameter utility exit)
  (intended : setup.intendedModel.BehavioralAssessment)
  (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended)
  (baseKey : Signal) (common : setup.SharesInitialSignal signal)

local notation "sharedReader" =>
  Setup.nativeInitialSignal (setup := setup) (timeouts := timeouts) (leaks := leaks) signal
local notation "sharedFibers" => fun key => common.sourceFiber key (supported key)
local notation "sharedAssessment" =>
  Setup.compiledComponentAssessment signal supported sharedFibers spec intended equilibrium
    baseKey sharedReader common.native

open Vegas.SourceProgram.Setup in
/-- A shared signal selects the compiler component. The outside option may still vary with
unobserved initial data within that component. The ledger uses one actual audit and deposit. -/
theorem Vegas.Paper.sharedSignal_sequentialEquilibrium_initialExit
    (outside : Parameter → Player → ℝ)
    (common : setup.SharesInitialSignal signal)
    (supported : ∀ key, key ∈ (setup.initialDistribution.map signal).support)
    (spec : ∀ key, ClientSpec (setup.conditionInitial signal key) timeouts leaks bounds horizon
      scheduler parameter (netOfInitialExit utility outside) (fun _ => 0))
    (baseKey : Signal)
    (audit : ∀ key, (spec key).game.evidenceService = (spec baseKey).game.evidenceService)
    (deposits : ∀ key, (spec key).game.deposit = (spec baseKey).game.deposit)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    let base := initialExitBase (timeouts := timeouts) (leaks := leaks) parameter utility outside
    let alarm := (countAudit timeouts) leaks (spec baseKey).game.evidenceService.sample
    ∃ A : ((raw).information fullInitial horizon scheduler).BehavioralAssessment,
      A.IsSequentialEquilibrium ((raw).decisionInformationAntichain fullInitial horizon scheduler)
        ((raw).bounded fullInitial horizon scheduler).wellFoundedHistories
        (fun who h => TerminalAudit.utility base (application setup timeouts leaks).stateTraffic
          alarm (spec baseKey).game.deposit h.state who) ∧
      (((raw).run fullInitial horizon scheduler A.strategy).bind fun h =>
        (TerminalAudit.settlement base (application setup timeouts leaks).stateTraffic alarm
          (spec baseKey).game.deposit h.state).map
          fun payoffs => (sourceReadout setup timeouts leaks h.state, payoffs)) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map (fun final =>
            let readout := setup.protocolReadout final.state
            (readout, fun who => readout.elim 0
              (fun result => utility (setup.parameterOutcome parameter result) who))) ∧
      (∀ h ∈ ((raw).run fullInitial horizon scheduler A.strategy).support,
        (∀ control, h.state = some control → control.execution.application.config.defaulted = ∅) ∧
        ∀ who, TerminalAudit.charge (application setup timeouts leaks).stateTraffic alarm
          h.state who = 0) ∧
      ∀ who (source : setup.intendedModel.InformationSite who),
        ∃ site : ((raw).information fullInitial horizon scheduler).InformationSite who,
          (A.belief who site).map
            (componentReplay supported (callbackSignal (setup := setup) (timeouts := timeouts)
              (leaks := leaks) baseKey (nativeInitialSignal signal)) common.native site) =
            (intended.belief who source).map (fun h => some h.1) :=
  common.preservesSequentialEquilibrium_initialExit supported spec baseKey audit deposits
    intended equilibrium

/-- info: 'Vegas.Paper.sharedSignal_sequentialEquilibrium_initialExit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sharedSignal_sequentialEquilibrium_initialExit

/-- If every player recovers the same signal from its own initial observation, and
each positive-probability conditional game meets the sequential compiler's
hypotheses under one service, audit and deposit, the compiled assessment is a
ledger sequential equilibrium with the exact joint law and clean supported play. -/
theorem Vegas.Paper.sharedSignal_sequentialEquilibrium_preserved
    (audit : ∀ key, (spec key).game.evidenceService = (spec baseKey).game.evidenceService)
    (deposits : ∀ key, (spec key).game.deposit = (spec baseKey).game.deposit) :
    (sharedAssessment).IsSequentialEquilibrium
      ((raw).decisionInformationAntichain fullInitial horizon scheduler)
      ((raw).bounded fullInitial horizon scheduler).wellFoundedHistories
      (fun who h => (spec baseKey).game.payoff who h.state) ∧
    (((raw).run fullInitial horizon scheduler (sharedAssessment).strategy).bind fun h =>
      (spec baseKey).game.observation h.state) =
      (setup.intendedModel.runBehavioral intended.strategy
        (instructionCount setup.program + 1)).map
        (intendedReadoutExclusion setup parameter utility exit) ∧
    ∀ h ∈ ((raw).run fullInitial horizon scheduler (sharedAssessment).strategy).support,
      (∀ control, h.state = some control →
        control.execution.application.config.defaulted = ∅) ∧
      ∀ who, TerminalAudit.charge (application setup timeouts leaks).stateTraffic
        ((countAudit timeouts) leaks (spec baseKey).game.evidenceService.sample)
        h.state who = 0 := by
  obtain ⟨se, outcome⟩ := Setup.compileComponent_sequentialEquilibrium signal supported
    sharedFibers spec intended equilibrium baseKey sharedReader common.native audit deposits
  exact ⟨se, outcome, Setup.compiledComponent_clean signal supported sharedFibers spec intended
    equilibrium baseKey sharedReader common.native audit⟩

/-- info: 'Vegas.Paper.sharedSignal_sequentialEquilibrium_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sharedSignal_sequentialEquilibrium_preserved

/-- Every intended information set, even one of zero probability, has a ledger
counterpart in that same assessment whose posterior replays to the intended one. -/
theorem Vegas.Paper.sharedSignal_belief_covered {who : Player}
    (source : setup.intendedModel.InformationSite who) :
    ∃ site : ((raw).information fullInitial horizon scheduler).InformationSite who,
      ((sharedAssessment).belief who site).map
        (Setup.componentReplay supported
          (Setup.callbackSignal (setup := setup) (timeouts := timeouts) (leaks := leaks)
            baseKey sharedReader) common.native site) =
      (intended.belief who source).map (fun h => some h.1) :=
  Setup.compiledComponent_source_belief_covered signal supported sharedFibers spec intended
    equilibrium baseKey sharedReader common.native source

/-- info: 'Vegas.Paper.sharedSignal_belief_covered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sharedSignal_belief_covered

/-- Physical continuations of the same assessment at represented clean source
boundaries, including off-path ones, preserve the full source configuration and
ordinary utility, without defaults, failed reveals or audit charges. -/
theorem Vegas.Paper.sharedSignal_continuation
    (audit : ∀ key, (spec key).game.evidenceService = (spec baseKey).game.evidenceService)
    (deposits : ∀ key, (spec key).game.deposit = (spec baseKey).game.deposit)
    (rank : Nat)
    (nativeStart : ((bounds.onePacketMenu timeouts leaks).protocol fullInitial horizon
      scheduler).History)
    (rawStart : ((raw).protocol fullInitial horizon scheduler).History)
    (same : ((reactiveNormalization timeouts) leaks).history (raw)
      (bounds.rawMenu_recall timeouts leaks) fullInitial horizon scheduler rawStart =
      (bounds.onePacketRestriction timeouts leaks fullInitial horizon scheduler).history
        nativeStart)
    (anchor : (application setup timeouts leaks).Execution)
    (state : nativeStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon scheduler rank anchor)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank anchor.application.config = some point)
    (valid : ProtocolState.Intended setup.program point) :
    let clients := (raw).decodeProfile fullInitial horizon scheduler (sharedAssessment).strategy
    let continuation := (application setup timeouts leaks).finish fullInitial horizon scheduler
      clients rawStart.state
    continuation.bind (spec baseKey).game.observation =
      (setup.continuationDistribution (setup.intendedOpeningProfile intended.strategy)
        (some point)).map
        (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal))) ∧
    ∀ final ∈ continuation.support,
      ∃ (control : (application setup timeouts leaks).Control)
        (terminal : Config Player L setup.program.terminalCtx),
        final = some control ∧
        sourceReadout setup timeouts leaks final = some terminal ∧
        control.execution.application.config.defaulted = ∅ ∧
        (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
        ∀ who, TerminalAudit.charge (application setup timeouts leaks).stateTraffic
          ((countAudit timeouts) leaks (spec baseKey).game.evidenceService.sample) final who = 0 :=
  Setup.compiledComponent_continuation_at_globalSourceBoundary signal supported sharedFibers spec
    intended equilibrium baseKey sharedReader common.native audit deposits rank nativeStart
    rawStart same anchor state boundary point decoded valid

/-- info: 'Vegas.Paper.sharedSignal_continuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sharedSignal_continuation

end SharedInitialSignal

section ConcreteInstances

open Vegas Vegas.SourceProgram GameTheory GameTheory.Protocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Vegas.EventGraphRuntime

section ConcreteService
open Vegas.Examples

/-- The concrete periodic builder supplies its declared opportunity, inclusion
and completion guarantees on every initialized legal history. -/
theorem Vegas.Paper.oddsEvens_asyncContract :
    AsyncContract OddsEvensService.timeouts OddsEvensService.leaks OddsEvensService.initial
      OddsEvensService.horizon OddsEvensService.scheduler (fun _ => 3) (fun _ => 2) :=
  Vegas.Examples.OddsEvensService.contract

/-- info: 'Vegas.Paper.oddsEvens_asyncContract' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_asyncContract

/-- Reaction three and inclusion two fit within every six-tick deadline. -/
theorem Vegas.Paper.oddsEvens_asyncTimely :
    AsyncTimely OddsEvensService.timeouts (fun _ => 3) (fun _ => 2) :=
  PeriodicService.timely (graph := OddsEvens.compiled)

/-- info: 'Vegas.Paper.oddsEvens_asyncTimely' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_asyncTimely

end ConcreteService

section ConcurrentOddsEvens

open Vegas Vegas.SourceProgram Vegas.EventGraph Vegas.EventGraphRuntime Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability
open Vegas.Examples.OddsEvens Vegas.Examples.OddsEvensConcurrent

/-- The concrete graph permits both bindings and, after them, both revelations. -/
theorem Vegas.Paper.oddsEvens_concurrent_geometry :
    {0, 1} ⊆ initial.cut.enabled ∧
    ∀ evenBit oddBit : Bool,
      Config.Reachable initial.inputs (bothBound evenBit oddBit) ∧
        {2, 3} ⊆ (bothBound evenBit oddBit).cut.enabled := by
  exact ⟨bindings_enabled_initial, fun evenBit oddBit =>
    ⟨bothBound_reachable evenBit oddBit, reveals_enabled_after_bindings evenBit oddBit⟩⟩

/-- info: 'Vegas.Paper.oddsEvens_concurrent_geometry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_concurrent_geometry

/-- The declared payouts of Odds-Evens make failures unprofitable. -/
theorem Vegas.Paper.oddsEvens_failures_unprofitable :
    setup.FailuresUnprofitable (fun _ => ()) sourceUtility :=
  failures_unprofitable

/-- info: 'Vegas.Paper.oddsEvens_failures_unprofitable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_failures_unprofitable

/-- Every public scheduler preserves the fair graph equilibrium and its full joint law. -/
theorem Vegas.Paper.oddsEvens_concurrent_graph (scheduler : graph.PublicScheduler) :
    IsεNash (graph.gameForm (setup.graphInputs dependencies) scheduler)
      (setup.graphTerminalPayoff dependencies (fun _ => ()) sourceUtility) 0 graphClients ∧
    (∀ outcome ∈ ((graph.gameForm (setup.graphInputs dependencies) scheduler).play
        graphClients).support,
      (setup.graphReadout dependencies outcome).defaulted = ∅ ∧
        ∀ who, failedReveals program who
          (publicOutcome program (setup.graphReadout dependencies outcome)) = 0) ∧
    (((graph.gameForm (setup.graphInputs dependencies) scheduler).play graphClients).map
      (fun outcome => (some (setup.graphReadout dependencies outcome),
        setup.graphTerminalPayoff dependencies (fun _ => ()) sourceUtility outcome))) =
      uniformJointDistribution ∧
    ∀ who, expect ((graph.gameForm (setup.graphInputs dependencies) scheduler).play graphClients)
      (fun outcome => setup.graphTerminalPayoff dependencies (fun _ => ()) sourceUtility
        outcome who) = 100 :=
  graph_equilibrium scheduler

/-- info: 'Vegas.Paper.oddsEvens_concurrent_graph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_concurrent_graph

/-- The concrete periodic ledger preserves fair play against arbitrary raw deviations. -/
theorem Vegas.Paper.oddsEvens_concurrent_ledger :
    let app := serviceApplication setup dependencies serviceDuration leaks
    let native := app.roundsFrom (serviceInitialDistribution setup dependencies) serviceScheduler
      clients serviceHorizon
    IsεNash (serviceGame setup dependencies serviceDuration leaks serviceScheduler serviceHorizon)
      (setup.graphConfigPayoff dependencies (fun _ => ()) sourceUtility) 0 clients ∧
    (∀ final ∈ native.support,
      final.application.config.cut.Terminal ∧ final.application.config.defaulted = ∅ ∧
        ∃ terminal,
          serviceRankedReadout setup dependencies serviceDuration leaks (app.finished final) =
            some terminal ∧ ∀ who,
              failedReveals program who (publicOutcome program terminal) = 0) ∧
    native.map (fun final =>
      (serviceRankedReadout setup dependencies serviceDuration leaks (app.finished final),
        setup.graphConfigPayoff dependencies (fun _ => ()) sourceUtility
          final.application.config)) = uniformJointDistribution ∧
    ∀ who, expect native (fun final => setup.graphConfigPayoff dependencies (fun _ => ())
      sourceUtility final.application.config who) = 100 :=
  native_equilibrium

/-- info: 'Vegas.Paper.oddsEvens_concurrent_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_concurrent_ledger

/-- The total and relaxed dependency depths of the four-event game. -/
theorem Vegas.Paper.oddsEvens_dependency_rounds :
    (∀ rounds, compiled.order.FitsRounds rounds ↔ 4 ≤ rounds) ∧
      graph.order.FitsRounds 2 ∧
      ¬ graph.order.FitsRounds 1 :=
  dependency_rounds

/-- info: 'Vegas.Paper.oddsEvens_dependency_rounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_dependency_rounds

/-- The declared reads of the four-event game order each reveal after its own binding only. -/
theorem Vegas.Paper.oddsEvens_dataflow :
    ∀ event prior : Fin 4, (show setup.dataflowGraph.EventId from prior) ∈
        setup.dataflowGraph.order.predecessors event ↔
      (prior.val, event.val) ∈ [(0, 2), (1, 3)] := by
  have table : ∀ event prior : Fin 4,
      decide ((show setup.dataflowGraph.EventId from prior) ∈
          setup.dataflowGraph.order.predecessors event) =
        decide ((prior.val, event.val) ∈ [(0, 2), (1, 3)]) := by decide
  exact fun event prior => decide_eq_decide.1 (table event prior)

/-- info: 'Vegas.Paper.oddsEvens_dataflow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_dataflow

end ConcurrentOddsEvens

section TwoGuests

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
open Vegas.Examples.TwoGuests

/-- The declared reads of the twelve events. The binding of the open door reads nothing, its reveal
reads both picks, and the reveal of the car reads the car and the open door. -/
theorem Vegas.Paper.twoGuests_dataflow (prior event : dataflow.EventId) :
    prior ∈ dataflow.order.predecessors event ↔
      prior.val ∈ (![[], [], [], [1], [2], [], [3, 4, 5], [], [], [6, 7], [6, 8], [0, 6]] :
        Fin 12 → List Nat) event :=
  dataflow_predecessors prior event

/-- info: 'Vegas.Paper.twoGuests_dataflow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoGuests_dataflow

/-- In the relaxed graph an event waits for exactly the events of the earlier layers. -/
theorem Vegas.Paper.twoGuests_layers (prior event : relaxed.EventId) :
    Relation.TransGen (fun prior event => prior ∈ relaxed.order.predecessors event) prior event ↔
      (![0, 0, 0, 1, 1, 2, 3, 4, 4, 5, 5, 5] : Fin 12 → Fin 6) prior <
        (![0, 0, 0, 1, 1, 2, 3, 4, 4, 5, 5, 5] : Fin 12 → Fin 6) event :=
  relaxed_waits_iff prior event

/-- info: 'Vegas.Paper.twoGuests_layers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoGuests_layers

/-- Source order needs twelve rounds and the relaxed graph six. -/
theorem Vegas.Paper.twoGuests_rounds (rounds : Nat) :
    (sourceOrder.order.FitsRounds rounds ↔ 12 ≤ rounds) ∧
      (relaxed.order.FitsRounds rounds ↔ 6 ≤ rounds) :=
  dependency_rounds rounds

/-- info: 'Vegas.Paper.twoGuests_rounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoGuests_rounds

/-- With four doors every guard stays satisfiable; with three doors the host can be stuck. -/
theorem Vegas.Paper.twoGuests_wellFormed :
    (Examples.TwoGuests.setup 3).WellFormed ∧ ¬ (Examples.TwoGuests.setup 2).WellFormed :=
  ⟨wellFormed, three_doors_not_wellFormed⟩

/-- info: 'Vegas.Paper.twoGuests_wellFormed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoGuests_wellFormed

/-- The host hides the car behind door zero, the guests pick doors one and two, and the host opens
either the door of the car or Bob's. The first is published and the reveal of the car then fails;
the second fails at once. Either way the host defaults, and Bob is paid even when Ann withheld her
pick. The four results are those of the open door, Ann's and Bob's final doors, and the car. -/
theorem Vegas.Paper.twoGuests_violation (annReveals : Bool) (opened : Fin 4)
    (wrong : opened = 0 ∨ opened = 2) :
    ((program 3).run (violation annReveals opened) (Env.empty (CellVal simpleExpr))).map
        (fun final =>
          let outcome := (program 3).publicOutcome final
          (outcome.defaulted,
            (outcome.values.get (.there (.there (.there .here))),
              outcome.values.get (.there (.there .here)),
              outcome.values.get (.there .here), outcome.values.get .here),
            fun who => utility ((), outcome) who)) =
      PMF.pure (if annReveals then {.host} else {.ann, .host},
        (if opened = 0 then .success (at_ 0) else .failure,
          if annReveals then .success (at_ 1) else .failure, .success (at_ 2), .failure),
        fun who => match who with
          | .host => 0
          | .ann => if annReveals then 100 else 0
          | .bob => 100) :=
  violation_outcome annReveals opened wrong

/-- info: 'Vegas.Paper.twoGuests_violation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoGuests_violation

/-- The intended game has a sequential equilibrium. For each one, the compiled clients are a Nash
equilibrium of the ledger for the money received, with no forfeit and the intended joint law, on
the relaxed graph under every builder
that meets the timing contract, and in source order under one concrete builder. -/
theorem Vegas.Paper.twoGuests_preserved :
    (∃ intended, (Examples.TwoGuests.setup 3).IntendedSequentialEquilibrium (fun _ => ())
      utility intended) ∧
    ∀ intended, (Examples.TwoGuests.setup 3).IntendedSequentialEquilibrium (fun _ => ())
        utility intended →
      (∀ (duration : relaxed.EventId → Nat)
          (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket relaxed))
          (horizon : Nat)
          (scheduler : (serviceApplication (Examples.TwoGuests.setup 3)
            Examples.TwoGuests.dependencies duration leaks).Scheduler)
          (delay bound : relaxed.EventId → Nat),
        AsyncContract (serviceTimeouts (Examples.TwoGuests.setup 3)
            Examples.TwoGuests.dependencies duration) leaks
          (serviceInitialDistribution (Examples.TwoGuests.setup 3)
            Examples.TwoGuests.dependencies) horizon scheduler delay bound →
        AsyncTimely (serviceTimeouts (Examples.TwoGuests.setup 3)
          Examples.TwoGuests.dependencies duration) delay bound →
        Preserved Examples.TwoGuests.dependencies duration leaks horizon scheduler bound
          intended.strategy) ∧
      ∀ (leaks : MessageNetwork.ObservationRule Player
            (WitnessedPacket (Examples.TwoGuests.setup 3).informationGraph))
          (network : (NetworkPolicy
            (rosterTimeouts (Examples.TwoGuests.setup 3).dataflowGraph)) leaks),
        Preserved (Examples.TwoGuests.setup 3).informationDependencies
          (fun event => event.val + 1) leaks rosterHorizon (rosterBuilder leaks network)
          (fun _ => 0) intended.strategy := by
  refine ⟨(Examples.TwoGuests.setup 3).exists_intendedSequentialEquilibrium _ _,
    fun intended equilibrium => ⟨?_, fun leaks network =>
      preserved_by_roster leaks network equilibrium⟩⟩
  intro duration leaks horizon scheduler delay bound contract timely
  exact preserved_of_contract Examples.TwoGuests.dependencies
    (sourceOrder.relaxReveals.relaxBindings_revealRelaxedOrdered
      (sourceOrder.relaxReveals_revealRelaxedOrdered
        (toInformationGraph_barrierOrdered (program 3)).revealRelaxedOrdered))
    duration leaks contract timely equilibrium

/-- info: 'Vegas.Paper.twoGuests_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoGuests_preserved

end TwoGuests

section FairLedger
open Vegas.Examples
local notation "fairMenu" => OddsEvens.bounds.rawMenu OddsEvensService.timeouts
    OddsEvensService.leaks
local notation "fairModel" => ReactiveApplication.ResponseMenu.information
  (OddsEvens.bounds.rawMenu OddsEvensService.timeouts OddsEvensService.leaks)
  OddsEvensService.initial
  OddsEvensService.horizon OddsEvensService.scheduler
local notation "fairSpec" => OddsEvensRaw.specification

/-- Actual bounded-ledger execution of the concrete fair-game client profile. -/
def Vegas.Paper.fairLedgerRun (profile : Profile (fairModel).behavioralSignature) :=
  (fairMenu).run OddsEvensService.initial OddsEvensService.horizon
    OddsEvensService.scheduler profile

/-- The concrete fair game's joint source-configuration and audited payoff law. -/
def Vegas.Paper.fairLedgerJointDistribution (profile : Profile (fairModel).behavioralSignature) :=
  (Vegas.Paper.fairLedgerRun profile).bind fun final =>
      ((fairSpec).game.settlement final.state).map fun payoffs =>
        (sourceReadout OddsEvens.setup OddsEvensService.timeouts
          OddsEvensService.leaks final.state, payoffs)

/-- A fair ledger equilibrium has no defaults or charges and retains the source payoff law. -/
theorem Vegas.Paper.fair_equilibrium_exists :
    ∃ target : (fairModel).BehavioralAssessment,
      target.IsSequentialEquilibrium
        ((fairMenu).decisionInformationAntichain OddsEvensService.initial
          OddsEvensService.horizon OddsEvensService.scheduler)
        ((fairMenu).bounded OddsEvensService.initial OddsEvensService.horizon
          OddsEvensService.scheduler).wellFoundedHistories
        (fun who final => (fairSpec).game.payoff who final.state) ∧
      (∀ final ∈ (Vegas.Paper.fairLedgerRun target.strategy).support,
        ∀ control, final.state = some control →
          control.execution.application.config.defaulted = ∅) ∧
      (∀ final ∈ (Vegas.Paper.fairLedgerRun target.strategy).support, ∀ who,
        TerminalAudit.charge OddsEvensService.app.stateTraffic
          ((countAudit OddsEvensService.timeouts) OddsEvensService.leaks
            OddsEvensRaw.evidenceService.sample) final.state who = 0) ∧
      Vegas.Paper.fairLedgerJointDistribution target.strategy = OddsEvens.uniformJointDistribution ∧
      ∀ who, expect (Vegas.Paper.fairLedgerJointDistribution target.strategy)
        (fun realized => realized.2 who) = 100 := by
  exact OddsEvensRaw.fair_equilibrium_exists

/-- info: 'Vegas.Paper.fair_equilibrium_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_equilibrium_exists

/-- Independent half-rate collection and enforcement collect each actual item
with probability one quarter. -/
theorem Vegas.Paper.collection_probability
    (actual : List (CountEvidence OddsEvens.compiled))
    (evidence : CountEvidence OddsEvens.compiled) (member : evidence ∈ actual) :
    ((OddsEvensRaw.evidenceService.sample actual).toOuterMeasure
      {collected | evidence ∈ collected}).toReal = 1 / 4 := by
  exact OddsEvensRaw.collection_probability actual evidence member

/-- info: 'Vegas.Paper.collection_probability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.collection_probability

end FairLedger

section UnauditedOddsEvens
open Vegas.Examples Vegas.Examples.OddsEvensService
local notation "rt" => OddsEvensService.timeouts
local notation "builder" => OddsEvensService.scheduler
local notation "one" => OddsEvens.bounds.onePacketMenu rt leaks
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "base" => exclusionBase OddsEvens.setup rt (fun _ => ())
  OddsEvens.sourceUtility (fun _ => 0) leaks
local notation "unauditedJointReadout" => readoutExclusion OddsEvens.setup rt leaks OddsEvens.bounds
  initial horizon builder (fun _ => ()) OddsEvens.sourceUtility (fun _ => 0)

/-- Some raw sequential equilibrium realizes the complete ledger history law of the fair
first-turn clients and hence their joint law of typed outcomes and payments. -/
theorem Vegas.Paper.fair_zero_deposit_raw_equilibrium :
    ∃ assessment : ((raw).information initial horizon builder).BehavioralAssessment,
      assessment.IsSequentialEquilibrium ((raw).decisionInformationAntichain initial horizon
        builder) ((raw).bounded initial horizon builder).wellFoundedHistories
        (fun who h => base h.state who) ∧
      (raw).run initial horizon builder assessment.strategy = (raw).run initial horizon builder
        (fun i => (raw).restrictPolicy initial horizon builder i
          (OddsEvensRaw.fairOpeningClients i)) ∧
      ((raw).run initial horizon builder assessment.strategy).map
        (fun h => (sourceReadout OddsEvens.setup rt leaks h.state, base h.state)) =
          OddsEvens.uniformJointDistribution :=
  OddsEvensRaw.exists_fair_zero_deposit_raw_sequential_equilibrium

/-- info: 'Vegas.Paper.fair_zero_deposit_raw_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_zero_deposit_raw_equilibrium

/-- Every unaudited raw Nash equilibrium gives each player their security value and
distributes the full pot on every supported history. -/
theorem Vegas.Paper.unaudited_raw_nash_value
    (profile : (who : Bool) → ((raw).information initial horizon builder).BehavioralPolicy who)
    (nash : IsεNash (((raw).information initial horizon builder).toBehavioralGameForm
      (2 * horizon + 1)) (fun h who => base h.state who) 0 profile) :
    let law := (raw).run initial horizon builder profile
    (∀ who, expect law (fun h => base h.state who) = 100) ∧
      ∀ h ∈ law.support, base h.state OddsEvens.even + base h.state OddsEvens.odd = 200 :=
  OddsEvensRaw.raw_nash_value profile nash

/-- info: 'Vegas.Paper.unaudited_raw_nash_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unaudited_raw_nash_value

/-- In the one-packet game an equilibrium without transfers realizes the fair joint law. -/
theorem Vegas.Paper.fair_unaudited_onePacket_equilibrium :
    ∃ assessment : ((one).information initial horizon builder).BehavioralAssessment,
      assessment.IsSequentialEquilibrium ((one).decisionInformationAntichain initial horizon
        builder) ((one).bounded initial horizon builder).wellFoundedHistories
        (fun who h => base h.state who) ∧
      ((one).run initial horizon builder assessment.strategy).map unauditedJointReadout =
        OddsEvens.uniformJointDistribution :=
  OddsEvensRaw.fair_unaudited_onePacket_equilibrium

/-- info: 'Vegas.Paper.fair_unaudited_onePacket_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_unaudited_onePacket_equilibrium

/-- The zero-deposit physical game realizes the fair joint law in Nash equilibrium. -/
theorem Vegas.Paper.fair_unaudited_physical_nash :
    ∃ profile : Profile OddsEvensRaw.physicalService.physicalGame.sig,
      IsεNash OddsEvensRaw.physicalService.physicalGame (base) 0 profile ∧
      (OddsEvensRaw.physicalService.physicalGame.play profile).map
        (fun final => (sourceReadout OddsEvens.setup rt leaks final, base final)) =
        OddsEvens.uniformJointDistribution :=
  OddsEvensRaw.fair_unaudited_physical_nash

/-- info: 'Vegas.Paper.fair_unaudited_physical_nash' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_unaudited_physical_nash

/-- Even the two successful fair payoff rows rule out a zero uniform funding gap.
This lower bound is about the certificate, independently of actual incentives to disclose. -/
theorem Vegas.Paper.fair_payoffs_force_funding (spec : ClientSpec OddsEvens.setup rt leaks
    OddsEvens.bounds horizon builder (fun _ => ()) OddsEvens.sourceUtility (fun _ => 0))
    (who : Bool) : 52 ≤ spec.observationRate who * spec.deliveryRate who * spec.game.deposit who :=
  OddsEvensRaw.fair_payoffs_force_funding spec who

/-- info: 'Vegas.Paper.fair_payoffs_force_funding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_payoffs_force_funding

end UnauditedOddsEvens

section FairSource
open Vegas.Examples.OddsEvens

/-- The fair intended assessment extends to the full source game with its exact joint law. -/
theorem Vegas.Paper.fair_full_source_equilibrium_exists :
    ∃ target : fullModel.BehavioralAssessment,
      target.IsSequentialEquilibrium (setup.decision_antichain fullAdmission)
        fullBounded.wellFoundedHistories fullPayoff ∧
      (setup.intendedRestriction fullAdmission).ExtendsProfile uniformProfile target.strategy ∧
      (fullModel.runBehavioralTerminalFrom fullBounded.wellFoundedHistories target.strategy
        fullProtocol.initHistory).map
        (fun final => (setup.protocolReadout final.state, fun who => fullPayoff who final)) =
          uniformJointDistribution := by
  exact Vegas.Examples.OddsEvens.fair_full_source_equilibrium_exists

/-- info: 'Vegas.Paper.fair_full_source_equilibrium_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_full_source_equilibrium_exists

/-- Independent fair source play is a sequential equilibrium. -/
theorem Vegas.Paper.uniformAssessment_equilibrium :
    uniformAssessment.IsSequentialEquilibrium setup.intended_decision_antichain
      setup.intended_bounded.wellFoundedHistories terminalUtility := by
  exact Vegas.Examples.OddsEvens.uniformAssessment_equilibrium

/-- info: 'Vegas.Paper.uniformAssessment_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.uniformAssessment_equilibrium

/-- Each player receives expected payoff one hundred under the fair source law. -/
theorem Vegas.Paper.uniformJointDistribution_expected_payoff
    (who : Vegas.Examples.OddsEvens.Player) :
    expect uniformJointDistribution (fun realized => realized.2 who) = 100 := by
  exact Vegas.Examples.OddsEvens.uniformJointDistribution_expected_payoff who

/-- info: 'Vegas.Paper.uniformJointDistribution_expected_payoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.uniformJointDistribution_expected_payoff

end FairSource

section PrivateValueAuction

open Vegas Vegas.SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
open Vegas.Examples.BoundedPrivateValueAuction

local notation "auctionPlayer" => Vegas.Examples.CommitRevealAuction.Player

/-- Truthful bidding gives the same intended equilibrium and full law for every prior. -/
theorem Vegas.Paper.privateValueAuction_intended_equilibrium
    (prior : PMF (auctionPlayer → Bid)) :
    (setup prior).IntendedSequentialEquilibrium values utility (truthfulAssessment prior) ∧
      (truthfulAssessment prior).strategy = truthfulProfile prior ∧
      ((setup prior).intendedModel.runBehavioral (truthfulAssessment prior).strategy
        (instructionCount program + 1)).map (fun final =>
          ((setup prior).protocolReadout final.state, fun who => terminalUtility prior who final)) =
        prior.map (fun types =>
          (some (finalConfig types (types .alice) (types .bob)),
            surplus types (types .alice) (types .bob))) :=
  ⟨truthfulAssessment_equilibrium prior, truthfulAssessment_strategy prior,
    truthfulAssessment_joint_distribution prior⟩

/-- info: 'Vegas.Paper.privateValueAuction_intended_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_intended_equilibrium

end PrivateValueAuction

section PrivateValueAuctionNative

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability GameTheory.Enforcement
open Vegas.Examples.BoundedPrivateValueAuction
open Vegas.Examples.BoundedAuctionService

local notation "auctionTimeouts" => Vegas.Examples.BoundedAuctionService.timeouts
local notation "auctionInitial" => Vegas.Examples.BoundedAuctionService.initialDistribution

local notation "auctionPlayer" => Vegas.Examples.CommitRevealAuction.Player

/-- For every joint valuation prior, including priors with missing type pairs,
a timely single-opportunity service realizes the truthful auction's exact joint law. -/
theorem Vegas.Paper.privateValueAuction_single_opportunity (prior : PMF (auctionPlayer → Bid))
    (rt : EventTimeouts graph)
    (steps : Nat) (builder : ((reactiveApplication rt) leaks).Scheduler)
    (finiteNature :
      ((reactiveApplication rt) leaks).FiniteNature (Vegas.initialDistribution (setup prior))
        builder)
    (delay bound : graph.EventId → Nat)
    (service :
      AsyncContract rt leaks (Vegas.initialDistribution (setup prior)) steps builder delay bound)
    (timely : AsyncTimely rt delay bound)
    (once : SingleSubmissionOpportunity (setup prior) rt leaks bounds steps builder) :
    let spec := fundedSpecification prior rt steps builder finiteNature delay bound service timely
      (.singleOpportunity (by decide) once)
    ∃ compiled : ClientCompilation spec (truthfulAssessment prior),
      (((bounds.rawMenu rt leaks).run (Vegas.initialDistribution (setup prior)) steps builder
        compiled.assessment.strategy).bind (fun final => spec.game.observation final.state)) =
          prior.map (fun types => (some (finalConfig types (types .alice) (types .bob)),
            surplus types (types .alice) (types .bob))) :=
  truthful_single_opportunity prior rt steps builder finiteNature delay bound service timely once

/-- info: 'Vegas.Paper.privateValueAuction_single_opportunity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_single_opportunity

/-- The uniform-prior auction has a native sequential equilibrium implemented by
physical clients that preserve the truthful configuration and settled payoff law
and the intended executable cash law, with clean play on their support. -/
theorem Vegas.Paper.privateValueAuction_native_equilibrium :
    ∃ (assessment : Vegas.Examples.BoundedAuctionService.model.BehavioralAssessment)
        (clients : auctionPlayer → app.Policy),
      let physical := app.finish auctionInitial horizon scheduler clients none
      assessment.IsSequentialEquilibrium
        (raw.decisionInformationAntichain auctionInitial horizon scheduler)
        (raw.bounded auctionInitial horizon scheduler).wellFoundedHistories
        (fun who final => specification.game.payoff who final.state) ∧
      (∀ who, raw.restrictPolicy auctionInitial horizon scheduler who (clients who) =
        assessment.strategy who) ∧
      physical.bind specification.game.observation = jointDistribution ∧
      physical.bind specification.programPaymentObservation =
        game.intendedPaymentDistribution (truthfulAssessment uniformPrior) ∧
      ∀ state ∈ physical.support,
        ∃ (control : app.Control) (terminal : Vegas.Paper.TerminalConfig game),
          state = some control ∧ sourceReadout game auctionTimeouts leaks state = some terminal ∧
          control.execution.application.config.defaulted = ∅ ∧
          Vegas.Paper.NoFailedReveals game terminal ∧
          ∀ who, TerminalAudit.charge app.stateTraffic
            ((countAudit auctionTimeouts) leaks evidenceService.sample) state who = 0 := by
  obtain ⟨_, equilibrium, restricts, _, physicalClean, _, physicalLaw, _⟩ :=
    Vegas.Examples.BoundedAuctionService.native_equilibrium
  refine ⟨compilation.assessment, compilation.clients, equilibrium, restricts, physicalLaw,
    Vegas.Examples.BoundedAuctionService.program_payments_preserved.2, ?_⟩
  intro state supported
  obtain ⟨control, terminal, present, _, readout, defaults, reveals, charges⟩ :=
    physicalClean state supported
  exact ⟨control, terminal, present, readout, defaults, reveals, charges⟩

/-- info: 'Vegas.Paper.privateValueAuction_native_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_native_equilibrium

/-- Truthful bidding has a ledger equilibrium with the valuation-dependent default cost.
Its actual audited settlement has the truthful joint law in the auction's original units. -/
theorem Vegas.Paper.privateValueAuction_valuationExit_equilibrium :
    let base := initialExitBase (setup := game) (timeouts := auctionTimeouts)
      (leaks := leaks) values utility valuationExit
    let audit := (countAudit auctionTimeouts) leaks
      valuationExitSpecification.game.evidenceService.sample
    ∃ compiled : ClientCompilation valuationExitSpecification (truthfulAssessment uniformPrior),
      compiled.assessment.IsSequentialEquilibrium
        (raw.decisionInformationAntichain auctionInitial horizon scheduler)
        (raw.bounded auctionInitial horizon scheduler).wellFoundedHistories
        (fun who h => TerminalAudit.utility base app.stateTraffic audit (fun _ => 72) h.state who) ∧
      ((raw.run auctionInitial horizon scheduler compiled.assessment.strategy).bind fun h =>
        (TerminalAudit.settlement base app.stateTraffic audit (fun _ => 72) h.state).map
          fun payoffs => (sourceReadout game auctionTimeouts leaks h.state, payoffs)) =
        (game.intendedModel.runBehavioral (truthfulAssessment uniformPrior).strategy
          (instructionCount program + 1)).map (fun h =>
            let readout := game.protocolReadout h.state
            (readout, fun who => readout.elim 0
              (fun result => utility (game.parameterOutcome values result) who))) :=
  Vegas.Examples.BoundedAuctionService.truthful_valuationExit_equilibrium

/-- info: 'Vegas.Paper.privateValueAuction_valuationExit_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_valuationExit_equilibrium

end PrivateValueAuctionNative

section PrivateValueAuctionRoster

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability
open Vegas.Examples.BoundedPrivateValueAuction
open Vegas.Examples.BoundedAuctionRoster

local notation "auctionPlayer" => Vegas.Examples.CommitRevealAuction.Player

/-- One public builder, fixed before the prior, realizes the truthful sequential
equilibrium and its exact joint law for every joint valuation prior. -/
theorem Vegas.Paper.privateValueAuction_fixed_builder (prior : PMF (auctionPlayer → Bid)) :
    ∃ compiled : ClientCompilation (specification prior) (truthfulAssessment prior),
      ((bounds.rawMenu rt Vegas.Examples.BoundedAuctionService.leaks).run
        (Vegas.initialDistribution (setup prior)) steps builder compiled.assessment.strategy).bind
          (fun final => (specification prior).game.observation final.state) =
        prior.map (fun types => (some (finalConfig types (types .alice) (types .bob)),
          surplus types (types .alice) (types .bob))) :=
  native_equilibrium prior

/-- info: 'Vegas.Paper.privateValueAuction_fixed_builder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_fixed_builder

end PrivateValueAuctionRoster

section CorrelatedBits

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction GameTheory.Protocol
open Vegas.Examples.CorrelatedInitialBits Vegas.Examples.CorrelatedInitialBits.Service

local notation "cbTimeouts" => Vegas.Examples.CorrelatedInitialBits.Service.timeouts
local notation "raw" => bounds.rawMenu cbTimeouts leaks
local notation "initial" => Vegas.initialDistribution setup
local notation "ledger" => Interaction.ReactiveApplication.ResponseMenu.information (raw)
  initial horizon scheduler

/-- Odds--Evens with one fair bit privately copied to both players has an
intended sequential equilibrium. -/
theorem Vegas.Paper.correlatedBits_intended_equilibrium_exists :
    ∃ assessment, setup.IntendedSequentialEquilibrium (fun _ => ()) utility assessment :=
  intended_equilibrium_exists

/-- info: 'Vegas.Paper.correlatedBits_intended_equilibrium_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.correlatedBits_intended_equilibrium_exists

/-- The periodic ledger realizes every intended sequential equilibrium of the
correlated-bit game with its exact joint law. -/
theorem Vegas.Paper.correlatedBits_sequentialEquilibrium_preserved
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium (fun _ => ()) utility intended) :
    ∃ A : (ledger).BehavioralAssessment,
      A.IsSequentialEquilibrium ((raw).decisionInformationAntichain initial horizon scheduler)
        ((raw).bounded initial horizon scheduler).wellFoundedHistories
        (fun who h => (specification false).game.payoff who h.state) ∧
      (((raw).run initial horizon scheduler A.strategy).bind fun h =>
        (specification false).game.observation h.state) =
        (setup.intendedModel.runBehavioral intended.strategy (instructionCount program + 1)).map
          (intendedReadoutExclusion setup (fun _ => ()) utility (fun _ => 0)) :=
  sequentialEquilibrium_preserved intended equilibrium

/-- info: 'Vegas.Paper.correlatedBits_sequentialEquilibrium_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.correlatedBits_sequentialEquilibrium_preserved

/-- After silence, the first binding's owner gets a second turn on the periodic ledger. -/
theorem Vegas.Paper.correlatedBits_repeated_turn :
    ∃ site : (onePacketInformation setup cbTimeouts leaks bounds horizon scheduler).InformationSite
        false, LateDelivery setup cbTimeouts leaks false site.1 :=
  repeated_opportunity

/-- info: 'Vegas.Paper.correlatedBits_repeated_turn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.correlatedBits_repeated_turn

/-- The correlated-bit ledger satisfies neither prior alternative of the
fixed-exit-utility theorem. -/
theorem Vegas.Paper.correlatedBits_outside_prior_condition :
    ¬ SequentialPriorCondition setup cbTimeouts leaks bounds horizon scheduler :=
  not_sequentialPriorCondition

/-- info: 'Vegas.Paper.correlatedBits_outside_prior_condition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.correlatedBits_outside_prior_condition

end CorrelatedBits

section AuctionObstruction
open Vegas.Examples.CommitRevealAuction

variable (values : Player → ℝ) (forfeiture : ℝ) (valuation : values .alice = 5)

include valuation

/-- Against the same Bob policy, Alice receives utility one for bidding five
and utility five for bidding six. Truthful bidding is not dominant. -/
theorem Vegas.Paper.commitRevealAuction_truthful_not_dominant :
    let play := fun bid => setup.valueBindingGame.play (profile bid)
    let payoff := fun bid => expectedUtility (utility values forfeiture) .alice (play bid)
    play 5 = PMF.pure (result (.success 5) (.success 4)) ∧
    play 6 = PMF.pure (result (.success 6) .failure) ∧
    payoff 5 = 1 ∧ payoff 6 = 5 ∧
    ¬ IsDominant setup.valueBindingGame (euPreference (utility values forfeiture))
      Player.alice (aliceStrategy 5) := by
  obtain ⟨truthful, misreport⟩ := truthful_and_misreport_payoffs values forfeiture valuation
  exact ⟨play_truthful, play_misreport, truthful, misreport,
    Vegas.Examples.CommitRevealAuction.truthful_not_dominant values forfeiture valuation⟩

/-- info: 'Vegas.Paper.commitRevealAuction_truthful_not_dominant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.commitRevealAuction_truthful_not_dominant

/-- A utility-preserving translation retains the same dominance obstruction. -/
theorem Vegas.Paper.translated_truthful_not_dominant
    (target : GameForm Player)
    (compile : (who : Player) →
      setup.valueBindingGame.sig.Strategy who → target.sig.Strategy who)
    (targetUtility : target.sig.Outcome → Player → ℝ)
    (preserves : ∀ players : Profile setup.valueBindingGame.sig,
      expectedUtility targetUtility .alice (target.play (Profile.map compile players)) =
        expectedUtility (utility values forfeiture) .alice (setup.valueBindingGame.play players))
    (targetIntegrable : ∀ players : Profile setup.valueBindingGame.sig,
      UtilityIntegrable targetUtility .alice (target.play (Profile.map compile players))) :
    ¬ IsDominant target (euPreference targetUtility) .alice (compile .alice (aliceStrategy 5)) := by
  exact Vegas.Examples.CommitRevealAuction.translated_truthful_not_dominant
    values forfeiture valuation target compile targetUtility preserves targetIntegrable

/-- info: 'Vegas.Paper.translated_truthful_not_dominant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.translated_truthful_not_dominant

end AuctionObstruction

section DeferralObstruction

/-- Sequential equilibrium in the diagnostic game, with or without late pending-message access. -/
def Vegas.Paper.lateLeakSequential (game : LateLeakParameters) (leaky : Bool)
    (assessment : (lateLeakModel game leaky).BehavioralAssessment) : Prop :=
  assessment.IsSequentialEquilibrium (lateLeak_antichain game leaky)
      (lateLeak_terminates game leaky) (lateLeakPayoff game leaky)

/-- Profitable late deferral separates every target equilibrium from the intended outcome. -/
theorem Vegas.Paper.lateLeak_intended_outcome_not_preserved
    (game : LateLeakParameters) (pays : game.DeferralPays) :
    (∃ assessment, Vegas.Paper.lateLeakSequential game false assessment) ∧
    (∀ assessment, Vegas.Paper.lateLeakSequential game false assessment →
      lateLeakOutcomeDistribution game false assessment.strategy = lateLeakIntendedOutcome) ∧
    (∃ assessment, Vegas.Paper.lateLeakSequential game true assessment) ∧
    (∀ assessment, Vegas.Paper.lateLeakSequential game true assessment →
      lateLeakOutcomeDistribution game true assessment.strategy ≠ lateLeakIntendedOutcome) := by
  exact Vegas.lateLeak_intended_outcome_not_preserved game pays

/-- info: 'Vegas.Paper.lateLeak_intended_outcome_not_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_intended_outcome_not_preserved

/-- For each fixed reward, forfeit and drop charge with a positive forfeit margin,
sufficiently reliable late inclusion separates every late-turn equilibrium from the intended law. -/
theorem Vegas.Paper.lateLeak_not_preserved_for_every_margin
    (R D c : ℝ) (reward : 0 < R) (margin : R < D) (charge : 0 ≤ c) :
    lateLeakInclusionThreshold R D c < 1 ∧
      ∀ q : Set.Ioo (0 : ℝ) 1, lateLeakInclusionThreshold R D c < q →
        let game : LateLeakParameters := ⟨R, D, c, q⟩
        (∃ assessment, Vegas.Paper.lateLeakSequential game false assessment) ∧
        (∀ assessment, Vegas.Paper.lateLeakSequential game false assessment →
          lateLeakOutcomeDistribution game false assessment.strategy = lateLeakIntendedOutcome) ∧
        (∃ assessment, Vegas.Paper.lateLeakSequential game true assessment) ∧
        (∀ assessment, Vegas.Paper.lateLeakSequential game true assessment →
          lateLeakOutcomeDistribution game true assessment.strategy ≠
            lateLeakIntendedOutcome) := by
  exact Vegas.lateLeak_not_preserved_for_every_margin R D c reward margin charge

/-- info: 'Vegas.Paper.lateLeak_not_preserved_for_every_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_not_preserved_for_every_margin

/-- At each fixed inclusion probability below one, a finite forfeit restores the intended
outcome at a late-turn sequential equilibrium with no drop charge. -/
theorem Vegas.Paper.lateLeak_exists_preserving_forfeit_without_dropCharge
    (R : ℝ) (reward : 0 ≤ R) (q : Set.Ioo (0 : ℝ) 1) :
    ∃ D : ℝ, 0 ≤ D ∧
      let game : LateLeakParameters := ⟨R, D, 0, q⟩
      ∃ assessment, Vegas.Paper.lateLeakSequential game true assessment ∧
        lateLeakOutcomeDistribution game true assessment.strategy = lateLeakIntendedOutcome := by
  exact Vegas.lateLeak_exists_preserving_forfeit_without_dropCharge ⟨R, 0, 0, q⟩ reward

/-- info: 'Vegas.Paper.lateLeak_exists_preserving_forfeit_without_dropCharge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_exists_preserving_forfeit_without_dropCharge

/-- At the sample parameters, both games have sequential equilibria, and every target
equilibrium departs from the one intended outcome law. -/
theorem Vegas.Paper.lateLeak_sample_intended_outcome_not_preserved :
    (∃ assessment, Vegas.Paper.lateLeakSequential LateLeakParameters.sample false assessment) ∧
    (∀ assessment, Vegas.Paper.lateLeakSequential LateLeakParameters.sample false assessment →
      lateLeakOutcomeDistribution LateLeakParameters.sample false assessment.strategy =
        lateLeakIntendedOutcome) ∧
    (∃ assessment, Vegas.Paper.lateLeakSequential LateLeakParameters.sample true assessment) ∧
    (∀ assessment, Vegas.Paper.lateLeakSequential LateLeakParameters.sample true assessment →
      lateLeakOutcomeDistribution LateLeakParameters.sample true assessment.strategy ≠
        lateLeakIntendedOutcome) := by
  exact Vegas.Paper.lateLeak_intended_outcome_not_preserved LateLeakParameters.sample
    LateLeakParameters.sample_deferralPays

/-- info: 'Vegas.Paper.lateLeak_sample_intended_outcome_not_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_sample_intended_outcome_not_preserved

/-- Every target equilibrium is at least 267/2000 from the intended full outcome law. -/
theorem Vegas.Paper.lateLeak_sample_totalVariation_lower_bound
    {assessment : (lateLeakModel LateLeakParameters.sample true).BehavioralAssessment}
    (equilibrium : Vegas.Paper.lateLeakSequential LateLeakParameters.sample true assessment)
    {error : ℝ}
    (close : PMF.WithinTV error
      (lateLeakOutcomeDistribution LateLeakParameters.sample true assessment.strategy)
      lateLeakIntendedOutcome) : 267 / 2000 ≤ error := by
  exact Vegas.lateLeak_sample_totalVariation_lower_bound equilibrium close

/-- info: 'Vegas.Paper.lateLeak_sample_totalVariation_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_sample_totalVariation_lower_bound

/-- The separation persists for public results alone, by at least 3/2000. -/
theorem Vegas.Paper.lateLeak_sample_result_totalVariation_lower_bound
    {assessment : (lateLeakModel LateLeakParameters.sample true).BehavioralAssessment}
    (equilibrium : Vegas.Paper.lateLeakSequential LateLeakParameters.sample true assessment)
    {error : ℝ}
    (close : PMF.WithinTV error
      (lateLeakResultDistribution LateLeakParameters.sample true assessment.strategy)
      lateLeakIntendedResultDistribution) : 3 / 2000 ≤ error := by
  exact Vegas.lateLeak_sample_result_totalVariation_lower_bound equilibrium close

/-- info: 'Vegas.Paper.lateLeak_sample_result_totalVariation_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_sample_result_totalVariation_lower_bound

/-- Both strict separation inequalities still hold when a dropped opening costs nothing. -/
theorem Vegas.Paper.zero_drop_deferral :
    (⟨2, 6, 0, ⟨99 / 100, by norm_num⟩⟩ : LateLeakParameters).DeferralPays := by
  constructor <;> norm_num [lateLeakInclusionProb]

/-- info: 'Vegas.Paper.zero_drop_deferral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.zero_drop_deferral

end DeferralObstruction

section LateOpeningLedgerSeparation
open Vegas.Examples.LateOpeningLedger Vegas.Examples.LateOpeningRuntimeSource

/-- Sequential equilibrium of the native late-opening ledger at a late-inclusion rate,
for the forfeited source payoff with a perfect count audit charging traffic deposits. -/
def Vegas.Paper.lateLedgerSequential (q : Chance) (reward forfeit : ℝ) (deposit : Fin 2 → ℝ)
    (assessment : (menu.information initial horizon (scheduler q)).BehavioralAssessment) :
    Prop :=
  assessment.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
    (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
    (fun who h => payoff reward forfeit deposit h.state who)

/-- The late-opening builder meets the timeliness contract: owner turns, protected
inclusion of a first-turn packet, and completion, with bounds below every deadline. -/
theorem Vegas.Paper.lateLedger_service_contract (q : Chance) :
    AsyncContract deadlines leaks initial horizon (scheduler q) delay inclusionBound ∧
      AsyncTimely deadlines delay inclusionBound :=
  ⟨Vegas.Examples.LateOpeningLedger.service_contract q,
    Vegas.Examples.LateOpeningLedger.service_timely⟩

/-- info: 'Vegas.Paper.lateLedger_service_contract' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_service_contract

/-- Every inclusion rate, reward, forfeit and deposit admits a sequential equilibrium
of the raw late-opening ledger. -/
theorem Vegas.Paper.lateLedger_equilibrium_exists (q : Chance) (reward forfeit : ℝ)
    (deposit : Fin 2 → ℝ) :
    ∃ assessment : (menu.information initial horizon (scheduler q)).BehavioralAssessment,
      Vegas.Paper.lateLedgerSequential q reward forfeit deposit assessment := by
  exact Vegas.Examples.LateOpeningLedger.equilibrium_exists q reward forfeit deposit

/-- info: 'Vegas.Paper.lateLedger_equilibrium_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_equilibrium_exists

/-- Every intended sequential equilibrium publishes Alice's bit and gives Bob's safe answer. -/
theorem Vegas.Paper.lateLedger_intended_safe (reward : ℝ)
    (source : setup.intendedModel.BehavioralAssessment)
    (selected : setup.IntendedSequentialEquilibrium parameter (grossUtility reward) source) :
    (setup.intendedModel.runBehavioralTerminalFrom setup.intended_bounded.wellFoundedHistories
      source.strategy setup.intendedProtocol.initHistory).map
        (fun h => setup.protocolReadout h.state) =
      prior.map (fun draw => some (finalConfig draw.1 draw.2 true safe true)) :=
  Vegas.Examples.LateOpeningRuntimeSource.intended_safe_readout reward source selected

/-- info: 'Vegas.Paper.lateLedger_intended_safe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_intended_safe

/-- At reward 2, forfeit 6 and 99 percent late inclusion, with strictly funded traffic
deposits, no raw sequential equilibrium has the typed readout of any intended one. -/
theorem Vegas.Paper.lateLedger_triple_forfeit_excludes_intended (deposit : Fin 2 → ℝ)
    (fund : 14 < deposit alice) (strict : 7 < deposit bob)
    (source : setup.intendedModel.BehavioralAssessment)
    (selected : setup.IntendedSequentialEquilibrium parameter (grossUtility 2) source) :
    let q : Chance := ⟨99/100, by constructor <;> norm_num⟩
    ∀ a : (menu.information initial horizon (scheduler q)).BehavioralAssessment,
      Vegas.Paper.lateLedgerSequential q 2 6 deposit a →
      (app.roundsFrom initial (scheduler q)
        (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
        (fun e => sourceReadout setup deadlines leaks (app.finished e)) ≠
      (setup.intendedModel.runBehavioralTerminalFrom setup.intended_bounded.wellFoundedHistories
        source.strategy setup.intendedProtocol.initHistory).map (fun h => setup.protocolReadout
          h.state) := by
  exact Vegas.Examples.LateOpeningLedger.triple_forfeit_excludes_intended deposit fund strict
    source selected

/-- info: 'Vegas.Paper.lateLedger_triple_forfeit_excludes_intended' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_triple_forfeit_excludes_intended

/-- For each forfeit above a positive reward, some late-inclusion rate below one defeats
the intended readout in every raw sequential equilibrium, for all strictly funded deposits. -/
theorem Vegas.Paper.lateLedger_late_service_defeats_forfeit (reward forfeit : ℝ)
    (positive : 0 < reward) (large : reward < forfeit) :
    ∃ q : Chance, 0 < q.1 ∧ q.1 < 1 ∧ ∀ deposit : Fin 2 → ℝ,
      reward + 2 * forfeit < deposit alice → 1 + forfeit < deposit bob →
      ∀ a : (menu.information initial horizon (scheduler q)).BehavioralAssessment,
        Vegas.Paper.lateLedgerSequential q reward forfeit deposit a →
        (app.roundsFrom initial (scheduler q)
          (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
          (fun e => sourceReadout setup deadlines leaks (app.finished e)) ≠
            prior.map fun d => some (finalConfig d.1 d.2 true safe true) := by
  exact Vegas.Examples.LateOpeningLedger.some_late_service_defeats_forfeit reward forfeit
    positive large

/-- info: 'Vegas.Paper.lateLedger_late_service_defeats_forfeit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_late_service_defeats_forfeit

/-- No fixed nonnegative forfeit keeps the intended readout on every late-opening ledger
with reward 2 or 1/2; the rate and reward are chosen before deposits and assessment. -/
theorem Vegas.Paper.lateLedger_no_uniform_forfeit (forfeit : ℝ) (nonnegative : 0 ≤ forfeit) :
    ∃ (reward : ℝ) (q : Chance), (reward = 2 ∨ reward = 1 / 2) ∧ 0 < q.1 ∧ q.1 < 1 ∧
      ∀ deposit : Fin 2 → ℝ, reward + 2 * forfeit < deposit alice →
        1 + forfeit < deposit bob →
      ∀ a : (menu.information initial horizon (scheduler q)).BehavioralAssessment,
        Vegas.Paper.lateLedgerSequential q reward forfeit deposit a →
        (app.roundsFrom initial (scheduler q)
          (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
          (fun e => sourceReadout setup deadlines leaks (app.finished e)) ≠
            prior.map fun d => some (finalConfig d.1 d.2 true safe true) := by
  exact Vegas.Examples.LateOpeningLedger.no_uniform_native_forfeit forfeit nonnegative

/-- info: 'Vegas.Paper.lateLedger_no_uniform_forfeit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_no_uniform_forfeit

end LateOpeningLedgerSeparation

open Vegas.Examples.WithholdingForfeit in
/-- In the one-reveal refusal game, opening is optimal against every randomized
policy precisely when the per-failed-reveal forfeit covers the executable payment. -/
theorem Vegas.Paper.opening_optimal_iff (forfeit : ℝ) :
    (∀ policy, expect (refusalLaw policy) (refusalReward forfeit) ≤
      expect (refusalLaw (BehavioralPolicy.forceDisclose refusalPays withholdRefusal))
        (refusalReward forfeit)) ↔ 1 ≤ forfeit :=
  Vegas.Examples.WithholdingForfeit.opening_optimal_iff forfeit

/-- info: 'Vegas.Paper.opening_optimal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.opening_optimal_iff

open Vegas.Examples.CoordinationDisclosure in
/-- Ordinary Nash allows ignored certificates. Optimal replies to certified opera prevent
the intended sender value below the sharp disclosure charge, attained by the silent profile. -/
theorem Vegas.Paper.coordination_disclosure_incentives :
    IsεNash game (payoff 0) 0 (profile silentSender (fun _ => mixedReply)) ∧
    (∀ charge : ℝ,
      (∀ who, expect (play silentSender followCertificate) (payoff charge · who) = 7 / 2) ∧
      ∀ venue (deviation : PMF Bool),
        expect deviation (fun b => payoff charge (⟨venue, true⟩, b) true) ≤
          expect (followCertificate (some venue))
            (fun b => payoff charge (⟨venue, true⟩, b) true)) ∧
    (∀ charge : ℝ, 25 / 2 ≤ charge →
      IsεNash game (payoff charge) 0 (profile silentSender followCertificate)) ∧
    (∀ (charge : ℝ) (sender : PMF Binding) (reply : Reply), charge < 25 / 2 →
      expect (play sender reply) (payoff charge · false) = 7 / 2 →
      (∀ alternative : PMF Bool,
        expect alternative (fun b => payoff charge (⟨true, true⟩, b) true) ≤
          expect (reply (some true)) (fun b => payoff charge (⟨true, true⟩, b) true)) →
      ¬ IsεNash game (payoff charge) 0 (profile sender reply)) :=
  ⟨ignore_isNash, certificate_values, follow_isNash, fun charge sender reply cheap =>
    disclosure_obstruction charge cheap sender reply⟩

/-- info: 'Vegas.Paper.coordination_disclosure_incentives' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coordination_disclosure_incentives

open Vegas.Examples.CoordinationService in
/-- The two-binding source and funded periodic ledger both realize the mixed venue game. -/
theorem Vegas.Paper.coordination_source_and_funded_service :
    Vegas.Examples.OddsEvens.setup.IntendedSequentialEquilibrium (fun _ => ()) utility
        assessment ∧ Nonempty (ClientCompilation specification assessment) ∧
      ∀ who, specification.game.deposit who = 80 ∧
        specification.observationRate who * specification.deliveryRate who = 1 / 4 := by
  refine ⟨source_sequential, funded_equilibrium, fun who => ⟨rfl, ?_⟩⟩
  change Vegas.Examples.OddsEvensRaw.halfRate.val * Vegas.Examples.OddsEvensRaw.halfRate.val = _
  norm_num [Vegas.Examples.OddsEvensRaw.halfRate]

/-- info: 'Vegas.Paper.coordination_source_and_funded_service' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coordination_source_and_funded_service

open Vegas.Examples.CoordinationService in
/-- On the full venue ledger, deposits admitting a native sequential equilibrium with the
intended typed outcome distribution give Alice at least fifty, whatever Bob posts. -/
theorem Vegas.Paper.coordination_sender_deposit_floor
    (deposit : Vegas.Examples.OddsEvens.Player → ℝ)
    (nonnegative : ∀ i : Vegas.Examples.OddsEvens.Player, 0 ≤ deposit i)
    (implements : specification.ImplementsAtDeposit assessment deposit) :
    50 ≤ deposit Vegas.Examples.OddsEvens.even := by
  obtain ⟨a, equilibrium, preserves⟩ := implements
  exact sender_deposit_ge_of_preserving deposit nonnegative a equilibrium preserves

/-- info: 'Vegas.Paper.coordination_sender_deposit_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coordination_sender_deposit_floor

/-- A rule bounding each player's deposit by a function of its certified deposit works
for every certified input and every selected intended sequential equilibrium exactly
when it never falls below the certified deposit. -/
theorem Vegas.Paper.uniformCompilerBudget_iff (budget : ℝ → ℝ) :
    UniformCompilerBudget budget ↔ ∀ d : ℝ, 0 ≤ d → d ≤ budget d :=
  Vegas.uniformCompilerBudget_iff budget

/-- info: 'Vegas.Paper.uniformCompilerBudget_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.uniformCompilerBudget_iff

/-- For each nonnegative spread and each coverage in the half-open unit interval, a uniform
deposit cap works for every certified input with that spread and coverage exactly when it is
at least the spread divided by the coverage. -/
theorem Vegas.Paper.uniformDepositCap_iff_div_le {spread cap : ℝ} (q : Set.Ioc (0 : ℝ) 1)
    (nonnegative : 0 ≤ spread) : UniformDepositCap spread q.val cap ↔ spread / q.val ≤ cap :=
  Vegas.uniformDepositCap_iff_div_le q nonnegative

/-- info: 'Vegas.Paper.uniformDepositCap_iff_div_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.uniformDepositCap_iff_div_le

open Vegas.Examples.CoordinationService in
/-- In the venue game where Alice is paid according to Bob's venue alone, the selected
source equilibrium is fully mixed and pays Alice twenty times t times two minus t, the
certified deposit is eighty at quarter coverage, and preserving the typed outcome
distribution needs Alice to post at least eighty times the square of one minus t. -/
theorem Vegas.Paper.rareOpera_funding_witness (t : Set.Ioo (0 : ℝ) 1) :
    Vegas.Examples.OddsEvens.setup.IntendedSequentialEquilibrium (fun _ => ())
        (publicationUtility (rareOperaCash t)) (rareOperaAssessment t) ∧
      (∀ (i : Vegas.Examples.OddsEvens.Player) (bit : Bool), bit ∈ (rareOperaLaw t i).support) ∧
      expect (Vegas.Examples.OddsEvens.setup.intendedModel.runBehavioral
          (rareOperaAssessment t).strategy
          (Vegas.Examples.OddsEvens.program.instructionCount + 1))
          (publicationReward (rareOperaCash t) · Vegas.Examples.OddsEvens.even) =
        20 * t.val * (2 - t.val) ∧
      (∀ who : Vegas.Examples.OddsEvens.Player, (rareOperaSpec t).game.deposit who = 80 ∧
        (rareOperaSpec t).observationRate who * (rareOperaSpec t).deliveryRate who = 1 / 4) ∧
      ∀ deposit : Vegas.Examples.OddsEvens.Player → ℝ,
        (∀ i : Vegas.Examples.OddsEvens.Player, 0 ≤ deposit i) →
        (rareOperaSpec t).ImplementsAtDeposit (rareOperaAssessment t) deposit →
          80 * (1 - t.val) ^ 2 ≤ deposit Vegas.Examples.OddsEvens.even := by
  refine ⟨rareOpera_source_sequential t, rareOpera_supported t, rareOpera_sender_mean t,
    fun _ => ⟨rfl, ?_⟩, rareOpera_deposit_le t⟩
  change Vegas.Examples.OddsEvensRaw.halfRate.val * Vegas.Examples.OddsEvensRaw.halfRate.val = _
  norm_num [Vegas.Examples.OddsEvensRaw.halfRate]

/-- info: 'Vegas.Paper.rareOpera_funding_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.rareOpera_funding_witness

section CoalitionPrediction

open Vegas.Examples.CoalitionPrediction

/-- The roster builder satisfies the asynchronous contract for every prior on the bit. -/
theorem Vegas.Paper.coalition_builder_contract (prior : PMF Bool) :
    AsyncContract deadlines leaks (initialDistribution (setup prior)) horizon builder
      (fun e => e.val) (fun _ => 0) :=
  builder_contract prior

/-- info: 'Vegas.Paper.coalition_builder_contract' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coalition_builder_contract

/-- The roster builder is timely. -/
theorem Vegas.Paper.coalition_builder_timely :
    AsyncTimely deadlines (fun e => e.val) (fun _ => 0) :=
  builder_timely

/-- info: 'Vegas.Paper.coalition_builder_timely' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coalition_builder_timely

/-- Every single native opponent, with the other two clients prescribed, leaves the
opening client's fair expected reward at one half. -/
theorem Vegas.Paper.coalition_unilateral_client_value (who : Player) (other : who ≠ client)
    (deviation : app.Policy) :
    expect (app.roundsFrom (initialDistribution fairSetup) builder
      (Function.update (clients false) who deviation) horizon)
      (fun e => (settlement e).elim 0 (fun r => reward r.win)) = 1 / 2 :=
  unilateral_client_value who other deviation

/-- info: 'Vegas.Paper.coalition_unilateral_client_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coalition_unilateral_client_value

/-- Under the two native replacements the receiver predicts each draw correctly and the
client opens its commitment, for every prior. -/
theorem Vegas.Paper.coalition_settlement (prior : PMF Bool) :
    (app.roundsFrom (initialDistribution (setup prior)) builder coalition horizon).map
      settlement = prior.map (fun bit => some ⟨bit, bit, true⟩) :=
  Vegas.Examples.CoalitionPrediction.coalition_settlement prior

/-- info: 'Vegas.Paper.coalition_settlement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coalition_settlement

/-- The opening client secures one half against every pair of source opponents on the fair
prior, keeps its prescribed client under the two native replacements, and earns zero there. -/
theorem Vegas.Paper.coalition_client_security_separation :
    (∀ source : BehavioralProfile program, source client = instructions false client →
      expect (fairSetup.run source) (fun z => reward (result z.state).win) = 1 / 2) ∧
    coalition client = clients false client ∧
    expect (app.roundsFrom (initialDistribution fairSetup) builder coalition horizon)
      (fun e => (settlement e).elim 0 (fun r => reward r.win)) = 0 :=
  client_security_separation

/-- info: 'Vegas.Paper.coalition_client_security_separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coalition_client_security_separation

end CoalitionPrediction

section OffPathAudit

open Vegas.Examples.OffPathAudit Vegas.Examples.OffPathAudit.PayoffTable

/-- The source in which four players have no instruction has its deterministic
intended assessment as a sequential equilibrium. -/
theorem Vegas.Paper.offPath_intended_equilibrium :
    setup.IntendedSequentialEquilibrium (fun _ => ()) (fun _ _ => 0) assessment :=
  source_equilibrium

/-- info: 'Vegas.Paper.offPath_intended_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_intended_equilibrium

/-- The four-ticket funded audit admits a certified client compilation. -/
theorem Vegas.Paper.offPath_assessment_exists :
    Nonempty (ClientCompilation auditedSpec assessment) :=
  native_equilibrium_exists

/-- info: 'Vegas.Paper.offPath_assessment_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_assessment_exists

/-- Every certified completion sends with the same irrational probability at the two
marked callbacks, whose square is one half. -/
theorem Vegas.Paper.offPath_send_rates (compiled : ClientCompilation auditedSpec assessment) :
    (probability compiled.clients Player.first).val =
      (probability compiled.clients Player.second).val ∧
    2 * (probability compiled.clients Player.first).val ^ 2 = 1 ∧
    Irrational (probability compiled.clients Player.first).val :=
  compiled_send_rates compiled

/-- info: 'Vegas.Paper.offPath_send_rates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_send_rates

/-- No certified completion of the four-ticket audit has bounded-ticket rows. -/
theorem Vegas.Paper.offPath_no_rational_completion
    (compiled : ClientCompilation auditedSpec assessment) :
    ¬ ∃ rows : ∀ i, RationalMenuPolicy raw i,
      (fun i => (rows i).behavioral (initialDistribution setup) horizon builder) =
        compiled.assessment.strategy :=
  no_rational_completion compiled

/-- info: 'Vegas.Paper.offPath_no_rational_completion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_no_rational_completion

/-- For every profile of bounded-ticket rows, some player gains strictly from the marked
control by always sending its marker or always staying silent. -/
theorem Vegas.Paper.offPath_rational_rows_deviation (rows : ∀ i, RationalMenuPolicy raw i) :
    let p : Player → app.Policy := fun i past view => ((rows i).compile past view).law
    ∃ i b, nativeValue p i < nativeValue (Function.update p i (fixedBit i b)) i :=
  profitable_native_deviation rows

/-- info: 'Vegas.Paper.offPath_rational_rows_deviation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_rational_rows_deviation

/-- Reading fresh fair bits against an exact rational test samples the forced send
probability, and the probability of an undecided answer tends to zero. -/
theorem Vegas.Paper.offPath_fair_bit_sampling
    (compiled : ClientCompilation auditedSpec assessment) :
    Filter.Tendsto (fun n => ((BinarySampling.prefixLaw belowRoot 0 1 n) (some true)).toReal)
      Filter.atTop (nhds (probability compiled.clients Player.first).val) ∧
    (probability compiled.clients Player.first).val =
      (probability compiled.clients Player.second).val ∧
    Filter.Tendsto (fun n => ((BinarySampling.prefixLaw belowRoot 0 1 n) none).toReal)
      Filter.atTop (nhds 0) :=
  sample_compiled_rate compiled

/-- info: 'Vegas.Paper.offPath_fair_bit_sampling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_fair_bit_sampling

/-- Varying only evidence collection forces every certified completion to send with any
prescribed interior probability at one fixed callback. -/
theorem Vegas.Paper.offPath_audit_forces_probability (t : Set.Icc (0 : ℝ) 1)
    (positive : 0 < t.val) (small : t.val < 1)
    (compiled : ClientCompilation (spec (matching t)) assessment) :
    (probability compiled.clients Player.second).val = t.val :=
  compiled_probability t positive small compiled

/-- info: 'Vegas.Paper.offPath_audit_forces_probability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_audit_forces_probability

/-- Every countable language of ledger clients misses some funded audit of this family. -/
theorem Vegas.Paper.offPath_audit_outside_client_code {Code : Type*} [Countable Code]
    (interpret : Code → Player → app.Policy) :
    ∃ t : Set.Icc (0 : ℝ) 1, Nonempty (ClientCompilation (spec (matching t)) assessment) ∧
      ∀ (compiled : ClientCompilation (spec (matching t)) assessment) (c : Code),
        (probability (interpret c) Player.second).val ≠
          (probability compiled.clients Player.second).val :=
  exists_audit_outside_client_code interpret

/-- info: 'Vegas.Paper.offPath_audit_outside_client_code' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_audit_outside_client_code

end OffPathAudit

end ConcreteInstances

section FiniteSynthesis

open GameTheory GameTheory.Protocol GameTheory.Protocol.InformationModel
open GameTheory.Math.Probability ExecutionProtocol

/-- With finitely many histories and a bounded horizon, sequential equilibrium is
equivalent to finitely many optimality inequalities and, for every positive bound,
a completely mixed perturbation within it that satisfies Bayes' rule. -/
theorem Vegas.Paper.finite_sequentialEquilibrium_iff {ι K : Type} [DecidableEq ι] [Finite ι]
    {E : ExecutionProtocol ι} (M : InformationModel E)
    [Fintype E.History] [DecidableEq E.History] [DecidablePred E.terminal]
    [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]
    [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)] [E.FiniteMovers]
    (table : ChanceTable E K) (value : K → ℝ) (nature : table.Represents value)
    (a : M.BehavioralAssessment) (anti : M.DecisionInformationAntichain)
    (wf : E.WellFoundedHistories) {fuel : ℕ} (bounded : E.BoundedHorizon fuel)
    (payoff : ι → E.History → ℝ) :
    a.IsSequentialEquilibrium anti wf payoff ↔
      M.OptimalRows table value fuel payoff (M.actionWeights a.strategy) (M.beliefWeights a) ∧
      ∀ ε : ℝ, 0 < ε → ∃ x y,
        M.InteriorBayes (fun z h => evalFactors value z
          (M.reachFactors table.players table.chance h.trace)) x y ∧
        (∀ v, |x v - M.actionWeights a.strategy v| < ε) ∧
        (∀ v, |y v - M.beliefWeights a v| < ε) :=
  M.sequentialEquilibrium_iff_finite_constraints table value nature a anti wf bounded payoff

/-- info: 'Vegas.Paper.finite_sequentialEquilibrium_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.finite_sequentialEquilibrium_iff

/-- Reading a row of exact rational or algebraic cuts on uniform fair bits gives each
action its prescribed probability in the limit, and leaves the answer undecided with
probability tending to zero. -/
theorem Vegas.Paper.algebraicRow_reader_law {A : Type} [FinEnum A] {row : AlgebraicCut.Row A}
    {l u : A → ℝ} (rep : row.Represents l u) (total : ∑ a, (u a - l a) = 1) :
    (∀ a, Filter.Tendsto (fun n => ((row.wordLaw n) (some a)).toReal) Filter.atTop
      (nhds (u a - l a))) ∧
    Filter.Tendsto (fun n => ((row.wordLaw n) none).toReal) Filter.atTop (nhds 0) :=
  AlgebraicCut.Row.wordLaw_correct rep total

/-- info: 'Vegas.Paper.algebraicRow_reader_law' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.algebraicRow_reader_law

end FiniteSynthesis

/-! The service assumptions are not removable. Information that reaches a rival
before it binds can make the intended law unimplementable; a sound audit deters
a profitable deviation only through observable evidence outside the uncharged
set; and a credible disclosure that the recipient can act on defeats sequential
implementation. -/

section AssumptionNecessity

open GameTheory GameTheory.Math.Probability

/-- If a rival can always bind the opposite of the first bit, no profile realizing
the fair wager law has Nash error below 26. -/
theorem Vegas.Paper.actionable_signal_no_fair_implementation
    (target : GameForm Vegas.Examples.ArrivalIncentives.Player)
    [Finite target.sig.Outcome] (readout : target.sig.Outcome → Bool × Bool) {error : ℝ}
    (small : error < 26)
    (opposite : ∀ profile, (target.play profile).map readout =
        Vegas.Examples.ArrivalIncentives.fairReadout →
      ∃ response : target.sig.Strategy Vegas.Examples.OddsEvens.odd,
        ∀ final ∈ (target.play (Profile.update profile Vegas.Examples.OddsEvens.odd
            response)).support,
          (readout final).2 = !(readout final).1) :
    ¬ ∃ profile, (target.play profile).map readout =
        Vegas.Examples.ArrivalIncentives.fairReadout ∧
      IsεNash target
        (fun final => Vegas.Examples.ArrivalIncentives.bindingPayoff (readout final))
        error profile := by
  rintro ⟨profile, law, equilibrium⟩
  exact Vegas.Examples.ArrivalIncentives.no_fair_implementation_of_opposite_response target readout
    small opposite ⟨profile, trivial, law, equilibrium⟩

/-- info: 'Vegas.Paper.actionable_signal_no_fair_implementation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.actionable_signal_no_fair_implementation

open Vegas.Examples Vegas.Examples.ArrivalIncentives in
/-- A legal response with a predictive advantage forces a tradeoff between Nash
error, distance from the fair wager law, and the increase in expected fees.
Each term is evaluated against the same prescribed profile. -/
theorem Vegas.Paper.prediction_advantage_bound
    (target : GameForm Player) [Finite target.sig.Outcome]
    (read : target.sig.Outcome → Bool × Bool) (fee : target.sig.Outcome → Player → ℝ)
    (profile : Profile target.sig) (response : target.sig.Strategy OddsEvens.odd)
    {error distance advantage extraFee : ℝ}
    (nash : IsεNash target (fun result who => bindingPayoff (read result) who - fee result who)
      error profile)
    (close : PMF.WithinTV distance ((target.play profile).map read) fairReadout)
    (predicts : 1 / 2 + advantage ≤ (((target.play
      (Profile.update profile OddsEvens.odd response)).map read).toOuterMeasure
        {bits | bits.1 ≠ bits.2}).toReal)
    (cost : expect (target.play (Profile.update profile OddsEvens.odd response))
        (fee · OddsEvens.odd)
      - expect (target.play profile) (fee · OddsEvens.odd) ≤ extraFee) :
    52 * advantage ≤ error + 52 * distance + extraFee :=
  Vegas.Examples.ArrivalIncentives.prediction_advantage_bound target read fee profile response
    nash close predicts cost

/-- info: 'Vegas.Paper.prediction_advantage_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.prediction_advantage_bound

/-- A sound alarm with a finite sanction deters one profitable deviation exactly
when the deviation's observable law has positive mass outside the uncharged set. -/
theorem Vegas.Paper.sound_sanction_iff {Outcome Observation : Type*}
    (prescribed deviating : PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (admitted : Set Observation)
    (prescribedAdmitted : ∀ outcome ∈ prescribed.support, observe outcome ∈ admitted)
    (prescribedIntegrable : PayoffIntegrable prescribed base)
    (deviatingIntegrable : PayoffIntegrable deviating base)
    (profitable : expect prescribed base < expect deviating base) :
    (∃ (alarm : Observation → PMF Bool) (penalty : ℝ), 0 ≤ penalty ∧
      (∀ observation ∈ admitted, ((alarm observation) true).toReal = 0) ∧
      (IncentiveComparison.mk prescribed deviating).Holds
        (Enforcement.monitoredUtility base observe alarm penalty)) ↔
      0 < ((deviating.map observe).toOuterMeasure admittedᶜ).toReal :=
  Enforcement.exists_sound_sanction_iff prescribed deviating base observe admitted
    prescribedAdmitted prescribedIntegrable deviatingIntegrable profitable

/-- info: 'Vegas.Paper.sound_sanction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sound_sanction_iff

/-- For one common deposit and an arbitrary family with the same admitted
observations, the optimal sound alarm works exactly when each gain is covered
by its own observable mass times that deposit. -/
theorem Vegas.Paper.uniform_sound_alarm_iff {Outcome Observation Index : Type*}
    (prescribed deviating : Index → PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (admitted : Set Observation)
    (lawful : ∀ i, ∀ x ∈ (prescribed i).support, observe x ∈ admitted)
    (integrableP : ∀ i, PayoffIntegrable (prescribed i) base)
    (integrableD : ∀ i, PayoffIntegrable (deviating i) base)
    (deposit : ℝ) (nonneg : 0 ≤ deposit) :
    (∃ alarm : Observation → PMF Bool,
      (∀ x ∈ admitted, ((alarm x) true).toReal = 0) ∧
      ∀ i, (IncentiveComparison.mk (prescribed i) (deviating i)).Holds
        (Enforcement.monitoredUtility base observe alarm deposit)) ↔
    ∀ i, expect (deviating i) base - expect (prescribed i) base ≤
      (((deviating i).map observe).toOuterMeasure admittedᶜ).toReal * deposit :=
  Enforcement.uniform_sound_alarm_iff prescribed deviating base observe admitted lawful
    integrableP integrableD deposit nonneg

/-- info: 'Vegas.Paper.uniform_sound_alarm_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.uniform_sound_alarm_iff

/-- When the alarm may also charge prescribed play, one deposit deters one comparison
exactly when the gross gain is at most the deposit times the statistical distance
between the two observation laws. -/
theorem Vegas.Paper.alarm_iff_gain_le_statisticalDistance {Outcome Observation : Type*}
    (prescribed deviating : PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (deposit : ℝ) (nonnegative : 0 ≤ deposit)
    (prescribedIntegrable : PayoffIntegrable prescribed base)
    (deviatingIntegrable : PayoffIntegrable deviating base) :
    (∃ alarm : Observation → PMF Bool, (IncentiveComparison.mk prescribed deviating).Holds
      (Enforcement.monitoredUtility base observe alarm deposit)) ↔
      expect deviating base - expect prescribed base ≤
        statisticalDistance (deviating.map observe) (prescribed.map observe) * deposit :=
  Enforcement.exists_alarm_iff_gain_le_statisticalDistance prescribed deviating base observe
    deposit nonnegative prescribedIntegrable deviatingIntegrable

/-- info: 'Vegas.Paper.alarm_iff_gain_le_statisticalDistance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.alarm_iff_gain_le_statisticalDistance

open GameTheory.Protocol GameTheory.Protocol.InformationModel in
/-- In a sequentially rational assessment with payoffs net of a bounded observable
charge, any lottery of one player's information sites and continuation deviations
gains at most the charge width times the statistical distance between the two
aggregate observation laws, under the assessment's actual beliefs. -/
theorem Vegas.Paper.sequential_gain_le_observation_distance
    {Player Index Observation : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
    {M : InformationModel E} [Finite E.History]
    (assessment : M.BehavioralAssessment) (run : M.ContinuationRunner)
    (gross : Player → E.History → ℝ) (observe : E.History → Observation)
    (charge : Player → Observation → ℝ)
    (rational : assessment.IsSequentiallyRationalWith run
      (fun i h => gross i h - charge i (observe h)))
    (who : Player) (lottery : PMF Index) (site : Index → M.InformationSite who)
    (alternative : Index → M.BehavioralPolicy who) (low width : ℝ) :
    let law := fun i => (assessment.continuationContextWith run (site i) (gross who)).outcome
    let prescribed := lottery.bind fun i => law i (assessment.strategy who)
    let deviating := lottery.bind fun i => law i (alternative i)
    (∀ o, o ∈ (deviating.map observe).support ∨ o ∈ (prescribed.map observe).support →
      low ≤ charge who o ∧ charge who o ≤ low + width) →
    expect deviating (gross who) - expect prescribed (gross who) ≤
      statisticalDistance (deviating.map observe) (prescribed.map observe) * width :=
  BehavioralAssessment.mixture_gain_le_observation_distance assessment run gross observe charge
    rational who lottery site alternative low width

/-- info: 'Vegas.Paper.sequential_gain_le_observation_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sequential_gain_le_observation_distance

open GameTheory.Protocol GameTheory.Protocol.InformationModel in
/-- With a shared payoff, if a sender can always bring an informed recipient to a
decision guaranteeing more than the intended expected payoff, no sequential
equilibrium implements the intended law. -/
theorem Vegas.Paper.disclosure_no_sequential_implementation
    {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player} [E.FiniteMovers]
    (M : InformationModel E)
    {Outcome : Type*} [Finite Outcome] (readout : E.History → Outcome)
    (utility : Outcome → ℝ) (bound : ℝ) (bounded : ∀ result, |utility result| ≤ bound)
    (memory : M.DecisionRecall) {fuel : Nat} (horizon : E.BoundedHorizon fuel)
    (sender recipient : Player) (distinct : recipient ≠ sender)
    (intended : PMF Outcome) (reward : ℝ) (advantage : expect intended utility < reward)
    (beforeReply : Nat)
    (disclose : ∀ profile : Profile M.behavioralSignature,
      ∃ replacement : M.BehavioralPolicy sender,
        ∀ history ∈ PMF.support (M.runBehavioral (Profile.update profile sender replacement)
            beforeReply),
          ∃ site : M.InformationSite recipient,
            M.infoOf recipient history.trace = site.1 ∧
            Nonempty (ObservedPayoffChoice M horizon.wellFoundedHistories (utility ∘ readout)
              reward recipient site)) :
    ¬ (M.sequentialProblem horizon.wellFoundedHistories memory.decisionInformationAntichain
      (fun _ h => utility (readout h)) (PMF.pure ∘ readout)).Implements
        intended (fun _ => True) :=
  M.no_sequential_implementation_of_disclosure readout utility bound bounded memory horizon
    sender recipient distinct intended reward advantage beforeReply disclose

/-- info: 'Vegas.Paper.disclosure_no_sequential_implementation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.disclosure_no_sequential_implementation

end AssumptionNecessity
