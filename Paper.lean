module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Policy.Publication
public import Vegas.Source.Language.Safety
public import Vegas.Game.Program.AbstractNash
public import Vegas.Game.Program.EquilibriumExistence
public import Vegas.Game.Nash.ClientFillings
public import Vegas.Game.Nash.Abstract
public import Vegas.Game.Concurrent.Nash
public import Vegas.Game.Graph.PrefixCorrespondence
public import Vegas.Game.Program.AbstractProfile
public import Vegas.Game.Program.ProtocolNash
public import Vegas.Compile.Correctness.Scheduling
public import Vegas.EventGraph.Scheduler.ExecutionOrder
public import Vegas.Game.Graph.Compilation
public import Interaction.Audit.DelayedEvidence
public import Vegas.Ledger.Audit.ReportObservation
public import Vegas.Ledger.Audit.ReportSelection
public import Vegas.Ledger.Execution.Refinement
public import Vegas.Game.Ledger.FirstTurnCompletion
public import Vegas.Game.Nash.DeviationDistribution
public import Vegas.Game.Nash.Unrestricted
public import Vegas.Game.Nash.OnPath
public import Vegas.Game.Nash.Menu
public import Vegas.Game.Nash.Observables
public import Vegas.Game.Nash.Payouts
public import Vegas.Game.Nash.InputDisqualification
public import Vegas.Game.Client.Compiler
public import Vegas.Game.Client.AssessmentFidelity
public import Vegas.Game.Client.Payouts
public import VegasExamples.WithholdingForfeit
public import VegasExamples.Coordination.Ledger
public import VegasExamples.Coordination.CompilerBudget
public import VegasExamples.OddsEvens.Rounds
public import VegasExamples.OddsEvens.ZeroDeposit
public import VegasExamples.OddsEvens.RawEquilibrium
public import VegasExamples.OddsEvens.ConcurrentLedger
public import VegasExamples.Auction.BoundedAuctionLedger
public import VegasExamples.OddsEvens.FullSource
public import VegasExamples.Auction.CommitRevealAuctionLedger
public import VegasExamples.ConcurrentRevealOrderDistribution
public import VegasExamples.DroppedOpening.LostDecisions
public import VegasExamples.GuessingGame.NoRisk
public import VegasExamples.GuessingGame.Separation
public import VegasExamples.WaitingGame.LargeLoss
public import VegasExamples.LateDrop.Equilibria
public import VegasExamples.LateLeak
public import VegasExamples.LateOpeningLedger.Receipt
public import VegasExamples.LateOpeningLedger.Separation
public import VegasExamples.ArrivalIncentives
public import Vegas.Game.Nash.TwoPlayerSecurity
public import Vegas.Game.Nash.AdmittedOutcome
public import Vegas.Game.Concurrent.Deferral
public import VegasExamples.Coordination.CoverageBudget
public import VegasExamples.CoalitionPrediction.Ledger
public import VegasExamples.OffPathAudit.AdaptiveClients
public import GameTheory.Analysis.Protocol.Finite.Equilibrium
public import Vegas.Foundation.AlgebraicRow
public import GameTheory.Analysis.ObservableEnforcement
public import GameTheory.Analysis.Protocol.Enforcement.ObservableSanctionBound
public import GameTheory.Analysis.Compilation.DisclosureObstruction
public import VegasExamples.WaitingGame.Nash
public import VegasExamples.TwoGuests
public import VegasExamples.Auction.BoundedAuctionRoster

@[expose] public section

/-! # Claims of the maintained paper

The definitions below name the observations, payoffs and execution laws used
in the claims. Each theorem has its complete statement and an adjacent guarded
check of its exact standard-axiom dependencies.
-/

noncomputable section

section SourceAndGraph

/-! # Games of a program, graph execution and the ordinary compiler

A source configuration retains typed variables, the record of disqualifications and the
players' own choices. The observation `sourceObserve who state` copies public data
and publication results unchanged. For a commitment or private-input variable it is
`some (state.get var)` when `var.owner = who`, and `none` otherwise. A decision
view also carries the record of disqualifications and that player's own-choice recall.

A guard is a list of clauses. An obligation retains one clause and references to
its subject and inputs. `Vegas.SourceProgram.Obligation.accepts` applies the decision
`Vegas.SourceClause.accepts` to their published results:
a failed subject or code-read input discharges the obligation; otherwise the
Boolean code of the clause must hold. This is publication safety, independently of
whether the binding was admitted or an owner chose to attempt.
-/


universe u

open Vegas Vegas.SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
open Interaction Vegas.Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Source

variable (setup : Setup (Player := Player) (L := L))

/-- A complete terminal source configuration, including its record of disqualifications. -/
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

/-- A terminal payoff lifted through the protocol's optional terminal configuration. -/
def Vegas.Paper.terminalConfigPayoff
    (payoff : TerminalConfig setup → Player → ℝ) (state : setup.ProtocolState) (who : Player) : ℝ :=
  (setup.terminalConfig? state).elim 0 (fun terminal => payoff terminal who)

/-- The joint observation of the terminal configuration and each player's payoff. -/
def Vegas.Paper.terminalConfigAndPayoff
    (payoff : TerminalConfig setup → Player → ℝ) (state : setup.ProtocolState) :=
  (setup.terminalConfig? state, terminalConfigPayoff setup payoff state)

/-- A source instruction completes once; the extra step draws the initial state. -/
theorem Vegas.Paper.protocol_bounded (admission : AdmissionRules setup.program) :
    (setup.disqualificationProtocol admission).BoundedHorizon
      (setup.program.instructionCount + 1) :=
  setup.protocol_bounded admission

/-- info: 'Vegas.Paper.protocol_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.protocol_bounded

/-- Play over source histories has the written-order law, for every legal
protocol profile and every admitted source profile. -/
theorem Vegas.Paper.protocol_terminalConfig_distribution_eq [Finite Player]
    (admission : AdmissionRules setup.program) :
    (∀ profile : Profile (setup.disqualificationModel admission).behavioralSignature,
      ((setup.disqualificationModel admission).runBehavioral profile
          (setup.program.instructionCount + 1)).map
          (fun final => setup.terminalConfig? final.state) =
        (setup.run (setup.decodeBehavioralProfile admission profile)).map some) ∧
    (∀ (profile : BehavioralProfile setup.program)
      (permitted : ∀ who, (profile who).Admitted setup.program admission),
      ((setup.disqualificationModel admission).runBehavioral
          (setup.encodeBehavioralProfile admission profile permitted)
          (setup.program.instructionCount + 1)).map
          (fun final => setup.terminalConfig? final.state) =
        (setup.run profile).map some) :=
  setup.protocol_terminalConfig_distribution_eq admission

/-- info: 'Vegas.Paper.protocol_terminalConfig_distribution_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.protocol_terminalConfig_distribution_eq

theorem Vegas.Paper.abstract_no_failed_reveals (wellFormed : setup.WellFormed)
    (history : setup.abstractProtocol.History) {terminal : TerminalConfig setup}
    (read : setup.terminalConfig? history.state = some terminal) :
    NoFailedReveals setup terminal :=
  setup.abstract_no_failed_reveals wellFormed history read

/-- info: 'Vegas.Paper.abstract_no_failed_reveals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.abstract_no_failed_reveals

/-- Going through all plays of the abstract game decides whether a setup is well formed. The lists
must contain all values that can be committed and exactly the possible initial states. -/
theorem Vegas.Paper.checkWellFormed_iff
    {values : (τ : L.Ty) → List (L.Val τ)} (listed : ListsBindings values setup.program)
    {initials : List (State L setup.context)}
    (possible : ∀ initial, initial ∈ initials ↔ initial ∈ setup.initialDistribution.support) :
    setup.program.checkWellFormed values initials = true ↔ setup.WellFormed :=
  setup.checkWellFormed_iff listed possible

/-- info: 'Vegas.Paper.checkWellFormed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.checkWellFormed_iff

/-- A game with finitely many histories has a sequential equilibrium. -/
theorem Vegas.Paper.abstract_sequentialEquilibrium_exists [Finite Player]
    [Finite setup.abstractProtocol.History] {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) :
    ∃ assessment, setup.AbstractSequentialEquilibrium parameter utility assessment :=
  setup.exists_abstractSequentialEquilibrium parameter utility

/-- info: 'Vegas.Paper.abstract_sequentialEquilibrium_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.abstract_sequentialEquilibrium_exists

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
def Vegas.Paper.terminalPayoff (terminal : TerminalConfig setup) : Player → ℝ :=
  utility (setup.parameterOutcome parameter terminal)

/-- The original utility minus the specified penalty for each failed reveal. -/
def Vegas.Paper.forfeitPayoff (forfeit : ℝ) (terminal : TerminalConfig setup) : Player → ℝ :=
  setup.program.forfeitUtility forfeit utility (setup.parameterOutcome parameter terminal)

variable (finite : setup.program.FiniteBindingTypes) [initialFinite : setup.FiniteInitialSupport]
  (wellFormed : setup.WellFormed) (forfeit : ℝ)

local notation "horizon" => setup.program.instructionCount + 1
local notation "base" => terminalPayoff setup parameter utility
local notation "penalized" => forfeitPayoff setup parameter utility forfeit

include finite wellFormed initialFinite in
/-- When disqualifications are unprofitable, a profile is an approximate Nash equilibrium of the
game exactly when its extension is one of the game with disqualifications, under every admission
rule. -/
theorem Vegas.Paper.disqualification_game_nash_iff (admission : AdmissionRules setup.program)
    (unprofitable : setup.DisqualificationUnprofitable admission parameter utility)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target) (ε : ℝ) :
    IsεNash (setup.abstractModel.toBehavioralGameForm horizon)
        (fun final => terminalConfigPayoff setup base final.state) ε abstract ↔
      IsεNash ((setup.disqualificationModel admission).toBehavioralGameForm horizon)
        (fun final => terminalConfigPayoff setup base final.state) ε target :=
  setup.abstract_isεNash_iff_of_disqualificationUnprofitable admission finite wellFormed parameter
    utility
    unprofitable abstract target agrees ε

/-- info: 'Vegas.Paper.disqualification_game_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.disqualification_game_nash_iff

include finite wellFormed initialFinite in
theorem Vegas.Paper.abstract_forfeit_sequentialEquilibrium_preserved
    (admission : AdmissionRules setup.program)
    (range : setup.TerminalPayoffSpread admission parameter utility forfeit)
    (abstractTerminates : setup.abstractProtocol.WellFoundedHistories)
    (sourceTerminates : (setup.disqualificationProtocol admission).WellFoundedHistories)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (equilibrium : abstract.IsSequentialEquilibrium setup.abstract_decision_antichain
      abstractTerminates (fun who final => terminalConfigPayoff setup base final.state who)) :
    ∃ target : (setup.disqualificationModel admission).BehavioralAssessment,
      target.IsSequentialEquilibrium (setup.decision_antichain admission) sourceTerminates
        (fun who final => terminalConfigPayoff setup penalized final.state who) ∧
      (setup.abstractRestriction admission).ExtendsProfile abstract.strategy target.strategy ∧
      (∀ who site, target.belief who ((setup.abstractRestriction admission).site who site) =
        (abstract.belief who site).map
          ((setup.abstractRestriction admission).informationHistory who site)) ∧
      (∀ final ∈ ((setup.disqualificationModel admission).runBehavioralTerminalFrom sourceTerminates
          target.strategy (setup.disqualificationProtocol admission).initHistory).support,
        ∀ terminal, setup.terminalConfig? final.state = some terminal →
          NoFailedReveals setup terminal) ∧
      ((setup.disqualificationModel admission).runBehavioralTerminalFrom sourceTerminates
          target.strategy (setup.disqualificationProtocol admission).initHistory).map
          (fun final => terminalConfigAndPayoff setup penalized final.state) =
        (setup.abstractModel.runBehavioralTerminalFrom abstractTerminates abstract.strategy
          setup.abstractProtocol.initHistory).map
          (fun final => terminalConfigAndPayoff setup base final.state) := by
  exact setup.abstract_forfeit_sequentialEquilibrium_preserved admission finite wellFormed
    parameter utility forfeit range abstractTerminates sourceTerminates abstract equilibrium

/-- info: 'Vegas.Paper.abstract_forfeit_sequentialEquilibrium_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.abstract_forfeit_sequentialEquilibrium_preserved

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
/-- When utility is the money received, a disqualification transfer no larger than the payouts of
any outcome without failed reveals makes failures unprofitable. -/
theorem Vegas.Paper.failures_unprofitable_of_disqualificationTransfers
    (below : ∀ outcome, (∀ other, setup.program.failedReveals other outcome = 0) →
      ∀ who, (setup.disqualificationTransfers who : ℝ) ≤ setup.program.publicTransfers
        outcome who) :
    setup.FailuresUnprofitable parameter (fun outcome who => setup.transfers outcome.2 who) :=
  setup.failuresUnprofitable_of_disqualificationTransfers parameter below

/-- info: 'Vegas.Paper.failures_unprofitable_of_disqualificationTransfers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.failures_unprofitable_of_disqualificationTransfers

omit [Finite Player] initialFinite in
/-- A fixed payoff after a failed reveal, no larger than any payoff without one, makes failures
unprofitable. -/
theorem Vegas.Paper.failures_unprofitable_of_disqualifiedPayoff (disqualifiedPayoff : Player → ℝ)
    (below : ∀ outcome, (∀ other, setup.program.failedReveals other outcome.2 = 0) →
      ∀ who, disqualifiedPayoff who ≤ utility outcome who) :
    setup.FailuresUnprofitable parameter (fun outcome who =>
      if setup.program.failedReveals who outcome.2 = 0 then utility outcome who else
        disqualifiedPayoff who) :=
  setup.failuresUnprofitable_of_disqualifiedPayoff parameter utility disqualifiedPayoff below

/-- info: 'Vegas.Paper.failures_unprofitable_of_disqualifiedPayoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.failures_unprofitable_of_disqualifiedPayoff

omit [Finite Player] initialFinite in
include wellFormed in
/-- When failures are unprofitable in all outcomes, disqualifications are unprofitable in every
play. -/
theorem Vegas.Paper.disqualification_unprofitable_of_failures
    (admission : AdmissionRules setup.program)
    (unprofitable : setup.FailuresUnprofitable parameter utility) :
    setup.DisqualificationUnprofitable admission parameter utility :=
  unprofitable.disqualificationUnprofitable setup wellFormed admission

/-- info: 'Vegas.Paper.disqualification_unprofitable_of_failures' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.disqualification_unprofitable_of_failures

local notation "full" => AdmissionRules.full setup.program

local notation "relaxedDependencies" =>
  setup.dataflowGraph.bindingDependencies setup.revealDependencies

omit [Finite Player] initialFinite in
/-- The relaxed graph, which orders neither independent bindings nor independent reveals, is a
dependency choice. -/
theorem Vegas.Paper.relaxed_graph_dependency_choice :
    (setup.dataflowGraph.withDependencies relaxedDependencies).RevealRelaxedOrdered :=
  setup.programOrderGraph.relaxReveals.relaxBindings_revealRelaxedOrdered
    (setup.programOrderGraph.relaxReveals_revealRelaxedOrdered
      (toProgramOrderGraph_barrierOrdered setup.program).revealRelaxedOrdered)

/-- info: 'Vegas.Paper.relaxed_graph_dependency_choice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.relaxed_graph_dependency_choice

section ConcurrentGraph

variable (deps : setup.dataflowGraph.Dependencies)
  (relaxed : (setup.dataflowGraph.withDependencies deps).RevealRelaxedOrdered)
  (abstract : Profile setup.abstractModel.behavioralSignature)
  (target : Profile (setup.disqualificationModel
    (AdmissionRules.full setup.program)).behavioralSignature)
  (agrees : (setup.abstractRestriction
    (AdmissionRules.full setup.program)).ExtendsProfile abstract target)
  (attempting : ∀ who, Attempting setup.program
    (setup.decodeBehavioralProfile (AdmissionRules.full setup.program) target who))
  (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler)

local notation "clients" => compilePrescribedProfile setup.program deps
  (setup.decodeBehavioralProfile (AdmissionRules.full setup.program) target)
local notation "graphGame" => EventGraph.gameForm (setup.dataflowGraph.withDependencies deps)
  (setup.graphInputs deps) scheduler

include finite wellFormed initialFinite relaxed agrees attempting in
/-- When failures are unprofitable, a profile is an approximate Nash equilibrium of the game
exactly when its translation is one of the graph game, for every dependency choice and public
scheduler and for the same payoffs. -/
theorem Vegas.Paper.concurrent_graph_nash_iff
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound)
    (unprofitable : setup.FailuresUnprofitable parameter utility) (ε : ℝ) :
    IsεNash (setup.abstractModel.toBehavioralGameForm horizon)
        (fun final => terminalConfigPayoff setup base final.state) ε abstract ↔
      IsεNash graphGame (setup.graphTerminalPayoff deps parameter utility) ε clients :=
  setup.compileAbstractExtension_isεNash_iff deps relaxed finite wellFormed parameter utility
    abstract target agrees attempting scheduler bounded unprofitable ε

/-- info: 'Vegas.Paper.concurrent_graph_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_graph_nash_iff

include finite wellFormed initialFinite relaxed agrees attempting in
/-- An approximate Nash equilibrium of the graph game comes from one of the game, even when
failures are profitable. -/
theorem Vegas.Paper.nash_of_concurrent_graph (ε : ℝ)
    (equilibrium : IsεNash graphGame (setup.graphTerminalPayoff deps parameter utility) ε clients) :
    IsεNash (setup.abstractModel.toBehavioralGameForm horizon)
      (fun final => terminalConfigPayoff setup base final.state) ε abstract :=
  setup.isεNash_of_compileAbstractExtension deps relaxed finite wellFormed parameter utility
    abstract target agrees attempting scheduler ε equilibrium

/-- info: 'Vegas.Paper.nash_of_concurrent_graph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.nash_of_concurrent_graph

include wellFormed relaxed agrees attempting in
omit initialFinite in
/-- The translation of every profile keeps its joint law of terminal configuration and payoffs,
and on its plays no player is disqualified and no reveal fails. -/
theorem Vegas.Paper.concurrent_graph_distribution :
    (∀ outcome ∈ ((graphGame).play clients).support,
      (setup.graphSourceConfig deps outcome).disqualified = ∅ ∧
        NoFailedReveals setup (setup.graphSourceConfig deps outcome)) ∧
      ((graphGame).play clients).map (fun outcome => (some (setup.graphSourceConfig deps outcome),
          setup.graphTerminalPayoff deps parameter utility outcome)) =
        (setup.abstractModel.runBehavioral abstract horizon).map
          (fun final => (setup.terminalConfig? final.state,
            terminalConfigPayoff setup base final.state)) :=
  ⟨setup.compileAbstractExtension_clean deps relaxed wellFormed abstract target agrees attempting
      scheduler,
    setup.compileAbstractExtension_payoff_distribution deps relaxed wellFormed parameter utility
      abstract target agrees attempting scheduler⟩

/-- info: 'Vegas.Paper.concurrent_graph_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_graph_distribution

end ConcurrentGraph

section ConcurrentLedger

variable (deps : setup.dataflowGraph.Dependencies)
  (relaxed : (compiledGraph setup deps).RevealRelaxedOrdered)
  (abstract : Profile setup.abstractModel.behavioralSignature)
  (target : Profile (setup.disqualificationModel
    (AdmissionRules.full setup.program)).behavioralSignature)
  (agrees : (setup.abstractRestriction
    (AdmissionRules.full setup.program)).ExtendsProfile abstract target)
  (duration : (compiledGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.LeakRule Player
    (EnvelopeContent (compiledGraph setup deps)))
  {ledgerHorizon turns : Nat}
  (builder : (ledgerApplication setup deps duration leaks).Builder)
  (bound : (compiledGraph setup deps).EventId → Nat)
  {delay : (compiledGraph setup deps).EventId → Nat}
  (timely : TimelyBuilder (ledgerDeadlines setup deps duration) leaks
    (ledgerInitialDistribution setup deps) ledgerHorizon builder delay bound)
  (meets : MeetsDeadlines (ledgerDeadlines setup deps duration) delay bound)

/-- Play on the ledger with concurrent events, for given clients. -/
abbrev Vegas.Paper.concurrentRun
    (players : Player → (ledgerApplication setup deps duration leaks).Policy) :=
  (ledgerApplication setup deps duration leaks).roundsFrom (ledgerInitialDistribution setup deps)
    builder players ledgerHorizon

/-- The terminal configuration decoded from a play, with completions in program order. -/
abbrev Vegas.Paper.concurrentConfig?
    (final : (ledgerApplication setup deps duration leaks).Execution) :=
  rankedSourceConfig? setup deps duration leaks
    ((ledgerApplication setup deps duration leaks).finished final)

/-- The prefix clients of a profile, deciding at the turns that `timing` selects. -/
abbrev Vegas.Paper.concurrentClients (timing : TurnTiming (compiledGraph setup deps) turns) :=
  turnPolicy (ledgerDeadlines setup deps duration) leaks bound turns timing
    (effectiveOpening (compilePrescribedProfile setup.program deps
      (setup.decodeBehavioralProfile (AdmissionRules.full setup.program) target)))

local notation "firstTurn" => firstTurnTiming (turns := turns)
local notation "ledgerPlay" => ledgerGame setup deps duration leaks builder ledgerHorizon
local notation "ledgerPayoff" => setup.graphConfigPayoff deps parameter utility

include finite wellFormed initialFinite relaxed agrees timely meets in
/-- When failures are unprofitable, a profile is an approximate Nash equilibrium of the game
exactly when its prefix clients are one of the concurrent ledger game, against arbitrary ledger
strategies and for the same payoffs. -/
theorem Vegas.Paper.concurrent_ledger_nash_iff
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound)
    (unprofitable : setup.FailuresUnprofitable parameter utility) (ε : ℝ) :
    IsεNash (setup.abstractModel.toBehavioralGameForm horizon)
        (fun final => terminalConfigPayoff setup base final.state) ε abstract ↔
      IsεNash ledgerPlay ledgerPayoff ε
        (concurrentClients setup deps target duration leaks bound firstTurn) :=
  ledger_compileAbstractExtension_isεNash_iff setup deps duration leaks builder bound timely
    relaxed wellFormed meets parameter utility abstract target agrees finite bounded unprofitable
    turns ε

/-- info: 'Vegas.Paper.concurrent_ledger_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_ledger_nash_iff

include finite wellFormed initialFinite relaxed agrees timely meets in
/-- An approximate Nash equilibrium of prefix clients comes from one of the game, even when
failures are profitable. -/
theorem Vegas.Paper.nash_of_concurrent_ledger
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound) (ε : ℝ)
    (equilibrium : IsεNash ledgerPlay ledgerPayoff ε
      (concurrentClients setup deps target duration leaks bound firstTurn)) :
    IsεNash (setup.abstractModel.toBehavioralGameForm horizon)
      (fun final => terminalConfigPayoff setup base final.state) ε abstract :=
  isεNash_of_ledger_compileAbstractExtension setup deps duration leaks builder bound timely
    relaxed wellFormed meets parameter utility abstract target agrees finite bounded turns ε
    equilibrium

/-- info: 'Vegas.Paper.nash_of_concurrent_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.nash_of_concurrent_ledger

include wellFormed relaxed agrees timely meets in
omit initialFinite in
/-- The prefix clients of every profile keep its joint law of terminal configuration and payoffs,
and on their plays every event completes, no player is disqualified and no reveal fails. -/
theorem Vegas.Paper.concurrent_ledger_distribution :
    let run := concurrentRun setup deps duration leaks (ledgerHorizon := ledgerHorizon) builder
      (concurrentClients setup deps target duration leaks bound firstTurn)
    (∀ final ∈ run.support,
      final.application.config.cut.Terminal ∧ final.application.config.disqualified = ∅ ∧
        ∃ terminal, concurrentConfig? setup deps duration leaks final = some terminal ∧
          NoFailedReveals setup terminal) ∧
      run.map (fun final =>
        (concurrentConfig? setup deps duration leaks final,
          (ledgerPayoff) final.application.config)) =
        (setup.abstractModel.runBehavioral abstract horizon).map
          (fun final => (setup.terminalConfig? final.state,
            terminalConfigPayoff setup base final.state)) :=
  ledger_compileAbstractExtension_payoff_distribution setup deps duration leaks builder bound
    timely relaxed wellFormed meets parameter utility abstract target agrees turns

/-- info: 'Vegas.Paper.concurrent_ledger_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_ledger_distribution

include finite wellFormed initialFinite relaxed agrees timely meets in
/-- Prefix clients that defer satisfy both directions up to twice the deferral times the width
of the payoffs, and keep the joint law within the deferral in total variation. -/
theorem Vegas.Paper.concurrent_ledger_deferred
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound)
    (unprofitable : setup.FailuresUnprofitable parameter utility)
    (timing : TurnTiming (compiledGraph setup deps) turns) (low : Player → ℝ) (width : ℝ)
    (within : ∀ who config,
      (ledgerPayoff) config who ∈ Set.Icc (low who) (low who + width)) (ε : ℝ) :
    let deferring := concurrentClients setup deps target duration leaks bound timing
    let slack := (timing.deferralError + timing.deferralError) * width
    let gameNash := IsεNash (setup.abstractModel.toBehavioralGameForm horizon)
      (fun final => terminalConfigPayoff setup base final.state)
    (gameNash ε abstract → IsεNash ledgerPlay ledgerPayoff (ε + slack) deferring) ∧
      (IsεNash ledgerPlay ledgerPayoff ε deferring → gameNash (ε + slack) abstract) ∧
      PMF.WithinTV timing.deferralError
        ((concurrentRun setup deps duration leaks (ledgerHorizon := ledgerHorizon) builder
          deferring).map fun final =>
          (concurrentConfig? setup deps duration leaks final,
            (ledgerPayoff) final.application.config))
        ((setup.abstractModel.runBehavioral abstract horizon).map
          fun final => (setup.terminalConfig? final.state,
            terminalConfigPayoff setup base final.state)) := by
  have both := ledger_compileAbstractExtension_isεNash_approximate setup deps duration leaks
    builder bound timely relaxed wellFormed meets parameter utility abstract target agrees
    timing finite bounded low width within unprofitable ε
  exact ⟨both.1, both.2, ledger_compileAbstractExtension_payoff_withinTV setup deps duration leaks
    builder bound timely relaxed wellFormed meets parameter utility abstract target agrees
    timing⟩

/-- info: 'Vegas.Paper.concurrent_ledger_deferred' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.concurrent_ledger_deferred

end ConcurrentLedger

omit [Finite Player] initialFinite in
/-- Every abstract profile has an extension that opens at every reveal. -/
theorem Vegas.Paper.exists_attempting_extension
    (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature) :
    ∃ target : Profile (setup.disqualificationModel admission).behavioralSignature,
      (setup.abstractRestriction admission).ExtendsProfile abstract target ∧
        ∀ who, Attempting setup.program (setup.decodeBehavioralProfile admission target who) :=
  setup.exists_attempting_extension admission abstract

/-- info: 'Vegas.Paper.exists_attempting_extension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.exists_attempting_extension

end Forfeits
end Source

/-! Complete graph event orders depend only on dependencies. The source-information
compiler additionally imposes the total program order. -/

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

/-! Every supported program-order graph run follows program order
under every public scheduler.
Compiled profiles retain the complete source configuration law. Approximate Nash
equilibrium is preserved and reflected with the same error for every utility of
the public source outcome. -/

theorem Vegas.Paper.toProgramOrderGraph_runs_follow_program_order
    (program : SourceProgram Player L Γ openNames) :
    let infoGraph := toProgramOrderGraph program
    ∀ (scheduler : infoGraph.PublicScheduler) (profile : infoGraph.BehavioralProfile)
      (inputs : infoGraph.Inputs) (final : infoGraph.Config),
      final ∈ (infoGraph.runPolicies scheduler profile inputs).support →
        final.history.map (fun completion => completion.event.val) =
          List.range (eventCount program) :=
  Vegas.toProgramOrderGraph_runs_follow_program_order program

/-- info: 'Vegas.Paper.toProgramOrderGraph_runs_follow_program_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.toProgramOrderGraph_runs_follow_program_order

theorem Vegas.Paper.scheduled_terminalConfig_distribution_eq
    (program : SourceProgram Player L Γ openNames) :
    let infoGraph := toProgramOrderGraph program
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
    (scheduler : setup.programOrderGraph.PublicScheduler)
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
theorem Vegas.Paper.eventGame_private_observation_iff {Observation : Type}
    (setup : Setup (Player := Player) (L := L))
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (scheduler : setup.programOrderGraph.PublicScheduler)
    (read : Config Player L setup.program.terminalCtx → Observation)
    (utility : Observation → Player → ℝ) (ε : ℝ) (profile : BehavioralProfile setup.program) :
    IsεNash (setup.eventGame scheduler)
        (fun outcome who => utility (read (terminalConfig setup.program outcome)) who)
        ε (compileEventProfile setup.program profile) ↔
      IsεNash (setup.observedGameForm read) utility ε profile :=
  setup.observedEventGame_isεNash_iff finite scheduler read utility ε profile

/-- info: 'Vegas.Paper.eventGame_private_observation_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.eventGame_private_observation_iff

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

/-! A ledger protocol control exposes a graph configuration. Each raw transition
follows a finite graph path, and initialized histories retain graph reachability.
A ledger completion guarantee additionally makes every terminal field available. -/

section OnLedger

variable {graph : EventGraph Player L}
variable (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

theorem Vegas.Paper.reactive_protocol_graph_refinement
    (inputs : PMF graph.Inputs) (horizon : ℕ)
    (builder : (reactiveApplication deadlines leaks).Builder) :
    let ledger := reactiveApplication deadlines leaks
    let initial := inputs.map Ledger.State.initial
    let protocol := ledger.protocol initial horizon builder
    let configAt := fun control : ledger.Control => control.execution.application.config
    (∀ before after joint,
      some after ∈ (ledger.transition initial horizon builder (some before) joint).support →
        Relation.ReflTransGen EventGraph.Config.Step (configAt before) (configAt after)) ∧
    ∀ control, protocol.Trace (some control) →
      (∃ input ∈ inputs.support, (configAt control).Reachable input) ∧
      (CompletesPlay deadlines leaks initial horizon builder →
        protocol.terminal (some control) →
        (configAt control).cut.Terminal ∧ ∀ field, ((configAt control).store field).isSome) :=
  Vegas.Ledger.reactive_protocol_graph_refinement deadlines leaks inputs horizon builder

/-- info: 'Vegas.Paper.reactive_protocol_graph_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.reactive_protocol_graph_refinement

/-- Reporting only the first observed violation per sender preserves the full
charge-vector law under batch capture and delivery and satisfies role coverage. -/
theorem Vegas.Paper.firstCountReports_audit
    (capture delivery : Set.Icc (0 : ℝ) 1) :
    let collector := thinnedFirstCountReports (graph := graph) capture delivery
    CountEvidenceCoverage collector (fun _ => capture.val) (fun _ => delivery.val) ∧
    (∀ seen who,
      (firstCountReports (graph := graph) seen).filter (fun item => item.2.sender == who) =
        (seen.find? (fun item => item.2.sender == who && !countPermits item.1 item.2)).toList) ∧
    ∀ traffic : List (reactiveApplication deadlines leaks).TrafficRecord,
      countAudit deadlines leaks collector.sample traffic = countAudit deadlines leaks
        (EvidenceCollector.thinned capture delivery).sample traffic :=
  ⟨thinnedFirstCountReports_coverage capture delivery, filter_firstCountReports_sender,
    thinnedFirstCountReports_audit deadlines leaks capture delivery⟩

/-- info: 'Vegas.Paper.firstCountReports_audit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.firstCountReports_audit

/-- An authentic archive can certify forbidden packets by checking earlier sender serials. -/
theorem Vegas.Paper.observed_count_reports
    (network : MessageNetwork Player (EnvelopeContent graph))
    (unique : network.UniqueIds) (seen : List (Message Player (EnvelopeContent graph)))
    (authentic : seen ⊆ network.inputs) (message : Message Player (EnvelopeContent graph)) :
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
    (initial : PMF (Ledger.State graph)) (horizon : ℕ)
    (builder : (reactiveApplication deadlines leaks).Builder)
    (control : (reactiveApplication deadlines leaks).Control)
    (trace : ((reactiveApplication deadlines leaks).protocol initial horizon builder).Trace
      (some control))
    (sender : Player) (seen : List (Message Player (EnvelopeContent graph)))
    (authentic : seen ⊆ control.execution.network.inputs)
    (complete : ∀ m ∈ control.execution.network.inputs, m.sender = sender → m ∈ seen) :
    ((observedCountReports seen).find? (fun m => m.sender == sender)).isSome ↔
      ∃ m ∈ control.execution.network.inputs, m.sender = sender ∧
        countPermits control.execution.network.inputs m = false :=
  observedCountReports_sender_history deadlines leaks initial horizon builder control trace
    sender seen authentic complete

/-- info: 'Vegas.Paper.sender_archive_report' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sender_archive_report

/-- The same observed binding packet has opposite count verdicts across two histories. -/
theorem Vegas.Paper.ambiguous_binding_report
    (sender : Player) (event : graph.EventId)
    (owned : bindingOwnedBy graph sender event = true) (raw : Raw L) :
    ∃ (message first prior : Message Player (EnvelopeContent graph)),
      message.id = (sender, 1) ∧ first.id = (sender, 0) ∧ prior.id = first.id ∧
      message.payload = ⟨.commitment event (sender, .prepared 0), none, some ⟨event⟩⟩ ∧
      first.payload.packet = .malformed raw ∧ prior.payload = message.payload ∧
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
    (actual seen : List (Message Player (EnvelopeContent graph))) (authentic : seen ⊆ actual)
    (message : Message Player (EnvelopeContent graph)) (event binding : graph.EventId)
    (handle : Handle graph) (raw : Raw L)
    (packet : message.payload.packet = .opening event handle raw)
    (resolves : match nodeView graph event with
      | .resolve _ _ ref .. => ref.field = .inr binding
      | _ => False)
    (lawful : countPermits actual message = true) :
    countPermits seen message = true ↔ ∃ prior, EarlierOwnPacket seen message prior ∧
      prior.payload.packet = .commitment binding handle :=
  opening_permitted_iff_commitment_observed actual seen authentic message event binding handle raw
    packet resolves lawful

/-- info: 'Vegas.Paper.opening_report_predecessor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.opening_report_predecessor

/-- A forbidden submission can leave the entire passive observation unchanged. -/
theorem Vegas.Paper.unobserved_submission
    (sender observer : Player) (packet : Packet graph) :
    let net : MessageNetwork Player (EnvelopeContent graph) := .empty
    let (message, after) := net.submit sender ⟨packet, none, none⟩
    message ∈ after.inputs ∧ countPermits after.inputs message = false ∧
      after.observe observer = net.observe observer :=
  forbiddenSubmission_sameView sender observer packet

/-- info: 'Vegas.Paper.unobserved_submission' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unobserved_submission

/-- Extending bounded inclusion to early watcher reports gives conditional delivery rate one. -/
theorem Vegas.Paper.protected_report_delivery
    (collector : EvidenceCollector (CountEvidence graph)) (observationRate : Player → ℝ)
    (capture : ∀ actual who, actual ∈ countViolation who → observationRate who ≤
      ((collector.observations actual).toOuterMeasure (countViolation who)).toReal)
    (inclusion : ∀ actual, ∀ seen ∈ (collector.observations actual).support,
      ∀ reports ∈ (collector.reports seen).support, ∀ item ∈ firstCountReports seen,
      ∃ report ∈ reports, report.evidence = item ∧
        report.includedAt ≤ report.submittedAt + collector.window.inclusionBound) :
    CountEvidenceCoverage collector observationRate (fun _ => 1) :=
  countEvidenceCoverage_of_bounded_report_delay collector observationRate capture inclusion

/-- info: 'Vegas.Paper.protected_report_delivery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.protected_report_delivery

/-- With unrestricted inclusion delay, the sharp uniform collection bound is zero. -/
theorem Vegas.Paper.uniform_count_collection_bound
    (window : ChallengeWindow) (actual : List (CountEvidence graph)) (sender : Player)
    (bound : ℝ) :
    (∀ collector : EvidenceCollector (CountEvidence graph), collector.window = window →
      collector.observations actual = PMF.pure actual →
      (∀ reports ∈ (collector.reports actual).support,
        reports.map EvidenceReport.evidence = actual ∧ ∀ r ∈ reports, r.submittedAt = 0) →
      bound ≤ ((collector.sample actual).toOuterMeasure (countViolation sender)).toReal) ↔
      bound ≤ 0 :=
  EvidenceCollector.uniform_collection_bound_iff window actual (countViolation sender)
    (by simp [countViolation]) bound

/-- info: 'Vegas.Paper.uniform_count_collection_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.uniform_count_collection_bound

end OnLedger

/-! The ordinary ledger compiler uses actual first-turn clients, including
silent omission and withholding followed by expiry. The law of its terminal configuration records
the complete typed source state and the record of disqualifications. The following law
quantifies over every observation of that joint result and every source profile.
`TimelyBuilder` requires bounded reaction, protected inclusion of an
owner's sole submitted identifier, and completion on initialized legal terminal
histories. `MeetsDeadlines` requires `delay event + bound event < duration event`
for each owned event; both conditions concern the supplied builder and ledger. -/

section OrdinaryCompiler

open Vegas.Paper

theorem Vegas.Paper.compiledClient_observation_distributions_eq
    {setup : Setup (Player := Player) (L := L)}
    (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    {horizon turns : ℕ} (builder : (application setup deadlines leaks).Builder)
    (delay bound : setup.programOrderGraph.EventId → ℕ)
    (timely : TimelyBuilder deadlines leaks (initialDistribution setup)
      horizon builder delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (original : BehavioralProfile setup.program) {Outcome : Type u}
    (read : State L setup.program.terminalCtx × Disqualifications Player → Outcome) :
    let ledger := application setup deadlines leaks
    let clients := compiledClient setup setup.programOrderDependencies deadlines.duration
      leaks bound turns firstTurnTiming
      (setup.program.normalizeAttemptProfile original)
    let ledgerRun := ledger.roundsFrom (initialDistribution setup) builder clients horizon
    let decoded := fun execution => sourceConfig? setup deadlines leaks (ledger.finished execution)
    let observe := fun terminal : TerminalConfig setup => read
        (terminal.state, terminal.disqualifications)
    let clientDistribution := (ledgerRun.map decoded).map (Option.map observe)
    let sourceDistribution := (setup.run original).map (fun terminal => some (observe terminal))
    let graphRun := (setup.programOrderGraph.canonicalGame
      (setup.initialDistribution.map setup.eventInputs)).play
        (compileEventProfile setup.program original)
    let graphDistribution :=
      graphRun.map (fun terminal => some (observe (terminalConfig setup.program terminal)))
    clientDistribution = sourceDistribution ∧ clientDistribution = graphDistribution := by
  intro ledger clients ledgerRun decoded observe clientDistribution sourceDistribution
    graphRun graphDistribution
  refine ⟨?_, ?_⟩
  · simpa only [clientDistribution, sourceDistribution, ledgerRun, decoded, observe, PMF.map_comp,
      Function.comp_def] using
      Vegas.compiledClient_source_observation_distribution_eq deadlines leaks builder
        delay bound original
        timely meets read
  · simpa only [clientDistribution, graphDistribution, ledgerRun, decoded, observe, graphRun,
      PMF.map_comp, Function.comp_def] using
      Vegas.compiledClient_graph_observation_distribution_eq deadlines leaks builder
        delay bound original
        timely meets read

/-- info: 'Vegas.Paper.compiledClient_observation_distributions_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.compiledClient_observation_distributions_eq

/-- Against the first-turn clients of an arbitrary source profile, one source
deviation against the original opponents matches every unilateral ledger deviation
in the joint law of typed variables and disqualifications along the event boundaries, and
at termination. -/
theorem Vegas.Paper.deviation_preserves_state_and_disqualifications [Fintype Player]
    (setup : Setup (Player := Player) (L := L))
    (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    (horizon : ℕ) (builder : (application setup deadlines leaks).Builder)
    (delay bound : setup.programOrderGraph.EventId → ℕ) (turns : ℕ)
    (timely : TimelyBuilder deadlines leaks (initialDistribution setup)
      horizon builder delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (original : BehavioralProfile setup.program)
    (who : Player) (deviation : (application setup deadlines leaks).Policy) :
    let players := Function.update
      (compiledClient setup setup.programOrderDependencies deadlines.duration
        leaks bound turns firstTurnTiming
        (setup.program.normalizeAttemptProfile original)) who deviation
    ∃ policy : BehavioralPolicy who setup.program,
      (∀ count, count ≤ eventCount setup.program →
        boundaryPath (graph := setup.dataflowGraph) deadlines leaks builder players
          (setup.initialDistribution.map setup.eventInputs) horizon count (fun i cfg =>
            (orderedPrefix? setup i cfg).map (ProtocolState.prefixState setup.program)) =
          setup.initialDistribution.bind fun initial =>
            observedPath (fun _ => ProtocolState.behavioralStateStep setup.program
                (Function.update original who policy))
              (fun _ point => some (ProtocolState.prefixState setup.program point)) 0 count
              (ProtocolState.entry setup.program (Config.initial initial))) ∧
      ((application setup deadlines leaks).roundsFrom (initialDistribution setup) builder
        players horizon).map (fun execution =>
          (sourceConfig? setup deadlines leaks
            ((application setup deadlines leaks).finished execution)).map
              (fun final => (final.state, final.disqualifications))) =
        (setup.run (Function.update original who policy)).map
          (fun final => some (final.state, final.disqualifications)) :=
  Vegas.asyncClientDeviation_path_and_finalState_distributions_eq setup deadlines leaks horizon
    builder delay bound turns timely meets original who deviation

/-- info: 'Vegas.Paper.deviation_preserves_state_and_disqualifications' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.deviation_preserves_state_and_disqualifications

/-- On the program-order graph, the full admission rule and the ledger
offer exactly the same laws of terminal typed variables and disqualifications to a
single deviator facing compiled opponents. -/
theorem Vegas.Paper.unilateral_finalState_range_eq
    (setup : Setup (Player := Player) (L := L))
    (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    {horizon turns : Nat} (builder : (application setup deadlines leaks).Builder)
    (delay bound : setup.programOrderGraph.EventId → Nat)
    (timely : TimelyBuilder deadlines leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (original : BehavioralProfile setup.program) (who : Player) :
    let clients := fun profile => compiledClient setup setup.programOrderDependencies
      deadlines.duration leaks bound turns firstTurnTiming
      (normalizeAttemptProfile setup.program profile)
    let app := application setup deadlines leaks
    let target := fun (deviation : app.Policy) =>
      (app.roundsFrom (initialDistribution setup) builder
        (Function.update (clients original) who deviation) horizon).map fun execution =>
          (sourceConfig? setup deadlines leaks (app.finished execution)).map
            (fun final => (final.state, final.disqualifications))
    let source := fun (replacement : BehavioralPolicy who setup.program) =>
      (setup.run (Function.update original who replacement)).map
        (fun final => some (final.state, final.disqualifications))
    Set.range target = Set.range source :=
  Vegas.asyncClientDeviation_finalState_range_eq setup deadlines leaks builder delay bound timely
    meets original who

/-- info: 'Vegas.Paper.unilateral_finalState_range_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unilateral_finalState_range_eq

/-- With two players, whenever one runs its first-turn client, the law of typed variables and
disqualifications is that of a source profile under the full rule that keeps its strategy. -/
theorem Vegas.Paper.twoPlayer_client_finalState_distribution
    (setup : Setup (Player := Bool) (L := L))
    {duration : setup.programOrderGraph.EventId → Nat}
    (leaks : MessageNetwork.LeakRule Bool (EnvelopeContent setup.programOrderGraph))
    {horizon : Nat} {builder : (application setup ⟨duration⟩ leaks).Builder}
    {delay bound : setup.programOrderGraph.EventId → Nat}
    (timely : TimelyBuilder ⟨duration⟩ leaks (initialDistribution setup) horizon builder
      delay bound)
    (meets : MeetsDeadlines ⟨duration⟩ delay bound) (turns : Nat)
    (source : BehavioralProfile setup.program) (who : Bool)
    (players : Bool → (application setup ⟨duration⟩ leaks).Policy)
    (usesClient : players who = compiledClient setup setup.programOrderDependencies duration
      leaks bound turns firstTurnTiming
      (normalizeAttemptProfile setup.program source) who) :
    ∃ matched : BehavioralProfile setup.program, matched who = source who ∧
      (((application setup ⟨duration⟩ leaks).roundsFrom (initialDistribution setup) builder
        players horizon).map fun e => (sourceConfig? setup ⟨duration⟩ leaks
          ((application setup ⟨duration⟩ leaks).finished e)).map fun z =>
            (z.state, z.disqualifications)) =
        (setup.run matched).map (fun z => some (z.state, z.disqualifications)) :=
  Vegas.twoPlayer_client_finalState_distribution setup leaks timely meets turns source who players
    usesClient

/-- info: 'Vegas.Paper.twoPlayer_client_finalState_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoPlayer_client_finalState_distribution

end OrdinaryCompiler

end SourceAndGraph

section LedgerNash

open Vegas Vegas.SourceProgram GameTheory GameTheory.Protocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Vegas.Ledger

section Asynchronous
variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (ledger : LedgerSetup Player L)
  (admission : AdmissionRules ledger.setup.program)
  {Parameter : Type} (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
  (sample : List (SettledEvidence ledger.setup ledger.setup.programOrderDependencies) →
    PMF (List (SettledEvidence ledger.setup ledger.setup.programOrderDependencies))) (deposit :
      Player → ℝ)

/-- The bounded raw ledger game, with every response admitted by the message bounds. -/
abbrev Vegas.Paper.ledgerModel :=
  ledger.rawMenu.information (ledgerInitialDistribution ledger.setup
    ledger.setup.programOrderDependencies)
      ledger.horizon ledger.builder

open Vegas.Paper

/-- Approximate Nash equilibrium of the game with disqualification. -/
def Vegas.Paper.disqualificationNash (ε : ℝ)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) : Prop :=
  IsεNash ((ledger.disqualificationModel admission).toBehavioralGameForm
      (ledger.setup.program.instructionCount + 1))
      (fun final => terminalConfigPayoff ledger.setup
        (terminalPayoff ledger.setup parameter utility) final.state) ε source

/-- Approximate Nash equilibrium of the abstract game. -/
def Vegas.Paper.abstractNash (ε : ℝ)
    (abstract : Profile ledger.setup.abstractModel.behavioralSignature) : Prop :=
  IsεNash (ledger.setup.abstractModel.toBehavioralGameForm
      (ledger.setup.program.instructionCount + 1))
      (fun final => terminalConfigPayoff ledger.setup
        (terminalPayoff ledger.setup parameter utility) final.state) ε
    abstract

/-- The settled payoffs: the audit charges its deposits against the base payoffs. -/
def Vegas.Paper.ledgerSettlement :=
  TerminalAudit.settlement
      (ledgerBaseUtility ledger.setup ledger.setup.programOrderDependencies ledger.duration
        ledger.leaks
        (fun terminal => utility (ledger.setup.parameterOutcome parameter terminal)))
      ((auditObservation (ledgerDeadlines ledger.setup
        ledger.setup.programOrderDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.programOrderDependencies ledger.duration
        ledger.leaks sample) deposit

/-- Audited utility on the ledger state, using the declared terminal payoff. -/
def Vegas.Paper.ledgerUtility :=
  TerminalAudit.utility
      (ledgerBaseUtility ledger.setup ledger.setup.programOrderDependencies ledger.duration
        ledger.leaks
        (fun terminal => utility (ledger.setup.parameterOutcome parameter terminal)))
      ((auditObservation (ledgerDeadlines ledger.setup
        ledger.setup.programOrderDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.programOrderDependencies ledger.duration
        ledger.leaks sample) deposit

/-- Expected utility under the same audit and bounded raw ledger game. -/
def Vegas.Paper.ledgerNash (ε : ℝ)
    (profile : Profile (ledgerModel ledger).behavioralSignature) : Prop :=
  IsεNash (ledger.gameForm ledger.rawMenu)
      (fun final who => ledgerUtility ledger parameter utility sample deposit final.state who)
      ε profile

/-- Joint law of terminal variables, disqualifications and realized audited payoffs. -/
def Vegas.Paper.ledgerJointDistribution
    (profile : Profile (ledgerModel ledger).behavioralSignature) :=
  (ledger.run ledger.rawMenu profile).bind fun final =>
      (ledgerSettlement ledger parameter utility sample deposit final.state).map fun payoffs =>
        ((ledgerSourceConfig? ledger.setup ledger.setup.programOrderDependencies ledger.duration
          ledger.leaks
          final.state).map (fun terminal => (terminal.state, terminal.disqualifications)), payoffs)

/-- The corresponding joint law of the abstract game. -/
def Vegas.Paper.abstractJointDistribution
    (abstract : Profile ledger.setup.abstractModel.behavioralSignature) :=
  (ledger.setup.abstractModel.runBehavioral abstract
      (ledger.setup.program.instructionCount + 1)).map fun final =>
        ((ledger.setup.terminalConfig? final.state).map
            (fun terminal => (terminal.state, terminal.disqualifications)),
          terminalConfigPayoff ledger.setup (terminalPayoff ledger.setup parameter utility)
              final.state)

/-- On the bounded raw ledger, clients have the joint distribution of results and settled payoffs of
the program, with any filling (`ClientFilling`), and a count audit charges nobody. -/
theorem Vegas.Paper.every_filling_faithful
    (values : ledger.bounds.CoversOutputValues)
    (slots : ∀ who, bindingEventCount ledger.setup.programOrderGraph who <
      ledger.bounds.candidateCount)
    (wellFormed : ledger.setup.WellFormed) (disqualifiedPayoff : Player → ℝ)
    (collector : EvidenceCollector (CountEvidence ledger.setup.programOrderGraph))
    (abstract : Profile ledger.setup.abstractModel.behavioralSignature)
    (filling : ClientFilling (.whole wellFormed) ⟨ledger.duration⟩ ledger.leaks ledger.bounds
      ledger.horizon ledger.builder) :
    let base := disqualificationBase ledger.setup ⟨ledger.duration⟩ parameter utility
      disqualifiedPayoff ledger.leaks
    let audit := countAudit ⟨ledger.duration⟩ ledger.leaks collector.sample
    let law := ledger.run ledger.rawMenu (rawClient filling abstract)
    (∀ final ∈ law.support, ∀ who,
      TerminalAudit.charge ledger.app.stateTraffic audit final.state who = 0) ∧
    law.bind (fun final =>
        (TerminalAudit.settlement base ledger.app.stateTraffic audit deposit final.state).map
          fun payoffs => (sourceConfig? ledger.setup ⟨ledger.duration⟩ ledger.leaks final.state,
            payoffs)) =
      (ledger.setup.abstractModel.runBehavioral abstract
        (instructionCount ledger.setup.program + 1)).map
          (programConfigAndPayoffs ledger.setup parameter utility disqualifiedPayoff) :=
  ledger.rawClient_settlement values slots _ parameter utility disqualifiedPayoff collector deposit
    filling abstract

/-- info: 'Vegas.Paper.every_filling_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.every_filling_faithful

/-- Let a player that is disqualified get a fixed payoff that is no better than what the program
gives it, and let deposits fund a count audit. Then the clients of a Nash equilibrium of the program
are a Nash equilibrium of the bounded raw ledger, with any filling (`ClientFilling`).
-/
theorem Vegas.Paper.nash_every_filling
    (values : ledger.bounds.CoversOutputValues)
    (slots : ∀ who, bindingEventCount ledger.setup.programOrderGraph who <
      ledger.bounds.candidateCount)
    (wellFormed : ledger.setup.WellFormed) (disqualifiedPayoff : Player → ℝ)
    (below : ∀ (h : ledger.setup.abstractProtocol.History) terminal,
      ledger.setup.terminalConfig? h.state = some terminal → ∀ who,
        disqualifiedPayoff who ≤ utility (ledger.setup.parameterOutcome parameter terminal) who)
    (collector : EvidenceCollector (CountEvidence ledger.setup.programOrderGraph))
    (capture delivery : Player → ℝ) (delivery_nonnegative : ∀ who, 0 ≤ delivery who)
    (coverage : CountEvidenceCoverage collector capture delivery)
    (deposit_nonnegative : ∀ who, 0 ≤ deposit who) :
    let base := disqualificationBase ledger.setup ⟨ledger.duration⟩ parameter utility
      disqualifiedPayoff ledger.leaks
    let Initial := initialDistribution ledger.setup
    (∀ (h : (ledger.onePacketMenu.protocol Initial ledger.horizon ledger.builder).TerminalHistory)
      (r : (ledger.rawMenu.protocol Initial ledger.horizon ledger.builder).TerminalHistory) who,
      base r.1.state who - base h.1.state who ≤ capture who * delivery who * deposit who) →
    ∀ (abstract : Profile ledger.setup.abstractModel.behavioralSignature) (ε : ℝ),
      abstractNash ledger parameter utility ε abstract →
    ∀ filling : ClientFilling (.whole wellFormed) ⟨ledger.duration⟩ ledger.leaks ledger.bounds
        ledger.horizon ledger.builder,
      IsεNash (ledger.gameForm ledger.rawMenu)
        (fun final => TerminalAudit.utility base ledger.app.stateTraffic
          (countAudit ⟨ledger.duration⟩ ledger.leaks collector.sample) deposit final.state) ε
        (rawClient filling abstract) := by
  intro base Initial funded abstract ε equilibrium filling
  exact ledger.isεNash_rawClient _ parameter utility disqualifiedPayoff collector capture delivery
    delivery_nonnegative coverage deposit deposit_nonnegative funded filling
    ((ledger.isεNash_client_iff_abstract values slots parameter utility disqualifiedPayoff
      wellFormed below abstract ε filling.late filling.unplanned).mpr equilibrium)

/-- info: 'Vegas.Paper.nash_every_filling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.nash_every_filling

variable (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
  (nonnegative : ∀ who, 0 ≤ deposit who)

include authentic nonnegative

/-- Deferral changes the Nash error by at most twice the law error times the payoff range. -/
theorem Vegas.Paper.isεNash_rawClientProfile_approximate
    {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (low : Player → ℝ) (range : ℝ)
    (within : ledger.SettlementRange parameter utility sample deposit low (fun _ => range))
    (ε : ℝ) (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    let clients := ledger.clientProfile admission ledger.rawMenu timing source
    (disqualificationNash ledger admission parameter utility ε source →
      ledgerNash ledger parameter utility sample deposit
        (ε + 2 * timing.deferralError * range) clients) ∧
    (ledgerNash ledger parameter utility sample deposit ε clients →
      disqualificationNash ledger admission parameter utility
        (ε + 2 * timing.deferralError * range) source) := by
  exact ledger.isεNash_clientProfile_approximate ledger.rawMenu admission timing
    (ledger.rawMenu_admits admission timing) parameter utility sample authentic deposit
    nonnegative low range within ε source

/-- info: 'Vegas.Paper.isεNash_rawClientProfile_approximate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.isεNash_rawClientProfile_approximate

/-- Acting at the first turn preserves and reflects the same Nash error. -/
theorem Vegas.Paper.isεNash_firstTurnClientProfile_iff
    (turns : Nat)
    (ε : ℝ) (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    ledgerNash ledger parameter utility sample deposit ε
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source) ↔
      disqualificationNash ledger admission parameter utility ε source := by
  exact ledger.isεNash_firstTurnClientProfile_iff ledger.rawMenu admission parameter utility
    sample authentic deposit nonnegative turns (ledger.rawMenu_admits admission _) ε source

/-- info: 'Vegas.Paper.isεNash_firstTurnClientProfile_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.isεNash_firstTurnClientProfile_iff

/-- First-turn Nash correspondence against all ledger packet policies. -/
theorem Vegas.Paper.isεNash_unrestrictedClients_iff (turns : Nat) (ε : ℝ)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    IsεNash ledger.unrestrictedGame (ledgerUtility ledger parameter utility sample deposit)
      ε (ledger.unrestrictedClients admission turns source) ↔
      disqualificationNash ledger admission parameter utility ε source :=
  ledger.isεNash_unrestrictedClients_iff admission parameter utility sample authentic deposit
    nonnegative turns ε source

/-- info: 'Vegas.Paper.isεNash_unrestrictedClients_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.isεNash_unrestrictedClients_iff

omit authentic nonnegative in
/-- First-turn Nash correspondence without an auditor or a deposit. -/
theorem Vegas.Paper.unaudited_clients_iff (turns : Nat) (ε : ℝ)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    IsεNash ledger.unrestrictedGame (ledgerBaseUtility ledger.setup
        ledger.setup.programOrderDependencies ledger.duration ledger.leaks
        (fun state => utility (ledger.setup.parameterOutcome parameter state)))
      ε (ledger.unrestrictedClients admission turns source) ↔
      disqualificationNash ledger admission parameter utility ε source :=
  ledger.isεNash_unaudited_unrestrictedClients_iff admission parameter utility turns ε source

/-- info: 'Vegas.Paper.unaudited_clients_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unaudited_clients_iff

omit authentic nonnegative [Fintype Player] in
/-- Under every admission rule, one ledger deviator and one admitted source deviator
attain the same joint laws of the initial parameter, public variables and disqualifications. -/
theorem Vegas.Paper.deviation_parameterOutcome_range_eq [Finite Player] (turns : Nat)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player) :
    let clients := ledger.unrestrictedClients admission turns
    let observe := ledger.setup.parameterOutcome parameter
    Set.range (fun deviation => (ledger.unrestrictedGame.play
        (Profile.update (clients source) who deviation)).map fun state =>
        (sourceConfig? ledger.setup ⟨ledger.duration⟩ ledger.leaks state).map observe) =
      Set.range (fun replacement => ((ledger.disqualificationModel admission).runBehavioral
        (Profile.update source who replacement) (instructionCount ledger.setup.program + 1)).map
          fun h => (ledger.setup.terminalConfig? h.state).map observe) :=
  ledger.deviation_parameterOutcome_range_eq admission parameter turns source who

/-- info: 'Vegas.Paper.deviation_parameterOutcome_range_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.deviation_parameterOutcome_range_eq

omit authentic nonnegative in
/-- In a two-player unaudited ledger with bounded payoffs of the terminal configuration, if each
source strategy secures its value and payoffs never sum above the two values, every ledger Nash
equilibrium pays both players their values. -/
theorem Vegas.Paper.twoPlayer_nash_value
    (pair : LedgerSetup Bool L) (turns : Nat)
    (source : BehavioralProfile pair.setup.program)
    (pay : Option (State L pair.setup.program.terminalCtx × Disqualifications Bool) → Bool → ℝ)
    (value : Bool → ℝ) (bound : ℝ) (bounded : ∀ z i, |pay z i| ≤ bound)
    (ceiling : ∀ z, pay z false + pay z true ≤ value false + value true)
    (secures : ∀ i (other : BehavioralProfile pair.setup.program), other i = source i →
      value i ≤ expect (pair.setup.run other)
        (fun t => pay (some (t.state, t.disqualifications)) i))
    (players : Profile pair.unrestrictedGame.sig) :
    let read := fun state => (sourceConfig? pair.setup ⟨pair.duration⟩ pair.leaks
      state).map fun z => (z.state, z.disqualifications)
    let payoff := fun state => pay (read state)
    IsεNash pair.unrestrictedGame payoff 0 players →
      ∀ i, expect (pair.unrestrictedGame.play players) (payoff · i) = value i :=
  pair.twoPlayer_nash_value turns source pay value bound bounded ceiling secures players

/-- info: 'Vegas.Paper.twoPlayer_nash_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoPlayer_nash_value

omit nonnegative

/-- Every profile retains its joint terminal observation law within the deferral error. -/
theorem Vegas.Paper.clientSettlementDistribution_withinTV
    {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
    (terminalUtility : State L ledger.setup.program.terminalCtx × Disqualifications Player →
      Player → ℝ) :
    PMF.WithinTV timing.deferralError
      (ledger.clientSettlementDistribution admission timing source sample terminalUtility deposit)
      (ledger.sourceSettlementDistribution admission source terminalUtility) := by
  exact ledger.clientSettlementDistribution_withinTV admission timing source sample authentic
    terminalUtility deposit

/-- info: 'Vegas.Paper.clientSettlementDistribution_withinTV' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.clientSettlementDistribution_withinTV

/-- Monetary clients preserve actual receipts jointly with typed variables and disqualifications. -/
theorem Vegas.Paper.payout_firstTurnClientProfile_settlement_distribution_eq
    (turns : Nat) (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    ((ledger.run ledger.rawMenu
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source)).bind
          fun final =>
        (ledger.payoutSettlement sample deposit final.state).map fun receipts =>
          ((ledgerSourceConfig? ledger.setup ledger.setup.programOrderDependencies
            ledger.duration ledger.leaks
            final.state).map (fun terminal => (terminal.state, terminal.disqualifications)),
              receipts)) =
      (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map
        (fun terminal => (some (terminal.state, terminal.disqualifications),
          ledger.setup.transfers (ledger.setup.program.publicOutcome terminal))) := by
  exact ledger.payout_firstTurnClientProfile_settlement_distribution_eq admission sample authentic
    deposit turns source

/-- info: 'Vegas.Paper.payout_firstTurnClientProfile_settlement_distribution_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.payout_firstTurnClientProfile_settlement_distribution_eq

include nonnegative

section Abstract
variable (wellFormed : ledger.setup.WellFormed)
  (unprofitable : ledger.setup.DisqualificationUnprofitable admission parameter utility)
  (abstract : Profile ledger.setup.abstractModel.behavioralSignature)
  (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
  (agrees : (ledger.setup.abstractRestriction admission).ExtendsProfile abstract source)

include agrees

include wellFormed unprofitable in
omit authentic nonnegative in
/-- When disqualifications are unprofitable, a profile is an approximate Nash equilibrium of the
game exactly when its clients are one of the ledger game with no deposits and no audit, against
arbitrary ledger strategies and for the same payoffs. -/
theorem Vegas.Paper.unaudited_ledger_nash_iff (turns : Nat) (ε : ℝ) :
    IsεNash ledger.unrestrictedGame
        (ledgerBaseUtility ledger.setup ledger.setup.programOrderDependencies ledger.duration
          ledger.leaks
          (fun terminal => utility (ledger.setup.parameterOutcome parameter terminal)))
        ε (ledger.unrestrictedClients admission turns source) ↔
      abstractNash ledger parameter utility ε abstract :=
  ledger.abstract_unaudited_unrestrictedClients_isεNash_iff admission wellFormed parameter utility
    unprofitable abstract source agrees turns ε

/-- info: 'Vegas.Paper.unaudited_ledger_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unaudited_ledger_nash_iff

include wellFormed unprofitable in
/-- The same equivalence for settled payoffs, under an authentic audit and nonnegative deposits. -/
theorem Vegas.Paper.audited_ledger_nash_iff (turns : Nat) (ε : ℝ) :
    IsεNash ledger.unrestrictedGame (ledgerUtility ledger parameter utility sample deposit) ε
        (ledger.unrestrictedClients admission turns source) ↔
      abstractNash ledger parameter utility ε abstract :=
  ledger.abstract_unrestrictedClients_isεNash_iff admission wellFormed parameter utility
    unprofitable
    sample authentic deposit nonnegative abstract source agrees turns ε

/-- info: 'Vegas.Paper.audited_ledger_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.audited_ledger_nash_iff

include wellFormed unprofitable in
/-- The same equivalence when every ledger strategy is confined to the raw menu. -/
theorem Vegas.Paper.raw_menu_nash_iff (turns : Nat) (ε : ℝ) :
    ledgerNash ledger parameter utility sample deposit ε
        (ledger.clientProfile admission ledger.rawMenu
          (firstTurnTiming (turns := turns)) source) ↔
      abstractNash ledger parameter utility ε abstract :=
  ledger.abstract_firstTurnClientProfile_isεNash_iff admission wellFormed parameter utility
    unprofitable sample authentic deposit nonnegative abstract source agrees turns ε

/-- info: 'Vegas.Paper.raw_menu_nash_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.raw_menu_nash_iff

/-- An approximate Nash equilibrium of clients comes from one of the game, even when failures
are profitable. -/
theorem Vegas.Paper.nash_of_ledger_clients (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash ledger.unrestrictedGame
      (ledgerUtility ledger parameter utility sample deposit) ε
      (ledger.unrestrictedClients admission turns source)) :
    abstractNash ledger parameter utility ε abstract :=
  ledger.abstract_isεNash_of_unrestrictedClients admission parameter utility sample authentic
    deposit
    nonnegative abstract source agrees turns ε equilibrium

/-- info: 'Vegas.Paper.nash_of_ledger_clients' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.nash_of_ledger_clients

omit nonnegative in
/-- The clients of every profile keep its joint law of terminal configuration and settled payoffs.
-/
theorem Vegas.Paper.ledger_clients_distribution (turns : Nat) :
    ledgerJointDistribution ledger parameter utility sample deposit
        (ledger.clientProfile admission ledger.rawMenu
          (firstTurnTiming (turns := turns)) source) =
      abstractJointDistribution ledger parameter utility abstract :=
  ledger.abstract_firstTurnClientProfile_distribution admission parameter utility sample authentic
    deposit abstract source agrees turns

/-- info: 'Vegas.Paper.ledger_clients_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.ledger_clients_distribution

include wellFormed unprofitable in
/-- Clients that defer satisfy both directions up to twice the deferral times the width of the
settled payoffs, and keep the joint law within the deferral in total variation. -/
theorem Vegas.Paper.deferring_ledger_nash {turns : Nat}
    (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (low : Player → ℝ) (width : ℝ)
    (within : ledger.SettlementRange parameter utility sample deposit low (fun _ => width))
    (ε : ℝ) :
    let clients := ledger.clientProfile admission ledger.rawMenu timing source
    let slack := 2 * timing.deferralError * width
    (abstractNash ledger parameter utility ε abstract →
        ledgerNash ledger parameter utility sample deposit (ε + slack) clients) ∧
      (ledgerNash ledger parameter utility sample deposit ε clients →
        abstractNash ledger parameter utility (ε + slack) abstract) ∧
      PMF.WithinTV timing.deferralError
        (ledgerJointDistribution ledger parameter utility sample deposit clients)
        (abstractJointDistribution ledger parameter utility abstract) := by
  have both := ledger.abstract_rawClientProfile_isεNash_approximate admission wellFormed parameter
    utility unprofitable sample authentic deposit nonnegative abstract source agrees timing low
    width within ε
  exact ⟨both.1, both.2, ledger.abstract_rawClientProfile_withinTV admission parameter utility
    sample authentic deposit abstract source agrees timing⟩

/-- info: 'Vegas.Paper.deferring_ledger_nash' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.deferring_ledger_nash

end Abstract
end Asynchronous

end LedgerNash

section UnrestrictedClients

/-! # Sequential compilation to bounded ledger clients

`ClientSpec` packages the program, the ledger, the finite message alphabet, payoff bounds
and authentic evidence collection conditions. `ClientCompilation` retains the
selected raw assessment, its sequential equilibrium, absence of disqualifications
and charges, and the joint complete source-configuration/settled-payoff law.
Its refinement certificate retains the abstract strategy and actual replay
posterior at genuine source decisions. Every source history has an exact replay
preimage at every corresponding ledger site. The same retained ledger assessment
is sequentially rational, and matching continuations preserve complete normalized
histories jointly with actual settled payoffs through the audit and raw aliases.
-/


open Vegas Vegas.SourceProgram Vegas.Ledger Interaction
open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement

section Clients

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {Parameter : Type} {parameter : Vegas.State L setup.context → Parameter}

local notation "app" => application setup deadlines leaks
local notation "Initial" => initialDistribution setup
local notation "raw" => bounds.rawMenu deadlines leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) Initial horizon builder
local notation "sourceFuel" => instructionCount setup.program + 1

section Equilibrium

variable {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}

/-- The actual bounded-menu ledger equilibrium with a disqualification utility that depends on the
inputs. Funding compares terminal payoffs after subtracting each initial draw's own disqualification
utility. The original audit and deposit settle the unnormalized base payoffs. -/
theorem Vegas.Paper.abstract_raw_sequentialEquilibrium_inputDisqualification
    (disqualifiedPayoff : Parameter → Player → ℝ)
    (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter
      (netOfDisqualifiedPayoff utility disqualifiedPayoff) (fun _ => 0))
    (abstract : setup.abstractModel.BehavioralAssessment)
    (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract) :
    let base := inputDisqualificationBase (deadlines := deadlines) (leaks := leaks) parameter
      utility disqualifiedPayoff
    let audit := countAudit deadlines leaks spec.game.evidenceCollector.sample
    ∃ compiled : ClientCompilation spec abstract,
      compiled.assessment.IsSequentialEquilibrium
        ((raw).decisionInformationAntichain Initial horizon builder)
        ((raw).bounded Initial horizon builder).wellFoundedHistories
        (fun who final => TerminalAudit.utility base (app).stateTraffic audit spec.game.deposit
          final.state who) ∧
      ((raw).run Initial horizon builder compiled.assessment.strategy).bind (fun final =>
        (TerminalAudit.settlement base (app).stateTraffic audit spec.game.deposit final.state).map
          fun payoffs => (sourceConfig? setup deadlines leaks final.state, payoffs)) =
        (setup.abstractModel.runBehavioral abstract.strategy
          (instructionCount setup.program + 1)).map (fun final =>
            let read := setup.terminalConfig? final.state
            (read, fun who => read.elim 0
              (fun result => utility (setup.parameterOutcome parameter result) who))) :=
  Vegas.abstract_raw_sequentialEquilibrium_inputDisqualification parameter utility
    disqualifiedPayoff spec abstract equilibrium

/-- info: 'Vegas.Paper.abstract_raw_sequentialEquilibrium_inputDisqualification' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.abstract_raw_sequentialEquilibrium_inputDisqualification

/-- Changing each player's utility origin preserves the payoff difference used to fund the audit. -/
theorem Vegas.Paper.funding_gap_add_constant
    (completes : CompletesPlay deadlines leaks Initial horizon builder)
    (constant : Player → ℝ)
    (compliant : ((bounds.onePacketMenu deadlines leaks).protocol Initial horizon builder).History)
    (deviating : ((raw).protocol Initial horizon builder).History)
    (hc : ((bounds.onePacketMenu deadlines leaks).protocol Initial horizon builder).terminal
      compliant.state)
    (hd : ((raw).protocol Initial horizon builder).terminal deviating.state) (who : Player) :
    let shifted := disqualificationBase setup deadlines parameter
        (fun outcome i => utility outcome i +
      constant i) (fun i => disqualifiedPayoff i + constant i) leaks
    let original := disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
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

section OnePacketPreservation

local notation "permittedMenu" => bounds.onePacketMenu deadlines leaks
local notation "permittedModel" => ReactiveApplication.ResponseMenu.information
  (bounds.onePacketMenu deadlines leaks) Initial horizon builder
local notation "basePayoffs" => disqualificationBase setup deadlines parameter utility
  disqualifiedPayoff leaks

/-- In the restricted game the ledger and source hypotheses suffice to realize the
selected assessment. This statement has no evidence collector or deposit parameter. -/
theorem Vegas.Paper.abstract_onePacket_preservation
    [Finite setup.abstractProtocol.History]
    [(app).FiniteNature Initial builder]
    (wellFormed : setup.WellFormed)
    {delay bound : setup.programOrderGraph.EventId → Nat}
    (timely : TimelyBuilder deadlines leaks Initial horizon builder delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (below : ∀ (h : setup.abstractProtocol.History) terminal,
      setup.terminalConfig? h.state = some terminal →
        ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (values : bounds.CoversOutputValues)
    (slots : ∀ who, bindingEventCount setup.programOrderGraph who < bounds.candidateCount)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract) :
    ∃ onLedger : (permittedModel).BehavioralAssessment,
      OnePacketAssessmentFidelity setup deadlines leaks bounds horizon builder abstract onLedger ∧
      onLedger.IsSequentialEquilibrium
        ((permittedMenu).decisionInformationAntichain Initial horizon builder)
        ((permittedMenu).bounded Initial horizon builder).wellFoundedHistories
        (fun who final => basePayoffs final.state who) ∧
      (∀ h ∈ ((permittedMenu).run Initial horizon builder onLedger.strategy).support,
        ∀ control, h.state = some control → control.execution.application.config.disqualified = ∅) ∧
      ((permittedMenu).run Initial horizon builder onLedger.strategy).map
          (ledgerConfigAndPayoffs setup deadlines leaks bounds Initial horizon builder parameter
            utility disqualifiedPayoff) =
        (setup.abstractModel.runBehavioral abstract.strategy sourceFuel).map
          (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) := by
  obtain ⟨onLedger, fidelity, rational, clean, law⟩ :=
    abstract_onePacket_sequentialEquilibrium_preserved parameter utility disqualifiedPayoff
      wellFormed timely.reaction timely.inclusion timely.completes meets below
      abstract equilibrium values slots
  exact ⟨onLedger, fidelity, (onLedger.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((permittedMenu).bounded Initial horizon builder).wellFoundedHistories
    ((permittedMenu).bounded Initial horizon builder) _).2 rational, clean, law⟩

/-- info: 'Vegas.Paper.abstract_onePacket_preservation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.abstract_onePacket_preservation

/-- A funded audit lifts every equilibrium of the one-packet game. The joint law
retains the normalized terminal state and each player's actual settlement. -/
theorem Vegas.Paper.funded_onePacket_lift
    [(app).FiniteNature Initial builder]
    (collector : EvidenceCollector (CountEvidence setup.programOrderGraph))
    (capture delivery deposit : Player → ℝ) (nonneg : ∀ who, 0 ≤ delivery who)
    (coverage : CountEvidenceCoverage collector capture delivery)
    (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (funded : ∀ (h : ((permittedMenu).protocol Initial horizon builder).TerminalHistory)
      (r : ((raw).protocol Initial horizon builder).TerminalHistory) who,
      basePayoffs r.1.state who - basePayoffs h.1.state who ≤ capture who *
        delivery who * deposit who)
    (onLedger : (permittedModel).BehavioralAssessment)
    (rational : onLedger.IsSequentialEquilibrium
      ((permittedMenu).decisionInformationAntichain Initial horizon builder)
      ((permittedMenu).bounded Initial horizon builder).wellFoundedHistories
      (fun who final => basePayoffs final.state who)) :
    let audit := countAudit deadlines leaks collector.sample
    let normalize := (reactiveNormalization deadlines leaks).state
    ∃ target : (model).BehavioralAssessment,
      bounds.ExtendsOnePacketAssessment deadlines leaks Initial horizon builder onLedger target ∧
      target.IsSequentialEquilibrium ((raw).decisionInformationAntichain Initial horizon builder)
        ((raw).bounded Initial horizon builder).wellFoundedHistories
        (fun who h => TerminalAudit.utility basePayoffs (app).stateTraffic audit
          deposit h.state who) ∧
      (∀ h ∈ ((raw).run Initial horizon builder target.strategy).support, ∀ who,
        TerminalAudit.charge (app).stateTraffic audit h.state who = 0) ∧
      ((raw).run Initial horizon builder target.strategy).bind (fun h =>
        (TerminalAudit.settlement basePayoffs (app).stateTraffic audit deposit h.state).map
          (fun payoffs => (normalize h.state, payoffs))) =
        ((permittedMenu).run Initial horizon builder onLedger.strategy).map (fun h =>
          (h.state, basePayoffs h.state)) := by
  obtain ⟨target, extends_, sequential, clean, _, joint⟩ :=
    bounds.onePacket_raw_sequentialEquilibrium deadlines leaks Initial horizon builder collector
      capture delivery nonneg coverage (basePayoffs)
      (disqualificationBase_normalization setup deadlines parameter utility
        disqualifiedPayoff leaks)
      deposit deposit_nonnegative funded onLedger rational
  exact ⟨target, extends_, (target.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((raw).bounded Initial horizon builder).wellFoundedHistories
    ((raw).bounded Initial horizon builder) _).2 sequential, clean, joint⟩

/-- info: 'Vegas.Paper.funded_onePacket_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.funded_onePacket_lift

/-- Equilibria of the game in which players may also omit an instruction are played on the audited
ledger, for every payoff after a disqualification. The private inputs are independent given the
public ones, and no other payoff depends on those of a disqualified player. The strategies on the
ledger are clients of those of the program (`rawClient`). The decisions are kept
at every turn, on and off the path, and so are the beliefs, except about what a disqualified player
kept to itself (`AssessmentFidelity`). The joint law of complete source configurations and settled
payoffs is the same, and nobody is charged. -/
theorem Vegas.Paper.withholding_sequentialEquilibrium_preserved
    (spec : LedgerSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (independent : setup.IndependentInputs)
    (irrelevant : setup.FailedInputsIrrelevant parameter utility)
    (assessment : setup.omissionModel.BehavioralAssessment)
    (equilibrium : assessment.IsSequentialEquilibrium
      (setup.offeredModel_decisionRecall true).decisionInformationAntichain
      (setup.offered_bounded true).wellFoundedHistories
      (programPayoff parameter utility disqualifiedPayoff)) :
    ∃ target : (model).BehavioralAssessment,
      (∃ filling : ClientFilling (.omissions independent spec.finiteBindingTypes spec.wellFormed)
        deadlines leaks bounds horizon builder, target.strategy = rawClient filling
        assessment.strategy) ∧
      AssessmentFidelity (.omissions independent spec.finiteBindingTypes spec.wellFormed) deadlines
        leaks bounds horizon builder (raw) assessment target ∧
      target.IsSequentialEquilibrium ((raw).decisionInformationAntichain Initial horizon builder)
        ((raw).bounded Initial horizon builder).wellFoundedHistories
        (fun who final => spec.game.payoff who final.state) ∧
      (∀ final ∈ ((raw).run Initial horizon builder target.strategy).support, ∀ who,
        TerminalAudit.charge (app).stateTraffic
          (countAudit deadlines leaks spec.game.evidenceCollector.sample) final.state who = 0) ∧
      ((raw).run Initial horizon builder target.strategy).bind
          (fun final => spec.game.observation final.state) =
        (setup.omissionModel.runBehavioral assessment.strategy sourceFuel).map
          (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) :=
  offered_raw_sequentialEquilibrium_preserved spec independent irrelevant equilibrium

/-- info: 'Vegas.Paper.withholding_sequentialEquilibrium_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.withholding_sequentialEquilibrium_preserved

end OnePacketPreservation

variable (spec : ClientSpec setup deadlines leaks bounds horizon builder
    parameter utility disqualifiedPayoff)
  (abstract : setup.abstractModel.BehavioralAssessment)
  (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract)

include equilibrium in
theorem Vegas.Paper.abstract_raw_sequentialEquilibrium_preserved :
    Nonempty (ClientCompilation spec abstract) := by
  exact Vegas.abstract_raw_sequentialEquilibrium_preserved spec abstract equilibrium

/-- info: 'Vegas.Paper.abstract_raw_sequentialEquilibrium_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.abstract_raw_sequentialEquilibrium_preserved

theorem Vegas.Paper.compile_correct :
    let compiled := spec.compile abstract equilibrium
    Nonempty (ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract compiled.assessment) ∧
    compiled.assessment.IsSequentialEquilibrium
      ((raw).decisionInformationAntichain Initial horizon builder)
      ((raw).bounded Initial horizon builder).wellFoundedHistories
      (fun who final => spec.game.payoff who final.state) ∧
    (∀ who, (raw).restrictPolicy Initial horizon builder who (compiled.clients who) =
      compiled.assessment.strategy who) ∧
    ((app).finish Initial horizon builder compiled.clients none).bind spec.game.observation =
      (setup.abstractModel.runBehavioral abstract.strategy sourceFuel).map
        (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) := by
  exact spec.compile_correct abstract equilibrium

/-- info: 'Vegas.Paper.compile_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.compile_correct

/-- With no pending delivery, the ledger clients ignore leaked fields and play
the compiled assessment's strategy at every raw decision history. -/
theorem Vegas.Paper.ledgerClients_ignore_leaked_fields_and_match_strategy
    (unobserved : leaks.DeliversNothing) :
    let compiled := spec.compile abstract equilibrium
    (∀ who, ReactiveApplication.Policy.IgnoresLeakedFields app (compiled.ledgerClients who)) ∧
    (∀ (history : ((raw).protocol Initial horizon builder).History) who,
      (raw).restrictPolicy Initial horizon builder who (compiled.ledgerClients who)
        ((model).infoOf who history.trace) =
      compiled.assessment.strategy who ((model).infoOf who history.trace)) := by
  obtain ⟨_, _, ignores, agrees, _⟩ := spec.compile_ledger_correct abstract equilibrium unobserved
  exact ⟨ignores, agrees⟩

/-- info: 'Vegas.Paper.ledgerClients_ignore_leaked_fields_and_match_strategy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.ledgerClients_ignore_leaked_fields_and_match_strategy

variable {spec abstract} (compiled : ClientCompilation spec abstract)

/-- The successful compilation and the clients that act only at first turns induce the same
initialized history laws, up to normalization of raw aliases. -/
theorem Vegas.Paper.firstTurn_history_laws (turns : Nat) :
    let one := bounds.onePacketMenu deadlines leaks
    let first := firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon)
      (builder := builder) spec.bound turns abstract.strategy
    let oneModel := one.information Initial horizon builder
    (∀ fuel, oneModel.runBehavioral first fuel =
      oneModel.runBehavioral compiled.refinement.onLedger.strategy fuel) ∧
    ((raw).run Initial horizon builder compiled.assessment.strategy).map
        ((reactiveNormalization deadlines leaks).history (raw)
          (bounds.rawMenu_recall deadlines leaks) Initial horizon builder) =
      (one.run Initial horizon builder first).map
        (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history :=
  ⟨compiled.refinement.fidelity.firstTurn_run spec turns,
    compiled.refinement.normalized_run_firstTurn spec turns⟩

/-- info: 'Vegas.Paper.firstTurn_history_laws' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.firstTurn_history_laws

/-- The ledger assessment consists of clients of the strategies of the program (`rawClient`). They
keep its decisions and beliefs, on and off the path (`AssessmentFidelity`). Every decision of the
program has a first turn. At every turn for a decision the client's belief decodes to the player's
belief, and the client draws whether to speak now. If so, what it says has the law of the program's
strategy. At a first turn it surely speaks. -/
theorem Vegas.Paper.clients_keep_decisions_and_beliefs :
    (∃ filling : ClientFilling (.whole spec.wellFormed) deadlines leaks bounds horizon builder,
      compiled.assessment.strategy = rawClient filling abstract.strategy) ∧
    AssessmentFidelity (.whole spec.wellFormed) deadlines leaks bounds horizon builder (raw)
      abstract compiled.assessment :=
  ⟨compiled.strategy_eq_client, compiled.keeps_decisions_and_beliefs⟩

/-- info: 'Vegas.Paper.clients_keep_decisions_and_beliefs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.clients_keep_decisions_and_beliefs

/-- Ledger continuations at represented clean source boundaries preserve
ordinary source utility jointly with the full source configuration, without
disqualifications, failed reveals or audit charges, including off-path boundaries. -/
theorem Vegas.Paper.clients_continuation
    (rank : Nat)
    (ledgerStart : ((bounds.onePacketMenu deadlines leaks).protocol Initial horizon
      builder).History)
    (rawStart : ((raw).protocol Initial horizon builder).History)
    (same : (reactiveNormalization deadlines leaks).history (raw)
      (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history ledgerStart)
    (anchor : (app).Execution)
    (state : ledgerStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup deadlines leaks horizon builder rank anchor)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank anchor.application.config = some point)
    (valid : ProtocolState.Regular setup.program point) :
    ((app).finish Initial horizon builder compiled.clients rawStart.state).bind
      spec.game.observation =
      (setup.continuationDistribution (setup.abstractOpeningProfile abstract.strategy)
        (some point)).map
        (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal))) ∧
    ∀ outcome ∈ ((app).finish Initial horizon builder compiled.clients rawStart.state).support,
      ∃ (control : (app).Control) (terminal : Config Player L setup.program.terminalCtx),
        outcome = some control ∧
        sourceConfig? setup deadlines leaks outcome = some terminal ∧
        control.execution.application.config.disqualified = ∅ ∧
        (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
        ∀ who, TerminalAudit.charge (app).stateTraffic
          (countAudit deadlines leaks spec.game.evidenceCollector.sample) outcome who = 0 :=
  compiled.clients_continuation_at_sourceBoundary rank ledgerStart rawStart same anchor state
    boundary point decoded valid

/-- info: 'Vegas.Paper.clients_continuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.clients_continuation

theorem Vegas.Paper.clients_sequentiallyRational
    (who : Player) (site : (model).InformationSite who)
    (alternative : (app).Policy)
    (covered : (raw).Admissible Initial horizon builder who alternative) :
    expect ((compiled.assessment.belief who site).bind fun history =>
      (app).finish Initial horizon builder (Function.update compiled.clients who alternative)
        history.1.state) (spec.game.payoff who) ≤
    expect ((compiled.assessment.belief who site).bind fun history =>
      (app).finish Initial horizon builder compiled.clients history.1.state)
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
    (covered : (raw).Admissible Initial horizon builder who alternative) :
    expect ((compiled.assessment.belief who site).bind fun history =>
      (app).finish Initial horizon builder
        (Function.update compiled.ledgerClients who alternative) history.1.state)
        (spec.game.payoff who) ≤
    expect ((compiled.assessment.belief who site).bind fun history =>
      (app).finish Initial horizon builder compiled.ledgerClients history.1.state)
        (spec.game.payoff who) := by
  exact compiled.ledgerClients_sequentiallyRational unobserved who site alternative covered

/-- info: 'Vegas.Paper.ledgerClients_sequentiallyRational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.ledgerClients_sequentiallyRational

end Equilibrium

/-- The joint law of original inputs, full typed outcome and actual audited cash
under a bounded raw policy profile. Observation, authentic evidence collection
and deposits are those of the client specification; disqualification uses the
setup's declared disqualification transfer. -/
def Vegas.Paper.rawProgramPayoutDistribution
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (profile : Profile (model).behavioralSignature) : PMF (TerminalObservation setup) :=
  ((raw).run Initial horizon builder profile).bind fun final =>
      spec.programPayoutObservation final.state

/-- The actual ledger-client execution with the same audited cash observation. -/
def Vegas.Paper.ledgerProgramPayoutDistribution
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (clients : Player → (app).Policy) : PMF (TerminalObservation setup) :=
  ((app).finish Initial horizon builder clients none).bind spec.programPayoutObservation

section Payouts

variable (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

theorem Vegas.Paper.abstract_raw_programPayouts_preserved
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (compiled : ClientCompilation spec abstract) :
    Vegas.Paper.rawProgramPayoutDistribution spec compiled.assessment.strategy =
        setup.abstractPayoutDistribution abstract ∧
      Vegas.Paper.ledgerProgramPayoutDistribution spec compiled.clients =
        setup.abstractPayoutDistribution abstract := by
  exact ⟨Vegas.abstract_raw_programPayouts_preserved setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff spec abstract compiled,
    compiled.clients_programPayouts_preserved setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff spec abstract⟩

/-- info: 'Vegas.Paper.abstract_raw_programPayouts_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.abstract_raw_programPayouts_preserved

end Payouts
end Clients

end UnrestrictedClients

section ConcreteInstances

open Vegas Vegas.SourceProgram GameTheory GameTheory.Protocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Vegas.Ledger

section ConcreteLedger
open Vegas.Examples

/-- The concrete periodic builder supplies its declared reaction, inclusion
and completion guarantees on every initialized legal history. -/
theorem Vegas.Paper.oddsEvens_builder_timely :
    TimelyBuilder OddsEvensLedger.deadlines OddsEvensLedger.leaks OddsEvensLedger.initial
      OddsEvensLedger.horizon OddsEvensLedger.builder (fun _ => 3) (fun _ => 2) :=
  Vegas.Examples.OddsEvensLedger.timely

/-- info: 'Vegas.Paper.oddsEvens_builder_timely' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_builder_timely

/-- Reaction three and inclusion two fit within every six-tick deadline. -/
theorem Vegas.Paper.oddsEvens_builder_meets_deadlines :
    MeetsDeadlines OddsEvensLedger.deadlines (fun _ => 3) (fun _ => 2) :=
  Periodic.meets (graph := OddsEvens.compiled)

/-- info: 'Vegas.Paper.oddsEvens_builder_meets_deadlines' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.oddsEvens_builder_meets_deadlines

end ConcreteLedger

section ConcurrentOddsEvens

open Vegas Vegas.SourceProgram Vegas.EventGraph Vegas.Ledger Interaction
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
      (setup.graphSourceConfig dependencies outcome).disqualified = ∅ ∧
        ∀ who, failedReveals program who
          (publicOutcome program (setup.graphSourceConfig dependencies outcome)) = 0) ∧
    (((graph.gameForm (setup.graphInputs dependencies) scheduler).play graphClients).map
      (fun outcome => (some (setup.graphSourceConfig dependencies outcome),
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
    let app := ledgerApplication setup dependencies duration leaks
    let onLedger := app.roundsFrom (ledgerInitialDistribution setup dependencies) ledgerBuilder
      clients ledgerHorizon
    IsεNash (ledgerGame setup dependencies duration leaks ledgerBuilder ledgerHorizon)
      (setup.graphConfigPayoff dependencies (fun _ => ()) sourceUtility) 0 clients ∧
    (∀ final ∈ onLedger.support,
      final.application.config.cut.Terminal ∧ final.application.config.disqualified = ∅ ∧
        ∃ terminal,
          rankedSourceConfig? setup dependencies duration leaks (app.finished final) =
            some terminal ∧ ∀ who,
              failedReveals program who (publicOutcome program terminal) = 0) ∧
    onLedger.map (fun final =>
      (rankedSourceConfig? setup dependencies duration leaks (app.finished final),
        setup.graphConfigPayoff dependencies (fun _ => ()) sourceUtility
          final.application.config)) = uniformJointDistribution ∧
    ∀ who, expect onLedger (fun final => setup.graphConfigPayoff dependencies (fun _ => ())
      sourceUtility final.application.config who) = 100 :=
  ledger_equilibrium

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

open Vegas Vegas.SourceProgram Vegas.Ledger Interaction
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
    (programOrder.order.FitsRounds rounds ↔ 12 ≤ rounds) ∧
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
the second fails at once. Either way the host is disqualified, and Bob is paid even when Ann
withheld her pick. The four results are those of the open door, Ann's and Bob's final doors, and the
car. -/
theorem Vegas.Paper.twoGuests_violation (annReveals : Bool) (opened : Fin 4)
    (wrong : opened = 0 ∨ opened = 2) :
    ((program 3).run (violation annReveals opened) (Env.empty (VarVal simpleExpr))).map
        (fun final =>
          let outcome := (program 3).publicOutcome final
          (outcome.disqualified,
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

/-- The abstract game has a sequential equilibrium. For each one, the compiled clients are a Nash
equilibrium of the ledger for the money received, with no forfeit and the abstract joint law, on
the relaxed graph under every timely
builder, and in program order under one concrete builder. -/
theorem Vegas.Paper.twoGuests_preserved :
    (∃ abstract, (Examples.TwoGuests.setup 3).AbstractSequentialEquilibrium (fun _ => ())
      utility abstract) ∧
    ∀ abstract, (Examples.TwoGuests.setup 3).AbstractSequentialEquilibrium (fun _ => ())
        utility abstract →
      (∀ (duration : relaxed.EventId → Nat)
          (leaks : MessageNetwork.LeakRule Player (EnvelopeContent relaxed))
          (horizon : Nat)
          (builder : (ledgerApplication (Examples.TwoGuests.setup 3)
            Examples.TwoGuests.dependencies duration leaks).Builder)
          (delay bound : relaxed.EventId → Nat),
        TimelyBuilder (ledgerDeadlines (Examples.TwoGuests.setup 3)
            Examples.TwoGuests.dependencies duration) leaks
          (ledgerInitialDistribution (Examples.TwoGuests.setup 3)
            Examples.TwoGuests.dependencies) horizon builder delay bound →
        MeetsDeadlines (ledgerDeadlines (Examples.TwoGuests.setup 3)
          Examples.TwoGuests.dependencies duration) delay bound →
        Preserved Examples.TwoGuests.dependencies duration leaks horizon builder bound
          abstract.strategy) ∧
      ∀ (leaks : MessageNetwork.LeakRule Player
            (EnvelopeContent (Examples.TwoGuests.setup 3).programOrderGraph))
          (network : (NetworkPolicy
            (rosterDeadlines (Examples.TwoGuests.setup 3).dataflowGraph)) leaks),
        Preserved (Examples.TwoGuests.setup 3).programOrderDependencies
          (fun event => event.val + 1) leaks rosterHorizon
          (Examples.TwoGuests.rosterBuilder leaks network) (fun _ => 0) abstract.strategy := by
  refine ⟨(Examples.TwoGuests.setup 3).exists_abstractSequentialEquilibrium _ _,
    fun abstract equilibrium => ⟨?_, fun leaks network =>
      preserved_by_roster leaks network equilibrium⟩⟩
  intro duration leaks horizon builder delay bound timely meets
  exact preserved_of_timely Examples.TwoGuests.dependencies
    (programOrder.relaxReveals.relaxBindings_revealRelaxedOrdered
      (programOrder.relaxReveals_revealRelaxedOrdered
        (toProgramOrderGraph_barrierOrdered (program 3)).revealRelaxedOrdered))
    duration leaks timely meets equilibrium

/-- info: 'Vegas.Paper.twoGuests_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.twoGuests_preserved

end TwoGuests

section FairLedger
open Vegas.Examples
local notation "fairMenu" => OddsEvens.bounds.rawMenu OddsEvensLedger.deadlines
    OddsEvensLedger.leaks
local notation "fairModel" => ReactiveApplication.ResponseMenu.information
  (OddsEvens.bounds.rawMenu OddsEvensLedger.deadlines OddsEvensLedger.leaks)
  OddsEvensLedger.initial
  OddsEvensLedger.horizon OddsEvensLedger.builder
local notation "fairSpec" => OddsEvensRaw.specification

/-- Actual bounded-ledger execution of the concrete fair-game client profile. -/
def Vegas.Paper.fairLedgerRun (profile : Profile (fairModel).behavioralSignature) :=
  (fairMenu).run OddsEvensLedger.initial OddsEvensLedger.horizon
    OddsEvensLedger.builder profile

/-- The concrete fair game's joint source-configuration and audited payoff law. -/
def Vegas.Paper.fairLedgerJointDistribution (profile : Profile (fairModel).behavioralSignature) :=
  (Vegas.Paper.fairLedgerRun profile).bind fun final =>
      ((fairSpec).game.settlement final.state).map fun payoffs =>
        (sourceConfig? OddsEvens.setup OddsEvensLedger.deadlines
          OddsEvensLedger.leaks final.state, payoffs)

/-- A fair ledger equilibrium has no disqualifications or charges and retains the source payoff law.
-/
theorem Vegas.Paper.fair_equilibrium_exists :
    ∃ target : (fairModel).BehavioralAssessment,
      target.IsSequentialEquilibrium
        ((fairMenu).decisionInformationAntichain OddsEvensLedger.initial
          OddsEvensLedger.horizon OddsEvensLedger.builder)
        ((fairMenu).bounded OddsEvensLedger.initial OddsEvensLedger.horizon
          OddsEvensLedger.builder).wellFoundedHistories
        (fun who final => (fairSpec).game.payoff who final.state) ∧
      (∀ final ∈ (Vegas.Paper.fairLedgerRun target.strategy).support,
        ∀ control, final.state = some control →
          control.execution.application.config.disqualified = ∅) ∧
      (∀ final ∈ (Vegas.Paper.fairLedgerRun target.strategy).support, ∀ who,
        TerminalAudit.charge OddsEvensLedger.app.stateTraffic
          ((countAudit OddsEvensLedger.deadlines) OddsEvensLedger.leaks
            OddsEvensRaw.evidenceCollector.sample) final.state who = 0) ∧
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
    ((OddsEvensRaw.evidenceCollector.sample actual).toOuterMeasure
      {collected | evidence ∈ collected}).toReal = 1 / 4 := by
  exact OddsEvensRaw.collection_probability actual evidence member

/-- info: 'Vegas.Paper.collection_probability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.collection_probability

end FairLedger

section UnauditedOddsEvens
open Vegas.Examples Vegas.Examples.OddsEvensLedger
local notation "rt" => OddsEvensLedger.deadlines
local notation "one" => OddsEvens.bounds.onePacketMenu rt leaks
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "base" => disqualificationBase OddsEvens.setup rt (fun _ => ())
  OddsEvens.sourceUtility (fun _ => 0) leaks
local notation "unauditedConfigAndPayoffs" => ledgerConfigAndPayoffs OddsEvens.setup rt leaks
  OddsEvens.bounds
  initial horizon OddsEvensLedger.builder (fun _ => ()) OddsEvens.sourceUtility (fun _ => 0)

/-- Some raw sequential equilibrium realizes the complete ledger history law of the fair
first-turn clients and hence their joint law of typed outcomes and payouts. -/
theorem Vegas.Paper.fair_zero_deposit_raw_equilibrium :
    ∃ assessment : ((raw).information initial horizon OddsEvensLedger.builder).BehavioralAssessment,
      assessment.IsSequentialEquilibrium ((raw).decisionInformationAntichain initial horizon
        OddsEvensLedger.builder) ((raw).bounded initial horizon
          OddsEvensLedger.builder).wellFoundedHistories
        (fun who h => base h.state who) ∧
      (raw).run initial horizon OddsEvensLedger.builder assessment.strategy = (raw).run initial
        horizon OddsEvensLedger.builder
        (fun i => (raw).restrictPolicy initial horizon OddsEvensLedger.builder i
          (OddsEvensRaw.fairOpeningClients i)) ∧
      ((raw).run initial horizon OddsEvensLedger.builder assessment.strategy).map
        (fun h => (sourceConfig? OddsEvens.setup rt leaks h.state, base h.state)) =
          OddsEvens.uniformJointDistribution :=
  OddsEvensRaw.exists_fair_zero_deposit_raw_sequential_equilibrium

/-- info: 'Vegas.Paper.fair_zero_deposit_raw_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_zero_deposit_raw_equilibrium

/-- Every unaudited raw Nash equilibrium gives each player their security value and
distributes the full pot on every supported history. -/
theorem Vegas.Paper.unaudited_raw_nash_value
    (profile : (who : Bool) → ((raw).information initial horizon
      OddsEvensLedger.builder).BehavioralPolicy who)
    (nash : IsεNash (((raw).information initial horizon
      OddsEvensLedger.builder).toBehavioralGameForm
      (2 * horizon + 1)) (fun h who => base h.state who) 0 profile) :
    let law := (raw).run initial horizon OddsEvensLedger.builder profile
    (∀ who, expect law (fun h => base h.state who) = 100) ∧
      ∀ h ∈ law.support, base h.state OddsEvens.even + base h.state OddsEvens.odd = 200 :=
  OddsEvensRaw.raw_nash_value profile nash

/-- info: 'Vegas.Paper.unaudited_raw_nash_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.unaudited_raw_nash_value

/-- In the one-packet game an equilibrium without transfers realizes the fair joint law. -/
theorem Vegas.Paper.fair_unaudited_onePacket_equilibrium :
    ∃ assessment : ((one).information initial horizon OddsEvensLedger.builder).BehavioralAssessment,
      assessment.IsSequentialEquilibrium ((one).decisionInformationAntichain initial horizon
        OddsEvensLedger.builder) ((one).bounded initial horizon
          OddsEvensLedger.builder).wellFoundedHistories
        (fun who h => base h.state who) ∧
      ((one).run initial horizon OddsEvensLedger.builder assessment.strategy).map
        unauditedConfigAndPayoffs =
        OddsEvens.uniformJointDistribution :=
  OddsEvensRaw.fair_unaudited_onePacket_equilibrium

/-- info: 'Vegas.Paper.fair_unaudited_onePacket_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_unaudited_onePacket_equilibrium

/-- The zero-deposit ledger game realizes the fair joint law in Nash equilibrium. -/
theorem Vegas.Paper.fair_unaudited_nash :
    ∃ profile : Profile OddsEvensRaw.unauditedLedger.unrestrictedGame.sig,
      IsεNash OddsEvensRaw.unauditedLedger.unrestrictedGame (base) 0 profile ∧
      (OddsEvensRaw.unauditedLedger.unrestrictedGame.play profile).map
        (fun final => (sourceConfig? OddsEvens.setup rt leaks final, base final)) =
        OddsEvens.uniformJointDistribution :=
  OddsEvensRaw.fair_unaudited_nash

/-- info: 'Vegas.Paper.fair_unaudited_nash' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_unaudited_nash

/-- Even the two successful fair payoff rows rule out a zero uniform funding gap.
This lower bound is about the certificate, independently of actual incentives to disclose. -/
theorem Vegas.Paper.fair_payoffs_force_funding (spec : ClientSpec OddsEvens.setup rt leaks
    OddsEvens.bounds horizon OddsEvensLedger.builder (fun _ => ()) OddsEvens.sourceUtility
      (fun _ => 0))
    (who : Bool) : 52 ≤ spec.observationRate who * spec.deliveryRate who * spec.game.deposit who :=
  OddsEvensRaw.fair_payoffs_force_funding spec who

/-- info: 'Vegas.Paper.fair_payoffs_force_funding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_payoffs_force_funding

end UnauditedOddsEvens

section FairSource
open Vegas.Examples.OddsEvens

/-- The fair abstract assessment extends to the full game with disqualification with its exact joint
law. -/
theorem Vegas.Paper.fair_full_source_equilibrium_exists :
    ∃ target : fullModel.BehavioralAssessment,
      target.IsSequentialEquilibrium (setup.decision_antichain fullRules)
        fullBounded.wellFoundedHistories fullPayoff ∧
      (setup.abstractRestriction fullRules).ExtendsProfile uniformProfile target.strategy ∧
      (fullModel.runBehavioralTerminalFrom fullBounded.wellFoundedHistories target.strategy
        fullProtocol.initHistory).map
        (fun final => (setup.terminalConfig? final.state, fun who => fullPayoff who final)) =
          uniformJointDistribution := by
  exact Vegas.Examples.OddsEvens.fair_full_source_equilibrium_exists

/-- info: 'Vegas.Paper.fair_full_source_equilibrium_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.fair_full_source_equilibrium_exists

/-- Independent fair source play is a sequential equilibrium. -/
theorem Vegas.Paper.uniformAssessment_equilibrium :
    uniformAssessment.IsSequentialEquilibrium setup.abstract_decision_antichain
      setup.abstract_bounded.wellFoundedHistories terminalUtility := by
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

/-- Truthful bidding gives the same abstract equilibrium and full law for every prior. -/
theorem Vegas.Paper.privateValueAuction_abstract_equilibrium
    (prior : PMF (auctionPlayer → Bid)) :
    (setup prior).AbstractSequentialEquilibrium values utility (truthfulAssessment prior) ∧
      (truthfulAssessment prior).strategy = truthfulProfile prior ∧
      ((setup prior).abstractModel.runBehavioral (truthfulAssessment prior).strategy
        (instructionCount program + 1)).map (fun final =>
          ((setup prior).terminalConfig? final.state, fun who => terminalUtility prior who final)) =
        prior.map (fun types =>
          (some (finalConfig types (types .alice) (types .bob)),
            surplus types (types .alice) (types .bob))) :=
  ⟨truthfulAssessment_equilibrium prior, truthfulAssessment_strategy prior,
    truthfulAssessment_joint_distribution prior⟩

/-- info: 'Vegas.Paper.privateValueAuction_abstract_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_abstract_equilibrium

end PrivateValueAuction

section PrivateValueAuctionLedger

open Vegas Vegas.SourceProgram Vegas.Ledger Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability GameTheory.Enforcement
open Vegas.Examples.BoundedPrivateValueAuction
open Vegas.Examples.BoundedAuctionLedger

local notation "auctionDeadlines" => Vegas.Examples.BoundedAuctionLedger.deadlines
local notation "auctionInitial" => Vegas.Examples.BoundedAuctionLedger.initialDistribution

local notation "auctionPlayer" => Vegas.Examples.CommitRevealAuction.Player

/-- For every joint valuation prior, including priors with missing type pairs,
every timely builder realizes the truthful auction's exact joint law. -/
theorem Vegas.Paper.privateValueAuction_every_prior (prior : PMF (auctionPlayer → Bid))
    (rt : EventDeadlines graph)
    (steps : Nat) (builder : (reactiveApplication rt leaks).Builder)
    (finiteNature :
      (reactiveApplication rt leaks).FiniteNature (Vegas.initialDistribution (setup prior))
        builder)
    (delay bound : graph.EventId → Nat)
    (kept :
      TimelyBuilder rt leaks (Vegas.initialDistribution (setup prior)) steps builder delay bound)
    (meets : MeetsDeadlines rt delay bound) :
    let spec := fundedSpecification prior rt steps builder finiteNature delay bound kept meets
    ∃ compiled : ClientCompilation spec (truthfulAssessment prior),
      (((bounds.rawMenu rt leaks).run (Vegas.initialDistribution (setup prior)) steps builder
        compiled.assessment.strategy).bind (fun final => spec.game.observation final.state)) =
          prior.map (fun types => (some (finalConfig types (types .alice) (types .bob)),
            surplus types (types .alice) (types .bob))) :=
  truthful_every_prior prior rt steps builder finiteNature delay bound kept meets

/-- info: 'Vegas.Paper.privateValueAuction_every_prior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_every_prior

/-- The uniform-prior auction has a ledger sequential equilibrium implemented by
ledger clients that preserve the truthful configuration and settled payoff law
and the abstract executable cash law, with clean play on their support. -/
theorem Vegas.Paper.privateValueAuction_ledger_equilibrium :
    ∃ (assessment : Vegas.Examples.BoundedAuctionLedger.model.BehavioralAssessment)
        (clients : auctionPlayer → app.Policy),
      let onLedger := app.finish auctionInitial horizon builder clients none
      assessment.IsSequentialEquilibrium
        (raw.decisionInformationAntichain auctionInitial horizon builder)
        (raw.bounded auctionInitial horizon builder).wellFoundedHistories
        (fun who final => specification.game.payoff who final.state) ∧
      (∀ who, raw.restrictPolicy auctionInitial horizon builder who (clients who) =
        assessment.strategy who) ∧
      onLedger.bind specification.game.observation = jointDistribution ∧
      onLedger.bind specification.programPayoutObservation =
        game.abstractPayoutDistribution (truthfulAssessment uniformPrior) ∧
      ∀ state ∈ onLedger.support,
        ∃ (control : app.Control) (terminal : Vegas.Paper.TerminalConfig game),
          state = some control ∧ sourceConfig? game auctionDeadlines leaks state = some terminal ∧
          control.execution.application.config.disqualified = ∅ ∧
          Vegas.Paper.NoFailedReveals game terminal ∧
          ∀ who, TerminalAudit.charge app.stateTraffic
            ((countAudit auctionDeadlines) leaks evidenceCollector.sample) state who = 0 := by
  obtain ⟨_, equilibrium, restricts, _, ledgerClean, _, ledgerLaw, _⟩ :=
    Vegas.Examples.BoundedAuctionLedger.ledger_equilibrium
  refine ⟨compilation.assessment, compilation.clients, equilibrium, restricts, ledgerLaw,
    Vegas.Examples.BoundedAuctionLedger.program_payouts_preserved.2, ?_⟩
  intro state supported
  obtain ⟨control, terminal, present, _, read, disqualifications, reveals, charges⟩ :=
    ledgerClean state supported
  exact ⟨control, terminal, present, read, disqualifications, reveals, charges⟩

/-- info: 'Vegas.Paper.privateValueAuction_ledger_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_ledger_equilibrium

/-- Truthful bidding has a ledger equilibrium with the valuation-dependent disqualification cost.
Its actual audited settlement has the truthful joint law in the auction's original units. -/
theorem Vegas.Paper.privateValueAuction_valuationDisqualification_equilibrium :
    let base := inputDisqualificationBase (setup := game) (deadlines := auctionDeadlines)
      (leaks := leaks) values utility valuationDisqualifiedPayoff
    let audit := (countAudit auctionDeadlines) leaks
      valuationDisqualificationSpecification.game.evidenceCollector.sample
    ∃ compiled : ClientCompilation valuationDisqualificationSpecification
      (truthfulAssessment uniformPrior), compiled.assessment.IsSequentialEquilibrium
        (raw.decisionInformationAntichain auctionInitial horizon builder)
        (raw.bounded auctionInitial horizon builder).wellFoundedHistories
        (fun who h => TerminalAudit.utility base app.stateTraffic audit (fun _ => 72) h.state who) ∧
      ((raw.run auctionInitial horizon builder compiled.assessment.strategy).bind fun h =>
        (TerminalAudit.settlement base app.stateTraffic audit (fun _ => 72) h.state).map
          fun payoffs => (sourceConfig? game auctionDeadlines leaks h.state, payoffs)) =
        (game.abstractModel.runBehavioral (truthfulAssessment uniformPrior).strategy
          (instructionCount program + 1)).map (fun h =>
            let read := game.terminalConfig? h.state
            (read, fun who => read.elim 0
              (fun result => utility (game.parameterOutcome values result) who))) :=
  Vegas.Examples.BoundedAuctionLedger.truthful_valuationDisqualification_equilibrium

/-- info: 'Vegas.Paper.privateValueAuction_valuationDisqualification_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_valuationDisqualification_equilibrium

end PrivateValueAuctionLedger

section PrivateValueAuctionRoster

open Vegas Vegas.SourceProgram Vegas.Ledger Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability
open Vegas.Examples.BoundedPrivateValueAuction
open Vegas.Examples.BoundedAuctionRoster

local notation "auctionPlayer" => Vegas.Examples.CommitRevealAuction.Player

/-- One public builder, fixed before the prior, realizes the truthful sequential
equilibrium and its exact joint law for every joint valuation prior. -/
theorem Vegas.Paper.privateValueAuction_fixed_builder (prior : PMF (auctionPlayer → Bid)) :
    ∃ compiled : ClientCompilation (specification prior) (truthfulAssessment prior),
      ((bounds.rawMenu rt Vegas.Examples.BoundedAuctionLedger.leaks).run
        (Vegas.initialDistribution (setup prior)) steps builder compiled.assessment.strategy).bind
          (fun final => (specification prior).game.observation final.state) =
        prior.map (fun types => (some (finalConfig types (types .alice) (types .bob)),
          surplus types (types .alice) (types .bob))) :=
  ledger_equilibrium prior

/-- info: 'Vegas.Paper.privateValueAuction_fixed_builder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.privateValueAuction_fixed_builder

end PrivateValueAuctionRoster

section LateDrop

open Vegas Vegas.LateDrop

/-- With correlated private information, offering a late opening that can be dropped can remove
the law of results of an equilibrium in which a player withholds. -/
theorem Vegas.Paper.lateDrop_result_lost :
    ∃ (G : LateDrop) (assessment : (G.model false).BehavioralAssessment),
      IsEquilibrium assessment ∧ ∀ other : (G.model true).BehavioralAssessment,
        IsEquilibrium other → result other ≠ result assessment :=
  exists_result_lost

/-- info: 'Vegas.Paper.lateDrop_result_lost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateDrop_result_lost

end LateDrop

section DroppedOpening

open Vegas.Examples.DroppedOpening Vegas.Examples.LateOpeningLedger
  Vegas.Examples.LateOpeningSource

/-- In a program whose private inputs are independent, a payoff depends on what a disqualified
player knew. The ledger meets every condition on it, whatever the chance that a late packet is
included. If this chance is neither zero nor one, no sequential equilibrium of the one-packet game
keeps the decisions and beliefs of any sequential equilibrium of the program. -/
theorem Vegas.Paper.droppedOpening_decisions_lost (q : Chance) (included : 0 < q.1)
    (dropped : q.1 < 1) :
    (setup.WellFormed ∧ setup.IndependentInputs ∧
      ¬ setup.FailedInputsIrrelevant parameter Vegas.Examples.DroppedOpening.utility) ∧
    (TimelyBuilder deadlines leaks initial horizon (builder q) delay inclusionBound ∧
      MeetsDeadlines deadlines delay inclusionBound ∧ bounds.CoversOutputValues ∧
      ∀ who, bindingEventCount setup.programOrderGraph who < bounds.candidateCount) ∧
    (∃ assessment, Equilibrium assessment) ∧
    ∀ assessment : setup.omissionModel.BehavioralAssessment,
      assessment.IsSequentialEquilibrium
          (setup.offeredModel_decisionRecall true).decisionInformationAntichain
          (setup.offered_bounded true).wellFoundedHistories
          (programPayoff parameter Vegas.Examples.DroppedOpening.utility disqualifiedPayoff) →
        ¬ ∃ client : ((bounds.onePacketMenu deadlines leaks).information initial horizon
            (builder q)).BehavioralAssessment,
          AssessmentFidelity (.omissions independentInputs finiteBindingTypes wellFormed) deadlines
              leaks bounds horizon (builder q) (bounds.onePacketMenu deadlines leaks) assessment
              client ∧
            client.IsSequentialEquilibrium
              ((bounds.onePacketMenu deadlines leaks).decisionInformationAntichain initial horizon
                (builder q))
              ((bounds.onePacketMenu deadlines leaks).bounded initial horizon
                (builder q)).wellFoundedHistories
              (fun who final => disqualificationBase setup deadlines parameter
                Vegas.Examples.DroppedOpening.utility disqualifiedPayoff leaks final.state who) :=
  ⟨⟨wellFormed, independentInputs, not_failedInputsIrrelevant⟩,
    ⟨builder_timely q, meets_deadlines, bounds_cover, capacity⟩, exists_equilibrium,
    fun _ equilibrium => not_preserved included dropped equilibrium⟩

/-- info: 'Vegas.Paper.droppedOpening_decisions_lost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.droppedOpening_decisions_lost

end DroppedOpening

section WaitingGame

open Vegas.Examples.WaitingGame

/-- Two players open their commitments concurrently. A player that fails to do so loses `loss`, and
the other one then receives `reward`. The builder is timely, and the compiled clients are a Nash
equilibrium in which nobody is disqualified. With any deposits, a sequential equilibrium exists. If
`loss < reward`, then every subgame-perfect equilibrium, and so every sequential one, disqualifies a
player with probability one. -/
theorem Vegas.Paper.waitingGame_results_lost (leaks : Leaks) [leaks.FiniteSupport]
    {loss reward : ℝ} (positive : 0 < loss) (ordered : loss < reward) {deposit : Player → ℝ}
    (fair : ∀ who, 0 ≤ deposit who) :
    (TimelyBuilder deadlines leaks (initial leaks) horizon (builder leaks) (fun _ => 0)
        (fun _ => 1) ∧ MeetsDeadlines deadlines (fun _ => 0) (fun _ => 1)) ∧
    (∀ profile : Profile setup.abstractModel.behavioralSignature,
      IsεNash (game leaks) (setup.graphConfigPayoff dependencies (fun _ => ())
          (Vegas.Examples.WaitingGame.utility loss reward)) 0 (clients leaks profile) ∧
        ∀ final ∈ ((app leaks).roundsFrom (initial leaks) (builder leaks) (clients leaks profile)
          horizon).support, final.application.config.disqualified = ∅) ∧
    (∃ assessment, IsEquilibrium leaks loss reward deposit assessment) ∧
    (∀ assessment, IsEquilibrium leaks loss reward deposit assessment →
      IsPerfect leaks loss reward deposit assessment.strategy) ∧
    ∀ profile, IsPerfect leaks loss reward deposit profile →
      ∀ final ∈ (execution profile).support, final.application.config.disqualified.Nonempty :=
  ⟨⟨timely, meets⟩, fun profile => ⟨clients_nash positive.le profile,
    clients_disqualify_nobody profile⟩, equilibrium_exists leaks loss reward deposit,
    fun _ equilibrium => equilibrium.perfect,
    fun _ perfect => perfect_disqualifies positive ordered fair perfect⟩

/-- info: 'Vegas.Paper.waitingGame_results_lost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.waitingGame_results_lost

/-- If the loss exceeds the reward in the same ledger game, then every subgame-perfect equilibrium
disqualifies nobody, and so does every sequential one. A sequential equilibrium exists. -/
theorem Vegas.Paper.waitingGame_results_kept (leaks : Leaks) [leaks.FiniteSupport]
    {loss reward : ℝ} (worthwhile : 0 ≤ reward) (larger : reward < loss) {deposit : Player → ℝ}
    (fair : ∀ who, 0 ≤ deposit who) :
    (∃ assessment, IsEquilibrium leaks loss reward deposit assessment) ∧
    (∀ assessment, IsEquilibrium leaks loss reward deposit assessment →
      IsPerfect leaks loss reward deposit assessment.strategy) ∧
    ∀ profile, IsPerfect leaks loss reward deposit profile →
      ∀ final ∈ (execution profile).support, final.application.config.disqualified = ∅ :=
  ⟨equilibrium_exists leaks loss reward deposit, fun _ equilibrium => equilibrium.perfect,
    fun _ perfect => perfect_disqualifies_nobody worthwhile larger fair perfect⟩

/-- info: 'Vegas.Paper.waitingGame_results_kept' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.waitingGame_results_kept

end WaitingGame

section GuessingGame

open Vegas.Examples.GuessingGame

/-- Alice commits to a guess of a fair bit that Bob knows, and Bob commits concurrently. If Alice is
disqualified, it loses `loss`. The builder is timely, but it leaves out a late packet of Alice with
probability `risk` while Bob has not committed. For fixed clients this moves the law of the
executions by at most `risk`. The compiled clients are a Nash equilibrium and keep the joint law of
the bit and the published guess, in which the guess is wrong with probability one half. If `risk` is
positive and `risk * (1 + loss) < 1`, then a sequential equilibrium exists, every sequential
equilibrium publishes only right guesses, and its joint law is at least one half away from that of
every play of the program. If the builder never leaves out a packet, then some sequential
equilibrium has the joint law of a play of the program. -/
theorem Vegas.Paper.guessingGame_results_apart (leaks : Leaks) [leaks.FiniteSupport]
    (risk : Set.Icc (0 : ℝ) 1) {loss : ℝ} (loses : 0 < loss) :
    (TimelyBuilder deadlines leaks (initial leaks) horizon (builder risk leaks) delay allowance ∧
      MeetsDeadlines deadlines delay allowance) ∧
    (∀ players : Player → (app leaks).Policy, PMF.WithinTV risk.1
      ((app leaks).roundsFrom (initial leaks) (builder risk leaks) players horizon)
      ((app leaks).roundsFrom (initial leaks) (builder safe leaks) players horizon)) ∧
    (∀ profile : Profile setup.abstractModel.behavioralSignature,
      IsεNash (game risk leaks) (setup.graphConfigPayoff dependencies secret
          (Vegas.Examples.GuessingGame.utility loss)) 0 (clients leaks profile) ∧
        ((app leaks).roundsFrom (initial leaks) (builder risk leaks) (clients leaks profile)
          horizon).map ledgerReport = (programRun profile).map programReport ∧
        expect ((programRun profile).map programReport) missed = 1 / 2) ∧
    (0 < risk.1 → risk.1 * (1 + loss) < 1 →
      (∃ assessment, IsEquilibrium risk leaks loss assessment) ∧
      ∀ assessment, IsEquilibrium risk leaks loss assessment →
        (∀ final ∈ (execution assessment.strategy).support, ∀ value,
          Vegas.Examples.GuessingGame.shown final alice = some (.success value) →
            value = bitOf final.application.config) ∧
        ∀ (profile : Profile setup.abstractModel.behavioralSignature) (error : ℝ),
          PMF.WithinTV error ((execution assessment.strategy).map ledgerReport)
            ((programRun profile).map programReport) → 1 / 2 ≤ error) ∧
    ∃ assessment, IsEquilibrium safe leaks loss assessment ∧
      ∃ profile : Profile setup.abstractModel.behavioralSignature,
        (execution assessment.strategy).map ledgerReport = (programRun profile).map programReport :=
  ⟨⟨timely, meets⟩, lottery_close, fun profile => ⟨clients_nash loses.le profile,
    clients_report profile, program_missed profile⟩, fun positive small =>
      ⟨equilibrium_exists risk leaks loss, fun _ equilibrium =>
        ⟨equilibrium_right positive loses small equilibrium, fun profile _ close =>
          equilibrium_apart positive loses small equilibrium profile close⟩⟩,
    safe_equilibrium loses⟩

/-- info: 'Vegas.Paper.guessingGame_results_apart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.guessingGame_results_apart

end GuessingGame

section AuctionObstruction
open Vegas.Examples.CommitRevealAuction

variable (values : Player → ℝ) (full : ℝ) (valuation : values .alice = 5)

include valuation

/-- Against the same Bob policy, Alice receives utility one for bidding five
and utility five for bidding six. Truthful bidding is not dominant. -/
theorem Vegas.Paper.commitRevealAuction_truthful_not_dominant :
    let play := fun bid => setup.valueBindingGame.play (profile bid)
    let payoff := fun bid => expectedUtility (utility values full) .alice (play bid)
    play 5 = PMF.pure (result (.success 5) (.success 4)) ∧
    play 6 = PMF.pure (result (.success 6) .failure) ∧
    payoff 5 = 1 ∧ payoff 6 = 5 ∧
    ¬ IsDominant setup.valueBindingGame (euPreference (utility values full))
      Player.alice (aliceStrategy 5) := by
  obtain ⟨truthful, misreport⟩ := truthful_and_misreport_payoffs values full valuation
  exact ⟨play_truthful, play_misreport, truthful, misreport,
    Vegas.Examples.CommitRevealAuction.truthful_not_dominant values full valuation⟩

/-- info: 'Vegas.Paper.commitRevealAuction_truthful_not_dominant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.commitRevealAuction_truthful_not_dominant

/-- On the ledger, with any timely builder that meets the deadlines and any leaks, Bob runs the same
client in both cases, and Alice gets one if her client bids five and five if it bids six. The client
that bids truthfully is not dominant. -/
theorem Vegas.Paper.ledgerAuction_truthful_not_dominant
    {deadlines : EventDeadlines setup.programOrderGraph}
    {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
    {horizon : ℕ} {builder : (application setup deadlines leaks).Builder}
    {delay bound : setup.programOrderGraph.EventId → ℕ} {turns : ℕ}
    (timely : TimelyBuilder deadlines leaks (initialDistribution setup) horizon builder delay bound)
    (meets : MeetsDeadlines deadlines delay bound) :
    let game := Vegas.Examples.CommitRevealAuction.ledger deadlines leaks horizon builder
    let client := Vegas.Examples.CommitRevealAuction.clients deadlines leaks bound turns
    let worth := Vegas.Examples.CommitRevealAuction.ledgerUtility deadlines leaks values full
    let payoff := fun bid => expectedUtility worth .alice (game.play (client bid))
    client 5 .bob = client 6 .bob ∧ payoff 5 = 1 ∧ payoff 6 = 5 ∧
      ¬ IsDominant game (euPreference worth) .alice (client 5 .alice) :=
  ledger_truthful_not_dominant timely meets values full valuation

/-- info: 'Vegas.Paper.ledgerAuction_truthful_not_dominant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.ledgerAuction_truthful_not_dominant

/-- A utility-preserving translation retains the same dominance obstruction. -/
theorem Vegas.Paper.translated_truthful_not_dominant
    (target : GameForm Player)
    (compile : (who : Player) →
      setup.valueBindingGame.sig.Strategy who → target.sig.Strategy who)
    (targetUtility : target.sig.Outcome → Player → ℝ)
    (preserves : ∀ players : Profile setup.valueBindingGame.sig,
      expectedUtility targetUtility .alice (target.play (Profile.map compile players)) =
        expectedUtility (utility values full) .alice (setup.valueBindingGame.play players))
    (targetIntegrable : ∀ players : Profile setup.valueBindingGame.sig,
      UtilityIntegrable targetUtility .alice (target.play (Profile.map compile players))) :
    ¬ IsDominant target (euPreference targetUtility) .alice (compile .alice (aliceStrategy 5)) := by
  exact Vegas.Examples.CommitRevealAuction.translated_truthful_not_dominant
    values full valuation target compile targetUtility preserves targetIntegrable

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

/-- Profitable late deferral separates every target equilibrium from the abstract outcome. -/
theorem Vegas.Paper.lateLeak_safe_distribution_not_preserved
    (game : LateLeakParameters) (pays : game.DeferralPays) :
    (∃ assessment, Vegas.Paper.lateLeakSequential game false assessment) ∧
    (∀ assessment, Vegas.Paper.lateLeakSequential game false assessment →
      lateLeakOutcomeDistribution game false assessment.strategy = lateLeakSafeDistribution) ∧
    (∃ assessment, Vegas.Paper.lateLeakSequential game true assessment) ∧
    (∀ assessment, Vegas.Paper.lateLeakSequential game true assessment →
      lateLeakOutcomeDistribution game true assessment.strategy ≠ lateLeakSafeDistribution) := by
  exact Vegas.lateLeak_safe_distribution_not_preserved game pays

/-- info: 'Vegas.Paper.lateLeak_safe_distribution_not_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_safe_distribution_not_preserved

/-- For each fixed reward, forfeit and drop charge with a positive forfeit margin,
sufficiently reliable late inclusion separates every late-turn equilibrium from the abstract law. -/
theorem Vegas.Paper.lateLeak_not_preserved_for_every_margin
    (R D c : ℝ) (reward : 0 < R) (margin : R < D) (charge : 0 ≤ c) :
    lateLeakInclusionThreshold R D c < 1 ∧
      ∀ q : Set.Ioo (0 : ℝ) 1, lateLeakInclusionThreshold R D c < q →
        let game : LateLeakParameters := ⟨R, D, c, q⟩
        (∃ assessment, Vegas.Paper.lateLeakSequential game false assessment) ∧
        (∀ assessment, Vegas.Paper.lateLeakSequential game false assessment →
          lateLeakOutcomeDistribution game false assessment.strategy = lateLeakSafeDistribution) ∧
        (∃ assessment, Vegas.Paper.lateLeakSequential game true assessment) ∧
        (∀ assessment, Vegas.Paper.lateLeakSequential game true assessment →
          lateLeakOutcomeDistribution game true assessment.strategy ≠
            lateLeakSafeDistribution) := by
  exact Vegas.lateLeak_not_preserved_for_every_margin R D c reward margin charge

/-- info: 'Vegas.Paper.lateLeak_not_preserved_for_every_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_not_preserved_for_every_margin

/-- At each fixed inclusion probability below one, a finite forfeit restores the abstract
outcome at a late-turn sequential equilibrium with no drop charge. -/
theorem Vegas.Paper.lateLeak_exists_preserving_forfeit_without_dropCharge
    (R : ℝ) (reward : 0 ≤ R) (q : Set.Ioo (0 : ℝ) 1) :
    ∃ D : ℝ, 0 ≤ D ∧
      let game : LateLeakParameters := ⟨R, D, 0, q⟩
      ∃ assessment, Vegas.Paper.lateLeakSequential game true assessment ∧
        lateLeakOutcomeDistribution game true assessment.strategy = lateLeakSafeDistribution := by
  exact Vegas.lateLeak_exists_preserving_forfeit_without_dropCharge ⟨R, 0, 0, q⟩ reward

/-- info: 'Vegas.Paper.lateLeak_exists_preserving_forfeit_without_dropCharge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_exists_preserving_forfeit_without_dropCharge

/-- At the sample parameters, both games have sequential equilibria, and every target
equilibrium departs from the one abstract outcome law. -/
theorem Vegas.Paper.lateLeak_sample_safe_distribution_not_preserved :
    (∃ assessment, Vegas.Paper.lateLeakSequential LateLeakParameters.sample false assessment) ∧
    (∀ assessment, Vegas.Paper.lateLeakSequential LateLeakParameters.sample false assessment →
      lateLeakOutcomeDistribution LateLeakParameters.sample false assessment.strategy =
        lateLeakSafeDistribution) ∧
    (∃ assessment, Vegas.Paper.lateLeakSequential LateLeakParameters.sample true assessment) ∧
    (∀ assessment, Vegas.Paper.lateLeakSequential LateLeakParameters.sample true assessment →
      lateLeakOutcomeDistribution LateLeakParameters.sample true assessment.strategy ≠
        lateLeakSafeDistribution) := by
  exact Vegas.Paper.lateLeak_safe_distribution_not_preserved LateLeakParameters.sample
    LateLeakParameters.sample_deferralPays

/-- info: 'Vegas.Paper.lateLeak_sample_safe_distribution_not_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLeak_sample_safe_distribution_not_preserved

/-- Every target equilibrium is at least 267/2000 from the abstract full outcome law. -/
theorem Vegas.Paper.lateLeak_sample_totalVariation_lower_bound
    {assessment : (lateLeakModel LateLeakParameters.sample true).BehavioralAssessment}
    (equilibrium : Vegas.Paper.lateLeakSequential LateLeakParameters.sample true assessment)
    {error : ℝ}
    (close : PMF.WithinTV error
      (lateLeakOutcomeDistribution LateLeakParameters.sample true assessment.strategy)
      lateLeakSafeDistribution) : 267 / 2000 ≤ error := by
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
      lateLeakSafeResultDistribution) : 3 / 2000 ≤ error := by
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

/-- Sequential equilibrium in the extended signaling game, with or without late turns. -/
def Vegas.Paper.settleLateSequential (game : SettleLateParameters) (late : Bool)
    (assessment : (settleLateModel game late).BehavioralAssessment) : Prop :=
  assessment.IsSequentialEquilibrium (settleLate_antichain game late)
      (settleLate_terminates game late) (settleLatePayoff game late)

/-- The separation persists if one block settles all late packets, a pending opening is seen only
with some positive probability, and both players can send other packets. -/
theorem Vegas.Paper.settleLate_not_preserved_for_every_margin
    (R D c : ℝ) (reward : 0 < R) (margin : R < D) (charge : R / 2 < c)
    (leak : Set.Ioo (0 : ℝ) 1) (packetCost : ℝ) :
    max ((D + c + R - min c D) / (D + c + R / 2))
        ((D + c + R / 2) / (D + c + R / 2 + leak * (R / 2))) < 1 ∧
      ∀ q : Set.Ioo (0 : ℝ) 1,
        max ((D + c + R - min c D) / (D + c + R / 2))
          ((D + c + R / 2) / (D + c + R / 2 + leak * (R / 2))) < q →
        let game : SettleLateParameters := ⟨⟨R, D, c, q⟩, leak, packetCost⟩
        (∃ assessment, Vegas.Paper.settleLateSequential game false assessment) ∧
        (∀ assessment, Vegas.Paper.settleLateSequential game false assessment →
          settleLateOutcomeDistribution game false assessment.strategy =
            settleLateSafeDistribution) ∧
        (∃ assessment, Vegas.Paper.settleLateSequential game true assessment) ∧
        (∀ assessment, Vegas.Paper.settleLateSequential game true assessment →
          settleLateOutcomeDistribution game true assessment.strategy ≠
            settleLateSafeDistribution) := by
  exact Vegas.settleLate_not_preserved_for_every_margin R D c reward margin charge leak packetCost

/-- info: 'Vegas.Paper.settleLate_not_preserved_for_every_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.settleLate_not_preserved_for_every_margin

end DeferralObstruction

section LateOpeningLedgerSeparation
open Vegas.Examples.LateOpeningLedger Vegas.Examples.LateOpeningSource

/-- Sequential equilibrium on the late-opening ledger at a late-inclusion rate,
for the forfeited source payoff with a perfect count audit charging traffic deposits. -/
def Vegas.Paper.lateLedgerSequential (q : Chance) (reward forfeit : ℝ) (deposit : Fin 2 → ℝ)
    (assessment : (menu.information initial horizon (builder q)).BehavioralAssessment) :
    Prop :=
  assessment.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
    (builder q)) (menu.bounded initial horizon (builder q)).wellFoundedHistories
    (fun who h => payoff reward forfeit deposit h.state who)

/-- The late-opening builder meets the timeliness conditions: owner turns, protected
inclusion of a first-turn packet, and completion, with bounds below every deadline. -/
theorem Vegas.Paper.lateLedger_builder_timely (q : Chance) :
    TimelyBuilder deadlines leaks initial horizon (builder q) delay inclusionBound ∧
      MeetsDeadlines deadlines delay inclusionBound :=
  ⟨Vegas.Examples.LateOpeningLedger.builder_timely q,
    Vegas.Examples.LateOpeningLedger.meets_deadlines⟩

/-- info: 'Vegas.Paper.lateLedger_builder_timely' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_builder_timely

/-- Every inclusion rate, reward, forfeit and deposit admits a sequential equilibrium
of the raw late-opening ledger. -/
theorem Vegas.Paper.lateLedger_equilibrium_exists (q : Chance) (reward forfeit : ℝ)
    (deposit : Fin 2 → ℝ) :
    ∃ assessment : (menu.information initial horizon (builder q)).BehavioralAssessment,
      Vegas.Paper.lateLedgerSequential q reward forfeit deposit assessment := by
  exact Vegas.Examples.LateOpeningLedger.equilibrium_exists q reward forfeit deposit

/-- info: 'Vegas.Paper.lateLedger_equilibrium_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_equilibrium_exists

/-- Every abstract sequential equilibrium publishes Alice's bit and gives Bob's safe answer. -/
theorem Vegas.Paper.lateLedger_abstract_safe (reward : ℝ)
    (source : setup.abstractModel.BehavioralAssessment)
    (selected : setup.AbstractSequentialEquilibrium parameter (grossUtility reward) source) :
    (setup.abstractModel.runBehavioralTerminalFrom setup.abstract_bounded.wellFoundedHistories
      source.strategy setup.abstractProtocol.initHistory).map
        (fun h => setup.terminalConfig? h.state) =
      prior.map (fun draw => some (finalConfig draw.1 draw.2 true safe true)) :=
  Vegas.Examples.LateOpeningSource.abstract_safe_terminalConfig reward source selected

/-- info: 'Vegas.Paper.lateLedger_abstract_safe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_abstract_safe

/-- At reward 2, forfeit 6 and 99 percent late inclusion, with strictly funded traffic
deposits, no raw sequential equilibrium has the terminal configuration of any abstract one. -/
theorem Vegas.Paper.lateLedger_triple_forfeit_excludes_abstract_distribution (deposit : Fin 2 → ℝ)
    (fund : 14 < deposit alice) (strict : 7 < deposit bob)
    (source : setup.abstractModel.BehavioralAssessment)
    (selected : setup.AbstractSequentialEquilibrium parameter (grossUtility 2) source) :
    let q : Chance := ⟨99/100, by constructor <;> norm_num⟩
    ∀ a : (menu.information initial horizon (builder q)).BehavioralAssessment,
      Vegas.Paper.lateLedgerSequential q 2 6 deposit a →
      (app.roundsFrom initial (builder q)
        (menu.decodeProfile initial horizon (builder q) a.strategy) horizon).map
        (fun e => sourceConfig? setup deadlines leaks (app.finished e)) ≠
      (setup.abstractModel.runBehavioralTerminalFrom setup.abstract_bounded.wellFoundedHistories
        source.strategy setup.abstractProtocol.initHistory).map (fun h => setup.terminalConfig?
          h.state) := by
  exact Vegas.Examples.LateOpeningLedger.triple_forfeit_excludes_abstract_distribution deposit fund
    strict source selected

/-- info: 'Vegas.Paper.lateLedger_triple_forfeit_excludes_abstract_distribution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_triple_forfeit_excludes_abstract_distribution

/-- For each forfeit above a positive reward, some late-inclusion rate below one defeats
the abstract terminal configuration in every raw sequential equilibrium, for all strictly funded
deposits. -/
theorem Vegas.Paper.lateLedger_late_inclusion_defeats_forfeit (reward forfeit : ℝ)
    (positive : 0 < reward) (large : reward < forfeit) :
    ∃ q : Chance, 0 < q.1 ∧ q.1 < 1 ∧ ∀ deposit : Fin 2 → ℝ,
      reward + 2 * forfeit < deposit alice → 1 + forfeit < deposit bob →
      ∀ a : (menu.information initial horizon (builder q)).BehavioralAssessment,
        Vegas.Paper.lateLedgerSequential q reward forfeit deposit a →
        (app.roundsFrom initial (builder q)
          (menu.decodeProfile initial horizon (builder q) a.strategy) horizon).map
          (fun e => sourceConfig? setup deadlines leaks (app.finished e)) ≠
            prior.map fun d => some (finalConfig d.1 d.2 true safe true) := by
  exact Vegas.Examples.LateOpeningLedger.some_late_inclusion_defeats_forfeit reward forfeit
    positive large

/-- info: 'Vegas.Paper.lateLedger_late_inclusion_defeats_forfeit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_late_inclusion_defeats_forfeit

/-- No fixed nonnegative forfeit keeps the abstract terminal configuration on every late-opening
ledger with reward 2 or 1/2; the rate and reward are chosen before deposits and assessment. -/
theorem Vegas.Paper.lateLedger_no_uniform_forfeit (forfeit : ℝ) (nonnegative : 0 ≤ forfeit) :
    ∃ (reward : ℝ) (q : Chance), (reward = 2 ∨ reward = 1 / 2) ∧ 0 < q.1 ∧ q.1 < 1 ∧
      ∀ deposit : Fin 2 → ℝ, reward + 2 * forfeit < deposit alice →
        1 + forfeit < deposit bob →
      ∀ a : (menu.information initial horizon (builder q)).BehavioralAssessment,
        Vegas.Paper.lateLedgerSequential q reward forfeit deposit a →
        (app.roundsFrom initial (builder q)
          (menu.decodeProfile initial horizon (builder q) a.strategy) horizon).map
          (fun e => sourceConfig? setup deadlines leaks (app.finished e)) ≠
            prior.map fun d => some (finalConfig d.1 d.2 true safe true) := by
  exact Vegas.Examples.LateOpeningLedger.no_uniform_ledger_forfeit forfeit nonnegative

/-- info: 'Vegas.Paper.lateLedger_no_uniform_forfeit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.lateLedger_no_uniform_forfeit

end LateOpeningLedgerSeparation

open Vegas.Examples.WithholdingForfeit in
/-- In the one-reveal refusal game, opening is optimal against every randomized
policy precisely when the per-failed-reveal forfeit covers the executable payout. -/
theorem Vegas.Paper.opening_optimal_iff (forfeit : ℝ) :
    (∀ policy, expect (refusalLaw policy) (refusalReward forfeit) ≤
      expect (refusalLaw (BehavioralPolicy.forceAttempt refusalPays withholdRefusal))
        (refusalReward forfeit)) ↔ 1 ≤ forfeit :=
  Vegas.Examples.WithholdingForfeit.opening_optimal_iff forfeit

/-- info: 'Vegas.Paper.opening_optimal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.opening_optimal_iff

open Vegas.Examples.CoordinationDisclosure in
/-- Ordinary Nash allows ignored certificates. Optimal replies to certified opera prevent
the value of the sender in the abstract game below the sharp disclosure charge, attained by the
silent profile. -/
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

open Vegas.Examples.CoordinationLedger in
/-- The two-binding source and funded periodic ledger both realize the mixed venue game. -/
theorem Vegas.Paper.coordination_source_and_funded_ledger :
    Vegas.Examples.OddsEvens.setup.AbstractSequentialEquilibrium (fun _ => ()) utility
        assessment ∧ Nonempty (ClientCompilation specification assessment) ∧
      ∀ who, specification.game.deposit who = 80 ∧
        specification.observationRate who * specification.deliveryRate who = 1 / 4 := by
  refine ⟨source_sequential, funded_equilibrium, fun who => ⟨rfl, ?_⟩⟩
  change Vegas.Examples.OddsEvensRaw.halfRate.val * Vegas.Examples.OddsEvensRaw.halfRate.val = _
  norm_num [Vegas.Examples.OddsEvensRaw.halfRate]

/-- info: 'Vegas.Paper.coordination_source_and_funded_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coordination_source_and_funded_ledger

open Vegas.Examples.CoordinationLedger in
/-- On the full venue ledger, deposits admitting a ledger sequential equilibrium with the
abstract typed outcome distribution give Alice at least fifty, whatever Bob posts. -/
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
for every certified input and every selected abstract sequential equilibrium exactly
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

open Vegas.Examples.CoordinationLedger in
/-- In the venue game where Alice is paid according to Bob's venue alone, the selected
source equilibrium is fully mixed and pays Alice twenty times t times two minus t, the
certified deposit is eighty at quarter coverage, and preserving the typed outcome
distribution needs Alice to post at least eighty times the square of one minus t. -/
theorem Vegas.Paper.rareOpera_funding_witness (t : Set.Ioo (0 : ℝ) 1) :
    Vegas.Examples.OddsEvens.setup.AbstractSequentialEquilibrium (fun _ => ())
        (publicationUtility (rareOperaCash t)) (rareOperaAssessment t) ∧
      (∀ (i : Vegas.Examples.OddsEvens.Player) (bit : Bool), bit ∈ (rareOperaLaw t i).support) ∧
      expect (Vegas.Examples.OddsEvens.setup.abstractModel.runBehavioral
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

/-- The roster builder is timely for every prior on the bit. -/
theorem Vegas.Paper.coalition_builder_timely (prior : PMF Bool) :
    TimelyBuilder deadlines leaks (initialDistribution (setup prior)) horizon builder
      (fun e => e.val) (fun _ => 0) :=
  builder_timely prior

/-- info: 'Vegas.Paper.coalition_builder_timely' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coalition_builder_timely

/-- The bounds on reaction and inclusion are below the deadlines. -/
theorem Vegas.Paper.coalition_builder_meets_deadlines :
    MeetsDeadlines deadlines (fun e => e.val) (fun _ => 0) :=
  builder_meets_deadlines

/-- info: 'Vegas.Paper.coalition_builder_meets_deadlines' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.coalition_builder_meets_deadlines

/-- Every single ledger opponent, with the other two clients prescribed, leaves the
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

/-- Under the two ledger replacements the receiver predicts each draw correctly and the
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
prior, keeps its prescribed client under the two ledger replacements, and earns zero there. -/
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
abstract assessment as a sequential equilibrium. -/
theorem Vegas.Paper.offPath_abstract_equilibrium :
    setup.AbstractSequentialEquilibrium (fun _ => ()) (fun _ _ => 0) assessment :=
  source_equilibrium

/-- info: 'Vegas.Paper.offPath_abstract_equilibrium' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_abstract_equilibrium

/-- The four-ticket funded audit admits a certified client compilation. -/
theorem Vegas.Paper.offPath_assessment_exists :
    Nonempty (ClientCompilation auditedSpec assessment) :=
  ledger_equilibrium_exists

/-- info: 'Vegas.Paper.offPath_assessment_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.offPath_assessment_exists

/-- Every certified completion sends with the same irrational probability at the two
marked activations, whose square is one half. -/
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
    ∃ i b, ledgerValue p i < ledgerValue (Function.update p i (fixedBit i b)) i :=
  profitable_ledger_deviation rows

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
prescribed interior probability at one fixed activation. -/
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

/-! The ledger assumptions are not removable. Information that reaches a rival
before it binds can make the abstract law unimplementable; a sound audit deters
a profitable deviation only through observable evidence outside the uncharged
set; and a credible disclosure that the recipient can act on defeats sequential
implementation. -/

section AssumptionNecessity

open GameTheory GameTheory.Math.Probability

/-- If a rival can always bind the opposite of the first bit, no profile realizing
the fair wager law has Nash error below 26. -/
theorem Vegas.Paper.actionable_signal_no_fair_implementation
    (target : GameForm Vegas.Examples.ArrivalIncentives.Player)
    [Finite target.sig.Outcome] (read : target.sig.Outcome → Bool × Bool) {error : ℝ}
    (small : error < 26)
    (opposite : ∀ profile, (target.play profile).map read =
        Vegas.Examples.ArrivalIncentives.fairOutcome →
      ∃ response : target.sig.Strategy Vegas.Examples.OddsEvens.odd,
        ∀ final ∈ (target.play (Profile.update profile Vegas.Examples.OddsEvens.odd
            response)).support,
          (read final).2 = !(read final).1) :
    ¬ ∃ profile, (target.play profile).map read =
        Vegas.Examples.ArrivalIncentives.fairOutcome ∧
      IsεNash target
        (fun final => Vegas.Examples.ArrivalIncentives.bindingPayoff (read final))
        error profile := by
  rintro ⟨profile, law, equilibrium⟩
  exact Vegas.Examples.ArrivalIncentives.no_fair_implementation_of_opposite_response target read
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
    (close : PMF.WithinTV distance ((target.play profile).map read) fairOutcome)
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

/-- A sound alarm with a finite charge deters one profitable deviation exactly
when the deviation's observable law has positive mass outside the uncharged set. -/
theorem Vegas.Paper.sound_alarm_iff {Outcome Observation : Type*}
    (prescribed deviating : PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (admitted : Set Observation)
    (prescribedAdmitted : ∀ outcome ∈ prescribed.support, observe outcome ∈ admitted)
    (prescribedIntegrable : PayoffIntegrable prescribed base)
    (deviatingIntegrable : PayoffIntegrable deviating base)
    (profitable : expect prescribed base < expect deviating base) :
    (∃ (alarm : Observation → PMF Bool) (penalty : ℝ), 0 ≤ penalty ∧
      (∀ observation ∈ admitted, ((alarm observation) true).toReal = 0) ∧
      (IncentiveComparison.mk prescribed deviating).Holds
        (monitoredPayoff base observe alarm penalty)) ↔
      0 < ((deviating.map observe).toOuterMeasure admittedᶜ).toReal :=
  Enforcement.exists_sound_deterrent_iff ⟨prescribed, deviating⟩ base observe admitted
    (by
      intro observation supported
      obtain ⟨x, used, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
      exact prescribedAdmitted x used)
    prescribedIntegrable deviatingIntegrable profitable

/-- info: 'Vegas.Paper.sound_alarm_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.sound_alarm_iff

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
        (monitoredPayoff base observe alarm deposit)) ↔
    ∀ i, expect (deviating i) base - expect (prescribed i) base ≤
      (((deviating i).map observe).toOuterMeasure admittedᶜ).toReal * deposit :=
  Enforcement.uniform_sound_alarm_iff (fun i => ⟨prescribed i, deviating i⟩) base observe admitted
    (by
      intro i observation supported
      obtain ⟨x, used, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
      exact lawful i x used)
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
      (monitoredPayoff base observe alarm deposit)) ↔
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
decision guaranteeing more than the abstract expected payoff, no sequential
equilibrium implements the abstract law. -/
theorem Vegas.Paper.disclosure_no_sequential_implementation
    {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player} [E.FiniteMovers]
    (M : InformationModel E)
    {Outcome : Type*} [Finite Outcome] (read : E.History → Outcome)
    (utility : Outcome → ℝ) (bound : ℝ) (bounded : ∀ result, |utility result| ≤ bound)
    (memory : M.DecisionRecall) {fuel : Nat} (horizon : E.BoundedHorizon fuel)
    (sender recipient : Player) (distinct : recipient ≠ sender)
    (abstract : PMF Outcome) (reward : ℝ) (advantage : expect abstract utility < reward)
    (beforeReply : Nat)
    (attempt : ∀ profile : Profile M.behavioralSignature,
      ∃ replacement : M.BehavioralPolicy sender,
        ∀ history ∈ PMF.support (M.runBehavioral (Profile.update profile sender replacement)
            beforeReply),
          ∃ site : M.InformationSite recipient,
            M.infoOf recipient history.trace = site.1 ∧
            Nonempty (ObservedPayoffChoice M horizon.wellFoundedHistories (utility ∘ read)
              reward recipient site)) :
    ¬ (M.sequentialProblem horizon.wellFoundedHistories memory.decisionInformationAntichain
      (fun _ h => utility (read h)) (PMF.pure ∘ read)).Implements
        abstract (fun _ => True) :=
  M.no_sequential_implementation_of_disclosure read utility bound bounded memory horizon
    sender recipient distinct abstract reward advantage beforeReply attempt

/-- info: 'Vegas.Paper.disclosure_no_sequential_implementation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Vegas.Paper.disclosure_no_sequential_implementation

end AssumptionNecessity
