module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.AssessmentFidelity
public import Vegas.Game.Ledger.DisqualificationPayoff
public import Vegas.Game.OnePacket.History.Retention
public import Vegas.Game.OnePacket.Raw.Extension
public import Vegas.Game.OnePacket.Raw.InputValues

@[expose] public section

/-! # Audited client games and certificates for sequential compilation

The bounded raw-menu game fixes an evidence collector and deposit. A client
specification supplies the program, the ledger and the funding hypotheses for compiling
an abstract assessment. The artifact records ledger sequential equilibrium and
the complete source-configuration/payoff law.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction Ledger GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
  (bounds : MessageBounds setup.programOrderGraph) (horizon : Nat)
  (builder : (application setup deadlines leaks).Builder)
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

local notation "Initial" => initialDistribution setup
local notation "app" => application setup deadlines leaks
local notation "raw" => bounds.rawMenu deadlines leaks
local notation "one" => bounds.onePacketMenu deadlines leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) Initial horizon builder

/-- The bounded raw-menu ledger game with a stochastic count audit. -/
structure ClientGame
    (setup : Setup (Player := Player) (L := L)) (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    (bounds : MessageBounds setup.programOrderGraph) (horizon : Nat)
    (builder : (application setup deadlines leaks).Builder)
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) where
  evidenceCollector : EvidenceCollector (CountEvidence setup.programOrderGraph)
  deposit : Player → ℝ

namespace ClientGame

variable {setup deadlines leaks bounds horizon builder parameter utility disqualifiedPayoff}
  (game : ClientGame setup deadlines leaks bounds horizon builder parameter utility
    disqualifiedPayoff)

/-- The distribution of base utilities after the terminal count-audit deduction. -/
def settlement : (app).ProtocolState → PMF (Player → ℝ) :=
  TerminalAudit.settlement
    (disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks)
    (app).stateTraffic (countAudit deadlines leaks game.evidenceCollector.sample) game.deposit

/-- The complete source configuration, including the record of disqualifications, jointly with
the settled-payoff vector of a ledger state. -/
def observation (state : (app).ProtocolState) :
    PMF (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)) :=
  (game.settlement state).map fun payoffs =>
    (sourceConfig? setup deadlines leaks state, payoffs)

/-- A player's expected audited utility at a ledger protocol state. -/
def payoff (who : Player) (state : (app).ProtocolState) : ℝ :=
  TerminalAudit.utility
    (disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks)
    (app).stateTraffic (countAudit deadlines leaks game.evidenceCollector.sample)
    game.deposit state who

end ClientGame

/-- What the supplied ledger has to provide: its ledger, its catalogue of values, and an audit
whose charges outweigh what a packet outside the rules can gain. This does not compare payoffs of
the program. Catalogue coverage includes every off-path payload value and therefore entails finite
binding and publication value carriers. -/
structure LedgerSpec where
  game : ClientGame setup deadlines leaks bounds horizon builder parameter utility
    disqualifiedPayoff
  /-- Every ledger nature kernel has finite support. -/
  finiteNature : (app).FiniteNature Initial builder
  wellFormed : setup.WellFormed
  delay : setup.programOrderGraph.EventId → Nat
  bound : setup.programOrderGraph.EventId → Nat
  reaction : ReactionBound deadlines leaks Initial horizon builder delay
  inclusion : InclusionBound deadlines leaks Initial horizon builder bound
  completes : CompletesPlay deadlines leaks Initial horizon builder
  meets : MeetsDeadlines deadlines delay bound
  /-- The finite wire catalogue contains every value of each binding and
  publication payload type, including off-equilibrium values. -/
  outputValues : bounds.CoversOutputValues
  capacity : ∀ who, bindingEventCount setup.programOrderGraph who < bounds.candidateCount
  observationRate : Player → ℝ
  deliveryRate : Player → ℝ
  delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who
  coverage : CountEvidenceCoverage game.evidenceCollector observationRate deliveryRate
  deposit_nonnegative : ∀ who, 0 ≤ game.deposit who
  /-- The guaranteed expected charge covers the gain between any terminal
  one-packet history and any terminal raw history, measured in base payoffs. -/
  funded : ∀ (compliant : ((one).protocol Initial horizon builder).TerminalHistory)
    (deviating : ((raw).protocol Initial horizon builder).TerminalHistory) who,
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
      deviating.1.state who -
      disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
        compliant.1.state who ≤
      observationRate who * deliveryRate who * game.deposit who

/-- The obligations for compiling a program in which everyone follows the rules: a ledger as
specified, on which nobody prefers to be disqualified. The source assessment is supplied separately,
so one specification serves every abstract equilibrium of the game. -/
structure ClientSpec extends LedgerSpec setup deadlines leaks bounds horizon builder parameter
    utility disqualifiedPayoff where
  disqualifiedPayoff_le : ∀ (final : setup.abstractProtocol.History) terminal,
    setup.terminalConfig? final.state = some terminal →
      ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who
  /-- Every value of each initial binding input type belongs to the catalogue. -/
  inputValues : bounds.CoversInputValues

variable {setup deadlines leaks bounds horizon builder parameter utility disqualifiedPayoff}

variable (spec : ClientSpec setup deadlines leaks bounds horizon builder
  parameter utility disqualifiedPayoff)

variable (setup deadlines leaks bounds horizon builder)

/-- One common ledger assessment realizes the decisions and beliefs of the abstract game;
the count audit and raw response aliases retain that assessment exactly. -/
structure ClientAssessmentRefinement
    (abstract : setup.abstractModel.BehavioralAssessment)
    (assessment : (model).BehavioralAssessment) where
  onLedger : (onePacketModel setup deadlines leaks bounds Initial horizon
    builder).BehavioralAssessment
  fidelity : OnePacketAssessmentFidelity setup deadlines leaks bounds horizon builder
    abstract onLedger
  extension : bounds.ExtendsOnePacketAssessment deadlines leaks Initial horizon builder
    onLedger assessment
  continuation : ∀
    (sourceHistory : ((bounds.onePacketMenu deadlines leaks).protocol Initial horizon
      builder).History)
    (rawHistory : ((raw).protocol Initial horizon builder).History),
    (reactiveNormalization deadlines leaks).history (raw)
        (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawHistory =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history sourceHistory →
    ((raw).runFrom Initial horizon builder assessment.strategy rawHistory).map
        ((reactiveNormalization deadlines leaks).history (raw)
          (bounds.rawMenu_recall deadlines leaks) Initial horizon builder) =
      ((bounds.onePacketMenu deadlines leaks).runFrom Initial horizon builder onLedger.strategy
        sourceHistory).map
        (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history

variable {setup deadlines leaks bounds horizon builder}

/-- Actual settled continuations of one assessment refinement. Matching legal
histories retain their complete normalized terminal-history/payoff law without
charges. Clean regular boundaries also retain terminal configuration, ordinary payoff
and freedom from disqualifications and failed reveals. -/
def ClientContinuationCorrectness
    (game : ClientGame setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (assessment : (model).BehavioralAssessment)
    (refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract assessment) : Prop :=
  ∀ (ledgerStart : ((one).protocol Initial horizon builder).History)
    (rawStart : ((raw).protocol Initial horizon builder).History),
    (reactiveNormalization deadlines leaks).history (raw)
        (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history ledgerStart →
    (∀ final ∈ ((raw).runFrom Initial horizon builder assessment.strategy rawStart).support,
      ∀ who, TerminalAudit.charge (app).stateTraffic
        (countAudit deadlines leaks game.evidenceCollector.sample) final.state who = 0) ∧
    ((raw).runFrom Initial horizon builder assessment.strategy rawStart).bind (fun final =>
      (game.settlement final.state).map fun payoffs =>
        ((reactiveNormalization deadlines leaks).history (raw)
          (bounds.rawMenu_recall deadlines leaks) Initial horizon builder final, payoffs)) =
      ((one).runFrom Initial horizon builder refinement.onLedger.strategy ledgerStart).map
        (fun final =>
          ((bounds.onePacketRestriction deadlines leaks Initial horizon builder).history final,
            disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
              final.state)) ∧
    ∀ (rank : Nat) (anchor : (app).Execution),
      ledgerStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩ →
      ReachedBoundary setup deadlines leaks horizon builder rank anchor →
      ∀ point, orderedPrefix? setup rank anchor.application.config = some point →
      ProtocolState.Regular setup.program point →
      (∀ final ∈ ((raw).runFrom Initial horizon builder assessment.strategy rawStart).support,
        ∃ (control : (app).Control) (terminal : Config Player L setup.program.terminalCtx),
          final.state = some control ∧
          sourceConfig? setup deadlines leaks final.state = some terminal ∧
          control.execution.application.config.disqualified = ∅ ∧
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
      ((raw).runFrom Initial horizon builder assessment.strategy rawStart).bind
          (fun final => game.observation final.state) =
        (setup.continuationDistribution (setup.abstractOpeningProfile abstract.strategy)
          (some point)).map
          (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal)))

/-- A semantic artifact retaining the abstract assessment at source decisions,
certifying equilibrium in the bounded raw response-menu game, and preserving
the complete terminal configuration and settled payoff law. -/
structure ClientCompilation (abstract : setup.abstractModel.BehavioralAssessment) where
  assessment : (model).BehavioralAssessment
  refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
    abstract assessment
  ledgerEquilibrium : refinement.onLedger.IsSequentialEquilibrium
    ((bounds.onePacketMenu deadlines leaks).decisionInformationAntichain Initial horizon builder)
    ((bounds.onePacketMenu deadlines leaks).bounded Initial horizon builder).wellFoundedHistories
    (fun who final => disqualificationBase setup deadlines parameter utility disqualifiedPayoff
      leaks final.state who)
  equilibrium : assessment.IsSequentialEquilibrium
    ((raw).decisionInformationAntichain Initial horizon builder)
    ((raw).bounded Initial horizon builder).wellFoundedHistories
    (fun who final => spec.game.payoff who final.state)
  continuation : ClientContinuationCorrectness spec.game abstract assessment refinement
  noneDisqualified : ∀ final ∈ ((raw).run Initial horizon builder assessment.strategy).support,
    ∀ control, final.state = some control → control.execution.application.config.disqualified = ∅
  noCharges : ∀ final ∈ ((raw).run Initial horizon builder assessment.strategy).support,
    ∀ who, TerminalAudit.charge (app).stateTraffic
      (countAudit deadlines leaks spec.game.evidenceCollector.sample) final.state who = 0
  outcomeDistribution_eq : ((raw).run Initial horizon builder assessment.strategy).bind
      (fun final => spec.game.observation final.state) =
    (setup.abstractModel.runBehavioral abstract.strategy
      (instructionCount setup.program + 1)).map
      (programConfigAndPayoffs setup parameter utility disqualifiedPayoff)

end Vegas
