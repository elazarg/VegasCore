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
an intended assessment. The artifact records ledger sequential equilibrium and
the complete source-configuration/payoff law.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction Ledger GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (builder : (application setup timeouts leaks).Builder)
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "one" => bounds.onePacketMenu timeouts leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu timeouts leaks) Initial horizon builder

/-- The bounded raw-menu ledger game with a stochastic count audit. -/
structure ClientGame
    (setup : Setup (Player := Player) (L := L)) (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
    (builder : (application setup timeouts leaks).Builder)
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) where
  evidenceCollector : EvidenceCollector (CountEvidence setup.informationGraph)
  deposit : Player → ℝ

namespace ClientGame

variable {setup timeouts leaks bounds horizon builder parameter utility disqualifiedPayoff}
  (game : ClientGame setup timeouts leaks bounds horizon builder parameter utility
    disqualifiedPayoff)

/-- The distribution of base utilities after the terminal count-audit deduction. -/
def settlement : (app).ProtocolState → PMF (Player → ℝ) :=
  TerminalAudit.settlement
    (disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks)
    (app).stateTraffic (countAudit timeouts leaks game.evidenceCollector.sample) game.deposit

/-- The complete source configuration, including the record of disqualifications, jointly with
the settled-payoff vector of a ledger state. -/
def observation (state : (app).ProtocolState) :
    PMF (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)) :=
  (game.settlement state).map fun payoffs =>
    (sourceReadout setup timeouts leaks state, payoffs)

/-- A player's expected audited utility at a ledger protocol state. -/
def payoff (who : Player) (state : (app).ProtocolState) : ℝ :=
  TerminalAudit.utility
    (disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks)
    (app).stateTraffic (countAudit timeouts leaks game.evidenceCollector.sample)
    game.deposit state who

end ClientGame

/-- What the supplied ledger has to provide: its ledger, its catalogue of values, and an audit
whose charges outweigh what a packet outside the rules can gain. This does not compare payoffs of
the program. Catalogue coverage includes every off-path payload value and therefore entails finite
binding and publication value carriers. -/
structure LedgerSpec where
  game : ClientGame setup timeouts leaks bounds horizon builder parameter utility
    disqualifiedPayoff
  /-- Every ledger nature kernel has finite support. -/
  finiteNature : (app).FiniteNature Initial builder
  wellFormed : setup.WellFormed
  delay : setup.informationGraph.EventId → Nat
  bound : setup.informationGraph.EventId → Nat
  opportunity : Opportunity timeouts leaks Initial horizon builder delay
  inclusion : ProtectedInclusion timeouts leaks Initial horizon builder bound
  completes : CompletesPlay timeouts leaks Initial horizon builder
  meets : MeetsDeadlines timeouts delay bound
  /-- The finite wire catalogue contains every value of each binding and
  publication payload type, including off-equilibrium values. -/
  outputValues : bounds.CoversOutputValues
  capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount
  observationRate : Player → ℝ
  deliveryRate : Player → ℝ
  delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who
  coverage : CountEvidenceCoverage game.evidenceCollector observationRate deliveryRate
  deposit_nonnegative : ∀ who, 0 ≤ game.deposit who
  /-- The guaranteed expected charge covers the gain between any terminal
  one-packet history and any terminal raw history, measured in base payoffs. -/
  funded : ∀ (compliant : ((one).protocol Initial horizon builder).TerminalHistory)
    (deviating : ((raw).protocol Initial horizon builder).TerminalHistory) who,
    disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks deviating.1.state
      who -
      disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks
        compliant.1.state who ≤
      observationRate who * deliveryRate who * game.deposit who

/-- The obligations for compiling a program in which everyone follows the rules: a ledger as
specified, on which nobody prefers to be disqualified. The source assessment is supplied separately,
so one specification serves every intended equilibrium of the game. -/
structure ClientSpec extends LedgerSpec setup timeouts leaks bounds horizon builder parameter
    utility disqualifiedPayoff where
  exitBelow : ∀ (final : setup.intendedProtocol.History) terminal,
    setup.protocolReadout final.state = some terminal →
      ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who
  /-- Every value of each initial binding input type belongs to the catalogue. -/
  inputValues : bounds.CoversInputValues

variable {setup timeouts leaks bounds horizon builder parameter utility disqualifiedPayoff}

variable (spec : ClientSpec setup timeouts leaks bounds horizon builder
  parameter utility disqualifiedPayoff)

variable (setup timeouts leaks bounds horizon builder)

/-- One common ledger assessment realizes the intended decisions and beliefs;
the count audit and raw response aliases retain that assessment exactly. -/
structure ClientAssessmentRefinement
    (intended : setup.intendedModel.BehavioralAssessment)
    (assessment : (model).BehavioralAssessment) where
  onLedger : (onePacketModel setup timeouts leaks bounds Initial horizon
    builder).BehavioralAssessment
  fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon builder
    intended onLedger
  extension : bounds.ExtendsOnePacketAssessment timeouts leaks Initial horizon builder
    onLedger assessment
  continuation : ∀
    (sourceHistory : ((bounds.onePacketMenu timeouts leaks).protocol Initial horizon
      builder).History)
    (rawHistory : ((raw).protocol Initial horizon builder).History),
    (reactiveNormalization timeouts leaks).history (raw)
        (bounds.rawMenu_recall timeouts leaks) Initial horizon builder rawHistory =
      (bounds.onePacketRestriction timeouts leaks Initial horizon builder).history sourceHistory →
    ((raw).runFrom Initial horizon builder assessment.strategy rawHistory).map
        ((reactiveNormalization timeouts leaks).history (raw)
          (bounds.rawMenu_recall timeouts leaks) Initial horizon builder) =
      ((bounds.onePacketMenu timeouts leaks).runFrom Initial horizon builder onLedger.strategy
        sourceHistory).map
        (bounds.onePacketRestriction timeouts leaks Initial horizon builder).history

variable {setup timeouts leaks bounds horizon builder}

/-- Actual settled continuations of one assessment refinement. Matching legal
histories retain their complete normalized terminal-history/payoff law without
charges. Clean intended boundaries also retain source readout, ordinary payoff
and freedom from disqualifications and failed reveals. -/
def ClientContinuationCorrectness
    (game : ClientGame setup timeouts leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (intended : setup.intendedModel.BehavioralAssessment)
    (assessment : (model).BehavioralAssessment)
    (refinement : ClientAssessmentRefinement setup timeouts leaks bounds horizon builder
      intended assessment) : Prop :=
  ∀ (ledgerStart : ((one).protocol Initial horizon builder).History)
    (rawStart : ((raw).protocol Initial horizon builder).History),
    (reactiveNormalization timeouts leaks).history (raw)
        (bounds.rawMenu_recall timeouts leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction timeouts leaks Initial horizon builder).history ledgerStart →
    (∀ final ∈ ((raw).runFrom Initial horizon builder assessment.strategy rawStart).support,
      ∀ who, TerminalAudit.charge (app).stateTraffic
        (countAudit timeouts leaks game.evidenceCollector.sample) final.state who = 0) ∧
    ((raw).runFrom Initial horizon builder assessment.strategy rawStart).bind (fun final =>
      (game.settlement final.state).map fun payoffs =>
        ((reactiveNormalization timeouts leaks).history (raw)
          (bounds.rawMenu_recall timeouts leaks) Initial horizon builder final, payoffs)) =
      ((one).runFrom Initial horizon builder refinement.onLedger.strategy ledgerStart).map
        (fun final =>
          ((bounds.onePacketRestriction timeouts leaks Initial horizon builder).history final,
            disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks
              final.state)) ∧
    ∀ (rank : Nat) (anchor : (app).Execution),
      ledgerStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩ →
      ReachedBoundary setup timeouts leaks horizon builder rank anchor →
      ∀ point, orderedPrefix? setup rank anchor.application.config = some point →
      ProtocolState.Intended setup.program point →
      (∀ final ∈ ((raw).runFrom Initial horizon builder assessment.strategy rawStart).support,
        ∃ (control : (app).Control) (terminal : Config Player L setup.program.terminalCtx),
          final.state = some control ∧
          sourceReadout setup timeouts leaks final.state = some terminal ∧
          control.execution.application.config.disqualified = ∅ ∧
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
      ((raw).runFrom Initial horizon builder assessment.strategy rawStart).bind
          (fun final => game.observation final.state) =
        (setup.continuationDistribution (setup.intendedOpeningProfile intended.strategy)
          (some point)).map
          (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal)))

/-- A semantic artifact retaining the intended assessment at source decisions,
certifying equilibrium in the bounded raw response-menu game, and preserving
the complete source readout and settled payoff law. -/
structure ClientCompilation (intended : setup.intendedModel.BehavioralAssessment) where
  assessment : (model).BehavioralAssessment
  refinement : ClientAssessmentRefinement setup timeouts leaks bounds horizon builder
    intended assessment
  ledgerEquilibrium : refinement.onLedger.IsSequentialEquilibrium
    ((bounds.onePacketMenu timeouts leaks).decisionInformationAntichain Initial horizon builder)
    ((bounds.onePacketMenu timeouts leaks).bounded Initial horizon builder).wellFoundedHistories
    (fun who final => disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks
      final.state who)
  equilibrium : assessment.IsSequentialEquilibrium
    ((raw).decisionInformationAntichain Initial horizon builder)
    ((raw).bounded Initial horizon builder).wellFoundedHistories
    (fun who final => spec.game.payoff who final.state)
  continuation : ClientContinuationCorrectness spec.game intended assessment refinement
  noneDisqualified : ∀ final ∈ ((raw).run Initial horizon builder assessment.strategy).support,
    ∀ control, final.state = some control → control.execution.application.config.disqualified = ∅
  noCharges : ∀ final ∈ ((raw).run Initial horizon builder assessment.strategy).support,
    ∀ who, TerminalAudit.charge (app).stateTraffic
      (countAudit timeouts leaks spec.game.evidenceCollector.sample) final.state who = 0
  outcomeDistribution_eq : ((raw).run Initial horizon builder assessment.strategy).bind
      (fun final => spec.game.observation final.state) =
    (setup.intendedModel.runBehavioral intended.strategy
      (instructionCount setup.program + 1)).map
      (programReadoutDisqualification setup parameter utility disqualifiedPayoff)

end Vegas
