module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Compiler
public import Vegas.Game.OnePacket.Raw.Client
public import Vegas.Game.OnePacket.Raw.Fidelity

@[expose] public section

/-! # What a client of the ledger keeps from the program

An equilibrium of a program in which nobody may omit an action compiles to clients of its strategies
(`Vegas.ClientCompilation.strategy_eq_client`). They keep its decisions and beliefs on the raw
ledger, on and off the path (`Vegas.ClientCompilation.keeps_decisions_and_beliefs`). From a clean
ledger boundary the results and settled payoffs are those of the program
(`Vegas.ClientCompilation.clients_continuation_at_sourceBoundary`).

So the ledger adds to a client only what the program has no answer for: how a packet looks, when to
speak after missing the first chance, and what to do after somebody has broken the rules.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction Ledger GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}
  {spec : ClientSpec setup deadlines leaks bounds horizon builder parameter utility
    disqualifiedPayoff}
  {abstract : setup.abstractModel.BehavioralAssessment} (compiled : ClientCompilation spec abstract)

local notation "Initial" => initialDistribution setup
local notation "app" => application setup deadlines leaks
local notation "raw" => bounds.rawMenu deadlines leaks
local notation "one" => bounds.onePacketMenu deadlines leaks

namespace ClientCompilation

/-- **What the compiler builds are clients** of the strategies of the program. -/
theorem strategy_eq_client :
    ∃ filling : ClientFilling (.whole spec.wellFormed) deadlines leaks bounds horizon builder,
      compiled.assessment.strategy = rawClient filling abstract.strategy :=
  exists_rawClient_of_extends compiled.refinement.extension compiled.refinement.fidelity.strategy

/-- **A client keeps the decisions and beliefs of the program**, at every turn for one of its
decisions, on and off the path. -/
theorem keeps_decisions_and_beliefs :
    AssessmentFidelity (.whole spec.wellFormed) deadlines leaks bounds horizon builder (raw)
      abstract compiled.assessment :=
  compiled.refinement.fidelity.program.raw compiled.refinement.extension

/-- Ledger continuations from represented clean source boundaries retain
the joint source-configuration and actual settled-payoff law, with no disqualifications,
failed reveals or audit charges, including outside equilibrium play. -/
theorem clients_continuation_at_sourceBoundary
    (rank : Nat)
    (ledgerStart : ((one).protocol Initial horizon builder).History)
    (rawStart : ((raw).protocol Initial horizon builder).History)
    (same : (reactiveNormalization deadlines leaks).history (raw)
      (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history ledgerStart)
    (anchor : (app).Execution)
    (state : ledgerStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup deadlines leaks horizon builder rank anchor)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank anchor.application.config = some point)
    (pointRegular : ProtocolState.Regular setup.program point) :
    ((app).finish Initial horizon builder compiled.clients rawStart.state).bind
        spec.game.observation =
      (setup.continuationDistribution (setup.abstractOpeningProfile abstract.strategy)
        (some point)).map
        (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal))) ∧
    ∀ outcome ∈ ((app).finish Initial horizon builder compiled.clients rawStart.state).support,
      ∃ (control : (app).Control) (terminal : Config Player L setup.program.terminalCtx),
        outcome = some control ∧
        sourceReadout setup deadlines leaks outcome = some terminal ∧
        control.execution.application.config.disqualified = ∅ ∧
        (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
        ∀ who, TerminalAudit.charge (app).stateTraffic
          (countAudit deadlines leaks spec.game.evidenceCollector.sample) outcome who = 0 := by
  refine ⟨compiled.refinement.ledger_continuation_source_settlement spec ledgerStart rawStart same
    rank anchor state boundary point decoded pointRegular, ?_⟩
  intro outcome supported
  obtain ⟨control, terminal, current, read, disqualifications, reveals⟩ :=
    compiled.refinement.ledger_continuation_source_clean spec ledgerStart rawStart same rank
      anchor state boundary point decoded pointRegular outcome supported
  exact ⟨control, terminal, current, read, disqualifications, reveals,
    compiled.refinement.ledger_continuation_noCharges spec ledgerStart rawStart same outcome
      supported⟩

end ClientCompilation

end Vegas
