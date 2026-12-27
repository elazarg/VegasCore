module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Compiler
public import Vegas.Game.OnePacket.Raw.Fidelity

@[expose] public section

/-! # What a client of the ledger keeps from the program

A client compiled from an equilibrium of a program in which nobody may omit an action keeps its
decisions and beliefs on the raw ledger, on and off the path
(`Vegas.ClientCompilation.keeps_decisions_and_beliefs`). From a clean service boundary the results
and settled payoffs are those of the program
(`Vegas.ClientCompilation.clients_continuation_at_sourceBoundary`).

So the ledger adds to a client only what the program has no answer for: how a packet looks, when to
speak after missing the first chance, and what to do after somebody has broken the rules.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}
  {spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility
    disqualifiedPayoff}
  {intended : setup.intendedModel.BehavioralAssessment} (compiled : ClientCompilation spec intended)

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "one" => bounds.onePacketMenu timeouts leaks

namespace ClientCompilation

/-- **A client keeps the decisions and beliefs of the program**, at every turn for one of its
decisions, on and off the path. -/
theorem keeps_decisions_and_beliefs :
    AssessmentFidelity (.whole spec.wellFormed) timeouts leaks bounds horizon scheduler (raw)
      intended compiled.assessment :=
  compiled.refinement.fidelity.program.raw compiled.refinement.extension

/-- Physical continuations from represented clean source boundaries retain
the joint source-configuration and actual settled-payoff law, with no disqualifications,
failed reveals or audit charges, including outside equilibrium play. -/
theorem clients_continuation_at_sourceBoundary
    (rank : Nat)
    (nativeStart : ((one).protocol Initial horizon scheduler).History)
    (rawStart : ((raw).protocol Initial horizon scheduler).History)
    (same : (reactiveNormalization timeouts leaks).history (raw)
      (bounds.rawMenu_recall timeouts leaks) Initial horizon scheduler rawStart =
      (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).history nativeStart)
    (anchor : (app).Execution)
    (state : nativeStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon scheduler rank anchor)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank anchor.application.config = some point)
    (pointIntended : ProtocolState.Intended setup.program point) :
    ((app).finish Initial horizon scheduler compiled.clients rawStart.state).bind
        spec.game.observation =
      (setup.continuationDistribution (setup.intendedOpeningProfile intended.strategy)
        (some point)).map
        (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal))) ∧
    ∀ outcome ∈ ((app).finish Initial horizon scheduler compiled.clients rawStart.state).support,
      ∃ (control : (app).Control) (terminal : Config Player L setup.program.terminalCtx),
        outcome = some control ∧
        sourceReadout setup timeouts leaks outcome = some terminal ∧
        control.execution.application.config.disqualified = ∅ ∧
        (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
        ∀ who, TerminalAudit.charge (app).stateTraffic
          (countAudit timeouts leaks spec.game.evidenceService.sample) outcome who = 0 := by
  refine ⟨compiled.refinement.physical_continuation_source_settlement spec nativeStart rawStart same
    rank anchor state boundary point decoded pointIntended, ?_⟩
  intro outcome supported
  obtain ⟨control, terminal, current, read, disqualifications, reveals⟩ :=
    compiled.refinement.physical_continuation_source_clean spec nativeStart rawStart same rank
      anchor state boundary point decoded pointIntended outcome supported
  exact ⟨control, terminal, current, read, disqualifications, reveals,
    compiled.refinement.physical_continuation_noCharges spec nativeStart rawStart same outcome
      supported⟩

end ClientCompilation

end Vegas
