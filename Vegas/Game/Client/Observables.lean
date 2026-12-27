module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Compiler

@[expose] public section

/-! # Observable laws and equilibrium outcome coverage of compiled clients

Stochastic observations preserve the certified joint source-configuration and payoff
law. Every abstract equilibrium law belongs to the clean ledger equilibrium
laws; no reflection claim about additional ledger equilibria is required.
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
  {spec : ClientSpec setup deadlines leaks bounds horizon builder
    parameter utility disqualifiedPayoff}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup deadlines leaks
local notation "raw" => bounds.rawMenu deadlines leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) Initial horizon builder

namespace ClientCompilation

variable {abstract : setup.abstractModel.BehavioralAssessment}
  (compiled : ClientCompilation spec abstract)

/-- Every stochastic observation of the complete source configuration and settled
payoff has its abstract law; the observation needs no finite-support premise. -/
theorem clients_postprocessDistribution {Result : Type}
    (read : Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) → PMF Result) :
    ((app).finish Initial horizon builder compiled.clients none).bind
        (fun state => (spec.game.observation state).bind read) =
      (setup.abstractModel.runBehavioral abstract.strategy
        (instructionCount setup.program + 1)).bind
        (fun final =>
          read (programReadoutDisqualification setup parameter utility disqualifiedPayoff final)) :=
            by
  have same := congrArg (fun law => law.bind read) compiled.clients_outcomeDistribution
  simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using same

/-- Ledger clients preserve every stochastic observation of the same certified joint law. -/
theorem ledgerClients_postprocessDistribution (unobserved : leaks.DeliversNothing) {Result : Type}
    (read : Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) → PMF Result) :
    ((app).finish Initial horizon builder compiled.ledgerClients none).bind
        (fun state => (spec.game.observation state).bind read) =
      (setup.abstractModel.runBehavioral abstract.strategy
        (instructionCount setup.program + 1)).bind
        (fun final =>
          read (programReadoutDisqualification setup parameter utility disqualifiedPayoff final)) :=
            by
  rw [compiled.ledgerClients_finish_eq_clients unobserved]
  exact compiled.clients_postprocessDistribution read

end ClientCompilation

namespace ClientSpec

/-- Every abstract sequential-equilibrium joint law has a ledger equilibrium
implementation with no disqualifications or audit charges on its supported paths. -/
theorem abstract_outcomeDistributions_subset (spec : ClientSpec setup deadlines leaks bounds
    horizon builder parameter utility disqualifiedPayoff) :
    {law | ∃ abstract : setup.abstractModel.BehavioralAssessment,
      setup.AbstractSequentialEquilibrium parameter utility abstract ∧
        (setup.abstractModel.runBehavioral abstract.strategy
          (instructionCount setup.program + 1)).map
          (programReadoutDisqualification setup parameter utility disqualifiedPayoff) = law} ⊆
    {law | ∃ target : (model).BehavioralAssessment,
      target.IsSequentialEquilibrium
      ((raw).decisionInformationAntichain Initial horizon builder)
      ((raw).bounded Initial horizon builder).wellFoundedHistories
      (fun who final => spec.game.payoff who final.state) ∧
      (∀ final ∈ ((raw).run Initial horizon builder target.strategy).support,
        ∀ control, final.state = some control →
          control.execution.application.config.disqualified = ∅) ∧
      (∀ final ∈ ((raw).run Initial horizon builder target.strategy).support,
        ∀ who, TerminalAudit.charge (app).stateTraffic
          (countAudit deadlines leaks spec.game.evidenceCollector.sample) final.state who = 0) ∧
      ((raw).run Initial horizon builder target.strategy).bind
        (fun final => spec.game.observation final.state) = law} := by
  rintro law ⟨abstract, equilibrium, rfl⟩
  let compiled := spec.compile abstract equilibrium
  exact ⟨compiled.assessment, compiled.equilibrium, compiled.noneDisqualified,
    compiled.noCharges, compiled.outcomeDistribution_eq⟩

end ClientSpec

end Vegas
