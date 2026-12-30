module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Compiler
public import Vegas.Game.Ledger.TerminalObservation
public import Vegas.Game.Ledger.DisqualificationPayoff
public import Vegas.Game.Program.Payouts

@[expose] public section

/-! # Monetary sequential preservation

The complete terminal configuration and absence of disqualifications and audit charges
determine the realized executable receipts, independently of the utility used
to prove equilibrium.
-/

noncomputable section

namespace Vegas

section

/-! ## The valuation part of the payoff without disqualifications

On states in which no player is disqualified, the valuation component of the payoff is a function of
the typed terminal state of the program.
-/

open SourceProgram GameTheory GameTheory.Enforcement GameTheory.Math.Probability
  Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {Parameter : Type} (parameter : State L setup.context → Parameter)

/-- On ledger support without disqualifications, valuation factors through the
terminal configuration, even when the terminal configuration is absent. -/
theorem disqualificationBase_valuation_factors
    (valuation : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedValuation : Player → ℝ)
    (law : PMF (application setup deadlines leaks).ProtocolState)
    (clear : ∀ control, some control ∈ law.support →
      control.execution.application.config.disqualified = ∅) :
    ∀ state ∈ law.support,
      disqualificationBase setup deadlines parameter valuation disqualifiedValuation leaks state =
        fun who => (sourceConfig? setup deadlines leaks state).elim 0
          (fun terminal => valuation (setup.parameterOutcome parameter terminal) who) := by
  intro state supported
  funext who
  cases state with
  | none => rfl
  | some control =>
      have active : who ∉ control.execution.application.config.disqualified := by
        rw [clear control supported]
        exact Finset.notMem_empty _
      rw [disqualificationBase_of_not_disqualified setup deadlines parameter valuation
        disqualifiedValuation leaks
        control who active]
      cases read : sourceConfig? setup deadlines leaks (some control) with
      | none => rfl
      | some terminal =>
          apply disqualificationTerminalUtility_of_not_disqualified
          change who ∉ terminal.disqualifications.disqualified
          rw [ledgerSourceConfig?_disqualifications setup setup.programOrderDependencies
            deadlines.duration
            leaks control
            terminal read]
          exact active

end

section

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction Ledger

variable {Player : Type} [instDecEq : DecidableEq Player] [instFintype : Fintype Player]
  {L : IExpr} [instResult : IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
  (bounds : MessageBounds setup.programOrderGraph) (horizon : Nat)
  (builder : (application setup deadlines leaks).Builder)

local notation "app" => application setup deadlines leaks
local notation "Initial" => initialDistribution setup

local notation "raw" => bounds.rawMenu deadlines leaks
local notation "R" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) Initial horizon builder

variable {Parameter : Type} (parameter : State L setup.context → Parameter)

variable {setup deadlines leaks bounds horizon builder parameter} in
/-- Audited executable receipts retain the same fixed source readers. -/
def ClientSpec.programPayoutObservation
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter utility
      disqualifiedPayoff)
    (state : (app).ProtocolState) : PMF (TerminalObservation setup) :=
  (TerminalAudit.settlement
    (disqualificationBase setup deadlines parameter
      (fun outcome who => setup.transfers outcome.2 who)
      (fun who => (setup.disqualificationTransfers who : ℝ)) leaks)
    (app).stateTraffic (countAudit deadlines leaks spec.game.evidenceCollector.sample)
    spec.game.deposit state).map fun receipts =>
      TerminalObservation.read setup
        ((sourceConfig? setup deadlines leaks state).map
          (fun config => (config.state, config.disqualifications))) receipts

/-- Play of the abstract game, read jointly with the setup's executable receipts. -/
def SourceProgram.Setup.abstractPayoutDistribution
    (abstract : setup.abstractModel.BehavioralAssessment) : PMF (TerminalObservation setup) :=
  (setup.abstractModel.runBehavioral abstract.strategy (instructionCount setup.program + 1)).map
    fun final => TerminalObservation.read setup
      ((setup.terminalConfig? final.state).map
        (fun config => (config.state, config.disqualifications)))
      (fun who => (setup.terminalConfig? final.state).elim 0 (fun terminal =>
        setup.transfers (setup.program.publicOutcome terminal) who))

variable (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

local notation "read" => sourceConfig? setup deadlines leaks

/-- Clean compiled play preserves executable receipts for any equilibrium utility. -/
theorem abstract_raw_programPayouts_preserved
    (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter utility
    disqualifiedPayoff) (abstract : setup.abstractModel.BehavioralAssessment)
    (compiled : ClientCompilation spec abstract) :
    ((raw).run Initial horizon builder compiled.assessment.strategy).bind
        (fun final => spec.programPayoutObservation final.state) =
      setup.abstractPayoutDistribution abstract := by
  classical
  let onLedger := (raw).run Initial horizon builder compiled.assessment.strategy
  let source := setup.abstractModel.runBehavioral abstract.strategy
    (instructionCount setup.program + 1)
  let states := onLedger.map History.state
  let cash : Parameter × PublicOutcome setup.program → Player → ℝ :=
    fun outcome who => setup.transfers outcome.2 who
  let disqualifiedPayoff := fun who => (setup.disqualificationTransfers who : ℝ)
  let reader := fun terminal : Option (Config Player L setup.program.terminalCtx) =>
    TerminalObservation.read setup (terminal.map
      (fun config => (config.state, config.disqualifications)))
      (fun who => terminal.elim 0 (fun config => setup.transfers
        (setup.program.publicOutcome config) who))
  have readLaw : onLedger.map (fun final => read final.state) =
      source.map (fun final => setup.terminalConfig? final.state) := by
    have projected := congrArg (PMF.map Prod.fst) compiled.outcomeDistribution_eq
    have constant (final : ((raw).protocol Initial horizon builder).History) :
        (spec.game.settlement final.state).map (fun _ => read final.state) =
          PMF.pure (read final.state) := PMF.map_const _ _
    simp only [ClientGame.observation, PMF.map_bind, PMF.map_comp, Function.comp_def,
      programConfigAndPayoffs] at projected
    simp_rw [constant] at projected
    exact projected
  have clear : ∀ control, some control ∈ states.support →
      control.execution.application.config.disqualified = ∅ := by
    intro control supported
    obtain ⟨final, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
    exact compiled.noneDisqualified final reached control same
  have factors := disqualificationBase_valuation_factors (deadlines := deadlines) (leaks := leaks)
    parameter cash disqualifiedPayoff states clear
  have cleanObservation (final) (supported : final ∈ onLedger.support) :
      spec.programPayoutObservation final.state = PMF.pure (reader (read final.state)) := by
    have present : final.state ∈ states.support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
    rw [ClientSpec.programPayoutObservation,
      TerminalAudit.settlement_clean _ _ _ _ _ (compiled.noCharges final supported),
      PMF.pure_map, factors final.state present]
    rfl
  calc
    _ = onLedger.map (fun final => reader (read final.state)) := by
      rw [← PMF.bind_pure_comp]
      exact bind_congr_on_support _ cleanObservation
    _ = setup.abstractPayoutDistribution abstract := by
      have observed := congrArg (PMF.map reader) readLaw
      simp only [PMF.map_comp, Function.comp_def] at observed
      exact observed

/-- The same cash law holds for the compiled ledger clients. -/
theorem ClientCompilation.clients_programPayouts_preserved
    (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter utility
    disqualifiedPayoff) (abstract : setup.abstractModel.BehavioralAssessment)
    (compiled : ClientCompilation spec abstract) :
    ((app).finish Initial horizon builder compiled.clients none).bind
        spec.programPayoutObservation =
      setup.abstractPayoutDistribution abstract := by
  rw [← compiled.clients_stateDistribution, PMF.bind_map]
  exact abstract_raw_programPayouts_preserved setup deadlines leaks bounds horizon builder
    parameter utility disqualifiedPayoff spec abstract compiled

end

end Vegas
