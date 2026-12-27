module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.Raw
public import Vegas.Game.Ledger.TurnSettlement
public import Vegas.Game.Ledger.TerminalObservation
public import GameTheoryExtensions.Math.Probability.TotalVariation

@[expose] public section

/-! # Client laws and observable guarantees on the ledger

The common terminal observation retains the typed cells, record of disqualifications,
original inputs, public result and entire realized settlement vector. Its joint law is
within the product deferral error of the source law for every source profile.
Equilibrium assumptions are unnecessary. Event probabilities and bounded
observable expectations inherit lower bounds with the same law error.
-/

noncomputable section

namespace Vegas.LedgerSetup

open Vegas.SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement Interaction Vegas.Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (ledger : LedgerSetup Player L)
  (admission : CommitmentInterface ledger.setup.program)

/-- The actual raw client's common terminal observation, including realized audit settlement. -/
def clientSettlementDistribution {turns : Nat}
    (timing : TurnTiming ledger.setup.informationGraph turns)
    (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (utility : State L ledger.setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) :
    PMF (TerminalObservation ledger.setup) :=
  let settle := TerminalAudit.settlement
    (ledgerBaseUtility ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks
      (fun config => utility (config.state, config.disqualifications)))
    ((auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
      ledger.duration))
      ledger.leaks)
    (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks sample) deposit
  (ledger.run ledger.rawMenu
      (ledger.clientProfile admission ledger.rawMenu timing source)).bind fun final =>
        (settle final.state).map fun payoffs =>
          TerminalObservation.read ledger.setup
            ((ledgerReadout ledger.setup ledger.setup.informationDependencies
              ledger.duration ledger.leaks
              final.state).map (fun config => (config.state, config.disqualifications))) payoffs

/-- The source law uses the same fixed terminal-input and public-result reader. -/
def sourceSettlementDistribution
    (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (utility : State L ledger.setup.program.terminalCtx × Disqualifications Player → Player → ℝ) :
    PMF (TerminalObservation ledger.setup) :=
  (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map
    (fun config => TerminalObservation.read ledger.setup
      (some (config.state, config.disqualifications))
        (utility (config.state, config.disqualifications)))

/-- Every source profile's raw clients reproduce its joint law within the
product deferral error. Neither rationality nor a payoff-range premise is needed. -/
theorem clientSettlementDistribution_withinTV
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : State L ledger.setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) :
    PMF.WithinTV timing.deferralError
      (ledger.clientSettlementDistribution admission timing source sample utility deposit)
      (ledger.sourceSettlementDistribution admission source utility) := by
  have close := compiledClients_clientPolicy_settlement_distributionError
    (fun event => (ledger.setup.dataflowGraph.sequentialize_solitary event).ownerSolitary)
    ledger.timely
    timing
    (ledger.setup.decodeBehavioralProfile admission source)
    (firstTurn_readout_distribution ledger.setup ledger.leaks ledger.timely ledger.meets
      turns _ (fun _ => BehavioralPolicy.normalizeDisclosures_authentic _ _)) ledger.rawMenu
    (ledger.rawMenu_admits admission timing source) sample authentic utility deposit
  convert close.map (Function.uncurry (TerminalObservation.read ledger.setup)) using 1 <;>
    simp only [clientSettlementDistribution, sourceSettlementDistribution, PMF.map_bind,
      PMF.map_comp,
      Function.comp_def, Function.uncurry]
  rfl

end Vegas.LedgerSetup
