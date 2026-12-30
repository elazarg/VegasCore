module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.ClientPolicy
public import Vegas.Game.Ledger.Settlement
public import Vegas.Game.Ledger.TerminalObservation
public import GameTheoryExtensions.Math.Probability.TotalVariation

@[expose] public section

/-! # Client laws and observable guarantees on the ledger

The common terminal observation retains the typed variables, record of disqualifications,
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
  (admission : AdmissionRules ledger.setup.program)

/-- The actual raw client's common terminal observation, including realized audit settlement. -/
def clientSettlementDistribution {turns : Nat}
    (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
    (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
    (utility : State L ledger.setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) : PMF (TerminalObservation ledger.setup) :=
  (ledger.run ledger.rawMenu
    (ledger.clientProfile admission ledger.rawMenu timing source)).bind fun final =>
      (ledger.settlement (ledger.resultPayoff utility) sample deposit final.state).map
        (TerminalObservation.read ledger.setup (ledger.result final.state))

/-- The source law uses the same fixed terminal-input and public-result reader. -/
def sourceSettlementDistribution
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
    (utility : State L ledger.setup.program.terminalCtx × Disqualifications Player → Player → ℝ) :
    PMF (TerminalObservation ledger.setup) :=
  (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map
    (fun config => TerminalObservation.read ledger.setup
      (some (config.state, config.disqualifications))
        (utility (config.state, config.disqualifications)))

/-- Every source profile's raw clients reproduce its joint law within the
product deferral error. Neither rationality nor a payoff-range premise is needed. -/
theorem clientSettlementDistribution_withinTV
    {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
    (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : State L ledger.setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) :
    PMF.WithinTV timing.deferralError
      (ledger.clientSettlementDistribution admission timing source sample utility deposit)
      (ledger.sourceSettlementDistribution admission source utility) := by
  have close := (ledger.clientProfile_settlement_withinTV admission sample authentic deposit
    timing ledger.rawMenu (ledger.rawMenu_admits admission timing) source utility).map
      (Function.uncurry (TerminalObservation.read ledger.setup))
  simpa only [clientSettlementDistribution, sourceSettlementDistribution, PMF.map_bind,
    PMF.map_comp, Function.comp_def, Function.uncurry_apply_pair] using close

end Vegas.LedgerSetup
