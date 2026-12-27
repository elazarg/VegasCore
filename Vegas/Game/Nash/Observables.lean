module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.Raw
public import Vegas.Game.Ledger.TurnSettlement
public import Vegas.Game.Ledger.TerminalObservation
public import GameTheoryExtensions.Math.Probability.TotalVariation

@[expose] public section

/-! # Client laws and observable guarantees under asynchronous service

The common terminal observation retains the typed cells, record of disqualifications,
original inputs, public result and entire realized settlement vector. Its joint law is
within the product deferral error of the source law for every source profile.
Equilibrium assumptions are unnecessary. Event probabilities and bounded
observable expectations inherit lower bounds with the same law error.
-/

noncomputable section

namespace Vegas.AsyncServiceSpec

open Vegas.SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement Interaction Vegas.EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (service : AsyncServiceSpec Player L)
  (admission : CommitmentInterface service.setup.program)

/-- The actual raw client's common terminal observation, including realized audit settlement. -/
def clientSettlementDistribution {turns : Nat}
    (timing : TurnTiming service.setup.informationGraph turns)
    (source : Profile (service.sourceModel admission).behavioralSignature)
    (sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
      PMF (List (SettledEvidence service.setup service.setup.informationDependencies)))
    (utility : State L service.setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) :
    PMF (TerminalObservation service.setup) :=
  let settle := TerminalAudit.settlement
    (serviceBaseUtility service.setup service.setup.informationDependencies service.duration
      service.leaks
      (fun config => utility (config.state, config.disqualifications)))
    ((serviceAuditObservation (serviceTimeouts service.setup service.setup.informationDependencies
      service.duration))
      service.leaks)
    (serviceSourceAudit service.setup service.setup.informationDependencies service.duration
      service.leaks sample) deposit
  (service.run service.rawMenu
      (service.clientProfile admission service.rawMenu timing source)).bind fun final =>
        (settle final.state).map fun payoffs =>
          TerminalObservation.read service.setup
            ((serviceSourceReadout service.setup service.setup.informationDependencies
              service.duration service.leaks
              final.state).map (fun config => (config.state, config.disqualifications))) payoffs

/-- The source law uses the same fixed terminal-input and public-result reader. -/
def sourceSettlementDistribution
    (source : Profile (service.sourceModel admission).behavioralSignature)
    (utility : State L service.setup.program.terminalCtx × Disqualifications Player → Player → ℝ) :
    PMF (TerminalObservation service.setup) :=
  (service.setup.run (service.setup.decodeBehavioralProfile admission source)).map
    (fun config => TerminalObservation.read service.setup
      (some (config.state, config.disqualifications))
        (utility (config.state, config.disqualifications)))

/-- Every source profile's raw clients reproduce its joint law within the
product deferral error. Neither rationality nor a payoff-range premise is needed. -/
theorem clientSettlementDistribution_withinTV
    {turns : Nat} (timing : TurnTiming service.setup.informationGraph turns)
    (source : Profile (service.sourceModel admission).behavioralSignature)
    (sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
      PMF (List (SettledEvidence service.setup service.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : State L service.setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) :
    PMF.WithinTV timing.deferralError
      (service.clientSettlementDistribution admission timing source sample utility deposit)
      (service.sourceSettlementDistribution admission source utility) := by
  have close := sourceServiceClients_clientPolicy_settlement_distributionError
    (fun event => (service.setup.dataflowGraph.sequentialize_solitary event).ownerSolitary)
    service.contract
    timing
    (service.setup.decodeBehavioralProfile admission source)
    (firstTurn_readout_distribution service.setup service.leaks service.contract service.timely
      turns _ (fun _ => BehavioralPolicy.normalizeDisclosures_authentic _ _)) service.rawMenu
    (service.rawMenu_admits admission timing source) sample authentic utility deposit
  convert close.map (Function.uncurry (TerminalObservation.read service.setup)) using 1 <;>
    simp only [clientSettlementDistribution, sourceSettlementDistribution, PMF.map_bind,
      PMF.map_comp,
      Function.comp_def, Function.uncurry]
  rfl

end Vegas.AsyncServiceSpec
