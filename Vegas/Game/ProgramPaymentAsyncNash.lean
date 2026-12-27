module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.AsyncServiceRawNash
public import Vegas.Game.ProgramPayoffs

@[expose] public section

/-! # Program payments on the audited asynchronous service

Monetary settlement evaluates the setup's actual receipts on the typed terminal
readout, using its declared exit transfer after public default, and subtracts
collectible deposits. Valuation is separate analysis data. An absent readout
gives both components zero before any audit deduction.
-/

noncomputable section

namespace Vegas.AsyncServiceSpec

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

variable (service : AsyncServiceSpec Player L)

/-- Program-determined receipts on the runtime's typed source readout. -/
def paymentTransfers :=
  serviceBaseUtility service.setup service.setup.informationDependencies service.duration
    service.leaks
    (fun terminal => service.setup.transfers (service.setup.program.publicOutcome terminal))

/-- Private valuation uses the same readout, independently of the money reader. -/
def paymentValuation {Parameter : Type}
    (parameter : State L service.setup.context → Parameter)
    (valuation : Parameter × PublicOutcome service.setup.program → Player → ℝ) :=
  serviceBaseUtility service.setup service.setup.informationDependencies service.duration
    service.leaks
    (fun terminal => valuation (service.setup.parameterOutcome parameter terminal))

/-- Actual randomized receipts after the evidence-based deposit audit. -/
def paymentSettlement
    (sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
      PMF (List (SettledEvidence service.setup service.setup.informationDependencies))) (deposit :
        Player → ℝ) :=
  TerminalAudit.settlement service.paymentTransfers
    ((serviceAuditObservation (serviceTimeouts service.setup service.setup.informationDependencies
      service.duration))
      service.leaks)
    (serviceSourceAudit service.setup service.setup.informationDependencies service.duration
      service.leaks sample) deposit

/-- Expected valuation plus actual monetary settlement, conditional on a runtime state. -/
def paymentExpectedUtility {Parameter : Type}
    (parameter : State L service.setup.context → Parameter)
    (valuation : Parameter × PublicOutcome service.setup.program → Player → ℝ)
    (sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
      PMF (List (SettledEvidence service.setup service.setup.informationDependencies))) (deposit :
        Player → ℝ)
    (state : (serviceApplication service.setup service.setup.informationDependencies
      service.duration
      service.leaks).ProtocolState) (who : Player) : ℝ :=
  expect (service.paymentSettlement sample deposit state)
    (fun receipts => service.paymentValuation parameter valuation state who + receipts who)

/-- Audit utility is obtained by integrating the monetary settlement. The identity
holds on every runtime state, including unfinished states and deviations. -/
theorem paymentExpectedUtility_eq {Parameter : Type}
    (parameter : State L service.setup.context → Parameter)
    (valuation : Parameter × PublicOutcome service.setup.program → Player → ℝ)
    (sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
      PMF (List (SettledEvidence service.setup service.setup.informationDependencies))) (deposit :
        Player → ℝ) :
    service.paymentExpectedUtility parameter valuation sample deposit =
      TerminalAudit.utility
        (serviceBaseUtility service.setup service.setup.informationDependencies service.duration
          service.leaks
          (fun terminal => service.setup.parameterPaymentUtility valuation
            (service.setup.parameterOutcome parameter terminal)))
        ((serviceAuditObservation (serviceTimeouts service.setup
          service.setup.informationDependencies service.duration))
          service.leaks)
        (serviceSourceAudit service.setup service.setup.informationDependencies service.duration
          service.leaks sample)
        deposit := by
  have combined :
      (fun state who => service.paymentValuation parameter valuation state who +
        service.paymentTransfers state who) =
      serviceBaseUtility service.setup service.setup.informationDependencies service.duration
        service.leaks
        (fun terminal => service.setup.parameterPaymentUtility valuation
          (service.setup.parameterOutcome parameter terminal)) := by
    funext state who
    simp only [paymentValuation, paymentTransfers, serviceBaseUtility]
    cases serviceSourceReadout service.setup service.setup.informationDependencies service.duration
      service.leaks state
      <;> simp only [Option.elim_none, Option.elim_some, zero_add,
        Setup.parameterPaymentUtility_parameterOutcome]
  funext state who
  exact (TerminalAudit.settlement_expect_monetaryUtility
    (service.paymentValuation parameter valuation) service.paymentTransfers
    ((serviceAuditObservation (serviceTimeouts service.setup service.setup.informationDependencies
      service.duration))
      service.leaks)
    (serviceSourceAudit service.setup service.setup.informationDependencies service.duration
      service.leaks sample)
    deposit state who).trans (by rw [combined])

variable [Fintype Player]

/-- For every timely contract builder, first-opportunity clients preserve and
reflect the same Nash error for valuation plus the actual monetary settlement.
Bounds include the existing unfinished outcome and both possible audit charges. -/
theorem payment_firstTurnClientProfile_isεNash_iff {Parameter : Type}
    (admission : CommitmentInterface service.setup.program)
    (parameter : State L service.setup.context → Parameter)
    (valuation : Parameter × PublicOutcome service.setup.program → Player → ℝ)
    (sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
      PMF (List (SettledEvidence service.setup service.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
    (turns : Nat)
    (ε : ℝ) (source : Profile (service.sourceModel admission).behavioralSignature) :
    IsεNash (service.gameForm service.rawMenu)
      (fun history who => service.paymentExpectedUtility parameter valuation sample deposit
        history.state who) ε
      (service.clientProfile admission service.rawMenu
        (firstTurnTiming service.setup turns service.setup.informationDependencies) source) ↔
    IsεNash ((service.sourceModel admission).toBehavioralGameForm
        (instructionCount service.setup.program + 1))
      (fun final who => (service.setup.protocolReadout final.state).elim 0
        (fun terminal => service.setup.parameterPaymentUtility valuation
          (service.setup.parameterOutcome parameter terminal) who)) ε source := by
  rw [service.paymentExpectedUtility_eq]
  exact service.isεNash_firstTurnClientProfile_iff admission parameter
    (service.setup.parameterPaymentUtility valuation) sample authentic deposit
    nonnegative turns ε source

/-- For every admitted source profile, the runtime preserves the joint typed
terminal cells, public default history and monetary receipt vector. This cash law
precedes valuation
and does not assume equilibrium or independent audit verdicts. -/
theorem payment_firstTurnClientProfile_settlement_distribution_eq
    (admission : CommitmentInterface service.setup.program)
    (sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
      PMF (List (SettledEvidence service.setup service.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (turns : Nat)
    (source : Profile (service.sourceModel admission).behavioralSignature) :
    ((service.run service.rawMenu
      (service.clientProfile admission service.rawMenu
        (firstTurnTiming service.setup turns service.setup.informationDependencies) source)).bind
          fun final =>
        (service.paymentSettlement sample deposit final.state).map fun receipts =>
          ((serviceSourceReadout service.setup service.setup.informationDependencies
            service.duration service.leaks
            final.state).map (fun config => (config.state, config.defaults)), receipts)) =
      (service.setup.run (service.setup.decodeBehavioralProfile admission source)).map
        (fun terminal => (some (terminal.state, terminal.defaults), fun who =>
          service.setup.transfers (service.setup.program.publicOutcome terminal) who)) := by
  exact service.firstTurnClientProfile_settlement_distribution admission
    (fun _ => ()) (fun outcome => service.setup.transfers outcome.2)
    sample authentic deposit turns source

end Vegas.AsyncServiceSpec
