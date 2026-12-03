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

variable [Fintype Player]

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
