module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.Raw
public import Vegas.Game.Program.Payments

@[expose] public section

/-! # Program payments on the audited ledger

Monetary settlement evaluates the setup's actual receipts on the typed terminal
readout, using its declared exit transfer after disqualification, and subtracts
collectible deposits. Valuation is separate analysis data. An absent readout
gives both components zero before any audit deduction.
-/

noncomputable section

namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

variable (ledger : LedgerSetup Player L)

/-- Program-determined receipts on the ledger's typed source readout. -/
def paymentTransfers :=
  ledgerBaseUtility ledger.setup ledger.setup.informationDependencies ledger.duration
    ledger.leaks
    (fun terminal => ledger.setup.transfers (ledger.setup.program.publicOutcome terminal))

/-- Private valuation uses the same readout, independently of the money reader. -/
def paymentValuation {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (valuation : Parameter × PublicOutcome ledger.setup.program → Player → ℝ) :=
  ledgerBaseUtility ledger.setup ledger.setup.informationDependencies ledger.duration
    ledger.leaks
    (fun terminal => valuation (ledger.setup.parameterOutcome parameter terminal))

/-- Actual randomized receipts after the evidence-based deposit audit. -/
def paymentSettlement
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies))) (deposit :
        Player → ℝ) :=
  TerminalAudit.settlement ledger.paymentTransfers
    ((auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
      ledger.duration))
      ledger.leaks)
    (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks sample) deposit

/-- Expected valuation plus actual monetary settlement, conditional on a ledger state. -/
def paymentExpectedUtility {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (valuation : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies))) (deposit :
        Player → ℝ)
    (state : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).ProtocolState) (who : Player) : ℝ :=
  expect (ledger.paymentSettlement sample deposit state)
    (fun receipts => ledger.paymentValuation parameter valuation state who + receipts who)

/-- Audit utility is obtained by integrating the monetary settlement. The identity
holds on every ledger state, including unfinished states and deviations. -/
theorem paymentExpectedUtility_eq {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (valuation : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies))) (deposit :
        Player → ℝ) :
    ledger.paymentExpectedUtility parameter valuation sample deposit =
      TerminalAudit.utility
        (ledgerBaseUtility ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks
          (fun terminal => ledger.setup.parameterPaymentUtility valuation
            (ledger.setup.parameterOutcome parameter terminal)))
        ((auditObservation (ledgerTimeouts ledger.setup
          ledger.setup.informationDependencies ledger.duration))
          ledger.leaks)
        (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks sample)
        deposit := by
  have combined :
      (fun state who => ledger.paymentValuation parameter valuation state who +
        ledger.paymentTransfers state who) =
      ledgerBaseUtility ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks
        (fun terminal => ledger.setup.parameterPaymentUtility valuation
          (ledger.setup.parameterOutcome parameter terminal)) := by
    funext state who
    simp only [paymentValuation, paymentTransfers, ledgerBaseUtility]
    cases ledgerReadout ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks state
      <;> simp only [Option.elim_none, Option.elim_some, zero_add,
        Setup.parameterPaymentUtility_parameterOutcome]
  funext state who
  exact (TerminalAudit.settlement_expect_monetaryUtility
    (ledger.paymentValuation parameter valuation) ledger.paymentTransfers
    ((auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
      ledger.duration))
      ledger.leaks)
    (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks sample)
    deposit state who).trans (by rw [combined])

variable [Fintype Player]

/-- For every timely builder, first-opportunity clients preserve and
reflect the same Nash error for valuation plus the actual monetary settlement.
Bounds include the existing unfinished outcome and both possible audit charges. -/
theorem payment_firstTurnClientProfile_isεNash_iff {Parameter : Type}
    (admission : CommitmentInterface ledger.setup.program)
    (parameter : State L ledger.setup.context → Parameter)
    (valuation : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
    (turns : Nat)
    (ε : ℝ) (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    IsεNash (ledger.gameForm ledger.rawMenu)
      (fun history who => ledger.paymentExpectedUtility parameter valuation sample deposit
        history.state who) ε
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source) ↔
    IsεNash ((ledger.sourceModel admission).toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
      (fun final who => (ledger.setup.protocolReadout final.state).elim 0
        (fun terminal => ledger.setup.parameterPaymentUtility valuation
          (ledger.setup.parameterOutcome parameter terminal) who)) ε source := by
  rw [ledger.paymentExpectedUtility_eq]
  exact ledger.isεNash_firstTurnClientProfile_iff admission parameter
    (ledger.setup.parameterPaymentUtility valuation) sample authentic deposit
    nonnegative turns ε source

/-- For every admitted source profile, the ledger preserves the joint typed
terminal cells, record of disqualifications and monetary receipt vector. This cash law
precedes valuation
and does not assume equilibrium or independent audit verdicts. -/
theorem payment_firstTurnClientProfile_settlement_distribution_eq
    (admission : CommitmentInterface ledger.setup.program)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (turns : Nat)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    ((ledger.run ledger.rawMenu
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source)).bind
          fun final =>
        (ledger.paymentSettlement sample deposit final.state).map fun receipts =>
          ((ledgerReadout ledger.setup ledger.setup.informationDependencies
            ledger.duration ledger.leaks
            final.state).map (fun config => (config.state, config.disqualifications)), receipts)) =
      (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map
        (fun terminal => (some (terminal.state, terminal.disqualifications), fun who =>
          ledger.setup.transfers (ledger.setup.program.publicOutcome terminal) who)) := by
  exact ledger.firstTurnClientProfile_settlement_distribution admission
    (fun _ => ()) (fun outcome => ledger.setup.transfers outcome.2)
    sample authentic deposit turns source

end Vegas.LedgerSetup
