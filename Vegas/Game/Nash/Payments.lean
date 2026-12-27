module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.Menu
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

/-- Actual randomized receipts after the evidence-based deposit audit. -/
abbrev paymentSettlement :=
  ledger.settlement ledger.paymentTransfers

section Valuation

variable {Parameter : Type} (parameter : State L ledger.setup.context → Parameter)
  (valuation : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
  (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
  (deposit : Player → ℝ)

/-- Expected valuation plus actual monetary settlement, conditional on a ledger state. The
valuation is private and reads the same result, independently of the money. -/
def paymentExpectedUtility (state : ledger.app.ProtocolState) (who : Player) : ℝ :=
  expect (ledger.paymentSettlement sample deposit state)
    (fun receipts => ledger.basePayoff parameter valuation state who + receipts who)

/-- Audit utility is obtained by integrating the monetary settlement. The identity
holds on every ledger state, including unfinished states and deviations. -/
theorem paymentExpectedUtility_eq :
    ledger.paymentExpectedUtility parameter valuation sample deposit =
      ledger.settledPayoff (ledger.basePayoff parameter
        (ledger.setup.parameterPaymentUtility valuation)) sample deposit := by
  have combined :
      (fun state who => ledger.basePayoff parameter valuation state who +
        ledger.paymentTransfers state who) =
      ledger.basePayoff parameter (ledger.setup.parameterPaymentUtility valuation) := by
    funext state who
    simp only [basePayoff, paymentTransfers, ledgerBaseUtility]
    cases ledgerReadout ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks state
      <;> simp only [Option.elim_none, Option.elim_some, zero_add,
        Setup.parameterPaymentUtility_parameterOutcome]
  funext state who
  exact (TerminalAudit.settlement_expect_monetaryUtility
    (ledger.basePayoff parameter valuation) ledger.paymentTransfers _ _
    deposit state who).trans (by rw [combined])

end Valuation

variable [Fintype Player] (admission : CommitmentInterface ledger.setup.program)

/-- For every timely builder, first-opportunity clients preserve and
reflect the same Nash error for valuation plus the actual monetary settlement. -/
theorem payment_firstTurnClientProfile_isεNash_iff {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (valuation : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who) (turns : Nat)
    (ε : ℝ) (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    IsεNash (ledger.gameForm ledger.rawMenu)
      (fun history => ledger.paymentExpectedUtility parameter valuation sample deposit
        history.state) ε
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source) ↔
    ledger.SourceNash admission parameter (ledger.setup.parameterPaymentUtility valuation) ε
      source := by
  rw [ledger.paymentExpectedUtility_eq]
  exact ledger.isεNash_firstTurnClientProfile_iff ledger.rawMenu admission parameter
    (ledger.setup.parameterPaymentUtility valuation) sample authentic deposit nonnegative turns
    (ledger.rawMenu_admits admission _) ε source

/-- For every admitted source profile, the ledger preserves the joint typed
terminal cells, record of disqualifications and monetary receipt vector. This cash law
precedes valuation and does not assume equilibrium or independent audit verdicts. -/
theorem payment_firstTurnClientProfile_settlement_distribution_eq
    (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (turns : Nat)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    ((ledger.run ledger.rawMenu
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source)).bind fun final =>
        (ledger.paymentSettlement sample deposit final.state).map fun receipts =>
          (ledger.result final.state, receipts)) =
      (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map
        (fun terminal => (some (terminal.state, terminal.disqualifications), fun who =>
          ledger.setup.transfers (ledger.setup.program.publicOutcome terminal) who)) := by
  have close := ledger.clientProfile_settlement_withinTV admission sample authentic deposit
    (firstTurnTiming (turns := turns)) ledger.rawMenu (ledger.rawMenu_admits admission _) source
    fun result => ledger.setup.transfers ⟨sourcePublicEnv result.1, result.2⟩
  rw [firstTurnTiming_deferralError] at close
  exact close.eq_of_zero

end Vegas.LedgerSetup
