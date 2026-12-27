module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Correctness.Canonical
public import Vegas.Source.Language.InitialState
public import GameTheoryExtensions.Analysis.QuasilinearSettlement

@[expose] public section

/-! # Strategic utility from executable source payouts

A program evaluates its terminal payout instructions on the public outcome.
A setup replaces a disqualified player's payouts by its disqualification
transfer. Private valuation is separate from both payout rules.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {Γ : SourceCtx Player L} {O : Finset VarId}

/-- Evaluate the program's payout instructions on their exact public context. -/
def publicPayouts (program : SourceProgram Player L Γ O) (outcome : PublicOutcome program) :
    List (Player × Int) :=
  program.payoutExpressions.map fun entry => (entry.1, L.toInt (L.eval entry.2 outcome.values))

@[simp] theorem publicPayouts_publicOutcome (program : SourceProgram Player L Γ O)
    (state : Config Player L program.terminalCtx) :
    program.publicPayouts (program.publicOutcome state) = program.evaluatePayouts state.state := rfl

/-- Sum the terminal payout instructions before the setup's disqualification transfers. -/
def publicTransfers (program : SourceProgram Player L Γ O) (outcome : PublicOutcome program)
    (who : Player) : ℝ :=
  transferAmount (program.publicPayouts outcome) who

/-- Valuation plus the payout sum, before the setup's disqualification transfers. -/
def payoutSumUtility (program : SourceProgram Player L Γ O)
    (valuation : PublicOutcome program → Player → ℝ) (outcome : PublicOutcome program)
    (who : Player) : ℝ :=
  monetaryUtility valuation (outcome, program.publicTransfers outcome) who

@[simp] theorem payoutSumUtility_eq (program : SourceProgram Player L Γ O)
    (valuation : PublicOutcome program → Player → ℝ) (outcome : PublicOutcome program)
    (who : Player) :
    program.payoutSumUtility valuation outcome who =
      valuation outcome who + program.publicTransfers outcome who := rfl

/-- What a player receives: its payouts, or its disqualification transfer. -/
def Setup.transfers (setup : Setup (Player := Player) (L := L))
    (outcome : PublicOutcome setup.program) (who : Player) : ℝ :=
  if who ∈ outcome.disqualifications.disqualified then (setup.disqualificationTransfers who : ℝ)
  else setup.program.publicTransfers outcome who

/-- Valuation plus the setup's executable receipts, which take disqualification into account. -/
def Setup.parameterPayoutUtility {Parameter : Type}
    (setup : Setup (Player := Player) (L := L))
    (valuation : Parameter × PublicOutcome setup.program → Player → ℝ)
    (outcome : Parameter × PublicOutcome setup.program) (who : Player) : ℝ :=
  valuation outcome who + setup.transfers outcome.2 who

@[simp] theorem Setup.parameterPayoutUtility_eq {Parameter : Type}
    (setup : Setup (Player := Player) (L := L))
    (valuation : Parameter × PublicOutcome setup.program → Player → ℝ)
    (outcome : Parameter × PublicOutcome setup.program) (who : Player) :
    setup.parameterPayoutUtility valuation outcome who =
      valuation outcome who + setup.transfers outcome.2 who := rfl

/-- Both valuation and receipts use the same full source observation. -/
@[simp] theorem Setup.parameterPayoutUtility_parameterOutcome {Parameter : Type}
    (setup : Setup (Player := Player) (L := L))
    (parameter : State L setup.context → Parameter)
    (valuation : Parameter × PublicOutcome setup.program → Player → ℝ)
    (terminal : Config Player L setup.program.terminalCtx) (who : Player) :
    setup.parameterPayoutUtility valuation (setup.parameterOutcome parameter terminal) who =
      valuation (setup.parameterOutcome parameter terminal) who +
        setup.transfers (setup.program.publicOutcome terminal) who := rfl

/-- Canonical compilation preserves each player's aggregated payout
sum, before the setup's disqualification transfers. -/
theorem canonical_transfer_distribution (program : SourceProgram Player L Γ O)
    (profile : BehavioralProfile program) (state : State L Γ) :
    ((toProgramOrderGraph program).terminalOutcomes (toProgramOrderGraph program).canonicalScheduler
        (compileEventProfile program profile) (encodeInputs state)).map
        (fun terminal who => (transferAmount (terminalPayouts program terminal) who : ℝ)) =
      (program.run profile state).map
        (fun terminal => program.publicTransfers (program.publicOutcome terminal)) := by
  have law := congrArg
    (fun distribution : PMF (List (Player × Int)) => distribution.map
      (fun entries who => (transferAmount entries who : ℝ)))
    (Vegas.canonical_payout_distribution program profile state)
  calc
    _ = (program.run profile state).map
        (fun terminal who =>
          (transferAmount (program.evaluatePayouts terminal.state) who : ℝ)) := by
      simpa only [PMF.map_comp, Function.comp_def] using law
    _ = _ := by
      congr 1

end Vegas.SourceProgram
