module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.DisqualificationUtility
public import Vegas.Game.Ledger.DisqualificationPayoff
public import Vegas.Game.Nash.Unrestricted
public import Vegas.Game.Program.AbstractNash

@[expose] public section

/-! # Abstract Nash equilibria with disqualification utility zero on the unrestricted ledger -/

noncomputable section
namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (ledger : LedgerSetup Player L) {Parameter : Type}
  (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)

local notation "time" => EventDeadlines.mk ledger.duration
local notation "admission" => AdmissionRules.values ledger.setup.program

/-- A disqualification utility of zero agrees everywhere with disqualification applied to the
terminal configuration: on an unfinished run both utilities are zero, even for an already
disqualified player. -/
theorem zeroDisqualifiedPayoff_eq_terminalConfig (state : ledger.unrestrictedGame.sig.Outcome)
    (who : Player) : disqualificationBase ledger.setup time parameter utility (fun _ => 0)
      ledger.leaks state who = ledgerBaseUtility ledger.setup ledger.setup.programOrderDependencies
        ledger.duration ledger.leaks (fun terminal => disqualificationUtility ledger.setup.program
          (fun _ => 0) utility (ledger.setup.parameterOutcome parameter terminal)) state who := by
  cases read : sourceConfig? ledger.setup time ledger.leaks state with
  | some terminal =>
    exact disqualificationBase_eq_of_sourceConfig ledger.setup time parameter utility
      (fun _ => 0)
      ledger.leaks state terminal read who
  | none =>
    cases state with
    | none => rfl
    | some control =>
      change (if _ then 0 else disqualificationConfigUtility _ _ _ _ _ who) =
        (sourceConfig? ledger.setup time ledger.leaks (some control)).elim 0 _
      rw [read]
      simp [disqualificationConfigUtility]

variable [Finite Player]

/-- A nonnegative abstract equilibrium payoff supports first-turn Nash with disqualification utility
zero against arbitrary ledger packet policies. -/
theorem abstract_unaudited_nash
    (wellFormed : ledger.setup.WellFormed)
    (below : ∀ (final : ledger.setup.abstractProtocol.History) terminal,
      ledger.setup.terminalConfig? final.state = some terminal →
        ∀ who, 0 ≤ utility (ledger.setup.parameterOutcome parameter terminal) who)
    (abstract : Profile ledger.setup.abstractModel.behavioralSignature)
    (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash (ledger.setup.abstractModel.toBehavioralGameForm
      (instructionCount ledger.setup.program + 1))
      (fun final who => (ledger.setup.terminalConfig? final.state).elim 0
        (fun state => utility (ledger.setup.parameterOutcome parameter state) who)) ε abstract) :
    IsεNash ledger.unrestrictedGame
      (disqualificationBase ledger.setup time parameter utility (fun _ => 0) ledger.leaks) ε
      (ledger.unrestrictedClients admission turns
        (ledger.setup.abstractSourceProfile admission abstract)) := by
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  have source := (ledger.setup.abstract_isεNash_preserved admission
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values)
    wellFormed parameter utility (fun _ => 0) below abstract _
    (ledger.setup.abstractSourceProfile_extends admission abstract) ε equilibrium).1
  have payoff := funext fun state => funext fun who =>
      ledger.zeroDisqualifiedPayoff_eq_terminalConfig
    parameter utility state who
  rw [payoff]
  exact (ledger.isεNash_unaudited_unrestrictedClients_iff admission parameter
    (disqualificationUtility ledger.setup.program (fun _ => 0) utility) turns ε _).2 source

end Vegas.LedgerSetup
