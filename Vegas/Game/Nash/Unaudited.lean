module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.FixedExit
public import Vegas.Game.Ledger.DisqualificationPayoff
public import Vegas.Game.Nash.Unrestricted

@[expose] public section

/-! # Zero-exit intended Nash equilibria on the unrestricted ledger -/

noncomputable section
namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (ledger : LedgerSetup Player L) {Parameter : Type}
  (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)

local notation "time" => EventTimeouts.mk ledger.duration
local notation "admission" => CommitmentInterface.values ledger.setup.program

/-- On an admissible profile, the menu's complete history projects to exactly the
same ledger terminal state as unrestricted execution. -/
theorem admissible_ledger_run [Finite Player]
    (menu : (application ledger.setup time ledger.leaks).ResponseMenu)
    (players : Profile ledger.unrestrictedGame.sig)
    (covered : ∀ who, menu.Admissible (initialDistribution ledger.setup)
      ledger.horizon ledger.builder who (players who)) :
    (menu.run (initialDistribution ledger.setup) ledger.horizon ledger.builder
      (fun who => menu.restrictPolicy (initialDistribution ledger.setup) ledger.horizon
        ledger.builder who (players who))).map (fun h => h.state) =
      ledger.unrestrictedGame.play players :=
  menu.run_restrict_eq_roundsFrom _ _ _ players covered

/-- When the fixed exit pays zero it agrees everywhere with disqualification applied to the readout:
on an unfinished run both utilities are zero, even for an already disqualified player. -/
theorem zeroExit_eq_readout (state : ledger.unrestrictedGame.sig.Outcome) (who : Player) :
    disqualificationBase ledger.setup time parameter utility (fun _ => 0) ledger.leaks state who =
      ledgerBaseUtility ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks (fun terminal => disqualificationUtility ledger.setup.program (fun _ => 0)
          utility (ledger.setup.parameterOutcome parameter terminal)) state who := by
  cases read : sourceReadout ledger.setup time ledger.leaks state with
  | some terminal =>
    exact disqualificationBase_eq_readout_of_readout ledger.setup time parameter utility
      (fun _ => 0)
      ledger.leaks state terminal read who
  | none =>
    cases state with
    | none => rfl
    | some control =>
      change (if _ then 0 else disqualificationReadoutUtility _ _ _ _ _ who) =
        (sourceReadout ledger.setup time ledger.leaks (some control)).elim 0 _
      rw [read]
      simp [disqualificationReadoutUtility]

variable [Finite Player]

/-- A nonnegative intended equilibrium payoff supports first-turn Nash under zero exit
against arbitrary ledger packet policies. -/
theorem intended_unaudited_nash
    (wellFormed : ledger.setup.WellFormed)
    (below : ∀ (final : ledger.setup.intendedProtocol.History) terminal,
      ledger.setup.protocolReadout final.state = some terminal →
        ∀ who, 0 ≤ utility (ledger.setup.parameterOutcome parameter terminal) who)
    (intended : Profile ledger.setup.intendedModel.behavioralSignature)
    (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash (ledger.setup.intendedModel.toBehavioralGameForm
      (instructionCount ledger.setup.program + 1))
      (fun final who => (ledger.setup.protocolReadout final.state).elim 0
        (fun state => utility (ledger.setup.parameterOutcome parameter state) who)) ε intended) :
    IsεNash ledger.unrestrictedGame
      (disqualificationBase ledger.setup time parameter utility (fun _ => 0) ledger.leaks) ε
      (ledger.unrestrictedClients admission turns
        (ledger.setup.intendedSourceProfile admission intended)) := by
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  have source := (ledger.setup.intended_isεNash_preserved admission
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values)
    wellFormed parameter utility (fun _ => 0) below intended _
    (ledger.setup.intendedSourceProfile_extends admission intended) ε equilibrium).1
  have payoff := funext fun state => funext fun who => ledger.zeroExit_eq_readout parameter
    utility state who
  rw [payoff]
  exact (ledger.isεNash_unaudited_unrestrictedClients_iff admission parameter
    (disqualificationUtility ledger.setup.program (fun _ => 0) utility) turns ε _).2 source

end Vegas.LedgerSetup
