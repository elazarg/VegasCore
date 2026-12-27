module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.FixedExit
public import Vegas.Game.Ledger.DisqualificationPayoff
public import Vegas.Game.Nash.Unrestricted

@[expose] public section

/-! # Zero-exit intended Nash equilibria on the unrestricted service -/

noncomputable section
namespace Vegas.AsyncServiceSpec

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (service : AsyncServiceSpec Player L) {Parameter : Type}
  (parameter : State L service.setup.context → Parameter)
  (utility : Parameter × PublicOutcome service.setup.program → Player → ℝ)

local notation "time" => EventTimeouts.mk service.duration
local notation "admission" => CommitmentInterface.values service.setup.program

/-- On an admissible profile, the menu's complete history projects to exactly the
same physical terminal state as unrestricted execution. -/
theorem admissible_physical_run [Finite Player]
    (menu : (application service.setup time service.leaks).ResponseMenu)
    (players : Profile service.physicalGame.sig)
    (covered : ∀ who, menu.Admissible (initialDistribution service.setup)
      service.horizon service.scheduler who (players who)) :
    (menu.run (initialDistribution service.setup) service.horizon service.scheduler
      (fun who => menu.restrictPolicy (initialDistribution service.setup) service.horizon
        service.scheduler who (players who))).map (fun h => h.state) =
      service.physicalGame.play players :=
  menu.run_restrict_eq_roundsFrom _ _ _ players covered

/-- When the fixed exit pays zero it agrees everywhere with disqualification applied to the readout:
on an unfinished run both utilities are zero, even for an already disqualified player. -/
theorem zeroExit_eq_readout (state : service.physicalGame.sig.Outcome) (who : Player) :
    disqualificationBase service.setup time parameter utility (fun _ => 0) service.leaks state who =
      serviceBaseUtility service.setup service.setup.informationDependencies service.duration
        service.leaks (fun terminal => disqualificationUtility service.setup.program (fun _ => 0)
          utility (service.setup.parameterOutcome parameter terminal)) state who := by
  cases read : sourceReadout service.setup time service.leaks state with
  | some terminal =>
    exact disqualificationBase_eq_readout_of_readout service.setup time parameter utility
      (fun _ => 0)
      service.leaks state terminal read who
  | none =>
    cases state with
    | none => rfl
    | some control =>
      change (if _ then 0 else disqualificationReadoutUtility _ _ _ _ _ who) =
        (sourceReadout service.setup time service.leaks (some control)).elim 0 _
      rw [read]
      simp [disqualificationReadoutUtility]

variable [Finite Player]

/-- A nonnegative intended equilibrium payoff supports first-turn Nash under zero exit
against arbitrary native packet policies. -/
theorem intended_unaudited_physicalNash
    (wellFormed : service.setup.WellFormed)
    (below : ∀ (final : service.setup.intendedProtocol.History) terminal,
      service.setup.protocolReadout final.state = some terminal →
        ∀ who, 0 ≤ utility (service.setup.parameterOutcome parameter terminal) who)
    (intended : Profile service.setup.intendedModel.behavioralSignature)
    (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash (service.setup.intendedModel.toBehavioralGameForm
      (instructionCount service.setup.program + 1))
      (fun final who => (service.setup.protocolReadout final.state).elim 0
        (fun state => utility (service.setup.parameterOutcome parameter state) who)) ε intended) :
    IsεNash service.physicalGame
      (disqualificationBase service.setup time parameter utility (fun _ => 0) service.leaks) ε
      (service.physicalClients admission turns
        (service.setup.intendedSourceProfile admission intended)) := by
  have : service.setup.FiniteInitialSupport := service.initialFinite
  have source := (service.setup.intended_isεNash_preserved admission
    (sourceService_finiteBindingTypes service.setup service.bounds service.values)
    wellFormed parameter utility (fun _ => 0) below intended _
    (service.setup.intendedSourceProfile_extends admission intended) ε equilibrium).1
  have payoff := funext fun state => funext fun who => service.zeroExit_eq_readout parameter
    utility state who
  rw [payoff]
  exact (service.isεNash_unaudited_physicalClients_iff admission parameter
    (disqualificationUtility service.setup.program (fun _ => 0) utility) turns ε _).2 source

end Vegas.AsyncServiceSpec
