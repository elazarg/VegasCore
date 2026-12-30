module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Decisions.UnilateralMixture
public import Vegas.Game.Program.ProtocolNash
public import Vegas.Source.Choice.BindingNormalization
public import Vegas.Source.Choice.ValueBindingAdmission
public import Vegas.Game.Nash.DeviationFinalState
public import Vegas.Game.Ledger.ChoiceSupport
public import Vegas.Game.Ledger.Setup
public import Vegas.Game.Ledger.FirstTurnCompletion

@[expose] public section

/-! # Public outcome of ledger deviations under value admission -/

noncomputable section

namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [Finite Player] [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- First-turn clients keep the law of the initial parameter and the public outcome. -/
theorem clients_parameterOutcome_distribution
    (ledger : LedgerSetup Player L) (admission : AdmissionRules ledger.setup.program)
    {Parameter : Type} (parameter : State L ledger.setup.context → Parameter) (turns : Nat)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    ((ledger.unrestrictedGame.play (ledger.unrestrictedClients admission turns source)).map
      fun state => (sourceConfig? ledger.setup ⟨ledger.duration⟩ ledger.leaks state).map
        (ledger.setup.parameterOutcome parameter)) =
      ((ledger.disqualificationModel admission).runBehavioral source
        (instructionCount ledger.setup.program + 1)).map
          fun h => (ledger.setup.terminalConfig? h.state).map
            (ledger.setup.parameterOutcome parameter) := by
  let project := fun pair : State L ledger.setup.program.terminalCtx × Disqualifications Player =>
    ((parameter (initialState ledger.setup.program pair.1),
      ⟨sourcePublicEnv pair.1, pair.2⟩) : Parameter × PublicOutcome ledger.setup.program)
  have honest := compiledClient_source_observation_distribution_eq (turns := turns)
    ⟨ledger.duration⟩ ledger.leaks ledger.builder ledger.delay ledger.bound
    (ledger.setup.decodeBehavioralProfile admission source) ledger.timely ledger.meets
    project
  have projected := congrArg (PMF.map (Option.map (ledger.setup.parameterOutcome parameter)))
    ((ledger.setup.protocol_terminalConfig_distribution_eq admission).1 source)
  simp only [PMF.map_comp, Function.comp_def, Option.map_some] at projected
  simp only [unrestrictedGame, PMF.map_comp, Function.comp_def]
  exact honest.trans projected.symm

/-- After projection to the initial parameter and the public outcome, every unilateral
ledger deviation against first-turn clients has the exact distribution of one behavioral
deviation under the given admission rule, including the value-only rule. -/
theorem deviation_parameterOutcome_distribution
    (ledger : LedgerSetup Player L) (admission : AdmissionRules ledger.setup.program)
    {Parameter : Type} (parameter : State L ledger.setup.context → Parameter) (turns : Nat)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player)
    (deviation : ledger.unrestrictedGame.sig.Strategy who) :
    ∃ replacement : (ledger.disqualificationModel admission).BehavioralPolicy who,
      ((ledger.unrestrictedGame.play (Profile.update
        (ledger.unrestrictedClients admission turns source)
        who deviation)).map fun state =>
          (sourceConfig? ledger.setup ⟨ledger.duration⟩ ledger.leaks state).map
            (ledger.setup.parameterOutcome parameter)) =
      (((ledger.disqualificationModel admission).runBehavioral (Profile.update source who
        replacement) (instructionCount ledger.setup.program + 1)).map fun h =>
          (ledger.setup.terminalConfig? h.state).map
            (ledger.setup.parameterOutcome parameter)) := by
  let := Fintype.ofFinite Player
  let setup := ledger.setup
  let model := ledger.disqualificationModel admission
  let fuel := instructionCount setup.program + 1
  let decoded := setup.decodeBehavioralProfile admission source
  let observe := setup.parameterOutcome parameter
  let project := fun pair : State L setup.program.terminalCtx × Disqualifications Player =>
    ((parameter (initialState setup.program pair.1), ⟨sourcePublicEnv pair.1, pair.2⟩) :
      Parameter × PublicOutcome setup.program)
  obtain ⟨original, matched⟩ := asyncClientDeviation_finalState_distribution setup ledger.leaks
    ledger.timely ledger.meets turns decoded who deviation
  have onLedger := congrArg (PMF.map (Option.map project)) matched
  simp only [PMF.map_comp, Function.comp_def, Option.map_some, Option.map_map] at onLedger
  have finite := finiteBindingTypes_of_initialValues setup ledger.bounds ledger.values
  let : Finite (setup.disqualificationProtocol admission).History :=
    setup.finite_history finite admission
  obtain ⟨mix, _, lottery⟩ := exists_pureMixture_run setup decoded original
    (fun i => BehavioralPolicy.hasFiniteSupport_of_finiteBindingTypes _ finite _)
    (BehavioralPolicy.hasFiniteSupport_of_finiteBindingTypes _ finite _)
  let normalized := fun plan : PurePolicy who setup.program =>
    (plan.bindValues setup.program).toBehavioral setup.program
  have allowed (plan) : (normalized plan).Admitted setup.program admission :=
    BehavioralPolicy.admitted_of_valueBinding _ _ (valueBinding_bindValues _ plan) admission
  let choice := fun plan =>
    (setup.behavioralPolicyEquiv admission who) ⟨normalized plan, allowed plan⟩
  obtain ⟨replacement, realized⟩ := model.exists_behavioral_update_eq_mixture
    (setup.protocol_perfectRecall admission) source who fuel mix choice
  refine ⟨replacement, ?_⟩
  have one (plan : PurePolicy who setup.program) :
      ((model.runBehavioral (Profile.update source who (choice plan)) fuel).map fun h =>
        (setup.terminalConfig? h.state).map observe) =
      (setup.run (Function.update decoded who (plan.toBehavioral setup.program))).map
        (fun final => some (observe final)) := by
    have runs := (setup.protocol_terminalConfig_distribution_eq admission).1
      (Profile.update source who (choice plan))
    rw [setup.decodeBehavioralProfile_update admission source who (normalized plan) (allowed plan)]
      at runs
    have projected := congrArg (PMF.map (Option.map observe)) runs
    simp only [PMF.map_comp, Function.comp_def, Option.map_some] at projected
    have publicLaw : (setup.run (Function.update decoded who (normalized plan))).map observe =
        (setup.run (Function.update decoded who (plan.toBehavioral setup.program))).map
          observe := by
      unfold observe
      rw [setup.run_map_parameterOutcome, setup.run_map_parameterOutcome]
      unfold Setup.parameterRun
      apply bind_congr_on_support _
      intro initial _
      have equal := bindValues_run_publicOutcome_eq setup.program decoded plan initial
      simpa only [PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun outcome => (parameter initial, outcome)) equal
    have wrapped := congrArg (PMF.map some) publicLaw
    simp only [PMF.map_comp, Function.comp_def] at wrapped
    exact projected.trans wrapped
  change _ = (model.runBehavioral (Profile.update source who replacement) fuel).map _
  rw [realized, PMF.map_bind]
  calc
    _ = (setup.run (Function.update decoded who original)).map (fun t => some (observe t)) := by
      simp only [unrestrictedGame, PMF.map_comp, Function.comp_def]
      exact onLedger
    _ = _ := by
      rw [lottery, PMF.map_bind]
      exact congrArg mix.bind (funext fun plan => (one plan).symm)

/-- The ledger and admitted unilateral deviation sets realize the same joint laws of the initial
parameter, public variables and disqualifications against the other players' first-turn clients. -/
theorem deviation_parameterOutcome_range_eq
    (ledger : LedgerSetup Player L) (admission : AdmissionRules ledger.setup.program)
    {Parameter : Type} (parameter : State L ledger.setup.context → Parameter) (turns : Nat)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player) :
    let clients := ledger.unrestrictedClients admission turns
    let observe := ledger.setup.parameterOutcome parameter
    Set.range (fun deviation => (ledger.unrestrictedGame.play
        (Profile.update (clients source) who deviation)).map fun state =>
        (sourceConfig? ledger.setup ⟨ledger.duration⟩ ledger.leaks state).map observe) =
      Set.range (fun replacement => ((ledger.disqualificationModel admission).runBehavioral
        (Profile.update source who replacement) (instructionCount ledger.setup.program + 1)).map
          fun h => (ledger.setup.terminalConfig? h.state).map observe) := by
  intro clients observe
  apply Set.Subset.antisymm
  · rintro _ ⟨deviation, rfl⟩
    obtain ⟨replacement, matched⟩ := ledger.deviation_parameterOutcome_distribution
      admission parameter turns source who deviation
    exact ⟨replacement, matched.symm⟩
  · rintro _ ⟨replacement, rfl⟩
    refine ⟨clients (Profile.update source who replacement) who, ?_⟩
    dsimp only
    rw [show Profile.update (clients source) who (clients (Profile.update source who
        replacement) who) = _ from ledger.clients_update admission _ source who replacement]
    exact ledger.clients_parameterOutcome_distribution admission parameter turns _

end Vegas.LedgerSetup
