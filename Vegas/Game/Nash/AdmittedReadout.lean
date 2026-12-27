module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.UnilateralMixture
public import Vegas.Game.Program.ProtocolNash
public import Vegas.Game.Nash.Unrestricted

@[expose] public section

/-! # Public readout of physical deviations under value admission -/

noncomputable section

namespace Vegas.AsyncServiceSpec

open SourceProgram GameTheory GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [Finite Player] [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- After projection to the initial parameter and the public outcome, every unilateral
physical deviation against first-turn clients has the exact distribution of one behavioral
deviation under the given admission rule, including the value-only rule. -/
theorem physical_deviation_parameterOutcome_distribution
    (service : AsyncServiceSpec Player L) (admission : CommitmentInterface service.setup.program)
    {Parameter : Type} (parameter : State L service.setup.context → Parameter) (turns : Nat)
    (source : Profile (service.sourceModel admission).behavioralSignature) (who : Player)
    (deviation : service.physicalGame.sig.Strategy who) :
    ∃ replacement : (service.sourceModel admission).BehavioralPolicy who,
      ((service.physicalGame.play (Profile.update (service.physicalClients admission turns source)
        who deviation)).map fun state =>
          (sourceReadout service.setup ⟨service.duration⟩ service.leaks state).map
            (service.setup.parameterOutcome parameter)) =
      (((service.sourceModel admission).runBehavioral (Profile.update source who replacement)
        (instructionCount service.setup.program + 1)).map fun h =>
          (service.setup.protocolReadout h.state).map
            (service.setup.parameterOutcome parameter)) := by
  let := Fintype.ofFinite Player
  let setup := service.setup
  let model := service.sourceModel admission
  let fuel := instructionCount setup.program + 1
  let decoded := setup.decodeBehavioralProfile admission source
  let observe := setup.parameterOutcome parameter
  let project := fun pair : State L setup.program.terminalCtx × Disqualifications Player =>
    ((parameter (initialState setup.program pair.1), ⟨sourcePublicEnv pair.1, pair.2⟩) :
      Parameter × PublicOutcome setup.program)
  obtain ⟨original, matched⟩ := asyncClientDeviation_readout_distribution setup service.leaks
    service.contract service.timely turns decoded who deviation
  have physical := congrArg (PMF.map (Option.map project)) matched
  simp only [PMF.map_comp, Function.comp_def, Option.map_some, Option.map_map] at physical
  have finite := sourceService_finiteBindingTypes setup service.bounds service.values
  let : Finite (setup.executionProtocol admission).History := setup.finite_history finite admission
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
        (setup.protocolReadout h.state).map observe) =
      (setup.run (Function.update decoded who (plan.toBehavioral setup.program))).map
        (fun final => some (observe final)) := by
    have runs := (setup.protocol_readout_distribution_eq admission).1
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
      simp only [physicalGame, PMF.map_comp, Function.comp_def]
      exact physical
    _ = _ := by
      rw [lottery, PMF.map_bind]
      exact congrArg mix.bind (funext fun plan => (one plan).symm)

/-- The native and admitted unilateral deviation sets realize the same joint laws of the initial
parameter, public cells and disqualifications against the other players' first-turn clients. -/
theorem physical_deviation_parameterOutcome_range_eq
    (service : AsyncServiceSpec Player L) (admission : CommitmentInterface service.setup.program)
    {Parameter : Type} (parameter : State L service.setup.context → Parameter) (turns : Nat)
    (source : Profile (service.sourceModel admission).behavioralSignature) (who : Player) :
    let clients := service.physicalClients admission turns
    let observe := service.setup.parameterOutcome parameter
    Set.range (fun deviation => (service.physicalGame.play
        (Profile.update (clients source) who deviation)).map fun state =>
        (sourceReadout service.setup ⟨service.duration⟩ service.leaks state).map observe) =
      Set.range (fun replacement => ((service.sourceModel admission).runBehavioral
        (Profile.update source who replacement) (instructionCount service.setup.program + 1)).map
          fun h => (service.setup.protocolReadout h.state).map observe) := by
  intro clients observe
  apply Set.Subset.antisymm
  · rintro _ ⟨deviation, rfl⟩
    obtain ⟨replacement, matched⟩ := service.physical_deviation_parameterOutcome_distribution
      admission parameter turns source who deviation
    exact ⟨replacement, matched.symm⟩
  · rintro _ ⟨replacement, rfl⟩
    let changed := Profile.update source who replacement
    refine ⟨clients changed who, ?_⟩
    have update : Profile.update (clients source) who (clients changed who) = clients changed := by
      funext other
      by_cases same : other = who
      · subst other
        exact Profile.update_same ..
      · rw [Profile.update_of_ne _ _ same]
        apply service.clientPolicy_congr
        simp only [normalizeDisclosureProfile, normalizeDisclosureProfileFrom,
          Setup.decodeBehavioralProfile, changed, Profile.update_of_ne _ _ same]
    dsimp only
    rw [update]
    let project := fun pair : State L service.setup.program.terminalCtx × Disqualifications Player
        =>
      ((parameter (initialState service.setup.program pair.1),
        ⟨sourcePublicEnv pair.1, pair.2⟩) : Parameter × PublicOutcome service.setup.program)
    have honest := sourceServiceClientPolicy_source_observation_distribution_eq (turns := turns)
      ⟨service.duration⟩ service.leaks service.scheduler service.delay service.bound
      (service.setup.decodeBehavioralProfile admission changed) service.contract service.timely
      project
    have projected := congrArg (PMF.map (Option.map observe))
      ((service.setup.protocol_readout_distribution_eq admission).1 changed)
    simp only [PMF.map_comp, Function.comp_def, Option.map_some] at projected
    simp only [physicalGame, PMF.map_comp, Function.comp_def]
    exact honest.trans projected.symm

end Vegas.AsyncServiceSpec
