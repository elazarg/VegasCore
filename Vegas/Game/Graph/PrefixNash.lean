module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Correctness.PrescribedProfile
public import Vegas.EventGraph.Prefix.Nash
public import Vegas.Game.Graph.Payoff
public import Vegas.Game.Program.AbstractNash
public import Vegas.Game.Program.AbstractProfile
public import Vegas.Source.Choice.ValueBindingAdmission

@[expose] public section

/-! # Source Nash preservation with independent commitments and reveals

Prescribed clients use source-prefix observations and submit at every binding.
The dependency hypothesis permits independent bindings and independent reveals
to run concurrently. Deviations retain their actual chronological observations.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open Vegas.EventGraph GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Prescribed clients of a source equilibrium that submits every binding and attempts every reveal
retain its Nash error under every public scheduler of a reveal-relaxed dependency choice. -/
theorem isεNash_compilePrescribedProfile (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (setup.dataflowGraph.withDependencies deps).RevealRelaxedOrdered)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport] {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (low : ∀ outcome who,
      disqualifiedPayoff who ≤ utility outcome who)
    (source : BehavioralProfile setup.program) (submits : ∀ who, SourceProgram.SubmitsBindings
      setup.program (source who))
    (attempting : ∀ who, Attempting setup.program (source who))
    (ε : ℝ)
    (equilibrium : IsεNash (setup.parameterGameForm parameter)
      (disqualificationUtility setup.program disqualifiedPayoff utility) ε source)
    (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler) :
    IsεNash ((setup.dataflowGraph.withDependencies deps).gameForm (setup.graphInputs deps)
      scheduler)
      (fun outcome who => setup.graphPayoff deps parameter utility disqualifiedPayoff who outcome.1)
        ε
      (compilePrescribedProfile setup.program deps source) := by
  let graph := setup.dataflowGraph.withDependencies deps
  let compiled : graph.BehavioralProfile := compileEventProfile setup.program source
  let submitted : graph.BehavioralProfile := graph.submitProfile compiled
  let payoff := disqualificationUtility setup.program disqualifiedPayoff utility
  have actions : graph.FiniteActions := toProgramOrderGraph_finiteActions setup.program finite
  have oblivious : graph.ObliviousAtPublications submitted :=
    (compileEventProfile_opensPublications setup.program deps source attempting).oblivious
  have decisive (who : Player) :
      graph.OpensDecisively who (graph.prefixPolicy who (submitted who)) :=
    (compilePrescribedProfile_opensPublications setup.program deps source
      attempting).opensDecisively who
  have graphNash := (setup.parameterEventGame_approximate_nash_iff parameter finite
    setup.programOrderGraph.canonicalScheduler payoff ε source).mpr equilibrium
  rw [IsεNash, isNash_iff] at graphNash
  have canonicalBound (who : Player) (policy : graph.BehavioralPolicy who) :
      expect (setup.canonicalEventGame.play (Profile.update
        (sig := setup.programOrderGraph.gameSignature) compiled who policy))
        (fun outcome => payoff (setup.eventParameterOutcome parameter outcome) who) ≤
      expect (setup.canonicalEventGame.play compiled)
        (fun outcome => payoff (setup.eventParameterOutcome parameter outcome) who) + ε := by
    have preference := graphNash who policy
    rwa [euPreferenceWithin_iff _ _ _ _ _
      (payoffIntegrable_of_finite_support _ _ (setup.eventGame_play_support_finite finite _ _))
      (payoffIntegrable_of_finite_support _ _ (setup.eventGame_play_support_finite finite _ _))]
      at preference
  have repair : (setup.graphInputs deps).bind (graph.runPolicies graph.canonicalScheduler
      submitted) = (setup.graphInputs deps).bind (graph.runPolicies graph.canonicalScheduler
      compiled) := by
    apply bind_congr_on_support _
    intro initial _
    exact runPolicies_canonical_submit_compile setup.program deps source submits initial
  have repairUpdate (who : Player) (policy : graph.BehavioralPolicy who) :
      (setup.graphInputs deps).bind (graph.runPolicies graph.canonicalScheduler
        (Profile.update (sig := graph.gameSignature) submitted who policy)) =
      (setup.graphInputs deps).bind (graph.runPolicies graph.canonicalScheduler
        (Profile.update (sig := graph.gameSignature) compiled who policy)) := by
    apply bind_congr_on_support _
    intro initial _
    exact runPolicies_canonical_submit_compile_update setup.program deps source who
      (fun owner _ => submits owner) policy initial
  change IsεNash (graph.gameForm (setup.graphInputs deps) scheduler)
    (fun outcome who => setup.graphPayoff deps parameter utility disqualifiedPayoff who outcome.1) ε
    (graph.prefixProfile submitted)
  apply relaxed.isεNash_prefixProfile actions submitted (submitsBindings_submitProfile _ _)
    oblivious decisive
    (fun who => setup.graphPayoff deps parameter utility disqualifiedPayoff who)
    (fun who => setup.graphPayoff_factors deps parameter utility disqualifiedPayoff who)
      disqualifiedPayoff
    (fun who => setup.le_graphPayoff deps parameter utility disqualifiedPayoff who
      (fun outcome => low
      outcome who))
    (fun who => setup.graphPayoff_of_disqualified deps parameter utility disqualifiedPayoff who)
    (setup.graphInputs deps) (setup.graphInputs_support_finite deps) ε
  intro who policy _submits _oblivious
  rw [repairUpdate, repair,
    setup.expect_graphPayoff_canonical deps parameter utility disqualifiedPayoff who,
    setup.expect_graphPayoff_canonical deps parameter utility disqualifiedPayoff who]
  exact canonicalBound who policy

/-- Source policies that submit every binding and attempt every reveal retain the joint
full-configuration and fixed disqualification payoff law under every public scheduler, without
equilibrium or finiteness premises. -/
private theorem compilePrescribedProfile_run_distribution (setup : Setup (Player := Player)
    (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (setup.dataflowGraph.withDependencies deps).RevealRelaxedOrdered)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (source : BehavioralProfile setup.program)
    (submits : ∀ who, SourceProgram.SubmitsBindings setup.program (source who))
    (attempting : ∀ who, Attempting setup.program (source who))
    (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler) :
    ((setup.graphInputs deps).bind ((setup.dataflowGraph.withDependencies deps).runPolicies
        scheduler (compilePrescribedProfile setup.program deps source))).map
        (setup.graphObservation deps parameter utility disqualifiedPayoff) =
      (setup.run source).map fun terminal =>
        (some terminal, fun who => disqualificationUtility setup.program disqualifiedPayoff utility
          (setup.parameterOutcome parameter terminal) who) := by
  let graph := setup.dataflowGraph.withDependencies deps
  let compiled : graph.BehavioralProfile := compileEventProfile setup.program source
  let submitted : graph.BehavioralProfile := graph.submitProfile compiled
  have oblivious : graph.ObliviousAtPublications submitted :=
    (compileEventProfile_opensPublications setup.program deps source attempting).oblivious
  have law := relaxed.runPolicies_prefixProfile_map_eq_canonical submitted oblivious scheduler
    (setup.graphInputs deps) (setup.graphObservation deps parameter utility disqualifiedPayoff)
    (setup.graphObservation_factors deps parameter utility disqualifiedPayoff)
  have canonical : (setup.graphInputs deps).bind
      (graph.runPolicies graph.canonicalScheduler (graph.prefixProfile submitted)) =
      (setup.graphInputs deps).bind (graph.runPolicies graph.canonicalScheduler compiled) := by
    apply bind_congr_on_support _
    intro initial _
    exact (runPolicies_canonical_prefixProfile submitted (submitsBindings_submitProfile _ _)
      initial).trans (runPolicies_canonical_submit_compile setup.program deps source submits
        initial)
  rw [canonical] at law
  change ((setup.graphInputs deps).bind (graph.runPolicies scheduler
    (graph.prefixProfile submitted))).map _ = _
  refine law.trans ((setup.canonical_graphObservation_distribution deps parameter utility
    disqualifiedPayoff
    compiled).trans ?_)
  have sourceDistribution := canonical_setup_distribution setup source
  have mapped := congrArg (PMF.map fun terminal : Config Player L setup.program.terminalCtx =>
    (some terminal, fun who => disqualificationUtility setup.program disqualifiedPayoff utility
      (setup.parameterOutcome parameter terminal) who)) sourceDistribution
  rw [PMF.map_comp] at mapped
  exact mapped

/-- Source policies that submit every binding and attempt every reveal preserve the complete
source-configuration and fixed disqualification utility law in the graph game, under every permitted
scheduler. -/
theorem compilePrescribedProfile_distribution (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (setup.dataflowGraph.withDependencies deps).RevealRelaxedOrdered)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (source : BehavioralProfile setup.program)
    (submits : ∀ who, SourceProgram.SubmitsBindings setup.program (source who))
    (attempting : ∀ who, Attempting setup.program (source who))
    (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler) :
    (((setup.dataflowGraph.withDependencies deps).gameForm (setup.graphInputs deps) scheduler).play
        (compilePrescribedProfile setup.program deps source)).map
        (fun outcome => (some (setup.graphSourceConfig deps outcome), fun who =>
          setup.graphPayoff deps parameter utility disqualifiedPayoff who outcome.1)) =
      (setup.run source).map fun terminal =>
        (some terminal, fun who => disqualificationUtility setup.program disqualifiedPayoff utility
          (setup.parameterOutcome parameter terminal) who) := by
  let graph := setup.dataflowGraph.withDependencies deps
  have observed : (fun outcome : graph.gameSignature.Outcome =>
      (some (setup.graphSourceConfig deps outcome), fun who =>
        setup.graphPayoff deps parameter utility disqualifiedPayoff who outcome.1)) =
      setup.graphObservation deps parameter utility disqualifiedPayoff ∘ Subtype.val := by
    funext outcome
    simp only [Function.comp_apply, graphObservation, dite_eq_left outcome.2, graphSourceConfig]
  rw [observed, ← PMF.map_comp, gameForm_play_map_val]
  exact setup.compilePrescribedProfile_run_distribution deps relaxed parameter utility
    disqualifiedPayoff
    source
    submits attempting scheduler

/-- Every extension of an abstract profile that attempts every reveal has prescribed clients with
the same Nash error for every dependency choice retaining the reveal-relaxed information barriers.
-/
theorem isεNash_compileAbstractExtension (setup : Setup (Player := Player) (L := L))
    [Finite Player] (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (setup.dataflowGraph.withDependencies deps).RevealRelaxedOrdered)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (low : ∀ outcome who,
      disqualifiedPayoff who ≤ utility outcome who)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature)
    (agrees : (setup.abstractRestriction
      (AdmissionRules.full setup.program)).ExtendsProfile abstract target)
    (attempting : ∀ who, Attempting setup.program (setup.decodeBehavioralProfile
      (AdmissionRules.full setup.program) target who)) (ε : ℝ)
    (equilibrium : IsεNash (setup.abstractModel.toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε abstract)
    (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler) :
    IsεNash ((setup.dataflowGraph.withDependencies deps).gameForm (setup.graphInputs deps)
      scheduler)
      (fun outcome who => setup.graphPayoff deps parameter utility disqualifiedPayoff who outcome.1)
        ε
      (compilePrescribedProfile setup.program deps
        (setup.decodeBehavioralProfile (AdmissionRules.full setup.program) target)) := by
  let admission := AdmissionRules.full setup.program
  let repaired := setup.submittedSourceProfile target
  let source := setup.decodeBehavioralProfile admission repaired
  have extension := setup.submittedSourceProfile_extends wellFormed abstract target agrees
  have protocolNash := (setup.abstract_isεNash_preserved admission finite wellFormed parameter
    utility disqualifiedPayoff (fun _ _ _ who => low _ who) abstract repaired extension ε
      equilibrium).1
  have disqualificationNash := (setup.parameterProtocol_isεNash_iff admission
    (fun _ policy => policy.admitted_full setup.program) parameter
    (disqualificationUtility setup.program disqualifiedPayoff utility) ε repaired).mp protocolNash
  have clientsEq : compilePrescribedProfile setup.program deps source =
      compilePrescribedProfile setup.program deps
        (setup.decodeBehavioralProfile admission target) := by
    dsimp only [source, repaired, admission]
    rw [setup.decodeBehavioralProfile_submittedSourceProfile,
      compilePrescribedProfile_submitBindings]
  have result := setup.isεNash_compilePrescribedProfile deps relaxed finite parameter utility
    disqualifiedPayoff low source (setup.submittedSourceProfile_submits target)
    (fun who => setup.submittedSourceProfile_attempting target who (attempting who))
    ε disqualificationNash scheduler
  rw [clientsEq] at result
  exact result

/-- Every extension of an abstract profile that attempts every reveal retains the full configuration
and payoff law. No equilibrium, finite binding-type, finite initial-support or payoff-bound premise
is needed. -/
theorem compileAbstractExtension_distribution (setup : Setup (Player := Player) (L := L))
    [Finite Player] (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (setup.dataflowGraph.withDependencies deps).RevealRelaxedOrdered)
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature)
    (agrees : (setup.abstractRestriction
      (AdmissionRules.full setup.program)).ExtendsProfile abstract target)
    (attempting : ∀ who, Attempting setup.program (setup.decodeBehavioralProfile
      (AdmissionRules.full setup.program) target who))
    (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler) :
    (((setup.dataflowGraph.withDependencies deps).gameForm (setup.graphInputs deps) scheduler).play
        (compilePrescribedProfile setup.program deps (setup.decodeBehavioralProfile
          (AdmissionRules.full setup.program) target))).map
        (fun outcome => (some (setup.graphSourceConfig deps outcome), fun who =>
          setup.graphPayoff deps parameter utility disqualifiedPayoff who outcome.1)) =
      (setup.abstractModel.runBehavioral abstract (instructionCount setup.program + 1)).map
        (fun final => (setup.terminalConfig? final.state, fun who =>
          (setup.terminalConfig? final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  let admission := AdmissionRules.full setup.program
  let repaired := setup.submittedSourceProfile target
  let source := setup.decodeBehavioralProfile admission repaired
  let disqualification := disqualificationUtility setup.program disqualifiedPayoff utility
  have clientsEq : compilePrescribedProfile setup.program deps source =
      compilePrescribedProfile setup.program deps
        (setup.decodeBehavioralProfile admission target) := by
    dsimp only [source, repaired, admission]
    rw [setup.decodeBehavioralProfile_submittedSourceProfile,
      compilePrescribedProfile_submitBindings]
  have sourceDistribution := setup.compilePrescribedProfile_distribution deps relaxed parameter
    utility disqualifiedPayoff
    source (setup.submittedSourceProfile_submits target)
    (fun who => setup.submittedSourceProfile_attempting target who (attempting who)) scheduler
  rw [clientsEq] at sourceDistribution
  refine sourceDistribution.trans ?_
  have protocolLaw := (setup.protocol_terminalConfig_distribution_eq admission).1 repaired
  have viaSome : (setup.run source).map (fun terminal => (some terminal, fun who =>
      disqualification (setup.parameterOutcome parameter terminal) who)) =
      ((setup.run source).map some).map (fun decoded => (decoded, fun who =>
        decoded.elim 0 (fun terminal => disqualification (setup.parameterOutcome parameter terminal)
          who))) := by
    rw [PMF.map_comp]
    rfl
  rw [viaSome, ← protocolLaw, PMF.map_comp]
  have restrictionLaw := (setup.abstractRestriction admission).initialized_law abstract repaired
    (setup.submittedSourceProfile_extends wellFormed abstract target agrees)
    (instructionCount setup.program + 1)
  rw [← restrictionLaw, PMF.map_comp]
  apply map_congr_on_support _
  intro final _
  refine Prod.ext rfl (funext fun who => ?_)
  change (setup.terminalConfig? final.state).elim 0
    (fun terminal => disqualification (setup.parameterOutcome parameter terminal) who) = _
  cases read : setup.terminalConfig? final.state with
  | none => rfl
  | some terminal =>
    simp only [Option.elim_some]
    apply disqualificationUtility_of_not_disqualified
    exact setup.not_disqualified_of_regularState
      (setup.regularState_trace wellFormed final.trace) who read

/-- Every extension of an abstract profile that attempts every reveal produces neither
disqualifications nor failed reveals. -/
theorem compileAbstractExtension_clean (setup : Setup (Player := Player) (L := L))
    [Finite Player] (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (setup.dataflowGraph.withDependencies deps).RevealRelaxedOrdered)
    (wellFormed : setup.WellFormed)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature)
    (agrees : (setup.abstractRestriction
      (AdmissionRules.full setup.program)).ExtendsProfile abstract target)
    (attempting : ∀ who, Attempting setup.program (setup.decodeBehavioralProfile
      (AdmissionRules.full setup.program) target who))
    (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome)
    (supported : outcome ∈ (((setup.dataflowGraph.withDependencies deps).gameForm
      (setup.graphInputs deps) scheduler).play (compilePrescribedProfile setup.program deps
        (setup.decodeBehavioralProfile (AdmissionRules.full setup.program)
          target))).support) :
    (setup.graphSourceConfig deps outcome).disqualified = ∅ ∧
      ∀ who, failedReveals setup.program who (publicOutcome setup.program
        (setup.graphSourceConfig deps outcome)) = 0 := by
  have law := setup.compileAbstractExtension_distribution deps relaxed wellFormed (fun _ => ())
    (fun _ _ => (0 : ℝ)) (fun _ => 0) abstract target agrees attempting scheduler
  have configLaw := congrArg (PMF.map Prod.fst) law
  simp only [PMF.map_comp, Function.comp_def] at configLaw
  have observed : some (setup.graphSourceConfig deps outcome) ∈
      ((setup.abstractModel.runBehavioral abstract (instructionCount setup.program + 1)).map
        (fun final => setup.terminalConfig? final.state)).support := by
    rw [← configLaw, PMF.support_map]
    exact ⟨outcome, supported, rfl⟩
  obtain ⟨final, _, read⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  have known := setup.regularState_trace wellFormed final.trace
  exact ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun who =>
    setup.not_disqualified_of_regularState known who read),
    fun who => setup.failedReveals_eq_zero_of_regularState known who read⟩

end Vegas.SourceProgram.Setup
