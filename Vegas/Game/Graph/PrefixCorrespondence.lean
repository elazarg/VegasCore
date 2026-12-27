module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.Forfeit
public import Vegas.Game.Graph.PrefixNash
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Nash correspondence with concurrent commitments and reveals

When failed reveals are unprofitable, an intended profile and its prescribed
graph clients have the same Nash error for the declared payoffs, whichever
independent bindings and reveals run concurrently. The converse needs no payoff
condition: each intended deviation compiles to a graph deviation with the same
payoff law. A forfeit covering the utility spread is one instance.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open Vegas.EventGraph GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A prescribed policy depends only on its own player's source policy. -/
theorem compilePrescribedProfile_decode_congr (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (admission : CommitmentInterface setup.program)
    {first last : Profile (setup.informationModel admission).behavioralSignature} {who : Player}
    (same : first who = last who) :
    compilePrescribedProfile setup.program deps
        (setup.decodeBehavioralProfile admission first) who =
      compilePrescribedProfile setup.program deps
        (setup.decodeBehavioralProfile admission last) who := by
  simp only [compilePrescribedProfile, EventGraph.submitProfile, EventGraph.prefixProfile,
    compileEventProfile, decodeBehavioralProfile, same]

/-- Subtracting a value fixed by the initial state changes no intended Nash error. -/
theorem intended_netUtility_isεNash_iff (setup : Setup (Player := Player) (L := L))
    [Finite Player] (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (value : State L setup.context → Player → ℝ)
    (intended : Profile setup.intendedModel.behavioralSignature) (ε : ℝ) :
    IsεNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
        (fun final who => (setup.protocolReadout final.state).elim 0
          (fun terminal => setup.netUtility parameter utility value
            (setup.parameterOutcome id terminal) who)) ε intended ↔
      IsεNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
        (fun final who => (setup.protocolReadout final.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε
            intended := by
  let admission := CommitmentInterface.forfeiture setup.program
  have : Finite (setup.executionProtocol admission).History := setup.finite_history finite _
  have : Finite setup.intendedProtocol.History :=
    Finite.of_injective _ (setup.intendedRestriction admission).history.injective
  have : Finite (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome := this
  apply isεNash_iff_of_expect_sub (fun who => expect setup.initialDistribution (value · who))
    (fun _ _ => payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)
  intro profile who
  rw [← setup.expect_intended_drawValue value who profile]
  refine Eq.trans ?_ (expect_sub (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _))
  congr 1
  funext final
  unfold drawValue
  cases setup.protocolReadout final.state with
  | none => exact (sub_zero 0).symm
  | some terminal => rfl

/-- When a value fixed by the initial state makes the payoff charge failures, the intended Nash
error for the declared payoff is one for the comparison payoff. -/
theorem ChargesFailures.intended_isεNash {setup : Setup (Player := Player) (L := L)}
    [Finite Player] (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    {parameter : State L setup.context → Parameter}
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {value : State L setup.context → Player → ℝ}
    {raised : State L setup.context × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (charge : setup.ChargesFailures id (setup.netUtility parameter utility value) raised
      disqualifiedPayoff)
    {intended : Profile setup.intendedModel.behavioralSignature} {ε : ℝ}
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε intended) :
    IsεNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => raised (setup.parameterOutcome id terminal) who)) ε intended := by
  have same : (fun (final : setup.intendedProtocol.History) (who : Player) =>
      (setup.protocolReadout final.state).elim 0
        (fun terminal => raised (setup.parameterOutcome id terminal) who)) =
      fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => setup.netUtility parameter utility value
          (setup.parameterOutcome id terminal) who) := by
    funext final who
    cases read : setup.protocolReadout final.state with
    | none => rfl
    | some terminal =>
        exact (charge.clean terminal (fun other =>
          setup.failedReveals_eq_zero_of_intendedState
            (setup.intendedState_trace wellFormed final.trace) other read) who).symm
  exact same ▸ (setup.intended_netUtility_isεNash_iff finite parameter utility value intended
    ε).mpr equilibrium

/-- The initial state read from a completed graph play keeps its law under every profile. -/
theorem expect_graph_initialState (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler)
    (profile : (setup.dataflowGraph.withDependencies deps).BehavioralProfile)
    (value : State L setup.context → ℝ) :
    expect (((setup.dataflowGraph.withDependencies deps).gameForm (setup.graphInputs deps)
        scheduler).play profile)
      (fun outcome => value (initialState setup.program (setup.graphReadout deps outcome).state)) =
      expect setup.initialDistribution value := by
  let graph := setup.dataflowGraph.withDependencies deps
  have drawn : ((graph.gameForm (setup.graphInputs deps) scheduler).play profile).map
      (fun outcome => initialState setup.program (setup.graphReadout deps outcome).state) =
      setup.initialDistribution := by
    change ((setup.initialDistribution.map setup.eventInputs).bind
      (graph.terminalOutcomes scheduler profile)).map _ = _
    rw [PMF.bind_map, PMF.map_bind]
    refine Eq.trans (bind_congr_on_support _ fun initial _ => ?_) (PMF.bind_pure _)
    refine Eq.trans (map_congr_on_support _ fun outcome reached => ?_) (PMF.map_const _ initial)
    have inRun : outcome.1 ∈ (graph.runPolicies scheduler profile
        (setup.eventInputs initial)).support := by
      rw [← graph.terminalOutcomes_map_val, PMF.support_map]
      exact ⟨outcome, reached, rfl⟩
    exact setup.initialState_graphReadout deps initial outcome
      (graph.run_reachable (setup.eventInputs initial) _ outcome.1 inRun)
  have expected := congrArg (fun law => expect law value) drawn
  rw [expect_map] at expected
  exact expected

variable (setup : Setup (Player := Player) (L := L)) [Finite Player]
  (deps : setup.dataflowGraph.Dependencies)
  (relaxed : (setup.dataflowGraph.withDependencies deps).RevealRelaxedOrdered)
  (finite : setup.program.FiniteBindingTypes) [initialFinite : setup.FiniteInitialSupport]
  (wellFormed : setup.WellFormed) {Parameter : Type}
  (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (intended : Profile setup.intendedModel.behavioralSignature)
  (target : Profile (setup.informationModel
    (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
  (agrees : (setup.intendedRestriction
    (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
  (disclosing : ∀ who, Disclosing setup.program (setup.decodeBehavioralProfile
    (CommitmentInterface.forfeiture setup.program) target who))
  (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler)

/-- The graph game of a setup for a dependency choice and public scheduler. -/
abbrev prefixGraphGame : GameForm Player :=
  (setup.dataflowGraph.withDependencies deps).gameForm (setup.graphInputs deps) scheduler

/-- The prescribed graph clients of a source profile. -/
abbrev prefixGraphClients (source : Profile (setup.informationModel
    (CommitmentInterface.forfeiture setup.program)).behavioralSignature) :
    (setup.dataflowGraph.withDependencies deps).BehavioralProfile :=
  compilePrescribedProfile setup.program deps (setup.decodeBehavioralProfile
    (CommitmentInterface.forfeiture setup.program) source)

local notation "graphGame" => prefixGraphGame setup deps scheduler
local notation "clientsOf" => prefixGraphClients setup deps

include relaxed wellFormed agrees disclosing in
omit initialFinite in
/-- Prescribed clients keep the intended joint law of the full configuration and the declared
payoffs. No payoff condition is needed. -/
theorem compileIntendedExtension_payoff_distribution :
    ((graphGame).play (clientsOf target)).map (fun outcome =>
        (some (setup.graphReadout deps outcome),
          setup.graphTerminalPayoff deps parameter utility outcome)) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state, fun who =>
          (setup.protocolReadout final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  refine Eq.trans ?_ (setup.compileIntendedExtension_distribution deps relaxed wellFormed parameter
    utility (fun _ => 0) intended target agrees disclosing scheduler)
  apply map_congr_on_support _
  intro outcome supported
  refine Prod.ext rfl (funext fun who => ?_)
  have safe := (setup.compileIntendedExtension_clean deps relaxed wellFormed intended target agrees
    disclosing scheduler outcome supported).1
  change _ = setup.graphPayoff deps parameter utility (fun _ => 0) who outcome.1
  unfold graphPayoff
  rw [dite_eq_left outcome.2]
  exact (disqualificationUtility_of_not_disqualified setup.program (fun _ => 0) utility
    (outcome := setup.parameterOutcome parameter (setup.graphReadout deps outcome))
      (by change who ∉ (setup.graphReadout deps outcome).disqualified
          rw [safe]
          exact Finset.notMem_empty _)).symm

include relaxed finite wellFormed agrees disclosing in
/-- A Nash error of the prescribed clients is one of the intended profile. No payoff condition
is needed. -/
theorem isεNash_of_compileIntendedExtension (ε : ℝ)
    (equilibrium : IsεNash graphGame (setup.graphTerminalPayoff deps parameter utility) ε
      (clientsOf target)) :
    IsεNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε intended := by
  classical
  let admission := CommitmentInterface.forfeiture setup.program
  have : Finite (setup.executionProtocol admission).History := setup.finite_history finite _
  have : Finite setup.intendedProtocol.History :=
    Finite.of_injective _ (setup.intendedRestriction admission).history.injective
  have : Finite (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome := this
  have integrable (profile : Profile (graphGame).sig) (who : Player) :
      UtilityIntegrable (setup.graphTerminalPayoff deps parameter utility) who
        ((graphGame).play profile) :=
    payoffIntegrable_of_finite_support _ _
      (EventGraph.gameForm_play_support_finite _ (setup.graphInputs deps)
        (setup.graphInputs_support_finite deps) scheduler profile
        ((toInformationGraph_finiteActions setup.program finite).profileFiniteSupport _))
  rw [isεNash_iff_expect_le_of_integrable _ fun who _ => integrable _ who] at equilibrium
  rw [isεNash_iff_expect_le_of_finite]
  have value (first : Profile setup.intendedModel.behavioralSignature)
      (last : Profile (setup.informationModel admission).behavioralSignature)
      (extends_ : (setup.intendedRestriction admission).ExtendsProfile first last)
      (opens : ∀ who, Disclosing setup.program (setup.decodeBehavioralProfile admission last who))
      (who : Player) :
      expect ((graphGame).play (clientsOf last))
          (setup.graphTerminalPayoff deps parameter utility · who) =
        expect (setup.intendedModel.runBehavioral first (instructionCount setup.program + 1))
          (fun final => (setup.protocolReadout final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) := by
    have law := congrArg (fun law => expect law (fun observed => observed.2 who))
      (setup.compileIntendedExtension_payoff_distribution deps relaxed wellFormed parameter utility
        first last extends_ opens scheduler)
    rw [expect_map, expect_map] at law
    exact law
  intro who replacement
  let forced := setup.disclosingSourceProfile (Function.update target who
    ((setup.intendedRestriction admission).extendProfile
      (Function.update intended who replacement) target who))
  let changed : Profile (setup.informationModel admission).behavioralSignature :=
    Function.update target who (forced who)
  have forcedExtends := setup.disclosingSourceProfile_extends _ _
    (agrees.update_extendProfile who replacement)
  have changedExtends : (setup.intendedRestriction admission).ExtendsProfile
      (Function.update intended who replacement) changed :=
    agrees.update who replacement _ fun original => by
      have extended := forcedExtends who original
      rwa [Function.update_self] at extended
  have changedOpens (other : Player) :
      Disclosing setup.program (setup.decodeBehavioralProfile admission changed other) := by
    by_cases same : other = who
    · subst other
      have opened := setup.disclosingSourceProfile_disclosing (Function.update target who
        ((setup.intendedRestriction admission).extendProfile
          (Function.update intended who replacement) target who)) who
      change Disclosing setup.program
        ((setup.behavioralPolicyEquiv admission who).symm (changed who)).1
      rw [show changed who = forced who from Function.update_self ..]
      exact opened
    · change Disclosing setup.program
        ((setup.behavioralPolicyEquiv admission other).symm (changed other)).1
      rw [show changed other = target other from Function.update_of_ne same ..]
      exact disclosing other
  have clientsEq : clientsOf changed =
      Function.update (clientsOf target) who (clientsOf changed who) := by
    funext other
    by_cases same : other = who
    · subst other
      exact (Function.update_self ..).symm
    · rw [Function.update_of_ne same]
      exact setup.compilePrescribedProfile_decode_congr deps admission
        (Function.update_of_ne same ..)
  have bound := equilibrium who (clientsOf changed who)
  change expect ((graphGame).play (Function.update (clientsOf target) who _)) _ ≤ _ at bound
  rw [← clientsEq, value _ _ changedExtends changedOpens, value _ _ agrees disclosing] at bound
  exact bound

include relaxed finite wellFormed agrees disclosing in
/-- **Nash correspondence under concurrency.** When failed reveals are unprofitable, an
intended profile is an `ε`-Nash equilibrium exactly when its prescribed clients are one in the
concurrent graph game, for the same declared payoffs. -/
theorem compileIntendedExtension_isεNash_iff
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound)
    (unprofitable : setup.FailuresUnprofitable parameter utility) (ε : ℝ) :
    IsεNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
        (fun final who => (setup.protocolReadout final.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε intended ↔
      IsεNash graphGame (setup.graphTerminalPayoff deps parameter utility) ε
        (clientsOf target) := by
  refine ⟨fun equilibrium => ?_, setup.isεNash_of_compileIntendedExtension deps relaxed finite
    wellFormed parameter utility intended target agrees disclosing scheduler ε⟩
  obtain ⟨value, _, charge⟩ := unprofitable.exists_charge setup bounded
  let net := setup.netUtility parameter utility value
  let raised := fun outcome who => max (net outcome who) 0
  have clean := setup.compileIntendedExtension_clean deps relaxed wellFormed intended target agrees
    disclosing scheduler
  have graphNash := setup.isεNash_compileIntendedExtension deps relaxed finite wellFormed id raised
    (fun _ => 0) charge.floor intended target agrees disclosing ε
    (charge.intended_isεNash finite wellFormed equilibrium) scheduler
  have integrable (payoff : (graphGame).sig.Outcome → Player → ℝ)
      (profile : Profile (graphGame).sig) (who : Player) :
      UtilityIntegrable payoff who ((graphGame).play profile) :=
    payoffIntegrable_of_finite_support _ _
      (EventGraph.gameForm_play_support_finite _ (setup.graphInputs deps)
        (setup.graphInputs_support_finite deps) scheduler profile
        ((toInformationGraph_finiteActions setup.program finite).profileFiniteSupport _))
  have netNash : IsεNash graphGame (setup.graphTerminalPayoff deps id net) ε
      (clientsOf target) := by
    apply graphNash.of_utility_le_on_support
    · intro who outcome supported
      have safe := clean outcome supported
      exact setup.graphTerminalPayoff_eq_graphPayoff_of_clean deps id charge outcome who
        (by rw [safe.1]; exact Finset.notMem_empty _) safe.2
    · intro who replacement outcome supported
      obtain ⟨initial, reached⟩ := setup.graph_play_reachable deps scheduler _ outcome supported
      exact setup.graphTerminalPayoff_le deps id charge outcome reached who
    · intro who replacement
      exact (integrable _ _ who).hasExpectation
  refine (isεNash_iff_of_expect_sub (fun who => expect setup.initialDistribution (value · who))
    (integrable _) (integrable _) ?_).mp netNash
  intro profile who
  rw [← setup.expect_graph_initialState deps scheduler profile (value · who)]
  exact expect_sub (integrable _ profile who)
    (integrable (fun outcome who => value (initialState setup.program
      (setup.graphReadout deps outcome).state) who) profile who)

include relaxed finite wellFormed agrees disclosing in
/-- With a forfeit covering the utility spread, prescribed clients keep the intended Nash error,
the absence of disqualifications and failed reveals, and the full configuration and payoff law. -/
theorem compileIntendedExtension_forfeit (forfeit : ℝ)
    (range : ∀ high low who, utility high who - utility low who ≤ forfeit) (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε intended) :
    IsεNash graphGame (setup.graphForfeitPayoff deps parameter utility forfeit) ε
        (clientsOf target) ∧
      (∀ outcome ∈ ((graphGame).play (clientsOf target)).support,
        (setup.graphReadout deps outcome).disqualified = ∅ ∧
          ∀ who, failedReveals setup.program who
            (publicOutcome setup.program (setup.graphReadout deps outcome)) = 0) ∧
      ((graphGame).play (clientsOf target)).map (fun outcome =>
          (some (setup.graphReadout deps outcome),
            setup.graphForfeitPayoff deps parameter utility forfeit outcome)) =
        (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
          (fun final => (setup.protocolReadout final.state, fun who =>
            (setup.protocolReadout final.state).elim 0
              (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  have same := setup.forfeitUtility_of_intended_readout wellFormed parameter utility forfeit
  refine ⟨(setup.compileIntendedExtension_isεNash_iff deps relaxed finite wellFormed parameter _
    intended target agrees disclosing scheduler (setup.forfeitUtility_bounded range)
    (setup.failuresUnprofitable_of_forfeit parameter range) ε).mp (same ▸ equilibrium),
    setup.compileIntendedExtension_clean deps relaxed wellFormed intended target agrees disclosing
      scheduler, ?_⟩
  refine (setup.compileIntendedExtension_payoff_distribution deps relaxed wellFormed parameter _
    intended target agrees disclosing scheduler).trans ?_
  exact congrArg (fun payoff : setup.intendedProtocol.History → Player → ℝ =>
    (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
      (fun final => (setup.protocolReadout final.state, payoff final))) same

end Vegas.SourceProgram.Setup
