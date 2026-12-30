module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.PayoutNash
public import Vegas.Source.Language.Utility
public import Vegas.EventGraph.Canonical.RankedConfig
public import Vegas.EventGraph.Canonical.Distribution

@[expose] public section

/-! # Source terminal configuration and fixed disqualification utility for arbitrary valid
dependencies

The compiled event code is fixed. These readers interpret complete configurations
in source rank, while the dependency choice controls only when events may run.
Canonical comparison requires no additional information-order hypothesis.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open Vegas.EventGraph GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A player's payoff under the supplied dependencies: the disqualification utility of the outcome
read with disqualification entries in instruction order, or the payoff of a disqualified player
before the run ends. -/
def graphPayoff (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (who : Player) (config : (setup.dataflowGraph.withDependencies
      deps).Config) :
    ℝ :=
  if terminal : config.cut.Terminal then
    disqualificationUtility setup.program disqualifiedPayoff utility
      (setup.eventParameterOutcome parameter
        ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) config terminal,
          rankedConfig_terminal
            (graph := (setup.dataflowGraph.withDependencies deps)) config terminal⟩) who
  else disqualifiedPayoff who

theorem graphPayoff_factors (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (who : Player) (left right :
      (setup.dataflowGraph.withDependencies deps).Config)
    (same : runKey left = runKey right) :
    setup.graphPayoff deps parameter utility disqualifiedPayoff who left =
      setup.graphPayoff deps parameter utility disqualifiedPayoff who right := by
  have cut : left.cut = right.cut := congrArg Prod.fst same
  unfold graphPayoff
  by_cases terminal : left.cut.Terminal
  · have rightTerminal : right.cut.Terminal := cut ▸ terminal
    rw [dite_eq_left terminal, dite_eq_left rightTerminal]
    have outcome : (⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) left
      terminal,
        rankedConfig_terminal (graph := (setup.dataflowGraph.withDependencies deps)) left terminal⟩
          :
          {config : setup.programOrderGraph.Config // config.cut.Terminal}) =
        ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) right rightTerminal,
          rankedConfig_terminal (graph := (setup.dataflowGraph.withDependencies deps)) right
            rightTerminal⟩ :=
      Subtype.ext (rankedConfig_congr (graph := (setup.dataflowGraph.withDependencies deps)) same
        terminal
          rightTerminal)
    rw [outcome]
  · have rightTerminal : ¬ right.cut.Terminal := cut ▸ terminal
    rw [dite_eq_right terminal, dite_eq_right rightTerminal]

theorem graphPayoff_of_disqualified (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (who : Player) (config : (setup.dataflowGraph.withDependencies
      deps).Config)
    (disqualified : who ∈ config.disqualified) :
    setup.graphPayoff deps parameter utility disqualifiedPayoff who config = disqualifiedPayoff who
      := by
  unfold graphPayoff
  by_cases terminal : config.cut.Terminal
  · rw [dite_eq_left terminal]
    apply disqualificationUtility_of_disqualified
    change who ∈ (rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) config
      terminal).disqualified
    rw [disqualified_rankedConfig]
    exact disqualified
  · rw [dite_eq_right terminal]

theorem le_graphPayoff (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (who : Player)
    (low : ∀ outcome, disqualifiedPayoff who ≤ utility outcome who)
    (config : (setup.dataflowGraph.withDependencies deps).Config) :
    disqualifiedPayoff who ≤ setup.graphPayoff deps parameter utility disqualifiedPayoff who config
      := by
  unfold graphPayoff disqualificationUtility
  split
  · split
    · exact le_rfl
    · exact low _
  · exact le_rfl

/-- The initial law of a dependency graph: the setup draw, encoded as inputs. -/
abbrev graphInputs (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) :
    PMF (setup.dataflowGraph.withDependencies deps).Inputs :=
  setup.initialDistribution.map fun initial => setup.eventInputs initial

theorem graphInputs_support_finite (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    [setup.FiniteInitialSupport] : (setup.graphInputs deps).support.Finite := by
  rw [PMF.support_map]
  exact setup.initialDistribution_support_finite.image _

/-- The terminal source configuration of a graph play, read in instruction order. -/
def graphSourceConfig (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome) :
    Config Player L setup.program.terminalCtx :=
  terminalConfig setup.program
    ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) outcome.1 outcome.2,
      rankedConfig_terminal
        (graph := (setup.dataflowGraph.withDependencies deps)) outcome.1 outcome.2⟩

/-- The program-order terminal configuration and payoffs of a graph configuration. -/
def graphObservation (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (config : (setup.dataflowGraph.withDependencies deps).Config)
      :
    Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) :=
  (if terminal : config.cut.Terminal then
      some (terminalConfig setup.program
        ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) config terminal,
          rankedConfig_terminal
            (graph := (setup.dataflowGraph.withDependencies deps)) config terminal⟩)
    else none,
    fun who => setup.graphPayoff deps parameter utility disqualifiedPayoff who config)

theorem graphObservation_factors (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (left right :
      (setup.dataflowGraph.withDependencies deps).Config)
    (same : runKey left = runKey right) :
    setup.graphObservation deps parameter utility disqualifiedPayoff left =
      setup.graphObservation deps parameter utility disqualifiedPayoff right := by
  have cut : left.cut = right.cut := congrArg Prod.fst same
  unfold graphObservation
  refine Prod.ext ?_ (funext fun who =>
    setup.graphPayoff_factors deps parameter utility disqualifiedPayoff who left right same)
  by_cases terminal : left.cut.Terminal
  · have rightTerminal : right.cut.Terminal := cut ▸ terminal
    simp only [dite_eq_left terminal, dite_eq_left rightTerminal]
    have outcome : (⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) left
      terminal,
        rankedConfig_terminal (graph := (setup.dataflowGraph.withDependencies deps)) left terminal⟩
          :
          {config : setup.programOrderGraph.Config // config.cut.Terminal}) =
        ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) right rightTerminal,
          rankedConfig_terminal (graph := (setup.dataflowGraph.withDependencies deps)) right
            rightTerminal⟩ :=
      Subtype.ext (rankedConfig_congr (graph := (setup.dataflowGraph.withDependencies deps)) same
        terminal
          rightTerminal)
    rw [outcome]
  · have rightTerminal : ¬ right.cut.Terminal := cut ▸ terminal
    simp only [dite_eq_right terminal, dite_eq_right rightTerminal]

/-- Canonical execution has the joint program-order configuration and fixed disqualification
payoff law of the compiled source-information game, for every dependency choice
and arbitrary setup initial law. -/
theorem canonical_graphObservation_distribution (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (profile : setup.programOrderGraph.BehavioralProfile) :
    ((setup.graphInputs deps).bind ((setup.dataflowGraph.withDependencies deps).runPolicies
        (setup.dataflowGraph.withDependencies deps).canonicalScheduler profile)).map
        (setup.graphObservation deps parameter utility disqualifiedPayoff) =
      (setup.canonicalEventGame.play profile).map fun outcome =>
        (some (terminalConfig setup.program outcome), fun who =>
          disqualificationUtility setup.program disqualifiedPayoff utility
            (setup.eventParameterOutcome parameter outcome) who) := by
  let read : setup.programOrderGraph.Config →
      Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) := fun config =>
    if terminal : config.cut.Terminal then
      (some (terminalConfig setup.program ⟨config, terminal⟩), fun who =>
        disqualificationUtility setup.program disqualifiedPayoff utility
          (setup.eventParameterOutcome parameter ⟨config, terminal⟩) who)
    else (none, fun who => disqualifiedPayoff who)
  have play : setup.canonicalEventGame.play profile = (setup.graphInputs deps).bind
      (setup.programOrderGraph.terminalOutcomes setup.programOrderGraph.canonicalScheduler profile)
        := rfl
  rw [play, PMF.map_bind, PMF.map_bind]
  apply bind_congr_on_support _
  intro initial _
  have law := (setup.dataflowGraph.withDependencies
    deps).canonical_fromSequential_config_distribution
    profile initial
  have outcomes : (setup.programOrderGraph.terminalOutcomes
      setup.programOrderGraph.canonicalScheduler profile initial).map
        (fun outcome => (some (terminalConfig setup.program outcome), fun who =>
          disqualificationUtility setup.program disqualifiedPayoff utility
            (setup.eventParameterOutcome parameter outcome) who)) =
      (setup.programOrderGraph.runPolicies setup.programOrderGraph.canonicalScheduler profile
        initial).map read := by
    rw [← setup.programOrderGraph.terminalOutcomes_map_val, PMF.map_comp]
    apply map_congr_on_support _
    intro outcome _
    simp only [Function.comp_apply, read, dite_eq_left outcome.2, Subtype.coe_eta]
  refine Eq.trans ?_ outcomes.symm
  rw [← law, PMF.map_comp]
  apply map_congr_on_support _
  intro config member
  have reach := setup.programOrderGraph.run_reachable initial _ config member
  have terminal := setup.programOrderGraph.runPolicies_terminal _ profile initial config member
  have viewTerminal : ((setup.dataflowGraph.withDependencies deps).fromSequentialConfig
      config).cut.Terminal := terminal
  have recast := rankedConfig_fromSequentialConfig
    (graph := setup.dataflowGraph.withDependencies deps) reach viewTerminal
  have outcome : (⟨rankedConfig (graph := setup.dataflowGraph.withDependencies deps)
      ((setup.dataflowGraph.withDependencies deps).fromSequentialConfig config) viewTerminal,
      rankedConfig_terminal (graph := setup.dataflowGraph.withDependencies deps) _ viewTerminal⟩ :
      {config : setup.programOrderGraph.Config // config.cut.Terminal}) = ⟨config, terminal⟩ :=
    Subtype.ext recast
  simp only [Function.comp_apply, graphObservation, graphPayoff, read,
    dite_eq_left viewTerminal, dite_eq_left terminal, outcome]

/-- Canonical expected fixed disqualification utility agrees with the compiled source-information
game, without finiteness or integrability premises. -/
theorem expect_graphPayoff_canonical
    (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (who : Player)
    (profile : setup.programOrderGraph.BehavioralProfile) :
    expect ((setup.graphInputs deps).bind ((setup.dataflowGraph.withDependencies deps).runPolicies
        (setup.dataflowGraph.withDependencies deps).canonicalScheduler profile))
        (setup.graphPayoff deps parameter utility disqualifiedPayoff who) =
      expect (setup.canonicalEventGame.play profile) fun outcome =>
        disqualificationUtility setup.program disqualifiedPayoff utility
          (setup.eventParameterOutcome parameter outcome) who := by
  let project : Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) → ℝ :=
    fun observation => observation.2 who
  have law := congrArg (fun law => expect law project)
    (setup.canonical_graphObservation_distribution deps parameter utility disqualifiedPayoff
      profile)
  simp only [expect_map, Function.comp_def, graphObservation, project] at law
  exact law

end Vegas.SourceProgram.Setup
