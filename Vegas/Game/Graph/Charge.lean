module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.Payoff
public import GameTheory.Math.Probability.Bounds
public import Vegas.Compile.Policy.BindingReveal
public import Vegas.Compile.Decoding.RevealFailure
public import Vegas.Compile.Decoding.Parameter

@[expose] public section

/-! # Charged payoffs for compiled graphs

Every disqualified player in a reachable terminal configuration has failed a reveal.
A payoff charges failures when a failed reveal leaves its player at most a fixed
disqualification utility, and otherwise nobody receives more than under a comparison utility.
Such a payoff is bounded by the fixed disqualification utility of the comparison utility on
every reachable outcome, and equals it when no reveal fails. These statements
apply to every valid dependency choice on the compiled event code.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open Vegas.EventGraph GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The utility of a graph outcome, read in instruction order. -/
def graphTerminalPayoff (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome)
    (who : Player) : ℝ :=
  utility
    (setup.eventParameterOutcome parameter
      ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) outcome.1 outcome.2,
          rankedConfig_terminal (graph := (setup.dataflowGraph.withDependencies deps))
            outcome.1 outcome.2⟩)
    who

/-- The utility of a configuration read in source rank; unfinished runs pay zero. -/
def graphConfigPayoff (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (config : (setup.dataflowGraph.withDependencies deps).Config) (who : Player) : ℝ :=
  if terminal : config.cut.Terminal then
    setup.graphTerminalPayoff deps parameter utility ⟨config, terminal⟩ who
  else 0

/-- At completion the total configuration payoff is the terminal graph payoff. -/
theorem graphConfigPayoff_terminal (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (config : (setup.dataflowGraph.withDependencies deps).Config)
    (terminal : config.cut.Terminal) :
    setup.graphConfigPayoff deps parameter utility config =
      setup.graphTerminalPayoff deps parameter utility ⟨config, terminal⟩ := by
  funext who
  exact dite_eq_left terminal

/-- A disqualified player of a reachable graph terminal configuration has
failed a reveal in the program-order terminal configuration. -/
theorem failedReveals_pos_of_graph_disqualified (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    {inputs : (setup.dataflowGraph.withDependencies deps).Inputs}
    {config : (setup.dataflowGraph.withDependencies deps).Config}
    (reach : Config.Reachable inputs config) (terminal : config.cut.Terminal) {who : Player}
    (disqualified : who ∈ config.disqualified) :
    1 ≤ failedReveals setup.program who (publicOutcome setup.program
      (terminalConfig setup.program
        ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) config terminal,
          rankedConfig_terminal
            (graph := (setup.dataflowGraph.withDependencies deps)) config terminal⟩)) := by
  obtain ⟨reveal, actor, publication, failed⟩ := failed_publication_of_disqualified
    (graph := (setup.dataflowGraph.withDependencies deps))
    (toProgramOrderGraph_bindingsRevealed setup.program) reach terminal disqualified
  exact failedReveals_pos_of_failed_output setup.program _ reveal who publication
    ((eventOwner?_eq_actor setup.program reveal).trans actor) failed

/-- A player with a failed reveal in the terminal configuration of a reachable graph terminal
configuration is disqualified. -/
theorem graph_disqualified_of_failedReveals (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    {inputs : (setup.dataflowGraph.withDependencies deps).Inputs}
    {config : (setup.dataflowGraph.withDependencies deps).Config}
    (reach : Config.Reachable inputs config) (terminal : config.cut.Terminal) {who : Player}
    (failed : 1 ≤ failedReveals setup.program who (publicOutcome setup.program
      (setup.graphSourceConfig deps ⟨config, terminal⟩))) :
    who ∈ config.disqualified := by
  obtain ⟨reveal, publication, owned, output⟩ := exists_failed_output_of_failedReveals
    setup.program ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) config
      terminal, rankedConfig_terminal
        (graph := (setup.dataflowGraph.withDependencies deps)) config terminal⟩ who failed
  exact reach.disqualified_of_failed_publication
    (graph := setup.dataflowGraph.withDependencies deps)
    reveal who ((eventOwner?_eq_actor setup.program reveal).symm.trans owned) publication output

/-- A supported graph outcome is reachable from its initial inputs. -/
theorem graph_play_reachable (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (scheduler : (setup.dataflowGraph.withDependencies deps).PublicScheduler)
    (profile : (setup.dataflowGraph.withDependencies deps).BehavioralProfile)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome)
    (supported : outcome ∈ (((setup.dataflowGraph.withDependencies deps).gameForm
      (setup.graphInputs deps) scheduler).play profile).support) :
    ∃ inputs, Config.Reachable inputs outcome.1 := by
  obtain ⟨initial, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
  have inRun : outcome.1 ∈ ((setup.dataflowGraph.withDependencies deps).runPolicies
      scheduler profile initial).support := by
    rw [← (setup.dataflowGraph.withDependencies deps).terminalOutcomes_map_val, PMF.support_map]
    exact ⟨outcome, member, rfl⟩
  exact ⟨initial,
    (setup.dataflowGraph.withDependencies deps).run_reachable initial _ outcome.1 inRun⟩

/-- The payoff `charged` leaves a disqualified player with a failed reveal at most its
disqualification utility, never exceeds `utility`, and equals it when no reveal fails. -/
structure ChargesFailures (setup : Setup (Player := Player) (L := L)) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (charged utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) : Prop where
  floor : ∀ outcome who, disqualifiedPayoff who ≤ utility outcome who
  le : ∀ outcome who, charged outcome who ≤ utility outcome who
  failed : ∀ terminal : Config Player L setup.program.terminalCtx, ∀ who ∈ terminal.disqualified,
    1 ≤ failedReveals setup.program who (publicOutcome setup.program terminal) →
      charged (setup.parameterOutcome parameter terminal) who ≤ disqualifiedPayoff who
  clean : ∀ terminal : Config Player L setup.program.terminalCtx,
    (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) →
      ∀ who, charged (setup.parameterOutcome parameter terminal) who =
        utility (setup.parameterOutcome parameter terminal) who
  bounded : ∀ who, ∃ bound, 0 ≤ bound ∧ ∀ outcome,
    |charged outcome who| ≤ bound ∧ |utility outcome who| ≤ bound

variable {Parameter : Type}

/-- Every graph continuation is bounded below by the disqualification utility. -/
theorem disqualifiedPayoff_le_graphPayoff (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility
      disqualifiedPayoff)
    (who : Player) (config : (setup.dataflowGraph.withDependencies deps).Config) :
    disqualifiedPayoff who ≤ setup.graphPayoff deps parameter utility disqualifiedPayoff who config
      :=
  setup.le_graphPayoff deps parameter utility disqualifiedPayoff who
    (fun outcome => charge.floor outcome who) config

/-- One failed reveal of a disqualified player bounds the charged payoff by the disqualification
utility. -/
theorem graphTerminalPayoff_le_disqualifiedPayoff_of_failed
    (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility
      disqualifiedPayoff)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome) (who : Player)
    (disqualified : who ∈ outcome.1.disqualified)
    (failed : 1 ≤ failedReveals setup.program who
      (publicOutcome setup.program (setup.graphSourceConfig deps outcome))) :
    setup.graphTerminalPayoff deps parameter charged outcome who ≤ disqualifiedPayoff who := by
  refine charge.failed (setup.graphSourceConfig deps outcome) who ?_ failed
  change who ∈ (rankedConfig (graph := (setup.dataflowGraph.withDependencies deps))
    outcome.1 outcome.2).disqualified
  rwa [disqualified_rankedConfig]

/-- With no disqualification or failed reveal in the terminal configuration, the charged payoff is
the fixed disqualification utility of the comparison utility. -/
theorem graphTerminalPayoff_eq_graphPayoff_of_clean (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility
      disqualifiedPayoff)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome) (who : Player)
    (active : who ∉ (setup.graphSourceConfig deps outcome).disqualified)
    (clean : ∀ other, failedReveals setup.program other
      (publicOutcome setup.program (setup.graphSourceConfig deps outcome)) = 0) :
    setup.graphTerminalPayoff deps parameter charged outcome who =
      setup.graphPayoff deps parameter utility disqualifiedPayoff who outcome.1 := by
  unfold graphPayoff
  rw [dite_eq_left outcome.2]
  exact (charge.clean (setup.graphSourceConfig deps outcome) clean who).trans
    (disqualificationUtility_of_not_disqualified setup.program disqualifiedPayoff utility
      (outcome := setup.parameterOutcome parameter (setup.graphSourceConfig deps outcome))
          active).symm

/-- On a reachable terminal configuration, the charged payoff is at most the fixed disqualification
payoff of the comparison utility. -/
theorem graphTerminalPayoff_le (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility
      disqualifiedPayoff)
    {inputs : (setup.dataflowGraph.withDependencies deps).Inputs}
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome)
    (reach : Config.Reachable inputs outcome.1) (who : Player) :
    setup.graphTerminalPayoff deps parameter charged outcome who ≤
      setup.graphPayoff deps parameter utility disqualifiedPayoff who outcome.1 := by
  by_cases disqualified : who ∈ outcome.1.disqualified
  · exact (setup.graphTerminalPayoff_le_disqualifiedPayoff_of_failed deps parameter charge outcome
      who
      disqualified
      (setup.failedReveals_pos_of_graph_disqualified deps reach outcome.2 disqualified)).trans
        (setup.disqualifiedPayoff_le_graphPayoff deps parameter charge who outcome.1)
  · have active : who ∉ (setup.graphSourceConfig deps outcome).disqualified := by
      change who ∉ (rankedConfig (graph := (setup.dataflowGraph.withDependencies deps))
        outcome.1 outcome.2).disqualified
      rw [disqualified_rankedConfig]
      exact disqualified
    unfold graphPayoff
    rw [dite_eq_left outcome.2]
    exact (charge.le _ who).trans_eq
      (disqualificationUtility_of_not_disqualified setup.program disqualifiedPayoff utility
        (outcome := setup.parameterOutcome parameter (setup.graphSourceConfig deps outcome))
          active).symm

/-- A bound on a utility bounds its configuration payoff, including unfinished states. -/
theorem graphConfigPayoff_abs_le (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (who : Player) {bound : ℝ}
    (nonnegative : 0 ≤ bound) (bounded : ∀ outcome, |utility outcome who| ≤ bound)
    (config : (setup.dataflowGraph.withDependencies deps).Config) :
    |setup.graphConfigPayoff deps parameter utility config who| ≤ bound := by
  unfold graphConfigPayoff
  split
  · exact bounded _
  · simpa only [abs_zero] using nonnegative

/-- The charged payoff has a uniform absolute bound, including unfinished states. -/
theorem graphConfigPayoff_abs_bound (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility
      disqualifiedPayoff)
    (who : Player) :
    ∃ bound, 0 ≤ bound ∧ ∀ config : (setup.dataflowGraph.withDependencies deps).Config,
      |setup.graphConfigPayoff deps parameter charged config who| ≤ bound := by
  obtain ⟨bound, nonnegative, bounded⟩ := charge.bounded who
  exact ⟨bound, nonnegative, setup.graphConfigPayoff_abs_le deps parameter charged who nonnegative
    fun outcome => (bounded outcome).1⟩

/-- The fixed disqualification utility has a uniform absolute bound, including unfinished states. -/
theorem graphPayoff_abs_bound (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility
      disqualifiedPayoff)
    (who : Player) :
    ∃ bound, 0 ≤ bound ∧ ∀ config : (setup.dataflowGraph.withDependencies deps).Config,
      |setup.graphPayoff deps parameter utility disqualifiedPayoff who config| ≤ bound := by
  obtain ⟨bound, nonnegative, bounded⟩ := charge.bounded who
  refine ⟨max bound |disqualifiedPayoff who|, nonnegative.trans (le_max_left _ _), ?_⟩
  intro config
  unfold graphPayoff disqualificationUtility
  split
  · split
    · exact le_max_right _ _
    · exact (bounded _).2.trans (le_max_left _ _)
  · exact le_max_right _ _

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem varValue_injective {kind : VarTy Player L} :
    Function.Injective (varValue (L := L) (kind := kind)) := by
  intro first last same
  cases kind <;> exact same

/-- Execution never changes the graph inputs. -/
private theorem reachable_inputs {graph : EventGraph Player L} {inputs : graph.Inputs}
    {config : graph.Config} (reach : Config.Reachable inputs config) : config.inputs = inputs := by
  induction reach with
  | initial => rfl
  | step _ _ _ _ _ supported kept =>
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
      exact kept

/-- A completed graph execution from an encoded initial state reads that state back. -/
theorem initialState_graphSourceConfig (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (initial : State L setup.context)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome)
    (reach : Config.Reachable (graph := setup.dataflowGraph.withDependencies deps)
      (setup.eventInputs initial) outcome.1) :
    initialState setup.program (setup.graphSourceConfig deps outcome).state = initial := by
  let ranked := rankedConfig (graph := setup.dataflowGraph.withDependencies deps) outcome.1
    outcome.2
  have inputs : outcome.1.inputs = setup.eventInputs initial := reachable_inputs reach
  obtain ⟨state, decoded, agrees⟩ := exists_decodeState_agrees (terminalRefs setup.program)
    ranked.store (fun field => ranked.store_available_of_terminal rfl field)
  have stateEq : (setup.graphSourceConfig deps outcome).state = state :=
    Option.some.inj ((Option.some_get _).trans decoded)
  have read : (ContextRefs.initial setup.context (outputLayout setup.program)).Agrees
      (initialState setup.program state) ranked.store :=
    terminalRefsWith_initial_agrees setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program)) (outputRef setup.program)
    ranked.store state agrees
  have start : (ContextRefs.initial setup.context (outputLayout setup.program)).Agrees
      initial ranked.store :=
    ContextRefs.initial_agrees (outputLayout setup.program) initial ranked.store
      (fun input => congrArg some (congrFun inputs input))
  rw [stateEq]
  funext name kind source
  exact varValue_injective (Option.some.inj ((read source).symm.trans (start source)))

end Vegas.SourceProgram.Setup
