module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.GraphPayoff
public import GameTheory.Math.Probability.Bounds
public import Vegas.Compile.BindingReveal
public import Vegas.Compile.RevealFailureReadout
public import Vegas.Compile.EventGraphParameterReadout

@[expose] public section

/-! # Charged payoffs for compiled graphs

Every defaulted player in a reachable terminal configuration has failed a reveal.
A payoff charges failures when a failed reveal leaves its player at most a fixed
exit value, and otherwise nobody receives more than under a comparison utility.
Such a payoff is bounded by the fixed-exit payoff of the comparison utility on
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

/-- The total payoff reader depends only on the cut, store and per-event records. -/
theorem graphConfigPayoff_congr
    (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    {left right : (setup.dataflowGraph.withDependencies deps).Config}
    (same : runKey left = runKey right) :
    setup.graphConfigPayoff deps parameter utility left =
      setup.graphConfigPayoff deps parameter utility right := by
  let G := setup.dataflowGraph.withDependencies deps
  have cuts : left.cut = right.cut := congrArg Prod.fst same
  by_cases terminal : left.cut.Terminal
  · have rightTerminal : right.cut.Terminal := cuts ▸ terminal
    rw [setup.graphConfigPayoff_terminal deps parameter utility left terminal,
      setup.graphConfigPayoff_terminal deps parameter utility right rightTerminal]
    unfold graphTerminalPayoff
    have outcomes : (⟨rankedConfig (graph := G) left terminal,
        rankedConfig_terminal (graph := G) left terminal⟩ :
        setup.informationGraph.gameSignature.Outcome) =
        ⟨rankedConfig (graph := G) right rightTerminal,
          rankedConfig_terminal (graph := G) right rightTerminal⟩ :=
      Subtype.ext (rankedConfig_congr same terminal rightTerminal)
    exact congrArg (fun outcome => utility (setup.eventParameterOutcome parameter outcome)) outcomes
  · have rightNotTerminal : ¬ right.cut.Terminal := by rw [← cuts]; exact terminal
    funext who
    have leftZero : setup.graphConfigPayoff deps parameter utility left who = 0 :=
      dite_eq_right terminal
    have rightZero : setup.graphConfigPayoff deps parameter utility right who = 0 :=
      dite_eq_right rightNotTerminal
    exact leftZero.trans rightZero.symm

/-- Erasing decisions of defaulted players leaves every payoff unchanged. -/
theorem graphConfigPayoff_erase
    (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (config : (setup.dataflowGraph.withDependencies deps).Config) :
    setup.graphConfigPayoff deps parameter utility config.erase =
      setup.graphConfigPayoff deps parameter utility config := by
  let G := setup.dataflowGraph.withDependencies deps
  have defaultsEq : EventCompletion.defaults (rankedHistory config.erase) =
      EventCompletion.defaults (rankedHistory config) := by
    rw [rankedHistory_erase]
    unfold EventCompletion.defaults
    simp only [List.map_map, Function.comp_def, eraseCompletion_defaultEvent]
  by_cases terminal : config.cut.Terminal
  · rw [setup.graphConfigPayoff_terminal deps parameter utility config.erase
      terminal, setup.graphConfigPayoff_terminal deps parameter utility config
        terminal]
    unfold graphTerminalPayoff
    let first := terminalConfig setup.program
      ⟨rankedConfig (graph := G) config.erase terminal,
        rankedConfig_terminal (graph := G) config.erase terminal⟩
    let last := terminalConfig setup.program
      ⟨rankedConfig (graph := G) config terminal,
        rankedConfig_terminal (graph := G) config terminal⟩
    have states : first.state = last.state := rfl
    have defaults : first.defaults = last.defaults := defaultsEq
    have outcomes : setup.parameterOutcome parameter first =
        setup.parameterOutcome parameter last := by
      unfold parameterOutcome publicOutcome
      rw [states, defaults]
    exact congrArg utility outcomes
  · funext who
    have erasedZero : setup.graphConfigPayoff deps parameter utility
        config.erase who = 0 := dite_eq_right terminal
    have originalZero : setup.graphConfigPayoff deps parameter utility config
        who = 0 := dite_eq_right terminal
    exact erasedZero.trans originalZero.symm

/-- A defaulted player of a reachable graph terminal configuration has
failed a reveal in the source-order readout. -/
theorem failedReveals_pos_of_graph_defaulted (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    {inputs : (setup.dataflowGraph.withDependencies deps).Inputs}
    {config : (setup.dataflowGraph.withDependencies deps).Config}
    (reach : Config.Reachable inputs config) (terminal : config.cut.Terminal) {who : Player}
    (defaulted : who ∈ config.defaulted) :
    1 ≤ failedReveals setup.program who (publicOutcome setup.program
      (terminalConfig setup.program
        ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) config terminal,
          rankedConfig_terminal
            (graph := (setup.dataflowGraph.withDependencies deps)) config terminal⟩)) := by
  obtain ⟨reveal, actor, publication, failed⟩ := failed_publication_of_defaulted
    (graph := (setup.dataflowGraph.withDependencies deps))
    (toInformationGraph_bindingsRevealed setup.program) reach terminal defaulted
  exact failedReveals_pos_of_failed_output setup.program _ reveal who publication
    ((eventOwner?_eq_actor setup.program reveal).trans actor) failed

/-- A player with a failed reveal in the readout of a reachable graph terminal configuration
has defaulted. -/
theorem graph_defaulted_of_failedReveals (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    {inputs : (setup.dataflowGraph.withDependencies deps).Inputs}
    {config : (setup.dataflowGraph.withDependencies deps).Config}
    (reach : Config.Reachable inputs config) (terminal : config.cut.Terminal) {who : Player}
    (failed : 1 ≤ failedReveals setup.program who (publicOutcome setup.program
      (setup.graphReadout deps ⟨config, terminal⟩))) :
    who ∈ config.defaulted := by
  obtain ⟨reveal, publication, owned, output⟩ := exists_failed_output_of_failedReveals
    setup.program ⟨rankedConfig (graph := (setup.dataflowGraph.withDependencies deps)) config
      terminal, rankedConfig_terminal
        (graph := (setup.dataflowGraph.withDependencies deps)) config terminal⟩ who failed
  exact reach.defaulted_of_failed_publication (graph := setup.dataflowGraph.withDependencies deps)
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

/-- The payoff `charged` leaves a defaulted player with a failed reveal at most its exit value,
never exceeds `utility`, and equals it when no reveal fails. -/
structure ChargesFailures (setup : Setup (Player := Player) (L := L)) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (charged utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excluded : Player → ℝ) : Prop where
  floor : ∀ outcome who, excluded who ≤ utility outcome who
  le : ∀ outcome who, charged outcome who ≤ utility outcome who
  failed : ∀ terminal : Config Player L setup.program.terminalCtx, ∀ who ∈ terminal.defaulted,
    1 ≤ failedReveals setup.program who (publicOutcome setup.program terminal) →
      charged (setup.parameterOutcome parameter terminal) who ≤ excluded who
  clean : ∀ terminal : Config Player L setup.program.terminalCtx,
    (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) →
      ∀ who, charged (setup.parameterOutcome parameter terminal) who =
        utility (setup.parameterOutcome parameter terminal) who
  bounded : ∀ who, ∃ bound, 0 ≤ bound ∧ ∀ outcome,
    |charged outcome who| ≤ bound ∧ |utility outcome who| ≤ bound

variable {Parameter : Type}

/-- Every fixed-exit graph continuation is bounded below by the exit value. -/
theorem excluded_le_graphPayoff (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {excluded : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility excluded)
    (who : Player) (config : (setup.dataflowGraph.withDependencies deps).Config) :
    excluded who ≤ setup.graphPayoff deps parameter utility excluded who config :=
  setup.le_graphPayoff deps parameter utility excluded who
    (fun outcome => charge.floor outcome who) config

/-- One failed reveal of a defaulted player bounds the charged payoff by the exit value. -/
theorem graphTerminalPayoff_le_excluded_of_failed (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {excluded : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility excluded)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome) (who : Player)
    (defaulted : who ∈ outcome.1.defaulted)
    (failed : 1 ≤ failedReveals setup.program who
      (publicOutcome setup.program (setup.graphReadout deps outcome))) :
    setup.graphTerminalPayoff deps parameter charged outcome who ≤ excluded who := by
  refine charge.failed (setup.graphReadout deps outcome) who ?_ failed
  change who ∈ (rankedConfig (graph := (setup.dataflowGraph.withDependencies deps))
    outcome.1 outcome.2).defaulted
  rwa [defaulted_rankedConfig]

/-- With no default or failed reveal in the source readout, the charged payoff is the
fixed-exit payoff of the comparison utility. -/
theorem graphTerminalPayoff_eq_graphPayoff_of_clean (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {excluded : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility excluded)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome) (who : Player)
    (active : who ∉ (setup.graphReadout deps outcome).defaulted)
    (clean : ∀ other, failedReveals setup.program other
      (publicOutcome setup.program (setup.graphReadout deps outcome)) = 0) :
    setup.graphTerminalPayoff deps parameter charged outcome who =
      setup.graphPayoff deps parameter utility excluded who outcome.1 := by
  unfold graphPayoff
  rw [dite_eq_left outcome.2]
  exact (charge.clean (setup.graphReadout deps outcome) clean who).trans
    (exclusionUtility_of_not_defaulted setup.program excluded utility
      (outcome := setup.parameterOutcome parameter (setup.graphReadout deps outcome)) active).symm

/-- On a reachable terminal configuration, the charged payoff is at most the fixed-exit
payoff of the comparison utility. -/
theorem graphTerminalPayoff_le (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {excluded : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility excluded)
    {inputs : (setup.dataflowGraph.withDependencies deps).Inputs}
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome)
    (reach : Config.Reachable inputs outcome.1) (who : Player) :
    setup.graphTerminalPayoff deps parameter charged outcome who ≤
      setup.graphPayoff deps parameter utility excluded who outcome.1 := by
  by_cases defaulted : who ∈ outcome.1.defaulted
  · exact (setup.graphTerminalPayoff_le_excluded_of_failed deps parameter charge outcome who
      defaulted
      (setup.failedReveals_pos_of_graph_defaulted deps reach outcome.2 defaulted)).trans
        (setup.excluded_le_graphPayoff deps parameter charge who outcome.1)
  · have active : who ∉ (setup.graphReadout deps outcome).defaulted := by
      change who ∉ (rankedConfig (graph := (setup.dataflowGraph.withDependencies deps))
        outcome.1 outcome.2).defaulted
      rw [defaulted_rankedConfig]
      exact defaulted
    unfold graphPayoff
    rw [dite_eq_left outcome.2]
    exact (charge.le _ who).trans_eq
      (exclusionUtility_of_not_defaulted setup.program excluded utility
        (outcome := setup.parameterOutcome parameter (setup.graphReadout deps outcome))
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
    {excluded : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility excluded)
    (who : Player) :
    ∃ bound, 0 ≤ bound ∧ ∀ config : (setup.dataflowGraph.withDependencies deps).Config,
      |setup.graphConfigPayoff deps parameter charged config who| ≤ bound := by
  obtain ⟨bound, nonnegative, bounded⟩ := charge.bounded who
  exact ⟨bound, nonnegative, setup.graphConfigPayoff_abs_le deps parameter charged who nonnegative
    fun outcome => (bounded outcome).1⟩

/-- The fixed-exit payoff has a uniform absolute bound, including unfinished states. -/
theorem graphPayoff_abs_bound (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (parameter : State L setup.context → Parameter)
    {charged utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {excluded : Player → ℝ} (charge : setup.ChargesFailures parameter charged utility excluded)
    (who : Player) :
    ∃ bound, 0 ≤ bound ∧ ∀ config : (setup.dataflowGraph.withDependencies deps).Config,
      |setup.graphPayoff deps parameter utility excluded who config| ≤ bound := by
  obtain ⟨bound, nonnegative, bounded⟩ := charge.bounded who
  refine ⟨max bound |excluded who|, nonnegative.trans (le_max_left _ _), ?_⟩
  intro config
  unfold graphPayoff exclusionUtility
  split
  · split
    · exact le_max_right _ _
    · exact (bounded _).2.trans (le_max_left _ _)
  · exact le_max_right _ _

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem cellValue_injective {cell : CellTy Player L} :
    Function.Injective (cellValue (L := L) (cell := cell)) := by
  intro first last same
  cases cell <;> exact same

/-- Execution never changes the graph inputs. -/
private theorem reachable_inputs {graph : EventGraph Player L} {inputs : graph.Inputs}
    {config : graph.Config} (reach : Config.Reachable inputs config) : config.inputs = inputs := by
  induction reach with
  | initial => rfl
  | step _ _ _ _ _ supported kept =>
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
      exact kept

/-- A completed graph execution from an encoded initial state reads that state back. -/
theorem initialState_graphReadout (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (initial : State L setup.context)
    (outcome : (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome)
    (reach : Config.Reachable (graph := setup.dataflowGraph.withDependencies deps)
      (setup.eventInputs initial) outcome.1) :
    initialState setup.program (setup.graphReadout deps outcome).state = initial := by
  let ranked := rankedConfig (graph := setup.dataflowGraph.withDependencies deps) outcome.1
    outcome.2
  have inputs : outcome.1.inputs = setup.eventInputs initial := reachable_inputs reach
  obtain ⟨state, decoded, agrees⟩ := exists_decodeState_agrees (terminalRefs setup.program)
    ranked.store (fun field => ranked.store_available_of_terminal rfl field)
  have stateEq : (setup.graphReadout deps outcome).state = state :=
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
  funext name cell source
  exact cellValue_injective (Option.some.inj ((read source).symm.trans (start source)))

end Vegas.SourceProgram.Setup
