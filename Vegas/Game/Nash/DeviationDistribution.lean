module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Correctness.Deviation
public import Vegas.Compile.Point.Path
public import Vegas.Ledger.ProgramOrder.BoundaryPath
public import Vegas.Compile.Point.OpeningSafety
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Game.Ledger.Basic
public import Vegas.Game.Ledger.Continuation
public import Vegas.Ledger.ProgramOrder.Deviation
public import Vegas.Game.Ledger.TurnPolicy

@[expose] public section

/-! # Source terminal configuration of ledger unilateral deviations -/

noncomputable section

namespace Vegas

open SourceProgram EventGraph Ledger Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable
    (setup : Setup (Player := Player) (L := L))
    (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    (horizon : Nat) (builder : (application setup deadlines leaks).Builder)
    (delay bound : setup.programOrderGraph.EventId → Nat) (turns : Nat)
    (timely : TimelyBuilder deadlines leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (profile : BehavioralProfile setup.program)
    (who : Player)
    (effective : ∀ player, player ≠ who → (profile player).EffectiveAttempts setup.program []
      (Revelations.initial setup.context))
    (deviation : (application setup deadlines leaks).Policy)

include timely meets effective

/-- One source policy matches both the completed graph configuration that a deviation from the
compiled clients reaches and the terminal configuration of their ledger execution. -/
theorem compiledClient_deviation_config_and_finalState :
    let players := Function.update
      (compiledClient setup setup.programOrderDependencies deadlines.duration
        leaks bound turns firstTurnTiming profile) who deviation
    ∃ policy : BehavioralPolicy who setup.program,
      (((application setup deadlines leaks).roundsFrom (initialDistribution setup) builder
        players horizon).map (fun final => final.application.config) =
        (setup.initialDistribution.map setup.eventInputs).bind
          (setup.programOrderGraph.runPolicies setup.programOrderGraph.canonicalScheduler
            (compileEventProfile setup.program (Function.update profile who policy)))) ∧
      ((application setup deadlines leaks).roundsFrom (initialDistribution setup) builder
        players horizon).map
          (fun final => sourceConfig? setup deadlines leaks
            ((application setup deadlines leaks).finished final)) =
        (setup.run (Function.update profile who policy)).map some := by
  intro players
  dsimp only [players]
  let inputs : PMF setup.programOrderGraph.Inputs := setup.initialDistribution.map setup.eventInputs
  let reference : setup.programOrderGraph.BehavioralProfile :=
    compileEventProfile setup.program profile
  have safe : SafeForeignPublications (g := setup.programOrderGraph) inputs reference who := by
    intro event owner foreign owned input present config reachable ready _ action chosen
    unfold AcceptedAction
    cases node : nodeView setup.programOrderGraph event with
    | sample => trivial
    | bind => trivial
    | resolve actor payload binding checks outputEq codeEq =>
        obtain rfl := Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
        intro opens
        obtain ⟨value, success⟩ :=
          compileEventProfile_supported_opening_succeeds input present config reachable
            event ready (effective actor foreign) (outputEq := outputEq) codeEq action chosen opens
        simp [openingAccepted, node, success]
  have inputContract : TimelyBuilder deadlines leaks (inputs.map Ledger.State.initial)
      horizon builder delay bound := by
    exact timely
  obtain ⟨replacement, _, raw⟩ := safePublication_deviation_config_distribution
    (graph := setup.dataflowGraph) (turns := turns) deadlines leaks builder delay bound
    inputs reference inputContract meets who deviation safe
  let translated := backtranslateEventPolicy setup.program who replacement
  let updated := Function.update reference who replacement
  let compiled := compileEventProfile setup.program (Function.update profile who translated)
  have runs (seed : setup.programOrderGraph.Inputs) :
      setup.programOrderGraph.runPolicies setup.programOrderGraph.canonicalScheduler updated seed =
        setup.programOrderGraph.runPolicies setup.programOrderGraph.canonicalScheduler
          compiled seed := by
    exact (canonical_deviation_runPolicies_distribution setup.program profile who replacement
      seed).symm
  have whole := raw.trans (bind_congr_on_support _ fun seed _ => runs seed)
  refine ⟨translated, whole, ?_⟩
  have gameLaw := setup.programOrderGraph.gameForm_play_map_val
    inputs setup.programOrderGraph.canonicalScheduler compiled
  have graph := sourceConfig?_distribution_of_config_distribution setup deadlines leaks compiled
    (whole.trans gameLaw.symm)
  have source := congrArg (PMF.map some)
    (canonical_setup_distribution setup (Function.update profile who translated))
  exact graph.trans (by simpa only [PMF.map_comp, Function.comp_def, compiled] using source)

/-- One source deviation realizes the terminal configuration and every decoded ledger rank
against the clients of the other players. -/
theorem deviation_prefix_and_finalState_distributions_eq [Fintype Player] :
    let players := Function.update
      (compiledClient setup setup.programOrderDependencies deadlines.duration
        leaks bound turns firstTurnTiming profile) who deviation
    let boundary := ledgerPrefix (graph := setup.dataflowGraph) deadlines leaks builder
      players (setup.initialDistribution.map setup.eventInputs) horizon
    ∃ policy : BehavioralPolicy who setup.program,
      (∀ rank, rank ≤ eventCount setup.program →
        (boundary rank).map (fun execution => orderedPrefix? setup rank
          (EventGraph.Config.rankPrefix rank execution.application.config)) =
        (setup.initialDistribution.bind fun initial =>
          (fun law => law.bind (ProtocolState.behavioralStateStep setup.program
            (Function.update profile who policy)))^[rank]
            (PMF.pure (ProtocolState.entry setup.program (Config.initial initial)))).map some) ∧
      ((application setup deadlines leaks).roundsFrom (initialDistribution setup) builder
        players horizon).map
          (fun final => sourceConfig? setup deadlines leaks
            ((application setup deadlines leaks).finished final)) =
        (setup.run (Function.update profile who policy)).map some := by
  intro players boundary
  obtain ⟨policy, graphLaw, terminal⟩ :=
    compiledClient_deviation_config_and_finalState setup deadlines leaks horizon builder delay
      bound turns timely meets profile who effective deviation
  let inputs := setup.initialDistribution.map setup.eventInputs
  change ((reactiveApplication deadlines leaks).roundsFrom ((setup.initialDistribution.map
    setup.eventInputs).map State.initial) builder players horizon).map _ = _ at graphLaw
  have completes := timely.completes
  refine ⟨policy, ?_, terminal⟩
  intro rank bounded
  let decode := orderedPrefix? setup rank
  have marginal := ledgerPrefix_config_marginal (graph := setup.dataflowGraph) deadlines leaks
    builder players inputs horizon rank bounded completes
  rw [graphLaw, PMF.map_bind] at marginal
  simp_rw [runPolicies_rankPrefix (graph := setup.programOrderGraph) _ _ rank bounded] at marginal
  have decoded := (congrArg (PMF.map decode) marginal).trans
    (compileEventProfile_initial_prefix_distribution setup (Function.update profile who policy)
      rank bounded)
  simpa only [PMF.map_comp, Function.comp_def, boundary, inputs, decode] using decoded

/-- A unilateral ledger deviation has one source replacement matching the joint law of
every bounded list of successive decoded protocol states and the terminal configuration. -/
theorem deviation_path_and_finalState [Fintype Player] {Obs : Type*} :
    let players := Function.update
      (compiledClient setup setup.programOrderDependencies deadlines.duration
        leaks bound turns firstTurnTiming profile) who deviation
    ∃ policy : BehavioralPolicy who setup.program,
      (∀ count, count ≤ eventCount setup.program →
        ∀ read : Nat → Option (ProtocolState setup.program) → Obs,
        boundaryPath (graph := setup.dataflowGraph) deadlines leaks builder players
          (setup.initialDistribution.map setup.eventInputs) horizon count
          (fun i cfg => read i (orderedPrefix? setup i cfg))
          = setup.initialDistribution.bind fun initial =>
              observedPath (fun _ => ProtocolState.behavioralStateStep setup.program
                (Function.update profile who policy)) (fun i p => read i (some p)) 0 count
                (ProtocolState.entry setup.program (Config.initial initial))) ∧
      ((application setup deadlines leaks).roundsFrom (initialDistribution setup) builder
        players horizon).map
          (fun final => sourceConfig? setup deadlines leaks
            ((application setup deadlines leaks).finished final)) =
        (setup.run (Function.update profile who policy)).map some := by
  intro players
  obtain ⟨policy, graphLaw, terminal⟩ :=
    compiledClient_deviation_config_and_finalState setup deadlines leaks horizon builder delay
      bound turns timely meets profile who effective deviation
  change ((reactiveApplication deadlines leaks).roundsFrom ((setup.initialDistribution.map
    setup.eventInputs).map State.initial) builder players horizon).map _ = _ at graphLaw
  have completes := timely.completes
  refine ⟨policy, ?_, terminal⟩
  intro count bounded read
  rw [boundaryPath_eq_map _ _ _ _ _ _ _ bounded _ completes, graphLaw, PMF.bind_map, PMF.map_bind]
  apply bind_congr_on_support _
  intro initial _
  let residual := SourceResidual.initial setup (Function.update profile who policy) initial
  have law := residual.runPlan_path_distribution count (eventCount setup.program - count)
      (by simpa only [Nat.zero_add] using bounded) read
  rw [Nat.add_sub_of_le bounded] at law
  exact law

end Vegas
