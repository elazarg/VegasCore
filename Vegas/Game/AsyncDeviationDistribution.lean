module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphDeviation
public import Vegas.Compile.EventGraphSourcePath
public import Vegas.Pending.BoundaryPath
public import Vegas.Compile.OpeningSafety
public import Vegas.Game.SourceServiceFacts
public import Vegas.Game.SourceServiceSiteBridge
public import Vegas.Pending.EffectiveOpeningSimulation

@[expose] public section

/-! # Source readout of physical unilateral deviations -/

noncomputable section

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable
    (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)
    (delay bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    (contract : AsyncContract timeouts leaks (initialDistribution setup) horizon scheduler delay
      bound)
    (timely : AsyncTimely timeouts delay bound)
    (profile : BehavioralProfile setup.program)
    (who : Player)
    (effective : ∀ player, player ≠ who → (profile player).EffectiveDisclosures setup.program []
      (Revelations.initial setup.context))
    (deviation : (application setup timeouts leaks).Policy)

include contract timely effective

/-- One source policy matches both the completed graph configuration of the recovered
clients and the terminal source readout of their physical execution. -/
theorem sourceServiceClient_deviation_config_and_readout :
    let players := Function.update
      (serviceClientPolicy setup setup.informationDependencies timeouts.duration
        leaks bound turns (firstTurnTiming setup turns) profile) who deviation
    ∃ policy : BehavioralPolicy who setup.program,
      (((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
        players horizon).map (fun final => final.application.config) =
        (setup.initialDistribution.map setup.eventInputs).bind
          (setup.informationGraph.runPolicies setup.informationGraph.canonicalScheduler
            (compileEventProfile setup.program (Function.update profile who policy)))) ∧
      ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
        players horizon).map
          (fun final => sourceReadout setup timeouts leaks
            ((application setup timeouts leaks).finished final)) =
        (setup.run (Function.update profile who policy)).map some := by
  intro players
  dsimp only [players]
  rw [sourceServiceClientPolicy_deviation_roundsFrom scheduler bound turns
    (firstTurnTiming setup turns) profile who deviation horizon]
  let inputs : PMF setup.informationGraph.Inputs := setup.initialDistribution.map setup.eventInputs
  let reference : setup.informationGraph.BehavioralProfile :=
    compileEventProfile setup.program profile
  have safe : SafeForeignPublications (g := setup.informationGraph) inputs reference who := by
    intro event owner foreign payload binding checks outputEq codeEq node
      input present config reachable ready _ action chosen disclose
    obtain ⟨value, success⟩ :=
      compileEventProfile_supported_opening_succeeds input present config reachable
        event ready (effective owner foreign) (outputEq := outputEq) codeEq action chosen disclose
    simp [openingAccepted, node, success]
  have initialized :
      initialDistribution setup = inputs.map (EventGraphRuntime.State.initial
        (graph := setup.informationGraph)) :=
    serviceInitialDistribution_eq_inputs setup (deps := setup.informationDependencies)
  have inputContract : AsyncContract timeouts leaks (inputs.map EventGraphRuntime.State.initial)
      horizon scheduler delay bound := by
    rw [← initialized]
    exact contract
  obtain ⟨replacement, _, raw⟩ := safePublication_deviation_config_distribution
    (graph := setup.dataflowGraph) (turns := turns) timeouts leaks scheduler delay bound
    inputs reference inputContract timely who deviation safe
  rw [← initialized] at raw
  let translated := backtranslateEventPolicy setup.program who replacement
  let updated := Function.update reference who replacement
  let compiled := compileEventProfile setup.program (Function.update profile who translated)
  have runs (seed : setup.informationGraph.Inputs) :
      setup.informationGraph.runPolicies setup.informationGraph.canonicalScheduler updated seed =
        setup.informationGraph.runPolicies setup.informationGraph.canonicalScheduler
          compiled seed := by
    exact (canonical_deviation_runPolicies_distribution setup.program profile who replacement
      seed).symm
  have whole := raw.trans (bind_congr_on_support _ fun seed _ => runs seed)
  refine ⟨translated, whole, ?_⟩
  have gameLaw := setup.informationGraph.gameForm_play_map_val
    inputs setup.informationGraph.canonicalScheduler compiled
  have graph := sourceReadout_distribution_of_config_distribution setup timeouts leaks compiled
    (whole.trans gameLaw.symm)
  have source := congrArg (PMF.map some)
    (canonical_setup_distribution setup (Function.update profile who translated))
  exact graph.trans (by simpa only [PMF.map_comp, Function.comp_def, compiled] using source)

/-- One source deviation realizes the terminal readout and every decoded physical rank
against the recovered clients of the other players. -/
theorem sourceService_deviation_prefix_and_readout_distributions_eq [Fintype Player] :
    let players := Function.update
      (serviceClientPolicy setup setup.informationDependencies timeouts.duration
        leaks bound turns (firstTurnTiming setup turns) profile) who deviation
    let boundary := physicalPrefix (graph := setup.dataflowGraph) timeouts leaks scheduler
      players (setup.initialDistribution.map setup.eventInputs) horizon
    ∃ policy : BehavioralPolicy who setup.program,
      (∀ rank, rank ≤ eventCount setup.program →
        (boundary rank).map (fun execution => sourceServicePrefix? setup rank
          (EventGraph.Config.rankPrefix rank execution.application.config)) =
        (setup.initialDistribution.bind fun initial =>
          (fun law => law.bind (ProtocolState.behavioralStateStep setup.program
            (Function.update profile who policy)))^[rank]
            (PMF.pure (ProtocolState.entry setup.program (Config.initial initial)))).map some) ∧
      ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
        players horizon).map
          (fun final => sourceReadout setup timeouts leaks
            ((application setup timeouts leaks).finished final)) =
        (setup.run (Function.update profile who policy)).map some := by
  intro players boundary
  obtain ⟨policy, graphLaw, terminal⟩ :=
    sourceServiceClient_deviation_config_and_readout setup timeouts leaks horizon scheduler delay
      bound turns contract timely profile who effective deviation
  let inputs := setup.initialDistribution.map setup.eventInputs
  have initialized := serviceInitialDistribution_eq_inputs setup
    (deps := setup.informationDependencies)
  change ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
    players horizon).map _ = _ at graphLaw
  have completes := contract.completes
  unfold initialDistribution at completes graphLaw
  rw [initialized] at completes graphLaw
  refine ⟨policy, ?_, terminal⟩
  intro rank bounded
  let decode := sourceServicePrefix? setup rank
  have marginal := physicalPrefix_config_marginal (graph := setup.dataflowGraph) timeouts leaks
    scheduler players inputs horizon rank bounded completes
  rw [graphLaw, PMF.map_bind] at marginal
  simp_rw [runPolicies_rankPrefix (graph := setup.informationGraph) _ _ rank bounded] at marginal
  have decoded := (congrArg (PMF.map decode) marginal).trans
    (compileEventProfile_initial_prefix_distribution setup (Function.update profile who policy)
      rank bounded)
  simpa only [PMF.map_comp, Function.comp_def, boundary, inputs, decode] using decoded

/-- A unilateral ledger deviation has one source replacement matching the joint law of
every bounded list of successive decoded protocol states and the terminal source readout. -/
theorem sourceService_deviation_path_and_readout [Fintype Player] {Obs : Type*} :
    let players := Function.update
      (serviceClientPolicy setup setup.informationDependencies timeouts.duration
        leaks bound turns (firstTurnTiming setup turns) profile) who deviation
    ∃ policy : BehavioralPolicy who setup.program,
      (∀ count, count ≤ eventCount setup.program →
        ∀ read : Nat → Option (ProtocolState setup.program) → Obs,
        boundaryPath (graph := setup.dataflowGraph) timeouts leaks scheduler players
          (setup.initialDistribution.map setup.eventInputs) horizon count
          (fun i cfg => read i (sourceServicePrefix? setup i cfg))
          = setup.initialDistribution.bind fun initial =>
              observedPath (fun _ => ProtocolState.behavioralStateStep setup.program
                (Function.update profile who policy)) (fun i p => read i (some p)) 0 count
                (ProtocolState.entry setup.program (Config.initial initial))) ∧
      ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
        players horizon).map
          (fun final => sourceReadout setup timeouts leaks
            ((application setup timeouts leaks).finished final)) =
        (setup.run (Function.update profile who policy)).map some := by
  intro players
  obtain ⟨policy, graphLaw, terminal⟩ :=
    sourceServiceClient_deviation_config_and_readout setup timeouts leaks horizon scheduler delay
      bound turns contract timely profile who effective deviation
  have initialized := serviceInitialDistribution_eq_inputs setup
    (deps := setup.informationDependencies)
  change ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
    players horizon).map _ = _ at graphLaw
  have completes := contract.completes
  unfold initialDistribution at completes graphLaw
  rw [initialized] at completes graphLaw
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

/-- Against first-turn clients, every physical policy of one player has exactly
the terminal source-configuration law of one behavioral source deviation. -/
theorem sourceService_deviation_readout_distribution_eq :
    ∃ policy : BehavioralPolicy who setup.program,
      ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
        (Function.update (serviceTurnPolicy setup setup.informationDependencies timeouts.duration
          leaks bound turns
          (firstTurnTiming setup turns) profile) who deviation) horizon).map
          (fun final => sourceReadout setup timeouts leaks
            ((application setup timeouts leaks).finished final)) =
        (setup.run (Function.update profile who policy)).map some := by
  obtain ⟨policy, _, terminal⟩ :=
    sourceServiceClient_deviation_config_and_readout setup timeouts leaks horizon scheduler delay
      bound turns contract timely profile who effective deviation
  rw [sourceServiceClientPolicy_deviation_roundsFrom scheduler bound turns
    (firstTurnTiming setup turns) profile who deviation horizon] at terminal
  exact ⟨policy, terminal⟩

end Vegas
