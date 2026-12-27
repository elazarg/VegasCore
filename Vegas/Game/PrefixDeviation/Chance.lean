module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.RunKey
public import GameTheory.Math.Probability.ConditionalObservation
public import Vegas.Pending.SampleReadout
public import Vegas.Game.PrefixDeviation.Boundary
public import Vegas.Pending.FocalTraffic
public import Vegas.Pending.FocalPhase
public import Vegas.Game.SourceStateKernel
public import Vegas.Pending.ChanceContinuation

@[expose] public section

/-! # The comparison at a random draw, and at the end of the program -/

noncomputable section

namespace Vegas

open SourceProgram EventGraph Interaction GameTheory.Math.Probability EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

private theorem native_chance_clear_endpoint
    {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
    {duration : (serviceGraph setup deps).EventId → Nat}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (players : Player → (serviceApplication setup deps duration leaks).Policy)
    (event : (serviceGraph setup deps).EventId)
    (ownerless : (serviceGraph setup deps).actor? event = none)
    (solitary : (serviceGraph setup deps).Solitary event)
    (count rank : Nat) (before after : (serviceApplication setup deps duration leaks).Execution)
    (ordered : before.application.config.cut.IsPrefix rank) (atRank : event.val = rank)
    (clear : before.application.config.defaulted = ∅)
    (reached : after ∈ ((serviceApplication setup deps duration leaks).runUntil scheduler players
      (fun current => event ∈ current.application.config.cut.completed) count before).support)
    (completed : event ∈ after.application.config.cut.completed) :
    after.application.config.defaulted = ∅ ∧
      after.application.config.cut.IsPrefix (rank + 1) ∧
      ∃ ready : before.application.config.cut.Ready event, ∃ action,
        after.application.config ∈ (before.application.config.step event ready action).support := by
  have ready : before.application.config.cut.Ready event := by
    have orderedBefore := ordered
    rw [← atRank] at orderedBefore
    exact orderedBefore.ready event.isLt
  have quiescent (query : (serviceGraph setup deps).EventId) :
      ¬ before.application.AutomaticReady query := by
    intro automatic
    obtain ⟨owner, _, defaulted⟩ := automatic.owned
    simp only [clear, Finset.notMem_empty] at defaulted
  obtain ⟨action, native, primary, drained⟩ := runUntil_completed_primary_drain
    (serviceTimeouts setup deps duration) leaks scheduler players event count before after ready
    (fun query queryReady => solitary _ queryReady ready) quiescent reached completed
  have primaryClear : native.config.defaulted = ∅ := by
    unfold EventGraph.Config.step at primary
    obtain ⟨value, _sampled, recorded⟩ := (PMF.mem_support_map_iff _ _ _).mp primary
    rw [← recorded]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro who defaulted
    have original := (mem_defaulted_complete_of_actor_ne before.application.config event ready
      action value who (by rw [ownerless]; intro impossible; cases impossible)).mp defaulted
    simp only [clear, Finset.notMem_empty] at original
  have configEq : after.application.config = native.config := by
    rw [drained, native.drain_eq_of_empty primaryClear]
  refine ⟨configEq ▸ primaryClear, ?_, ready, action, configEq ▸ primary⟩
  have orderedAfter := ordered.complete_at event ready atRank
  unfold EventGraph.Config.step at primary
  obtain ⟨value, _sampled, recorded⟩ := (PMF.mem_support_map_iff _ _ _).mp primary
  rw [configEq, ← recorded]
  exact orderedAfter

private theorem native_chance_completionBoundary
    {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
    {duration : (serviceGraph setup deps).EventId → Nat}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}
    {horizon : Nat} (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (players : Player → (serviceApplication setup deps duration leaks).Policy)
    (event : (serviceGraph setup deps).EventId)
    (ownerless : (serviceGraph setup deps).actor? event = none)
    (solitary : (serviceGraph setup deps).Solitary event)
    (before after : (serviceApplication setup deps duration leaks).Execution)
    (boundary : PrefixBoundary (serviceInitialDistribution setup deps) scheduler players event.val
      before)
    (budget : before.environmentRecall.length ≤ horizon)
    (clear : before.application.config.defaulted = ∅)
    (reached : after ∈ ((serviceApplication setup deps duration leaks).runUntilHorizon scheduler
      players (fun current => event ∈ current.application.config.cut.completed) horizon
      before).support)
    (completed : event ∈ after.application.config.cut.completed) :
    PrefixBoundary (serviceInitialDistribution setup deps) scheduler players (event.val + 1) after ∧
      after.environmentRecall.length ≤ horizon ∧ after.application.config.defaulted = ∅ := by
  let G := serviceGraph setup deps
  let app := serviceApplication setup deps duration leaks
  obtain ⟨supported, bounded⟩ := runUntilHorizon_bounded boundary.supported budget reached
  obtain ⟨afterClear, afterOrdered, _⟩ := native_chance_clear_endpoint scheduler players event
    ownerless solitary (horizon - before.environmentRecall.length) event.val before after
    boundary.ordered rfl clear reached completed
  have shaped : BlockShaped (graph := G) event.val (event.val + 1) := by
    intro config inside unfinished query queryReady
    have pending : event ∉ config.cut.completed := by
      intro done
      apply unfinished
      intro other early
      by_cases prior : other.val < event.val
      · exact inside.1 other prior
      · have same : other = event := Fin.ext (by omega)
        exact same ▸ done
    have ready : config.cut.Ready event :=
      ⟨pending, fun prior predecessor => inside.1 prior (G.order.predecessor_lt predecessor)⟩
    have same := solitary _ queryReady ready
    subst query
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  have inside : InBlock event.val (event.val + 1) before.application.config :=
    ⟨fun query prior => (boundary.ordered.2 query).mpr prior,
      fun query late done => Nat.not_lt.mpr (by omega) ((boundary.ordered.2 query).mp done)⟩
  have untouched := blockRun_untouched shaped scheduler players
    (fun current => event ∈ current.application.config.cut.completed)
    (fun _ done => done event (Nat.lt_succ_self _))
    (horizon - before.environmentRecall.length) before after inside
    (fun query late => boundary.untouched query (by omega)) reached
  exact ⟨⟨supported, afterOrdered, untouched⟩, bounded, afterClear⟩

namespace ClientDeviation

variable {setup : Setup (Player := Player) (L := L)} {Parameter : Type}
  {D : ClientDeviation setup Parameter} {Γ : SourceCtx Player L} {names : Finset VarId}
  {rank : Nat}

/-- While a value is drawn, the deviating client learns the value and nothing else about the
state of the program. -/
private theorem sample_traffic {name : VarId} {payload : L.Ty}
    {fresh : name ∉ Γ.map Prod.fst} {distribution : L.DistExpr (SourcePublicCtx L Γ) payload}
    {next : SourceProgram Player L ((name, .publicData payload) :: Γ) names}
    (point : ProgramPoint setup D.profile (.sample name fresh distribution next) rank)
    (ownerless : D.graph.actor? point.event = none)
    (alone : ∀ (cut : D.graph.order.Cut) (other : D.graph.EventId),
      cut.Ready point.event → cut.Ready other → other = point.event)
    (prior : PMF (D.Run Γ)) (informed : TrafficFromView prior)
    (ready : ∀ run ∈ prior.support, run.execution.application.config.cut.Ready point.event)
    (pick : _ → L.Val payload)
    (sampled : ∀ run ∈ prior.support,
      ((run.runUntil (D.Done point.event)).map fun final => pick (D.traffic final)) =
          L.evalDist distribution (sourcePublicEnv run.source.state)) :
    ∃ noise : DecisionView D.focal ((name, .publicData payload) :: Γ) → PMF _,
      (prior.bind fun run =>
        (run.runUntil (D.Done point.event)).map fun final =>
           (point.sampleNext (pick (D.traffic final)) run.hidden, D.traffic final)) =
      ((prior.map Run.hidden).bind fun hidden =>
        (L.evalDist distribution (sourcePublicEnv hidden.1.state)).map fun value =>
          point.sampleNext value hidden).bind fun hidden =>
            (noise (hidden.1.view D.focal)).map fun traffic => (hidden, traffic) := by
  obtain ⟨noise, factor⟩ := informed
  let phase := fun run : D.Run Γ => (run.runUntil (D.Done point.event)).map D.traffic
  have focalPhase (run : D.Run Γ) (supported : run ∈ prior.support) : phase run =
      (D.app.runUntilHorizon D.scheduler
        (focalPlayers D.timeouts D.leaks D.focal D.deviation)
        (D.Done point.event) D.horizon run.execution).map D.traffic :=
    congrArg (PMF.map D.traffic) (runUntil_reference_focal D.scheduler D.bound D.turns
      firstTurnTiming (effectiveOpening (D.graph.prefixProfile run.members))
      D.focal D.deviation point.event (Or.inl ownerless) alone _ run.execution
      (fun _ => ready run supported))
  obtain ⟨channel, joint⟩ := exists_updated_observation_kernel_of_readout prior
    Run.hidden (fun run => D.traffic run.execution) (fun hidden => hidden.1.view D.focal)
    noise factor (fun _ => PMF.pure ()) (fun hidden _ => hidden)
    (fun hidden => hidden.1.view D.focal) (fun run _ => phase run)
    (fun _ _ _ _ _ _ _ _ same => same)
    (fun left leftSupport _ _ right rightSupport _ _ _ same => by
      have recalled := congrArg (fun traffic => traffic.2.2.1) same
      change left.execution.environmentRecall = right.execution.environmentRecall at recalled
      rw [focalPhase left leftSupport, focalPhase right rightSupport]
      simp only [ReactiveApplication.runUntilHorizon, recalled]
      exact focalPhase_traffic_congr D.scheduler D.focal D.deviation (Or.inl ownerless) alone
        (D.horizon - right.execution.environmentRecall.length) left.execution right.execution
        (fun _ => ready left leftSupport) (fun _ => ready right rightSupport) same)
  simp only [PMF.pure_bind, PMF.pure_map, PMF.bind_pure] at joint
  let posterior := fun view : DecisionView D.focal ((name, .publicData payload) :: Γ) =>
    fiberPosterior (channel (view.back false)) pick (view.observation.cells.get .here)
  have factored : (prior.bind fun run => (phase run).map fun traffic =>
      (point.sampleNext (pick traffic) run.hidden, traffic)) =
      ((prior.map Run.hidden).bind fun hidden =>
        ((channel (hidden.1.view D.focal)).map pick).map fun value =>
          point.sampleNext value hidden).bind fun hidden =>
            (posterior (hidden.1.view D.focal)).map fun traffic => (hidden, traffic) := by
    have mapped := congrArg (PMF.map fun pair =>
      (point.sampleNext (pick pair.2) pair.1, pair.2)) joint
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at mapped
    refine mapped.trans ?_
    simp only [PMF.bind_bind, PMF.bind_map]
    apply bind_congr_on_support _
    intro run _
    simp only [Function.comp_apply]
    rw [map_readout_choice (channel (run.source.view D.focal)) pick
      (fun value traffic => (point.sampleNext value run.hidden, traffic))]
    conv_rhs => rw [PMF.bind_map]
    apply bind_congr_on_support _
    intro value _
    change _ = (fiberPosterior (channel (((sampleSuccessor name run.source value).view
      D.focal).back false)) pick value).map fun traffic =>
        (point.sampleNext value run.hidden, traffic)
    rw [back_sample_view D.focal name run.source value]
  have projected := congrArg (PMF.map Prod.fst) factored
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_fun_const,
    PMF.bind_pure] at projected
  have marginal : (prior.bind fun run => (phase run).map
      fun traffic => point.sampleNext (pick traffic) run.hidden) =
      (prior.map Run.hidden).bind fun hidden =>
        (L.evalDist distribution (sourcePublicEnv hidden.1.state)).map fun value =>
          point.sampleNext value hidden := by
    rw [PMF.bind_map]
    apply bind_congr_on_support _
    intro run supported
    have actual := congrArg (PMF.map fun value => point.sampleNext value run.hidden)
      (sampled run supported)
    simpa only [phase, PMF.map_comp, Function.comp_def] using actual
  refine ⟨posterior, ?_⟩
  simp only [PMF.map_comp, Function.comp_def] at factored projected
  rw [← projected, marginal] at factored
  simpa only [phase, PMF.map_comp, Function.comp_def] using factored

/-- **Random draws.** If the comparison holds after a draw, it holds before it. -/
theorem BoundedAt.sample [Finite Player] {name : VarId} {payload : L.Ty}
    {fresh : name ∉ Γ.map Prod.fst} {distribution : L.DistExpr (SourcePublicCtx L Γ) payload}
    {next : SourceProgram Player L ((name, .publicData payload) :: Γ) names}
    (point : ProgramPoint setup D.profile (.sample name fresh distribution next) rank)
    (continuation : D.BoundedAt point.afterSample) : D.BoundedAt point := by
  let event : D.graph.EventId := point.event
  have outputEq : D.graph.outputLayout event = .publicData payload := point.sample_layout
  have codeEq : cast (congrArg (EventCode D.graph.layout) outputEq) (D.graph.nodes event) =
      .sample payload (compilePublicDist point.refs distribution) := point.sample_code
  have ownerless : D.graph.actor? event = none := point.sample_actor
  have solitary : D.graph.Solitary event := by
    intro cut other otherReady eventReady
    apply D.relaxed.ready_alone_of_not_publication cut _ _ eventReady otherReady
    · rw [outputEq]; trivial
    · rw [outputEq]; exact False.elim
  have alone : ∀ (cut : D.graph.order.Cut) (other : D.graph.EventId),
      cut.Ready event → cut.Ready other → other = event :=
    fun cut _ ready otherReady => solitary cut otherReady ready
  intro prior at_ informed
  let pick := fun final : D.app.Execution => sampledValue event outputEq final.application.config
  have ready (run) (supported : run ∈ prior.support) :
      run.execution.application.config.cut.Ready event := by
    have ordered := (at_ run supported).boundary.ordered
    rw [← point.event_val (by simp [eventCount])] at ordered
    exact ordered.ready event.isLt
  have complete (run) (supported : run ∈ prior.support) :
      ∀ final ∈ (run.runUntil (D.Done event)).support, D.Done event final :=
    runUntilHorizon_stop D.contract (D.players run.members) (D.Done event)
      (fun _ terminal => by
        change event ∈ _
        rw [terminal]
        exact Finset.mem_univ _)
      run.execution (at_ run supported).boundary.supported (at_ run supported).within
  have sampled (run) (supported : run ∈ prior.support) :
      (run.runUntil (D.Done event)).map pick =
        L.evalDist distribution (sourcePublicEnv run.source.state) := by
    have raw := chance_completed_output_distribution D.timeouts D.leaks
      D.relaxed.actorSerial D.scheduler (D.players run.members) event ownerless solitary
      (D.horizon - run.execution.environmentRecall.length) run.execution (ready run supported)
      (complete run supported)
    rw [(D.graph.nodes event).action_eq_of_actor_none ownerless
      (EventCode.actionOfActorNone (D.graph.nodes event) ownerless)
      (cast (congrArg EventField.Action outputEq.symm) PUnit.unit),
      sample_step run.execution.application.config event (ready run supported) outputEq point.refs
        distribution codeEq run.source.state (at_ run supported).agrees, PMF.map_comp] at raw
    have projected := congrArg (PMF.map fun value : Option (D.graph.outputLayout event).Value =>
      (value.map (cast (congrArg EventField.Value outputEq))).getD (L.someValue payload)) raw
    simpa only [pick, sampledValue, PMF.map_comp, Function.comp_def,
      Config.complete, Function.update_self, Option.map_some, cast_cast, cast_eq,
      Option.getD_some, ReactiveApplication.runUntilHorizon, show (fun x : L.Val payload => x) =
        id from rfl, PMF.map_id] using projected
  have trafficPick (final : D.app.Execution) :
      sampledTrafficValue D.timeouts D.leaks event outputEq (D.traffic final) = pick final := by
    have publicField : (D.graph.layout (.inr event)).IsPublic := by
      change (D.graph.outputLayout event).IsPublic
      rw [outputEq]; trivial
    have stored := EventGraph.publicStore_of_public D.graph final.application.config.store
      (.inr event) publicField
    exact congrArg (fun value : Option (D.graph.outputLayout event).Value =>
      (value.map (cast (congrArg EventField.Value outputEq))).getD (L.someValue payload)) stored
  obtain ⟨noise, joint⟩ := sample_traffic point ownerless alone prior informed ready
    (sampledTrafficValue D.timeouts D.leaks event outputEq)
    (fun run supported => by simpa only [trafficPick] using sampled run supported)
  simp only [trafficPick] at joint
  let later : PMF (D.Run ((name, .publicData payload) :: Γ)) := prior.bind fun run =>
    (run.runUntil (D.Done event)).map fun final =>
      run.after (point.sampleNext (pick final) run.hidden) final
  have marginal := congrArg (PMF.map Prod.fst) joint
  simp only [PMF.map_comp, Function.comp_def, PMF.map_bind, pmf_map_fun_const, PMF.bind_pure]
    at marginal
  have laterHidden : later.map Run.hidden = (prior.map Run.hidden).bind fun hidden =>
      (L.evalDist distribution (sourcePublicEnv hidden.1.state)).map fun value =>
        point.sampleNext value hidden := by
    simpa only [later, PMF.map_bind, PMF.map_comp, Function.comp_def] using marginal
  have laterAt : ∀ run ∈ later.support, run.At point.afterSample := by
    intro run member
    obtain ⟨before, supported, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
    obtain ⟨final, reached, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
    have here := at_ before supported
    have done := complete before supported final reached
    have drawn : pick final ∈
        (L.evalDist distribution (sourcePublicEnv before.source.state)).support := by
      rw [← sampled before supported]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨final, reached, rfl⟩
    have boundary := native_chance_completionBoundary D.scheduler (D.players before.members) event
      ownerless solitary before.execution final
      (by simpa only [event, point.event_val] using here.boundary) here.within here.clear
      reached done
    rw [show event.val = rank from point.event_val _] at boundary
    refine ⟨here.position.sample drawn, here.submits,
      fun owner node actor observation active late =>
        here.future owner node actor observation active (by omega),
      boundary.1, boundary.2.1, ?_⟩
    obtain ⟨_, _, readyLedger, action, primary⟩ := native_chance_clear_endpoint D.scheduler
      (D.players before.members) event ownerless solitary
      (D.horizon - before.execution.environmentRecall.length) rank before.execution final
      here.boundary.ordered (point.event_val _) here.clear reached done
    rw [(D.graph.nodes event).action_eq_of_actor_none ownerless action
      (cast (congrArg EventField.Action outputEq.symm) PUnit.unit),
      sample_step before.execution.application.config event readyLedger outputEq
        point.refs distribution codeEq before.source.state here.agrees, PMF.support_map] at primary
    obtain ⟨value, _drawn, configEq⟩ := primary
    have readValue : pick final = value := by
      change sampledValue event outputEq final.application.config = value
      rw [← configEq]
      simp only [sampledValue, Config.complete, Function.update_self, Option.map_some,
        cast_cast, cast_eq, Option.getD_some]
    have readyGhost := here.position.reads.ready (by simp [eventCount])
    change runKey final.application.config = runKey (D.graph.fromSequentialConfig
      (point.record _ point.sampleAction (point.sampleValue (pick final)) before.ghost))
    rw [here.position.reads.record_eq, readValue, ← configEq]
    exact runKey_complete_congr here.key event readyLedger
      ⟨readyGhost.1, fun prior predecessor => readyGhost.2
        ((EventOrder.sequential.mem_predecessors prior event).mpr
          (D.graph.order.predecessor_lt predecessor))⟩ _ _
  obtain ⟨policy, comparison⟩ := continuation later laterAt ⟨noise, by
    rw [laterHidden, ← joint]
    simp only [later, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl⟩
  refine ⟨policy, ?_⟩
  have program : (later.bind fun run => D.play policy (eventCount next) run.ghost) =
      prior.bind fun run =>
        D.play policy (eventCount (.sample name fresh distribution next)) run.ghost := by
    calc
      _ = (later.map Run.hidden).bind fun hidden => D.play policy (eventCount next) hidden.2 := by
        rw [PMF.bind_map]; rfl
      _ = _ := by
        rw [laterHidden, PMF.bind_bind, PMF.bind_map]
        apply bind_congr_on_support _
        intro run supported
        rw [Function.comp_apply, PMF.bind_map]
        exact ((at_ run supported).position.reads.run_sample _ (eventCount next)).symm
  rwa [show later.bind Run.finish = prior.bind Run.finish from Run.bind_finish_after prior id _ _,
    program] at comparison

end ClientDeviation

private theorem graphPayoff_fromSequentialConfig
    (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excluded : Player → ℝ) (focal : Player) (ghost : setup.informationGraph.Config)
    {inputs : setup.informationGraph.Inputs} (reachable : ghost.Reachable inputs) :
    setup.graphPayoff deps parameter utility excluded focal
      ((serviceGraph setup deps).fromSequentialConfig ghost) =
        setup.graphPayoff setup.informationDependencies parameter utility excluded focal ghost := by
  unfold Setup.graphPayoff
  by_cases terminal : ghost.cut.Terminal
  · have nativeTerminal : ((serviceGraph setup deps).fromSequentialConfig ghost).cut.Terminal :=
      terminal
    rw [dite_eq_left nativeTerminal, dite_eq_left terminal]
    have nativeRanked := rankedConfig_fromSequentialConfig
      (graph := serviceGraph setup deps) reachable nativeTerminal
    have ranked : rankedConfig (graph := setup.informationGraph) ghost terminal = ghost := by
      exact rankedConfig_fromSequentialConfig (graph := setup.informationGraph) reachable terminal
    have same : (⟨rankedConfig (graph := serviceGraph setup deps)
        ((serviceGraph setup deps).fromSequentialConfig ghost) nativeTerminal,
        rankedConfig_terminal _ _⟩ : setup.informationGraph.gameSignature.Outcome) =
        ⟨rankedConfig (graph := setup.informationGraph) ghost terminal,
          rankedConfig_terminal _ _⟩ := Subtype.ext (nativeRanked.trans ranked.symm)
    exact congrArg (fun outcome => exclusionUtility setup.program excluded utility
      (setup.eventParameterOutcome parameter outcome) focal) same
  · have nativeNonterminal :
        ¬ ((serviceGraph setup deps).fromSequentialConfig ghost).cut.Terminal := terminal
    rw [dite_eq_right nativeNonterminal, dite_eq_right terminal]

namespace ClientDeviation

variable {setup : Setup (Player := Player) (L := L)} {Parameter : Type}
  {D : ClientDeviation setup Parameter} {Γ : SourceCtx Player L} {names : Finset VarId}
  {rank : Nat}

/-- **The end of the program.** The ledger pays the deviating client no more than the program
pays the player at its position. -/
theorem BoundedAt.ended {rest : SourceProgram Player L Γ names}
    (point : ProgramPoint setup D.profile rest rank) (ended : eventCount rest = 0) :
    D.BoundedAt point := by
  classical
  intro prior at_ _
  have atEnd : rank = D.graph.order.eventCount := by
    have counted := point.count_eq
    change rank + eventCount rest = D.graph.order.eventCount at counted
    omega
  have terminal (run) (supported : run ∈ prior.support) :
      run.execution.application.config.cut.Terminal := by
    change run.execution.application.config.cut.completed = Finset.univ
    ext event
    simp only [Finset.mem_univ, iff_true]
    exact ((at_ run supported).boundary.ordered.2 event).mpr (by rw [atEnd]; exact event.isLt)
  have ledger : (prior.bind Run.finish).map (fun final => final.application.config) =
      prior.map fun run => run.execution.application.config := by
    rw [PMF.map_bind]
    apply bind_congr_on_support _
    intro run supported
    calc
      _ = run.finish.map fun _ => run.execution.application.config := by
        apply map_congr_on_support _
        intro final reached
        exact runRounds_config_eq_of_terminal D.scheduler (D.players run.members) _ run.execution
          final (terminal run supported) reached
      _ = PMF.pure _ := pmf_map_fun_const _ _
  have comparison (run) (supported : run ∈ prior.support) :
      setup.graphConfigPayoff D.deps D.parameter D.charged run.execution.application.config
        D.focal ≤ D.programPayoff run.ghost := by
    have here := at_ run supported
    obtain ⟨trace⟩ := D.app.raw_trace_roundsFrom (serviceInitialDistribution setup D.deps)
      D.horizon D.scheduler (D.players run.members) run.execution.environmentRecall.length
      here.within run.execution here.boundary.supported
    obtain ⟨inputs, _, facts⟩ := reactive_history_invariant D.timeouts D.leaks
      (setup.initialDistribution.map setup.eventInputs) D.horizon D.scheduler trace
    rw [Setup.graphConfigPayoff_terminal _ _ _ _ _ (terminal run supported)]
    refine (setup.graphTerminalPayoff_le D.deps D.parameter D.charge
      ⟨run.execution.application.config, terminal run supported⟩ facts.reachable
        D.focal).trans_eq ?_
    rw [setup.graphPayoff_factors D.deps D.parameter D.utility D.excluded D.focal _ _ here.key]
    obtain ⟨_, reachable⟩ := here.position.reachable
    exact graphPayoff_fromSequentialConfig setup D.deps D.parameter D.utility D.excluded D.focal
      run.ghost reachable
  refine ⟨D.reference D.focal, ?_⟩
  have program : (prior.bind fun run =>
      D.play (D.reference D.focal) (eventCount rest) run.ghost) = prior.map Run.ghost := by
    simp only [ended, runPlan]
    rfl
  rw [program]
  change expect _ ((fun config => setup.graphConfigPayoff D.deps D.parameter D.charged config
    D.focal) ∘ fun final : D.app.Execution => final.application.config) ≤ _
  rw [← expect_map, ledger, expect_map, expect_map]
  obtain ⟨ledgerBound, _, ledgerBounded⟩ :=
    setup.graphConfigPayoff_abs_bound D.deps D.parameter D.charge D.focal
  obtain ⟨programBound, _, programBounded⟩ :=
    setup.graphPayoff_abs_bound setup.informationDependencies D.parameter D.charge D.focal
  exact expect_mono comparison
    (payoffIntegrable_of_bounded prior _ fun run => ledgerBounded _)
    (payoffIntegrable_of_bounded prior _ fun run => programBounded _)

end ClientDeviation

end Vegas
