module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.DeviationDistribution
public import Vegas.Game.Ledger.FirstTurnCompletion
public import Vegas.Source.BehavioralPrefixReadout
public import Vegas.Source.DisclosureBehavioral

@[expose] public section

/-! # Typed outcome of physical unilateral deviations

The ledger realizes the deviator at the event graph's canonical checkpoints.
Compiler backtranslation gives one source policy across the initial law.
Normalizing the other players' disclosures preserves the typed terminal state
and record of disqualifications used by the original source game.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Every raw physical unilateral deviation against compiled first-turn clients
has the typed-state and disqualification law of a behavioral source deviation. -/
theorem asyncDeviation_readout_distribution
    (setup : Setup (Player := Player) (L := L))
    {duration : setup.informationGraph.EventId → Nat}
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon : Nat} {scheduler : (application setup ⟨duration⟩ leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (contract : AsyncContract ⟨duration⟩ leaks (initialDistribution setup) horizon scheduler delay
      bound)
    (timely : AsyncTimely ⟨duration⟩ delay bound) (turns : Nat)
    (original : BehavioralProfile setup.program)
    (who : Player) (deviation : (application setup ⟨duration⟩ leaks).Policy) :
    ∃ policy : BehavioralPolicy who setup.program,
      ((application setup ⟨duration⟩ leaks).roundsFrom
        (initialDistribution setup) scheduler
        (Function.update (serviceTurnPolicy setup setup.informationDependencies duration leaks
          bound turns
          firstTurnTiming (normalizeDisclosureProfile setup.program original))
          who deviation) horizon).map (fun execution =>
            (sourceReadout setup ⟨duration⟩ leaks
              ((application setup ⟨duration⟩ leaks).finished execution)).map
                (fun final => (final.state, final.disqualifications))) =
        (setup.run (Function.update original who policy)).map
          (fun final => some (final.state, final.disqualifications)) := by
  obtain ⟨policy, physical⟩ := sourceService_deviation_readout_distribution_eq setup ⟨duration⟩
    leaks
    horizon scheduler delay bound turns contract timely
    (normalizeDisclosureProfile setup.program original)
    who
    (fun player _ => BehavioralPolicy.normalizeDisclosures_effective
      setup.program (original player))
    deviation
  refine ⟨policy, ?_⟩
  have projected := congrArg (PMF.map (Option.map
      (fun final => (final.state, final.disqualifications))))
    physical
  have normalized := congrArg (PMF.map some)
    (setup.run_update_normalizeDisclosures_eq original who policy)
  simp only [PMF.map_comp, Function.comp_def, Option.map_some] at projected normalized
  exact projected.trans normalized

/-- Against the recovered clients of an arbitrary original profile, a physical unilateral
deviation has the same typed-state and disqualification law as a source deviation against
the original opponents. -/
theorem asyncClientDeviation_readout_distribution
    (setup : Setup (Player := Player) (L := L))
    {duration : setup.informationGraph.EventId → Nat}
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon : Nat} {scheduler : (application setup ⟨duration⟩ leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (contract : AsyncContract ⟨duration⟩ leaks (initialDistribution setup) horizon scheduler delay
      bound)
    (timely : AsyncTimely ⟨duration⟩ delay bound) (turns : Nat)
    (original : BehavioralProfile setup.program)
    (who : Player) (deviation : (application setup ⟨duration⟩ leaks).Policy) :
    ∃ policy : BehavioralPolicy who setup.program,
      ((application setup ⟨duration⟩ leaks).roundsFrom
        (initialDistribution setup) scheduler
        (Function.update (serviceClientPolicy setup setup.informationDependencies duration leaks
          bound turns
          firstTurnTiming (normalizeDisclosureProfile setup.program original))
          who deviation) horizon).map (fun execution =>
            (sourceReadout setup ⟨duration⟩ leaks
              ((application setup ⟨duration⟩ leaks).finished execution)).map
                (fun final => (final.state, final.disqualifications))) =
        (setup.run (Function.update original who policy)).map
          (fun final => some (final.state, final.disqualifications)) := by
  rw [sourceServiceClientPolicy_deviation_roundsFrom scheduler bound turns
    firstTurnTiming (normalizeDisclosureProfile setup.program original)
    who deviation horizon]
  exact asyncDeviation_readout_distribution setup leaks contract timely turns original who deviation

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A law that matches typed cells and disqualifications transfers their supported
properties to each represented outcome. -/
theorem sourceReadout_support_of_map {Γ : SourceCtx Player L} {Runtime : Type*}
    (runtime : PMF Runtime) (source : PMF (Config Player L Γ))
    (readout : Runtime → Option (Config Player L Γ))
    (law : runtime.map (fun e => (readout e).map (fun t => (t.state, t.disqualifications))) =
      source.map (fun t => some (t.state, t.disqualifications)))
    (property : State L Γ → Disqualifications Player → Prop)
    (valid : ∀ t ∈ source.support, property t.state t.disqualifications)
    (execution : Runtime) (reached : execution ∈ runtime.support) :
    ∃ t, readout execution = some t ∧ property t.state t.disqualifications := by
  let pair := fun t : Config Player L Γ => (t.state, t.disqualifications)
  have projected := (PMF.mem_support_map_iff (fun e => (readout e).map pair) _ _).2
    ⟨execution, reached, rfl⟩
  rw [law] at projected
  obtain ⟨original, visited, same⟩ := (PMF.mem_support_map_iff ..).1 projected
  cases decoded : readout execution with
  | none => simp [decoded] at same
  | some final =>
    rw [decoded, Option.map_some] at same
    obtain ⟨state, disqualifications⟩ := Prod.mk.inj (Option.some.inj same)
    exact ⟨final, rfl, state ▸ disqualifications ▸ valid original visited⟩

/-- The same source deviation matches the typed cells and disqualifications at each prefix and
at terminal readout against the original opponents. -/
theorem asyncClientDeviation_prefix_and_readout_distributions_eq [Fintype Player]
    (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)
    (delay bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    (contract : AsyncContract timeouts leaks (initialDistribution setup) horizon scheduler delay
      bound)
    (timely : AsyncTimely timeouts delay bound)
    (original : BehavioralProfile setup.program)
    (who : Player) (deviation : (application setup timeouts leaks).Policy) :
    let normalized := normalizeDisclosureProfile setup.program original
    let players := Function.update
      (serviceClientPolicy setup setup.informationDependencies timeouts.duration
        leaks bound turns firstTurnTiming normalized) who deviation
    let boundary := physicalPrefix (graph := setup.dataflowGraph) timeouts leaks scheduler
      players (setup.initialDistribution.map setup.eventInputs) horizon
    ∃ policy : BehavioralPolicy who setup.program,
      (∀ rank, rank ≤ eventCount setup.program →
        (boundary rank).map (fun execution =>
          (sourceServicePrefix? setup rank
            (EventGraph.Config.rankPrefix rank execution.application.config)).map
              (ProtocolState.prefixReadout setup.program)) =
        (setup.initialDistribution.bind fun initial =>
          (fun law => law.bind (ProtocolState.behavioralStateStep setup.program
            (Function.update original who policy)))^[rank]
            (PMF.pure (ProtocolState.entry setup.program (Config.initial initial)))).map
              (fun point => some (ProtocolState.prefixReadout setup.program point))) ∧
      ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
        players horizon).map (fun execution =>
          (sourceReadout setup timeouts leaks
            ((application setup timeouts leaks).finished execution)).map
              (fun final => (final.state, final.disqualifications))) =
        (setup.run (Function.update original who policy)).map
          (fun final => some (final.state, final.disqualifications)) := by
  intro normalized players boundary
  obtain ⟨policy, prefixLaw, terminalLaw⟩ :=
    sourceService_deviation_prefix_and_readout_distributions_eq setup timeouts leaks horizon
      scheduler delay bound turns contract timely normalized who
      (fun player _ =>
        BehavioralPolicy.normalizeDisclosures_effective setup.program (original player)) deviation
  have normalization := setup.run_update_normalizeDisclosures_eq original who policy
  refine ⟨policy, ?_, ?_⟩
  · intro rank bounded
    let read := ProtocolState.prefixReadout setup.program
    let readTerminal := terminalPrefixReadout setup.program rank
    have physical := congrArg (PMF.map (Option.map read)) (prefixLaw rank bounded)
    have before := congrArg (PMF.map some)
      (setup.behavioralStatePrefix_readout_eq (Function.update normalized who policy) rank)
    have after := congrArg (PMF.map some)
      (setup.behavioralStatePrefix_readout_eq (Function.update original who policy) rank)
    have terminal := congrArg (PMF.map (fun final => some (readTerminal final))) normalization
    simp only [PMF.map_comp, Function.comp_def, Option.map_some] at physical before after terminal
    exact physical.trans (before.trans (terminal.trans after.symm))
  · have projected := congrArg (PMF.map (Option.map
      (fun final => (final.state, final.disqualifications))))
      terminalLaw
    have normalized := congrArg (PMF.map some) normalization
    simp only [PMF.map_comp, Function.comp_def, Option.map_some] at projected normalized
    exact projected.trans normalized

/-- Against the original source opponents, one behavioral replacement matches the joint
typed cells and disqualifications observed on one physical path, for every prefix length. -/
theorem asyncClientDeviation_path_and_readout_distributions_eq [Fintype Player]
    (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)
    (delay bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    (contract : AsyncContract timeouts leaks (initialDistribution setup) horizon scheduler delay
      bound)
    (timely : AsyncTimely timeouts delay bound)
    (original : BehavioralProfile setup.program)
    (who : Player) (deviation : (application setup timeouts leaks).Policy) :
    let normalized := normalizeDisclosureProfile setup.program original
    let players := Function.update
      (serviceClientPolicy setup setup.informationDependencies timeouts.duration
        leaks bound turns firstTurnTiming normalized) who deviation
    ∃ policy : BehavioralPolicy who setup.program,
      (∀ count, count ≤ eventCount setup.program →
        boundaryPath (graph := setup.dataflowGraph) timeouts leaks scheduler players
          (setup.initialDistribution.map setup.eventInputs) horizon count (fun i cfg =>
            (sourceServicePrefix? setup i cfg).map (ProtocolState.prefixReadout setup.program)) =
          setup.initialDistribution.bind fun initial =>
            observedPath (fun _ => ProtocolState.behavioralStateStep setup.program
                (Function.update original who policy))
              (fun _ p => some (ProtocolState.prefixReadout setup.program p)) 0 count
              (ProtocolState.entry setup.program (Config.initial initial))) ∧
      ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
        players horizon).map (fun execution =>
          (sourceReadout setup timeouts leaks
            ((application setup timeouts leaks).finished execution)).map
              (fun final => (final.state, final.disqualifications))) =
        (setup.run (Function.update original who policy)).map
          (fun final => some (final.state, final.disqualifications)) := by
  intro normalized players
  let read := ProtocolState.prefixReadout setup.program
  obtain ⟨policy, paths, terminal⟩ := sourceService_deviation_path_and_readout
    (Obs := Option (PrefixReadout Player L)) setup timeouts leaks horizon scheduler delay bound
    turns contract timely normalized who (fun player _ =>
      BehavioralPolicy.normalizeDisclosures_effective setup.program (original player)) deviation
  have normalization := setup.run_update_normalizeDisclosures_eq original who policy
  refine ⟨policy, ?_, ?_⟩
  · intro count bounded
    have length : count ≤ instructionCount setup.program := by
      simpa only [eventCount_eq_instructionCount] using bounded
    have translate := paths count bounded (fun _ => Option.map read)
    have retained := fun (profile : BehavioralProfile setup.program) =>
      setup.behavioralStatePath_readout_eq profile count length (fun _ value => some value)
    let recover := fun final => (List.range' 0 (count + 1)).map fun i =>
      some (terminalPrefixReadout setup.program i final)
    have same := congrArg (PMF.map recover) normalization
    simp only [PMF.map_comp, Function.comp_def, recover] at same
    exact translate.trans ((retained _).trans (same.trans (retained _).symm))
  · have projected := congrArg (PMF.map (Option.map
      (fun final => (final.state, final.disqualifications))))
      terminal
    have same := congrArg (PMF.map some) normalization
    simp only [PMF.map_comp, Function.comp_def, Option.map_some] at projected same
    exact projected.trans same

/-- On the information graph, the full source interface and the native ledger
offer exactly the same laws of terminal typed cells and disqualifications to a
single deviator facing compiled opponents. -/
theorem asyncClientDeviation_readout_range_eq
    (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon turns : Nat} (scheduler : (application setup timeouts leaks).Scheduler)
    (delay bound : setup.informationGraph.EventId → Nat)
    (contract : AsyncContract timeouts leaks (initialDistribution setup) horizon scheduler delay
      bound)
    (timely : AsyncTimely timeouts delay bound)
    (original : BehavioralProfile setup.program) (who : Player) :
    let clients := fun profile => serviceClientPolicy setup setup.informationDependencies
      timeouts.duration leaks bound turns firstTurnTiming
      (normalizeDisclosureProfile setup.program profile)
    let app := application setup timeouts leaks
    let target := fun (deviation : app.Policy) =>
      (app.roundsFrom (initialDistribution setup) scheduler
        (Function.update (clients original) who deviation) horizon).map fun execution =>
          (sourceReadout setup timeouts leaks (app.finished execution)).map
            (fun final => (final.state, final.disqualifications))
    let source := fun (replacement : BehavioralPolicy who setup.program) =>
      (setup.run (Function.update original who replacement)).map
        (fun final => some (final.state, final.disqualifications))
    Set.range target = Set.range source := by
  intro clients app target source
  apply Set.Subset.antisymm
  · rintro _ ⟨deviation, rfl⟩
    obtain ⟨replacement, matched⟩ := asyncClientDeviation_readout_distribution
      setup leaks contract timely turns original who deviation
    exact ⟨replacement, matched.symm⟩
  · rintro _ ⟨replacement, rfl⟩
    let changed := Function.update original who replacement
    refine ⟨clients changed who, ?_⟩
    have update : Function.update (clients original) who (clients changed who) =
        clients changed := by
      funext other
      by_cases same : other = who
      · subst other
        simp
      · rw [Function.update_of_ne same]
        unfold clients serviceClientPolicy EventGraphRuntime.clientPolicy
          EventGraphRuntime.turnPolicy
          EventGraphRuntime.turnFamily EventGraphRuntime.referenceOpportunity
          EventGraphRuntime.referencePolicy compileEventProfile
        have eqAt : normalizeDisclosureProfile setup.program original other =
            normalizeDisclosureProfile setup.program changed other := by
          simp only [normalizeDisclosureProfile, normalizeDisclosureProfileFrom, changed,
            Function.update_of_ne same]
        rw [eqAt]
    dsimp only [target]
    rw [update]
    exact sourceServiceClientPolicy_source_observation_distribution_eq (turns := turns)
      timeouts leaks scheduler delay bound changed contract timely id

end Vegas
