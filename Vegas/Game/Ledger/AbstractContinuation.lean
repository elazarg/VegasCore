module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.AuthenticOpening
public import Vegas.Game.Ledger.Continuation
public import Vegas.Compile.Correctness.PrescribedProfile
public import Vegas.Ledger.Outcome.Publication

@[expose] public section

/-! # Prescribed graph continuations at genuine histories of the abstract game

The existing source restriction and compiler continuation laws determine the
complete prescribed terminal configuration from every genuine history of the abstract game. In
particular, the canonical public-phase continuation potential has no disqualified player. Neither
positive reach probability nor an equilibrium hypothesis is needed.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- If the graph is at a state of abstract play, then nobody is disqualified. -/
theorem SourceResidual.clear_of_abstract_history
    {profile : BehavioralProfile setup.program} {rank : Nat}
    {origin : setup.programOrderGraph.Config}
    (residual : SourceResidual setup profile rank origin)
    (wellFormed : setup.WellFormed) (history : setup.abstractProtocol.History)
    (state : history.state = orderedPrefix? setup rank origin) : origin.disqualified = ∅ := by
  let point := residual.point.lift (ProtocolState.entry residual.program residual.source)
  have decoded : orderedPrefix? setup rank origin = some point := residual.decode
  have historyState : history.state = some point := state.trans decoded
  have abstract := setup.regularState_trace wellFormed history.trace
  rw [historyState] at abstract
  have disqualifications := decodeSourcePrefix?_disqualifications rank setup.program
    (ContextRefs.initial setup.context (outputLayout setup.program)) []
    (Revelations.initial setup.context) (outputRef setup.program) origin.store
    (decodeHistory setup.program origin.history) origin.disqualifications point decoded
  change origin.disqualifications.disqualified = ∅
  rw [← disqualifications]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun who =>
    ProtocolState.not_disqualified_of_regular who setup.program point abstract

/-- The canonical prescribed continuation from a genuine history of the abstract game has the
abstract terminal configuration, including its source action and the record of disqualifications. -/
theorem SourceResidual.prescribed_terminalConfig_distribution_of_abstract_history [Finite Player]
    (wellFormed : setup.WellFormed)
    (admission : AdmissionRules setup.program)
    (abstract : GameTheory.Profile setup.abstractModel.behavioralSignature)
    (target : GameTheory.Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target)
    (submits : ∀ who, SourceProgram.SubmitsBindings setup.program
      (setup.decodeBehavioralProfile admission target who))
    {rank : Nat} {origin : setup.programOrderGraph.Config}
    (residual : SourceResidual setup (setup.decodeBehavioralProfile admission target) rank origin)
    {inputs : setup.programOrderGraph.Inputs} (reachable : origin.Reachable inputs)
    (history : setup.abstractProtocol.History)
    (state : history.state = orderedPrefix? setup rank origin) :
    (setup.programOrderGraph.runPlan
      (setup.programOrderGraph.policyPlan
        (compilePrescribedProfile setup.program setup.programOrderDependencies
          (setup.decodeBehavioralProfile admission target))
        setup.programOrderGraph.canonicalScheduler) origin.remaining origin).map
      (fun final => decodeConfig? setup.program setup.program
        (ContextRefs.initial setup.context (outputLayout setup.program))
        (Revelations.initial setup.context) [] (outputEmbedding setup.program)
        final.store final.history) =
      (setup.continuationDistribution (setup.abstractOpeningProfile abstract) history.state).map
        some := by
  have clean := Config.NoBindingDisqualifications.of_clear
    (residual.clear_of_abstract_history wellFormed history state)
  have repaired : setup.programOrderGraph.runPlan
      (setup.programOrderGraph.policyPlan
        (compilePrescribedProfile setup.program setup.programOrderDependencies
          (setup.decodeBehavioralProfile admission target))
        setup.programOrderGraph.canonicalScheduler) origin.remaining origin =
      setup.programOrderGraph.runPlan
        (setup.programOrderGraph.policyPlan (compileEventProfile setup.program
          (setup.decodeBehavioralProfile admission target))
          setup.programOrderGraph.canonicalScheduler) origin.remaining origin :=
    runPlan_canonical_prescribed_compile_of_reachable setup.program _ submits origin.remaining
      origin reachable clean
  refine (congrArg (PMF.map _) repaired).trans ?_
  have sourceDistribution := residual.runPlan_terminalConfig_distribution
  have sourceState := congrArg
    (fun point => (setup.continuationDistribution (setup.decodeBehavioralProfile admission target)
      point).map some) state.symm
  exact sourceDistribution.trans (sourceState.trans (congrArg (PMF.map some)
    (setup.continuationDistribution_eq_of_abstract_extension wellFormed admission abstract target
      agrees history)))

/-- The public-phase canonical potential is derived from a genuine history
of the abstract game and the existing compiler continuation law. It is not a caller premise. -/
theorem SourceResidual.prescribed_disqualificationDistribution_of_abstract_history [Finite Player]
    (wellFormed : setup.WellFormed)
    (admission : AdmissionRules setup.program)
    (abstract : GameTheory.Profile setup.abstractModel.behavioralSignature)
    (target : GameTheory.Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target)
    (submits : ∀ who, SourceProgram.SubmitsBindings setup.program
      (setup.decodeBehavioralProfile admission target who))
    {rank : Nat} {origin : setup.programOrderGraph.Config}
    (residual : SourceResidual setup (setup.decodeBehavioralProfile admission target) rank origin)
    {inputs : setup.programOrderGraph.Inputs} (reachable : origin.Reachable inputs)
    (history : setup.abstractProtocol.History)
    (state : history.state = orderedPrefix? setup rank origin) :
    Ledger.outcomeDistribution
      (compilePrescribedProfile setup.program setup.programOrderDependencies
        (setup.decodeBehavioralProfile admission target)) EventGraph.Config.disqualified origin =
        PMF.pure ∅ := by
  let profile := compilePrescribedProfile setup.program setup.programOrderDependencies
    (setup.decodeBehavioralProfile admission target)
  let run := setup.programOrderGraph.runPlan
    (setup.programOrderGraph.policyPlan profile setup.programOrderGraph.canonicalScheduler)
      origin.remaining origin
  let read := fun final : setup.programOrderGraph.Config =>
    decodeConfig? setup.program setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program))
      (Revelations.initial setup.context) [] (outputEmbedding setup.program)
      final.store final.history
  have sourceDistribution := residual.prescribed_terminalConfig_distribution_of_abstract_history
    wellFormed admission
    abstract target agrees submits reachable history state
  change run.map read = _ at sourceDistribution
  have finalClear (final : setup.programOrderGraph.Config) (member : final ∈ run.support) :
      final.disqualified = ∅ := by
    have terminal := setup.programOrderGraph.runPlan_terminal
      (setup.programOrderGraph.policyPlan profile setup.programOrderGraph.canonicalScheduler)
      origin.remaining origin final le_rfl member
    let output := terminalConfig setup.program ⟨final, terminal⟩
    have chosen : some output ∈ ((setup.continuationDistribution
        (setup.abstractOpeningProfile abstract) history.state).map some).support := by
      rw [← sourceDistribution]
      exact (PMF.mem_support_map_iff _ _ _).mpr
        ⟨final, member, decodeConfig?_terminal setup.program ⟨final, terminal⟩⟩
    obtain ⟨source, supported, equal⟩ := (PMF.mem_support_map_iff _ _ _).mp chosen
    have sourceEq : source = output := Option.some.inj equal
    subst source
    have targetMember : output ∈ (setup.continuationDistribution
        (setup.decodeBehavioralProfile admission target) history.state).support := by
      rw [setup.continuationDistribution_eq_of_abstract_extension wellFormed admission abstract
        target
        agrees history]
      exact supported
    exact (setup.continuation_clean_of_abstract_extension wellFormed admission abstract target
      agrees history output targetMember).1
  change run.map EventGraph.Config.disqualified = PMF.pure ∅
  calc
    _ = run.map (fun _ => ∅) := map_congr_on_support run finalClear
    _ = _ := pmf_map_fun_const _ _

/-- Forgetting additional program-order prerequisites preserves the canonical
clean continuation potential at a genuine regular source prefix. -/
theorem SourceResidual.prescribed_disqualificationDistribution_fromSequential [Finite Player]
    (deps : setup.dataflowGraph.Dependencies)
    (wellFormed : setup.WellFormed)
    (admission : AdmissionRules setup.program)
    (abstract : GameTheory.Profile setup.abstractModel.behavioralSignature)
    (target : GameTheory.Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target)
    (submits : ∀ who, SourceProgram.SubmitsBindings setup.program
      (setup.decodeBehavioralProfile admission target who))
    {rank : Nat} {origin : setup.programOrderGraph.Config}
    (residual : SourceResidual setup (setup.decodeBehavioralProfile admission target) rank origin)
    {inputs : setup.programOrderGraph.Inputs} (reachable : origin.Reachable inputs)
    (history : setup.abstractProtocol.History)
    (state : history.state = orderedPrefix? setup rank origin) :
    Ledger.outcomeDistribution
      (compilePrescribedProfile setup.program deps
        (setup.decodeBehavioralProfile admission target)) EventGraph.Config.disqualified
      ((setup.dataflowGraph.withDependencies deps).fromSequentialConfig origin) = PMF.pure ∅ := by
  let graph := setup.dataflowGraph.withDependencies deps
  let profile := compilePrescribedProfile setup.program deps
    (setup.decodeBehavioralProfile admission target)
  have law := residual.prescribed_disqualificationDistribution_of_abstract_history wellFormed
      admission
    abstract
    target agrees submits reachable history state
  have transported := congrArg (PMF.map EventGraph.Config.disqualified)
    (graph.runPlan_canonical_fromSequential profile origin.remaining origin)
  simp only
    [PMF.map_comp, Function.comp_def, graph.fromSequentialConfig_disqualified] at transported
  exact transported.symm.trans law

end Vegas
