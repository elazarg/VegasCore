module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphSourceResidual
public import Vegas.Ledger.Contract.AutomaticCompletion
public import Vegas.Game.Program.Continuation
public import Vegas.EventGraph.OwnedStep
public import Vegas.Game.Program.IntendedProfile
public import Vegas.Compile.EventGraphDistribution
public import Vegas.Game.Ledger.Basic
public import Vegas.Compile.EventGraphCanonical
public import Vegas.Source.DisclosureBehavioral
public import Vegas.Game.Ledger.Payoffs

@[expose] public section

/-! # Full source continuations at compiled graph checkpoints

The suffix correspondence and source-position embedding identify the ordinary
graph runner's full terminal readout with the source continuation. Disqualifications,
actual own choices and source metadata travel through the same configuration reader.
No additional source transition system or readout is introduced.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraphRuntime GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {profile : BehavioralProfile setup.program}

/-- The result of the whole program can be read at any point: read the rest of the program,
and take the result of the state of the whole. -/
theorem ProgramPoint.terminal_readout {Γ : SourceCtx Player L} {names : Finset VarId}
    {rest : SourceProgram Player L Γ names} {rank : Nat}
    (point : ProgramPoint setup profile rest rank) (final : setup.informationGraph.Config) :
    setup.protocolReadout (sourceServicePrefix? setup (eventCount setup.program) final) =
      (decodeConfig? setup.program rest point.refs point.revelations point.registry
        point.embedding final.store final.history).bind fun terminal =>
          ProtocolState.readout setup.program
            (point.lift (ProtocolState.terminalState rest terminal)) := by
  have count := point.aligned.graphSuffix.countEq
  have transport := point.transport (eventCount rest) final.store
    (decodeHistory setup.program final.history) final.disqualifications
  rw [count] at transport
  unfold Setup.protocolReadout sourceServicePrefix? serviceSourcePrefix?
  rw [transport,
    decodeSourcePrefix?_terminal_state, Option.bind_map, Option.bind_map]
  rfl

variable [Finite Player]

/-- Finishing the ordinary compiled graph has exactly the full source
continuation law at its actual decoded source position. -/
theorem SourceResidual.runPlan_readout_distribution {rank : Nat}
    {config : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank config) :
    (setup.informationGraph.runPlan
      (setup.informationGraph.policyPlan (compileEventProfile setup.program profile)
        setup.informationGraph.canonicalScheduler) config.remaining config).map
      (fun final => decodeConfig? setup.program setup.program
        (ContextRefs.initial setup.context (outputLayout setup.program))
        (Revelations.initial setup.context) [] (outputEmbedding setup.program)
        final.store final.history) = sourceContinuation setup profile rank config := by
  let := Fintype.ofFinite Player
  let run := setup.informationGraph.runPlan
    (setup.informationGraph.policyPlan (compileEventProfile setup.program profile)
      setup.informationGraph.canonicalScheduler) config.remaining config
  let read := fun final : setup.informationGraph.Config => decodeConfig? setup.program setup.program
    (ContextRefs.initial setup.context (outputLayout setup.program))
    (Revelations.initial setup.context) [] (outputEmbedding setup.program) final.store final.history
  let tailRead := fun final : setup.informationGraph.Config =>
    decodeConfig? setup.program residual.program residual.point.refs residual.source.revelations
      residual.source.registry residual.point.embedding final.store final.history
  let law := fun point : ProtocolState residual.program =>
    (ProtocolState.continuationDistribution setup.program profile
      (residual.point.lift point)).map some
  let terminalLaw := fun terminal => law (ProtocolState.terminalState residual.program terminal)
  have harmonic : ∀ point, (ProtocolState.behavioralStateStep residual.program
      residual.point.restProfile point).bind law = law point := by
    intro point
    have one := congrArg
      (fun distribution : PMF (ProtocolState setup.program) => distribution.bind
        (fun target => (ProtocolState.continuationDistribution setup.program profile target).map
          some))
      (residual.point.commutes point)
    have stable := congrArg (fun distribution => distribution.map some)
      (ProtocolState.behavioralStateStep_continuation setup.program profile
        (residual.point.lift point))
    simp only [PMF.bind_map, PMF.map_bind] at one stable
    exact one.symm.trans stable
  have sourceDistribution : (SourceProgram.runFrom residual.program residual.point.restProfile
      residual.source).bind terminalLaw = sourceContinuation setup profile rank config := by
    have evaluated := ProtocolState.continuationDistribution_bind_terminal residual.program
      residual.point.restProfile law harmonic (ProtocolState.entry residual.program residual.source)
    rw [ProtocolState.continuationDistribution_entry] at evaluated
    change (SourceProgram.runFrom residual.program residual.point.restProfile
      residual.source).bind terminalLaw =
        (setup.continuationDistribution profile (sourceServicePrefix? setup rank config)).map some
    rw [residual.decode]
    exact evaluated
  have history := residual.reads.checkpoint.history
  have compiled := CompiledPolicySuffix.runFrom_remaining_distribution setup.program profile
    residual.program residual.point.restProfile residual.point.refs residual.source
    residual.point.embedding residual.point.refsBefore rank residual.reads.aligned config
    residual.reads.checkpoint.ordered
    residual.reads.checkpoint.agrees history residual.reads.checkpoint.disqualifications
  have terminalEq (terminal : SourceProgram.Config Player L residual.program.terminalCtx) :
      terminalLaw terminal = PMF.pure (ProtocolState.readout setup.program
        (residual.point.lift (ProtocolState.terminalState residual.program terminal))) :=
    ProtocolState.continuationDistribution_terminal setup.program profile _
      (residual.lift_terminal _ (ProtocolState.terminal_terminalState _ terminal))
  have readEq (final : setup.informationGraph.Config) : read final = (tailRead final).bind fun
    terminal =>
      ProtocolState.readout setup.program
        (residual.point.lift (ProtocolState.terminalState residual.program terminal)) := by
    have decoded := residual.point.terminal_readout final
    rw [← residual.reads.registry, ← residual.reads.revelations] at decoded
    rw [sourceServicePrefix?_terminal_readout] at decoded
    exact decoded
  change run.map read = _
  calc
    _ = run.bind (fun final => PMF.pure (read final)) := rfl
    _ = run.bind (fun final => (tailRead final).elim (PMF.pure none) terminalLaw) := by
      apply bind_congr_on_support _
      intro final _
      rw [readEq]
      cases result : tailRead final with
      | none => rfl
      | some terminal => exact (terminalEq terminal).symm
    _ = (run.map tailRead).bind (fun result => result.elim (PMF.pure none) terminalLaw) := by
      rw [PMF.bind_map]
      rfl
    _ = ((SourceProgram.runFrom residual.program residual.point.restProfile residual.source).map
        some).bind (fun result => result.elim (PMF.pure none) terminalLaw) := by
      change run.map tailRead = _ at compiled
      rw [compiled]
    _ = (SourceProgram.runFrom residual.program residual.point.restProfile residual.source).bind
        terminalLaw := by rw [PMF.bind_map]; rfl
    _ = _ := sourceDistribution
end Vegas

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A supported residual source step at a genuine intended prefix retains a genuine history. -/
theorem SourceResidual.intendedHistory_of_step
    {setup : Setup (Player := Player) (L := L)} [Fintype Player]
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (agrees : (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
    {rank : Nat} {ghost : setup.informationGraph.Config}
    (residual : SourceResidual setup (setup.decodeBehavioralProfile
      (CommitmentInterface.forfeiture setup.program) target) rank ghost)
    (history : setup.intendedProtocol.History)
    (historyAt : history.state = sourceServicePrefix? setup rank ghost)
    (after : ProtocolState residual.program)
    (selected : after ∈ (ProtocolState.behavioralStateStep residual.program
      residual.point.restProfile (ProtocolState.entry residual.program residual.source)).support) :
    ∃ next : setup.intendedProtocol.History, next.state = some (residual.point.lift after) := by
  classical
  let admission := CommitmentInterface.forfeiture setup.program
  let profile := setup.decodeBehavioralProfile admission target
  have permitted (who : Player) : (profile who).Admitted setup.program admission :=
    ((setup.behavioralPolicyEquiv admission who).symm (target who)).2
  have encoded : (fun who => setup.toProtocolBehavioralPolicy admission who (profile who)
      (permitted who)) = target :=
    funext fun who => (setup.behavioralPolicyEquiv admission who).apply_symm_apply (target who)
  have kernel := setup.behavioralStateStep_encoded_some admission profile permitted
    (residual.point.lift (ProtocolState.entry residual.program residual.source))
  rw [encoded] at kernel
  have original : history.state =
      some (residual.point.lift (ProtocolState.entry residual.program residual.source)) :=
    historyAt.trans residual.decode
  have wholeSelected : some (residual.point.lift after) ∈
      (setup.behavioralStateStep admission target history.state).support := by
    rw [original, kernel, residual.point.commutes, PMF.map_comp]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨after, selected, rfl⟩
  exact setup.intendedHistory_of_extending_step admission intended target agrees history
    (some (residual.point.lift after)) wholeSelected

/-- Any legal intended joint step retains a genuine history, including off-support choices. -/
theorem SourceResidual.intendedHistory_of_legal_step
    {setup : Setup (Player := Player) (L := L)}
    {profile : BehavioralProfile setup.program} {rank : Nat}
    {ghost : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank ghost)
    (history : setup.intendedProtocol.History)
    (historyAt : history.state = sourceServicePrefix? setup rank ghost)
    (joint : Player → Option (OwnAction Player L))
    (legal : setup.intendedProtocol.Legal history.state joint)
    (after : ProtocolState residual.program)
    (selected : after ∈ (ProtocolState.step residual.program
      (ProtocolState.entry residual.program residual.source) joint).support) :
    ∃ next : setup.intendedProtocol.History, next.state = some (residual.point.lift after) := by
  have original : history.state =
      some (residual.point.lift (ProtocolState.entry residual.program residual.source)) :=
    historyAt.trans residual.decode
  have wholeSelected : some (residual.point.lift after) ∈
      (setup.protocolStep history.state joint).support := by
    rw [original]
    change some (residual.point.lift after) ∈ ((ProtocolState.step setup.program
      (residual.point.lift (ProtocolState.entry residual.program residual.source))
      joint).map some).support
    rw [residual.point.steps, PMF.map_comp]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨after, selected, rfl⟩
  exact ⟨history.extend legal wholeSelected, rfl⟩

end Vegas

namespace Vegas

/-! ## From first-turn play to the source law

An equality of graph configuration laws gives one of typed readouts
(`Vegas.sourceReadout_distribution_of_config_distribution`).
-/

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

/-- Project a full ledger-to-graph configuration law through the typed terminal decoder.
The ledger clients and the reference graph profile can be arbitrary. -/
theorem sourceReadout_distribution_of_config_distribution
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {players : Player → (application setup timeouts leaks).Policy}
    (reference : setup.informationGraph.BehavioralProfile)
    (law : ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler
      players
      horizon).map (fun final => final.application.config) =
        ((setup.informationGraph.canonicalGame (setup.initialDistribution.map
          setup.eventInputs)).play
          reference).map Subtype.val) :
    ((application setup timeouts leaks).roundsFrom (initialDistribution setup) scheduler players
      horizon).map
        (fun final => sourceReadout setup timeouts leaks
          ((application setup timeouts leaks).finished final)) =
      ((setup.informationGraph.canonicalGame (setup.initialDistribution.map setup.eventInputs)).play
        reference).map (fun final => some (terminalConfig setup.program final)) := by
  let read := fun config : setup.informationGraph.Config => decodeConfig? setup.program
    setup.program (ContextRefs.initial setup.context (outputLayout setup.program))
    (Revelations.initial setup.context) [] (outputEmbedding setup.program) config.store
    config.history
  have native (final : (application setup timeouts leaks).Execution) :
      sourceReadout setup timeouts leaks ((application setup timeouts leaks).finished final) =
        read final.application.config := by
    change serviceSourceReadout setup setup.informationDependencies timeouts.duration leaks (some
      ⟨0, none, final⟩) = _
    rw [serviceSourceReadout_eq_decode]
  have mapped := (PMF.map_comp _ _ _).symm.trans
    ((congrArg (PMF.map read) law).trans (PMF.map_comp _ _ _))
  refine (map_congr_on_support _ fun final _ => native final).trans (mapped.trans ?_)
  let graphLaw := (setup.informationGraph.canonicalGame (setup.initialDistribution.map
    setup.eventInputs)).play reference
  exact map_congr_on_support graphLaw fun final _ => decodeConfig?_terminal setup.program final

end Vegas
