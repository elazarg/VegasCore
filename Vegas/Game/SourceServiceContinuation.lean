module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphSourceResidual
public import Vegas.Pending.ExclusionCompletion
public import Vegas.Game.SourceStateKernel
public import Vegas.EventGraph.OwnedStep
public import Vegas.Game.IntendedSourceProfile
public import Vegas.Compile.EventGraphDistribution

@[expose] public section

/-! # Full source continuations at compiled graph checkpoints

The suffix correspondence and source-position embedding identify the ordinary
graph runner's full terminal readout with the source continuation. Public defaults,
actual own choices and source metadata travel through the same configuration reader.
No additional source transition system or readout is introduced.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraphRuntime GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {profile : BehavioralProfile setup.program}

/-- The whole-program terminal reader factors through the existing suffix
configuration reader and the source-position embedding. -/
theorem SourceResidual.terminal_readout {rank : Nat} {config : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank config) (final : setup.informationGraph.Config) :
    setup.protocolReadout (sourceServicePrefix? setup (eventCount setup.program) final) =
      (decodeConfig? setup.program residual.program residual.refs residual.source.revelations
        residual.source.registry residual.embedding final.store final.history).bind fun terminal =>
          ProtocolState.readout setup.program
            (residual.lift (ProtocolState.terminalState residual.program terminal)) := by
  have count := residual.aligned.graphSuffix.countEq
  change rank + eventCount residual.program = eventCount setup.program at count
  have transport := residual.transport (eventCount residual.program) final.store
    (decodeHistory setup.program final.history) final.defaults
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
    decodeConfig? setup.program residual.program residual.refs residual.source.revelations
      residual.source.registry residual.embedding final.store final.history
  let law := fun point : ProtocolState residual.program =>
    (ProtocolState.continuationDistribution setup.program profile (residual.lift point)).map some
  let terminalLaw := fun terminal => law (ProtocolState.terminalState residual.program terminal)
  have harmonic : ∀ point, (ProtocolState.behavioralStateStep residual.program
      residual.residualProfile point).bind law = law point := by
    intro point
    have one := congrArg
      (fun distribution : PMF (ProtocolState setup.program) => distribution.bind
        (fun target => (ProtocolState.continuationDistribution setup.program profile target).map
          some))
      (residual.commutes point)
    have stable := congrArg (fun distribution => distribution.map some)
      (ProtocolState.behavioralStateStep_continuation setup.program profile (residual.lift point))
    simp only [PMF.bind_map, PMF.map_bind] at one stable
    exact one.symm.trans stable
  have sourceDistribution : (SourceProgram.runFrom residual.program residual.residualProfile
      residual.source).bind terminalLaw = sourceContinuation setup profile rank config := by
    have evaluated := ProtocolState.continuationDistribution_bind_terminal residual.program
      residual.residualProfile law harmonic (ProtocolState.entry residual.program residual.source)
    rw [ProtocolState.continuationDistribution_entry] at evaluated
    change (SourceProgram.runFrom residual.program residual.residualProfile
      residual.source).bind terminalLaw =
        (setup.continuationDistribution profile (sourceServicePrefix? setup rank config)).map some
    rw [residual.decode]
    exact evaluated
  have history := residual.checkpoint.history
  have compiled := CompiledPolicySuffix.runFrom_remaining_distribution setup.program profile
    residual.program residual.residualProfile residual.refs residual.source residual.embedding
    residual.refsBefore rank residual.aligned config residual.checkpoint.ordered
    residual.checkpoint.agrees history residual.checkpoint.defaults
  have terminalEq (terminal : SourceProgram.Config Player L residual.program.terminalCtx) :
      terminalLaw terminal = PMF.pure (ProtocolState.readout setup.program
        (residual.lift (ProtocolState.terminalState residual.program terminal))) :=
    ProtocolState.continuationDistribution_terminal setup.program profile _
      (residual.lift_terminal _ (ProtocolState.terminal_terminalState _ terminal))
  have readEq (final : setup.informationGraph.Config) : read final = (tailRead final).bind fun
    terminal =>
      ProtocolState.readout setup.program
        (residual.lift (ProtocolState.terminalState residual.program terminal)) := by
    have decoded := residual.terminal_readout final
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
    _ = ((SourceProgram.runFrom residual.program residual.residualProfile residual.source).map
        some).bind (fun result => result.elim (PMF.pure none) terminalLaw) := by
      change run.map tailRead = _ at compiled
      rw [compiled]
    _ = (SourceProgram.runFrom residual.program residual.residualProfile residual.source).bind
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
      residual.residualProfile (ProtocolState.entry residual.program residual.source)).support) :
    ∃ next : setup.intendedProtocol.History, next.state = some (residual.lift after) := by
  classical
  let admission := CommitmentInterface.forfeiture setup.program
  let profile := setup.decodeBehavioralProfile admission target
  have permitted (who : Player) : (profile who).Admitted setup.program admission :=
    ((setup.behavioralPolicyEquiv admission who).symm (target who)).2
  have encoded : (fun who => setup.toProtocolBehavioralPolicy admission who (profile who)
      (permitted who)) = target :=
    funext fun who => (setup.behavioralPolicyEquiv admission who).apply_symm_apply (target who)
  have kernel := setup.behavioralStateStep_encoded_some admission profile permitted
    (residual.lift (ProtocolState.entry residual.program residual.source))
  rw [encoded] at kernel
  have original : history.state =
      some (residual.lift (ProtocolState.entry residual.program residual.source)) :=
    historyAt.trans residual.decode
  have wholeSelected : some (residual.lift after) ∈
      (setup.behavioralStateStep admission target history.state).support := by
    rw [original, kernel, residual.commutes, PMF.map_comp]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨after, selected, rfl⟩
  exact setup.intendedHistory_of_extending_step admission intended target agrees history
    (some (residual.lift after)) wholeSelected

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
    ∃ next : setup.intendedProtocol.History, next.state = some (residual.lift after) := by
  have original : history.state =
      some (residual.lift (ProtocolState.entry residual.program residual.source)) :=
    historyAt.trans residual.decode
  have wholeSelected : some (residual.lift after) ∈
      (setup.protocolStep history.state joint).support := by
    rw [original]
    change some (residual.lift after) ∈ ((ProtocolState.step setup.program
      (residual.lift (ProtocolState.entry residual.program residual.source))
      joint).map some).support
    rw [residual.steps, PMF.map_comp]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨after, selected, rfl⟩
  exact ⟨history.extend legal wholeSelected, rfl⟩

end Vegas

namespace Vegas

open SourceProgram GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- An owned graph completion and its supported residual source step decode to the same point. -/
theorem SourceResidual.decode_of_actor_step
    {setup : Setup (Player := Player) (L := L)}
    {profile : BehavioralProfile setup.program} {rank : Nat}
    {before : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank before)
    (event : setup.informationGraph.EventId) (ready : before.cut.Ready event)
    (action : setup.informationGraph.Action event) (after : setup.informationGraph.Config)
    (member : after ∈ (before.step event ready action).support)
    (actor : Player) (owned : setup.informationGraph.actor? event = some actor)
    (sourceAfter : ProtocolState residual.program)
    (sourceSelected : sourceAfter ∈ (ProtocolState.step residual.program
      (ProtocolState.entry residual.program residual.source)
      (fun _ => decodeEventAction setup.program event action)).support) :
    sourceServicePrefix? setup (rank + 1) after = some (residual.lift sourceAfter) := by
  classical
  obtain ⟨next, _, mass⟩ := residual.step_mass event ready action after member
  obtain ⟨value, pure⟩ := before.step_eq_pure_of_actor event ready action actor owned
  have afterEq : after = value := by
    rwa [pure, PMF.mem_support_pure_iff] at member
  let law := ProtocolState.step setup.program
    (residual.lift (ProtocolState.entry residual.program residual.source))
    (fun _ => decodeEventAction setup.program event action)
  let point := next.lift (ProtocolState.entry next.program next.source)
  have one : law point = 1 := mass.trans (by rw [pure, afterEq, PMF.pure_apply_self])
  have singleton := (PMF.apply_eq_one_iff law point).mp one
  have lifted : residual.lift sourceAfter ∈ law.support := by
    change residual.lift sourceAfter ∈ (ProtocolState.step setup.program
      (residual.lift (ProtocolState.entry residual.program residual.source))
      (fun _ => decodeEventAction setup.program event action)).support
    rw [residual.steps]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨sourceAfter, sourceSelected, rfl⟩
  rw [singleton, Set.mem_singleton_iff] at lifted
  exact next.decode.trans (congrArg some lifted.symm)

end Vegas
