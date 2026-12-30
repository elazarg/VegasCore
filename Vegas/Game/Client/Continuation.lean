module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Specification
public import Vegas.Game.OnePacket.Raw.ContinuationPayoff
public import Vegas.Game.OnePacket.Replay

@[expose] public section

/-! # Audited continuations on the ledger with the actual settled payoff -/

noncomputable section

namespace Vegas

open SourceProgram Interaction Ledger GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Protocol.InformationModel
  GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup deadlines leaks
local notation "one" => bounds.onePacketMenu deadlines leaks
local notation "raw" => bounds.rawMenu deadlines leaks
local notation "N" => onePacketModel setup deadlines leaks bounds Initial horizon builder
local notation "R" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) (initialDistribution setup) horizon builder
local notation "EP" => ReactiveApplication.ResponseMenu.protocol
  (bounds.onePacketMenu deadlines leaks) (initialDistribution setup) horizon builder
local notation "RP" => ReactiveApplication.ResponseMenu.protocol
  (bounds.rawMenu deadlines leaks) (initialDistribution setup) horizon builder

/-- Every represented raw continuation is free of audit charges and retains
the complete normalized terminal history jointly with its realized settlement. -/
theorem ClientAssessmentRefinement.continuation_settlement
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    {abstract : setup.abstractModel.BehavioralAssessment} {target : (R).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract target)
    (ledgerStart : (EP).History) (rawStart : (RP).History)
    (same : (reactiveNormalization deadlines leaks).history (raw)
      (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history ledgerStart) :
    (∀ final ∈ ((raw).runFrom Initial horizon builder target.strategy rawStart).support,
      ∀ who, TerminalAudit.charge (app).stateTraffic
        (countAudit deadlines leaks spec.game.evidenceCollector.sample) final.state who = 0) ∧
    ((raw).runFrom Initial horizon builder target.strategy rawStart).bind (fun final =>
      (spec.game.settlement final.state).map fun payoffs =>
        ((reactiveNormalization deadlines leaks).history (raw)
          (bounds.rawMenu_recall deadlines leaks) Initial horizon builder final, payoffs)) =
      ((one).runFrom Initial horizon builder refinement.onLedger.strategy ledgerStart).map
        (fun final =>
          ((bounds.onePacketRestriction deadlines leaks Initial horizon builder).history final,
            disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
              final.state)) := by
  let normalize := (reactiveNormalization deadlines leaks).history (raw)
    (bounds.rawMenu_recall deadlines leaks) Initial horizon builder
  let embed := (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history
  let ledgerRun := (one).runFrom Initial horizon builder refinement.onLedger.strategy ledgerStart
  let rawRun := (raw).runFrom Initial horizon builder target.strategy rawStart
  let base := disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
  have histories : rawRun.map normalize = ledgerRun.map embed :=
    refinement.continuation ledgerStart rawStart same
  have chargeZero (final : (RP).History) (supported : final ∈ rawRun.support) (who : Player) :
      TerminalAudit.charge (app).stateTraffic
        (countAudit deadlines leaks spec.game.evidenceCollector.sample) final.state who = 0 := by
    have member : normalize final ∈ (ledgerRun.map embed).support := by
      rw [← histories]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
    obtain ⟨sourceFinal, _sourceSupported, sourceEq⟩ := (PMF.mem_support_map_iff _ _ _).mp member
    have stateEq : sourceFinal.state = (reactiveNormalization deadlines leaks).state
        final.state := congrArg History.state sourceEq
    have clean := bounds.onePacketMenu_countCharge_zero deadlines leaks Initial horizon builder
      spec.game.evidenceCollector sourceFinal who
    rw [stateEq] at clean
    simpa only [TerminalAudit.charge, (app).stateTraffic_normalization
      (reactiveNormalization deadlines leaks)] using clean
  refine ⟨chargeZero, ?_⟩
  have normalBase (final : (RP).History) : base (normalize final).state = base final.state :=
    disqualificationBase_normalization setup deadlines parameter utility disqualifiedPayoff leaks
      final.state
  have retainedBase (final : (EP).History) : base (embed final).state = base final.state := rfl
  calc
    _ = rawRun.map (fun final => (normalize final, base final.state)) := by
      rw [← PMF.bind_pure_comp]
      apply bind_congr_on_support
      intro final supported
      have settled : spec.game.settlement final.state = PMF.pure (base final.state) :=
        TerminalAudit.settlement_clean base (app).stateTraffic
          (countAudit deadlines leaks spec.game.evidenceCollector.sample)
          spec.game.deposit final.state (chargeZero final supported)
      rw [settled, PMF.pure_map]
      rfl
    _ = _ := by
      have transported := congrArg (fun law => law.map (fun final => (final, base final.state)))
        histories
      simpa only [PMF.map_comp, Function.comp_def, normalBase, retainedBase] using transported

omit [Fintype Player] in
/-- Every configuration in a continuation of the abstract game from an actually reached
regular point has no disqualification or failed reveal. -/
theorem abstractOpening_continuation_clean
    [Finite Player] (wellFormed : setup.WellFormed)
    (abstract : ∀ who, setup.abstractModel.BehavioralPolicy who)
    (point : ProtocolState setup.program) (reached : AbstractReached setup point)
    (terminal : Config Player L setup.program.terminalCtx)
    (supported : terminal ∈ (setup.continuationDistribution
      (setup.abstractOpeningProfile abstract) (some point)).support) :
    terminal.disqualified = ∅ ∧
      ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0 := by
  let := Fintype.ofFinite Player
  obtain ⟨history, state⟩ := reached
  have law := setup.abstractOpeningProfile_runFrom wellFormed abstract
    (setup.protocolRemaining history.state) history le_rfl
  have observed : some terminal ∈ ((setup.continuationDistribution
      (setup.abstractOpeningProfile abstract) history.state).map some).support := by
    rw [state]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨terminal, supported, rfl⟩
  rw [← law] at observed
  obtain ⟨final, _finalSupport, read⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  exact ⟨Finset.eq_empty_iff_forall_notMem.mpr fun who =>
    setup.not_disqualified_of_regularState (setup.regularState_trace wellFormed final.trace)
      who read, setup.abstract_no_failed_reveals wellFormed final read⟩

/-- The exact source configuration and ordinary utility law at a clean
boundary is also the actual raw realized-settlement law. -/
theorem ClientAssessmentRefinement.continuation_source_settlement
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    {abstract : setup.abstractModel.BehavioralAssessment} {target : (R).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract target)
    (ledgerStart : (EP).History) (rawStart : (RP).History)
    (same : (reactiveNormalization deadlines leaks).history (raw)
      (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history ledgerStart)
    (rank : Nat) (anchor : (app).Execution)
    (state : ledgerStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup deadlines leaks horizon builder rank anchor)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank anchor.application.config = some point)
    (valid : ProtocolState.Regular setup.program point) :
    ((raw).runFrom Initial horizon builder target.strategy rawStart).bind
        (fun final => spec.game.observation final.state) =
      (setup.continuationDistribution (setup.abstractOpeningProfile abstract.strategy)
        (some point)).map
        (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal))) := by
  have settled := (refinement.continuation_settlement spec ledgerStart rawStart same).2
  have projected := congrArg (PMF.map (fun output =>
    (sourceConfig? setup deadlines leaks output.1.state, output.2))) settled
  have normalRead (history : (RP).History) :
      sourceConfig? setup deadlines leaks
        ((reactiveNormalization deadlines leaks).history (raw)
          (bounds.rawMenu_recall deadlines leaks) Initial horizon builder history).state =
      sourceConfig? setup deadlines leaks history.state := by
    change sourceConfig? setup deadlines leaks
      ((reactiveNormalization deadlines leaks).state history.state) = _
    cases history.state <;> rfl
  have retainedRead (history : (EP).History) :
      sourceConfig? setup deadlines leaks
        ((bounds.onePacketRestriction deadlines leaks Initial horizon builder).history
          history).state = sourceConfig? setup deadlines leaks history.state := rfl
  have ledgerDistribution := refinement.fidelity.continuation_jointDistribution parameter utility
    disqualifiedPayoff
    rank ledgerStart anchor state boundary point decoded valid
  have jointConfig :
      ((raw).runFrom Initial horizon builder target.strategy rawStart).bind
        (fun final => spec.game.observation final.state) =
      ((one).runFrom Initial horizon builder refinement.onLedger.strategy ledgerStart).map
        (ledgerConfigAndPayoffs setup deadlines leaks bounds Initial horizon builder parameter
          utility disqualifiedPayoff) := by
    change ((raw).runFrom Initial horizon builder target.strategy rawStart).bind
        (fun final => (spec.game.settlement final.state).map
          (fun payoffs => (sourceConfig? setup deadlines leaks final.state, payoffs))) =
      ((one).runFrom Initial horizon builder refinement.onLedger.strategy ledgerStart).map
        (fun final => (sourceConfig? setup deadlines leaks final.state,
          disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
            final.state))
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, normalRead,
      retainedRead] using projected
  refine jointConfig.trans (ledgerDistribution.trans ?_)
  apply map_congr_on_support
  intro terminal supported
  have reached := abstractReached_of_reachedBoundary spec.wellFormed rank ledgerStart anchor
    state boundary point decoded valid
  have clean := abstractOpening_continuation_clean spec.wellFormed abstract.strategy point
    reached terminal supported
  apply Prod.ext
  · rfl
  · funext who
    exact disqualificationTerminalUtility_of_not_disqualified setup parameter utility
      disqualifiedPayoff
      (by rw [clean.1]; exact Finset.notMem_empty who)

/-- Every supported raw continuation from a represented clean source boundary
finishes with a complete terminal configuration, no disqualifications and no failed reveal. -/
theorem ClientAssessmentRefinement.continuation_source_clean
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    {abstract : setup.abstractModel.BehavioralAssessment} {target : (R).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract target)
    (ledgerStart : (EP).History) (rawStart : (RP).History)
    (same : (reactiveNormalization deadlines leaks).history (raw)
      (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history ledgerStart)
    (rank : Nat) (anchor : (app).Execution)
    (state : ledgerStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup deadlines leaks horizon builder rank anchor)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank anchor.application.config = some point)
    (valid : ProtocolState.Regular setup.program point) :
    ∀ final ∈ ((raw).runFrom Initial horizon builder target.strategy rawStart).support,
      ∃ (control : (app).Control) (terminal : Config Player L setup.program.terminalCtx),
        final.state = some control ∧
        sourceConfig? setup deadlines leaks final.state = some terminal ∧
        control.execution.application.config.disqualified = ∅ ∧
        (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) := by
  have settled := refinement.continuation_source_settlement spec ledgerStart rawStart same rank
    anchor state boundary point decoded valid
  have configLaw :
      ((raw).runFrom Initial horizon builder target.strategy rawStart).map
        (fun final => sourceConfig? setup deadlines leaks final.state) =
      (setup.continuationDistribution (setup.abstractOpeningProfile abstract.strategy)
        (some point)).map
        some := by
    have projected := congrArg (PMF.map Prod.fst) settled
    have forgetSettlement (final : (RP).History) :
        (spec.game.observation final.state).map Prod.fst =
          PMF.pure (sourceConfig? setup deadlines leaks final.state) := by
      rw [ClientGame.observation, PMF.map_comp]
      exact PMF.map_const _ _
    have forgetLaw :
        ((raw).runFrom Initial horizon builder target.strategy rawStart).bind
          (fun final => PMF.pure (sourceConfig? setup deadlines leaks final.state)) =
        ((raw).runFrom Initial horizon builder target.strategy rawStart).map
          (fun final => sourceConfig? setup deadlines leaks final.state) :=
      PMF.bind_pure_comp _ _
    apply forgetLaw.symm.trans
    simpa only [PMF.map_bind, forgetSettlement, PMF.map_comp, Function.comp_def] using projected
  have reached := abstractReached_of_reachedBoundary spec.wellFormed rank ledgerStart anchor
    state boundary point decoded valid
  intro final supported
  have observed : sourceConfig? setup deadlines leaks final.state ∈
      ((setup.continuationDistribution (setup.abstractOpeningProfile abstract.strategy)
        (some point)).map some).support := by
    rw [← configLaw]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
  obtain ⟨terminal, sourceSupport, decodedFinal⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  have sourceClean := abstractOpening_continuation_clean spec.wellFormed abstract.strategy point
    reached terminal sourceSupport
  have read : sourceConfig? setup deadlines leaks final.state = some terminal := decodedFinal.symm
  cases current : final.state with
  | none =>
      rw [current] at read
      cases read
  | some control =>
      have readAt : sourceConfig? setup deadlines leaks (some control) = some terminal := by
        rw [← current]
        exact read
      have disqualifications := ledgerSourceConfig?_disqualifications setup
          setup.programOrderDependencies
        deadlines.duration leaks
        control terminal readAt
      exact ⟨control, terminal, rfl, readAt,
        (congrArg Disqualifications.disqualified disqualifications).symm.trans sourceClean.1,
          sourceClean.2⟩

/-- Decoding the selected raw strategy preserves the complete abstract joint
source-configuration and realized-settlement law from every represented clean boundary. -/
theorem ClientAssessmentRefinement.ledger_continuation_source_settlement
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    {abstract : setup.abstractModel.BehavioralAssessment} {target : (R).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract target)
    (ledgerStart : (EP).History) (rawStart : (RP).History)
    (same : (reactiveNormalization deadlines leaks).history (raw)
      (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history ledgerStart)
    (rank : Nat) (anchor : (app).Execution)
    (state : ledgerStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup deadlines leaks horizon builder rank anchor)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank anchor.application.config = some point)
    (valid : ProtocolState.Regular setup.program point) :
    ((app).finish Initial horizon builder
      ((raw).decodeProfile Initial horizon builder target.strategy) rawStart.state).bind
        spec.game.observation =
      (setup.continuationDistribution (setup.abstractOpeningProfile abstract.strategy)
        (some point)).map
        (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal))) := by
  have onLedger := congrArg (fun law => law.bind spec.game.observation)
    ((raw).runFrom_stateDistribution Initial horizon builder target.strategy rawStart)
  rw [PMF.bind_map] at onLedger
  exact onLedger.symm.trans (refinement.continuation_source_settlement spec ledgerStart rawStart
    same rank anchor state boundary point decoded valid)

/-- Every decoded ledger continuation from represented starts incurs no audit charge. -/
theorem ClientAssessmentRefinement.ledger_continuation_noCharges
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    {abstract : setup.abstractModel.BehavioralAssessment} {target : (R).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract target)
    (ledgerStart : (EP).History) (rawStart : (RP).History)
    (same : (reactiveNormalization deadlines leaks).history (raw)
      (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history ledgerStart)
    (outcome : (app).ProtocolState)
    (supported : outcome ∈ ((app).finish Initial horizon builder
      ((raw).decodeProfile Initial horizon builder target.strategy) rawStart.state).support)
    (who : Player) :
    TerminalAudit.charge (app).stateTraffic
      (countAudit deadlines leaks spec.game.evidenceCollector.sample) outcome who = 0 := by
  rw [← (raw).runFrom_stateDistribution Initial horizon builder target.strategy rawStart]
    at supported
  obtain ⟨final, member, current⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  rw [← current]
  exact (refinement.continuation_settlement spec ledgerStart rawStart same).1 final member who

/-- Every supported decoded ledger continuation from a represented clean
source boundary has a complete terminal configuration, no disqualification and no failed reveal. -/
theorem ClientAssessmentRefinement.ledger_continuation_source_clean
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    {abstract : setup.abstractModel.BehavioralAssessment} {target : (R).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract target)
    (ledgerStart : (EP).History) (rawStart : (RP).History)
    (same : (reactiveNormalization deadlines leaks).history (raw)
      (bounds.rawMenu_recall deadlines leaks) Initial horizon builder rawStart =
      (bounds.onePacketRestriction deadlines leaks Initial horizon builder).history ledgerStart)
    (rank : Nat) (anchor : (app).Execution)
    (state : ledgerStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup deadlines leaks horizon builder rank anchor)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank anchor.application.config = some point)
    (valid : ProtocolState.Regular setup.program point)
    (outcome : (app).ProtocolState)
    (supported : outcome ∈ ((app).finish Initial horizon builder
      ((raw).decodeProfile Initial horizon builder target.strategy) rawStart.state).support) :
    ∃ (control : (app).Control) (terminal : Config Player L setup.program.terminalCtx),
      outcome = some control ∧
      sourceConfig? setup deadlines leaks outcome = some terminal ∧
      control.execution.application.config.disqualified = ∅ ∧
      (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) := by
  rw [← (raw).runFrom_stateDistribution Initial horizon builder target.strategy rawStart]
    at supported
  obtain ⟨final, member, current⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  simpa only [current] using refinement.continuation_source_clean spec ledgerStart rawStart same
    rank anchor state boundary point decoded valid final member

/-- The actual settled continuation contract holds for the same semantic
assessment refinement at every matching pair of legal histories. -/
theorem ClientAssessmentRefinement.continuation_correct
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    {abstract : setup.abstractModel.BehavioralAssessment} {target : (R).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract target) :
    ClientContinuationCorrectness spec.game abstract target refinement := by
  intro ledgerStart rawStart same
  obtain ⟨charges, histories⟩ := refinement.continuation_settlement spec ledgerStart rawStart same
  refine ⟨charges, histories, ?_⟩
  intro rank anchor state boundary point decoded valid
  exact ⟨refinement.continuation_source_clean spec ledgerStart rawStart same rank anchor state
    boundary point decoded valid,
    refinement.continuation_source_settlement spec ledgerStart rawStart same rank anchor state
      boundary point decoded valid⟩

end Vegas
