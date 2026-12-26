module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.ClientContinuation
public import Vegas.Game.ClientSpecification
public import Vegas.Game.IntendedHistory
public import Vegas.Game.OnePacket.Delivery.Preservation
public import Vegas.Game.OnePacket.Raw.Fidelity
public import Vegas.Game.OnePacket.Raw.RawDistribution
public import Vegas.Game.SourceServiceChoiceSupport

@[expose] public section

/-! # Sequential equilibria of a program on the audited raw ledger

Two steps compose. A sequential equilibrium of the program is played with one packet per event, and
the audit deters every other packet. So it is played on the raw ledger, with the same decisions and
beliefs and the same joint law of complete source configurations and settled payoffs, and nobody is
charged. Sequential rationality covers whole continuation policies in the supplied bounded raw menu.

* If players may omit actions, this holds for every equilibrium, also one in which players
  withhold (`Vegas.offered_raw_sequentialEquilibrium_preserved`). The private inputs are
  independent, and those of a player that has failed are irrelevant for the payoffs of the others.
* If everyone has to follow the rules, the initial law is arbitrary, and nobody defaults
  (`Vegas.intended_raw_sequentialEquilibrium_preserved`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "Initial" => initialDistribution setup

variable {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {excludedPayoff : Player → ℝ}

/-- The wire catalogue covers every binding value, so there are finitely many. -/
theorem LedgerSpec.finiteBindingTypes
    (spec : LedgerSpec setup timeouts leaks bounds horizon scheduler
      parameter utility excludedPayoff) : setup.program.FiniteBindingTypes :=
  sourceService_finiteBindingTypes setup (deps := setup.informationDependencies) bounds (by
    intro event
    have allValues := spec.outputValues event
    cases layout : setup.informationGraph.outputLayout event <;>
      first | trivial | simpa only [layout] using allValues)

/-- The encoded initial law retains every source input. With finitely many binding values this
bounds the entire history tree of the program, including off-path decisions. -/
theorem LedgerSpec.finiteSource
    (spec : LedgerSpec setup timeouts leaks bounds horizon scheduler
      parameter utility excludedPayoff) (omits : Bool) :
    Finite (setup.offeredProtocol omits).History := by
  have imageFinite := spec.finiteNature.initial_finite
  change ((setup.initialDistribution.map fun draw => EventGraphRuntime.State.initial
    (graph := setup.informationGraph) (setup.eventInputs draw)).support).Finite at imageFinite
  rw [PMF.support_map] at imageFinite
  have : setup.FiniteInitialSupport := ⟨imageFinite.of_finite_image (by
    intro x _ y _ same
    exact eventInputs_injective (congrArg
      (fun state : EventGraphRuntime.State setup.informationGraph => state.config.inputs) same))⟩
  exact setup.offered_finite_history omits spec.finiteBindingTypes

/-- **Sequential equilibria of a program in which players may omit actions are played on the raw
ledger**, with the decisions and beliefs of the program. A player that omits an action leaves with
its exit payoff. The joint law of source configurations and settled payoffs is the same, and nobody
is charged. -/
theorem offered_raw_sequentialEquilibrium_preserved
    (spec : LedgerSpec setup timeouts leaks bounds horizon scheduler
      parameter utility excludedPayoff)
    (independent : setup.IndependentInputs)
    (irrelevant : setup.FailedInputsIrrelevant parameter utility)
    {assessment : (setup.offeredModel true).BehavioralAssessment}
    (equilibrium : assessment.IsSequentialEquilibrium
      (setup.offeredModel_decisionRecall true).decisionInformationAntichain
      (setup.offered_bounded true).wellFoundedHistories
      (programPayoff parameter utility excludedPayoff)) :
    ∃ target : ((bounds.rawMenu timeouts leaks).information Initial horizon
        scheduler).BehavioralAssessment,
      AssessmentFidelity (.exits independent spec.finiteBindingTypes spec.wellFormed) timeouts leaks
        bounds horizon scheduler (bounds.rawMenu timeouts leaks) assessment target ∧
      target.IsSequentialEquilibrium
        ((bounds.rawMenu timeouts leaks).decisionInformationAntichain Initial horizon scheduler)
        ((bounds.rawMenu timeouts leaks).bounded Initial horizon scheduler).wellFoundedHistories
        (fun who final => spec.game.payoff who final.state) ∧
      (∀ final ∈ ((bounds.rawMenu timeouts leaks).run Initial horizon scheduler
          target.strategy).support, ∀ who,
        TerminalAudit.charge (application setup timeouts leaks).stateTraffic
          ((countAudit timeouts) leaks spec.game.evidenceService.sample) final.state who = 0) ∧
      ((bounds.rawMenu timeouts leaks).run Initial horizon scheduler target.strategy).bind
          (fun final => spec.game.observation final.state) =
        ((setup.offeredModel true).runBehavioral assessment.strategy
          (instructionCount setup.program + 1)).map
          (programReadoutExclusion setup parameter utility excludedPayoff) := by
  have := spec.finiteNature
  have := spec.finiteSource true
  obtain ⟨native, fidelity, rational, law⟩ := offered_onePacket_sequentialEquilibrium_preserved
    parameter utility excludedPayoff independent irrelevant spec.finiteBindingTypes spec.wellFormed
    spec.opportunity spec.inclusion spec.completes spec.timely spec.outputValues spec.capacity
    equilibrium
  obtain ⟨target, extension, sequential, clean, -, joint⟩ :=
    raw_sequentialEquilibrium_of_onePacket parameter utility excludedPayoff native rational
      spec.game.evidenceService spec.observationRate spec.deliveryRate spec.delivery_nonnegative
      spec.coverage spec.game.deposit spec.deposit_nonnegative spec.funded
  exact ⟨target, fidelity.raw extension,
    (target.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((bounds.rawMenu timeouts leaks).bounded Initial horizon scheduler).wellFoundedHistories
    ((bounds.rawMenu timeouts leaks).bounded Initial horizon scheduler) _).mpr sequential, clean,
    joint.trans law⟩

open Classical in
/-- An intended sequential equilibrium compiles to an actual native assessment
that is sequentially rational against every policy in the supplied bounded raw
menu and preserves the joint complete source configuration and settled payoff. -/
theorem intended_raw_sequentialEquilibrium_preserved
    (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
      parameter utility excludedPayoff)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    Nonempty (ClientCompilation spec intended) := by
  let := spec.finiteNature
  let := spec.finiteSource false
  obtain ⟨native, fidelity, nativeSE, nativeClear, nativeDistribution⟩ :=
    intended_onePacket_sequentialEquilibrium_preserved (timeouts := timeouts) parameter utility
      excludedPayoff spec.wellFormed spec.opportunity
      spec.inclusion spec.completes spec.timely spec.exitBelow intended equilibrium
      spec.outputValues spec.capacity
  obtain ⟨target, refinement, targetSE, clean, states, joint⟩ :=
    raw_sequentialEquilibrium_of_onePacket (timeouts := timeouts) (initial := Initial)
      parameter utility excludedPayoff native nativeSE spec.game.evidenceService
      spec.observationRate spec.deliveryRate spec.delivery_nonnegative spec.coverage
      spec.game.deposit spec.deposit_nonnegative spec.funded
  have fullSE := (target.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((bounds.rawMenu timeouts leaks).bounded Initial horizon scheduler).wellFoundedHistories
    ((bounds.rawMenu timeouts leaks).bounded Initial horizon scheduler) _).mpr targetSE
  have fullNativeSE := (native.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((bounds.onePacketMenu timeouts leaks).bounded Initial horizon scheduler).wellFoundedHistories
    ((bounds.onePacketMenu timeouts leaks).bounded Initial horizon scheduler) _).mpr nativeSE
  let assessmentRefinement : ClientAssessmentRefinement setup timeouts leaks bounds horizon
      scheduler intended target := ⟨native, fidelity, refinement,
    MessageBounds.ExtendsOnePacketAssessment.runFrom_history_map bounds timeouts leaks Initial
      horizon scheduler refinement⟩
  refine ⟨⟨target, assessmentRefinement, fullNativeSE, fullSE,
    assessmentRefinement.continuation_correct spec, ?_, clean, joint.trans nativeDistribution⟩⟩
  intro final supported control current
  let raw := bounds.rawMenu timeouts leaks
  let normalize := ((reactiveNormalization timeouts) leaks).state
  have represented : normalize final.state ∈
      (((raw.information Initial horizon scheduler).runBehavioral target.strategy
        (2 * horizon + 1)).map (fun history => normalize history.state)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
  rw [states] at represented
  obtain ⟨original, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp represented
  rw [current] at same
  exact nativeClear original reached
    { control with execution :=
      ((reactiveNormalization timeouts) leaks).execution control.execution } same

end Vegas
