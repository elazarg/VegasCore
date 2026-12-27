module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Continuation
public import Vegas.Game.Client.Specification
public import Vegas.Game.Program.AbstractHistory
public import Vegas.Game.OnePacket.Delivery.Preservation
public import Vegas.Game.OnePacket.Raw.Client
public import Vegas.Game.OnePacket.Raw.Fidelity
public import Vegas.Game.OnePacket.Raw.Distribution
public import Vegas.Game.Ledger.ChoiceSupport

@[expose] public section

/-! # Sequential equilibria of a program on the audited raw ledger

Two steps compose. A sequential equilibrium of the program is played with one packet per event, and
the audit deters every other packet. So it is played on the raw ledger, with the same decisions and
beliefs and the same joint law of complete source configurations and settled payoffs, and nobody is
charged. Sequential rationality covers whole continuation policies in the supplied bounded raw menu.

* If players may omit actions, this holds for every equilibrium, also one in which players
  withhold (`Vegas.offered_raw_sequentialEquilibrium_preserved`). The private inputs are
  independent, and those of a player that has failed are irrelevant for the payoffs of the others.
* If everyone has to follow the rules, the initial law is arbitrary, and nobody is disqualified
  (`Vegas.abstract_raw_sequentialEquilibrium_preserved`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

local notation "Initial" => initialDistribution setup

variable {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}

/-- The wire catalogue covers every binding value, so there are finitely many. -/
theorem LedgerSpec.finiteBindingTypes
    (spec : LedgerSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff) : setup.program.FiniteBindingTypes :=
  finiteBindingTypes_of_initialValues setup (deps := setup.programOrderDependencies) bounds (by
    intro event
    have allValues := spec.outputValues event
    cases layout : setup.programOrderGraph.outputLayout event <;>
      first | trivial | simpa only [layout] using allValues)

/-- The encoded initial law retains every source input. With finitely many binding values this
bounds the entire history tree of the program, including off-path decisions. -/
theorem LedgerSpec.finiteSource
    (spec : LedgerSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff) (omits : Bool) :
    Finite (setup.offeredProtocol omits).History := by
  have imageFinite := spec.finiteNature.initial_finite
  rw [initialDistribution, ledgerInitialDistribution, PMF.map_comp, PMF.support_map] at imageFinite
  have : setup.FiniteInitialSupport := ⟨imageFinite.of_finite_image (by
    intro x _ y _ same
    exact eventInputs_injective (congrArg
      (fun state : Ledger.State setup.programOrderGraph => state.config.inputs) same))⟩
  exact setup.offered_finite_history omits spec.finiteBindingTypes

/-- **Sequential equilibria of a program in which players may omit actions are played on the raw
ledger**, by clients of the strategies and with the decisions and beliefs of the program. A player
that omits an action leaves with its disqualification utility. The joint law of source
configurations and settled payoffs is the same, and nobody is charged. -/
theorem offered_raw_sequentialEquilibrium_preserved
    (spec : LedgerSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (independent : setup.IndependentInputs)
    (irrelevant : setup.FailedInputsIrrelevant parameter utility)
    {assessment : setup.omissionModel.BehavioralAssessment}
    (equilibrium : assessment.IsSequentialEquilibrium
      (setup.offeredModel_decisionRecall true).decisionInformationAntichain
      (setup.offered_bounded true).wellFoundedHistories
      (programPayoff parameter utility disqualifiedPayoff)) :
    ∃ target : ((bounds.rawMenu deadlines leaks).information Initial horizon
        builder).BehavioralAssessment,
      (∃ filling : ClientFilling (.omissions independent spec.finiteBindingTypes spec.wellFormed)
        deadlines leaks bounds horizon builder, target.strategy = rawClient filling
        assessment.strategy) ∧
      AssessmentFidelity (.omissions independent spec.finiteBindingTypes spec.wellFormed) deadlines
        leaks bounds horizon builder (bounds.rawMenu deadlines leaks) assessment target ∧
      target.IsSequentialEquilibrium
        ((bounds.rawMenu deadlines leaks).decisionInformationAntichain Initial horizon builder)
        ((bounds.rawMenu deadlines leaks).bounded Initial horizon builder).wellFoundedHistories
        (fun who final => spec.game.payoff who final.state) ∧
      (∀ final ∈ ((bounds.rawMenu deadlines leaks).run Initial horizon builder
          target.strategy).support, ∀ who,
        TerminalAudit.charge (application setup deadlines leaks).stateTraffic
          (countAudit deadlines leaks spec.game.evidenceCollector.sample) final.state who = 0) ∧
      ((bounds.rawMenu deadlines leaks).run Initial horizon builder target.strategy).bind
          (fun final => spec.game.observation final.state) =
        (setup.omissionModel.runBehavioral assessment.strategy
          (instructionCount setup.program + 1)).map
          (programReadoutDisqualification setup parameter utility disqualifiedPayoff) := by
  have := spec.finiteNature
  have := spec.finiteSource true
  obtain ⟨onLedger, client, fidelity, rational, law⟩ :=
    offered_onePacket_sequentialEquilibrium_preserved parameter utility disqualifiedPayoff
      independent irrelevant spec.finiteBindingTypes spec.wellFormed spec.reaction
      spec.inclusion spec.completes spec.meets spec.outputValues spec.capacity equilibrium
  obtain ⟨target, extension, sequential, clean, -, joint⟩ :=
    raw_sequentialEquilibrium_of_onePacket parameter utility disqualifiedPayoff onLedger rational
      spec.game.evidenceCollector spec.observationRate spec.deliveryRate spec.delivery_nonnegative
      spec.coverage spec.game.deposit spec.deposit_nonnegative spec.funded
  exact ⟨target, exists_rawClient_of_extends extension client, fidelity.raw extension,
    (target.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((bounds.rawMenu deadlines leaks).bounded Initial horizon builder).wellFoundedHistories
    ((bounds.rawMenu deadlines leaks).bounded Initial horizon builder) _).mpr sequential, clean,
    joint.trans law⟩

open Classical in
/-- An abstract sequential equilibrium compiles to an actual ledger assessment
that is sequentially rational against every policy in the supplied bounded raw
menu and preserves the joint complete source configuration and settled payoff. -/
theorem abstract_raw_sequentialEquilibrium_preserved
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract) :
    Nonempty (ClientCompilation spec abstract) := by
  let := spec.finiteNature
  let := spec.finiteSource false
  obtain ⟨onLedger, fidelity, ledgerSE, ledgerClear, ledgerDistribution⟩ :=
    abstract_onePacket_sequentialEquilibrium_preserved (deadlines := deadlines) parameter utility
      disqualifiedPayoff spec.wellFormed spec.reaction
      spec.inclusion spec.completes spec.meets spec.disqualifiedPayoff_le abstract equilibrium
      spec.outputValues spec.capacity
  obtain ⟨target, refinement, targetSE, clean, states, joint⟩ :=
    raw_sequentialEquilibrium_of_onePacket (deadlines := deadlines) (initial := Initial)
      parameter utility disqualifiedPayoff onLedger ledgerSE spec.game.evidenceCollector
      spec.observationRate spec.deliveryRate spec.delivery_nonnegative spec.coverage
      spec.game.deposit spec.deposit_nonnegative spec.funded
  have fullSE := (target.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((bounds.rawMenu deadlines leaks).bounded Initial horizon builder).wellFoundedHistories
    ((bounds.rawMenu deadlines leaks).bounded Initial horizon builder) _).mpr targetSE
  have fullLedgerSE := (onLedger.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((bounds.onePacketMenu deadlines leaks).bounded Initial horizon builder).wellFoundedHistories
    ((bounds.onePacketMenu deadlines leaks).bounded Initial horizon builder) _).mpr ledgerSE
  let assessmentRefinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon
      builder abstract target := ⟨onLedger, fidelity, refinement,
    MessageBounds.ExtendsOnePacketAssessment.runFrom_history_map bounds deadlines leaks Initial
      horizon builder refinement⟩
  refine ⟨⟨target, assessmentRefinement, fullLedgerSE, fullSE,
    assessmentRefinement.continuation_correct spec, ?_, clean, joint.trans ledgerDistribution⟩⟩
  intro final supported control current
  let raw := bounds.rawMenu deadlines leaks
  let normalize := (reactiveNormalization deadlines leaks).state
  have represented : normalize final.state ∈
      (((raw.information Initial horizon builder).runBehavioral target.strategy
        (2 * horizon + 1)).map (fun history => normalize history.state)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
  rw [states] at represented
  obtain ⟨original, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp represented
  rw [current] at same
  exact ledgerClear original reached
    { control with execution :=
      (reactiveNormalization deadlines leaks).execution control.execution } same

end Vegas
