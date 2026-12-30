module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Compilation.Sequential
public import Vegas.Game.Client.Continuation
public import Vegas.Game.Client.Specification
public import Vegas.Game.Program.AbstractHistory
public import Vegas.Game.OnePacket.Delivery.Preservation
public import Vegas.Game.OnePacket.Raw.AssessmentExtension
public import Vegas.Game.OnePacket.Raw.Distribution
public import Vegas.Game.Ledger.ChoiceSupport

@[expose] public section

/-! # Strategic implementation by audited ledger clients

The abstract game, one-packet ledger and audited raw ledger share an observation
of the complete source configuration and settled payoffs. The two preservation
theorems compose through one ledger assessment, including its off-path decisions
and beliefs.
-/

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
local notation "raw" => bounds.rawMenu deadlines leaks
local notation "packetMenu" => bounds.onePacketMenu deadlines leaks
local notation "packetModel" => onePacketInformation setup deadlines leaks bounds horizon builder
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) Initial horizon builder
local notation "Outcome" => Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)

/-- The abstract sequential game read through the joint configuration/payoff law. -/
def SourceProgram.Setup.abstractImplementationProblem
    (setup : Setup (Player := Player) (L := L)) (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) :
    ImplementationProblem setup.abstractModel.BehavioralAssessment
      (PMF (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ))) where
  observe abstract := (setup.abstractModel.runBehavioral abstract.strategy
    (instructionCount setup.program + 1)).map
    (programConfigAndPayoffs setup parameter utility disqualifiedPayoff)
  equilibrium := setup.AbstractSequentialEquilibrium parameter utility

/-- The source game in which players can omit a choice for their disqualification payoff. -/
def SourceProgram.Setup.omissionImplementationProblem
    (setup : Setup (Player := Player) (L := L)) (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) :
    ImplementationProblem setup.omissionModel.BehavioralAssessment
      (PMF (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ))) :=
  setup.omissionModel.sequentialProblem (setup.offered_bounded true).wellFoundedHistories
    (setup.offeredModel_decisionRecall true).decisionInformationAntichain
    (programPayoff parameter utility disqualifiedPayoff)
    (PMF.pure ∘ programConfigAndPayoffs setup parameter utility disqualifiedPayoff)

variable (setup deadlines leaks bounds horizon builder parameter utility disqualifiedPayoff) in
/-- The intermediate ledger game uses disqualification payoffs before the count audit. -/
def onePacketImplementationProblem :
    ImplementationProblem (packetModel).BehavioralAssessment (PMF Outcome) where
  observe a := ((packetMenu).run Initial horizon builder a.strategy).map
    (ledgerConfigAndPayoffs setup deadlines leaks bounds Initial horizon builder parameter utility
      disqualifiedPayoff)
  equilibrium a := a.IsSequentialEquilibrium
    ((packetMenu).decisionInformationAntichain Initial horizon builder)
    ((packetMenu).bounded Initial horizon builder).wellFoundedHistories
    (fun who final => disqualificationBase setup deadlines parameter utility disqualifiedPayoff
      leaks final.state who)

local notation "packetProblem" => onePacketImplementationProblem setup deadlines leaks bounds
  horizon builder parameter utility disqualifiedPayoff

namespace ClientGame

variable (game : ClientGame setup deadlines leaks bounds horizon builder
  parameter utility disqualifiedPayoff)

/-- The raw-menu sequential game with stochastic settlement as its observation. -/
def implementationProblem : ImplementationProblem (model).BehavioralAssessment (PMF Outcome) :=
  (model).sequentialProblem ((raw).bounded Initial horizon builder).wellFoundedHistories
    ((raw).decisionInformationAntichain Initial horizon builder)
    (fun who final => game.payoff who final.state) (fun final => game.observation final.state)

/-- The terminal law is the menu execution at the certified horizon. -/
theorem implementationProblem_law (a : (model).BehavioralAssessment) :
    game.implementationProblem.observe a =
      ((raw).run Initial horizon builder a.strategy).bind
        (fun h => game.observation h.state) := by
  simp only [implementationProblem, InformationModel.sequentialProblem,
    InformationModel.runBehavioralTerminalFrom_initHistory _ _ _
      ((raw).bounded Initial horizon builder)]
  rfl

/-- Every supported initialized run avoids both disqualifications and audit charges. -/
def Clean (assessment : (model).BehavioralAssessment) : Prop :=
  ∀ final ∈ ((raw).run Initial horizon builder assessment.strategy).support,
    (∀ control, final.state = some control → control.execution.application.config.disqualified = ∅)
      ∧
    ∀ who, TerminalAudit.charge (app).stateTraffic
      (countAudit deadlines leaks game.evidenceCollector.sample) final.state who = 0

/-- The audit extends the assessment, never charges supported play, and
preserves the distribution of normalized ledger states. -/
def AuditFaithful (onLedger : (packetModel).BehavioralAssessment)
    (target : (model).BehavioralAssessment) : Prop :=
  bounds.ExtendsOnePacketAssessment deadlines leaks Initial horizon builder onLedger target ∧
  (∀ final ∈ ((raw).run Initial horizon builder target.strategy).support, ∀ who,
    TerminalAudit.charge (app).stateTraffic
      (countAudit deadlines leaks game.evidenceCollector.sample) final.state who = 0) ∧
  ((raw).run Initial horizon builder target.strategy).map
      (fun final => (reactiveNormalization deadlines leaks).state final.state) =
    ((packetMenu).run Initial horizon builder onLedger.strategy).map History.state

/-- Fidelity requires a ledger equilibrium refinement, exact settled continuations
and freedom from disqualifications and audit charges on supported initial play. -/
def AssessmentFaithful (abstract : setup.abstractModel.BehavioralAssessment)
    (assessment : (model).BehavioralAssessment) : Prop :=
  ∃ refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract assessment,
    refinement.onLedger.IsSequentialEquilibrium
      ((packetMenu).decisionInformationAntichain Initial horizon builder)
      ((packetMenu).bounded Initial horizon builder).wellFoundedHistories
      (fun who final => disqualificationBase setup deadlines parameter utility disqualifiedPayoff
        leaks final.state who) ∧
    ClientContinuationCorrectness game abstract assessment refinement ∧
    game.Clean assessment

end ClientGame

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

/-- Every one-packet equilibrium extends to the audited raw menu. -/
theorem LedgerSpec.preserves_of_onePacket
    (spec : LedgerSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff) :
    (packetProblem).Preserves spec.game.implementationProblem spec.game.AuditFaithful := by
  intro onLedger equilibrium
  have := spec.finiteNature
  have ledgerSE := (onLedger.isSequentialEquilibrium_iff_truncated_of_bounded (packetModel)
    ((packetMenu).decisionInformationAntichain Initial horizon builder)
    ((packetMenu).bounded Initial horizon builder).wellFoundedHistories
    ((packetMenu).bounded Initial horizon builder)
    (fun who final => disqualificationBase setup deadlines parameter utility disqualifiedPayoff
      leaks final.state who)).mp equilibrium
  obtain ⟨target, refinement, targetSE, clean, states, joint⟩ :=
    raw_sequentialEquilibrium_of_onePacket (deadlines := deadlines) (initial := Initial)
      parameter utility disqualifiedPayoff onLedger ledgerSE spec.game.evidenceCollector
      spec.observationRate spec.deliveryRate spec.delivery_nonnegative spec.coverage
      spec.game.deposit spec.deposit_nonnegative spec.funded
  have fullSE := (target.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((raw).bounded Initial horizon builder).wellFoundedHistories
    ((raw).bounded Initial horizon builder) _).mpr targetSE
  exact ⟨target, ⟨refinement, clean, states⟩,
    (spec.game.implementationProblem_law _).trans joint, fullSE⟩

/-- When the program offers omissions, the intermediate clients preserve that choice
and the corresponding beliefs. A failed player may be disqualified on supported play. -/
theorem LedgerSpec.preserves_omissions_to_onePacket
    (spec : LedgerSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (independent : setup.IndependentInputs)
    (irrelevant : setup.FailedInputsIrrelevant parameter utility) :
    (setup.omissionImplementationProblem parameter utility disqualifiedPayoff).Preserves
      (packetProblem) (fun assessment onLedger =>
        (∃ late unplanned, onLedger.strategy =
          (delivery (.omissions independent spec.finiteBindingTypes spec.wellFormed) deadlines
            leaks bounds horizon builder).client assessment.strategy late unplanned) ∧
        AssessmentFidelity (.omissions independent spec.finiteBindingTypes spec.wellFormed)
          deadlines leaks bounds horizon builder (packetMenu) assessment onLedger) := by
  intro assessment equilibrium
  have := spec.finiteNature
  have := spec.finiteSource true
  obtain ⟨onLedger, client, fidelity, rational, law⟩ :=
    offered_onePacket_sequentialEquilibrium_preserved parameter utility disqualifiedPayoff
      independent irrelevant spec.finiteBindingTypes spec.wellFormed spec.reaction
      spec.inclusion spec.completes spec.meets spec.outputValues spec.capacity
      (assessment := assessment) equilibrium
  have fullLedgerSE := (onLedger.isSequentialEquilibrium_iff_truncated_of_bounded (packetModel)
    ((packetMenu).decisionInformationAntichain Initial horizon builder)
    ((packetMenu).bounded Initial horizon builder).wellFoundedHistories
    ((packetMenu).bounded Initial horizon builder) _).mpr rational
  refine ⟨onLedger, ⟨client, fidelity⟩, ?_, fullLedgerSE⟩
  rw [← setup.omissionModel.runBehavioralTerminalFrom_initHistory
    (setup.offered_bounded true).wellFoundedHistories _ (setup.offered_bounded true)] at law
  exact law

namespace ClientSpec

variable (spec : ClientSpec setup deadlines leaks bounds horizon builder
  parameter utility disqualifiedPayoff)

local notation "abstractProblem" => setup.abstractImplementationProblem parameter utility
  disqualifiedPayoff

/-- An additional restriction, such as executable representation, must hold
of the very assessment in the compilation certificate. -/
theorem implements_with_iff (abstract : setup.abstractModel.BehavioralAssessment)
    (eligible : (model).BehavioralAssessment → Prop) :
    spec.game.implementationProblem.Implements ((abstractProblem).observe abstract)
      (fun a => spec.game.AssessmentFaithful abstract a ∧ eligible a) ↔
      ∃ compiled : ClientCompilation spec abstract, eligible compiled.assessment := by
  constructor
  · rintro ⟨a, ⟨⟨refinement, ledgerEquilibrium, continuation, clean⟩, admissible⟩, law, eq⟩
    rw [ClientGame.implementationProblem_law] at law
    exact ⟨⟨a, refinement, ledgerEquilibrium, eq, continuation,
      fun h seen => (clean h seen).1, fun h seen => (clean h seen).2, law⟩, admissible⟩
  · rintro ⟨compiled, admissible⟩
    exact ⟨compiled.assessment, ⟨⟨compiled.refinement, compiled.ledgerEquilibrium,
      compiled.continuation, fun h seen => ⟨compiled.noneDisqualified h seen,
        compiled.noCharges h seen⟩⟩, admissible⟩,
      (spec.game.implementationProblem_law _).trans compiled.outcomeDistribution_eq,
      compiled.equilibrium⟩

/-- A faithful raw implementation is precisely a sequential compilation certificate. -/
theorem implements_iff_nonempty_compilation
    (abstract : setup.abstractModel.BehavioralAssessment) :
    spec.game.implementationProblem.Implements ((abstractProblem).observe abstract)
      (spec.game.AssessmentFaithful abstract) ↔ Nonempty (ClientCompilation spec abstract) := by
  simpa using spec.implements_with_iff abstract (fun _ => True)

include spec in
/-- The delivery pass realizes the abstract assessment on the one-packet
ledger and avoids disqualifications on supported runs. -/
theorem preserves_to_onePacket : (abstractProblem).Preserves (packetProblem)
    (fun abstract onLedger =>
      OnePacketAssessmentFidelity setup deadlines leaks bounds horizon builder abstract onLedger ∧
      ∀ final ∈ ((packetMenu).run Initial horizon builder onLedger.strategy).support,
        ∀ control, final.state = some control →
          control.execution.application.config.disqualified = ∅) := by
  intro abstract equilibrium
  have := spec.finiteNature
  have := spec.finiteSource false
  obtain ⟨onLedger, fidelity, ledgerSE, ledgerClear, ledgerDistribution⟩ :=
    abstract_onePacket_sequentialEquilibrium_preserved (deadlines := deadlines) parameter utility
      disqualifiedPayoff spec.wellFormed spec.reaction
      spec.inclusion spec.completes spec.meets spec.disqualifiedPayoff_le abstract equilibrium
      spec.outputValues spec.capacity
  have fullLedgerSE := (onLedger.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((packetMenu).bounded Initial horizon builder).wellFoundedHistories
    ((packetMenu).bounded Initial horizon builder) _).mpr ledgerSE
  exact ⟨onLedger, ⟨fidelity, ledgerClear⟩, ledgerDistribution, fullLedgerSE⟩

/-- Compilation preserves every abstract sequential equilibrium with full assessment fidelity. -/
theorem preserves : (abstractProblem).Preserves spec.game.implementationProblem
    spec.game.AssessmentFaithful := by
  refine spec.preserves_to_onePacket.trans_of_fidelity spec.toLedgerSpec.preserves_of_onePacket ?_
  rintro abstract onLedger target ⟨fidelity, ledgerClear⟩ fullLedgerSE ⟨refinement, clean, states⟩
  let assessmentRefinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon
      builder abstract target := ⟨onLedger, fidelity, refinement,
    MessageBounds.ExtendsOnePacketAssessment.runFrom_history_map bounds deadlines leaks Initial
      horizon builder refinement⟩
  refine ⟨assessmentRefinement, fullLedgerSE, assessmentRefinement.continuation_correct spec, ?_⟩
  intro final supported
  refine ⟨?_, clean final supported⟩
  intro control current
  let normalize := (reactiveNormalization deadlines leaks).state
  have represented : normalize final.state ∈
      (((raw).run Initial horizon builder target.strategy).map
        (fun history => normalize history.state)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
  rw [states] at represented
  obtain ⟨original, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp represented
  rw [current] at same
  exact ledgerClear original reached
    { control with execution :=
      (reactiveNormalization deadlines leaks).execution control.execution } same

end ClientSpec

end Vegas
