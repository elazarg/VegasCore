module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Transfer.ImplementationDistance
public import Vegas.Game.Client.SequentialEquilibrium

@[expose] public section

/-! # Strategic implementation by audited ledger clients

The target candidates are the bounded raw-menu assessments. The observed law
retains the complete source configuration and stochastic settled payoffs.
Fidelity can additionally require the ledger assessment and continuation
certificates used by sequential compilation.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction Ledger GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Enforcement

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
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) Initial horizon builder
local notation "Outcome" => Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)

/-- The abstract sequential game read through the joint configuration/payoff law. -/
def SourceProgram.Setup.abstractImplementationProblem
    (setup : Setup (Player := Player) (L := L)) (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) :
    ImplementationProblem setup.abstractModel.BehavioralAssessment
      (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)) where
  law abstract := (setup.abstractModel.runBehavioral abstract.strategy
    (instructionCount setup.program + 1)).map
    (programReadoutDisqualification setup parameter utility disqualifiedPayoff)
  equilibrium := setup.AbstractSequentialEquilibrium parameter utility

namespace ClientGame

variable (game : ClientGame setup deadlines leaks bounds horizon builder
  parameter utility disqualifiedPayoff)

/-- The raw-menu sequential game with stochastic settlement as its observation. -/
def implementationProblem : ImplementationProblem (model).BehavioralAssessment Outcome :=
  (model).sequentialProblem ((raw).bounded Initial horizon builder).wellFoundedHistories
    ((raw).decisionInformationAntichain Initial horizon builder)
    (fun who final => game.payoff who final.state) (fun final => game.observation final.state)

/-- The terminal law is the menu execution at the certified horizon. -/
theorem implementationProblem_law (a : (model).BehavioralAssessment) :
    game.implementationProblem.law a =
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

/-- A fixed finite-branching ledger admits a positive separation bound for
every unattainable joint law, independently of the compiler hypotheses. -/
theorem not_implements_iff [(app).FiniteNature Initial builder] (law : PMF Outcome) :
    ¬ game.implementationProblem.Implements law (fun _ => True) ↔
      ∃ error > 0, ¬ game.implementationProblem.Approximates law (fun _ => True) error := by
  have compact : game.implementationProblem.CompactLaws (fun _ => True) :=
    InformationModel.sequentialProblem_compactLaws _ _ _ _ _ _ (by intros; trivial)
  exact compact.not_implements_iff law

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
        leaks
        final.state who) ∧
    ClientContinuationCorrectness game abstract assessment refinement ∧
    game.Clean assessment

end ClientGame

namespace ClientSpec

variable (spec : ClientSpec setup deadlines leaks bounds horizon builder
  parameter utility disqualifiedPayoff)

local notation "abstractProblem" => setup.abstractImplementationProblem parameter utility
  disqualifiedPayoff

/-- An additional restriction, such as executable representation, must hold
of the very assessment in the compilation certificate. -/
theorem implements_with_iff (abstract : setup.abstractModel.BehavioralAssessment)
    (eligible : (model).BehavioralAssessment → Prop) :
    spec.game.implementationProblem.Implements ((abstractProblem).law abstract)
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
    spec.game.implementationProblem.Implements ((abstractProblem).law abstract)
      (spec.game.AssessmentFaithful abstract) ↔ Nonempty (ClientCompilation spec abstract) := by
  simpa using spec.implements_with_iff abstract (fun _ => True)

/-- Compilation preserves every abstract sequential equilibrium with full assessment fidelity. -/
theorem preserves : (abstractProblem).Preserves spec.game.implementationProblem
    spec.game.AssessmentFaithful := by
  intro abstract equilibrium
  exact (spec.implements_iff_nonempty_compilation abstract).mpr
    (abstract_raw_sequentialEquilibrium_preserved spec abstract equilibrium)

end ClientSpec

end Vegas
