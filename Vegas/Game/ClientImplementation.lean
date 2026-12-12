module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.ImplementationDistance
public import Vegas.Game.SequentialCompilation

@[expose] public section

/-! # Strategic implementation by audited ledger clients

The target candidates are the bounded raw-menu assessments. The observed law
retains the complete source configuration and stochastic settled payoffs.
Fidelity can additionally require the native assessment and continuation
certificates used by sequential compilation.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {excludedPayoff : Player → ℝ}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "native" => bounds.onePacketMenu timeouts leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu timeouts leaks) Initial horizon scheduler
local notation "Outcome" => Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)

/-- The intended sequential game read through the joint configuration/payoff law. -/
def SourceProgram.Setup.intendedImplementationProblem
    (setup : Setup (Player := Player) (L := L)) (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ) :
    ImplementationProblem setup.intendedModel.BehavioralAssessment
      (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)) where
  law intended := (setup.intendedModel.runBehavioral intended.strategy
    (instructionCount setup.program + 1)).map
    (intendedReadoutExclusion setup parameter utility excludedPayoff)
  equilibrium := setup.IntendedSequentialEquilibrium parameter utility

namespace ClientGame

variable (game : ClientGame setup timeouts leaks bounds horizon scheduler
  parameter utility excludedPayoff)

/-- The raw-menu sequential game with stochastic settlement as its observation. -/
def implementationProblem : ImplementationProblem (model).BehavioralAssessment Outcome :=
  (model).sequentialProblem ((raw).bounded Initial horizon scheduler).wellFoundedHistories
    ((raw).decisionInformationAntichain Initial horizon scheduler)
    (fun who final => game.payoff who final.state) (fun final => game.observation final.state)

/-- The terminal law is the menu execution at the certified service horizon. -/
theorem implementationProblem_law (a : (model).BehavioralAssessment) :
    game.implementationProblem.law a =
      ((raw).run Initial horizon scheduler a.strategy).bind
        (fun h => game.observation h.state) := by
  simp only [implementationProblem, InformationModel.sequentialProblem,
    InformationModel.runBehavioralTerminalFrom_initHistory _ _ _
      ((raw).bounded Initial horizon scheduler)]
  rfl

/-- Every supported initialized run avoids both defaults and audit charges. -/
def Clean (assessment : (model).BehavioralAssessment) : Prop :=
  ∀ final ∈ ((raw).run Initial horizon scheduler assessment.strategy).support,
    (∀ control, final.state = some control → control.execution.application.config.defaulted = ∅) ∧
    ∀ who, TerminalAudit.charge (app).stateTraffic
      ((countAudit timeouts) leaks game.evidenceService.sample) final.state who = 0

/-- A fixed finite-branching ledger admits a positive separation bound for
every unattainable joint law, independently of the compiler hypotheses. -/
theorem not_implements_iff [(app).FiniteNature Initial scheduler] (law : PMF Outcome) :
    ¬ game.implementationProblem.Implements law (fun _ => True) ↔
      ∃ error > 0, ¬ game.implementationProblem.Approximates law (fun _ => True) error := by
  have compact : game.implementationProblem.CompactLaws (fun _ => True) :=
    InformationModel.sequentialProblem_compactLaws _ _ _ _ _ _ (by intros; trivial)
  exact compact.not_implements_iff law

/-- Fidelity requires a native equilibrium refinement, exact settled continuations
and freedom from defaults and audit charges on supported initial play. -/
def AssessmentFaithful (intended : setup.intendedModel.BehavioralAssessment)
    (assessment : (model).BehavioralAssessment) : Prop :=
  ∃ refinement : ClientAssessmentRefinement setup timeouts leaks bounds horizon scheduler
      intended assessment,
    refinement.native.IsSequentialEquilibrium
      ((native).decisionInformationAntichain Initial horizon scheduler)
      ((native).bounded Initial horizon scheduler).wellFoundedHistories
      (fun who final => exclusionBase setup timeouts parameter utility excludedPayoff leaks
        final.state who) ∧
    ClientContinuationCorrectness game intended assessment refinement ∧
    game.Clean assessment

end ClientGame

namespace ClientSpec

variable (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
  parameter utility excludedPayoff)

local notation "intendedProblem" => setup.intendedImplementationProblem parameter utility
  excludedPayoff

/-- An additional restriction, such as executable representation, must hold
of the very assessment in the compilation certificate. -/
theorem implements_with_iff (intended : setup.intendedModel.BehavioralAssessment)
    (eligible : (model).BehavioralAssessment → Prop) :
    spec.game.implementationProblem.Implements ((intendedProblem).law intended)
      (fun a => spec.game.AssessmentFaithful intended a ∧ eligible a) ↔
      ∃ compiled : ClientCompilation spec intended, eligible compiled.assessment := by
  constructor
  · rintro ⟨a, ⟨⟨refinement, nativeEquilibrium, continuation, clean⟩, admissible⟩, law, eq⟩
    rw [ClientGame.implementationProblem_law] at law
    exact ⟨⟨a, refinement, nativeEquilibrium, eq, continuation,
      fun h seen => (clean h seen).1, fun h seen => (clean h seen).2, law⟩, admissible⟩
  · rintro ⟨compiled, admissible⟩
    exact ⟨compiled.assessment, ⟨⟨compiled.refinement, compiled.nativeEquilibrium,
      compiled.continuation, fun h seen => ⟨compiled.noDefaults h seen,
        compiled.noCharges h seen⟩⟩, admissible⟩,
      (spec.game.implementationProblem_law _).trans compiled.outcomeDistribution_eq,
      compiled.equilibrium⟩

/-- A faithful raw implementation is precisely a sequential compilation certificate. -/
theorem implements_iff_nonempty_compilation
    (intended : setup.intendedModel.BehavioralAssessment) :
    spec.game.implementationProblem.Implements ((intendedProblem).law intended)
      (spec.game.AssessmentFaithful intended) ↔ Nonempty (ClientCompilation spec intended) := by
  simpa using spec.implements_with_iff intended (fun _ => True)

/-- Compilation preserves every intended sequential equilibrium with full assessment fidelity. -/
theorem preserves : (intendedProblem).Preserves spec.game.implementationProblem
    spec.game.AssessmentFaithful := by
  intro intended equilibrium
  exact (spec.implements_iff_nonempty_compilation intended).mpr
    (intended_raw_sequentialEquilibrium_preserved spec intended equilibrium)

/-- Every intended equilibrium law also has an outcome-only implementation. -/
theorem preserves_outcomes : (intendedProblem).Preserves spec.game.implementationProblem
    (fun _ _ => True) := by
  intro intended equilibrium
  exact (spec.preserves intended equilibrium).weaken (fun _ _ => trivial)

end ClientSpec

end Vegas
