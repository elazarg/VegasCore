module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.ClientCompiler
public import Vegas.Game.CompilerDeviationFunding
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash
public import GameTheoryExtensions.Analysis.Protocol.UtilityLinearity

@[expose] public section

/-! # Collateral guarantees for native sequential compilation -/

noncomputable section
namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {excludedPayoff : Player → ℝ}
  {spec : ClientSpec setup timeouts leaks bounds horizon scheduler
    parameter utility excludedPayoff}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu timeouts leaks) Initial horizon scheduler

/-- Exact typed outcome preservation at a candidate deposit. The physical
service and evidence law come from the input specification. The compiler can
select any native assessment and can use a different deposit from the
specification's sufficient funding certificate. -/
def ClientSpec.ImplementsAtDeposit (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
    parameter utility excludedPayoff) (intended : setup.intendedModel.BehavioralAssessment)
    (deposit : Player → ℝ) : Prop :=
  ∃ a : (model).BehavioralAssessment,
    a.IsSequentialEquilibrium ((raw).decisionInformationAntichain Initial horizon scheduler)
      ((raw).bounded Initial horizon scheduler).wellFoundedHistories (fun who h =>
        TerminalAudit.utility (exclusionBase setup timeouts parameter utility excludedPayoff leaks)
          (app).stateTraffic ((countAudit timeouts) leaks spec.game.evidenceService.sample)
          deposit h.state who) ∧
    ((raw).run Initial horizon scheduler a.strategy).map
      (fun h => sourceReadout setup timeouts leaks h.state) =
      (setup.intendedModel.runBehavioral intended.strategy (instructionCount setup.program + 1)).map
        (fun h => setup.protocolReadout h.state)

/-- The compiler's joint distribution guarantee entails exact preservation of
the typed source readout. -/
theorem ClientCompilation.typedReadout_eq {intended : setup.intendedModel.BehavioralAssessment}
    (compiled : ClientCompilation spec intended) :
    ((raw).run Initial horizon scheduler compiled.assessment.strategy).map
      (fun h => sourceReadout setup timeouts leaks h.state) =
      (setup.intendedModel.runBehavioral intended.strategy (instructionCount setup.program + 1)).map
        (fun h => setup.protocolReadout h.state) := by
  have projection := congrArg (PMF.map Prod.fst) compiled.outcomeDistribution_eq
  simp only [PMF.map_bind, ClientGame.observation, PMF.map_comp, Function.comp_def] at projection
  have fixed (s : (app).ProtocolState) :
      (spec.game.settlement s).map (fun _ => sourceReadout setup timeouts leaks s) =
        PMF.pure (sourceReadout setup timeouts leaks s) := PMF.map_const ..
  simp only [fixed] at projection
  exact projection

theorem ClientCompilation.implementsAtDeposit {intended : setup.intendedModel.BehavioralAssessment}
    (compiled : ClientCompilation spec intended) :
    spec.ImplementsAtDeposit intended spec.game.deposit :=
  ⟨compiled.assessment, compiled.equilibrium, compiled.typedReadout_eq⟩

/-- Against compiled clients, every admissible physical deviation's gross gain
over the source equilibrium is covered by its own expected audit payment. -/
theorem ClientCompilation.deviation_gain_le_expected_charge
    {intended : setup.intendedModel.BehavioralAssessment}
    (compiled : ClientCompilation spec intended)
    (who : Player) (alternative : (app).Policy)
    (admitted : (raw).Admissible Initial horizon scheduler who alternative) :
    let law := (app).finish Initial horizon scheduler
      (Function.update compiled.clients who alternative) none
    expect law (fun s =>
      exclusionBase setup timeouts parameter utility excludedPayoff leaks s who) -
      expect (setup.intendedModel.runBehavioral intended.strategy
        (instructionCount setup.program + 1))
        (fun h => (setup.protocolReadout h.state).elim 0
          (fun t => utility (setup.parameterOutcome parameter t) who)) ≤
      expect law (fun s => TerminalAudit.charge (app).stateTraffic
        ((countAudit timeouts) leaks spec.game.evidenceService.sample) s who) *
        spec.game.deposit who := by
  classical
  let := spec.finiteNature
  let : Finite ((raw).protocol Initial horizon scheduler).History := (raw).finite_history ..
  let memory := (raw).decisionRecall Initial horizon scheduler
  let bound := (raw).bounded Initial horizon scheduler
  let payoff := fun (h : ((raw).protocol Initial horizon scheduler).History) i =>
    spec.game.payoff i h.state
  let a := compiled.assessment
  have trunc := (a.isSequentialEquilibrium_iff_truncated_of_bounded (model)
    memory.decisionInformationAntichain bound.wellFoundedHistories bound
    (fun i h => payoff h i)).mp compiled.equilibrium
  have nash := ((a.isSequentialEquilibriumFor_iff_nash_and_unreached (model) memory bound
    payoff).mp trunc).2.1
  have compared := native_deviation_gain_le_audit spec.wellFormed intended a.strategy
    ((countAudit timeouts) leaks spec.game.evidenceService.sample) spec.game.deposit 0
    ((isNash_iff_isεNash_zero _ _).mp nash) compiled.typedReadout_eq who alternative admitted
  have clear : expect ((raw).run Initial horizon scheduler a.strategy)
      (fun h => TerminalAudit.charge (app).stateTraffic
        ((countAudit timeouts) leaks spec.game.evidenceService.sample) h.state who) = 0 := by
    rw [expect_congr_on_support (fun h reached => compiled.noCharges h reached who),
      expect_constant]
  dsimp only at compared
  rw [clear, sub_zero, add_zero] at compared
  exact compared

/-- A budget rule caps each player's collateral in terms of that player's
certified deposit. It must work for every certified source and service and
every selected source equilibrium. The actual deposits and target assessment
may depend on all the input data. -/
def UniformCompilerBudget (budget : ℝ → ℝ) : Prop :=
  ∀ {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
    {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
    {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler} {Parameter : Type}
    {parameter : State L setup.context → Parameter}
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ} {exit : Player → ℝ}
    (spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility exit)
    (intended : setup.intendedModel.BehavioralAssessment),
    setup.IntendedSequentialEquilibrium parameter utility intended →
      ∃ deposit, (∀ who, 0 ≤ deposit who ∧ deposit who ≤ budget (spec.game.deposit who)) ∧
        spec.ImplementsAtDeposit intended deposit

/-- The sequential compiler meets the original certified budget on every input. -/
theorem certified_uniformCompilerBudget : UniformCompilerBudget id := by
  intro Player dec finite L types setup timeouts leaks bounds horizon scheduler Parameter
    parameter utility exit spec intended equilibrium
  obtain ⟨compiled⟩ := intended_raw_sequentialEquilibrium_preserved spec intended equilibrium
  exact ⟨spec.game.deposit, fun i => ⟨spec.deposit_nonnegative i, le_rfl⟩,
    compiled.implementsAtDeposit⟩

omit [Fintype Player] in
/-- Ordinary payoffs, default payoffs and collateral can all be expressed in
player-specific monetary units on the same physical runtime. -/
theorem exclusionBase_scale (scale : Player → ℝ) (s : (app).ProtocolState) (who : Player) :
    exclusionBase setup timeouts parameter (fun o i => scale i * utility o i)
      (fun i => scale i * excludedPayoff i) leaks s who =
      scale who * exclusionBase setup timeouts parameter utility excludedPayoff leaks s who := by
  cases s with
  | none => exact (mul_zero _).symm
  | some c =>
    simp only [exclusionBase, exclusionReadoutUtility, exclusionTerminalUtility, exclusionUtility]
    split
    · rfl
    · cases sourceReadout setup timeouts leaks (some c) with
      | none => exact (mul_zero _).symm
      | some t =>
        simp only [Option.elim_some]
        split <;> rfl

/-- Rescaling payoffs and collateral preserves every service and funding
obligation of the compiler input. -/
def ClientSpec.scaleUtilities (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
    parameter utility excludedPayoff) (scale : Player → ℝ) (pos : ∀ i, 0 ≤ scale i) :
    ClientSpec setup timeouts leaks bounds horizon scheduler parameter
      (fun o i => scale i * utility o i) (fun i => scale i * excludedPayoff i) where
  __ := spec
  game := ⟨spec.game.evidenceService, fun i => scale i * spec.game.deposit i⟩
  exitBelow h t read i := mul_le_mul_of_nonneg_left (spec.exitBelow h t read i) (pos i)
  deposit_nonnegative i := mul_nonneg (pos i) (spec.deposit_nonnegative i)
  funded compliant dev i := by
    rw [exclusionBase_scale, exclusionBase_scale, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left (spec.funded compliant dev i) (pos i)).trans_eq (by ring)

/-- The same source assessment remains sequential under a change of payoff units. -/
theorem ClientSpec.sourceEquilibrium_scale (spec : ClientSpec setup timeouts leaks bounds horizon
    scheduler parameter utility excludedPayoff)
    (intended : setup.intendedModel.BehavioralAssessment)
    (eq : setup.IntendedSequentialEquilibrium parameter utility intended)
    (scale : Player → ℝ) (pos : ∀ i, 0 ≤ scale i) :
    setup.IntendedSequentialEquilibrium parameter (fun o i => scale i * utility o i) intended := by
  let := spec.finiteSource false
  apply BehavioralAssessment.isSequentialEquilibrium_of_scale eq scale pos
  intro i h
  cases setup.protocolReadout h.state <;> simp

/-- Any implementing deposit in the new units yields an implementing deposit
in the original units. The native assessment and typed law are preserved. -/
theorem ClientSpec.implementsAtDeposit_unscale
    (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
      parameter utility excludedPayoff)
    (intended : setup.intendedModel.BehavioralAssessment)
    (scale : Player → ℝ) (positive : ∀ i, 0 < scale i) (deposit : Player → ℝ)
    (impl : (spec.scaleUtilities scale (fun i => (positive i).le)).ImplementsAtDeposit
      intended deposit) : spec.ImplementsAtDeposit intended (fun i => deposit i / scale i) := by
  let := spec.finiteNature
  let : Finite ((raw).protocol Initial horizon scheduler).History := (raw).finite_history ..
  obtain ⟨a, eq, read⟩ := impl
  refine ⟨a, BehavioralAssessment.isSequentialEquilibrium_of_scale eq (fun i => (scale i)⁻¹)
    (fun i => inv_nonneg.mpr (positive i).le) ?_, read⟩
  intro i h
  simp only [TerminalAudit.utility, exclusionBase_scale, scaleUtilities]
  field_simp [(positive i).ne']

/-- A necessary deposit on any one certified input constrains the budget of
every compiler on every positive rescaling of that input, even if the compiler
can choose a new assessment and new deposits each time. -/
theorem UniformCompilerBudget.le_of_necessary_deposit {budget : ℝ → ℝ}
    (guarantee : UniformCompilerBudget budget)
    (spec : ClientSpec setup timeouts leaks bounds horizon scheduler
      parameter utility excludedPayoff)
    (intended : setup.intendedModel.BehavioralAssessment)
    (eq : setup.IntendedSequentialEquilibrium parameter utility intended) (who : Player) (floor : ℝ)
    (necessary : ∀ deposit : Player → ℝ, (∀ i, 0 ≤ deposit i) →
      spec.ImplementsAtDeposit intended deposit → floor ≤ deposit who)
    (scale : ℝ) (positive : 0 < scale) :
    scale * floor ≤ budget (scale * spec.game.deposit who) := by
  let factor := fun _ : Player => scale
  obtain ⟨deposit, bounds, realizes⟩ :=
    guarantee (spec.scaleUtilities factor (fun _ => positive.le)) intended
      (spec.sourceEquilibrium_scale intended eq factor (fun _ => positive.le))
  have floor' := necessary (fun i => deposit i / scale)
    (fun i => div_nonneg (bounds i).1 positive.le)
    (spec.implementsAtDeposit_unscale intended factor (fun _ => positive) deposit realizes)
  exact (mul_comm scale floor ▸ (le_div_iff₀ positive).mp floor').trans (bounds who).2

end Vegas
