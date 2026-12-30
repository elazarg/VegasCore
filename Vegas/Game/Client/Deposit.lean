module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Compiler
public import Vegas.Game.Client.DeviationFunding
public import GameTheoryExtensions.Analysis.Protocol.Decisions.SequentialFromNash
public import GameTheoryExtensions.Analysis.Protocol.Transfer.UtilityLinearity

@[expose] public section

/-! # Collateral guarantees for ledger sequential compilation -/

noncomputable section

namespace Vegas

open SourceProgram Interaction Ledger GameTheory GameTheory.Protocol
open GameTheory.Protocol.InformationModel GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}
  {spec : ClientSpec setup deadlines leaks bounds horizon builder
    parameter utility disqualifiedPayoff}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup deadlines leaks
local notation "raw" => bounds.rawMenu deadlines leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) Initial horizon builder

/-- Exact typed outcome preservation at a candidate deposit. The ledger
and the evidence law come from the input specification. The compiler can
select any ledger assessment and can use a different deposit from the
specification's sufficient funding certificate. -/
def ClientSpec.ImplementsAtDeposit (spec : ClientSpec setup deadlines leaks bounds horizon builder
    parameter utility disqualifiedPayoff) (abstract : setup.abstractModel.BehavioralAssessment)
    (deposit : Player → ℝ) : Prop :=
  ∃ a : (model).BehavioralAssessment,
    a.IsSequentialEquilibrium ((raw).decisionInformationAntichain Initial horizon builder)
      ((raw).bounded Initial horizon builder).wellFoundedHistories (fun who h =>
        TerminalAudit.utility (disqualificationBase setup deadlines parameter utility
          disqualifiedPayoff leaks)
          (app).stateTraffic (countAudit deadlines leaks spec.game.evidenceCollector.sample)
          deposit h.state who) ∧
    ((raw).run Initial horizon builder a.strategy).map
      (fun h => sourceConfig? setup deadlines leaks h.state) =
      (setup.abstractModel.runBehavioral abstract.strategy (instructionCount setup.program + 1)).map
        (fun h => setup.terminalConfig? h.state)

/-- The compiler's joint distribution guarantee entails exact preservation of
the terminal configuration. -/
theorem ClientCompilation.terminalConfig_eq {abstract : setup.abstractModel.BehavioralAssessment}
    (compiled : ClientCompilation spec abstract) :
    ((raw).run Initial horizon builder compiled.assessment.strategy).map
      (fun h => sourceConfig? setup deadlines leaks h.state) =
      (setup.abstractModel.runBehavioral abstract.strategy (instructionCount setup.program + 1)).map
        (fun h => setup.terminalConfig? h.state) := by
  have projection := congrArg (PMF.map Prod.fst) compiled.outcomeDistribution_eq
  simp only [PMF.map_bind, ClientGame.observation, PMF.map_comp, Function.comp_def] at projection
  have fixed (s : (app).ProtocolState) :
      (spec.game.settlement s).map (fun _ => sourceConfig? setup deadlines leaks s) =
        PMF.pure (sourceConfig? setup deadlines leaks s) := PMF.map_const ..
  simp only [fixed] at projection
  exact projection

theorem ClientCompilation.implementsAtDeposit {abstract : setup.abstractModel.BehavioralAssessment}
    (compiled : ClientCompilation spec abstract) :
    spec.ImplementsAtDeposit abstract spec.game.deposit :=
  ⟨compiled.assessment, compiled.equilibrium, compiled.terminalConfig_eq⟩

/-- A budget rule caps each player's collateral in terms of that player's
certified deposit. It must work for every certified source and ledger and
every selected source equilibrium. The actual deposits and target assessment
may depend on all the input data. -/
def UniformCompilerBudget (budget : ℝ → ℝ) : Prop :=
  ∀ {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
    {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
    {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
    {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder} {Parameter : Type}
    {parameter : State L setup.context → Parameter}
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter utility
      disqualifiedPayoff)
    (abstract : setup.abstractModel.BehavioralAssessment),
    setup.AbstractSequentialEquilibrium parameter utility abstract →
      ∃ deposit, (∀ who, 0 ≤ deposit who ∧ deposit who ≤ budget (spec.game.deposit who)) ∧
        spec.ImplementsAtDeposit abstract deposit

omit [Fintype Player] in
/-- Ordinary payoffs, disqualification payoffs and collateral can all be expressed in
player-specific monetary units on the same ledger. -/
theorem disqualificationBase_scale (scale : Player → ℝ) (s : (app).ProtocolState) (who : Player) :
    disqualificationBase setup deadlines parameter (fun o i => scale i * utility o i)
      (fun i => scale i * disqualifiedPayoff i) leaks s who =
      scale who * disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks s
        who := by
  cases s with
  | none => exact (mul_zero _).symm
  | some c =>
    simp only [disqualificationBase, disqualificationConfigUtility,
      disqualificationTerminalUtility, disqualificationUtility]
    split
    · rfl
    · cases sourceConfig? setup deadlines leaks (some c) with
      | none => exact (mul_zero _).symm
      | some t =>
        simp only [Option.elim_some]
        split <;> rfl

/-- Rescaling payoffs and collateral preserves every ledger and funding
obligation of the compiler input. -/
def ClientSpec.scaleUtilities (spec : ClientSpec setup deadlines leaks bounds horizon builder
    parameter utility disqualifiedPayoff) (scale : Player → ℝ) (pos : ∀ i, 0 ≤ scale i) :
    ClientSpec setup deadlines leaks bounds horizon builder parameter
      (fun o i => scale i * utility o i) (fun i => scale i * disqualifiedPayoff i) where
  __ := spec
  game := ⟨spec.game.evidenceCollector, fun i => scale i * spec.game.deposit i⟩
  disqualifiedPayoff_le h t read i := mul_le_mul_of_nonneg_left (spec.disqualifiedPayoff_le h t read
    i) (pos i)
  deposit_nonnegative i := mul_nonneg (pos i) (spec.deposit_nonnegative i)
  funded compliant dev i := by
    rw [disqualificationBase_scale, disqualificationBase_scale, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left (spec.funded compliant dev i) (pos i)).trans_eq (by ring)

/-- The same source assessment remains sequential under a change of payoff units. -/
theorem ClientSpec.sourceEquilibrium_scale (spec : ClientSpec setup deadlines leaks bounds horizon
    builder parameter utility disqualifiedPayoff)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (eq : setup.AbstractSequentialEquilibrium parameter utility abstract)
    (scale : Player → ℝ) (pos : ∀ i, 0 ≤ scale i) :
    setup.AbstractSequentialEquilibrium parameter (fun o i => scale i * utility o i) abstract := by
  let := spec.finiteSource false
  apply BehavioralAssessment.isSequentialEquilibrium_of_scale eq scale pos
  intro i h
  cases setup.terminalConfig? h.state <;> simp

/-- Any implementing deposit in the new units yields an implementing deposit
in the original units. The ledger assessment and typed law are preserved. -/
theorem ClientSpec.implementsAtDeposit_unscale
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (scale : Player → ℝ) (positive : ∀ i, 0 < scale i) (deposit : Player → ℝ)
    (impl : (spec.scaleUtilities scale (fun i => (positive i).le)).ImplementsAtDeposit
      abstract deposit) : spec.ImplementsAtDeposit abstract (fun i => deposit i / scale i) := by
  let := spec.finiteNature
  let : Finite ((raw).protocol Initial horizon builder).History := (raw).finite_history ..
  obtain ⟨a, eq, read⟩ := impl
  refine ⟨a, BehavioralAssessment.isSequentialEquilibrium_of_scale eq (fun i => (scale i)⁻¹)
    (fun i => inv_nonneg.mpr (positive i).le) ?_, read⟩
  intro i h
  simp only [TerminalAudit.utility, disqualificationBase_scale, scaleUtilities]
  field_simp [(positive i).ne']

/-- A necessary deposit on any one certified input constrains the budget of
every compiler on every positive rescaling of that input, even if the compiler
can choose a new assessment and new deposits each time. -/
theorem UniformCompilerBudget.le_of_necessary_deposit {budget : ℝ → ℝ}
    (guarantee : UniformCompilerBudget budget)
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (eq : setup.AbstractSequentialEquilibrium parameter utility abstract) (who : Player) (floor : ℝ)
    (necessary : ∀ deposit : Player → ℝ, (∀ i, 0 ≤ deposit i) →
      spec.ImplementsAtDeposit abstract deposit → floor ≤ deposit who)
    (scale : ℝ) (positive : 0 < scale) :
    scale * floor ≤ budget (scale * spec.game.deposit who) := by
  let factor := fun _ : Player => scale
  obtain ⟨deposit, bounds, realizes⟩ :=
    guarantee (spec.scaleUtilities factor (fun _ => positive.le)) abstract
      (spec.sourceEquilibrium_scale abstract eq factor (fun _ => positive.le))
  have floor' := necessary (fun i => deposit i / scale)
    (fun i => div_nonneg (bounds i).1 positive.le)
    (spec.implementsAtDeposit_unscale abstract factor (fun _ => positive) deposit realizes)
  exact (mul_comm scale floor ▸ (le_div_iff₀ positive).mp floor').trans (bounds who).2

/-! ## Uniform compiler budgets at a given payoff spread and audit coverage -/

/-- A cap that suffices for every source equilibrium when each player's base-payoff gain
is bounded by the given spread and its certified collection rate is the given coverage. -/
def UniformDepositCap (spread coverage cap : ℝ) : Prop :=
  ∀ {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
    {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
    {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
    {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder} {Parameter : Type}
    {parameter : State L setup.context → Parameter}
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter utility
      disqualifiedPayoff)
    (abstract : setup.abstractModel.BehavioralAssessment),
    setup.AbstractSequentialEquilibrium parameter utility abstract →
    (∀ who, spec.observationRate who * spec.deliveryRate who = coverage) →
    (∀ (c : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup)
        horizon builder).TerminalHistory)
      (d : ((bounds.rawMenu deadlines leaks).protocol (initialDistribution setup)
        horizon builder).TerminalHistory) who,
      disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks d.1.state who
        - disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks c.1.state
        who ≤ spread) →
    ∃ deposit, (∀ who, deposit who ∈ Set.Icc 0 cap) ∧ spec.ImplementsAtDeposit abstract deposit

/-- Funding at spread divided by positive coverage suffices on the original evidence collector. -/
theorem uniformDepositCap_of_div_le {spread coverage cap : ℝ} (nonnegative : 0 ≤ spread)
    (positive : 0 < coverage) (enough : spread / coverage ≤ cap) :
    UniformDepositCap spread coverage cap := by
  intro Player dec finite L types setup deadlines leaks bounds horizon builder Parameter
    parameter utility disqualifiedPayoff spec abstract equilibrium rates gap
  let spec' : ClientSpec setup deadlines leaks bounds horizon builder parameter utility
    disqualifiedPayoff :=
    { spec with
      game := { spec.game with deposit := fun _ => spread / coverage }
      deposit_nonnegative := fun _ => div_nonneg nonnegative positive.le
      funded := fun c d who => (gap c d who).trans_eq
        (by rw [rates, mul_div_cancel₀ _ positive.ne']) }
  obtain ⟨compiled⟩ := abstract_raw_sequentialEquilibrium_preserved spec' abstract equilibrium
  exact ⟨spec'.game.deposit, fun _ => ⟨div_nonneg nonnegative positive.le, enough⟩,
    compiled.implementsAtDeposit⟩

end Vegas
