module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.Compilation
public import Vegas.Game.Program.Payouts
public import Vegas.Game.Program.ProtocolNash

@[expose] public section

/-! # Nash correspondence for executable program payouts

Graph receipts evaluate compiled payout instructions and apply the setup's
declared disqualification transfer. Initial parameters can enter
valuation through a derived outcome reader, without changing source policies,
observations or execution. A separate instruction-sum theorem serves analyses
that deliberately omit the setup's disqualification transfers.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]

/-- Same-error Nash correspondence for the evaluated payout sum,
before applying the setup's declared disqualification transfer. -/
theorem eventGame_payoutSum_approximate_nash_iff
    (setup : Setup (Player := Player) (L := L))
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (scheduler : setup.programOrderGraph.PublicScheduler)
    (valuation : PublicOutcome setup.program → Player → ℝ)
    (ε : ℝ) (profile : BehavioralProfile setup.program) :
    IsεNash (setup.eventGame scheduler)
        (fun outcome who => valuation (setup.eventPublicOutcome outcome) who +
          (transferAmount (terminalPayouts setup.program outcome) who : ℝ))
        ε (compileEventProfile setup.program profile) ↔
      IsεNash setup.gameForm (setup.program.payoutSumUtility valuation) ε profile := by
  have utility_eq :
      (fun (outcome : (setup.eventGame scheduler).sig.Outcome) who =>
        valuation (setup.eventPublicOutcome outcome) who +
        (transferAmount (terminalPayouts setup.program outcome) who : ℝ)) =
      (fun (outcome : (setup.eventGame scheduler).sig.Outcome) who =>
        setup.program.payoutSumUtility valuation (setup.eventPublicOutcome outcome) who) := by
    funext outcome who
    simp only [payoutSumUtility_eq, publicTransfers, eventPublicOutcome,
      publicPayouts_publicOutcome, terminalPayouts_eq_source, terminalConfig]
  rw [utility_eq]
  exact setup.eventGame_approximate_nash_iff finite scheduler
    (setup.program.payoutSumUtility valuation) ε profile

/-- Actual graph receipts replace the instruction sum after disqualification. -/
def eventTransfers (setup : Setup (Player := Player) (L := L))
    (outcome : setup.programOrderGraph.gameSignature.Outcome) (who : Player) : ℝ :=
  if who ∈ outcome.1.disqualified then (setup.disqualificationTransfers who : ℝ)
  else (transferAmount (terminalPayouts setup.program outcome) who : ℝ)

@[simp] theorem eventTransfers_eq_transfers (setup : Setup (Player := Player) (L := L))
    (outcome : setup.programOrderGraph.gameSignature.Outcome) (who : Player) :
    setup.eventTransfers outcome who = setup.transfers (setup.eventPublicOutcome outcome) who := by
  simp only [eventTransfers, Setup.transfers, eventPublicOutcome, publicTransfers,
    publicPayouts_publicOutcome, terminalPayouts_eq_source, terminalConfig]
  rfl

/-- A derived analysis view of the original execution. The strategies are
unchanged; the outcome retains an initial parameter jointly with the public result. -/
def parameterGameForm {Parameter : Type} (setup : Setup (Player := Player) (L := L))
    (parameter : State L setup.context → Parameter) : GameForm Player where
  sig := (SourceProgram.gameSignature setup.program).mapOutcome
    (Parameter × PublicOutcome setup.program)
  play := setup.parameterRun parameter

/-- The same-error protocol Nash equivalence retains correlated initial
parameters without changing the observations available to any strategy. -/
theorem parameterProtocol_isεNash_iff {Parameter : Type} [Finite Player]
    (setup : Setup (Player := Player) (L := L))
    (admission : AdmissionRules setup.program)
    (allAdmitted : ∀ who (policy : BehavioralPolicy who setup.program),
      policy.Admitted setup.program admission)
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (ε : ℝ)
    (profile : Profile (setup.disqualificationModel admission).behavioralSignature) :
    IsεNash ((setup.disqualificationModel admission).toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε profile ↔
    IsεNash (setup.parameterGameForm parameter) utility ε
      (setup.decodeBehavioralProfile admission profile) := by
  have correspondence := setup.protocol_isεNash_iff admission
    (setup.parameterOutcome parameter) allAdmitted utility ε profile
  simp only [IsεNash, isNash_iff, parameterGameForm, observedGameForm] at correspondence ⊢
  simpa only [setup.run_map_parameterOutcome]
    using correspondence

/-- Recover an immutable initial parameter and the public result from a completed
compiled execution, without publishing either to any policy. -/
def eventParameterOutcome {Parameter : Type} (setup : Setup (Player := Player) (L := L))
    (parameter : State L setup.context → Parameter)
    (outcome : setup.programOrderGraph.gameSignature.Outcome) :
    Parameter × PublicOutcome setup.program :=
  setup.parameterOutcome parameter (terminalConfig setup.program outcome)

/-- The canonical compiler preserves the joint parameter/result law, including
under every unilateral graph deviation. Its backtranslated policy is fixed
before the initial state is drawn. -/
def canonicalParameterEventSimulation {Parameter : Type}
    (setup : Setup (Player := Player) (L := L))
    (parameter : State L setup.context → Parameter) :
    GameForm.MixtureSimulationOn (setup.parameterGameForm parameter)
      setup.canonicalEventGame id (setup.eventParameterOutcome parameter)
      (fun _ _ => True) where
  compileStrategy := compileEventPolicy setup.program
  honest_law profile := by
    have base := congrArg (PMF.map (setup.parameterOutcome parameter))
      (canonical_setup_distribution setup profile)
    rw [PMF.map_comp, setup.run_map_parameterOutcome] at base
    exact base.trans (PMF.map_id _).symm
  compiled_considered _ _ := trivial
  deviation_mixture profile who replacement _ := by
    refine ⟨PMF.pure (backtranslateEventPolicy setup.program who replacement), ?_⟩
    have base := congrArg (PMF.map (setup.parameterOutcome parameter))
      (canonical_setup_deviation_distribution setup profile who replacement)
    rw [PMF.map_comp, setup.run_map_parameterOutcome] at base
    rw [PMF.pure_bind]
    exact base.trans (PMF.map_id _).symm

/-- Public scheduling preserves the same joint law through a single mixture
of source deviations drawn before private setup. No policy gains an observation. -/
def parameterEventSimulation {Parameter : Type}
    (setup : Setup (Player := Player) (L := L))
    (parameter : State L setup.context → Parameter)
    (scheduler : setup.programOrderGraph.PublicScheduler) :
    GameForm.MixtureSimulationOn (setup.parameterGameForm parameter)
      (setup.eventGame scheduler) id (setup.eventParameterOutcome parameter)
      (fun _ _ => True) :=
  (setup.canonicalParameterEventSimulation parameter).trans
    (setup.eventSchedulingSimulationOn scheduler (setup.eventParameterOutcome parameter))
    (fun _ _ => trivial)

/-- Arbitrary utility of the correlated initial parameter and public result has
the same Nash error before and after compilation. The parameterized source form
is solely a quantity of the analysis, read from the existing source execution. -/
theorem parameterEventGame_approximate_nash_iff {Parameter : Type}
    (setup : Setup (Player := Player) (L := L))
    (parameter : State L setup.context → Parameter)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (scheduler : setup.programOrderGraph.PublicScheduler)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (ε : ℝ) (profile : BehavioralProfile setup.program) :
    IsεNash (setup.eventGame scheduler)
        (fun outcome who => utility (setup.eventParameterOutcome parameter outcome) who)
        ε (compileEventProfile setup.program profile) ↔
      IsεNash (setup.parameterGameForm parameter) utility ε profile :=
  ((setup.parameterEventSimulation parameter scheduler).isεNash_compileProfile_iff
    utility ε profile (fun _ _ => trivial)).trans (and_iff_left fun _ _ =>
      hasExpectation_of_payoffIntegrable (payoffIntegrable_of_finite_support _ _
        (setup.eventGame_play_support_finite finite scheduler _)))

end Vegas.SourceProgram.Setup
