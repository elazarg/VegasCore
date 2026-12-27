module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.Service
public import Vegas.Foundation.BinarySampling
public import Vegas.Game.Client.Observables
public import Vegas.Game.Client.Rational
public import Interaction.ReactiveRationalExecution
public import Vegas.Ledger.Contract.CommandFrame
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-! # Exact executable implementation of a selected source equilibrium -/

noncomputable section

namespace Vegas.Examples.ClientRepresentability

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Protocol
  GameTheory.Math.Probability OddsEvens

/-- A fixed two-binding source and periodic ledger with indifferent players. -/
def specification := OddsEvensRaw.boundedSpecification (fun _ _ => 0) 0 0
  (by norm_num) (by norm_num) (by simp)

/-- Read the second published bit, with a fixed fallback at a failed readout. -/
def publishedBit (terminal : Option (Config Player simpleExpr program.terminalCtx)) : Bool :=
  terminal.elim false fun c => ((publicOutcome program c).values.get .here).getD false

/-- The selected source policy uses the supplied law at both commitments and opens both. -/
def binaryAssessment (μ : PMF Bool) (full : ∀ b, b ∈ μ.support) :=
  setup.intendedModel.bayesAssessment (bitProfile (fun _ => μ))
    (CoordinationService.bitProfile_full (fun _ => μ) (fun _ => full))
    setup.intended_decision_antichain

def sourceBitLaw (a : setup.intendedModel.BehavioralAssessment) : PMF Bool :=
  (setup.intendedModel.runBehavioral a.strategy (instructionCount program + 1)).map
    (fun final => publishedBit (setup.protocolReadout final.state))

/-- Every fully supported binary law occurs at equilibrium in this fixed source game. -/
theorem binaryAssessment_correct (μ : PMF Bool) (full : ∀ b, b ∈ μ.support) :
    setup.IntendedSequentialEquilibrium (fun _ => ()) (fun _ _ => 0) (binaryAssessment μ full) ∧
      sourceBitLaw (binaryAssessment μ full) = μ := by
  let profile := bitProfile (fun _ => μ)
  constructor
  · apply CoordinationService.source_sequential_of_indifferent (fun _ _ _ => 0)
      (fun _ => μ) (fun _ => full) (fun _ => 0)
    intro who alt
    have zero (h : setup.intendedProtocol.History) :
        CoordinationService.publicationReward (fun _ _ _ => 0) h who = 0 := by
      unfold CoordinationService.publicationReward
      cases setup.protocolReadout h.state <;> rfl
    simp only [zero, expect_constant]
  · have read := congrArg (PMF.map publishedBit) (sourceDecoded_run profile)
    simp only [PMF.map_comp, Function.comp_def] at read
    refine read.trans ?_
    rw [sourceDecoded_bitRun, PMF.map_bind]
    change ((firstBitDistribution profile).bind fun e =>
      ((secondBitDistribution (bitProfile (fun _ => μ))).map (bitConfig e)).map
        (fun terminal => publishedBit (some terminal))) = μ
    rw [secondBitDistribution_bitProfile]
    have bit (e b : Bool) : publishedBit (some (bitConfig e b)) = b := rfl
    simp only [PMF.map_comp, Function.comp_def, bit, PMF.bind_const]
    exact PMF.map_id μ

open OddsEvensService

/-- Law observable from any physical client profile on the fixed ledger. -/
def ledgerBitLaw (players : Player → app.Policy) : PMF Bool :=
  (app.finish initial horizon scheduler players none).bind fun state =>
    (specification.game.observation state).map fun out => publishedBit out.1

theorem ledgerBitLaw_clients {a : setup.intendedModel.BehavioralAssessment}
    (compiled : ClientCompilation specification a) :
    ledgerBitLaw compiled.clients = sourceBitLaw a :=
  compiled.clients_postprocessDistribution (fun out => PMF.pure (publishedBit out.1))

theorem ledgerBitLaw_ledgerClients {a : setup.intendedModel.BehavioralAssessment}
    (compiled : ClientCompilation specification a) :
    ledgerBitLaw compiled.ledgerClients = sourceBitLaw a :=
  compiled.ledgerClients_postprocessDistribution (by intro _ _; rfl)
    (fun out => PMF.pure (publishedBit out.1))

/-- On one fixed funded runtime, every countable language of joint client programs
misses some selected source equilibrium. Even preserving one public bit from the
initial state is impossible for that selection, for every certified completion. -/
theorem exists_source_equilibrium_outside_client_code {Code : Type*} [Countable Code]
    (runCode : Code → Player → app.Policy) :
    ∃ a : setup.intendedModel.BehavioralAssessment,
      setup.IntendedSequentialEquilibrium (fun _ => ()) (fun _ _ => 0) a ∧
      ∀ code, ledgerBitLaw (runCode code) ≠ sourceBitLaw a := by
  obtain ⟨μ, full, missing⟩ := exists_binary_policy_outside_code_range
    (fun c => ledgerBitLaw (runCode c))
  obtain ⟨eqm, target⟩ := binaryAssessment_correct μ full
  exact ⟨binaryAssessment μ full, eqm, fun code same => missing ⟨code, same.trans target⟩⟩

/-- The fixed service has rational terminal bit probabilities for every collection
of finite rational callbacks, even when their denominators depend on private recall. -/
theorem ledgerBitLaw_finiteRational {players : Player → app.Policy}
    (responses : ∀ who past view, FiniteRational (players who past view)) :
    FiniteRational (ledgerBitLaw players) := by
  have run := app.finish_finiteRational (initial := initial) horizon (scheduler := scheduler)
    (players := players) (FiniteRational.map (FiniteRational.map (FiniteRational.pure _) _) _)
    (fun _ _ => FiniteRational.pure _) ?_ (fun _ _ => FiniteRational.pure _) responses none
  · have read (state : app.ProtocolState) :
        (specification.game.observation state).map (fun out => publishedBit out.1) =
        PMF.pure (publishedBit (sourceReadout setup OddsEvensService.timeouts leaks state)) := by
      unfold ClientGame.observation
      rw [PMF.map_comp]
      exact PMF.map_const (specification.game.settlement state)
        (publishedBit (sourceReadout setup OddsEvensService.timeouts leaks state))
    exact run.bind fun s _ => read s ▸ FiniteRational.pure _
  · intro state cmd
    change FiniteRational ((environmentStep OddsEvensService.timeouts state cmd).map _)
    apply FiniteRational.map
    cases cmd with
    | advanceClock | expire => exact .pure _
    | executeSample event =>
      have owned : compiled.actor? event = some (decide (event.val = 1 ∨ event.val = 3)) := by
        change Fin 4 at event
        fin_cases event <;> rfl
      rw [environmentStep_executeSample_of_owned _ _ _ _ owned]
      exact .pure _

/-- Compare a rational threshold in the unit interval with the selected source bias
using rational arithmetic alone. -/
def belowBias (q : ℚ) : Bool := decide ((q + 1)^2 < 2)

theorem belowBias_correct {q : ℚ} (nonneg : 0 ≤ q) :
    belowBias q = true ↔ (q : ℝ) < Real.sqrt 2 - 1 := by
  rw [belowBias, decide_eq_true_eq]
  have square : (q + 1)^2 < 2 ↔ ((q : ℝ) + 1)^2 < 2 := by exact_mod_cast Iff.rfl
  rw [square]
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have pos := Real.sqrt_nonneg (2 : ℝ)
  have zero : 0 ≤ (q : ℝ) := by exact_mod_cast nonneg
  constructor <;> intro h <;> nlinarith

theorem bias_mem : Real.sqrt 2 - 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have nonneg := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

def algebraicLaw : PMF Bool :=
  mix (Real.sqrt 2 - 1) bias_mem.1.le bias_mem.2.le (PMF.pure true) (PMF.pure false)

theorem algebraicLaw_full (b : Bool) : b ∈ algebraicLaw.support := by
  cases b with
  | false => exact mem_support_mix_right _ _ _ bias_mem.2 (by simp)
  | true => exact mem_support_mix_left _ _ _ bias_mem.1 (by simp)

/-- Both source commitments use the computably specified algebraic lottery. -/
def selectedAssessment := binaryAssessment algebraicLaw algebraicLaw_full

theorem selected_sequential :
    setup.IntendedSequentialEquilibrium (fun _ => ()) (fun _ _ => 0) selectedAssessment :=
  (binaryAssessment_correct algebraicLaw algebraicLaw_full).1

theorem selected_bit_probability :
    ((sourceBitLaw selectedAssessment) true).toReal = Real.sqrt 2 - 1 := by
  rw [selectedAssessment, (binaryAssessment_correct algebraicLaw algebraicLaw_full).2]
  simp [algebraicLaw, bias_mem.1.le]

/-- Fresh fair bits implement the selected source bias exactly with almost sure termination. -/
theorem fair_bits_realize_selected_bias :
    Filter.Tendsto (fun n => ((BinarySampling.prefixLaw belowBias 0 1 n) (some true)).toReal)
      Filter.atTop (nhds (((sourceBitLaw selectedAssessment) true).toReal)) ∧
    Filter.Tendsto (fun n => ((BinarySampling.prefixLaw belowBias 0 1 n) none).toReal)
      Filter.atTop (nhds 0) := by
  rw [selected_bit_probability]
  exact BinarySampling.read_probability belowBias ⟨bias_mem.1.le, bias_mem.2.le⟩
    (fun _ member => belowBias_correct member.1)

/-- No bounded-ticket clients implement this effectively specified source equilibrium,
even on its initialized public bit. The bound may vary with player, view and recall. -/
theorem ticket_clients_miss_selected_equilibrium
    (tickets : Player → List app.PlayerEntry → app.PlayerView →
      RationalDistribution.Sampler app.Action) :
    ledgerBitLaw (fun who past view => (tickets who past view).law) ≠
      sourceBitLaw selectedAssessment := by
  intro same
  have finite := ledgerBitLaw_finiteRational (fun who past view =>
    (tickets who past view).finiteRational)
  obtain ⟨q, rational⟩ := finite.mass true
  rw [same, selected_bit_probability] at rational
  exact (irrational_sqrt_two.sub_natCast 1) ⟨q, by simpa using rational.symm⟩

/-- For this explicit source equilibrium the representation premise of the rational-row
compiler fails for every certified native completion. -/
theorem no_rational_rows_for_selected_completion
    (compiled : ClientCompilation specification selectedAssessment) :
    ¬ ∃ rows : ∀ i, RationalMenuPolicy (bounds.rawMenu OddsEvensService.timeouts leaks) i,
      (fun i => (rows i).behavioral initial horizon scheduler) = compiled.assessment.strategy := by
  rintro ⟨rows, represented⟩
  apply ticket_clients_miss_selected_equilibrium (fun who => (rows who).compile)
  have same := funext fun who => (compiled.clients_eq_of_rational_rows rows represented who).1
  exact (congrArg ledgerBitLaw same).trans (ledgerBitLaw_clients compiled)

end Vegas.Examples.ClientRepresentability
