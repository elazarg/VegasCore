module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license. -/

public import GameTheoryExtensions.Analysis.Protocol.CoupledContinuations
public import GameTheoryExtensions.Protocol.ContinuationHorizon
public import GameTheory.Analysis.IncentiveCone
public import GameTheory.Protocol.Strategic
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # Nash comparisons before a player's payoff is fixed

A reference profile can certify root incentives for another profile by
matching unilateral runs only until the deviator's payoff is fixed. Each
player can have a different stopping predicate. The law after a stop may
change freely subject to the fixed payoff.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory Math.Probability

variable {Player : Type} {E : ExecutionProtocol Player} [E.FiniteMovers]
  (M : InformationModel E)

/-- Equality of the next-step laws at supported, unstopped prefixes suffices
for equality of stopped runs. Agreement is required only on one run. -/
theorem runBehavioralUntil_congr_on_support (certificate : E.WellFoundedHistories)
    (first second : Profile M.behavioralSignature) (stopped : E.History → Prop)
    (start : E.History)
    (agree : ∀ elapsed later, later ∈ (M.runBehavioralFrom first elapsed start).support →
      ¬ stopped later → ¬ E.terminal later.state →
      M.runBehavioralFrom first 1 later = M.runBehavioralFrom second 1 later) :
    M.runBehavioralUntil certificate first stopped start =
      M.runBehavioralUntil certificate second stopped start := by
  induction start using certificate.induction with
  | _ current ih =>
    by_cases stop : stopped current
    · rw [M.runBehavioralUntil_of_stopped certificate first stop,
        M.runBehavioralUntil_of_stopped certificate second stop]
    by_cases ended : E.terminal current.state
    · rw [M.runBehavioralUntil_of_terminal certificate first ended,
        M.runBehavioralUntil_of_terminal certificate second ended]
    have now : current ∈ (M.runBehavioralFrom first 0 current).support := by
      simp [runBehavioralFrom]
    rw [M.runBehavioralUntil_of_running certificate first stop ended,
      M.runBehavioralUntil_of_running certificate second stop ended,
      ← agree 0 current now stop ended]
    apply bind_congr_on_support
    intro next supported
    have successor := (M.mem_support_runBehavioralFrom_one first ended supported).1
    apply ih next successor
    intro elapsed later visited
    apply agree (1 + elapsed) later
    rw [M.runBehavioralFrom_add]
    rw [PMF.mem_support_bind_iff]
    exact ⟨next, supported, visited⟩

/-- For a common protocol, matching active policy laws on supported prefixes
is enough to match the stopped execution. Inactive choices are forced. -/
theorem runBehavioralUntil_congr_on_active_support (certificate : E.WellFoundedHistories)
    (first second : Profile M.behavioralSignature) (stopped : E.History → Prop)
    (start : E.History)
    (agree : ∀ elapsed later, later ∈ (M.runBehavioralFrom first elapsed start).support →
      ¬ stopped later → ¬ E.terminal later.state → ∀ who, E.active later.state who →
      first who (M.infoOf who later.trace) = second who (M.infoOf who later.trace)) :
    M.runBehavioralUntil certificate first stopped start =
      M.runBehavioralUntil certificate second stopped start := by
  apply M.runBehavioralUntil_congr_on_support
  intro elapsed history visited running nonterminal
  have joint := M.behavioralJoint_congr history.trace nonterminal (first := first)
    (second := second) (by
      intro who
      by_cases active : E.active history.state who
      · exact agree elapsed history visited running nonterminal who active
      · let _ := M.subsingleton_choice_of_not_active history.trace active
        let choice := supportPoint (first who (M.infoOf who history.trace))
        exact (eq_pure_of_subsingleton _ choice).trans (eq_pure_of_subsingleton _ choice).symm)
  rw [M.runBehavioralFrom_succ_of_not_terminal _ 0 nonterminal,
    M.runBehavioralFrom_succ_of_not_terminal _ 0 nonterminal, joint]
  rfl

variable [Finite E.History]

/-- When stopped laws agree, it suffices to order the continuation values
on the supported stops. At terminal histories both values are already equal. -/
theorem expect_runBehavioralTerminalFrom_le_of_stopped_law
    (certificate : E.WellFoundedHistories)
    (first second : Profile M.behavioralSignature)
    (stopped : E.History → Prop) (payoff : E.History → ℝ) (start : E.History)
    (same : M.runBehavioralUntil certificate first stopped start =
      M.runBehavioralUntil certificate second stopped start)
    (compare : ∀ history ∈ (M.runBehavioralUntil certificate second stopped start).support,
      stopped history →
        expect (M.runBehavioralTerminalFrom certificate first history) payoff ≤
          expect (M.runBehavioralTerminalFrom certificate second history) payoff) :
    expect (M.runBehavioralTerminalFrom certificate first start) payoff ≤
      expect (M.runBehavioralTerminalFrom certificate second start) payoff := by
  rw [M.expect_terminal_eq_expect_until certificate first stopped start payoff
      (payoffIntegrable_of_finite _ _),
    M.expect_terminal_eq_expect_until certificate second stopped start payoff
      (payoffIntegrable_of_finite _ _), same]
  apply expect_mono _ (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
  intro history visited
  rcases M.mem_support_runBehavioralUntil certificate second stopped start history visited with
    halt | terminal
  · exact compare history visited halt
  · simp only [runBehavioralTerminalFrom, E.randomizedBackwardLaw_of_terminal terminal, le_refl]

variable [DecidableEq Player]

end GameTheory.Protocol.InformationModel
