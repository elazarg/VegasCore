module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.WaitingGame.Calendar

@[expose] public section

/-! # What a completed execution is worth

The payoffs of the program can be read from the two results
(`Vegas.Examples.WaitingGame.payoff_le`). A deposit can only lower them, and it is not lost by a
player whose only packet is the opening of its commitment
(`Vegas.Examples.WaitingGame.Clean.no_charge`).
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

variable {leaks : Leaks}

/-- What the program publishes for a player is its result on the ledger. -/
theorem published_outcome (outcome : graph.gameSignature.Outcome) (who : Player) :
    result outcome.1 who = some (published (setup.eventParameterOutcome (fun _ => ())
      ⟨rankedConfig (graph := graph) outcome.1 outcome.2,
        rankedConfig_terminal (graph := graph) outcome.1 outcome.2⟩).2 who) := by
  let ranked : {config : (toInformationGraph program).Config // config.cut.Terminal} :=
    ⟨rankedConfig (graph := graph) outcome.1 outcome.2,
      rankedConfig_terminal (graph := graph) outcome.1 outcome.2⟩
  obtain ⟨state, _, agree⟩ := exists_decodeState_agrees (terminalRefs program) ranked.1.store
    fun field => ranked.1.store_available_of_terminal ranked.2 field
  have decoded : terminalState program ranked = state := terminalState_eq program ranked state agree
  change _ = some (published ⟨sourcePublicEnv (terminalState program ranked), _⟩ who)
  rw [decoded]
  have read : result outcome.1 who =
      cast (congrArg (fun kind => Option (EventField.Value kind)) (output_reveal who))
        (outcome.1.outputs (reveal who)) := by
    unfold result
    generalize outcome.1.outputs (reveal who) = value
    cases who <;> cases value <;> rfl
  rw [read]
  cases who
  · exact agree (.there .here)
  · exact agree .here

/-- A configuration is complete once both players have a result. -/
theorem terminal_of_results {config : graph.Config} (both : ∀ who, result config who ≠ none) :
    config.cut.Terminal := by
  refine Finset.eq_univ_of_forall fun event => ?_
  obtain ⟨who, rfl⟩ := reveal_surjective event
  exact not_not.mp ((result_eq_none config who).not.mp (both who))

/-- The payoffs of the program, read from the two results. -/
theorem payoff_eq (loss reward : ℝ) (deposit : Player → ℝ) (e : (app leaks).Execution)
    (value : Player → PublicationResult Bool)
    (both : ∀ who, result e.application.config who = some (value who)) (who : Player) :
    payoff leaks loss reward deposit ((app leaks).finished e) who =
      worth loss reward (value who) (value !who) -
        TerminalAudit.charge (app leaks).stateTraffic
          (countAudit deadlines leaks fun actual => PMF.pure actual)
          ((app leaks).finished e) who * deposit who := by
  have terminal : e.application.config.cut.Terminal :=
    terminal_of_results fun p => by rw [both p]; exact Option.some_ne_none _
  have read (p : Player) := Option.some.inj
    ((both p).symm.trans (published_outcome ⟨e.application.config, terminal⟩ p))
  unfold payoff TerminalAudit.utility
  congr 1
  change setup.graphConfigPayoff dependencies _ _ e.application.config who = _
  rw [setup.graphConfigPayoff_terminal dependencies _ _ _ terminal, read who, read !who]
  rfl

theorem payoff_le {loss reward : ℝ} {deposit : Player → ℝ} (fair : ∀ who, 0 ≤ deposit who)
    (e : (app leaks).Execution) (value : Player → PublicationResult Bool)
    (both : ∀ who, result e.application.config who = some (value who)) (who : Player) :
    payoff leaks loss reward deposit ((app leaks).finished e) who ≤
      worth loss reward (value who) (value !who) := by
  rw [payoff_eq loss reward deposit e value both who]
  exact sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc ..).1 (fair who))

/-- The payoffs are bounded. -/
theorem payoff_bounded (loss reward : ℝ) (deposit : Player → ℝ) (who : Player) :
    ∃ bound, ∀ state, |payoff leaks loss reward deposit state who| ≤ bound := by
  refine ⟨|loss| + |reward| + |deposit who|, fun state =>
    TerminalAudit.utility_abs_le _ _ _ _ _ _ ?_⟩
  have small (own other : PublicationResult Bool) :
      |worth loss reward own other| ≤ |loss| + |reward| := by
    unfold worth
    split
    · rw [abs_neg]; exact le_add_of_nonneg_right (abs_nonneg _)
    · split
      · exact le_add_of_nonneg_left (abs_nonneg _)
      · rw [abs_zero]; positivity
  cases state with
  | none => simp only [Option.elim_none, abs_zero]; positivity
  | some control =>
      change |setup.graphConfigPayoff dependencies _ _ control.execution.application.config who| ≤ _
      unfold Setup.graphConfigPayoff
      split
      · exact small _ _
      · rw [abs_zero]; positivity

end Vegas.Examples.WaitingGame
