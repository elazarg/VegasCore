module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Transfer.VanishingFees
public import VegasExamples.GuessingGame.Unread

@[expose] public section

/-! # Without a risk a sequential equilibrium has the results of the program

If the lottery leaves out nothing, then the ledger has a sequential equilibrium whose report has
the law that it has in a play of the program (`Vegas.Examples.GuessingGame.safe_equilibrium`). So
the distance between the two is zero without a risk, and at least one half for every small positive
risk (`Vegas.Examples.GuessingGame.equilibrium_apart`).

Without a risk Bob does not mind when to commit, so the time may still tell its bit in some
equilibria. A vanishing fee on waiting selects one in which Bob commits at once.
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {leaks : Leaks} [leaks.FiniteSupport] {loss : ℝ}

/-- Without a risk there is a sequential equilibrium in which Bob is always prompt. -/
theorem prompt_equilibrium (loses : 0 < loss) :
    ∃ assessment, IsEquilibrium safe leaks loss assessment ∧
      ∀ f ∈ (execution assessment.strategy).support, Prompt f := by
  have : Finite ((menu leaks).protocol (initial leaks) horizon (builder safe leaks)).History :=
    (menu leaks).finite_history (initial leaks) horizon (builder safe leaks)
  let bounded := (menu leaks).bounded (initial leaks) horizon (builder safe leaks)
  have states (profile : ∀ who, (model safe leaks).BehavioralPolicy who) :
      ((model safe leaks).runBehavioral profile (2 * horizon + 1)).map
        ExecutionProtocol.History.state = (execution profile).map (app leaks).finished :=
    ((menu leaks).run_eq_finish (initial leaks) horizon (builder safe leaks) profile _
      ((menu leaks).protocol (initial leaks) horizon (builder safe leaks)).initHistory
      le_rfl).trans (finish_start _)
  obtain ⟨assessment, equilibrium, heeds⟩ :=
    (model safe leaks).exists_sequentialEquilibrium_of_fees
      ((menu leaks).decisionRecall (initial leaks) horizon (builder safe leaks))
      (fun _ _ => Classical.arbitrary _) bounded
      (fun h who => payoff leaks loss h.state who) (fun who h => Heeds who h.state)
      fun fee positive assessment equilibrium h member who mine control same => by
        have reached : h.state ∈ ((execution assessment.strategy).map
            (app leaks).finished).support := by
          rw [← states]
          exact (PMF.mem_support_map_iff ..).mpr ⟨h, member, rfl⟩
        obtain ⟨f, reached, last⟩ := (PMF.mem_support_map_iff ..).mp reached
        cases last.trans same
        exact fee_prompt loses positive equilibrium f reached
  refine ⟨assessment, equilibrium, fun f reached => ?_⟩
  have last : (app leaks).finished f ∈ (((model safe leaks).runBehavioral assessment.strategy
      (2 * horizon + 1)).map ExecutionProtocol.History.state).support := by
    rw [states]
    exact (PMF.mem_support_map_iff ..).mpr ⟨f, reached, rfl⟩
  obtain ⟨h, member, same⟩ := (PMF.mem_support_map_iff ..).mp last
  exact heeds h member bob rfl _ same

/-- **Without a risk the ledger has a sequential equilibrium with the results of the program.** -/
theorem safe_equilibrium (loses : 0 < loss) :
    ∃ assessment, IsEquilibrium safe leaks loss assessment ∧
      ∃ profile, (execution assessment.strategy).map ledgerReport =
        (programRun profile).map programReport := by
  obtain ⟨assessment, equilibrium, prompt⟩ := prompt_equilibrium (leaks := leaks) loses
  have admitted := decoded_admitted (risk := safe) assessment.strategy
  have best := equilibrium.optimal alice
  have within {bit : Bool} {f : (app leaks).Execution}
      (reached : f ∈ (run safe (decoded safe assessment.strategy) 22 (begin_ leaks bit)).support) :
      f ∈ (execution assessment.strategy).support := by
    rw [execution, roundsFrom_eq]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨bit, mem_support_uniformLaw bit, reached⟩
  obtain ⟨guess, law⟩ := prompt_report admitted (fun bit f reached => prompt f (within reached))
    fun bit f reached => never_fails admitted (equilibrium_starts loses best)
      (equilibrium_opens loses best) (equilibrium_commits loses best) reached
  obtain ⟨profile, same⟩ := program_guess guess
  exact ⟨assessment, equilibrium, profile, law.trans same.symm⟩

end Vegas.Examples.GuessingGame
