module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DeadlineOddsEvens.Reading

@[expose] public section

/-! # Odds–Evens as a program and as a deadline game

The program, in which a player may fail at each instruction, and the deadline game have the
same laws of final states in sequential equilibrium
(`Vegas.DeadlineOddsEvens.program_results`). Every network keeps all of these laws
(`Vegas.DeadlineOddsEvens.program_results_subset`).
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability SourceProgram DeadlineGame
open Examples.OddsEvens (program setup sourceUtility cash)

namespace DeadlineOddsEvens

/-- The payoff of the program at its end. -/
def settlement (who : Bool) (state : rules.State) : ℝ :=
  (setup.protocolReadout state).elim 0 fun terminal =>
    sourceUtility (setup.parameterOutcome (fun _ => ()) terminal) who

/-- The laws of final states of the program in sequential equilibrium. -/
def programResults : Set (PMF rules.State) :=
  {law | ∃ assessment : observed.BehavioralAssessment, assessment.IsSequentialEquilibrium
    (setup.decision_antichain (.values program))
    (setup.protocol_bounded (.values program)).wellFoundedHistories
    (fun who history => settlement who history.state) ∧
      (observed.runBehavioralTerminalFrom
        (setup.protocol_bounded (.values program)).wellFoundedHistories assessment.strategy
          rules.initHistory).map ExecutionProtocol.History.state = law}

/-- What an opening publishes in the program. -/
def published (bit : Option Bool) (opens : Bool) : PublicationResult Bool :=
  if opens then bit.elim .failure .success else .failure

theorem settlement_four (first second : Option Bool) (opens opens' : Bool) (who : Bool) :
    settlement who (some (Stage.four first second opens opens').spot) =
      cash (published first opens) (published second opens') who := by
  refine congrArg₂ (fun re ro => ((cash re ro who : Int) : ℝ)) ?_ ?_ <;>
    cases first <;> cases second <;> cases opens <;> cases opens' <;> rfl

private theorem pay_four (first second : Option Bool) (opens opens' : Bool) (who : Bool) :
    pay (some who) (Stage.four first second opens opens').trail =
      cash (published first opens) (published second opens') who := by
  cases first <;> cases second <;> cases opens <;> cases opens' <;> rfl

private theorem even_out {first second : Option Bool} {opens opens' : Bool}
    (gone : some false ∈ out (D := rounds) (Stage.four first second opens opens').trail) :
    published first opens = .failure := by
  rcases first with _ | first
  · cases opens <;> rfl
  · cases opens
    · rfl
    · cases second <;> cases opens' <;>
        simp [Stage.trail, Stage.binding, Stage.opening, out, rounds] at gone

private theorem odd_out {first second : Option Bool} {opens opens' : Bool}
    (gone : some true ∈ out (D := rounds) (Stage.four first second opens opens').trail) :
    published second opens' = .failure := by
  rcases second with _ | second
  · cases opens' <;> rfl
  · cases opens'
    · rfl
    · cases first <;> cases opens <;>
        simp [Stage.trail, Stage.binding, Stage.opening, out, rounds] at gone

theorem utility_four {first second : Option Bool} {opens opens' : Bool}
    {state : rounds.game.State} (shows_ : (Stage.four first second opens opens').Shows state)
    (who : Bool) : rounds.utility (some who) state =
      cash (published first opens) (published second opens') who := by
  unfold utility
  rw [shows_.trail]
  split_ifs with gone
  · change (0 : ℝ) = _
    cases who
    · rw [even_out gone]
      cases published second opens' <;> simp [cash]
    · rw [odd_out gone]
      cases published first opens <;> simp [cash]
  · exact pay_four first second opens opens' who

/-- Both games pay the same. -/
theorem utility_eq (history : rounds.game.arena.History)
    (stopped : rounds.game.arena.terminal history.state) (who : Bool) :
    rounds.utility (some who) history.state = settlement who (reading.read history.state) := by
  obtain ⟨stage, canonical, shows_⟩ := Stage.shows_of_trace history.trace
  rw [read_shows shows_ canonical]
  have over := shows_.leaf.mp stopped
  cases stage with
  | four first second opens opens' =>
      exact (utility_four shows_ who).trans (settlement_four first second opens opens' who).symm
  | _ => exact absurd (by simp [Stage.count]) over

/-- **The program and the deadline game have the same results in sequential
equilibrium.** The deadline game's states are read as states of the program. -/
theorem program_results :
    PMF.map reading.read '' rounds.game.Results rounds.utility = programResults := by
  have : setup.FiniteInitialSupport := inferInstance
  have : Finite rules.History :=
    setup.finite_history Examples.OddsEvens.finiteBindingTypes (.values program)
  have : Nonempty ((who : Bool) → observed.BehavioralPolicy who) :=
    ⟨(setup.uniformReference Examples.OddsEvens.finiteBindingTypes (.values program)).strategy⟩
  have : Nonempty rounds.game.Profiles := by
    obtain ⟨_, assessment, _⟩ := rounds.game.results_nonempty rounds.utility
    exact ⟨assessment.strategy⟩
  have : Finite rounds.game.arena.History :=
    Finite.of_injective _ rounds.game.state_injective
  have same := pads.results_eq
    (payoff := fun who history => settlement who history.state)
    (payoff' := fun who history => rounds.utility who history.state)
    rounds.game.terminates
    (setup.protocol_bounded (.values program)).wellFoundedHistories
    (setup.protocol_decisionRecall _) rounds.game.decisionRecall
    fun who history _ stopped reads => reads ▸ utility_eq history stopped who
  refine Eq.trans ?_ same
  ext law
  constructor
  · rintro ⟨_, ⟨assessment, equilibrium, rfl⟩, rfl⟩
    exact ⟨assessment, equilibrium, (PMF.map_comp _ _ _).symm⟩
  · rintro ⟨assessment, equilibrium, rfl⟩
    exact ⟨_, ⟨assessment, equilibrium, rfl⟩, PMF.map_comp _ _ _⟩

/-- The program has such a law. -/
theorem programResults_nonempty : programResults.Nonempty := by
  rw [← program_results]
  exact (RecordGame.results_nonempty _ _).image _

/-- **Every network keeps every result of the program.** This holds in particular for
`Vegas.DeadlineOddsEvens.mempool`, where messages can be late and lost, and everyone sees an
opening while it is pending. -/
theorem program_results_subset (N : RecordGame.Network rounds.deadlines) :
    programResults ⊆
      PMF.map (fun state => reading.read (N.read state)) '' N.game.Results N.utility := by
  rw [← program_results]
  refine (Set.image_mono (results_subset N)).trans ?_
  rintro _ ⟨_, ⟨law, isResult, rfl⟩, rfl⟩
  exact ⟨law, isResult, (PMF.map_comp _ _ _).symm⟩

end DeadlineOddsEvens

end Vegas
