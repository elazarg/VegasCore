module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.WaitingGame.Equilibrium
public import Vegas.Examples.WaitingGame.Service
public import Vegas.Game.Concurrent.Correspondence

@[expose] public section

/-! # The same ledger has a Nash equilibrium that disqualifies nobody

The Nash theorem for concurrent execution applies to this ledger: its builder is timely, and a
failure does not pay in any play of the program. So the compiled clients are a Nash equilibrium in
which nobody is disqualified, for the payoffs for which every sequential equilibrium disqualifies a
player (`Vegas.Examples.WaitingGame.nash_but_not_sequential`).
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

variable {leaks : Leaks} {loss reward : ℝ}

/-- The failed reveals of a player are those that the payoffs count. -/
theorem failedReveals_eq (outcome : PublicOutcome program) (who : Player) :
    failedReveals program who outcome = if (published outcome who).isFailure then 1 else 0 := by
  unfold failedReveals
  change (List.filter (fun cell => _) [_, _]).length = _
  rw [List.filter_cons, List.filter_cons, List.filter_nil]
  change (if (decide (alice = who) && !(published outcome alice).isSuccess) = true then
      _ :: (if (decide (bob = who) && !(published outcome bob).isSuccess) = true then [_] else [])
    else if (decide (bob = who) && !(published outcome bob).isSuccess) = true then [_]
    else []).length = _
  have swap (value : PublicationResult Bool) : (!value.isSuccess) = value.isFailure := by
    cases value <;> rfl
  rw [swap, swap]
  cases who <;> generalize (published outcome alice).isFailure = first <;>
    generalize (published outcome bob).isFailure = second <;>
      cases first <;> cases second <;> rfl

theorem worth_clean {outcome : PublicOutcome program}
    (clean : ∀ who, failedReveals program who outcome = 0) (who : Player) :
    utility loss reward ((), outcome) who = 0 := by
  have kept (p : Player) : (published outcome p).isFailure = false := by
    have none_ := clean p
    rw [failedReveals_eq] at none_
    by_contra failed
    rw [ite_eq_left (by simpa using failed)] at none_
    cases none_
  change worth loss reward _ _ = 0
  unfold worth
  rw [kept who, kept !who]
  rfl

theorem failures_unprofitable (positive : 0 ≤ loss) :
    setup.FailuresUnprofitable (fun _ => ()) (utility loss reward) := by
  intro failing completing _ who _ failed clean
  refine le_of_le_of_eq ?_ (worth_clean (loss := loss) (reward := reward) clean who).symm
  change 1 ≤ failedReveals program who (publicOutcome program failing) at failed
  rw [failedReveals_eq] at failed
  change worth loss reward (published (publicOutcome program failing) who) _ ≤ 0
  unfold worth
  split
  · exact neg_nonpos.mpr positive
  · next kept =>
      rw [ite_eq_right kept] at failed
      cases failed

theorem utility_bounded (who : Player) :
    ∃ bound, ∀ outcome, |utility loss reward outcome who| ≤ bound := by
  refine ⟨|loss| + |reward|, fun outcome => ?_⟩
  change |worth loss reward _ _| ≤ _
  unfold worth
  split
  · rw [abs_neg]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · split
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [abs_zero]
      positivity

/-- What a history of the program is worth. -/
def programPayoff (loss reward : ℝ) (final : setup.intendedProtocol.History) (who : Player) : ℝ :=
  (setup.protocolReadout final.state).elim 0 fun terminal =>
    utility loss reward (setup.parameterOutcome (fun _ => ()) terminal) who

theorem programPayoff_eq (final : setup.intendedProtocol.History) (who : Player) :
    programPayoff loss reward final who = 0 := by
  unfold programPayoff
  cases read : setup.protocolReadout final.state with
  | none => rfl
  | some terminal => exact worth_clean (setup.intended_no_failed_reveals wellFormed final read) who

/-- In the program nothing depends on the players, so every profile is a Nash equilibrium. -/
theorem program_nash (profile : Profile setup.intendedModel.behavioralSignature) :
    IsεNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
      (programPayoff loss reward) 0 profile := by
  rw [show programPayoff loss reward = fun _ _ => 0 from
    funext fun final => funext fun who => programPayoff_eq final who]
  refine (isεNash_iff_expect_le_of_integrable _ fun _ _ => payoffIntegrable_constant _ _).mpr
    fun who replacement => ?_
  rw [expect_constant, expect_constant, add_zero]

/-- The clients that the compiler produces for a profile of the program. -/
abbrev clients (leaks : Leaks) (profile : Profile setup.intendedModel.behavioralSignature) :
    Player → (app leaks).Policy :=
  prefixClients setup dependencies (fun _ => 2) leaks (fun _ => 1) 0
    (setup.intendedSourceProfile (CommitmentInterface.forfeiture program) profile)

/-- The ledger as a game in which the players choose clients. -/
abbrev game (leaks : Leaks) : GameForm Player :=
  serviceGame setup dependencies (fun _ => 2) leaks (scheduler leaks) horizon

/-- **The compiled clients are a Nash equilibrium of the ledger.** -/
theorem clients_nash (positive : 0 ≤ loss)
    (profile : Profile setup.intendedModel.behavioralSignature) :
    IsεNash (game leaks) (setup.graphConfigPayoff dependencies (fun _ => ()) (utility loss reward))
      0 (clients leaks profile) :=
  (native_compileIntendedExtension_isεNash_iff setup dependencies (fun _ => 2) leaks
    (scheduler leaks) (fun _ => 1) contract relaxed wellFormed timely (fun _ => ())
    (utility loss reward) profile _ (setup.intendedSourceProfile_extends _ _) finiteBindingTypes
    utility_bounded (failures_unprofitable positive) 0 0).mp (program_nash profile)

/-- **The compiled clients disqualify nobody.** -/
theorem clients_disqualify_nobody (profile : Profile setup.intendedModel.behavioralSignature) :
    ∀ e ∈ ((app leaks).roundsFrom (initial leaks) (scheduler leaks) (clients leaks profile)
      horizon).support, e.application.config.disqualified = ∅ := fun e reached =>
  ((native_compileIntendedExtension_payoff_distribution setup dependencies (fun _ => 2) leaks
    (scheduler leaks) (fun _ => 1) contract relaxed wellFormed timely (fun _ => ())
    (utility 0 0) profile _ (setup.intendedSourceProfile_extends _ _) 0).1 e reached).2.1

/-- Without deposits the payoffs of the ledger are those of the game of clients. -/
theorem payoff_zero (state : (app leaks).ProtocolState) (who : Player) :
    payoff leaks loss reward 0 state who = state.elim 0 fun control =>
      setup.graphConfigPayoff dependencies (fun _ => ()) (utility loss reward)
        control.execution.application.config who := by
  change _ - _ * (0 : ℝ) = _
  rw [mul_zero, sub_zero]

/-- **Concurrency preserves Nash equilibrium here, and not sequential equilibrium.** On one ledger,
with one builder and the same payoffs, the compiled clients are a Nash equilibrium that disqualifies
nobody, there is a sequential equilibrium, and every sequential equilibrium disqualifies a player
with probability one. -/
theorem nash_but_not_sequential [leaks.FiniteSupport] (positive : 0 < loss)
    (ordered : loss < reward) (profile : Profile setup.intendedModel.behavioralSignature) :
    (IsεNash (game leaks)
        (setup.graphConfigPayoff dependencies (fun _ => ()) (utility loss reward)) 0
        (clients leaks profile) ∧
      ∀ e ∈ ((app leaks).roundsFrom (initial leaks) (scheduler leaks) (clients leaks profile)
        horizon).support, e.application.config.disqualified = ∅) ∧
    (∃ assessment, IsEquilibrium leaks loss reward 0 assessment) ∧
    ∀ assessment, IsEquilibrium leaks loss reward 0 assessment →
      ∀ e ∈ (execution assessment.strategy).support, e.application.config.disqualified.Nonempty :=
  ⟨⟨clients_nash positive.le profile, clients_disqualify_nobody profile⟩,
    equilibrium_exists leaks loss reward 0,
    fun _ equilibrium => equilibrium_disqualifies positive ordered (fun _ => le_rfl) equilibrium⟩

end Vegas.Examples.WaitingGame
