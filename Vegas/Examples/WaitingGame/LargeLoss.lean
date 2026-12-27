module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.WaitingGame.Builder
public import Vegas.Examples.WaitingGame.Equilibrium

@[expose] public section

/-! # A larger loss makes both players publish

If the loss is larger than the reward, then the two players together get at most zero, and less if
one of them fails. Each of them can secure zero by opening its commitment at its first turn, because
the next block takes its packet. So in every subgame-perfect equilibrium nobody is disqualified
(`Vegas.Examples.WaitingGame.perfect_disqualifies_nobody`), and this holds in every sequential
equilibrium (`Vegas.Examples.WaitingGame.equilibrium_disqualifies_nobody`).
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

variable {leaks : Leaks} {loss reward : ℝ} {deposit : Player → ℝ}

/-- A player that opens at its first turn has published after the next block. -/
structure Prompt (who : Player) (c : (app leaks).Control) : Prop where
  clean : Clean who 0 c
  own : first who ≤ c.execution.environmentRecall.length → Published c.execution who

theorem prompt (who : Player) :
    (app leaks).TurnInvariant (builder leaks) (PlaysOpenFrom who 0) (Prompt who) where
  respond remaining p e action valid plays := by
    refine ⟨(clean who 0).respond remaining p e action valid.clean plays, ?_⟩
    change first who ≤ (e.respond (app leaks) p action).environmentRecall.length →
      Published (e.respond (app leaks) p action) _
    unfold Published
    rw [(respond_kept valid.clean.schedule.kept p action).2,
      (app leaks).respond_environmentRecall e p action]
    exact valid.own
  environment remaining e next cmd valid chosen moved := by
    have schedule : OnSchedule ⟨remaining + 1, none, e⟩ := valid.clean.schedule
    refine ⟨(clean who 0).environment remaining e next cmd valid.clean chosen moved,
      fun reached => ?_⟩
    have past := (app leaks).environmentStep_environmentRecall e next cmd moved
    change first who ≤ next.environmentRecall.length at reached
    rw [past, List.length_append, List.length_singleton] at reached
    by_cases later : first who ≤ e.environmentRecall.length
    · obtain ⟨bit, known⟩ := valid.own later
      exact ⟨bit,
        ((lasting who _).environment remaining e next cmd ⟨schedule, known⟩ chosen moved).2⟩
    · have position : e.environmentRecall.length + 1 = first who := by omega
      rw [builder_first e who position] at chosen
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
      have small : first who ≤ 4 := by cases who <;> decide
      refine place_opening valid.clean (valid.clean.sent ?_) (by omega) moved
      have turn : (e.logs who).length + 0 = turns who e.environmentRecall.length :=
        schedule.turn who
      rw [show e.environmentRecall.length = first who - 1 by omega] at turn
      have once : turns who (first who - 1) = 1 := by cases who <;> rfl
      change 0 < (e.logs who).length
      omega

/-- **A player that opens at its first turn never loses anything**, whatever the other one does. -/
theorem value_prompt (worthwhile : 0 ≤ reward) {players : Player → (app leaks).Policy}
    {who : Player} (honest : players who = openFrom who 0)
    (admitted : ∀ who, Admitted who (players who)) :
    0 ≤ value loss reward deposit players 11 (begin_ leaks) who := by
  refine (expect_constant (run players 11 (begin_ leaks)) (0 : ℝ)).symm.le.trans
    (expect_mono (fun f reached => ?_) (payoffIntegrable_constant _ _) (integrable _ who))
  have last := (prompt who).runRounds players (playsOpenFrom honest) 0 11 _ f
    ⟨clean_of_empty onSchedule_start ((app leaks).initial_inputRecall _) rfl le_rfl,
      fun late => by cases who <;> cases late⟩ reached
  have done := last.clean.schedule
  have budget : 0 + f.environmentRecall.length = 11 := done.budget
  obtain ⟨_, own⟩ := last.own (by
    change first who ≤ f.environmentRecall.length
    have small : first who ≤ 4 := by cases who <;> decide
    omega)
  obtain ⟨results, known⟩ := results_exist done
  obtain ⟨trace⟩ := legal_of_run admitted (drawnHistory leaks).trace f reached
  rw [payoff_eq loss reward deposit f results known who, last.clean.no_charge trace, zero_mul,
    sub_zero, show results who = .success _ from Option.some.inj ((known _).symm.trans own)]
  change 0 ≤ ite _ reward 0
  split
  · exact worthwhile
  · exact le_rfl

/-- The two players together get at most zero, and less if one of them fails. -/
theorem payoff_sum (positive : 0 < loss) (larger : reward < loss) (fair : ∀ who, 0 ≤ deposit who)
    {e : (app leaks).Execution} (done : OnSchedule ⟨0, none, e⟩) :
    let total := payoff leaks loss reward deposit ((app leaks).finished e) alice +
      payoff leaks loss reward deposit ((app leaks).finished e) bob
    total ≤ 0 ∧ (total = 0 → ∀ who, result e.application.config who ≠ some .failure) := by
  obtain ⟨value, known⟩ := results_exist done
  have first_ := payoff_le (loss := loss) (reward := reward) fair e value known alice
  have second := payoff_le (loss := loss) (reward := reward) fair e value known bob
  have read (who : Player) : result e.application.config who = some .failure ↔
      value who = .failure := by rw [known who, Option.some.injEq]
  simp only [ne_eq, read]
  change _ ≤ worth loss reward (value alice) (value bob) at first_
  change _ ≤ worth loss reward (value bob) (value alice) at second
  cases mine : value alice <;> cases theirs : value bob <;> rw [mine, theirs] at first_ second
  · have one : _ ≤ -loss := first_
    have two : _ ≤ -loss := second
    exact ⟨by linarith, fun zero => absurd zero (by linarith)⟩
  · have one : _ ≤ -loss := first_
    have two : _ ≤ reward := second
    exact ⟨by linarith, fun zero => absurd zero (by linarith)⟩
  · have one : _ ≤ reward := first_
    have two : _ ≤ -loss := second
    exact ⟨by linarith, fun zero => absurd zero (by linarith)⟩
  · have one : _ ≤ (0 : ℝ) := first_
    have two : _ ≤ (0 : ℝ) := second
    refine ⟨by linarith, fun _ who => ?_⟩
    cases who
    · exact mine ▸ nofun
    · exact theirs ▸ nofun

/-- **If the loss is larger than the reward, a subgame-perfect equilibrium disqualifies nobody.** -/
theorem perfect_disqualifies_nobody [leaks.FiniteSupport] (worthwhile : 0 ≤ reward)
    (larger : reward < loss) (fair : ∀ who, 0 ≤ deposit who)
    {profile : ∀ who, ((menu leaks).information (initial leaks) horizon
      (builder leaks)).BehavioralPolicy who}
    (perfect : IsPerfect leaks loss reward deposit profile) :
    ∀ e ∈ (execution profile).support, e.application.config.disqualified = ∅ := by
  let players := (menu leaks).decodeProfile (initial leaks) horizon (builder leaks) profile
  have admitted : ∀ who, Admitted who (players who) :=
    (menu leaks).decodeProfile_admissible (initial leaks) horizon (builder leaks) profile
  have secured (who : Player) := (value_prompt (loss := loss) (deposit := deposit) worthwhile
    (Function.update_self (β := fun _ => (app leaks).Policy) who (openFrom who 0) players)
    (update_admitted admitted (openFrom_admitted who 0))).trans
      (perfect.best who _ (openFrom_admitted who 0))
  intro e reached
  rw [execution, roundsFrom_begin] at reached
  have done (f : (app leaks).Execution) (reached : f ∈ (run players 11 (begin_ leaks)).support) :
      OnSchedule ⟨0, none, f⟩ := support_position onSchedule_start reached
  have finite (who : Player) := integrable (loss := loss) (reward := reward) (deposit := deposit)
    (run players 11 (begin_ leaks)) who
  have both := payoffIntegrable_add (finite alice) (finite bob)
  have sums (f : (app leaks).Execution) (reached : f ∈ (run players 11 (begin_ leaks)).support) :=
    payoff_sum (reward := reward) (worthwhile.trans_lt larger) larger fair (done f reached)
  have level := expect_eq_const_of_le_on_support _ _ 0 both (fun f reached => (sums f reached).1)
    (le_antisymm (expect_le_const _ _ both 0 fun f reached => (sums f reached).1)
      ((add_nonneg (secured alice) (secured bob)).trans_eq
        (expect_add (finite alice) (finite bob)).symm)) e reached
  refine Finset.eq_empty_of_forall_notMem fun who failed => ?_
  exact (sums e reached).2 level who (((done e reached).kept.disqualified who).mp failed)

/-- **If the loss is larger than the reward, a sequential equilibrium disqualifies nobody.** -/
theorem equilibrium_disqualifies_nobody [leaks.FiniteSupport] (worthwhile : 0 ≤ reward)
    (larger : reward < loss) (fair : ∀ who, 0 ≤ deposit who)
    {assessment : ((menu leaks).information (initial leaks) horizon
      (builder leaks)).BehavioralAssessment}
    (equilibrium : IsEquilibrium leaks loss reward deposit assessment) :
    ∀ e ∈ (execution assessment.strategy).support, e.application.config.disqualified = ∅ :=
  perfect_disqualifies_nobody worthwhile larger fair equilibrium.perfect

end Vegas.Examples.WaitingGame
