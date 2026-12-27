module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Math.Probability.TotalVariation
public import Vegas.Examples.GuessingGame.Equilibrium
public import Vegas.Examples.GuessingGame.Nash

@[expose] public section

/-! # A small risk moves every sequential equilibrium far from the program

Let the lottery leave out a packet with a small probability `risk`. For players with fixed clients
this hardly matters: the law of the executions moves by at most `risk`
(`Vegas.Examples.GuessingGame.lottery_close`). For sequential equilibria it matters a lot. In the
program Alice's guess is wrong with probability one half, whatever the players do, and on the ledger
no sequential equilibrium has a wrong guess. So the reports of the two are at least one half apart,
however small the risk is (`Vegas.Examples.GuessingGame.equilibrium_apart`), while the compiled
clients keep the report of the program and are a Nash equilibrium
(`Vegas.Examples.GuessingGame.small_risk`).
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks} {loss : ℝ}
  {players : Player → (app leaks).Policy}

/-! ## For fixed clients the lottery hardly matters -/

private theorem mix_close {α : Type*} (t : ℝ) (low : 0 ≤ t) (high : t ≤ 1) (first second : PMF α) :
    PMF.WithinTV t (mix t low high first second) second := by
  have close := PMF.WithinTV.of_domination second (mix t low high first second) (1 - t)
    (by linarith) fun value => by
      rw [mix_apply_toReal]
      exact le_add_of_nonneg_left (mul_nonneg low ENNReal.toReal_nonneg)
  rw [sub_sub_cancel] at close
  exact close.symm

/-- The lottery that leaves out nothing. -/
def safe : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

theorem perform_mix (duty : Duty) (view : (app leaks).EnvironmentView) :
    ∃ left, perform risk leaks duty view =
      mix risk.1 risk.2.1 risk.2.2 left (perform safe leaks duty view) := by
  cases duty with
  | lottery =>
      unfold perform
      simp only
      split
      · exact ⟨_, (mix_self ..).symm⟩
      · exact ⟨PMF.pure .wait, congrArg _ (mix_zero _ _).symm⟩
  | _ => exact ⟨_, (mix_self ..).symm⟩

theorem round_mix (e : (app leaks).Execution) : ∃ left, run risk players 1 e =
    mix risk.1 risk.2.1 risk.2.2 left (run safe players 1 e) := by
  obtain ⟨left, same⟩ := perform_mix (risk := risk) (calendar e.environmentRecall.length)
    (e.observeEnvironment (app leaks))
  refine ⟨(left.bind fun cmd => (app leaks).dispatch players cmd e).bind PMF.pure, ?_⟩
  change ((perform risk leaks _ _).bind _).bind _ =
    mix _ _ _ _ (((perform safe leaks _ _).bind _).bind _)
  rw [same, mix_bind, mix_bind]
  rfl

theorem round_same (e : (app leaks).Execution)
    (other : calendar e.environmentRecall.length ≠ .lottery) :
    run risk players 1 e = run safe players 1 e := by
  have same (view : (app leaks).EnvironmentView) :
      perform risk leaks (calendar e.environmentRecall.length) view =
        perform safe leaks (calendar e.environmentRecall.length) view := by
    cases duty : calendar e.environmentRecall.length with
    | lottery => exact absurd duty other
    | _ => rfl
  change ((perform risk leaks (calendar _) _).bind _).bind _ =
    ((perform safe leaks (calendar _) _).bind _).bind _
  rw [same]
  rfl

theorem lottery_once : ∀ n < 22, calendar n = .lottery → n = 6 := by decide

theorem round_split (count : ℕ) (e : (app leaks).Execution) :
    run risk players (count + 1) e = (run risk players 1 e).bind (run risk players count) := by
  rw [Nat.add_comm]
  exact (app leaks).runRounds_add ..

/-- After the lottery its risk does not matter. -/
theorem run_same {count : ℕ} (late : count ≤ 15) {e : (app leaks).Execution}
    (valid : OnSchedule ⟨count, none, e⟩) :
    run risk players count e = run safe players count e := by
  induction count generalizing e with
  | zero => rfl
  | succ count more =>
      have place := valid.place
      have calm : calendar e.environmentRecall.length ≠ .lottery := fun duty => by
        have := lottery_once _ (by omega) duty
        omega
      rw [round_split (risk := risk) count, round_split (risk := safe) count, ← round_same e calm]
      exact bind_congr_on_support _ fun middle reached =>
        more (by omega) (valid.run (remaining := count) (count := 1) reached)

theorem run_close {count : ℕ} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨count, none, e⟩) :
    PMF.WithinTV risk.1 (run risk players count e) (run safe players count e) := by
  induction count generalizing e with
  | zero => exact (PMF.WithinTV.refl _).mono risk.2.1
  | succ count more =>
      rw [round_split (risk := risk) count, round_split (risk := safe) count]
      by_cases duty : calendar e.environmentRecall.length = .lottery
      · have place := valid.place
        have := lottery_once _ (by omega) duty
        have later : (run risk players 1 e).bind (run risk players count) =
            (run risk players 1 e).bind (run safe players count) :=
          bind_congr_on_support _ fun middle reached => run_same (by omega)
            (valid.run (remaining := count) (count := 1) reached)
        obtain ⟨left, same⟩ := round_mix (risk := risk) (players := players) e
        rw [later, same, mix_bind]
        exact mix_close _ _ _ _ _
      · rw [round_same e duty]
        have each (middle) (reached : middle ∈ (run safe players 1 e).support) :
            PMF.WithinTV risk.1 (run risk players count middle) (run safe players count middle) :=
          more (valid.run (remaining := count) (count := 1) reached)
        exact (PMF.WithinTV.bind_right_expect _ (fun _ => risk.1)
          (payoffIntegrable_constant _ _) each).mono (expect_constant _ _).le

/-- **For fixed clients the lottery changes the law of the executions by at most its risk.** -/
theorem lottery_close (players : Player → (app leaks).Policy) :
    PMF.WithinTV risk.1
      ((app leaks).roundsFrom (initial leaks) (builder risk leaks) players horizon)
      ((app leaks).roundsFrom (initial leaks) (builder safe leaks) players horizon) := by
  rw [roundsFrom_eq, roundsFrom_eq]
  exact (PMF.WithinTV.bind_right_expect _ (fun _ => risk.1) (payoffIntegrable_constant _ _)
    fun bit _ => run_close (onSchedule_begin bit)).mono (expect_constant _ _).le

/-! ## For equilibria it matters a lot -/

/-- **Every sequential equilibrium is at least one half away from every play of the program**,
however small the risk is. -/
theorem equilibrium_apart [leaks.FiniteSupport] (positive : 0 < risk.1) (loses : 0 < loss)
    (small : risk.1 * (1 + loss) < 1)
    {assessment : (model risk leaks).BehavioralAssessment}
    (equilibrium : IsEquilibrium risk leaks loss assessment)
    (profile : Profile setup.intendedModel.behavioralSignature) {error : ℝ}
    (close : PMF.WithinTV error ((execution assessment.strategy).map ledgerReport)
      ((programRun profile).map programReport)) : 1 / 2 ≤ error := by
  have never : expect ((execution assessment.strategy).map ledgerReport) missed = 0 := by
    rw [expect_map]
    refine (expect_congr_on_support fun e reached => ?_).trans (expect_constant _ 0)
    change missed (ledgerReport e) = 0
    unfold ledgerReport
    cases known : shown e alice with
    | none => rfl
    | some told =>
        cases told with
        | failure => rfl
        | success value =>
            exact ite_eq_left
              (equilibrium_right positive loses small equilibrium e reached value known)
  have gap := close.symm.expect_sub_le missed 0 1 fun told _ => by
    unfold missed
    split
    · split <;> norm_num
    · norm_num
  rw [program_missed, never] at gap
  linarith

/-- **However small the risk is, concurrency preserves Nash equilibrium here, and it moves every
sequential equilibrium far away.** The compiled clients of a profile of the program are a Nash
equilibrium of the ledger, with the report of the program. There is a sequential equilibrium, and
the report of every sequential equilibrium is at least one half away from that of the program. This
holds for every loss, if the risk is small enough. -/
theorem small_risk [leaks.FiniteSupport] (positive : 0 < risk.1) (loses : 0 < loss)
    (small : risk.1 * (1 + loss) < 1)
    (profile : Profile setup.intendedModel.behavioralSignature) :
    (IsεNash (game risk leaks) (setup.graphConfigPayoff dependencies secret (utility loss)) 0
        (clients leaks profile) ∧
      ((app leaks).roundsFrom (initial leaks) (builder risk leaks) (clients leaks profile)
        horizon).map ledgerReport = (programRun profile).map programReport) ∧
    (∃ assessment, IsEquilibrium risk leaks loss assessment) ∧
    ∀ assessment, IsEquilibrium risk leaks loss assessment → ∀ error,
      PMF.WithinTV error ((execution assessment.strategy).map ledgerReport)
        ((programRun profile).map programReport) → 1 / 2 ≤ error :=
  ⟨⟨clients_nash loses.le profile, clients_report profile⟩, equilibrium_exists risk leaks loss,
    fun _ equilibrium _ close =>
      equilibrium_apart positive loses small equilibrium profile close⟩

end Vegas.Examples.GuessingGame
