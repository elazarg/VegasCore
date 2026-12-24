module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateDrop.Limits
public import Vegas.Examples.LateDrop.Rationality

@[expose] public section

/-! # Equilibria lost when late openings become possible

In the smaller game the listener's belief after a failure is free of its
beliefs after a success. One equilibrium punishes every review
(`exists_punishing`): the listener blames `high` for the failure, and the
threat keeps the insider quiet.

* No equilibrium of the larger game agrees with that assessment on the
  decisions of the smaller game (`punishing_not_extended`). This holds even
  when every type wants to open, so that no opening fails in play.
* If `loath` has positive probability, no equilibrium of the larger game has
  the same law of results (`punishing_result_not_attained`).
* If `loath` has probability zero, some equilibrium of the larger game has the
  same law of results, with other beliefs and another reply to a review
  (`exists_same_result`).
-/


noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace LateDrop

variable {G : LateDrop} {late : Bool}

/-! ## The two constructed equilibria -/

/-- Error orders under which `high` is the likely cause of a failure. -/
private def blame : State → ℕ
  | .early .low | .failed .loath _ => 1
  | _ => 0

/-- **An equilibrium that punishes.** In the smaller game the types that want to
open do so at the first turn, `loath` stays silent, the insider keeps quiet
about a failure of `loath`, and the listener would punish every review. -/
theorem exists_punishing (G : LateDrop) :
    ∃ assessment : (G.model false).BehavioralAssessment,
      IsEquilibrium assessment ∧ assessment.strategy = intended G false true := by
  obtain ⟨assessment, sequence, rate, strategy, consistent, converges, vanishes, approximate⟩ :=
    exists_limit G false (moves true) blame
  refine ⟨assessment, ⟨rational_of_beliefs true strategy ?_ ?_, consistent⟩, strategy⟩
  · intro site timely seen
    cases timely
    · rw [weight_eq_zero _ _ (not_reached_included _)]
      norm_num
    · have equal (n : ℕ) : weight (sequence n) site (.opened .low true) * (1 - rate n) =
          weight (sequence n) site (.opened .high true) * (1 - rate n ^ 2) := by
        obtain ⟨_, _, mixed, bayes, chance⟩ := approximate n
        have cross := weight_cross mixed bayes site (reached_opened false G.mass_low_pos.ne')
          (reached_opened false G.mass_high_pos.ne') seen.symm seen.symm
        simp only [path, pathOpened, ite_true, chance .sender (.early _) rfl rfl, G.mass_low_eq]
          at cross
        simp only [moves, blame, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ite_true,
          zero_add, pow_one] at cross
        exact mul_left_cancel₀ G.mass_high_pos.ne' (by linear_combination cross)
      have left := (weight_tendsto converges site (.opened .low true)).mul
        (vanishes.const_sub 1)
      have right := (weight_tendsto converges site (.opened .high true)).mul
        ((vanishes.pow 2).const_sub 1)
      simp only [equal] at left
      have same := tendsto_nhds_unique left right
      have total := expect_opened assessment site seen fun _ => 1
      rw [expect_constant] at total
      linarith
  · intro site seen
    simp only [ite_true]
    have mild : weight assessment site (.reviewed .low false) = 0 := by
      have equal (n : ℕ) : weight (sequence n) site (.reviewed .low false) =
          weight (sequence n) site (.reviewed .high false) * rate n := by
        obtain ⟨positive, small, mixed, bayes, chance⟩ := approximate n
        have cross := weight_cross mixed bayes site
          (reached_silent false G.mass_low_pos.ne').review
          (reached_silent false G.mass_high_pos.ne').review seen.symm seen.symm
        simp only [path, pathFailed, heads_late, Bool.false_eq_true, ite_false, G.mass_low_eq,
          chance .sender (.early _) rfl rfl, chance .insider (.failed _ _) rfl rfl] at cross
        simp only [moves, blame, Kind.committed, ne_eq, reduceCtorEq, not_false_eq_true,
          decide_true, Bool.true_or, ite_true, zero_add, pow_one] at cross
        refine mul_right_cancel₀ (mul_pos (mul_pos G.mass_high_pos positive)
          (sub_pos.mpr small)).ne' ?_
        linear_combination cross
      have right := (weight_tendsto converges site (.reviewed .high false)).mul vanishes
      simp only [← equal, mul_zero] at right
      exact tendsto_nhds_unique (weight_tendsto converges site _) right
    have loath : weight assessment site (.reviewed .loath false) = 0 := by
      by_cases possible : G.mass .loath = 0
      · refine weight_eq_zero _ _ fun reached => ?_
        obtain ⟨_, _, mixed, _⟩ := approximate 0
        have positive := path_pos mixed reached
        simp [path, pathFailed, possible] at positive
      have equal (n : ℕ) : weight (sequence n) site (.reviewed .loath false) * G.mass .high =
          weight (sequence n) site (.reviewed .high false) * G.mass .loath * rate n := by
        obtain ⟨positive, small, mixed, bayes, chance⟩ := approximate n
        have cross := weight_cross mixed bayes site (reached_silent false possible).review
          (reached_silent false G.mass_high_pos.ne').review seen.symm seen.symm
        simp only [path, pathFailed, heads_late, Bool.false_eq_true, ite_false,
          chance .sender (.early _) rfl rfl, chance .insider (.failed _ _) rfl rfl] at cross
        simp only [moves, blame, Kind.committed, ne_eq, reduceCtorEq, not_false_eq_true,
          not_true_eq_false, decide_true, decide_false, Bool.true_or, Bool.false_or,
          Bool.not_true, Bool.false_eq_true, ite_true, ite_false, zero_add, pow_one] at cross
        refine mul_right_cancel₀ (mul_pos positive (sub_pos.mpr small)).ne' ?_
        linear_combination cross
      have left := (weight_tendsto converges site (.reviewed .loath false)).mul_const
        (G.mass .high)
      have right := ((weight_tendsto converges site (.reviewed .high false)).mul_const
        (G.mass .loath)).mul vanishes
      simp only [equal] at left
      have zero := tendsto_nhds_unique left right
      rw [mul_zero] at zero
      exact (mul_eq_zero.mp zero).resolve_right G.mass_high_pos.ne'
    have total := expect_reviewed assessment site seen fun _ => 1
    rw [expect_constant, sum_kind] at total
    simp only [Fintype.sum_bool, mul_one, mild, loath,
      weight_eq_zero _ _ (not_reached_dropped _)] at total ⊢
    linarith

/-- **An equilibrium that excuses.** In the larger game the types that want to
open do so at the first turn and the listener excuses every review. -/
theorem exists_excusing (included : 0 < G.q) (dropped : G.q < 1) :
    ∃ assessment : (G.model true).BehavioralAssessment,
      IsEquilibrium assessment ∧ assessment.strategy = intended G true false := by
  obtain ⟨assessment, sequence, rate, strategy, consistent, converges, -, approximate⟩ :=
    exists_limit G true (moves false) fun _ => 0
  -- The errors do not distinguish `low` from `high`, so neither do the beliefs.
  have equal (site : (G.model true).InformationSite .listener) (state : Kind → State)
      (low : Reached G true (state .low)) (high : Reached G true (state .high))
      (seen : ∀ kind : Kind, kind ≠ .loath → view .listener (state kind) = site.1)
      (paths : ∀ n, path (sequence n).strategy (state .low) =
        path (sequence n).strategy (state .high)) :
      weight assessment site (state .low) = weight assessment site (state .high) := by
    have same (n : ℕ) : weight (sequence n) site (state .low) =
        weight (sequence n) site (state .high) := by
      obtain ⟨_, _, mixed, bayes, _⟩ := approximate n
      have cross := weight_cross mixed bayes site low high (seen .low (by decide))
        (seen .high (by decide))
      rw [paths] at cross
      exact mul_right_cancel₀ (path_pos mixed high).ne' cross
    exact tendsto_nhds_unique (weight_tendsto converges site _)
      (by simpa only [same] using weight_tendsto converges site (state .high))
  refine ⟨assessment, ⟨rational_of_beliefs false strategy ?_ ?_, consistent⟩, strategy⟩
  · intro site timely seen
    have same := equal site (fun kind => .opened kind timely)
      (by cases timely
          · exact reached_included G.mass_low_pos.ne' included.ne'
          · exact reached_opened true G.mass_low_pos.ne')
      (by cases timely
          · exact reached_included G.mass_high_pos.ne' included.ne'
          · exact reached_opened true G.mass_high_pos.ne')
      (fun kind opens => by rw [seen, view, committed_of_opens opens]) fun n => by
        obtain ⟨_, _, _, _, chance⟩ := approximate n
        simp only [path, pathOpened, chance .sender (.early _) rfl rfl,
          chance .sender (.late _) rfl rfl, G.mass_low_eq]
        rfl
    have total := expect_opened assessment site seen fun _ => 1
    rw [expect_constant] at total
    linarith
  · intro site seen
    have same (sent : Bool) := equal site (fun kind => .reviewed kind sent)
      (by cases sent
          · exact (reached_silent true G.mass_low_pos.ne').review
          · exact (reached_dropped G.mass_low_pos.ne' dropped.ne).review)
      (by cases sent
          · exact (reached_silent true G.mass_high_pos.ne').review
          · exact (reached_dropped G.mass_high_pos.ne' dropped.ne).review)
      (fun _ _ => seen.symm) fun n => by
        obtain ⟨_, _, _, _, chance⟩ := approximate n
        simp only [path, pathFailed, chance .sender (.early _) rfl rfl,
          chance .sender (.late _) rfl rfl, G.mass_low_eq]
        rfl
    have total := expect_reviewed assessment site seen fun _ => 1
    rw [expect_constant, sum_kind] at total
    simp only [Fintype.sum_bool, mul_one] at total
    have := weight_nonneg assessment site (.reviewed .loath true)
    have := weight_nonneg assessment site (.reviewed .loath false)
    have := same true
    have := same false
    simp only [Bool.false_eq_true, ite_false]
    linarith

/-! ## Results -/

/-- The result of a final state, without when or whether an opening was sent. -/
def State.report : State → State
  | .settled kind _ guess => .settled kind true guess
  | .quiet kind _ => .quiet kind false
  | .judged kind _ punish => .judged kind false punish
  | state => state

/-- The law of results of an assessment. -/
def result (assessment : (G.model late).BehavioralAssessment) : PMF State :=
  ((G.model late).runBehavioralTerminalFrom (terminates G late) assessment.strategy
    (G.arena late).initHistory).map fun final => final.state.report

theorem result_apply (assessment : (G.model late).BehavioralAssessment) (state : State) :
    (result assessment state).toReal =
      value assessment.strategy (fun final => if state = final.report then 1 else 0) .start := by
  have mass := expect_ite_eq (result assessment) state 1
  rw [mul_one, result, expect_map] at mass
  rw [result, ← mass]
  exact expect_terminal assessment.strategy
    (fun final => if state = final.report then 1 else 0) (G.arena late).initHistory

/-- The probability that a type that wants to open succeeds and is answered safely. -/
theorem result_safe (assessment : (G.model late).BehavioralAssessment) {kind : Kind}
    (opens : kind ≠ .loath) :
    (result assessment (.settled kind true false)).toReal = G.mass kind *
      (heads (assessment.strategy .sender) (.early kind) *
          (1 - heads (assessment.strategy .listener) (.opened .low true)) +
        (1 - heads (assessment.strategy .sender) (.early kind)) *
          (heads (assessment.strategy .sender) (.late kind) *
            (G.q * (1 - heads (assessment.strategy .listener) (.opened .low false))))) := by
  rw [result_apply]
  cases kind
  · simp [value, flow, State.report, Kind.committed]
  · simp [value, flow, State.report, Kind.committed]
  · exact (opens rfl).elim

/-- The probability that `loath` fails and the insider keeps quiet. -/
theorem result_quiet (assessment : (G.model late).BehavioralAssessment) :
    (result assessment (.quiet .loath false)).toReal = G.mass .loath *
      ((1 - heads (assessment.strategy .sender) (.early .loath)) *
        (1 - heads (assessment.strategy .sender) (.late .loath) * G.q) *
          (1 - heads (assessment.strategy .insider) (.failed .loath false))) := by
  rw [result_apply]
  simp only [value, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    flow, State.report, Kind.committed, reduceCtorEq, State.quiet.injEq, and_true,
    ite_true, ite_false]
  ring

/-- The intended play of a type that wants to open ends in a safe answer. -/
theorem value_intended (punishes : Bool) (payoff : State → ℝ) {kind : Kind}
    (opens : kind ≠ .loath) :
    value (intended G late punishes) payoff (.early kind) = payoff (.settled kind true false) := by
  simp [value, flow, heads_intended, moves, State.actor, State.offers, opens]

/-! ## What the larger game loses -/

section Loss

variable {assessment : (G.model false).BehavioralAssessment}
  (strategy : assessment.strategy = intended G false true)
include strategy

/-- No equilibrium of the larger game keeps the punishing assessment's decisions
at the information sets of the smaller game. The sender's second turn, where the
menus differ, is left out of the comparison. -/
theorem punishing_not_extended (tempting : 1 < 3 * G.q) (dropped : G.q < 1)
    {extension : (G.model true).BehavioralAssessment} (equilibrium : IsEquilibrium extension) :
    ∃ (who : Role) (site : (G.model false).InformationSite who),
      (∀ kind, site.1 ≠ .late kind) ∧
        heads (extension.strategy who) site.1 ≠ heads (assessment.strategy who) site.1 := by
  by_contra agrees
  push Not at agrees
  have timely := agrees .sender (siteAt (reached_early false G.mass_low_pos.ne') rfl)
    fun _ => State.noConfusion
  have safe := agrees .listener (siteAt (reached_opened false G.mass_low_pos.ne') rfl)
    fun _ => State.noConfusion
  have punished := agrees .listener
    (siteAt (reached_silent false G.mass_low_pos.ne').review rfl) fun _ => State.noConfusion
  rw [strategy, heads_intended true rfl rfl] at timely safe punished
  have excused := equilibrium.review_excused tempting dropped timely safe
  change heads (extension.strategy .listener) (.reviewed .low false) = 1 at punished
  exact zero_ne_one (excused.symm.trans punished)

/-- If `loath` is possible, no equilibrium of the larger game has the punishing
assessment's law of results. -/
theorem punishing_result_not_attained (loath : G.mass .loath ≠ 0) (tempting : 1 < 3 * G.q)
    (dropped : G.q < 1) {other : (G.model true).BehavioralAssessment}
    (equilibrium : IsEquilibrium other) : result other ≠ result assessment := by
  intro same
  have safely := congrArg (fun law => (law (.settled .low true false)).toReal) same
  have quietly := congrArg (fun law => (law (.quiet .loath false)).toReal) same
  simp only [result_safe _ (show Kind.low ≠ .loath by decide), result_quiet, strategy, heads_late,
    heads_intended true (late := false) (who := .sender) (info := .early _) rfl rfl,
    heads_intended true (late := false) (who := .listener) (info := .opened _ _) rfl rfl,
    heads_intended true (late := false) (who := .insider) (info := .failed _ _) rfl rfl,
    moves, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, decide_true, decide_false,
    Bool.false_eq_true, Bool.not_true, Bool.false_or, ite_true, ite_false] at safely quietly
  have q0 := G.q_nonneg
  -- `low` opens at once and is answered safely.
  have a0 := heads_nonneg (other.strategy .sender) (.early .low)
  have a1 := heads_le_one (other.strategy .sender) (.early .low)
  have b0 := heads_nonneg (other.strategy .sender) (.late .low)
  have b1 := heads_le_one (other.strategy .sender) (.late .low)
  have g0 := heads_nonneg (other.strategy .listener) (.opened .low true)
  have h0 := heads_nonneg (other.strategy .listener) (.opened .low false)
  have h1 := heads_le_one (other.strategy .listener) (.opened .low false)
  have certain := mul_left_cancel₀ G.mass_low_pos.ne' safely
  have rescue : heads (other.strategy .sender) (.late .low) *
      (G.q * (1 - heads (other.strategy .listener) (.opened .low false))) ≤ G.q := by
    refine (mul_le_of_le_one_left (mul_nonneg q0 (by linarith)) b1).trans ?_
    exact mul_le_of_le_one_right q0 (by linarith)
  have waits := mul_le_mul_of_nonneg_left rescue (sub_nonneg.mpr a1)
  have guess := mul_nonneg a0 g0
  have timely : heads (other.strategy .sender) (.early .low) = 1 := by
    refine le_antisymm a1 (not_lt.mp fun less => ?_)
    have := mul_pos (sub_pos.mpr less) (sub_pos.mpr dropped)
    linarith
  have safe : heads (other.strategy .listener) (.opened .low true) = 0 := by
    rw [timely] at certain
    linarith
  have excused := equilibrium.review_excused tempting dropped timely safe
  -- The insider keeps quiet about `loath`, although a review would be excused.
  have k0 := heads_nonneg (other.strategy .insider) (.failed .loath false)
  have k1 := heads_le_one (other.strategy .insider) (.failed .loath false)
  have silent := mul_left_cancel₀ loath quietly
  have fails : (1 - heads (other.strategy .sender) (.early .loath)) *
      (1 - heads (other.strategy .sender) (.late .loath) * G.q) ≤ 1 := by
    have := heads_nonneg (other.strategy .sender) (.early .loath)
    have := heads_le_one (other.strategy .sender) (.late .loath)
    have := mul_nonneg (heads_nonneg (other.strategy .sender) (.late .loath)) q0
    have : heads (other.strategy .sender) (.late .loath) * G.q ≤ 1 :=
      (mul_le_of_le_one_left q0 (by assumption)).trans dropped.le
    exact (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
  have quiet : heads (other.strategy .insider) (.failed .loath false) = 0 := by
    have := mul_le_of_le_one_left (sub_nonneg.mpr k1) fails
    linarith
  have bound := equilibrium.le (siteAt (reached_silent true loath) rfl)
    (play G true (fun _ => PMF.pure true) .insider)
  have constant (profile : Profiles G true) :
      expect (posterior other (siteAt (who := .insider) (reached_silent true loath) rfl))
          (value profile (pay .insider)) = value profile (pay .insider) (.failed .loath false) := by
    refine (expect_congr_on_support fun state supported => ?_).trans (expect_constant _ _)
    obtain ⟨_, _, seen⟩ := posterior_support other _ supported
    change view .insider state = .failed .loath false at seen
    cases state with
    | failed kind sent =>
        cases kind <;> simp only [view, Kind.committed, State.failed.injEq, reduceCtorEq,
          false_and] at seen
        rw [value_failed, value_failed]
    | _ => simp [view] at seen
  rw [constant, constant, value_failed, value_failed, Profile.update_same,
    Profile.update_of_ne _ _ (by decide), heads_pure _ rfl rfl, excused] at bound
  change 1 * _ + _ ≤ heads (other.strategy .insider) (.failed .loath false) * _ +
    (1 - heads (other.strategy .insider) (.failed .loath false)) * _ at bound
  rw [quiet] at bound
  norm_num at bound

/-- If every type wants to open, some equilibrium of the larger game has the
punishing assessment's law of results. -/
theorem exists_same_result (clean : G.mass .loath = 0) (included : 0 < G.q) (dropped : G.q < 1) :
    ∃ other : (G.model true).BehavioralAssessment,
      IsEquilibrium other ∧ result other = result assessment := by
  obtain ⟨other, equilibrium, excuses⟩ := exists_excusing included dropped
  refine ⟨other, equilibrium, PMF.ext fun state => ?_⟩
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  have start {menu : Bool} (punishes : Bool) (payoff : State → ℝ) :
      value (intended G menu punishes) payoff .start =
        G.mass .low * payoff (.settled .low true false) +
          G.mass .high * payoff (.settled .high true false) := by
    have low := value_intended (G := G) (late := menu) punishes payoff
      (show Kind.low ≠ .loath by decide)
    have high := value_intended (G := G) (late := menu) punishes payoff
      (show Kind.high ≠ .loath by decide)
    rw [← low, ← high]
    simp [value, flow, clean]
  rw [result_apply, result_apply, strategy, excuses, start, start]

end Loss

/-! ## The two losses occur -/

/-- A sequential equilibrium of the smaller game whose law of results no
sequential equilibrium of the larger game attains. -/
theorem exists_result_lost : ∃ (G : LateDrop) (assessment : (G.model false).BehavioralAssessment),
    IsEquilibrium assessment ∧ ∀ other : (G.model true).BehavioralAssessment,
      IsEquilibrium other → result other ≠ result assessment := by
  let G : LateDrop := ⟨uniformLaw Kind, rfl,
    (PMF.mem_support_iff _ _).mp (mem_support_uniformLaw _), uniformLaw Bool⟩
  have half : G.q = 1 / 2 := by simp [G, q, uniformLaw_apply]
  obtain ⟨assessment, equilibrium, strategy⟩ := exists_punishing G
  refine ⟨G, assessment, equilibrium, fun other => punishing_result_not_attained strategy ?_
    (by rw [half]; norm_num) (by rw [half]; norm_num)⟩
  exact (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp (mem_support_uniformLaw _))
    (PMF.apply_ne_top _ _)).ne'

/-- A sequential equilibrium of the smaller game in which no opening fails. No
sequential equilibrium of the larger game keeps its decisions at the information
sets of the smaller game, but one has its law of results. -/
theorem exists_decisions_lost :
    ∃ (G : LateDrop) (assessment : (G.model false).BehavioralAssessment),
      IsEquilibrium assessment ∧ G.mass .loath = 0 ∧
      (∀ other : (G.model true).BehavioralAssessment, IsEquilibrium other →
        ∃ (who : Role) (site : (G.model false).InformationSite who),
          (∀ kind, site.1 ≠ .late kind) ∧
            heads (other.strategy who) site.1 ≠ heads (assessment.strategy who) site.1) ∧
      ∃ other : (G.model true).BehavioralAssessment,
        IsEquilibrium other ∧ result other = result assessment := by
  let opener (high : Bool) : Kind := if high then .high else .low
  have injective : Function.Injective opener := by decide
  let G : LateDrop := ⟨(uniformLaw Bool).map opener,
    (pmf_map_apply_of_injective (uniformLaw Bool) injective false).trans
      (pmf_map_apply_of_injective (uniformLaw Bool) injective true).symm,
    (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr
      ⟨false, mem_support_uniformLaw _, rfl⟩), uniformLaw Bool⟩
  have half : G.q = 1 / 2 := by simp [G, q, uniformLaw_apply]
  have clean : G.mass .loath = 0 := by
    rw [mass, (PMF.apply_eq_zero_iff _ _).mpr, ENNReal.toReal_zero]
    intro supported
    obtain ⟨high, _, impossible⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
    cases high <;> exact Kind.noConfusion impossible
  obtain ⟨assessment, equilibrium, strategy⟩ := exists_punishing G
  exact ⟨G, assessment, equilibrium, clean,
    fun other => punishing_not_extended strategy (by rw [half]; norm_num) (by rw [half]; norm_num),
    exists_same_result strategy clean (by rw [half]; norm_num) (by rw [half]; norm_num)⟩

end LateDrop

end Vegas
