module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateDrop.Game

@[expose] public section

/-! # A dropped opening and a late one are judged alike

Whether a late opening is included does not depend on who sent it. So under
fully mixed play the listener's odds between `low` and `high` after a dropped
opening equal its odds after a late success, whatever the two types' chances of
waiting, and the equality passes to every consistent assessment
(`dropped_odds`).

In an equilibrium of the larger game a type that wants to open sends at the
second turn, so a silent failure points to neither type
(`silent_failure_weight`). If the types also open at the first turn, and the
listener answers a timely success safely, then waiting must not pay. The
listener therefore does not always guess after a late success, so it gives
`high` at most `2/3` there. The equality of odds gives the same bound after a
failure, and the listener excuses (`review_excused`).
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace LateDrop

variable {G : LateDrop} {late : Bool}

/-! ## Finite expectations at an information set -/

theorem expect_of_support_subset (law : PMF State) (states : Finset State)
    (inside : ∀ state ∈ law.support, state ∈ states) (f : State → ℝ) :
    expect law f = ∑ state ∈ states, (law state).toReal * f state := by
  rw [expect_eq_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun state _ outside => ?_).symm
  rw [(PMF.apply_eq_zero_iff _ _).mpr fun supported => outside (inside state supported),
    ENNReal.toReal_zero, zero_mul]

/-- The sender knows the state. -/
theorem expect_sender (assessment : (G.model late).BehavioralAssessment)
    (site : (G.model late).InformationSite .sender) (f : State → ℝ) :
    expect (posterior assessment site) f = f site.1 := by
  rw [← expect_constant (posterior assessment site) (f site.1)]
  refine expect_congr_on_support fun state supported => ?_
  obtain ⟨_, _, seen⟩ := posterior_support assessment site supported
  rw [← seen]
  rfl

/-- After a success of a type that wants to open, only `low` and `high` are possible. -/
theorem expect_opened (assessment : (G.model late).BehavioralAssessment)
    (site : (G.model late).InformationSite .listener) {timely : Bool}
    (seen : site.1 = .opened .low timely) (f : State → ℝ) :
    expect (posterior assessment site) f =
      weight assessment site (.opened .low timely) * f (.opened .low timely) +
        weight assessment site (.opened .high timely) * f (.opened .high timely) := by
  rw [expect_of_support_subset _ {.opened .low timely, .opened .high timely}
    (fun state supported => ?_), Finset.sum_insert (by simp), Finset.sum_singleton]
  · rfl
  · obtain ⟨_, _, same⟩ := posterior_support assessment site supported
    rw [seen] at same
    cases state with
    | opened kind flag => cases kind <;> simp_all [view, Kind.committed]
    | _ => simp [view] at same

/-- In a review every type is possible, with its opening sent or not. -/
theorem expect_reviewed (assessment : (G.model late).BehavioralAssessment)
    (site : (G.model late).InformationSite .listener)
    (seen : site.1 = .reviewed .low false) (f : State → ℝ) :
    expect (posterior assessment site) f =
      ∑ kind, ∑ sent, weight assessment site (.reviewed kind sent) * f (.reviewed kind sent) := by
  have injective : Function.Injective fun pair : Kind × Bool => State.reviewed pair.1 pair.2 := by
    rintro ⟨_, _⟩ ⟨_, _⟩ same
    simpa using same
  rw [expect_of_support_subset _ (Finset.univ.map ⟨_, injective⟩) (fun state supported => ?_),
    Finset.sum_map, Fintype.sum_prod_type]
  · rfl
  · obtain ⟨_, _, same⟩ := posterior_support assessment site supported
    rw [seen] at same
    cases state with
    | reviewed kind sent => exact Finset.mem_map.mpr ⟨(kind, sent), Finset.mem_univ _, rfl⟩
    | _ => simp [view] at same

theorem sum_kind (f : Kind → ℝ) : ∑ kind, f kind = f .low + f .high + f .loath := by
  have univ : (Finset.univ : Finset Kind) = {.low, .high, .loath} := rfl
  rw [univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

theorem committed_of_opens {kind : Kind} (opens : kind ≠ .loath) : kind.committed = .low := by
  cases kind
  · rfl
  · rfl
  · exact (opens rfl).elim

theorem pay_sender_settled {kind : Kind} (opens : kind ≠ .loath) (timely guess : Bool) :
    pay .sender (.settled kind timely guess) = if guess then 3 else 1 := by
  cases kind
  · rfl
  · rfl
  · exact (opens rfl).elim

theorem pay_sender_quiet (kind : Kind) (sent : Bool) : pay .sender (.quiet kind sent) = 0 := rfl

theorem pay_sender_judged (kind : Kind) (sent punish : Bool) :
    pay .sender (.judged kind sent punish) = 0 := rfl

/-! ## Mixed play and limits -/

theorem mass_low_eq (G : LateDrop) : G.mass .low = G.mass .high :=
  congrArg ENNReal.toReal G.balanced

theorem mass_low_pos (G : LateDrop) : 0 < G.mass .low :=
  ENNReal.toReal_pos G.opens (PMF.apply_ne_top _ _)

theorem mass_high_pos (G : LateDrop) : 0 < G.mass .high := G.mass_low_eq ▸ G.mass_low_pos

theorem mass_pos (G : LateDrop) {kind : Kind} (opens : kind ≠ .loath) : 0 < G.mass kind := by
  cases kind
  · exact G.mass_low_pos
  · exact G.mass_high_pos
  · exact (opens rfl).elim

theorem q_nonneg (G : LateDrop) : 0 ≤ G.q := ENNReal.toReal_nonneg

/-- Under full mixing every offered move has positive probability. -/
theorem heads_mixed {assessment : (G.model late).BehavioralAssessment}
    (mixed : assessment.IsFullyMixed) {who : Role} (site : (G.model late).InformationSite who)
    (acts : site.1.actor = some who) (offered : site.1.offers late true = true) :
    0 < heads (assessment.strategy who) site.1 ∧ heads (assessment.strategy who) site.1 < 1 := by
  let law := (assessment.strategy who site.1).map fun choice => choice.1.getD false
  have possible (move : Bool) (legal : site.1.offers late move = true) : 0 < (law move).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr
      ⟨⟨some move, acts, legal⟩, mixed who site _, rfl⟩)) (PMF.apply_ne_top _ _)
  have total := expect_bool law fun _ => 1
  have parts := expect_eq_sum law fun _ => (1 : ℝ)
  rw [expect_constant, Fintype.sum_bool, mul_one, mul_one] at parts
  have no := possible false (State.offers_false _ _)
  exact ⟨possible true offered, by
    change (law true).toReal < 1
    linarith⟩

theorem heads_tendsto {sequence : ℕ → (G.model late).BehavioralAssessment}
    {assessment : (G.model late).BehavioralAssessment}
    (converges : InformationModel.BehavioralAssessmentConvergesPointwise sequence assessment)
    {who : Role} (site : (G.model late).InformationSite who) :
    Tendsto (fun n => heads ((sequence n).strategy who) site.1) atTop
      (nhds (heads (assessment.strategy who) site.1)) :=
  ((converges.strategy who site).map _).toReal true

theorem weight_tendsto {sequence : ℕ → (G.model late).BehavioralAssessment}
    {assessment : (G.model late).BehavioralAssessment}
    (converges : InformationModel.BehavioralAssessmentConvergesPointwise sequence assessment)
    {who : Role} (site : (G.model late).InformationSite who) (state : State) :
    Tendsto (fun n => weight (sequence n) site state) atTop
      (nhds (weight assessment site state)) :=
  ((converges.belief who site).map _).toReal state

/-- Bayes' rule for two reached states with one view. -/
theorem weight_cross {assessment : (G.model late).BehavioralAssessment}
    (mixed : assessment.IsFullyMixed)
    (bayes : InformationModel.BehavioralAssessment.IsBayesConsistent _ assessment
      (antichain G late))
    {who : Role} (site : (G.model late).InformationSite who) {first second : State}
    (firstReached : Reached G late first) (secondReached : Reached G late second)
    (firstSeen : view who first = site.1) (secondSeen : view who second = site.1) :
    weight assessment site first * path assessment.strategy second =
      weight assessment site second * path assessment.strategy first := by
  obtain ⟨x, rfl⟩ := exists_member site firstReached firstSeen
  obtain ⟨y, rfl⟩ := exists_member site secondReached secondSeen
  exact bayes_cross assessment mixed bayes site x y

/-! ## Reached states -/

theorem reached_start (G : LateDrop) (late : Bool) : Reached G late .start :=
  ⟨(G.arena late).initHistory, rfl⟩

theorem reached_early (late : Bool) {kind : Kind} (possible : G.mass kind ≠ 0) :
    Reached G late (.early kind) :=
  (reached_start G late).step false rfl rfl (by
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨kind, (PMF.mem_support_iff _ _).mpr ?_, rfl⟩
    exact fun zero => possible (by simp [mass, zero]))

theorem reached_opened (late : Bool) {kind : Kind} (possible : G.mass kind ≠ 0) :
    Reached G late (.opened kind true) :=
  (reached_early late possible).step true rfl rfl (by simp [State.actor, advance])

theorem reached_late (late : Bool) {kind : Kind} (possible : G.mass kind ≠ 0) :
    Reached G late (.late kind) :=
  (reached_early late possible).step false rfl rfl (by simp [State.actor, advance])

theorem reached_silent (late : Bool) {kind : Kind} (possible : G.mass kind ≠ 0) :
    Reached G late (.failed kind false) :=
  (reached_late late possible).step false rfl (State.offers_false _ _)
    (by simp [State.actor, advance])

theorem reached_included {kind : Kind} (possible : G.mass kind ≠ 0) (included : G.q ≠ 0) :
    Reached G true (.opened kind false) :=
  (reached_late true possible).step true rfl rfl (by
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨true, (PMF.mem_support_iff _ _).mpr ?_, by simp⟩
    exact fun zero => included (by simp [q, zero]))

theorem inclusion_false (G : LateDrop) : (G.inclusion false).toReal = 1 - G.q := by
  have total := expect_eq_sum G.inclusion fun _ => (1 : ℝ)
  rw [expect_constant, Fintype.sum_bool, mul_one, mul_one] at total
  change 1 = G.q + _ at total
  linarith

theorem reached_dropped {kind : Kind} (possible : G.mass kind ≠ 0) (dropped : G.q ≠ 1) :
    Reached G true (.failed kind true) :=
  (reached_late true possible).step true rfl rfl (by
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨false, (PMF.mem_support_iff _ _).mpr ?_, by simp⟩
    intro zero
    have := G.inclusion_false
    rw [zero, ENNReal.toReal_zero] at this
    exact dropped (by linarith))

theorem Reached.review {kind : Kind} {sent : Bool} (reached : Reached G late (.failed kind sent)) :
    Reached G late (.reviewed kind sent) :=
  reached.step true rfl rfl (by simp [State.actor, advance])

/-! ## The larger game: odds after a failure and after a late success -/

/-- The sender's chance of waiting and then sending, in the larger game. -/
private theorem sending_pos {assessment : (G.model true).BehavioralAssessment}
    (mixed : assessment.IsFullyMixed) {kind : Kind} (opens : kind ≠ .loath) :
    0 < G.mass kind * (1 - heads (assessment.strategy .sender) (.early kind)) ∧
      0 < heads (assessment.strategy .sender) (.late kind) := by
  have positive := G.mass_pos opens
  have early := heads_mixed mixed (siteAt (reached_early true positive.ne') rfl) rfl rfl
  have second := heads_mixed mixed (siteAt (reached_late true positive.ne') rfl) rfl rfl
  exact ⟨mul_pos positive (sub_pos.mpr early.2), second.1⟩

private theorem review_pos {assessment : (G.model true).BehavioralAssessment}
    (mixed : assessment.IsFullyMixed) :
    0 < heads (assessment.strategy .insider) (.failed .low false) :=
  (heads_mixed mixed (siteAt (reached_silent true G.mass_low_pos.ne') rfl) rfl rfl).1

/-- **Equal odds.** Under every consistent assessment of the larger game the
listener's odds between `high` and `low` after a dropped opening equal its odds
after a late success. The two information sets may both have probability zero. -/
theorem dropped_odds {assessment : (G.model true).BehavioralAssessment}
    (consistent : assessment.IsSequentiallyConsistent (antichain G true))
    (included : 0 < G.q) (dropped : G.q < 1)
    (success review : (G.model true).InformationSite .listener)
    (successSeen : success.1 = .opened .low false) (reviewSeen : review.1 = .reviewed .low false) :
    weight assessment review (.reviewed .high true) *
        weight assessment success (.opened .low false) =
      weight assessment review (.reviewed .low true) *
        weight assessment success (.opened .high false) := by
  obtain ⟨sequence, approximate, converges⟩ := consistent
  have equal (n : ℕ) : weight (sequence n) review (.reviewed .high true) *
        weight (sequence n) success (.opened .low false) =
      weight (sequence n) review (.reviewed .low true) *
        weight (sequence n) success (.opened .high false) := by
    obtain ⟨mixed, bayes⟩ := approximate n
    have low : Kind.low ≠ .loath := by decide
    have high : Kind.high ≠ .loath := by decide
    have failures := weight_cross mixed bayes review
      (reached_dropped G.mass_high_pos.ne' dropped.ne).review
      (reached_dropped G.mass_low_pos.ne' dropped.ne).review reviewSeen.symm reviewSeen.symm
    have successes := weight_cross mixed bayes success
      (reached_included G.mass_low_pos.ne' included.ne')
      (reached_included G.mass_high_pos.ne' included.ne') successSeen.symm successSeen.symm
    simp only [path, pathOpened, pathFailed, Kind.committed, ite_true, Bool.false_eq_true,
      ite_false] at failures successes
    obtain ⟨lowWaits, lowSends⟩ := sending_pos mixed low
    obtain ⟨highWaits, highSends⟩ := sending_pos mixed high
    have asks := review_pos mixed
    have x := mul_pos lowWaits lowSends
    have y := mul_pos highWaits highSends
    have c := mul_pos (sub_pos.mpr dropped) asks
    refine mul_right_cancel₀ (mul_pos (mul_pos x y) (mul_pos c included)).ne' ?_
    linear_combination (weight (sequence n) success (.opened .low false) *
      (G.mass .high * (1 - heads ((sequence n).strategy .sender) (.early .high)) *
        heads ((sequence n).strategy .sender) (.late .high)) * G.q) * failures +
      (weight (sequence n) review (.reviewed .low true) *
        (G.mass .high * (1 - heads ((sequence n).strategy .sender) (.early .high)) *
          heads ((sequence n).strategy .sender) (.late .high)) *
        ((1 - G.q) * heads ((sequence n).strategy .insider) (.failed .low false))) * successes
  exact tendsto_nhds_unique
    ((weight_tendsto converges review _).mul (weight_tendsto converges success _))
    (by simpa only [equal] using
      (weight_tendsto converges review _).mul (weight_tendsto converges success _))

/-- If a type surely sends at the second turn, the listener gives a silent
failure of that type probability zero. -/
theorem silent_failure_weight {assessment : (G.model true).BehavioralAssessment}
    (consistent : assessment.IsSequentiallyConsistent (antichain G true)) (dropped : G.q < 1)
    {kind : Kind} (opens : kind ≠ .loath)
    (sends : heads (assessment.strategy .sender) (.late kind) = 1)
    (review : (G.model true).InformationSite .listener) (seen : review.1 = .reviewed .low false) :
    weight assessment review (.reviewed kind false) = 0 := by
  obtain ⟨sequence, approximate, converges⟩ := consistent
  have possible := (G.mass_pos opens).ne'
  have equal (n : ℕ) : weight (sequence n) review (.reviewed kind false) *
        (heads ((sequence n).strategy .sender) (.late kind) * (1 - G.q)) =
      weight (sequence n) review (.reviewed kind true) *
        (1 - heads ((sequence n).strategy .sender) (.late kind)) := by
    obtain ⟨mixed, bayes⟩ := approximate n
    have cross := weight_cross mixed bayes review (reached_silent true possible).review
      (reached_dropped possible dropped.ne).review seen.symm seen.symm
    simp only [path, pathFailed, committed_of_opens opens, ite_true, Bool.false_eq_true,
      ite_false] at cross
    refine mul_right_cancel₀ (mul_pos (sending_pos mixed opens).1 (review_pos mixed)).ne' ?_
    linear_combination cross
  have sending := heads_tendsto converges (siteAt (reached_late true possible) rfl)
  change Tendsto (fun n => heads ((sequence n).strategy .sender) (.late kind)) atTop
    (nhds (heads (assessment.strategy .sender) (.late kind))) at sending
  rw [sends] at sending
  have left := (weight_tendsto converges review (.reviewed kind false)).mul
    (sending.mul_const (1 - G.q))
  have right := (weight_tendsto converges review (.reviewed kind true)).mul
    (sending.const_sub 1)
  simp only [equal] at left
  have limit := tendsto_nhds_unique left right
  rw [sub_self, mul_zero, one_mul] at limit
  exact (mul_eq_zero.mp limit).resolve_right (sub_pos.mpr dropped).ne'

/-! ## Rationality -/

/-- A rational assessment does at least as well as any table of moves. -/
theorem IsEquilibrium.le {assessment : (G.model late).BehavioralAssessment}
    (equilibrium : IsEquilibrium assessment) {who : Role}
    (site : (G.model late).InformationSite who)
    (alternative : (G.model late).BehavioralPolicy who) :
    expect (posterior assessment site) (value (Profile.update
        (sig := (G.model late).behavioralSignature) assessment.strategy who alternative)
          (pay who)) ≤
      expect (posterior assessment site) (value assessment.strategy (pay who)) :=
  (rational_iff assessment site).mp (equilibrium.1 who site) alternative

theorem heads_pure {who : Role} (moves : State → Bool) {info : State}
    (acts : info.actor = some who) (offered : info.offers late true = true) :
    heads (play G late (fun state => PMF.pure (moves state)) who) info =
      if moves info then 1 else 0 := by
  rw [heads_play _ acts offered]
  cases moves info <;> simp

/-- The sender's value at the second turn, for a type that wants to open. -/
theorem value_late (profile : Profiles G late) {kind : Kind} (opens : kind ≠ .loath) :
    value profile (pay .sender) (.late kind) =
      heads (profile .sender) (.late kind) *
        (G.q * (1 + 2 * heads (profile .listener) (.opened .low false))) := by
  simp only [value, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    flow, committed_of_opens opens, pay_sender_settled opens, pay_sender_quiet, pay_sender_judged,
    ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The sender's value at the first turn, for a type that wants to open. -/
theorem value_early (profile : Profiles G late) {kind : Kind} (opens : kind ≠ .loath) :
    value profile (pay .sender) (.early kind) =
      heads (profile .sender) (.early kind) *
          (1 + 2 * heads (profile .listener) (.opened .low true)) +
        (1 - heads (profile .sender) (.early kind)) * (heads (profile .sender) (.late kind) *
          (G.q * (1 + 2 * heads (profile .listener) (.opened .low false)))) := by
  simp only [value, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    flow, committed_of_opens opens, pay_sender_settled opens, pay_sender_quiet, pay_sender_judged,
    ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The listener's value after a success. -/
theorem value_opened (profile : Profiles G late) (kind : Kind) (timely : Bool) :
    value profile (pay .listener) (.opened kind timely) =
      heads (profile .listener) (.opened kind.committed timely) *
          (if kind = .high then 1 else 0) +
        (1 - heads (profile .listener) (.opened kind.committed timely)) * (2 / 3) := by
  simp only [value, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    flow, pay, ite_true, Bool.false_eq_true, ite_false]

/-- The listener's value in a review. -/
theorem value_reviewed (profile : Profiles G late) (kind : Kind) (sent : Bool) :
    value profile (pay .listener) (.reviewed kind sent) =
      heads (profile .listener) (.reviewed .low false) * (if kind = .high then 1 else 0) +
        (1 - heads (profile .listener) (.reviewed .low false)) * (3 / 4) := by
  simp only [value, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    flow, pay, ite_true, Bool.false_eq_true, ite_false]

/-- The insider's value after a failure. -/
theorem value_failed (profile : Profiles G late) (kind : Kind) (sent : Bool) :
    value profile (pay .insider) (.failed kind sent) =
      heads (profile .insider) (.failed kind.committed false) *
          (if kind = .loath then 2 * (1 - heads (profile .listener) (.reviewed .low false))
            else 1) +
        (1 - heads (profile .insider) (.failed kind.committed false)) *
          (if kind = .loath then 1 else 0) := by
  simp only [value, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    flow, pay, ite_true, Bool.false_eq_true, ite_false]
  split_ifs <;> ring

/-- Expected value after a success, in terms of the weight on `high`. -/
theorem expect_value_opened (assessment : (G.model late).BehavioralAssessment)
    (site : (G.model late).InformationSite .listener) {timely : Bool}
    (seen : site.1 = .opened .low timely) (profile : Profiles G late) :
    expect (posterior assessment site) (value profile (pay .listener)) =
      heads (profile .listener) site.1 * weight assessment site (.opened .high timely) +
        (1 - heads (profile .listener) site.1) * (2 / 3) := by
  have total := expect_opened assessment site seen fun _ => 1
  rw [expect_constant] at total
  rw [expect_opened assessment site seen, value_opened, value_opened, seen]
  simp only [Kind.committed, reduceCtorEq, ite_false, ite_true]
  linear_combination (-(1 - heads (profile .listener) (.opened .low timely)) * (2 / 3)) * total

/-- Expected value in a review, in terms of the weight on `high`. -/
theorem expect_value_reviewed (assessment : (G.model late).BehavioralAssessment)
    (site : (G.model late).InformationSite .listener) (seen : site.1 = .reviewed .low false)
    (profile : Profiles G late) :
    expect (posterior assessment site) (value profile (pay .listener)) =
      heads (profile .listener) site.1 * (weight assessment site (.reviewed .high true) +
          weight assessment site (.reviewed .high false)) +
        (1 - heads (profile .listener) site.1) * (3 / 4) := by
  have total := expect_reviewed assessment site seen fun _ => 1
  rw [expect_constant, sum_kind] at total
  rw [expect_reviewed assessment site seen, sum_kind, seen]
  simp only [Fintype.sum_bool, value_reviewed, reduceCtorEq, ite_false, ite_true] at total ⊢
  linear_combination
    (-(1 - heads (profile .listener) (.reviewed .low false)) * (3 / 4)) * total

variable {assessment : (G.model true).BehavioralAssessment}

/-- A type that wants to open and has waited sends at the second turn. -/
theorem IsEquilibrium.sends (equilibrium : IsEquilibrium assessment) (included : 0 < G.q)
    {kind : Kind} (opens : kind ≠ .loath) :
    heads (assessment.strategy .sender) (.late kind) = 1 := by
  have bound := equilibrium.le (siteAt (reached_late true (G.mass_pos opens).ne') rfl)
    (play G true (fun _ => PMF.pure true) .sender)
  rw [expect_sender, expect_sender] at bound
  change value _ _ (.late kind) ≤ value _ _ (.late kind) at bound
  rw [value_late _ opens, value_late _ opens, Profile.update_same,
    Profile.update_of_ne _ _ (by decide), heads_pure _ rfl rfl, ite_eq_left rfl, one_mul] at bound
  have guess := heads_nonneg (assessment.strategy .listener) (.opened .low false)
  refine le_antisymm (heads_le_one _ _) ?_
  exact le_of_mul_le_mul_right (by linarith) (mul_pos included
    (by linarith : 0 < 1 + 2 * heads (assessment.strategy .listener) (.opened .low false)))

/-- If a type that wants to open does so at the first turn, and is answered
safely, then the listener does not always guess after a late success. -/
theorem IsEquilibrium.guess_lt_one (equilibrium : IsEquilibrium assessment) (tempting : 1 < 3 * G.q)
    {kind : Kind} (opens : kind ≠ .loath)
    (timely : heads (assessment.strategy .sender) (.early kind) = 1)
    (safe : heads (assessment.strategy .listener) (.opened .low true) = 0) :
    heads (assessment.strategy .listener) (.opened .low false) < 1 := by
  have bound := equilibrium.le (siteAt (reached_early true (G.mass_pos opens).ne') rfl)
    (play G true (fun state => PMF.pure (state = .late kind)) .sender)
  rw [expect_sender, expect_sender] at bound
  change value _ _ (.early kind) ≤ value _ _ (.early kind) at bound
  rw [value_early _ opens, value_early _ opens, Profile.update_same,
    Profile.update_of_ne _ _ (by decide), heads_pure _ rfl rfl, heads_pure _ rfl rfl, timely,
    safe] at bound
  simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, decide_true, ite_true]
    at bound
  by_contra always
  have one := le_antisymm (heads_le_one _ _) (not_lt.mp always)
  rw [one] at bound
  linarith

/-- **A failure is excused.** Take an equilibrium of the larger game in which
the types that want to open do so at the first turn, and the listener answers a
timely success safely. If waiting is tempting, `1 < 3 q`, then the listener
never punishes in a review. -/
theorem IsEquilibrium.review_excused (equilibrium : IsEquilibrium assessment)
    (tempting : 1 < 3 * G.q) (dropped : G.q < 1)
    (timely : heads (assessment.strategy .sender) (.early .low) = 1)
    (safe : heads (assessment.strategy .listener) (.opened .low true) = 0) :
    heads (assessment.strategy .listener) (.reviewed .low false) = 0 := by
  have included : 0 < G.q := by linarith
  let success : (G.model true).InformationSite .listener :=
    siteAt (reached_included G.mass_low_pos.ne' included.ne') rfl
  let review : (G.model true).InformationSite .listener :=
    siteAt (reached_silent true G.mass_low_pos.ne').review rfl
  have successSeen : success.1 = .opened .low false := rfl
  have reviewSeen : review.1 = .reviewed .low false := rfl
  have guess := equilibrium.guess_lt_one tempting (by decide) timely safe
  -- Some safe play after a late success bounds the weight on `high` there.
  have cautious := equilibrium.le success (play G true (fun _ => PMF.pure true) .listener)
  rw [expect_value_opened _ _ successSeen, expect_value_opened _ _ successSeen,
    Profile.update_same, heads_pure _ rfl rfl, ite_eq_left rfl, successSeen] at cautious
  have successHigh : weight assessment success (.opened .high false) ≤ 2 / 3 :=
    le_of_mul_le_mul_left (by linarith) (sub_pos.mpr guess)
  have successTotal := expect_opened assessment success successSeen fun _ => 1
  rw [expect_constant, mul_one, mul_one] at successTotal
  -- The equality of odds carries the bound to the review.
  have odds := dropped_odds equilibrium.2 included dropped success review successSeen reviewSeen
  have silent := silent_failure_weight equilibrium.2 dropped (kind := .high) (by decide)
    (equilibrium.sends included (by decide)) review reviewSeen
  have reviewTotal := expect_reviewed assessment review reviewSeen fun _ => 1
  rw [expect_constant, sum_kind] at reviewTotal
  simp only [Fintype.sum_bool, mul_one] at reviewTotal
  have nonneg := weight_nonneg assessment review
  have reviewHigh : weight assessment review (.reviewed .high true) ≤ 2 / 3 := by
    have := nonneg (.reviewed .high true)
    have := nonneg (.reviewed .low true)
    have := nonneg (.reviewed .low false)
    have := nonneg (.reviewed .loath true)
    have := nonneg (.reviewed .loath false)
    nlinarith
  have excuse := equilibrium.le review (play G true (fun _ => PMF.pure false) .listener)
  rw [expect_value_reviewed _ _ reviewSeen, expect_value_reviewed _ _ reviewSeen,
    Profile.update_same, heads_pure _ rfl rfl, ite_eq_right Bool.false_ne_true, silent,
    reviewSeen] at excuse
  have punish := heads_nonneg (assessment.strategy .listener) (.reviewed .low false)
  nlinarith

end LateDrop

end Vegas
