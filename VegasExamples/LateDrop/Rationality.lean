module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.LateDrop.Beliefs

@[expose] public section

/-! # Rationality of the prescribed play

Types open unless `loath`. The listener answers successes safely and punishes
every review. So the insider asks for a review only if the type is not `loath`.
This play is sequentially rational in either game whenever
the listener's beliefs support its replies.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace LateDrop

variable {G : LateDrop} {late : Bool}

/-- The moves of the constructed equilibrium. Types open unless `loath`. The
listener answers successes safely and punishes every review. The insider keeps
quiet about a failure of `loath`. -/
def moves : State → Bool
  | .early kind | .late kind | .failed kind _ => kind ≠ .loath
  | .reviewed _ _ => true
  | _ => false

/-- The profile playing `moves`. -/
abbrev prescribed (G : LateDrop) (late : Bool) : Profiles G late :=
  play G late fun state => PMF.pure (moves state)

theorem heads_prescribed {who : Role} {info : State}
    (acts : info.actor = some who) (offered : info.offers late true = true) :
    heads (prescribed G late who) info = if moves info then 1 else 0 :=
  heads_pure _ acts offered

theorem q_le_one (G : LateDrop) : G.q ≤ 1 := by
  have := G.inclusion_false
  have := ENNReal.toReal_nonneg (a := G.inclusion false)
  linarith

/-- The value at the second turn for `loath`. -/
theorem value_late_loath (profile : Profiles G late) :
    value profile (pay .sender) (.late .loath) =
      -(heads (profile .sender) (.late .loath) * G.q) := by
  simp only [value, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    flow, pay]
  ring

/-- The value at the first turn for `loath`. -/
theorem value_early_loath (profile : Profiles G late) :
    value profile (pay .sender) (.early .loath) =
      -heads (profile .sender) (.early .loath) -
        (1 - heads (profile .sender) (.early .loath)) *
          (heads (profile .sender) (.late .loath) * G.q) := by
  simp only [value, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    flow, pay]
  ring

/-- At the second turn no policy sends more often than the prescribed one, for a
type that wants to open. -/
private theorem heads_late_le {kind : Kind} (opens : kind ≠ .loath)
    (alternative : (G.model late).BehavioralPolicy .sender) :
    heads alternative (.late kind) ≤ heads (prescribed G late .sender) (.late kind) := by
  cases late
  · rw [heads_late, heads_late]
  · rw [heads_prescribed rfl rfl]
    simpa [moves, opens] using heads_le_one alternative _

private theorem heads_late_loath :
    heads (prescribed G late .sender) (.late .loath) = 0 := by
  cases late
  · exact heads_late _ _
  · rw [heads_prescribed rfl rfl]
    rfl

theorem sender_value_le (alternative : (G.model late).BehavioralPolicy .sender)
    {state : State} (acts : state.actor = some .sender) :
    value (Profile.update (sig := (G.model late).behavioralSignature)
        (prescribed G late) .sender alternative) (pay .sender) state ≤
      value (prescribed G late) (pay .sender) state := by
  have q0 := G.q_nonneg
  have q1 := G.q_le_one
  have answer (timely : Bool) :
      heads (prescribed G late .listener) (.opened .low timely) = 0 :=
    heads_prescribed rfl rfl
  cases state with
  | late kind =>
      by_cases opens : kind = .loath
      · subst opens
        rw [value_late_loath, value_late_loath, Profile.update_same, heads_late_loath]
        nlinarith [heads_nonneg alternative (.late .loath)]
      · rw [value_late _ opens, value_late _ opens, Profile.update_same,
          Profile.update_of_ne _ _ (by decide), answer]
        exact mul_le_mul_of_nonneg_right (heads_late_le opens alternative) (by linarith)
  | early kind =>
      have a0 := heads_nonneg alternative (.early kind)
      have a1 := heads_le_one alternative (.early kind)
      have b0 := heads_nonneg alternative (.late kind)
      have b1 := heads_le_one alternative (.late kind)
      by_cases opens : kind = .loath
      · subst opens
        rw [value_early_loath, value_early_loath, Profile.update_same, heads_late_loath,
          heads_prescribed rfl rfl]
        have := mul_nonneg (sub_nonneg.mpr a1) (mul_nonneg b0 q0)
        simp only [moves, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        linarith
      · rw [value_early _ opens, value_early _ opens, Profile.update_same,
          Profile.update_of_ne _ _ (by decide), answer, answer, heads_prescribed rfl rfl]
        have small : heads alternative (.late kind) * G.q ≤ 1 :=
          (mul_le_of_le_one_left q0 b1).trans q1
        have := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr a1)
        simp only [moves, ne_eq, opens, not_false_eq_true, decide_true, ite_true]
        linarith
  | _ => simp [State.actor] at acts

theorem insider_value_le
    (alternative : (G.model late).BehavioralPolicy .insider)
    {state : State} (acts : state.actor = some .insider) :
    value (Profile.update (sig := (G.model late).behavioralSignature)
        (prescribed G late) .insider alternative) (pay .insider) state ≤
      value (prescribed G late) (pay .insider) state := by
  cases state with
  | failed kind sent =>
      have low := heads_nonneg alternative (.failed kind.committed false)
      have high := heads_le_one alternative (.failed kind.committed false)
      rw [value_failed, value_failed, Profile.update_same, Profile.update_of_ne _ _ (by decide),
        heads_prescribed rfl rfl, heads_prescribed rfl rfl]
      generalize heads alternative (.failed kind.committed false) = chance at low high
      cases kind <;>
        simp only [moves, Kind.committed, ne_eq, reduceCtorEq, not_false_eq_true, decide_true,
          decide_false, not_true_eq_false, Bool.false_eq_true, ite_true, ite_false] <;>
        linarith
  | _ => simp [State.actor] at acts

/-- Against the visible type `loath` the safe answer is best. -/
theorem listener_value_le_loath
    (alternative : (G.model late).BehavioralPolicy .listener) (timely : Bool) :
    value (Profile.update (sig := (G.model late).behavioralSignature)
        (prescribed G late) .listener alternative) (pay .listener)
          (.opened .loath timely) ≤
      value (prescribed G late) (pay .listener) (.opened .loath timely) := by
  have low := heads_nonneg alternative (.opened Kind.loath.committed timely)
  rw [value_opened, value_opened, Profile.update_same, heads_prescribed rfl rfl]
  simp only [moves, reduceCtorEq, Bool.false_eq_true, ite_false]
  linarith

/-- Local conditions for the prescribed play to be sequentially rational. After a
success the listener gives `high` at most `2/3`. In a review its belief supports
its reply. -/
theorem rational_of_beliefs {assessment : (G.model late).BehavioralAssessment}
    (strategy : assessment.strategy = prescribed G late)
    (success : ∀ (site : (G.model late).InformationSite .listener) (timely : Bool),
      site.1 = .opened .low timely → weight assessment site (.opened .high timely) ≤ 2 / 3)
    (review : ∀ site : (G.model late).InformationSite .listener, site.1 = .reviewed .low false →
      3 / 4 ≤ weight assessment site (.reviewed .high true) +
        weight assessment site (.reviewed .high false)) :
    assessment.IsSequentiallyRational (terminates G late) fun who history =>
      pay who history.state := by
  intro who site
  refine (rational_iff assessment site).mpr fun alternative => ?_
  rw [strategy]
  obtain ⟨history, _⟩ := id site.2
  have acts : site.1.actor = some who := by
    rw [← view_of_member history]
    exact (actor_view _ _).mpr (site.active (G.model late) history)
  have pointwise (bound : ∀ state, view who state = site.1 →
      value (Profile.update (sig := (G.model late).behavioralSignature)
          (prescribed G late) who alternative) (pay who) state ≤
        value (prescribed G late) (pay who) state) :
      expect (posterior assessment site) (value (Profile.update
          (sig := (G.model late).behavioralSignature) (prescribed G late) who alternative)
            (pay who)) ≤
        expect (posterior assessment site) (value (prescribed G late) (pay who)) :=
    expect_mono (fun state supported => by
      obtain ⟨_, _, same⟩ := posterior_support assessment site supported
      exact bound state same) (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
  have acting {state : State} (same : view who state = site.1) : state.actor = some who :=
    (actor_view _ _).mp (same ▸ acts)
  cases who with
  | sender => exact pointwise fun state same => sender_value_le alternative (acting same)
  | insider => exact pointwise fun state same => insider_value_le alternative (acting same)
  | listener =>
      have low := heads_nonneg alternative site.1
      have high := heads_le_one alternative site.1
      have seen := view_of_member history
      have moving := acting seen
      generalize history.1.state = state at seen moving
      cases state with
      | opened kind timely =>
          by_cases opens : kind = .loath
          · subst opens
            refine pointwise fun state same => ?_
            rw [← seen] at same
            cases state with
            | opened kind flag =>
                cases kind <;> simp only [view, Kind.committed, State.opened.injEq, reduceCtorEq,
                  false_and, true_and] at same
                exact listener_value_le_loath alternative flag
            | _ => simp [view] at same
          · have here : site.1 = .opened .low timely := by
              rw [← seen, view, committed_of_opens opens]
            have bound := success site timely here
            rw [expect_value_opened _ _ here, expect_value_opened _ _ here, Profile.update_same,
              here, heads_prescribed rfl rfl]
            rw [here] at low
            simp only [moves, Bool.false_eq_true, ite_false]
            nlinarith
      | reviewed kind sent =>
          have here : site.1 = .reviewed .low false := seen.symm
          have bound := review site here
          rw [expect_value_reviewed _ _ here, expect_value_reviewed _ _ here, Profile.update_same,
            here, heads_prescribed rfl rfl]
          rw [here] at low high
          simp only [moves, ite_true]
          nlinarith
      | _ => simp [State.actor] at moving

end LateDrop

end Vegas
