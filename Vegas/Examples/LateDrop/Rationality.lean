module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateDrop.Beliefs

@[expose] public section

/-! # Rationality of the intended play

Types open unless `loath`, the listener answers successes safely, and it either
punishes or excuses every review. The insider asks for a review unless this
would be punished. This play is sequentially rational in either game whenever
the listener's beliefs support its replies.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace LateDrop

variable {G : LateDrop} {late : Bool}

/-- The moves of the constructed equilibria. Types open unless `loath`. The
listener answers successes safely. After a failure of `loath` the insider asks
for a review exactly when reviews are excused. -/
def moves (punishes : Bool) : State → Bool
  | .early kind | .late kind => kind ≠ .loath
  | .failed kind _ => kind ≠ .loath || !punishes
  | .reviewed _ _ => punishes
  | _ => false

/-- The profile playing `moves`. -/
abbrev intended (G : LateDrop) (late punishes : Bool) : Profiles G late :=
  play G late fun state => PMF.pure (moves punishes state)

theorem heads_intended (punishes : Bool) {who : Role} {info : State}
    (acts : info.actor = some who) (offered : info.offers late true = true) :
    heads (intended G late punishes who) info = if moves punishes info then 1 else 0 :=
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

/-- At the second turn no policy sends more often than the intended one, for a
type that wants to open. -/
private theorem heads_late_le (punishes : Bool) {kind : Kind} (opens : kind ≠ .loath)
    (alternative : (G.model late).BehavioralPolicy .sender) :
    heads alternative (.late kind) ≤ heads (intended G late punishes .sender) (.late kind) := by
  cases late
  · rw [heads_late, heads_late]
  · rw [heads_intended punishes rfl rfl]
    simpa [moves, opens] using heads_le_one alternative _

private theorem heads_late_loath (punishes : Bool) :
    heads (intended G late punishes .sender) (.late .loath) = 0 := by
  cases late
  · exact heads_late _ _
  · rw [heads_intended punishes rfl rfl]
    rfl

theorem sender_value_le (punishes : Bool) (alternative : (G.model late).BehavioralPolicy .sender)
    {state : State} (acts : state.actor = some .sender) :
    value (Profile.update (sig := (G.model late).behavioralSignature)
        (intended G late punishes) .sender alternative) (pay .sender) state ≤
      value (intended G late punishes) (pay .sender) state := by
  have q0 := G.q_nonneg
  have q1 := G.q_le_one
  have answer (timely : Bool) :
      heads (intended G late punishes .listener) (.opened .low timely) = 0 :=
    heads_intended punishes rfl rfl
  cases state with
  | late kind =>
      by_cases opens : kind = .loath
      · subst opens
        rw [value_late_loath, value_late_loath, Profile.update_same, heads_late_loath]
        nlinarith [heads_nonneg alternative (.late .loath)]
      · rw [value_late _ opens, value_late _ opens, Profile.update_same,
          Profile.update_of_ne _ _ (by decide), answer]
        exact mul_le_mul_of_nonneg_right (heads_late_le punishes opens alternative) (by linarith)
  | early kind =>
      have a0 := heads_nonneg alternative (.early kind)
      have a1 := heads_le_one alternative (.early kind)
      have b0 := heads_nonneg alternative (.late kind)
      have b1 := heads_le_one alternative (.late kind)
      by_cases opens : kind = .loath
      · subst opens
        rw [value_early_loath, value_early_loath, Profile.update_same, heads_late_loath,
          heads_intended punishes rfl rfl]
        have := mul_nonneg (sub_nonneg.mpr a1) (mul_nonneg b0 q0)
        simp only [moves, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        linarith
      · rw [value_early _ opens, value_early _ opens, Profile.update_same,
          Profile.update_of_ne _ _ (by decide), answer, answer, heads_intended punishes rfl rfl]
        have small : heads alternative (.late kind) * G.q ≤ 1 := 
          (mul_le_of_le_one_left q0 b1).trans q1
        have := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr a1)
        simp only [moves, ne_eq, opens, not_false_eq_true, decide_true, ite_true]
        linarith
  | _ => simp [State.actor] at acts

theorem insider_value_le (punishes : Bool)
    (alternative : (G.model late).BehavioralPolicy .insider)
    {state : State} (acts : state.actor = some .insider) :
    value (Profile.update (sig := (G.model late).behavioralSignature)
        (intended G late punishes) .insider alternative) (pay .insider) state ≤
      value (intended G late punishes) (pay .insider) state := by
  cases state with
  | failed kind sent =>
      have low := heads_nonneg alternative (.failed kind.committed false)
      have high := heads_le_one alternative (.failed kind.committed false)
      rw [value_failed, value_failed, Profile.update_same, Profile.update_of_ne _ _ (by decide),
        heads_intended punishes rfl rfl, heads_intended punishes rfl rfl]
      generalize heads alternative (.failed kind.committed false) = chance at low high
      cases kind <;> cases punishes <;>
        simp only [moves, Kind.committed, ne_eq, reduceCtorEq, not_false_eq_true, decide_true,
          decide_false, not_true_eq_false, Bool.true_or, Bool.false_or, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;>
        linarith
  | _ => simp [State.actor] at acts

/-- Against the visible type `loath` the safe answer is best. -/
theorem listener_value_le_loath (punishes : Bool)
    (alternative : (G.model late).BehavioralPolicy .listener) (timely : Bool) :
    value (Profile.update (sig := (G.model late).behavioralSignature)
        (intended G late punishes) .listener alternative) (pay .listener)
          (.opened .loath timely) ≤
      value (intended G late punishes) (pay .listener) (.opened .loath timely) := by
  have low := heads_nonneg alternative (.opened Kind.loath.committed timely)
  rw [value_opened, value_opened, Profile.update_same, heads_intended punishes rfl rfl]
  simp only [moves, reduceCtorEq, Bool.false_eq_true, ite_false]
  linarith

/-- Local conditions for the intended play to be sequentially rational. After a
success the listener gives `high` at most `2/3`. In a review its belief supports
its reply. -/
theorem rational_of_beliefs {assessment : (G.model late).BehavioralAssessment} (punishes : Bool)
    (strategy : assessment.strategy = intended G late punishes)
    (success : ∀ (site : (G.model late).InformationSite .listener) (timely : Bool),
      site.1 = .opened .low timely → weight assessment site (.opened .high timely) ≤ 2 / 3)
    (review : ∀ site : (G.model late).InformationSite .listener, site.1 = .reviewed .low false →
      if punishes then 3 / 4 ≤ weight assessment site (.reviewed .high true) +
          weight assessment site (.reviewed .high false)
        else weight assessment site (.reviewed .high true) +
          weight assessment site (.reviewed .high false) ≤ 3 / 4) :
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
          (intended G late punishes) who alternative) (pay who) state ≤
        value (intended G late punishes) (pay who) state) :
      expect (posterior assessment site) (value (Profile.update
          (sig := (G.model late).behavioralSignature) (intended G late punishes) who alternative)
            (pay who)) ≤
        expect (posterior assessment site) (value (intended G late punishes) (pay who)) :=
    expect_mono (fun state supported => by
      obtain ⟨_, _, same⟩ := posterior_support assessment site supported
      exact bound state same) (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
  have acting {state : State} (same : view who state = site.1) : state.actor = some who :=
    (actor_view _ _).mp (same ▸ acts)
  cases who with
  | sender => exact pointwise fun state same => sender_value_le punishes alternative (acting same)
  | insider => exact pointwise fun state same => insider_value_le punishes alternative (acting same)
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
                exact listener_value_le_loath punishes alternative flag
            | _ => simp [view] at same
          · have here : site.1 = .opened .low timely := by
              rw [← seen, view, committed_of_opens opens]
            have bound := success site timely here
            rw [expect_value_opened _ _ here, expect_value_opened _ _ here, Profile.update_same,
              here, heads_intended punishes rfl rfl]
            rw [here] at low
            simp only [moves, Bool.false_eq_true, ite_false]
            nlinarith
      | reviewed kind sent =>
          have here : site.1 = .reviewed .low false := seen.symm
          have bound := review site here
          rw [expect_value_reviewed _ _ here, expect_value_reviewed _ _ here, Profile.update_same,
            here, heads_intended punishes rfl rfl]
          rw [here] at low high
          cases punishes <;>
            simp only [moves, Bool.false_eq_true, ite_false, ite_true] at bound ⊢ <;> nlinarith
      | _ => simp [State.actor] at moving

end LateDrop

end Vegas
