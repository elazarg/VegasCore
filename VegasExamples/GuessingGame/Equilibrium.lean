module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Decisions.SequentialSubgamePerfection
public import GameTheoryExtensions.Math.Probability.Uniform
public import Interaction.Equilibrium.Subgames
public import VegasExamples.GuessingGame.Choices
public import VegasExamples.GuessingGame.FirstBlock

@[expose] public section

/-! # In every sequential equilibrium Alice's guess is right

Bob's first packet tells its bit, so Alice can wait, see what Bob does, and then guess right. The
risk of being left out costs Alice less than a blind guess, if `risk * (1 + loss)` is below one. So
Alice gets at least `1 - risk * (1 + loss) / 2` in every sequential equilibrium. No play that
publishes a wrong guess with positive probability is worth that much. Hence **in every sequential
equilibrium a guess that Alice publishes is right, with probability one**
(`Vegas.Examples.GuessingGame.equilibrium_right`), for each such positive risk.
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks} {loss : ℝ}
  {players : Player → (app leaks).Policy}

/-! ## Before the second block -/

section
variable (admitted : ∀ who, Admitted risk who (players who))

include admitted

/-- If Alice has not committed, then after Bob's first turn everybody knows Bob's bit. -/
theorem after_signal (signals : Signals risk (players bob)) {e f : (app leaks).Execution}
    (legal : Legal risk ⟨20, none, e⟩) (open_ : bound e alice = none)
    (reached : f ∈ (run risk players 2 e).support) :
    Legal risk ⟨18, none, f⟩ ∧ bound f alice = none ∧
      (bound f bob ≠ none ↔ bitOf e.application.config = true) := by
  refine ⟨legal.run admitted (remaining := 18) (count := 2) reached, ?_⟩
  obtain ⟨g, action, turn, same, played, _, rest⟩ := takes_turn admitted (count := 1) legal
    (by rw [legal.onSchedule.place]; rfl) reached
  have still : bound g alice = none := by rw [bound, same]; exact open_
  obtain ⟨_, mine, theirs⟩ := first_block turn.onSchedule still action rest
  refine ⟨mine, ?_⟩
  rw [theirs, signals g action turn still played, same]

/-! ## Waiting for the signal -/

/-- Whether Bob's commitment is on the ledger. -/
def bobDone (view : (app leaks).PlayerView) : Bool :=
  decide (commit bob ∈ view.application.observation.completionOrder)

/-- A silent first turn leaves nothing in the first block. -/
theorem silent_block (silent : players alice = plan alice 1 bobDone) (bit : Bool)
    {f : (app leaks).Execution} (reached : f ∈ (run risk players 2 (begin_ leaks bit)).support) :
    bound f alice = none := by
  obtain ⟨g, action, turn, same, played, _, rest⟩ := takes_turn admitted (count := 1)
    (legal_begin bit) rfl reached
  have length : (g.logs alice).length = 0 := Nat.succ.inj (turn_length turn.onSchedule)
  have quiet : action = ⟨none⟩ := by
    rw [silent] at played
    rw [(PMF.mem_support_pure_iff _ _).mp played, length]
    rfl
  subst quiet
  obtain ⟨_, _, settled_, last⟩ := settles (count := 0) turn.onSchedule
    (.inl (by rw [turn.onSchedule.place]; rfl)) _ rest
  cases (PMF.mem_support_pure_iff _ _).mp last
  rw [bound, settled_]
  change result g.application.config _ = none
  rw [same]
  exact result_opened bit _

/-- **What waiting for Bob and then guessing its bit is worth**: `1` if Bob commits at once, and
otherwise `1` less what the risk costs. -/
theorem waiting_value (positive : 0 < risk.1) (small : risk.1 < 1) (loses : 0 < loss)
    (silent : players alice = plan alice 1 bobDone) (signals : Signals risk (players bob))
    (bit : Bool) : (if bit then 1 else 1 - risk.1 * (1 + loss)) ≤
      expect (run risk players 22 (begin_ leaks bit)) (reward loss alice) := by
  have opens : Opens risk alice (players alice) := by
    rw [silent]
    exact plan_opens alice 1 le_rfl _
  have split (first second : ℕ) (e : (app leaks).Execution) :
      run risk players (first + second) e =
        (run risk players first e).bind (run risk players second) :=
    ReactiveApplication.runRounds_add _ _ _ first second e
  have mean (law : PMF (app leaks).Execution) (count : ℕ) {least : ℝ}
      (each : ∀ e ∈ law.support, least ≤ expect (run risk players count e) (reward loss alice)) :
      least ≤ expect (law.bind (run risk players count)) (reward loss alice) := by
    rw [expect_bind_tower_bounded _ _ _ fun f => payoff_bounded ((app leaks).finished f) alice]
    exact (expect_constant _ _).symm.le.trans (expect_mono each (payoffIntegrable_constant _ _)
      (payoffIntegrable_of_bounded (C := 1 + |loss|) _ _ fun e =>
        expect_abs_le_of_bounded_on_support fun f _ => payoff_bounded _ _))
  rw [split 2 20]
  refine mean _ _ fun first start => ?_
  have one : Legal risk ⟨20, none, first⟩ :=
    (legal_begin bit).run admitted (remaining := 20) (count := 2) start
  have bit_one : bitOf first.application.config = bit :=
    bit_stays (remaining := 20) (count := 2) (onSchedule_begin bit) start
  have open_ : bound first alice = none := silent_block admitted silent bit start
  rw [split 2 18]
  refine mean _ _ fun second signal => ?_
  obtain ⟨two, mine, tells⟩ := after_signal admitted signals one open_ signal
  rw [bit_one] at tells
  have bit_two : bitOf second.application.config = bit :=
    (bit_stays (remaining := 18) (count := 2) one.onSchedule signal).trans bit_one
  rw [split 2 16]
  refine mean _ _ fun third turned => ?_
  have bit_three : bitOf third.application.config = bit :=
    (bit_stays (remaining := 16) (count := 2) two.onSchedule turned).trans bit_two
  obtain ⟨g, action, rfl, turn, still, theirs, played, member⟩ :=
    second_turn admitted two mine turned
  have after := turn.onSchedule.respond action
  have guess : bobDone (g.observe (app leaks) alice) = bit := by
    have seen := (completed_iff g (commit bob)).2 alice
    change _ ↔ bound g bob ≠ none at seen
    rw [theirs, tells] at seen
    unfold bobDone
    cases bit
    · exact decide_eq_false fun impossible => Bool.false_ne_true (seen.mp impossible)
    · exact decide_eq_true (seen.mpr rfl)
  have success : result (settled g alice action).config (commit alice) = some (.success bit) := by
    rw [silent] at played
    rw [← guess]
    exact plan_second turn.onSchedule _ still played
  have done {f : (app leaks).Execution}
      (reached : f ∈ (run risk players 16 (g.respond (app leaks) alice action)).support) :
      OnSchedule ⟨0, none, f⟩ ∧ bitOf f.application.config = bit :=
    ⟨after.run (remaining := 0) (count := 16) reached,
      (bit_stays (remaining := 0) (count := 16) after reached).trans bit_three⟩
  cases bit with
  | true =>
      refine (expect_constant _ _).symm.le.trans (expect_mono (fun f reached => ?_)
        (payoffIntegrable_constant _ _) (reward_integrable _ _))
      have known := publishes_second admitted opens turn
        (.inr (by rw [theirs]; exact tells.mpr rfl))
        member success reached
      obtain ⟨final, same⟩ := done reached
      rw [reward_published final known, same]
      exact le_rfl
  | false =>
      have late : bound (g.respond (app leaks) alice action) bob = none := by
        rw [bound, (respond_kept turn.onSchedule.kept turn.onSchedule.quiet alice action).2.2.1]
        by_contra impossible
        exact Bool.false_ne_true (tells.mp (by rw [← theirs]; exact impossible))
      have less := lottery_le (players := players) (score := fun f => -reward loss alice f)
        (low := loss) (high := -1) positive small after late
        (fun f => (abs_neg _).le.trans (payoff_bounded ((app leaks).finished f) alice))
        (fun middle first _ f rest => neg_le.mp
          (reward_ge loses (done ((run_split 1 15).mpr ⟨middle, first, rest⟩)).1))
        fun middle first taken f rest => by
          obtain ⟨final, same⟩ := done ((run_split 1 15).mpr ⟨middle, first, rest⟩)
          have settled_ := block_settles turn.onSchedule.books turn.clear action taken
          have known := publishes admitted opens (count := 6)
            ((turn.respond member).run admitted (remaining := 15) (count := 1) first)
            (by rw [bound, settled_]; exact success) rest
          rw [reward_published final known, same]
          exact le_rfl
      rw [expect_neg] at less
      change 1 - risk.1 * (1 + loss) ≤ _
      linarith

end

/-! ## Wrong guesses -/

/-- Alice has published a wrong guess. -/
def Wrong (f : (app leaks).Execution) : Prop :=
  shown f alice = some (.success !bitOf f.application.config)

instance (f : (app leaks).Execution) : Decidable (Wrong f) :=
  inferInstanceAs (Decidable (_ = _))

variable (risk loss) in
/-- What a guess after Bob's silence is worth, if it is right. -/
abbrev lateGuess : ℝ := 1 - risk.1 * (1 + loss)

variable (risk loss) in
/-- Alice's reward, with something added for a wrong guess. -/
def score (f : (app leaks).Execution) : ℝ :=
  reward loss alice f + lateGuess risk loss * if Wrong f then 1 else 0

/-- The most that Alice's score can be, for a result of the first block. -/
def ceiling (loss late : ℝ) (bit : Bool) : Option (PublicationResult Bool) → ℝ
  | none => if bit then 1 else late
  | some (.success value) => if value = bit then 1 else late
  | some .failure => -loss

theorem score_bounded (f : (app leaks).Execution) :
    |score risk loss f| ≤ 1 + |loss| + |lateGuess risk loss| := by
  refine (abs_add_le _ _).trans (add_le_add (payoff_bounded ((app leaks).finished f) alice) ?_)
  split
  · rw [mul_one]
  · rw [mul_zero, abs_zero]
    exact abs_nonneg _

theorem score_failed {f : (app leaks).Execution} (done : OnSchedule ⟨0, none, f⟩)
    (failed : shown f alice = some .failure) : score risk loss f = -loss := by
  have right : ¬ Wrong f := fun wrong => by cases failed.symm.trans wrong
  rw [score, reward_failed done failed, ite_eq_right right, mul_zero, add_zero]

theorem score_published {f : (app leaks).Execution} (done : OnSchedule ⟨0, none, f⟩)
    {value : Bool} (known : shown f alice = some (.success value)) :
    score risk loss f =
      if value = bitOf f.application.config then 1 else lateGuess risk loss := by
  have wrong : Wrong f ↔ ¬ value = bitOf f.application.config := by
    unfold Wrong
    rw [known]
    cases value <;> cases bitOf f.application.config <;> simp
  rw [score, reward_published done known]
  by_cases right : value = bitOf f.application.config
  · rw [ite_eq_left right, ite_eq_left right, ite_eq_right (wrong.not.mpr (not_not.mpr right)),
      mul_zero, add_zero]
  · rw [ite_eq_right right, ite_eq_right right, ite_eq_left (wrong.mpr right), mul_one, zero_add]

theorem score_le_one (loses : 0 < loss) {f : (app leaks).Execution}
    (done : OnSchedule ⟨0, none, f⟩) : score risk loss f ≤ 1 := by
  have low : 0 ≤ risk.1 * (1 + loss) := mul_nonneg risk.2.1 (by linarith)
  obtain ⟨guess, known⟩ := done.guess
  cases guess with
  | failure => rw [score_failed done known]; linarith
  | success value =>
      rw [score_published done known]
      split
      · exact le_rfl
      · linarith

/-- If the risk costs less than a right guess is worth, then it is less than one. -/
theorem risk_lt_one (loses : 0 < loss) (small : risk.1 * (1 + loss) < 1) : risk.1 < 1 := by
  have := mul_nonneg risk.2.1 loses.le
  linarith

/-- **What the first block leaves to expect.** -/
theorem score_le (positive : 0 < risk.1) (loses : 0 < loss) (small : risk.1 * (1 + loss) < 1)
    (admitted : ∀ who, Admitted risk who (players who)) (signals : Signals risk (players bob))
    {e : (app leaks).Execution} (legal : Legal risk ⟨20, none, e⟩) :
    expect (run risk players 20 e) (score risk loss) ≤
      ceiling loss (lateGuess risk loss) (bitOf e.application.config) (bound e alice) := by
  have integrable (law : PMF (app leaks).Execution) : PayoffIntegrable law (score risk loss) :=
    payoffIntegrable_of_bounded _ _ score_bounded
  have done {f : (app leaks).Execution} (reached : f ∈ (run risk players 20 e).support) :
      OnSchedule ⟨0, none, f⟩ := legal.onSchedule.run (remaining := 0) (count := 20) reached
  have bit {f : (app leaks).Execution} (reached : f ∈ (run risk players 20 e).support) :
      bitOf f.application.config = bitOf e.application.config :=
    bit_stays (remaining := 0) (count := 20) legal.onSchedule reached
  cases status : bound e alice with
  | some result_ =>
      refine expect_le_const _ _ (integrable _) _ fun f reached => ?_
      have still : bound f alice = some result_ :=
        stays (remaining := 0) (count := 20) legal.onSchedule reached status
      obtain ⟨guess, known⟩ := (done reached).guess
      cases guess with
      | failure =>
          rw [score_failed (done reached) known]
          cases result_ with
          | failure => exact le_rfl
          | success value =>
              change -loss ≤ ite _ 1 (1 - risk.1 * (1 + loss))
              split <;> linarith
      | success other =>
          have same := ((done reached).kept.faithful alice other known).symm.trans still
          cases same
          rw [score_published (done reached) known, bit reached]
          exact le_rfl
  | none =>
      cases secret_ : bitOf e.application.config with
      | true =>
          exact expect_le_const _ _ (integrable _) _ fun f reached =>
            score_le_one loses (done reached)
      | false =>
          have split : run risk players 20 e = (run risk players 2 e).bind (run risk players 18) :=
            ReactiveApplication.runRounds_add _ _ _ 2 18 e
          rw [split, expect_bind_tower_bounded _ _ _ score_bounded]
          refine expect_le_const _ _ (payoffIntegrable_of_bounded _ _ fun g =>
            expect_abs_le_of_bounded_on_support fun f _ => score_bounded f) _ fun g moved => ?_
          obtain ⟨there, mine, tells⟩ := after_signal admitted signals legal status moved
          rw [secret_] at tells
          have onward {f : (app leaks).Execution} (rest : f ∈ (run risk players 18 g).support) :
              OnSchedule ⟨0, none, f⟩ := done ((run_split 2 18).mpr ⟨g, moved, rest⟩)
          refine (missed_le (low := -loss) (high := 1) positive (risk_lt_one loses small)
            there.onSchedule (fun who => ?_) score_bounded
            (fun f rest failed => (score_failed (onward rest) failed).le)
            fun f rest => score_le_one loses (onward rest)).trans ?_
          · cases who
            · exact mine
            · by_contra impossible
              exact Bool.false_ne_true (tells.mp impossible)
          · change _ ≤ 1 - risk.1 * (1 + loss)
            linarith

/-- No result of the first block is worth more than waiting, on average over Bob's bit. -/
theorem ceiling_le (loses : 0 < loss) {late : ℝ} (worthwhile : 0 < late)
    (first : Option (PublicationResult Bool)) :
    ceiling loss late true first + ceiling loss late false first ≤ 1 + late := by
  rcases first with _ | _ | value
  · exact le_rfl
  · change -loss + -loss ≤ _
    linarith
  · cases value
    · exact (add_comm late 1).le
    · exact le_rfl

/-! ## Equilibria -/

/-- The execution that a profile of the ledger produces. -/
def execution (profile : ∀ who, (model risk leaks).BehavioralPolicy who) :
    PMF (app leaks).Execution :=
  (app leaks).roundsFrom (initial leaks) (builder risk leaks) (decoded risk profile) horizon

theorem roundsFrom_eq (players : Player → (app leaks).Policy) :
    (app leaks).roundsFrom (initial leaks) (builder risk leaks) players horizon =
      (uniformLaw Bool).bind fun bit => run risk players 22 (begin_ leaks bit) := by
  unfold ReactiveApplication.roundsFrom
  rw [initial_eq, PMF.bind_map]
  rfl

theorem finish_begin (players : Player → (app leaks).Policy) (who : Player) :
    expect ((app leaks).finish (initial leaks) horizon (builder risk leaks) players none)
        (payoff leaks loss · who) =
      (expect (run risk players 22 (begin_ leaks true)) (reward loss who) +
        expect (run risk players 22 (begin_ leaks false)) (reward loss who)) / 2 := by
  rw [← expect_fair fun bit => expect (run risk players 22 (begin_ leaks bit)) (reward loss who)]
  change expect ((initial leaks).bind _) _ = _
  rw [initial_eq, PMF.bind_map,
    expect_bind_tower_bounded _ _ _ fun state => payoff_bounded state who]
  refine congrArg _ (funext fun bit => ?_)
  change expect (PMF.map _ _) _ = _
  rw [expect_map]
  rfl

/-- **In every sequential equilibrium each guess that Alice publishes is right**, with probability
one. -/
theorem equilibrium_right [leaks.FiniteSupport] (positive : 0 < risk.1) (loses : 0 < loss)
    (small : risk.1 * (1 + loss) < 1)
    {assessment : (model risk leaks).BehavioralAssessment}
    (equilibrium : IsEquilibrium risk leaks loss assessment) :
    ∀ e ∈ (execution assessment.strategy).support, ∀ value,
      shown e alice = some (.success value) → value = bitOf e.application.config := by
  have worthwhile : 0 < lateGuess risk loss := sub_pos.mpr small
  let players := decoded risk assessment.strategy
  have admitted := decoded_admitted (risk := risk) assessment.strategy
  have signals := equilibrium_signals positive (risk_lt_one loses small) loses equilibrium
  have new := plan_admitted (risk := risk) (leaks := leaks) alice 1 bobDone
  -- Waiting is not better than the equilibrium.
  have root := (menu leaks).finish_le_of_subgamePerfect (initial leaks) horizon
    (builder risk leaks) assessment.strategy (payoff leaks loss)
    (assessment.isBehavioralSubgamePerfect
      ((menu leaks).decisionRecall (initial leaks) horizon (builder risk leaks))
      ((menu leaks).bounded (initial leaks) horizon (builder risk leaks)) _ equilibrium
      ((menu leaks).informationSite_allNonterminal (initial leaks) horizon (builder risk leaks)))
    _ (InformationModel.initHistory_isSubgameRoot _) alice (plan alice 1 bobDone) new
  change expect ((app leaks).finish _ _ _ (Function.update players alice _) none) _ ≤
    expect ((app leaks).finish _ _ _ players none) _ at root
  rw [finish_begin, finish_begin] at root
  have waits := waiting_value (loss := loss)
    (players := Function.update players alice (plan alice 1 bobDone))
    (update_admitted admitted new) positive (risk_lt_one loses small) loses
    (Function.update_self ..) (by rw [Function.update_of_ne (by decide)]; exact signals)
  have waits_true := waits true
  have waits_false := waits false
  rw [ite_eq_left rfl] at waits_true
  rw [ite_eq_right Bool.false_ne_true] at waits_false
  -- The equilibrium is worth at most as much, less what the wrong guesses cost.
  have most (bit : Bool) : expect (run risk players 22 (begin_ leaks bit)) (score risk loss) ≤
      expect ((run risk players 2 (begin_ leaks bit)).map (bound · alice))
        (ceiling loss (lateGuess risk loss) bit) := by
    have split : run risk players 22 (begin_ leaks bit) =
        (run risk players 2 (begin_ leaks bit)).bind (run risk players 20) :=
      ReactiveApplication.runRounds_add _ _ _ 2 20 _
    rw [split, expect_bind_tower_bounded _ _ _ score_bounded, expect_map]
    refine expect_mono (fun e reached => ?_) (payoffIntegrable_of_bounded _ _ fun g =>
      expect_abs_le_of_bounded_on_support fun f _ => score_bounded f)
      ((payoffIntegrable_map_iff ..).mp (payoffIntegrable_of_finite _ _))
    refine (score_le positive loses small admitted signals
      ((legal_begin bit).run admitted (remaining := 20) (count := 2) reached)).trans_eq ?_
    rw [bit_stays (remaining := 20) (count := 2) (onSchedule_begin bit) reached]
    rfl
  have total := add_le_add (most true) (most false)
  rw [first_bound, ← expect_add_of_finite] at total
  have capped := total.trans (expect_le_const _ _ (payoffIntegrable_of_finite _ _) _
    fun first _ => ceiling_le loses worthwhile first)
  let chance (bit : Bool) : ℝ :=
    expect (run risk players 22 (begin_ leaks bit)) fun f => if Wrong f then 1 else 0
  have parts (bit : Bool) : expect (run risk players 22 (begin_ leaks bit)) (score risk loss) =
      expect (run risk players 22 (begin_ leaks bit)) (reward loss alice) +
        lateGuess risk loss * chance bit := by
    unfold score
    rw [expect_add (reward_integrable _ _) (payoffIntegrable_const_mul
      (payoffIntegrable_ite_one_zero ..)), expect_const_mul]
  have nonneg (bit : Bool) : 0 ≤ chance bit := expect_nonneg _ _ fun f _ => by
    split <;> norm_num
  rw [parts, parts] at capped
  intro e reached value known
  by_contra wrong
  rw [execution, roundsFrom_eq] at reached
  obtain ⟨bit, _, reached⟩ := (PMF.mem_support_bind_iff ..).mp reached
  have less : 0 < chance bit := by
    rw [← expect_constant (run risk players 22 (begin_ leaks bit)) 0]
    refine expect_lt_of_mem_support (payoffIntegrable_constant _ _)
      (payoffIntegrable_ite_one_zero ..) (fun f _ => by split <;> norm_num) e reached ?_
    have here : Wrong e := by
      unfold Wrong
      rw [known]
      cases value <;> cases secret_ : bitOf e.application.config <;> simp_all
    rw [ite_eq_left here]
    exact one_pos
  have both : chance true + chance false ≤ 0 := by
    by_contra more
    have := mul_pos worthwhile (not_le.mp more)
    rw [mul_add] at this
    linarith
  cases bit <;> linarith [nonneg true, nonneg false]

end Vegas.Examples.GuessingGame
