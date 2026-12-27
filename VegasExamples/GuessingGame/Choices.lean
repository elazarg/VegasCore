module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Equilibrium.SupportedResponse
public import VegasExamples.GuessingGame.Plans

@[expose] public section

/-! # What the players do in a sequential equilibrium

In a sequential equilibrium Alice does not fail at its first turn
(`Vegas.Examples.GuessingGame.equilibrium_starts`), it opens every commitment that it still can open
(`Vegas.Examples.GuessingGame.equilibrium_opens`), and it commits to a guess at its second turn if
it sees that Bob is done (`Vegas.Examples.GuessingGame.equilibrium_commits`). So Bob decides by its
first packet whether Alice runs a risk. Bob commits at once exactly if its bit is `true`
(`Vegas.Examples.GuessingGame.equilibrium_signals`), as long as Alice has not committed. All this
holds at each information set, whatever the players believe there.
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks} {loss : ℝ}

/-- What a completed execution is worth to a player. -/
abbrev reward (loss : ℝ) (who : Player) (f : (app leaks).Execution) : ℝ :=
  payoff leaks loss ((app leaks).finished f) who

theorem reward_integrable (law : PMF (app leaks).Execution) (who : Player) :
    PayoffIntegrable law (reward loss who) :=
  payoffIntegrable_of_bounded _ _ fun _ => payoff_bounded _ who

variable (risk) in
/-- The policies that a profile of the ledger stands for. -/
abbrev decoded (profile : ∀ who, (model risk leaks).BehavioralPolicy who) :
    Player → (app leaks).Policy :=
  (menu leaks).decodeProfile (initial leaks) horizon (builder risk leaks) profile

theorem decoded_admitted (profile : ∀ who, (model risk leaks).BehavioralPolicy who)
    (who : Player) : Admitted risk who (decoded risk profile who) :=
  (menu leaks).decodeProfile_admissible (initial leaks) horizon (builder risk leaks) profile who

theorem finish_none (players : Player → (app leaks).Policy) (count : ℕ)
    (e : (app leaks).Execution) (who : Player) :
    expect ((app leaks).finish (initial leaks) horizon (builder risk leaks) players
      (some ⟨count, none, e⟩)) (payoff leaks loss · who) =
        expect (run risk players count e) (reward loss who) := by
  change expect (((PMF.pure e).bind _).map _) _ = _
  rw [PMF.pure_bind, expect_map]
  rfl

theorem finish_some (players : Player → (app leaks).Policy) (count : ℕ)
    (e : (app leaks).Execution) (actor who : Player) :
    expect ((app leaks).finish (initial leaks) horizon (builder risk leaks) players
      (some ⟨count, some actor, e⟩)) (payoff leaks loss · who) =
        expect (players actor (e.logs actor) (e.observe (app leaks) actor)) fun action =>
          expect (run risk players count (e.respond (app leaks) actor action))
            (reward loss who) := by
  change expect (((PMF.map _ _).bind _).map _) _ = _
  rw [expect_map, PMF.bind_map]
  exact expect_bind_tower_bounded _ _ _ fun f => payoff_bounded ((app leaks).finished f) who

variable [leaks.FiniteSupport] {assessment : (model risk leaks).BehavioralAssessment}

/-- A player cannot tell two executions apart. -/
structure Alike (who : Player) (e f : (app leaks).Execution) : Prop where
  logs : f.logs who = e.logs who
  view : f.observe (app leaks) who = e.observe (app leaks) who

variable (risk leaks loss) in
/-- A player does its best at every information set: the assessment is a sequential equilibrium if
the other players have suitable payoffs. -/
def Optimal (who : Player) (assessment : (model risk leaks).BehavioralAssessment) : Prop :=
  ∃ value : Player → (app leaks).ProtocolState → ℝ,
    (∀ state, value who state = payoff leaks loss state who) ∧
      IsEquilibriumFor risk leaks value assessment

theorem IsEquilibrium.optimal (equilibrium : IsEquilibrium risk leaks loss assessment)
    (who : Player) : Optimal risk leaks loss who assessment := ⟨_, fun _ => rfl, equilibrium⟩

/-- **A used response is worth at least as much as any client**, if each is compared in every
execution that the player cannot tell from the current one. -/
theorem used_response {who : Player} (optimal : Optimal risk leaks loss who assessment) {count : ℕ}
    {e : (app leaks).Execution} (legal : Legal risk ⟨count, some who, e⟩)
    {action : (app leaks).Action} (used : action ∈
      (decoded risk assessment.strategy who (e.logs who) (e.observe (app leaks) who)).support)
    {policy : (app leaks).Policy} (new : Admitted risk who policy) {lower upper : ℝ}
    (above : ∀ f, Legal risk ⟨count, some who, f⟩ → Alike who e f →
      expect (run risk (decoded risk assessment.strategy) count
        (f.respond (app leaks) who action)) (reward loss who) ≤ upper)
    (below : ∀ f, Legal risk ⟨count, some who, f⟩ → Alike who e f →
      ∀ other ∈ (policy (f.logs who) (f.observe (app leaks) who)).support,
        lower ≤ expect (run risk (Function.update (decoded risk assessment.strategy) who policy)
          count (f.respond (app leaks) who other)) (reward loss who)) : lower ≤ upper := by
  obtain ⟨trace⟩ := legal
  obtain ⟨value, same, equilibrium⟩ := optimal
  have same : value who = (payoff leaks loss · who) := funext same
  refine (menu leaks).lower_le_upper_of_supported (initial leaks) horizon (builder risk leaks)
    (utility := value) equilibrium.1 trace used policy new
    (fun state => (congrArg abs (congrFun same state)).trans_le (payoff_bounded state who))
    (fun m f there logs view => ?_) fun m f there logs view => ?_ <;> rw [same]
  · obtain rfl : m = count :=
      same_position (Legal.onSchedule (risk := risk) ⟨trace⟩) (Legal.onSchedule ⟨there⟩) logs
    exact (finish_none _ _ _ _).le.trans (above f ⟨there⟩ ⟨logs, view⟩)
  · obtain rfl : m = count :=
      same_position (Legal.onSchedule (risk := risk) ⟨trace⟩) (Legal.onSchedule ⟨there⟩) logs
    refine le_of_le_of_eq ?_ (finish_some _ _ _ _ _).symm
    rw [Function.update_self]
    refine (expect_constant _ lower).symm.le.trans (expect_mono
      (fun other member => below f ⟨there⟩ ⟨logs, view⟩ other member)
      (payoffIntegrable_constant _ _) (payoffIntegrable_of_bounded _ _ fun other =>
        expect_abs_le_of_bounded_on_support fun g _ => payoff_bounded _ _))

section
variable {who : Player} {e f : (app leaks).Execution}

omit [leaks.FiniteSupport] in
theorem Alike.settled_eq (alike : Alike who e f) {count : ℕ}
    (first : OnSchedule ⟨count, some who, e⟩) (second : OnSchedule ⟨count, some who, f⟩)
    (action : (app leaks).Action) :
    result (settled f who action).config (commit who) =
        result (settled e who action).config (commit who) ∧
      result (settled f who action).config (reveal who) =
        result (settled e who action).config (reveal who) :=
  have facts := view_facts (settled_congr first.books second.books alike.logs alike.view action)
  ⟨facts.1, facts.2.1 who⟩

omit [leaks.FiniteSupport] in
theorem Alike.facts (alike : Alike who e f) :
    bound f who = bound e who ∧ shown f who = shown e who ∧
      (∀ p, bound f p = none ↔ bound e p = none) ∧
      (who = bob → bitOf f.application.config = bitOf e.application.config) :=
  have facts := view_facts (congrArg ReactiveApplication.PlayerView.application alike.view)
  ⟨facts.1, facts.2.1 who, fun p => facts.2.2.1 (commit p), facts.2.2.2⟩

end

/-! ## The rewards at the end -/

omit [leaks.FiniteSupport] in
theorem reward_failed {f : (app leaks).Execution} (done : OnSchedule ⟨0, none, f⟩)
    (failed : shown f alice = some .failure) : reward loss alice f = -loss := by
  obtain ⟨results, known⟩ := done.results
  have mine : results alice = .failure := Option.some.inj ((known alice).symm.trans failed)
  rw [reward, payoff_eq done known]
  unfold worth
  rw [mine]

omit [leaks.FiniteSupport] in
theorem reward_published {f : (app leaks).Execution} (done : OnSchedule ⟨0, none, f⟩)
    {value : Bool} (known : shown f alice = some (.success value)) :
    reward loss alice f = if value = bitOf f.application.config then 1 else 0 := by
  obtain ⟨results, all⟩ := done.results
  have mine : results alice = .success value := Option.some.inj ((all alice).symm.trans known)
  rw [reward, payoff_eq done all]
  unfold worth
  rw [mine]

omit [leaks.FiniteSupport] in
/-- Failing is the worst that can happen to Alice. -/
theorem reward_ge (loses : 0 < loss) {f : (app leaks).Execution}
    (done : OnSchedule ⟨0, none, f⟩) : -loss ≤ reward loss alice f := by
  obtain ⟨results, known⟩ := done.results
  cases mine : results alice with
  | failure => exact (reward_failed done ((known alice).trans (congrArg some mine))).ge
  | success value =>
      rw [reward_published done ((known alice).trans (congrArg some mine))]
      split <;> linarith

omit [leaks.FiniteSupport] in
/-- Bob gains something only if Alice fails and Bob's bit is `false`. -/
theorem reward_bob_le {f : (app leaks).Execution} (done : OnSchedule ⟨0, none, f⟩) :
    ((∃ value, shown f alice = some (.success value)) → reward loss bob f ≤ 0) ∧
      (bitOf f.application.config = true → reward loss bob f ≤ 0 ∧
        (shown f alice = some .failure → reward loss bob f ≤ -1)) := by
  obtain ⟨results, known⟩ := done.results
  rw [reward, payoff_eq done known]
  unfold worth
  refine ⟨fun ⟨value, success⟩ => ?_, fun bit => ⟨?_, fun failed => ?_⟩⟩
  · rw [show results alice = .success value from
      Option.some.inj ((known alice).symm.trans success)]
    dsimp only
    split
    · norm_num
    · exact le_rfl
  · rw [bit]
    dsimp only
    repeat' split
    all_goals first
      | exact absurd rfl ‹¬true = true›
      | norm_num
  · rw [show results alice = .failure from Option.some.inj ((known alice).symm.trans failed), bit]
    dsimp only
    split <;> exact le_rfl

omit [leaks.FiniteSupport] in
/-- What Bob gets if it publishes. -/
theorem reward_bob {f : (app leaks).Execution} (done : OnSchedule ⟨0, none, f⟩)
    (mine : ∃ value, shown f bob = some (.success value)) :
    ((∃ value, shown f alice = some (.success value)) → reward loss bob f = 0) ∧
      (bitOf f.application.config = false → 0 ≤ reward loss bob f ∧
        (shown f alice = some .failure → reward loss bob f = 1)) := by
  obtain ⟨results, known⟩ := done.results
  obtain ⟨own, success⟩ := mine
  rw [reward, payoff_eq done known]
  unfold worth
  rw [show results bob = .success own from Option.some.inj ((known bob).symm.trans success)]
  refine ⟨fun ⟨value, success⟩ => ?_, fun bit => ⟨?_, fun failed => ?_⟩⟩
  · rw [show results alice = .success value from
      Option.some.inj ((known alice).symm.trans success)]
    rfl
  · rw [bit]
    change 0 ≤ ite _ (1 : ℝ) 0
    split <;> norm_num
  · rw [show results alice = .failure from Option.some.inj ((known alice).symm.trans failed), bit]
    rfl

/-! ## Alice -/

/-- **In a sequential equilibrium Alice does not fail at its first turn.** -/
theorem equilibrium_starts (loses : 0 < loss)
    (optimal : Optimal risk leaks loss alice assessment) :
    Starts risk (decoded risk assessment.strategy alice) := by
  intro e action legal used failed
  have less : 0 ≤ -loss := by
    refine used_response optimal legal used (plan_admitted alice 0 fun _ => true)
      (fun f there alike => ?_) fun f there alike other member => ?_
    · refine expect_le_const _ _ (reward_integrable _ _) _ fun g reached => ?_
      have after := there.onSchedule.respond action
      have done := after.run (remaining := 0) (count := 21) reached
      obtain ⟨middle, block, settled_, rest⟩ := settles (count := 20) there.onSchedule
        (.inl (by rw [there.onSchedule.place]; rfl)) action reached
      have over : bound g alice = some .failure :=
        stays (remaining := 0) (count := 20) (after.run (remaining := 20) (count := 1) block) rest
          (by rw [settled_, (alike.settled_eq legal.onSchedule there.onSchedule action).1]
              exact failed)
      obtain ⟨guess, known⟩ := done.guess
      cases guess with
      | failure => exact (reward_failed done known).le
      | success value => cases over.symm.trans (done.kept.faithful alice value known)
    · have after := there.onSchedule.respond other
      have length : (f.logs alice).length + 1 = 1 := turn_length there.onSchedule
      refine (expect_constant _ _).symm.le.trans (expect_mono (fun g reached => ?_)
        (payoffIntegrable_constant _ (0 : ℝ)) (reward_integrable _ _))
      have new := plan_admitted (risk := risk) (leaks := leaks) alice 0 fun _ => true
      obtain ⟨middle, block, settled_, rest⟩ := settles (count := 20) there.onSchedule
        (.inl (by rw [there.onSchedule.place]; rfl)) other reached
      have committed : bound middle alice = some (.success true) := by
        rw [bound, settled_, (PMF.mem_support_pure_iff _ _).mp member, ite_eq_right (by omega),
          ite_eq_left (by omega)]
        exact settled_commit there.onSchedule.kept there.onSchedule.quiet there.onSchedule.books
          (there.onSchedule.unborn alice (by
            change f.environmentRecall.length < 2
            rw [there.onSchedule.place]
            decide)) (by rw [clock_eq there.onSchedule]; decide) _
      have admitted := update_admitted (decoded_admitted assessment.strategy) new
      have success := publishes admitted (who := alice)
        (by rw [Function.update_self]; exact plan_opens alice 0 (Nat.zero_le 1) _) (count := 11)
        ((there.respond (there.elim fun trace => new _ trace rfl other member)).run admitted
          (remaining := 20) (count := 1) block) committed rest
      rw [reward_published (after.run (remaining := 0) (count := 21) reached) success]
      split <;> norm_num
  linarith

/-- **In a sequential equilibrium Alice opens every commitment that it still can open.** -/
theorem equilibrium_opens (loses : 0 < loss)
    (optimal : Optimal risk leaks loss alice assessment) :
    Opens risk alice (decoded risk assessment.strategy alice) := by
  intro e value action legal known open_ used
  by_contra never
  have less : 0 ≤ -loss := by
    refine used_response optimal legal used (plan_admitted alice 1 fun _ => true)
      (fun f there alike => ?_) fun f there alike other member => ?_
    · refine expect_le_const _ _ (reward_integrable _ _) _ fun g reached => ?_
      have after := there.onSchedule.respond action
      obtain ⟨middle, block, settled_, rest⟩ := settles (count := 7) there.onSchedule
        (.inl (by rw [there.onSchedule.place]; rfl)) action reached
      refine (reward_failed (after.run (remaining := 0) (count := 8) reached)
        (unopened (after.run (remaining := 7) (count := 1) block) le_rfl
          (fun opened success => never ⟨opened, ?_⟩) rest)).le
      rw [← (alike.settled_eq legal.onSchedule there.onSchedule action).2, ← settled_]
      exact success
    · have facts := alike.facts
      have after := there.onSchedule.respond other
      have length : (f.logs alice).length + 1 = 3 := turn_length there.onSchedule
      have opening : other = openAction alice (f.observe (app leaks) alice) := by
        rw [(PMF.mem_support_pure_iff _ _).mp member, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      refine (expect_constant _ _).symm.le.trans (expect_mono (fun g reached => ?_)
        (payoffIntegrable_constant _ (0 : ℝ)) (reward_integrable _ _))
      obtain ⟨middle, block, settled_, rest⟩ := settles (count := 7) there.onSchedule
        (.inl (by rw [there.onSchedule.place]; rfl)) other reached
      have success : shown middle alice = some (.success value) := by
        rw [shown, settled_, opening]
        exact open_turn there.onSchedule (facts.1.trans known) (facts.2.1.trans open_)
      rw [(reward_published (after.run (remaining := 0) (count := 8) reached)
        (stays (remaining := 0) (count := 7) (after.run (remaining := 7) (count := 1) block) rest
          success))]
      split <;> norm_num
  linarith

/-- **In a sequential equilibrium Alice commits to a guess when the lottery surely takes its
packet**, for instance when it sees that Bob is done. -/
theorem equilibrium_commits (loses : 0 < loss)
    (optimal : Optimal risk leaks loss alice assessment) :
    Commits risk (decoded risk assessment.strategy alice) := by
  intro e action legal open_ secured used
  by_contra never
  have still {f : (app leaks).Execution} (alike : Alike alice e f) : Secured risk f :=
    secured.imp_right (alike.facts.2.2.1 bob).not.mpr
  have less : 0 ≤ -loss := by
    refine used_response optimal legal used (plan_admitted alice 1 fun _ => true)
      (fun f there alike => ?_) fun f there alike other member => ?_
    · refine expect_le_const _ _ (reward_integrable _ _) _ fun g reached => ?_
      have after := there.onSchedule.respond action
      obtain ⟨middle, block, settled_, rest⟩ := settles (count := 15) there.onSchedule
        (.inr ⟨by rw [there.onSchedule.place]; rfl, rfl, still alike⟩) action reached
      refine (reward_failed (after.run (remaining := 0) (count := 16) reached)
        (lost (after.run (remaining := 15) (count := 1) block) le_rfl
          (fun value success => never ⟨value, ?_⟩) rest)).le
      rw [← (alike.settled_eq legal.onSchedule there.onSchedule action).1, ← settled_]
      exact success
    · refine (expect_constant _ _).symm.le.trans (expect_mono (fun g reached => ?_)
        (payoffIntegrable_constant _ (0 : ℝ)) (reward_integrable _ _))
      have new := plan_admitted (risk := risk) (leaks := leaks) alice 1 fun _ => true
      have success := publishes_second (update_admitted (decoded_admitted assessment.strategy) new)
        (by rw [Function.update_self]; exact plan_opens alice 1 le_rfl _) there
        (still alike)
        (there.elim fun trace => new _ trace rfl other member)
        (plan_second there.onSchedule _ ((alike.facts.2.2.1 alice).mpr open_) member) reached
      rw [(reward_published ((there.onSchedule.respond other).run (remaining := 0) (count := 16)
        reached) success)]
      split <;> norm_num
  linarith

/-! ## Bob -/

section
variable {players : Player → (app leaks).Policy} {e f : (app leaks).Execution}

omit [leaks.FiniteSupport] in
/-- What the block after Bob's first response does. -/
theorem first_block (valid : OnSchedule ⟨19, some bob, e⟩) (open_ : bound e alice = none)
    (action : (app leaks).Action)
    (block : f ∈ (run risk players 1 (e.respond (app leaks) bob action)).support) :
    OnSchedule ⟨18, none, f⟩ ∧ bound f alice = none ∧
      bound f bob = result (settled e bob action).config (commit bob) := by
  have after := valid.respond action
  refine ⟨after.run (remaining := 18) (count := 1) block,
    (bound_still (remaining := 18) (count := 1) after block (by decide)).trans ?_, ?_⟩
  · rw [bound, (respond_kept valid.kept valid.quiet bob action).2.2.1]
    exact open_
  · obtain ⟨_, _, settled_, same⟩ := settles (count := 0) valid
      (.inl (by rw [valid.place]; rfl)) action block
    cases (PMF.mem_support_pure_iff _ _).mp same
    rw [bound, settled_]

omit [leaks.FiniteSupport] in
theorem first_split (action : (app leaks).Action) :
    run risk players 19 (e.respond (app leaks) bob action) =
      (run risk players 1 (e.respond (app leaks) bob action)).bind (run risk players 18) :=
  ReactiveApplication.runRounds_add _ _ _ 1 18 _

omit [leaks.FiniteSupport] in
/-- If Bob is not done after its first packet, then a quantity that is at most `-1` if Alice fails,
and never positive, is expected to be at most `-risk`. -/
theorem late_le (positive : 0 < risk.1) (small : risk.1 < 1)
    (valid : OnSchedule ⟨19, some bob, e⟩) (open_ : bound e alice = none)
    {action : (app leaks).Action}
    (late : result (settled e bob action).config (commit bob) = none)
    {score : (app leaks).Execution → ℝ} {size : ℝ} (bounded : ∀ f, |score f| ≤ size)
    (least : ∀ f ∈ (run risk players 19 (e.respond (app leaks) bob action)).support,
      score f ≤ 0 ∧ (shown f alice = some .failure → score f ≤ -1)) :
    expect (run risk players 19 (e.respond (app leaks) bob action)) score ≤ -risk.1 := by
  rw [first_split, expect_bind_tower_bounded _ _ _ bounded]
  refine expect_le_const _ _ (payoffIntegrable_of_bounded (C := size) _ _ fun g =>
    expect_abs_le_of_bounded_on_support fun f _ => bounded f) _ fun middle block => ?_
  obtain ⟨there, mine, theirs⟩ := first_block valid open_ action block
  have onward {f : (app leaks).Execution} (rest : f ∈ (run risk players 18 middle).support) :=
    least f ((run_split 1 18).mpr ⟨middle, block, rest⟩)
  refine (missed_le (low := -1) (high := 0) positive small there (fun who => ?_) bounded
    (fun f rest failed => (onward rest).2 failed) fun f rest => (onward rest).1).trans
      (by linarith)
  cases who
  · exact mine
  · exact theirs.trans late

omit [leaks.FiniteSupport] in
/-- **If Bob is done after its first packet, then Alice publishes a guess**, if it opens and
commits as it should. -/
theorem prompt_answer (admitted : ∀ who, Admitted risk who (players who))
    (opens : Opens risk alice (players alice)) (commits : Commits risk (players alice))
    (legal : Legal risk ⟨19, some bob, e⟩) (open_ : bound e alice = none)
    {action : (app leaks).Action}
    (member : action ∈ (menu leaks).actions bob (e.logs bob) (e.observe (app leaks) bob))
    (done : result (settled e bob action).config (commit bob) ≠ none)
    (reached : f ∈ (run risk players 19 (e.respond (app leaks) bob action)).support) :
    ∃ value, shown f alice = some (.success value) := by
  obtain ⟨middle, block, rest⟩ := (run_split 1 18).mp reached
  obtain ⟨_, mine, theirs⟩ := first_block legal.onSchedule open_ action block
  exact answers admitted opens commits
    ((legal.respond member).run admitted (remaining := 18) (count := 1) block)
    (.inr (by rw [theirs]; exact done)) mine rest

end

variable (risk) in
/-- A policy of Bob tells its bit: as long as Alice has not committed, it commits at once if the bit
is `true`, and not if it is `false`. -/
def Signals (policy : (app leaks).Policy) : Prop :=
  ∀ e action, Legal risk ⟨19, some bob, e⟩ → bound e alice = none →
    action ∈ (policy (e.logs bob) (e.observe (app leaks) bob)).support →
      (result (settled e bob action).config (commit bob) ≠ none ↔
        bitOf e.application.config = true)

/-- **In a sequential equilibrium Bob tells its bit.** -/
theorem equilibrium_signals (positive : 0 < risk.1) (small : risk.1 < 1) (loses : 0 < loss)
    (equilibrium : IsEquilibrium risk leaks loss assessment) :
    Signals risk (decoded risk assessment.strategy bob) := by
  intro e action legal open_ used
  have opens := equilibrium_opens loses (equilibrium.optimal alice)
  have commits := equilibrium_commits loses (equilibrium.optimal alice)
  have admitted := decoded_admitted (risk := risk) assessment.strategy
  have member {f : (app leaks).Execution} (there : Legal risk ⟨19, some bob, f⟩)
      (alike : Alike bob e f) :
      action ∈ (menu leaks).actions bob (f.logs bob) (f.observe (app leaks) bob) :=
    there.elim fun trace => admitted bob _ trace rfl action (by
      change action ∈ (decoded risk assessment.strategy bob (f.logs bob) _).support
      rw [alike.logs, alike.view]
      exact used)
  have still {f : (app leaks).Execution} (alike : Alike bob e f) : bound f alice = none :=
    (alike.facts.2.2.1 alice).mpr open_
  have unborn {f : (app leaks).Execution} (there : Legal risk ⟨19, some bob, f⟩) :
      bound f bob = none := there.onSchedule.unborn bob (by
    change f.environmentRecall.length < 4
    rw [there.onSchedule.place]
    decide)
  have length {f : (app leaks).Execution} (there : Legal risk ⟨19, some bob, f⟩) :
      (f.logs bob).length = 0 := Nat.succ.inj (turn_length there.onSchedule)
  have alice_kept (policy : (app leaks).Policy) :
      Function.update (decoded risk assessment.strategy) bob policy alice =
        decoded risk assessment.strategy alice := Function.update_of_ne (by decide) ..
  have over {players : Player → (app leaks).Policy} {f g : (app leaks).Execution}
      (there : Legal risk ⟨19, some bob, f⟩) (answer : (app leaks).Action)
      (reached : g ∈ (run risk players 19 (f.respond (app leaks) bob answer)).support) :
      OnSchedule ⟨0, none, g⟩ ∧ bitOf g.application.config = bitOf f.application.config :=
    have after := there.onSchedule.respond answer
    ⟨after.run (remaining := 0) (count := 19) reached,
      (bit_stays (remaining := 0) (count := 19) after reached).trans (respond_bit f bob answer)⟩
  constructor
  · intro done
    by_contra other
    have bit : bitOf e.application.config = false := by simpa using other
    have new := plan_admitted (risk := risk) (leaks := leaks) bob 1 fun _ => true
    refine absurd (used_response (equilibrium.optimal bob) legal used new
      (lower := risk.1) (upper := 0)
      (fun f there alike => ?_) fun f there alike silent played => ?_) (not_le.mpr positive)
    · refine expect_le_const _ _ (reward_integrable _ _) _ fun g reached => ?_
      refine (reward_bob_le (over there action reached).1).1 (prompt_answer admitted opens commits
        there (still alike) (member there alike) ?_ reached)
      rw [(alike.settled_eq legal.onSchedule there.onSchedule action).1]
      exact done
    · have quiet : silent = ⟨none⟩ := by
        rw [(PMF.mem_support_pure_iff _ _).mp played, length there]
        rfl
      have less := late_le (risk := risk) (players := Function.update
        (decoded risk assessment.strategy) bob (plan bob 1 fun _ => true)) (action := silent)
        (score := fun g => -reward loss bob g) positive small there.onSchedule (still alike)
        (by rw [quiet]; exact unborn there)
        (fun g => (abs_neg _).le.trans (payoff_bounded ((app leaks).finished g) bob))
        fun g reached => by
          obtain ⟨final, same⟩ := over there silent reached
          have mine := plan_publishes (update_admitted admitted new) le_rfl
            (Function.update_self ..) there (by rwa [Function.update_self]) reached
          have facts := (reward_bob (loss := loss) final mine).2
            (same.trans ((alike.facts.2.2.2 rfl).trans bit))
          exact ⟨neg_nonpos.mpr facts.1, fun failed => (congrArg Neg.neg (facts.2 failed)).le⟩
      rw [expect_neg] at less
      exact neg_le_neg_iff.mp less
  · intro bit late
    have new := plan_admitted (risk := risk) (leaks := leaks) bob 0 fun _ => true
    refine absurd (used_response (equilibrium.optimal bob) legal used new
      (lower := 0) (upper := -risk.1)
      (fun f there alike => ?_) fun f there alike prompt played => ?_) (by linarith)
    · refine late_le (players := decoded risk assessment.strategy) (action := action) positive small
        there.onSchedule (still alike) ?_ (fun g => payoff_bounded ((app leaks).finished g) bob)
        fun g reached => ?_
      · rw [(alike.settled_eq legal.onSchedule there.onSchedule action).1]
        exact late
      · obtain ⟨final, same⟩ := over there action reached
        exact (reward_bob_le final).2 (same.trans ((alike.facts.2.2.2 rfl).trans bit))
    · refine (expect_constant _ _).symm.le.trans (expect_mono (fun g reached => ?_)
        (payoffIntegrable_constant _ (0 : ℝ)) (reward_integrable _ _))
      have sent : prompt = commitAction bob (f.observe (app leaks) bob) true := by
        rw [(PMF.mem_support_pure_iff _ _).mp played, length there]
        rfl
      have admitted' := update_admitted admitted new
      refine ((reward_bob (over there prompt reached).1 (plan_publishes admitted' (Nat.zero_le 1)
        (Function.update_self ..) there (by rwa [Function.update_self]) reached)).1
          (prompt_answer admitted' (by rw [alice_kept]; exact opens)
            (by rw [alice_kept]; exact commits) there (still alike)
            (there.elim fun trace => new _ trace rfl prompt played) ?_ reached)).ge
      rw [sent, settled_commit there.onSchedule.kept there.onSchedule.quiet there.onSchedule.books
        (unborn there) (by rw [clock_eq there.onSchedule]; decide)]
      exact Option.some_ne_none _

end Vegas.Examples.GuessingGame
