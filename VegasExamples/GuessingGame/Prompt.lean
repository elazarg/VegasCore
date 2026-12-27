module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Equilibrium.Subgames
public import VegasExamples.GuessingGame.Equilibrium

@[expose] public section

/-! # Bob commits at once if waiting costs something

Bob's first response is `Vegas.Examples.GuessingGame.Prompt` if it commits to `true`, whatever its
bit is. Without a risk Alice always publishes a guess, so Bob gets nothing in any case, and it does
not mind when to commit. Let it pay a small fee if it is not prompt. Then it is prompt in every
sequential equilibrium (`Vegas.Examples.GuessingGame.fee_prompt`).
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks} {loss fee : ℝ}
  {players : Player → (app leaks).Policy}

/-! ## Alice never fails without a risk -/

/-- Without a risk Alice always publishes a guess, if it plays as in a sequential equilibrium. -/
theorem never_fails (admitted : ∀ who, Admitted safe who (players who))
    (starts : Starts safe (players alice)) (opens : Opens safe alice (players alice))
    (commits : Commits safe (players alice)) {bit : Bool} {f : (app leaks).Execution}
    (reached : f ∈ (run safe players 22 (begin_ leaks bit)).support) :
    ∃ value, shown f alice = some (.success value) := by
  obtain ⟨g, action, turn, _, played, answered, rest⟩ :=
    takes_turn admitted (count := 21) (legal_begin bit) rfl reached
  obtain ⟨middle, block, settled_, rest⟩ := settles (count := 20) turn.onSchedule
    (.inl (by rw [turn.onSchedule.place]; rfl)) action rest
  have there : Legal safe ⟨20, none, middle⟩ :=
    answered.run admitted (remaining := 20) (count := 1) block
  cases first : bound middle alice with
  | some result_ =>
      cases result_ with
      | failure => exact absurd (by rw [← settled_]; exact first) (starts g action turn played)
      | success value =>
          exact ⟨value, publishes admitted opens (count := 11) there first rest⟩
  | none =>
      obtain ⟨later, moved, rest⟩ := (run_split 2 18).mp rest
      exact answers admitted opens commits (there.run admitted (remaining := 18) (count := 2) moved)
        (.inl rfl) ((bound_still (remaining := 18) (count := 2) there.onSchedule moved
          (by decide)).trans first) rest

/-! ## Bob's first response -/

variable (leaks) in
/-- The packet that commits Bob to `true` at its first turn. -/
def promptAction : (app leaks).Action :=
  reactiveBinding deadlines leaks bob (commit bob) .bool (.success true) 0

/-- Bob's first response, if there is one, commits to `true`. -/
def Prompt (e : (app leaks).Execution) : Prop :=
  ∀ entry, (e.logs bob).head? = some entry → entry.action = promptAction leaks

theorem first_entry (entry : (app leaks).PlayerEntry) :
    (app leaks).TurnInvariant (builder risk leaks) (fun _ _ _ => True)
      fun c => (c.execution.logs bob).head? = some entry where
  respond _ who e action first _ := by
    change (e.logs bob).head? = _ at first
    by_cases same : bob = who
    · subst same
      rcases action with ⟨_ | material⟩ <;>
        simp [ReactiveApplication.Execution.respond, List.head?_append, first]
    · change ((e.respond (app leaks) who action).logs bob).head? = _
      rwa [(app leaks).respond_recall_other e who bob same action]
  environment _ e next cmd first _ moved := by
    change (next.logs bob).head? = _
    rw [(app leaks).environmentStep_recall e next cmd moved]
    exact first

/-- If Bob is prompt in the end, then it has been prompt all the time. -/
theorem Prompt.before {count : ℕ} {e f : (app leaks).Execution} (prompt : Prompt f)
    (reached : f ∈ (run risk players count e).support) : Prompt e := fun entry first =>
  prompt entry ((first_entry entry).runRounds players (fun _ _ _ _ => trivial) 0 count e f first
    reached)

/-- Bob is prompt in the end exactly if its first response has been the prompt one. -/
theorem prompt_run {g : (app leaks).Execution} (new : g.logs bob = [])
    (action : (app leaks).Action) {count : ℕ} {f : (app leaks).Execution}
    (reached : f ∈ (run risk players count (g.respond (app leaks) bob action)).support) :
    Prompt f ↔ action = promptAction leaks := by
  obtain ⟨entry, first, same⟩ : ∃ entry,
      ((g.respond (app leaks) bob action).logs bob).head? = some entry ∧ entry.action = action := by
    rcases action with ⟨_ | material⟩ <;>
      simp [ReactiveApplication.Execution.respond, new]
  have kept := (first_entry (risk := risk) entry).runRounds players (fun _ _ _ _ => trivial) 0
    count _ f first reached
  exact ⟨fun prompt => same.symm.trans (prompt entry kept), fun is other known => by
    cases kept.symm.trans known
    exact same.trans is⟩

/-- Every execution goes through Bob's first turn. -/
theorem first_turn (admitted : ∀ who, Admitted risk who (players who)) {bit : Bool} {count : ℕ}
    {f : (app leaks).Execution}
    (reached : f ∈ (run risk players (3 + count) (begin_ leaks bit)).support) :
    ∃ g action, Legal risk ⟨19, some bob, g⟩ ∧ g.logs bob = [] ∧
      action ∈ (players bob (g.logs bob) (g.observe (app leaks) bob)).support ∧
      f ∈ (run risk players count (g.respond (app leaks) bob action)).support := by
  rw [show 3 + count = 2 + (count + 1) by omega] at reached
  obtain ⟨second, moved, rest⟩ := (run_split 2 (count + 1)).mp reached
  have there : Legal risk ⟨20, none, second⟩ :=
    (legal_begin bit).run admitted (remaining := 20) (count := 2) moved
  obtain ⟨g, action, turn, _, played, _, last⟩ := takes_turn admitted there
    (by rw [there.onSchedule.place]; rfl) rest
  exact ⟨g, action, turn, List.length_eq_zero_iff.mp (Nat.succ.inj (turn_length turn.onSchedule)),
    played, last⟩

/-- The client `plan` of Bob is prompt. -/
theorem commit_prompt {g : (app leaks).Execution} (valid : OnSchedule ⟨19, some bob, g⟩)
    (new : g.logs bob = []) :
    commitAction bob (g.observe (app leaks) bob) true = promptAction leaks := by
  obtain ⟨serial, few, chosen⟩ := reactiveFreshSlot_le_recall deadlines leaks g bob
    valid.books.slots
  obtain rfl : serial = 0 := by
    rw [new] at few
    exact Nat.le_zero.mp few
  unfold commitAction
  rw [show reactiveFreshSlot (g.observe (app leaks) bob).application = _ from chosen]
  rfl

/-! ## The fee -/

/-- What Bob has to do in order not to pay. Alice need not do anything. -/
def Heeds (who : Player) (state : (app leaks).ProtocolState) : Prop :=
  who = bob → ∀ control, state = some control → Prompt control.execution

variable (leaks loss fee) in
open Classical in
/-- The payoffs of the ledger if Bob pays a fee when it is not prompt. -/
def charged (who : Player) (state : (app leaks).ProtocolState) : ℝ :=
  payoff leaks loss state who - if Heeds who state then 0 else fee

theorem charged_alice (state : (app leaks).ProtocolState) :
    charged leaks loss fee alice state = payoff leaks loss state alice := by
  have free : Heeds alice state := nofun
  rw [charged, ite_eq_left free, sub_zero]

theorem charged_prompt {f : (app leaks).Execution} (prompt : Prompt f) :
    charged leaks loss fee bob ((app leaks).finished f) = reward loss bob f := by
  have free : Heeds bob ((app leaks).finished f) := fun _ control same => by
    cases same
    exact prompt
  rw [charged, ite_eq_left free, sub_zero]

theorem charged_late {f : (app leaks).Execution} (late : ¬ Prompt f) :
    charged leaks loss fee bob ((app leaks).finished f) = reward loss bob f - fee := by
  have pays : ¬ Heeds bob ((app leaks).finished f) := fun heeds => late (heeds rfl _ rfl)
  rw [charged, ite_eq_right pays]

theorem finish_start (players : Player → (app leaks).Policy) :
    (app leaks).finish (initial leaks) horizon (builder risk leaks) players none =
      ((app leaks).roundsFrom (initial leaks) (builder risk leaks) players horizon).map
        (app leaks).finished :=
  (PMF.map_bind ..).symm

variable [leaks.FiniteSupport]

/-- **If Bob pays a fee when it is not prompt, then it is prompt in every sequential
equilibrium.** -/
theorem fee_prompt (loses : 0 < loss) (positive : 0 < fee)
    {assessment : (model safe leaks).BehavioralAssessment}
    (equilibrium : IsEquilibriumFor safe leaks (charged leaks loss fee) assessment) :
    ∀ f ∈ (execution assessment.strategy).support, Prompt f := by
  let players := decoded safe assessment.strategy
  have admitted := decoded_admitted (risk := safe) assessment.strategy
  have best : Optimal safe leaks loss alice assessment :=
    ⟨charged leaks loss fee, charged_alice, equilibrium⟩
  have starts := equilibrium_starts loses best
  have opens := equilibrium_opens loses best
  have commits := equilibrium_commits loses best
  let client : (app leaks).Policy := plan bob 0 fun _ => true
  have new : Admitted safe bob client := plan_admitted bob 0 fun _ => true
  let others := Function.update players bob client
  have mine : players alice = others alice := (Function.update_of_ne (by decide) ..).symm
  have root := (menu leaks).finish_le_of_subgamePerfect (initial leaks) horizon
    (builder safe leaks) assessment.strategy (fun state who => charged leaks loss fee who state)
    (assessment.isBehavioralSubgamePerfect
      ((menu leaks).decisionRecall (initial leaks) horizon (builder safe leaks))
      ((menu leaks).bounded (initial leaks) horizon (builder safe leaks)) _ equilibrium
      ((menu leaks).informationSite_allNonterminal (initial leaks) horizon (builder safe leaks)))
    _ (InformationModel.initHistory_isSubgameRoot _) bob client new
  change expect ((app leaks).finish _ _ _ others none) _ ≤
    expect ((app leaks).finish _ _ _ players none) _ at root
  rw [finish_start, finish_start, expect_map, expect_map] at root
  have bounded (state : (app leaks).ProtocolState) :
      |charged leaks loss fee bob state| ≤ 1 + |loss| + fee := by
    have most := payoff_bounded (loss := loss) state bob
    unfold charged
    split
    · rw [sub_zero]
      linarith
    · exact (abs_sub ..).trans (by rw [abs_of_pos positive]; linarith)
  have nothing : expect ((app leaks).roundsFrom (initial leaks) (builder safe leaks) others horizon)
      (fun f => charged leaks loss fee bob ((app leaks).finished f)) = 0 := by
    refine (expect_congr_on_support fun f reached => ?_).trans (expect_constant _ 0)
    rw [roundsFrom_eq] at reached
    obtain ⟨bit, _, reached⟩ := (PMF.mem_support_bind_iff ..).mp reached
    have done := (onSchedule_begin bit).run (remaining := 0) (count := 22) reached
    have guess := never_fails (players := others) (update_admitted admitted new)
      (by rw [← mine]; exact starts) (by rw [← mine]; exact opens) (by rw [← mine]; exact commits)
      reached
    obtain ⟨g, action, turn, fresh, played, rest⟩ :=
      first_turn (update_admitted admitted new) (count := 19) reached
    have own := plan_publishes (update_admitted admitted new) (Nat.zero_le 1)
      (Function.update_self ..) turn played rest
    change _ ∈ (Function.update players bob client bob _ _).support at played
    rw [Function.update_self, fresh] at played
    have is := (PMF.mem_support_pure_iff _ _).mp played
    rw [charged_prompt ((prompt_run fresh action rest).mpr
      (is.trans (commit_prompt turn.onSchedule fresh)))]
    exact (reward_bob done own).1 guess
  have least : 0 ≤ expect ((app leaks).roundsFrom (initial leaks) (builder safe leaks) players
      horizon) fun f => charged leaks loss fee bob ((app leaks).finished f) :=
    nothing.symm.trans_le root
  intro f reached
  by_contra late
  refine absurd least (not_le.mpr ?_)
  rw [← expect_constant ((app leaks).roundsFrom (initial leaks) (builder safe leaks) players
    horizon) (0 : ℝ)]
  have each (f) (reached : f ∈ ((app leaks).roundsFrom (initial leaks) (builder safe leaks) players
      horizon).support) : reward loss bob f ≤ 0 := by
    rw [roundsFrom_eq] at reached
    obtain ⟨bit, _, reached⟩ := (PMF.mem_support_bind_iff ..).mp reached
    exact (reward_bob_le ((onSchedule_begin bit).run (remaining := 0) (count := 22) reached)).1
      (never_fails admitted starts opens commits reached)
  refine expect_lt_of_mem_support (payoffIntegrable_of_bounded _ _ fun f => bounded _)
    (payoffIntegrable_constant _ _) (fun f reached => ?_) f reached ?_
  · by_cases prompt : Prompt f
    · rw [charged_prompt prompt]
      exact each f reached
    · rw [charged_late prompt]
      linarith [each f reached]
  · rw [charged_late late]
    linarith [each f reached]

end Vegas.Examples.GuessingGame
