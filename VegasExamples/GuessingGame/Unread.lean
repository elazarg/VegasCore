module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.View.Round
public import VegasExamples.GuessingGame.Nash
public import VegasExamples.GuessingGame.Prompt

@[expose] public section

/-! # Alice cannot read the bit of a prompt Bob

If Bob commits to `true` at its first turn whatever its bit is, then Alice sees the same for both
bits, with the same probabilities, until the lottery is over
(`Vegas.Examples.GuessingGame.prompt_traffic`). So its guess is independent of the bit
(`Vegas.Examples.GuessingGame.prompt_report`), as in the program.
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks} {players : Player → (app leaks).Policy}

/-- All that Alice sees and remembers of an execution, with the network and the log of the
builder. -/
abbrev traffic (e : (app leaks).Execution) : BindingTraffic deadlines leaks :=
  bindingTraffic deadlines leaks alice e

/-- What is the same for both bits: Bob has committed to `true` or not at all, and at its turn it
commits to `true`. -/
structure Uniform (players : Player → (app leaks).Policy) (e : (app leaks).Execution) : Prop where
  bound : bound e bob = none ∨ bound e bob = some (.success true)
  turn : calendar e.environmentRecall.length = .turn bob →
    ∀ sample ∈ ((app leaks).observePending bob (e.observationContext (app leaks))).support,
      let active := e.sampledActivation (app leaks) bob sample
      players bob (active.logs bob) (active.observe (app leaks) bob) = PMF.pure (promptAction leaks)

theorem activate_duty {duty : Duty} {view : (app leaks).EnvironmentView} {who : Player}
    (chosen : .activate who ∈ (perform risk leaks duty view).support) : duty = .turn who := by
  have passive (other : Player) : (.activate who : (app leaks).Command) ≠
      (app leaks).includeLatest other view := fun same => by
    have idle := (includeLatest_passive other view).1
    rw [← same] at idle
    cases idle
  cases duty with
  | turn other =>
      cases (PMF.mem_support_pure_iff _ _).mp chosen
      rfl
  | block other => exact absurd ((PMF.mem_support_pure_iff _ _).mp chosen) (passive other)
  | lottery =>
      unfold perform at chosen
      simp only at chosen
      split at chosen
      · exact absurd ((PMF.mem_support_pure_iff _ _).mp chosen) (passive alice)
      · rcases support_mix_subset _ _ _ _ _ chosen with first | second
        · cases (PMF.mem_support_pure_iff _ _).mp first
        · exact absurd ((PMF.mem_support_pure_iff _ _).mp second) (passive alice)
  | _ => cases (PMF.mem_support_pure_iff _ _).mp chosen

/-- One round looks the same to Alice in two executions that have looked the same so far. -/
theorem round_traffic {left right : (app leaks).Execution} (same : traffic left = traffic right)
    {first second : ℕ} (one : OnSchedule ⟨first, none, left⟩)
    (two : OnSchedule ⟨second, none, right⟩) (mine : Uniform players left)
    (theirs : Uniform players right) :
    (run risk players 1 left).map traffic = (run risk players 1 right).map traffic := by
  have views : left.application.playerView alice = right.application.playerView alice :=
    congrArg (fun value => value.2.2.2.2.1) same
  have agree : bound left bob = bound right bob := by
    have open_ := (view_facts views).2.2.1 (commit bob)
    rcases mine.bound with one | one <;> rcases theirs.bound with two | two
    · rw [one, two]
    · exact absurd (open_.mp one) (by rw [show result _ _ = _ from two]; nofun)
    · exact absurd (open_.mpr two) (by rw [show result _ _ = _ from one]; nofun)
    · rw [one, two]
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have observed := observeEnvironment_eq_of_bindingTraffic alice same
  have single (e : (app leaks).Execution) :
      run risk players 1 e = (app leaks).round (builder risk leaks) players e := PMF.bind_pure _
  rw [single, single]
  refine round_traffic_congr_of_answers (builder risk leaks) players players alice rfl same ?_ ?_
  · intro actor other chosen sample sampled leftActive rightActive activated
    obtain rfl : actor = bob := by
      cases actor
      · exact absurd rfl other
      · rfl
    have duty := activate_duty chosen
    have mine := mine.turn (by rw [environments]; exact duty) sample (by
      rw [ReactiveApplication.Execution.observationContext_congr _ environments observed]
      exact sampled)
    have theirs := theirs.turn duty sample sampled
    change PMF.map _ (PMF.map _ (players bob (leftActive.logs bob) _)) =
      PMF.map _ (PMF.map _ (players bob (rightActive.logs bob) _))
    rw [show players bob (leftActive.logs bob) _ = _ from mine,
      show players bob (rightActive.logs bob) _ = _ from theirs, PMF.pure_map, PMF.pure_map,
      PMF.pure_map, PMF.pure_map]
    refine congrArg PMF.pure (bindingTraffic_respond_other (by decide) activated _ _
      (.inr ⟨_, _, rfl, rfl, ?_⟩))
    have publics : leftActive.application.publicView = rightActive.application.publicView :=
      congrArg (fun value => value.2.2.2.2.2) activated
    refine (reactiveApplication_packet_none ..).trans
      (Eq.trans ?_ (reactiveApplication_packet_none ..).symm)
    rw [publics]
  · intro id message _
    refine handle_playerView_congr left.application right.application alice views
      one.books.binding two.books.binding _ fun event _ _ _ acting other _ action => ?_
    obtain ⟨who, rfl | rfl⟩ := event_cases event
    · exact shownAction_congr_of_binding (output_commit who) _ _ action
    · have owner : who = message.sender := Option.some.inj ((actor_reveal who).symm.trans acting)
      obtain rfl : who = bob := by
        cases who
        · exact absurd owner.symm other
        · rfl
      refine shownAction_congr_of_stored (node_reveal bob) ?_ action
      rw [stored_eq, stored_eq]
      exact agree

/-- A run looks the same to Alice from two executions that have looked the same so far. -/
theorem run_traffic {remaining count : ℕ} {left right : (app leaks).Execution}
    (same : traffic left = traffic right) (one : OnSchedule ⟨remaining + count, none, left⟩)
    (two : OnSchedule ⟨remaining + count, none, right⟩)
    (mine : ∀ k < count, ∀ e ∈ (run risk players k left).support, Uniform players e)
    (theirs : ∀ k < count, ∀ e ∈ (run risk players k right).support, Uniform players e) :
    (run risk players count left).map traffic = (run risk players count right).map traffic := by
  induction count generalizing remaining with
  | zero =>
      change PMF.map _ (PMF.pure left) = PMF.map _ (PMF.pure right)
      rw [PMF.pure_map, PMF.pure_map, same]
  | succ count more =>
      have split (e : (app leaks).Execution) : run risk players (count + 1) e =
          (run risk players count e).bind (run risk players 1) :=
        ReactiveApplication.runRounds_add _ _ _ count 1 _
      rw [show remaining + (count + 1) = remaining + 1 + count by omega] at one two
      have before := more one two (fun k few => mine k (few.trans (Nat.lt_succ_self _)))
        fun k few => theirs k (few.trans (Nat.lt_succ_self _))
      rw [split, split, PMF.map_bind, PMF.map_bind]
      exact bind_eq_of_map_eq _ _ traffic traffic before _ _ fun first here second there alike =>
        round_traffic alike (one.run here) (two.run there)
          (mine count (Nat.lt_succ_self _) first here)
          (theirs count (Nat.lt_succ_self _) second there)

theorem begin_traffic : traffic (begin_ leaks true) = traffic (begin_ leaks false) := by
  have shows (bit : Bool) : traffic (begin_ leaks bit) = (.empty, [], [], [],
      (opened bit).playerView alice, ((opened bit).playerView alice).publicView) := rfl
  rw [shows, shows, opened_view]

section
variable (admitted : ∀ who, Admitted risk who (players who))
  (prompt : ∀ bit, ∀ f ∈ (run risk players 22 (begin_ leaks bit)).support, Prompt f)

include admitted prompt

omit admitted in
theorem prompt_early {bit : Bool} {count : ℕ} (few : count ≤ 22) {e : (app leaks).Execution}
    (reached : e ∈ (run risk players count (begin_ leaks bit)).support) : Prompt e := by
  obtain ⟨f, rest⟩ := (run risk players (22 - count) e).support_nonempty
  refine (prompt bit f ?_).before rest
  have whole := (run_split count (22 - count)).mpr ⟨e, reached, rest⟩
  rwa [Nat.add_sub_cancel' few] at whole

/-- A prompt Bob plays the same for both bits until the lottery is over. -/
theorem prompt_uniform {bit : Bool} {count : ℕ} (few : count < 7) {e : (app leaks).Execution}
    (reached : e ∈ (run risk players count (begin_ leaks bit)).support) : Uniform players e := by
  have valid : OnSchedule ⟨22 - count, none, e⟩ :=
    OnSchedule.run (count := count) (by
      rw [Nat.sub_add_cancel (by omega)]
      exact onSchedule_begin bit) reached
  have place : e.environmentRecall.length = count := by
    rw [valid.place]
    omega
  refine ⟨?_, fun duty sample sampled => ?_⟩
  · by_cases early : count < 4
    · exact .inl (valid.unborn bob (by
        change e.environmentRecall.length < 4
        omega))
    · obtain ⟨rest, rfl⟩ : ∃ rest, count = 3 + (rest + 1) := ⟨count - 4, by omega⟩
      obtain ⟨g, action, turn, new, _, last⟩ := first_turn admitted reached
      have is := (prompt_run new action last).mp (prompt_early prompt (by omega) reached)
      obtain ⟨middle, block, settled_, onward⟩ := settles turn.onSchedule
        (.inl (by rw [turn.onSchedule.place]; rfl)) action last
      refine .inr (stays (remaining := 18 - rest) (count := rest) ?_ onward ?_)
      · rw [Nat.sub_add_cancel (by omega)]
        exact (turn.onSchedule.respond action).run (remaining := 18) (count := 1) block
      · rw [settled_, is, ← commit_prompt turn.onSchedule new]
        exact settled_commit turn.onSchedule.kept turn.onSchedule.quiet turn.onSchedule.books
          (turn.onSchedule.unborn bob (by
            change g.environmentRecall.length < 4
            rw [turn.onSchedule.place]
            decide)) (by rw [clock_eq turn.onSchedule]; decide) true
  · rw [place] at duty
    obtain rfl : count = 2 := by
      have only : ∀ slot < 7, calendar slot = .turn bob → slot = 2 := by decide
      exact only count few duty
    intro active
    have new : active.logs bob = [] := by
      have turns_ := valid.turn bob
      change (e.logs bob).length + 0 = turns bob e.environmentRecall.length at turns_
      rw [place] at turns_
      exact List.length_eq_zero_iff.mp turns_
    refine pmf_eq_pure_of_support_subset_singleton _ _ fun action played => ?_
    refine (prompt_run (risk := risk) (players := players) (count := 0) new action
      ((PMF.mem_support_pure_iff _ _).mpr rfl)).mp (prompt_early prompt (count := 3) (by omega)
        ((run_split 2 1).mpr ⟨e, reached, ?_⟩))
    refine (PMF.mem_support_bind_iff ..).mpr ⟨_, (PMF.mem_support_bind_iff ..).mpr
      ⟨.activate bob, ?_, ?_⟩, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
    · change _ ∈ (perform risk leaks (calendar e.environmentRecall.length) _).support
      rw [place]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    · refine (PMF.mem_support_bind_iff ..).mpr ⟨active, ?_,
        (PMF.mem_support_map_iff ..).mpr ⟨action, played, rfl⟩⟩
      rw [ReactiveApplication.Execution.activation_samples]
      exact (PMF.mem_support_map_iff ..).mpr ⟨sample, sampled, rfl⟩

/-- **Alice sees the same for both bits until the lottery is over**, if Bob is prompt. -/
theorem prompt_traffic : (run risk players 7 (begin_ leaks true)).map traffic =
    (run risk players 7 (begin_ leaks false)).map traffic :=
  run_traffic (remaining := 15) begin_traffic (onSchedule_begin true) (onSchedule_begin false)
    (fun _ few _ => prompt_uniform admitted prompt few)
    fun _ few _ => prompt_uniform admitted prompt few

/-- **The guess of Alice is independent of the bit**, if Bob is prompt and Alice always
publishes. -/
theorem prompt_report
    (publishes : ∀ bit, ∀ f ∈ (run risk players 22 (begin_ leaks bit)).support,
      ∃ value, shown f alice = some (.success value)) :
    ∃ guess, ((app leaks).roundsFrom (initial leaks) (builder risk leaks) players horizon).map
      ledgerReport = blind guess := by
  let told (e : (app leaks).Execution) : Bool := match bound e alice with
    | some (.success value) => value
    | _ => false
  have same : (run risk players 7 (begin_ leaks true)).map told =
      (run risk players 7 (begin_ leaks false)).map told := by
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine bind_eq_of_map_eq _ _ traffic traffic (prompt_traffic admitted prompt) _ _
      fun first _ second _ alike => ?_
    have views : first.application.playerView alice = second.application.playerView alice :=
      congrArg (fun value => value.2.2.2.2.1) alike
    have known : bound first alice = bound second alice := (view_facts views).1
    change PMF.pure (told first) = PMF.pure (told second)
    simp only [told, known]
  have each (bit : Bool) : (run risk players 22 (begin_ leaks bit)).map ledgerReport =
      ((run risk players 7 (begin_ leaks bit)).map told).map fun value =>
        some (bit, .success value) := by
    have split : run risk players 22 (begin_ leaks bit) =
        (run risk players 7 (begin_ leaks bit)).bind (run risk players 15) :=
      ReactiveApplication.runRounds_add _ _ _ 7 15 _
    rw [split, PMF.map_bind, PMF.map_comp, ← PMF.bind_pure_comp]
    refine bind_congr_on_support _ fun middle early => ?_
    refine pmf_eq_pure_of_support_subset_singleton _ _ fun report member => ?_
    obtain ⟨f, rest, rfl⟩ := (PMF.mem_support_map_iff ..).mp member
    have whole := (run_split 7 15).mpr ⟨middle, early, rest⟩
    have valid := (onSchedule_begin bit).run (remaining := 15) (count := 7) early
    have final := (onSchedule_begin bit).run (remaining := 0) (count := 22) whole
    obtain ⟨value, known⟩ := publishes bit f whole
    have committed : bound middle alice = some (.success value) := by
      cases status : bound middle alice with
      | none =>
          have failed := lost valid le_rfl (by rw [status]; exact fun _ => nofun) rest
          cases failed.symm.trans known
      | some result_ =>
          exact (stays (remaining := 0) (count := 15) valid rest status).symm.trans
            (final.kept.faithful alice value known)
    have bit_ : bitOf f.application.config = bit :=
      bit_stays (remaining := 0) (count := 22) (onSchedule_begin bit) whole
    change ledgerReport f = some (bit, .success (told middle))
    simp only [told, committed, ledgerReport, known, bit_, Option.map_some]
  refine ⟨(run risk players 7 (begin_ leaks true)).map told, ?_⟩
  rw [roundsFrom_eq, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun bit => ?_)
  rw [each]
  cases bit
  · rw [same]
  · rfl

end

end Vegas.Examples.GuessingGame
