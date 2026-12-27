module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.GuessingGame.Runs

@[expose] public section

/-! # When Alice surely publishes

If a player opens its commitments, then what it has committed to is published
(`Vegas.Examples.GuessingGame.publishes`). If Alice also commits at its second turn when it sees
that Bob is done, then it surely publishes a guess after Bob has committed at once
(`Vegas.Examples.GuessingGame.answers`). The clients `plan` have both properties. If Bob does not
commit at once and Alice has not committed either, then Alice fails with probability at least
`risk` (`Vegas.Examples.GuessingGame.missed_le`).
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks} {players : Player → (app leaks).Policy}

/-! ## The clients keep to the menu -/

theorem turns_few : ∀ n ≤ 22, ∀ who, turns who n ≤ 3 := by decide

theorem bit_covered (bit : Bool) : (⟨.bool, bit⟩ : Raw simpleExpr) ∈ bounds.values :=
  Finset.mem_image.mpr ⟨bit, Finset.mem_univ _, rfl⟩

theorem silent_member (who : Player) (past : List (app leaks).PlayerEntry)
    (view : (app leaks).PlayerView) : ⟨none⟩ ∈ (menu leaks).actions who past view :=
  (ReactiveApplication.ResponseMenu.fromSubmissions_mem ..).mpr trivial

theorem packet_member (who : Player) (past : List (app leaks).PlayerEntry)
    (view : (app leaks).PlayerView) (material : (app leaks).Submission)
    (allowed : (bounds.AllowsPacket material.prepared.packet ∧
      bounds.AllowsOpening material.prepared.opening) ∧ bounds.AllowsCertificate
        (ReactiveApplication.ResponseMenu.knownPackets past view) material.certificate) :
    ⟨some material⟩ ∈ (menu leaks).actions who past view := by
  rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
  change material ∈ bounds.submissions (ReactiveApplication.ResponseMenu.knownPackets past view)
  rw [MessageBounds.submissions_mem]
  exact allowed

theorem commit_member {remaining : ℕ} {who : Player} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining, some who, e⟩) (bit : Bool) :
    commitAction who (e.observe (app leaks) who) bit ∈
      (menu leaks).actions who (e.logs who) (e.observe (app leaks) who) := by
  obtain ⟨serial, few, chosen⟩ := reactiveFreshSlot_le_recall deadlines leaks e who
    valid.books.slots
  have turn : (e.logs who).length + 1 = turns who e.environmentRecall.length := by
    simpa using valid.turn who
  have few' := turns_few e.environmentRecall.length (by rw [valid.place]; omega) who
  have allowed : serial < 22 := by omega
  unfold commitAction
  rw [show reactiveFreshSlot (e.observe (app leaks) who).application = _ from chosen]
  exact packet_member _ _ _ _ ⟨⟨allowed, bit_covered bit⟩, trivial⟩

theorem open_member {remaining : ℕ} {who : Player} {e : (app leaks).Execution}
    (legal : Legal risk ⟨remaining, some who, e⟩) :
    openAction who (e.observe (app leaks) who) ∈
      (menu leaks).actions who (e.logs who) (e.observe (app leaks) who) := by
  unfold openAction
  split
  · next handle bit installed _ =>
      have allowed : bounds.AllowsHandle handle := legal.handles _ handle installed
      exact packet_member _ _ _ _
        ⟨⟨⟨allowed, bit_covered bit⟩, trivial⟩, allowed, bit_covered bit⟩
  · exact silent_member ..

theorem plan_admitted (who : Player) (start : ℕ) (guess : (app leaks).PlayerView → Bool) :
    Admitted risk who (plan who start guess) := by
  rintro ⟨remaining, actor, e⟩ trace acts action supported
  cases acts
  have legal : Legal risk ⟨remaining, some who, e⟩ := ⟨trace⟩
  rw [(PMF.mem_support_pure_iff _ _).mp supported]
  by_cases first : (e.logs who).length < start
  · rw [ite_eq_left first]
    exact silent_member ..
  · rw [ite_eq_right first]
    by_cases now : (e.logs who).length = start
    · rw [ite_eq_left now]
      exact commit_member legal.onSchedule _
    · rw [ite_eq_right now]
      exact open_member legal

theorem update_admitted (admitted : ∀ who, Admitted risk who (players who)) {who : Player}
    {policy : (app leaks).Policy} (new : Admitted risk who policy) (p : Player) :
    Admitted risk p (Function.update players who policy p) := by
  by_cases same : p = who
  · subst same
    rwa [Function.update_self]
  · rw [Function.update_of_ne same]
    exact admitted p

/-! ## What a client has to do -/

/-- The number of commands after the block for the last turn of a player. -/
def afterwards : Player → ℕ
  | false => 7
  | true => 5

variable (risk) in
/-- A policy of a player opens a commitment at the last turn. -/
def Opens (who : Player) (policy : (app leaks).Policy) : Prop :=
  ∀ e value action, Legal risk ⟨afterwards who + 1, some who, e⟩ →
    bound e who = some (.success value) → shown e who = none →
      action ∈ (policy (e.logs who) (e.observe (app leaks) who)).support →
        ∃ opened, result (settled e who action).config (reveal who) = some (.success opened)

variable (risk) in
/-- A policy of Alice does not fail at the first turn. It may wait. -/
def Starts (policy : (app leaks).Policy) : Prop :=
  ∀ e action, Legal risk ⟨21, some alice, e⟩ →
    action ∈ (policy (e.logs alice) (e.observe (app leaks) alice)).support →
      result (settled e alice action).config (commit alice) ≠ some .failure

variable (risk) in
/-- A policy of Alice commits to a guess at the second turn, if it has not committed and the lottery
surely takes the packet. -/
def Commits (policy : (app leaks).Policy) : Prop :=
  ∀ e action, Legal risk ⟨16, some alice, e⟩ → bound e alice = none → Secured risk e →
    action ∈ (policy (e.logs alice) (e.observe (app leaks) alice)).support →
      ∃ value, result (settled e alice action).config (commit alice) = some (.success value)

theorem turn_length {remaining : ℕ} {who : Player} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining, some who, e⟩) :
    (e.logs who).length + 1 = turns who (22 - remaining) := by
  rw [← valid.place]
  simpa using valid.turn who

theorem clock_eq {remaining : ℕ} {who : Player} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining, some who, e⟩) :
    e.application.clock = hour (22 - remaining) := by
  rw [← valid.place]
  exact valid.clock

/-- What the client `plan` does at the last turn. -/
theorem open_turn {who : Player} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨afterwards who + 1, some who, e⟩) {value : Bool}
    (known : bound e who = some (.success value)) (open_ : shown e who = none) :
    result (settled e who (openAction who (e.observe (app leaks) who))).config
      (reveal who) = some (.success value) := by
  refine settled_open valid.kept valid.quiet valid.books known (fun p => valid.committed p ?_) open_
    ?_
  · change bindingPacket p ≤ e.environmentRecall.length
    rw [valid.place]
    cases p <;> cases who <;> decide
  · rw [clock_eq valid]
    cases who <;> decide

theorem plan_opens (who : Player) (start : ℕ) (early : start ≤ 1)
    (guess : (app leaks).PlayerView → Bool) : Opens risk who (plan who start guess) := by
  intro e value action legal known open_ supported
  have length : (e.logs who).length + 1 = 3 := by
    rw [turn_length legal.onSchedule]
    cases who <;> rfl
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨value, open_turn legal.onSchedule known open_⟩

/-- What the client `plan` does at Alice's second turn. -/
theorem plan_second {e : (app leaks).Execution} (valid : OnSchedule ⟨16, some alice, e⟩)
    (guess : (app leaks).PlayerView → Bool) (open_ : bound e alice = none)
    {action : (app leaks).Action} (supported : action ∈
      (plan alice 1 guess (e.logs alice) (e.observe (app leaks) alice)).support) :
    result (settled e alice action).config (commit alice) =
      some (.success (guess (e.observe (app leaks) alice))) := by
  have length : (e.logs alice).length + 1 = 2 := turn_length valid
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  exact settled_commit valid.kept valid.quiet valid.books open_ (by
    rw [clock_eq valid]
    decide) _

theorem plan_commits (guess : (app leaks).PlayerView → Bool) :
    Commits risk (plan alice 1 guess) := fun _ _ legal open_ _ supported =>
  ⟨_, plan_second legal.onSchedule guess open_ supported⟩

/-! ## What is published -/

section
variable (admitted : ∀ who, Admitted risk who (players who))

include admitted

/-- **What a player has committed to is published**, if the player opens its commitments. -/
theorem publishes {who : Player} (opens : Opens risk who (players who)) {count : ℕ}
    {e f : (app leaks).Execution} (legal : Legal risk ⟨afterwards who + 2 + count, none, e⟩)
    {value : Bool} (known : bound e who = some (.success value))
    (reached : f ∈ (run risk players (count + (afterwards who + 2)) e).support) :
    shown f who = some (.success value) := by
  obtain ⟨last, moved, continued⟩ := (run_split count (afterwards who + 2)).mp reached
  have there := legal.run admitted moved
  have valid := there.onSchedule
  have still : bound last who = some (.success value) := stays legal.onSchedule moved known
  cases status : shown last who with
  | some result_ =>
      cases result_ with
      | failure =>
          have failed := valid.early who (by
            change last.environmentRecall.length < lastPacket who
            rw [valid.place]
            cases who <;> decide) status
          cases failed.symm.trans still
      | success other =>
          obtain rfl : other = value := by
            simpa using (valid.kept.faithful who other status).symm.trans still
          exact stays (remaining := 0) (count := afterwards who + 2) (by rwa [Nat.zero_add])
            continued status
  | none =>
      obtain ⟨g, action, turn, same, played, _, continued⟩ := takes_turn admitted (who := who)
        (count := afterwards who + 1) there (by rw [valid.place]; cases who <;> rfl) continued
      have committed : bound g who = some (.success value) := by rw [bound, same]; exact still
      obtain ⟨other, success⟩ := opens g value action turn committed
        (by rw [shown, same]; exact status) played
      obtain ⟨middle, block, settled_, continued⟩ := settles (who := who)
        (count := afterwards who) turn.onSchedule
        (.inl (by rw [turn.onSchedule.place]; cases who <;> rfl)) action continued
      have after := turn.onSchedule.respond action
      have now : shown middle who = some (.success other) := by
        rw [shown, settled_]
        exact success
      have bound_ : bound middle who = some (.success value) :=
        stays (remaining := afterwards who) (count := 1) after block (by
          rw [(respond_kept turn.onSchedule.kept turn.onSchedule.quiet who action).2.2.1]
          exact committed)
      have valid' : OnSchedule ⟨afterwards who, none, middle⟩ := after.run (count := 1) block
      obtain rfl : other = value := by
        simpa using (valid'.kept.faithful who other now).symm.trans bound_
      exact stays (remaining := 0) (count := afterwards who) (by rwa [Nat.zero_add]) continued now

/-! ## Alice -/

section
variable (opens : Opens risk alice (players alice))

include opens

/-- A response of Alice at the second turn that commits to a guess is published, if a block surely
takes it. -/
theorem publishes_second {e f : (app leaks).Execution} (legal : Legal risk ⟨16, some alice, e⟩)
    (secured : Secured risk e) {action : (app leaks).Action}
    (member : action ∈ (menu leaks).actions alice (e.logs alice) (e.observe (app leaks) alice))
    {value : Bool}
    (known : result (settled e alice action).config (commit alice) = some (.success value))
    (reached : f ∈ (run risk players 16 (e.respond (app leaks) alice action)).support) :
    shown f alice = some (.success value) := by
  obtain ⟨middle, block, settled_, rest⟩ := settles (count := 15) legal.onSchedule
    (.inr ⟨by rw [legal.onSchedule.place]; rfl, rfl, secured⟩) action reached
  exact publishes admitted opens (count := 6)
    ((legal.respond member).run admitted (remaining := 15) (count := 1) block)
    (by rw [bound, settled_]; exact known) rest

omit opens in
/-- Alice's second turn, if it has not committed before. -/
theorem second_turn {e f : (app leaks).Execution} (legal : Legal risk ⟨18, none, e⟩)
    (open_ : bound e alice = none) (reached : f ∈ (run risk players 2 e).support) :
    ∃ g action, f = g.respond (app leaks) alice action ∧ Legal risk ⟨16, some alice, g⟩ ∧
      bound g alice = none ∧ bound g bob = bound e bob ∧
      action ∈ (players alice (g.logs alice) (g.observe (app leaks) alice)).support ∧
      action ∈ (menu leaks).actions alice (g.logs alice) (g.observe (app leaks) alice) := by
  obtain ⟨second, moved, rest⟩ := (run_split 1 1).mp reached
  have there : Legal risk ⟨17, none, second⟩ := legal.run admitted moved
  obtain ⟨g, action, turn, same, played, _, last⟩ := takes_turn admitted (count := 0) there
    (by rw [there.onSchedule.place]; rfl) rest
  cases (PMF.mem_support_pure_iff _ _).mp last
  refine ⟨g, action, rfl, turn, ?_, ?_, played,
    turn.elim fun trace => admitted alice _ trace rfl action played⟩ <;> rw [bound, same]
  · exact (bound_still (remaining := 17) (count := 1) legal.onSchedule moved (by decide)).trans
      open_
  · exact bound_still (remaining := 17) (count := 1) legal.onSchedule moved (by decide)

/-- **Alice publishes a guess if the lottery surely takes its packet**, for instance after Bob has
committed at once. -/
theorem answers (commits : Commits risk (players alice)) {e f : (app leaks).Execution}
    (legal : Legal risk ⟨18, none, e⟩) (secured : Secured risk e)
    (open_ : bound e alice = none) (reached : f ∈ (run risk players 18 e).support) :
    ∃ value, shown f alice = some (.success value) := by
  obtain ⟨_, moved, rest⟩ := (run_split 2 16).mp reached
  obtain ⟨g, action, rfl, turn, mine, theirs, played, member⟩ :=
    second_turn admitted legal open_ moved
  have still : Secured risk g := secured.imp_right fun done => by rwa [theirs]
  obtain ⟨value, success⟩ := commits g action turn mine still played
  exact ⟨value, publishes_second admitted opens turn still member success rest⟩

end

/-! ## Bob -/

/-- **The client `plan` of Bob publishes** if it commits at the first or at the second turn. -/
theorem plan_publishes {start : ℕ} (early : start ≤ 1) {guess : (app leaks).PlayerView → Bool}
    (client : players bob = plan bob start guess) {e f : (app leaks).Execution}
    (legal : Legal risk ⟨19, some bob, e⟩) {action : (app leaks).Action}
    (played : action ∈ (players bob (e.logs bob) (e.observe (app leaks) bob)).support)
    (reached : f ∈ (run risk players 19 (e.respond (app leaks) bob action)).support) :
    ∃ value, shown f bob = some (.success value) := by
  have opens : Opens risk bob (players bob) := by rw [client]; exact plan_opens bob start early _
  have open_ : bound e bob = none := legal.onSchedule.unborn bob (by
    change e.environmentRecall.length < 4
    rw [legal.onSchedule.place]
    decide)
  have length : (e.logs bob).length = 0 := Nat.succ.inj (turn_length legal.onSchedule)
  have member := legal.elim fun trace => admitted bob _ trace rfl action played
  obtain ⟨middle, block, settled_, continued⟩ := settles (count := 18) legal.onSchedule
    (.inl (by rw [legal.onSchedule.place]; rfl)) action reached
  have there : Legal risk ⟨18, none, middle⟩ :=
    (legal.respond member).run admitted (remaining := 18) (count := 1) block
  rw [client] at played
  have answer := (PMF.mem_support_pure_iff _ _).mp played
  rw [length] at answer
  obtain rfl | rfl : start = 0 ∨ start = 1 := by omega
  · refine ⟨guess (e.observe (app leaks) bob),
      publishes admitted opens (count := 11) there ?_ continued⟩
    rw [bound, settled_, answer]
    exact settled_commit legal.onSchedule.kept legal.onSchedule.quiet legal.onSchedule.books open_
      (by rw [clock_eq legal.onSchedule]; decide) _
  · have quiet : action = ⟨none⟩ := answer
    subst quiet
    have none_ : bound middle bob = none := by rw [bound, settled_]; exact open_
    obtain ⟨second, moved, continued⟩ := (run_split 3 15).mp continued
    have valid := there.run admitted (remaining := 15) (count := 3) moved
    have none_ : bound second bob = none :=
      (bound_still (remaining := 15) (count := 3) there.onSchedule moved (by decide)).trans none_
    obtain ⟨g, answer, turn, same, played, valid, continued⟩ := takes_turn admitted (count := 14)
      valid (by rw [valid.onSchedule.place]; rfl) continued
    have length : (g.logs bob).length = 1 := Nat.succ.inj (turn_length turn.onSchedule)
    obtain ⟨last, block, settled_, continued⟩ := settles (count := 13) turn.onSchedule
      (.inl (by rw [turn.onSchedule.place]; rfl)) answer continued
    refine ⟨guess (g.observe (app leaks) bob), publishes admitted opens (count := 6)
      (valid.run admitted (remaining := 13) (count := 1) block) ?_ continued⟩
    rw [client] at played
    rw [bound, settled_, (PMF.mem_support_pure_iff _ _).mp played, length]
    exact settled_commit turn.onSchedule.kept turn.onSchedule.quiet turn.onSchedule.books
      (by rw [same]; exact none_) (by rw [clock_eq turn.onSchedule]; decide) _

end

/-! ## What Alice misses -/

/-- **If neither player has committed at once, Alice fails with probability at least `risk`.** So a
quantity that is at most `low` if Alice fails, and at most `high` in any case, is expected to be at
most their mixture. -/
theorem missed_le (positive : 0 < risk.1) (small : risk.1 < 1) {e : (app leaks).Execution}
    (valid : OnSchedule ⟨18, none, e⟩) (open_ : ∀ who, bound e who = none)
    {score : (app leaks).Execution → ℝ} {size low high : ℝ} (bounded : ∀ f, |score f| ≤ size)
    (fails : ∀ f ∈ (run risk players 18 e).support, shown f alice = some .failure → score f ≤ low)
    (any : ∀ f ∈ (run risk players 18 e).support, score f ≤ high) :
    expect (run risk players 18 e) score ≤ risk.1 * low + (1 - risk.1) * high := by
  have split : run risk players 18 e = (run risk players 2 e).bind (run risk players 16) :=
    ReactiveApplication.runRounds_add _ _ _ 2 16 e
  rw [split, expect_bind_tower_bounded _ _ _ bounded]
  refine expect_le_const _ _ (payoffIntegrable_of_bounded (C := size) _ _ fun g =>
    expect_abs_le_of_bounded_on_support fun f _ => bounded f) _ fun g moved => ?_
  have there : OnSchedule ⟨16, none, g⟩ := valid.run (count := 2) moved
  have still (who : Player) : bound g who = none :=
    (bound_still (remaining := 16) (count := 2) valid moved (by cases who <;> decide)).trans
      (open_ who)
  have onward {middle f : (app leaks).Execution} (first : middle ∈ (run risk players 1 g).support)
      (rest : f ∈ (run risk players 15 middle).support) : f ∈ (run risk players 18 e).support :=
    (run_split 2 16).mpr ⟨g, moved, (run_split 1 15).mpr ⟨middle, first, rest⟩⟩
  refine lottery_le positive small there (still bob) bounded (fun middle first same f rest => ?_)
    fun middle first _ f rest => any f (onward first rest)
  refine fails f (onward first rest) (lost (there.run (remaining := 15) (count := 1) first) le_rfl
    (fun value known => ?_) rest)
  rw [bound, same] at known
  cases (still alice).symm.trans known

end Vegas.Examples.GuessingGame
