module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Packet.Receipts
public import VegasExamples.GuessingGame.Runs
public import Vegas.Ledger.Builder.Timely

@[expose] public section

/-! # The builder is timely

The ledger of this game meets the timeliness conditions, whatever the players send
(`Vegas.Examples.GuessingGame.timely`), and the deadlines leave room for a turn and a block
(`Vegas.Examples.GuessingGame.meets`). Each player has a turn for its commitment before the clock
moves, and what it sends at that turn gets a receipt in the next block. The packet that the lottery
may leave out is the one that Alice sends a tick later while Bob's commitment is open. The contract
promises nothing about it: by the time the promise would be due, the commitments are over.
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks}

/-- The number of commands after which the owner of an event has had a turn for it. -/
def served (event : graph.EventId) : ℕ :=
  if event.val = 0 then 1 else if event.val = 1 then 3 else if event.val = 2 then 14 else 16

/-- How many ticks an event may be ready before its owner has a turn. -/
def delay (event : graph.EventId) : ℕ := if event.val < 2 then 0 else 2

/-- How many ticks a packet for an event may wait. -/
def allowance (event : graph.EventId) : ℕ := if event.val < 2 then 1 else 0

theorem meets : MeetsDeadlines deadlines delay allowance := by
  intro event _
  obtain ⟨who, rfl | rfl⟩ := event_cases event <;> cases who <;> decide

theorem served_turn {event : graph.EventId} {who : Player} (acting : graph.actor? event = some who)
    {n : ℕ} (position : served event = n + 1) : calendar n = .turn who := by
  obtain ⟨owner, rfl | rfl⟩ := event_cases event
  · obtain rfl := Option.some.inj ((actor_commit owner).symm.trans acting)
    cases owner <;> obtain rfl : n = _ := (Nat.succ.inj position).symm <;> rfl
  · obtain rfl := Option.some.inj ((actor_reveal owner).symm.trans acting)
    cases owner <;> obtain rfl : n = _ := (Nat.succ.inj position).symm <;> rfl

/-- When its owner has the turn for an event, the event is ready. -/
theorem ready_by {c : (app leaks).Control} (valid : OnSchedule c) {event : graph.EventId}
    (near : served event ≤ c.execution.environmentRecall.length + 1)
    (unfinished : event ∉ c.execution.application.config.cut.completed) :
    c.execution.application.config.cut.Ready event := by
  obtain ⟨who, rfl | rfl⟩ := event_cases event
  · exact commit_ready unfinished
  · refine reveal_ready unfinished fun other => result_ne_none.mp (valid.committed other ?_)
    have late : 14 ≤ served (reveal who) := by cases who <;> decide
    have := (firstPacket_le other).2.2.1
    omega

/-- After the turn of a player there is a block for it, or the lottery one tick after the start. -/
theorem after_turn : ∀ slot < 22, ∀ who, calendar slot = .turn who →
    calendar (slot + 1) = .block who ∨
      calendar (slot + 1) = .lottery ∧ who = alice ∧ hour (slot + 1) = 1 := by decide

/-- The lottery cannot leave out this packet: it is not a packet that Alice sent one tick after the
start while Bob's commitment was open. -/
def Assured (who : Player) (entry : (app leaks).PlayerEntry) : Prop :=
  who = alice → entry.beforeView.application.publicView.clock = 1 →
    commit bob ∈ entry.beforeView.application.publicView.observation.completionOrder

variable (risk) in
/-- A packet has a receipt, or it was sent just now and the next command takes it. -/
def Receipted (c : (app leaks).Control) (who : Player) (entry : (app leaks).PlayerEntry)
    (message : Message Player (app leaks).Payload) : Prop :=
  (∃ accepted, (message.id, accepted) ∈ c.execution.receipts) ∨
    c.actor = none ∧ Sure risk who c.execution ∧
      entry.beforeView.application.publicView.clock = c.execution.application.clock ∧
      ∃ (before : (app leaks).Execution) (submission : (app leaks).Submission),
        c.execution = before.respond (app leaks) who ⟨some submission⟩ ∧
          before.network.SerialsBeforeNext ∧ message.id = (who, before.network.nextSerial who)

variable (risk) in
/-- What the ledger has done for the players at each step, whatever they send. -/
structure Supplied (c : (app leaks).Control) : Prop where
  schedule : OnSchedule c
  reachable : ∃ inputs, c.execution.application.Invariant inputs
  activated : ∀ event who, graph.actor? event = some who →
    served event ≤ c.execution.environmentRecall.length → ∀ entered,
      c.execution.application.readySince event = some entered →
        OwnerActivatedSince deadlines leaks c.execution.environmentRecall event who entered
  receipts : ∀ who, ∀ entry ∈ c.execution.logs who, ∀ message, entry.emitted = some message →
    Assured who entry → Receipted risk c who entry message

/-- The next command surely takes a packet that the lottery cannot leave out. -/
theorem assured_sure {remaining : ℕ} {who : Player} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining, some who, e⟩)
    (assured : who = alice → e.application.clock = 1 → bound e bob ≠ none) : Sure risk who e := by
  obtain ⟨slot, position, duty⟩ := valid.acts who rfl
  have budget : remaining + e.environmentRecall.length = 22 := valid.budget
  have clock : e.application.clock = hour e.environmentRecall.length := valid.clock
  change e.environmentRecall.length = slot + 1 at position
  unfold Sure
  rw [position] at clock ⊢
  rcases after_turn slot (by omega) who duty with block | ⟨lottery, owner, one⟩
  · exact .inl block
  · exact .inr ⟨lottery, owner, .inr (assured owner (clock.trans one))⟩

theorem supplied : (app leaks).TurnInvariant (builder risk leaks) (fun _ _ _ => True)
    (Supplied risk) where
  respond remaining who e action valid _ := by
    have past := (app leaks).respond_environmentRecall e who action
    obtain ⟨_, _, config, view⟩ := respond_kept valid.schedule.kept valid.schedule.quiet who action
    refine ⟨valid.schedule.respond action, valid.reachable.imp fun inputs invariant =>
      (reactive_respond_progress deadlines leaks inputs e who action invariant).invariant,
      fun event p acting near entered known => ?_, fun p entry member message emitted assured => ?_⟩
    · change served event ≤ (e.respond (app leaks) who action).environmentRecall.length at near
      change (e.respond (app leaks) who action).application.readySince event = _ at known
      change OwnerActivatedSince deadlines leaks
        (e.respond (app leaks) who action).environmentRecall event p entered
      rw [past] at near ⊢
      exact valid.activated event p acting near entered
        ((congrFun (congrArg PublicView.readySince view) event).symm.trans known)
    · by_cases old : entry ∈ e.logs p
      · rcases valid.receipts p entry old message emitted assured with received | ⟨impossible, _⟩
        · refine .inl ?_
          change ∃ accepted, _ ∈ (e.respond (app leaks) who action).receipts
          rw [(app leaks).respond_receipts]
          exact received
        · cases impossible
      · have same : p = who := by
          by_contra different
          exact old (by rwa [← (app leaks).respond_recall_other e who p different action])
        subst same
        rcases action with ⟨_ | submission⟩
        · change entry ∈ (if p = p then e.logs p ++ [_] else e.logs p) at member
          rw [ite_eq_left rfl, List.mem_append, List.mem_singleton] at member
          rcases member with prior | rfl
          · exact (old prior).elim
          · cases emitted
        · change entry ∈ (if p = p then e.logs p ++ [_] else e.logs p) at member
          rw [ite_eq_left rfl, List.mem_append, List.mem_singleton] at member
          rcases member with prior | rfl
          · exact (old prior).elim
          · cases Option.some.inj emitted
            have sure := assured_sure (risk := risk) valid.schedule fun owner one =>
              ((completed_iff e (commit bob)).2 p).mp (assured owner one)
            exact .inr ⟨rfl, sure.respond valid.schedule _,
              (congrArg PublicView.clock view).symm, e, submission, rfl,
              valid.schedule.books.serials, rfl⟩
  environment remaining e next cmd valid chosen moved := by
    have past := (app leaks).environmentStep_environmentRecall e next cmd moved
    have count : next.environmentRecall.length = e.environmentRecall.length + 1 := by
      rw [past, List.length_append, List.length_singleton]
    obtain ⟨inputs, invariant⟩ := valid.reachable
    have progress := reactive_environment_progress deadlines leaks inputs e next cmd invariant moved
    refine ⟨onSchedule.environment remaining e next cmd valid.schedule chosen moved,
      ⟨inputs, progress.invariant⟩, fun event p acting near entered known => ?_,
      fun p entry member message emitted assured => ?_⟩
    · change served event ≤ next.environmentRecall.length at near
      change next.application.readySince event = some entered at known
      change OwnerActivatedSince deadlines leaks next.environmentRecall event p entered
      have unfinished := ((progress.invariant.readySince_iff event).mp (by rw [known]; rfl)).1.1
      rw [count] at near
      have ready := ready_by valid.schedule near fun done => unfinished (progress.completed done)
      obtain ⟨time, before⟩ := Option.isSome_iff_exists.mp (valid.schedule.kept.live event ready)
      obtain rfl := Option.some.inj
        ((progress.activated event time before unfinished).symm.trans known)
      rw [past]
      rcases near.lt_or_eq with earlier | now
      · obtain ⟨entry, present, facts⟩ := valid.activated event p acting
          (show served event ≤ e.environmentRecall.length by omega) time before
        exact ⟨entry, List.mem_append_left _ present, facts⟩
      · change cmd ∈ (perform risk leaks (calendar e.environmentRecall.length) _).support at chosen
        rw [served_turn acting now] at chosen
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, before,
          (State.publicView_eventReady _ _).mpr ready⟩
    · change entry ∈ next.logs p at member
      rw [(app leaks).environmentStep_recall e next cmd moved] at member
      refine .inl ?_
      rcases valid.receipts p entry member message emitted assured with
        ⟨accepted, received⟩ | ⟨_, sure, _, before, submission, same, serials, identified⟩
      · exact ⟨accepted,
          ((app leaks).environmentStep_receipts_prefix e next cmd moved).subset received⟩
      · change e = _ at same
        change Sure risk p e at sure
        rw [sure.builder_eq] at chosen
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        subst same
        rw [identified]
        exact (app leaks).includeLatest_submit_receipt before next p submission serials moved

theorem supplied_begin (bit : Bool) : Supplied risk ⟨horizon, none, begin_ leaks bit⟩ where
  schedule := onSchedule_begin bit
  reachable := ⟨_, State.initial_invariant _⟩
  activated event _ _ near := by
    change served event ≤ 0 at near
    obtain ⟨who, rfl | rfl⟩ := event_cases event <;> cases who <;> exact absurd near (by decide)
  receipts _ _ member := by cases member

theorem supplied_history {state : (app leaks).ProtocolState}
    (trace : ((app leaks).protocol (initial leaks) horizon (builder risk leaks)).Trace state)
    (c : (app leaks).Control) (same : state = some c) : Supplied risk c := by
  refine supplied.history (initial leaks) horizon (fun start_ supported => ?_) trace c same
  rw [initial_eq] at supported
  obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp supported
  exact supplied_begin bit

/-- The clock tells how many commands there were. -/
theorem hour_late : ∀ n ≤ 22, (0 < hour n → 3 ≤ n) ∧ (2 < hour n → 16 ≤ n) := by decide

/-- **The builder meets the timeliness conditions.** -/
theorem timely : TimelyBuilder deadlines leaks (initial leaks) horizon (builder risk leaks)
    delay allowance where
  reaction c trace event owner entered acting ready activated later := by
    have supplied := supplied_history trace c rfl
    refine supplied.activated event owner acting ?_ entered activated
    have clock : c.execution.application.clock = hour _ := supplied.schedule.clock
    have budget : c.remaining + c.execution.environmentRecall.length = 22 :=
      supplied.schedule.budget
    have late := hour_late c.execution.environmentRecall.length (by omega)
    rw [clock] at later
    obtain ⟨who, rfl | rfl⟩ := event_cases event
    · have small : served (commit who) ≤ 3 := by cases who <;> decide
      exact small.trans (late.1 (by omega))
    · have small : served (reveal who) ≤ 16 := by cases who <;> decide
      have two : delay (reveal who) = 2 := by cases who <;> rfl
      exact small.trans (late.2 (by omega))
  inclusion c trace event owner acting earlier later entry message logs emitted _ _ ready _
      unfinished late := by
    have supplied := supplied_history trace c rfl
    have assured : Assured owner entry := by
      obtain ⟨who, rfl | rfl⟩ := event_cases event
      · intro _ one
        have allowed : allowance (commit who) = 1 := by cases who <;> rfl
        rw [one, allowed] at late
        exact absurd (result_eq_none.mpr unfinished)
          (supplied.schedule.kept.settled late who)
      · exact fun _ _ => ready.2 _ ((mem_reveal_predecessors who _).mpr ⟨bob, rfl⟩)
    rcases supplied.receipts owner entry (by rw [logs]; simp) message emitted assured with
      received | ⟨_, _, now, _⟩
    · exact received
    · omega
  completes c trace stopped := by
    have schedule := (supplied_history trace c rfl).schedule
    obtain ⟨remaining, actor, e⟩ := c
    obtain ⟨rfl, rfl⟩ : remaining = 0 ∧ actor = none := stopped
    exact schedule.terminal

end Vegas.Examples.GuessingGame
