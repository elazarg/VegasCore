module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveAllocation
public import Interaction.ReactiveReceipts
public import Vegas.Examples.WaitingGame.Phases

@[expose] public section

/-! # The builder is timely

The ledger of this game meets the service contract, whatever the players send
(`Vegas.Examples.WaitingGame.contract`), and the deadlines leave room for a turn and a block
(`Vegas.Examples.WaitingGame.timely`). Each player has a turn before the clock moves, and what it
sends at that turn gets a receipt at once. The contract promises nothing about the packets of the
second turns, so the lottery for the last place is allowed.
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {leaks : Leaks}

/-- A packet of the first turn has a receipt, or the next command is the block that takes it. -/
def Receipted (c : (app leaks).Control) (who : Player)
    (message : Message Player (app leaks).Payload) : Prop :=
  (∃ accepted, (message.id, accepted) ∈ c.execution.receipts) ∨
    c.actor = none ∧ c.execution.environmentRecall.length + 1 = first who ∧
      ∃ (before : (app leaks).Execution) (submission : (app leaks).Submission),
        c.execution = before.respond (app leaks) who ⟨some submission⟩ ∧
          before.network.SerialsBeforeNext ∧ message.id = (who, before.network.nextSerial who)

/-- What the service has done for the players at each step, whatever they send. -/
structure Supplied (c : (app leaks).Control) : Prop where
  schedule : OnSchedule c
  serials : c.execution.network.SerialsBeforeNext
  activated : ∀ who, first who ≤ c.execution.environmentRecall.length + 1 →
    result c.execution.application.config who = none →
      OwnerActivatedSince deadlines leaks c.execution.environmentRecall (reveal who) who 0
  receipts : ∀ who, ∀ entry ∈ c.execution.logs who, ∀ message, entry.emitted = some message →
    entry.beforeView.application.publicView.clock = 0 → Receipted c who message

/-- The block after the first turn of a player takes its latest packet. -/
theorem scheduler_first (e : (app leaks).Execution) (who : Player)
    (position : e.environmentRecall.length + 1 = first who) :
    scheduler leaks e.environmentRecall (e.observeEnvironment (app leaks)) =
      PMF.pure ((app leaks).includeLatest who (e.observeEnvironment (app leaks))) := by
  change command leaks e.environmentRecall.length _ = _
  cases who with
  | false => rw [show e.environmentRecall.length = 1 from Nat.succ.inj position]; rfl
  | true => rw [show e.environmentRecall.length = 3 from Nat.succ.inj position]; rfl

/-- The command before that block activates the player. -/
theorem scheduler_turn (e : (app leaks).Execution) (who : Player)
    (position : e.environmentRecall.length + 2 = first who) :
    scheduler leaks e.environmentRecall (e.observeEnvironment (app leaks)) =
      PMF.pure (.activate who) := by
  change command leaks e.environmentRecall.length _ = _
  cases who with
  | false => rw [show e.environmentRecall.length = 0 from Nat.succ.inj (Nat.succ.inj position)]; rfl
  | true => rw [show e.environmentRecall.length = 2 from Nat.succ.inj (Nat.succ.inj position)]; rfl

/-- A player without a result had none before. -/
theorem none_before {remaining : ℕ} {e next : (app leaks).Execution} {cmd : (app leaks).Command}
    (valid : OnSchedule ⟨remaining + 1, none, e⟩)
    (chosen : cmd ∈ (scheduler leaks e.environmentRecall
      (e.observeEnvironment (app leaks))).support)
    (moved : next ∈ (e.environmentStep (app leaks) cmd).support) {who : Player}
    (open_ : result next.application.config who = none) :
    result e.application.config who = none := by
  cases known : result e.application.config who with
  | none => rfl
  | some value =>
      have after := ((lasting who value).environment remaining e next cmd ⟨valid, known⟩ chosen
        moved).2
      cases open_.symm.trans after

theorem supplied : (app leaks).TurnInvariant (scheduler leaks) (fun _ _ _ => True) Supplied where
  respond remaining who e action valid _ := by
    have past := (app leaks).respond_environmentRecall e who action
    have schedule := onSchedule.respond remaining who e action valid.schedule trivial
    refine ⟨schedule, ((app leaks).serialsBeforeNextInvariant (scheduler leaks)).respond e who
      action valid.serials, fun p near open_ => ?_, fun p entry member message emitted zero => ?_⟩
    · change first p ≤ (e.respond (app leaks) who action).environmentRecall.length + 1 at near
      change result (e.respond (app leaks) who action).application.config p = none at open_
      change OwnerActivatedSince deadlines leaks
        (e.respond (app leaks) who action).environmentRecall (reveal p) p 0
      rw [past] at near ⊢
      rw [(respond_kept valid.schedule.kept who action).2] at open_
      exact valid.activated p near open_
    · by_cases old : entry ∈ e.logs p
      · rcases valid.receipts p entry old message emitted zero with received | ⟨impossible, _⟩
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
            refine .inr ⟨rfl, ?_, e, submission, rfl, valid.serials, rfl⟩
            change (e.respond (app leaks) p ⟨some submission⟩).environmentRecall.length + 1 = _
            rw [past]
            have clock : hour e.environmentRecall.length = 0 := by
              rw [← show e.application.clock = _ from valid.schedule.clock]
              exact zero
            have acts : Acts p e.environmentRecall.length := valid.schedule.acts p rfl
            cases p with
            | false =>
                rcases acts with place | place
                · rw [place]; rfl
                · rw [place] at clock; cases clock
            | true =>
                rcases acts with place | place
                · rw [place]; rfl
                · rw [place] at clock; cases clock
  environment remaining e next cmd valid chosen moved := by
    have past := (app leaks).environmentStep_environmentRecall e next cmd moved
    have count : next.environmentRecall.length = e.environmentRecall.length + 1 := by
      rw [past, List.length_append, List.length_singleton]
    refine ⟨onSchedule.environment remaining e next cmd valid.schedule chosen moved,
      ((app leaks).serialsBeforeNextInvariant (scheduler leaks)).environment e next cmd
        valid.serials chosen moved, fun p near open_ => ?_,
      fun p entry member message emitted zero => ?_⟩
    · have before := none_before valid.schedule chosen moved open_
      change first p ≤ next.environmentRecall.length + 1 at near
      change OwnerActivatedSince deadlines leaks next.environmentRecall (reveal p) p 0
      rw [count] at near
      rw [past]
      by_cases earlier : first p ≤ e.environmentRecall.length + 1
      · obtain ⟨entry, present, facts⟩ := valid.activated p earlier before
        exact ⟨entry, List.mem_append_left _ present, facts⟩
      · have turn := scheduler_turn e p (by omega)
        rw [turn] at chosen
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl,
          valid.schedule.kept.entered p before,
          (State.publicView_eventReady _ _).mpr (Kept.ready before)⟩
    · change entry ∈ next.logs p at member
      rw [(app leaks).environmentStep_recall e next cmd moved] at member
      refine .inl ?_
      rcases valid.receipts p entry member message emitted zero with
        ⟨accepted, received⟩ | ⟨_, position, before, submission, same, serials, identified⟩
      · exact ⟨accepted,
          ((app leaks).environmentStep_receipts_prefix e next cmd moved).subset received⟩
      · change e = _ at same
        rw [scheduler_first e p position] at chosen
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        subst same
        rw [identified]
        exact (app leaks).includeLatest_submit_receipt before next p submission serials moved

theorem supplied_start : Supplied (leaks := leaks)
    ⟨horizon, none, ReactiveApplication.Execution.initial (app leaks) opened⟩ where
  schedule := onSchedule_start
  serials := .empty
  activated who near := by
    change first who ≤ 1 at near
    cases who <;> exact absurd near (by decide)
  receipts _ _ member := by cases member

theorem supplied_history {state : (app leaks).ProtocolState}
    (trace : ((app leaks).protocol (initial leaks) horizon (scheduler leaks)).Trace state)
    (c : (app leaks).Control) (same : state = some c) : Supplied c := by
  refine supplied.history (initial leaks) horizon (fun start_ supported => ?_) trace c same
  obtain ⟨_, drawn, rfl⟩ := mem_serviceInitialDistribution.mp supported
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp drawn
  exact supplied_start

/-- **The builder meets the service contract**: a turn at once, and a block within one tick. -/
theorem contract : AsyncContract deadlines leaks (initial leaks) horizon (scheduler leaks)
    (fun _ => 0) (fun _ => 1) where
  opportunity c trace event owner entered acting ready activated later := by
    have supplied := supplied_history trace c rfl
    obtain ⟨who, rfl⟩ := reveal_surjective event
    obtain rfl := Option.some.inj ((actor_reveal who).symm.trans acting)
    have open_ := (result_eq_none c.execution.application.config who).mpr
      ((State.publicView_eventReady _ _).mp ready).1
    obtain rfl := Option.some.inj ((supplied.schedule.kept.entered who open_).symm.trans activated)
    refine supplied.activated who ?_ open_
    have clock : c.execution.application.clock = hour _ := supplied.schedule.clock
    rw [clock] at later
    have late : 5 ≤ c.execution.environmentRecall.length := by
      by_contra early
      rw [hour, ite_eq_left (by omega)] at later
      exact Nat.lt_irrefl _ later
    cases who
    · exact (show 2 ≤ _ by omega)
    · exact (show 4 ≤ _ by omega)
  inclusion c trace event owner acting earlier later entry message logs emitted _ _ _ _ _ late := by
    have supplied := supplied_history trace c rfl
    have clock : c.execution.application.clock = hour _ := supplied.schedule.clock
    have few : c.execution.application.clock ≤ 2 := by
      rw [clock, hour]
      split
      · exact Nat.zero_le _
      · split <;> decide
    have zero : entry.beforeView.application.publicView.clock = 0 := by
      change entry.beforeView.application.publicView.clock + 1 < _ at late
      omega
    rcases supplied.receipts owner entry (by rw [logs]; simp) message emitted zero with
      received | ⟨_, position, _⟩
    · exact received
    · exfalso
      have near : c.execution.environmentRecall.length ≤ 4 := by
        have small : first owner ≤ 4 := by cases owner <;> decide
        omega
      rw [clock, hour, ite_eq_left near] at late
      exact Nat.not_lt_zero _ late
  completes c trace stopped := by
    have schedule := (supplied_history trace c rfl).schedule
    have finished : c.remaining = 0 := stopped.1
    have budget := schedule.budget
    have last : horizon = 11 := rfl
    refine Finset.eq_univ_iff_forall.mpr fun event => ?_
    obtain ⟨who, rfl⟩ := reveal_surjective event
    by_contra unfinished
    refine schedule.over who ?_ ((result_eq_none _ _).mpr unfinished)
    cases who
    · exact (show 10 ≤ _ by omega)
    · exact (show 11 ≤ _ by omega)

theorem timely : AsyncTimely deadlines (fun _ => 0) (fun _ => 1) := fun _ _ => one_lt_two

end Vegas.Examples.WaitingGame
