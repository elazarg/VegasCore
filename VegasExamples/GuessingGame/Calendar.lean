module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Packet.Allocation
public import Interaction.Recall.Basic
public import Interaction.Recall.ResponseAccounting
public import Interaction.Recall.SubmissionSerial
public import Interaction.Menu.TurnInvariant
public import VegasExamples.GuessingGame.Results
public import Vegas.Ledger.Response.CandidateBudget
public import Vegas.Ledger.Builder.Progress

@[expose] public section

/-! # What is known at each step of the calendar

The builder follows a fixed calendar, so the number of its commands so far tells the clock, the
number of turns that each player has had, and which events are over. It also tells how many packets
of a player can wait. All this holds whatever the players send
(`Vegas.Examples.GuessingGame.onSchedule`).
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks}

/-- How many turns a player has had after a number of commands. -/
def turns (who : Player) (n : ℕ) : ℕ := (List.range n).countP fun slot => calendar slot = .turn who

/-- The clock after a number of commands. -/
def hour (n : ℕ) : ℕ := (List.range n).countP fun slot => calendar slot = .tick

/-- The position right after an activation of a player. -/
def Acts (who : Player) (n : ℕ) : Prop := ∃ slot, n = slot + 1 ∧ calendar slot = .turn who

/-- The duties that may take a packet of a player. -/
def Duty.Takes (duty : Duty) (who : Player) : Prop :=
  duty = .block who ∨ duty = .lottery ∧ who = alice

instance (duty : Duty) (who : Player) : Decidable (duty.Takes who) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The number of commands after which a commitment is over. -/
def bindingPacket : Player → ℕ
  | false => 11
  | true => 12

/-- The number of commands after which a reveal is over. -/
def lastPacket : Player → ℕ
  | false => 21
  | true => 22

/-- The number of commands before which a player cannot have committed. -/
def firstPacket : Player → ℕ
  | false => 2
  | true => 4

/-- How many packets of a player can wait after a number of commands, if the player is not about
to respond. -/
def room : Player → ℕ → ℕ
  | false, n => if n = 1 ∨ 6 ≤ n ∧ n ≤ 12 ∨ n = 14 then 1 else 0
  | true, n => if n = 3 ∨ n = 8 ∨ n = 16 then 1 else 0

/-! ## The calendar in numbers -/

theorem turns_succ (who : Player) (n : ℕ) :
    turns who (n + 1) = turns who n + if calendar n = .turn who then 1 else 0 := by
  simp [turns, List.range_succ, List.countP_append, List.countP_singleton]

theorem hour_succ (n : ℕ) : hour (n + 1) = hour n + if calendar n = .tick then 1 else 0 := by
  simp [hour, List.range_succ, List.countP_append, List.countP_singleton]

theorem hour_le_two : ∀ n ≤ 17, hour n ≤ 2 := by decide

/-- A packet of a player is taken in time. -/
theorem takes_in_time : ∀ n < 22, ∀ who, (calendar n).Takes who →
    n ≤ 16 ∧ firstPacket who ≤ n + 1 := by decide

theorem tick_late : ∀ n < 22, calendar n = .tick → 2 < hour n + 1 → 12 ≤ n := by decide

theorem firstPacket_le : ∀ who, firstPacket who ≤ 4 ∧ 11 ≤ bindingPacket who ∧ bindingPacket who ≤
    12 ∧ 21 ≤ lastPacket who ∧ lastPacket who ≤ 22 := by decide

theorem room_turn : ∀ n < 22, ∀ who, calendar n = .turn who → room who n = 0 ∧
    room who (n + 1) = 1 := by decide

theorem room_block : ∀ n < 22, ∀ who, calendar n = .block who → room who n = 1 ∧
    room who (n + 1) = 0 := by decide

theorem room_other : ∀ n < 22, ∀ who, calendar n ≠ .block who → room who n ≤ room who (n + 1) := by
  decide

theorem closing_event : ∀ n < 22, ∀ event, calendar n = .close event →
    (∃ who, event = commit who ∧ bindingPacket who = n + 1 ∧ hour n = 2) ∨
      ∃ who, event = reveal who ∧ lastPacket who = n + 1 ∧ hour n = 5 ∧ 12 ≤ n := by
  intro n inside event duty
  interval_cases n
  case «10» | «11» | «20» | «21» => cases duty; first
    | exact .inl ⟨false, rfl, rfl, by decide⟩
    | exact .inl ⟨true, rfl, rfl, by decide⟩
    | exact .inr ⟨false, rfl, rfl, by decide, by decide⟩
    | exact .inr ⟨true, rfl, rfl, by decide, by decide⟩
  all_goals cases duty

theorem binding_closed : ∀ n < 22, ∀ who, bindingPacket who = n + 1 →
    calendar n = .close (commit who) := by
  intro n inside who same
  cases who <;> obtain rfl : n = _ := (Nat.succ.inj same).symm <;> rfl

theorem reveal_closed : ∀ n < 22, ∀ who, lastPacket who = n + 1 →
    calendar n = .close (reveal who) := by
  intro n inside who same
  cases who <;> obtain rfl : n = _ := (Nat.succ.inj same).symm <;> rfl

/-! ## The results of the two events of a player -/

/-- What the contract has recorded for the commitment of a player. -/
abbrev bound (e : (app leaks).Execution) (who : Player) : Option (PublicationResult Bool) :=
  result e.application.config (commit who)

/-- What the contract has recorded for the reveal of a player. -/
abbrev shown (e : (app leaks).Execution) (who : Player) : Option (PublicationResult Bool) :=
  result e.application.config (reveal who)

/-- Facts about the network and the tables of the contract that hold on every ledger. -/
structure Books (e : (app leaks).Execution) : Prop where
  binding : e.application.BindingInvariant
  slots : CandidateRecall deadlines leaks e
  issued : e.Provenance (app leaks)
  inputs : e.InputRecall (app leaks)
  serial : e.SerialRecall (app leaks)
  serials : e.network.SerialsBeforeNext

theorem Books.respond {e : (app leaks).Execution} (books : Books e) (who : Player)
    (action : (app leaks).Action) : Books (e.respond (app leaks) who action) where
  binding := (reactiveBindingInvariant deadlines leaks).respond e who action books.binding
  slots := candidateRecall_respond deadlines leaks e who action books.slots
  issued := (app leaks).respond_provenance e who action books.issued
  inputs := (app leaks).respond_inputRecall e who action books.inputs
  serial := (app leaks).respond_serialRecall e who action books.serial
  serials := ((app leaks).serialsBeforeNextInvariant fun _ _ => PMF.pure .wait).respond e who action
    books.serials

theorem Books.environment {e next : (app leaks).Execution} (books : Books e)
    {cmd : (app leaks).Command} (moved : next ∈ (e.environmentStep (app leaks) cmd).support) :
    Books next where
  binding := (reactiveBindingInvariant deadlines leaks).environmentStep e next cmd books.binding
    moved
  slots := candidateRecall_environment deadlines leaks e next cmd books.slots books.issued moved
  issued := (app leaks).environment_provenance e next cmd books.issued moved
  inputs := (app leaks).environment_inputRecall e next cmd books.inputs moved
  serial := (app leaks).environment_serialRecall e next cmd books.serial moved
  serials := by
    apply (app leaks).environmentStep_cases e next cmd moved
      (predicate := fun _ next => next.network.SerialsBeforeNext)
    · exact books.serials
    · exact fun who selected _ => books.serials.learn who selected
    · intro id
      change (e.includePending (app leaks) id).network.SerialsBeforeNext
      rw [(app leaks).includePending_network]
      exact books.serials.includePending id
    · exact fun _ _ _ => books.serials

/-- What holds at each step, whatever the players send. -/
structure OnSchedule (c : (app leaks).Control) : Prop where
  budget : c.remaining + c.execution.environmentRecall.length = horizon
  kept : Kept c.execution.application
  quiet : Quiet c.execution.application
  books : Books c.execution
  clock : c.execution.application.clock = hour c.execution.environmentRecall.length
  turn : ∀ who, (c.execution.logs who).length + (if c.actor = some who then 1 else 0) =
    turns who c.execution.environmentRecall.length
  acts : ∀ who, c.actor = some who → Acts who c.execution.environmentRecall.length
  waiting : ∀ who, c.execution.network.waiting who ≤
    if c.actor = some who then 0 else room who c.execution.environmentRecall.length
  unborn : ∀ who, c.execution.environmentRecall.length < firstPacket who →
    bound c.execution who = none
  committed : ∀ who, bindingPacket who ≤ c.execution.environmentRecall.length →
    bound c.execution who ≠ none
  revealed : ∀ who, lastPacket who ≤ c.execution.environmentRecall.length →
    shown c.execution who ≠ none
  early : ∀ who, c.execution.environmentRecall.length < lastPacket who →
    shown c.execution who = some .failure → bound c.execution who = some .failure

/-! ## The steps -/

theorem respond_kept {e : (app leaks).Execution} (kept : Kept e.application)
    (quiet : Quiet e.application) (who : Player) (action : (app leaks).Action) :
    Kept (e.respond (app leaks) who action).application ∧
      Quiet (e.respond (app leaks) who action).application ∧
      (e.respond (app leaks) who action).application.config = e.application.config ∧
      (e.respond (app leaks) who action).application.publicView = e.application.publicView := by
  rcases action with ⟨_ | material⟩
  · exact ⟨kept, quiet, rfl, rfl⟩
  · exact submit_result kept quiet who material

theorem respond_logs_length (e : (app leaks).Execution) (who other : Player)
    (action : (app leaks).Action) :
    ((e.respond (app leaks) who action).logs other).length =
      (e.logs other).length + if other = who then 1 else 0 := by
  rcases action with ⟨_ | material⟩ <;>
    by_cases same : other = who <;>
      simp [ReactiveApplication.Execution.respond, same]

/-- What a step of the builder does to the results. -/
inductive Changes (duty : Duty) (e next : (app leaks).Execution) : Prop
  | idle (same : next.application.config = e.application.config)
      (over : ∀ event, duty = .close event → result e.application.config event ≠ none)
  | packet (message : Message Player (app leaks).Payload) (event : graph.EventId)
      (value : PublicationResult Bool) (waiting : message ∈ e.network.pending)
      (takes : duty.Takes message.sender)
      (effect : Effect e.application message.sender message.payload.packet event value)
      (open_ : result e.application.config event = none)
      (update : Drained (Function.update (result e.application.config) event (some value))
        (result next.application.config))
  | expiry (event : graph.EventId) (close : duty = .close event)
      (open_ : result e.application.config event = none)
      (update : Drained (Function.update (result e.application.config) event (some .failure))
        (result next.application.config))

theorem include_changes {duty : Duty} {e : (app leaks).Execution} (kept : Kept e.application)
    (quiet : Quiet e.application) {message : Message Player (app leaks).Payload}
    (takes : duty.Takes message.sender) :
    Kept (e.includePending (app leaks) message.id).application ∧
      Quiet (e.includePending (app leaks) message.id).application ∧
      Changes duty e (e.includePending (app leaks) message.id) := by
  have idle (event : graph.EventId) (close : duty = .close event) : False := by
    subst close
    rcases takes with impossible | ⟨impossible, _⟩ <;> cases impossible
  unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
  cases found : e.network.lookup message.id with
  | none => exact ⟨kept, quiet, .idle rfl fun event close => (idle event close).elim⟩
  | some taken =>
      have member : taken ∈ e.network.pending := List.mem_of_find?_eq_some found
      have same : taken.id = message.id := by simpa using List.find?_some found
      have owner : taken.sender = message.sender := congrArg Prod.fst same
      cases accepted : (app leaks).handle e.application taken with
      | none =>
          simp only [accepted, Option.getD_none]
          exact ⟨kept, quiet, .idle rfl fun event close => (idle event close).elim⟩
      | some state =>
          simp only [accepted, Option.getD_some]
          obtain ⟨event, value, effect, open_, after, still, _, update⟩ :=
            handle_result kept accepted
          exact ⟨after, still, .packet taken event value member (owner ▸ takes) effect open_
            update⟩

theorem Changes.recorded {duty : Duty} {e middle next : (app leaks).Execution}
    (changes : Changes duty e middle) (same : next.application = middle.application) :
    Changes duty e next := by
  cases changes with
  | idle config over => exact .idle (by rw [same]; exact config) over
  | packet message event value waiting takes effect open_ update =>
      exact .packet message event value waiting takes effect open_ (by rw [same]; exact update)
  | expiry event close open_ update => exact .expiry event close open_ (by rw [same]; exact update)

/-- What a block for a player does to the contract. -/
theorem latest_changes {duty : Duty} {e next : (app leaks).Execution} (kept : Kept e.application)
    (quiet : Quiet e.application) {who : Player} (takes : duty.Takes who)
    (moved : next ∈ (e.environmentStep (app leaks)
      ((app leaks).includeLatest who (e.observeEnvironment (app leaks)))).support) :
    Kept next.application ∧ Quiet next.application ∧ Changes duty e next := by
  obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
  rcases (app leaks).includeLatest_cases who (e.observeEnvironment (app leaks)) with
    idle | ⟨message, _, owner, taken⟩
  · rw [idle] at reached
    cases (PMF.mem_support_pure_iff _ _).mp reached
    refine ⟨kept, quiet, .idle rfl fun event close => ?_⟩
    subst close
    rcases takes with impossible | ⟨impossible, _⟩ <;> cases impossible
  · rw [taken] at reached
    cases (PMF.mem_support_pure_iff _ _).mp reached
    obtain ⟨after, still, changes⟩ := include_changes kept quiet (message := message)
      (by rw [owner]; exact takes)
    exact ⟨after, still, changes.recorded rfl⟩

theorem includeLatest_passive (who : Player) (view : (app leaks).EnvironmentView) :
    ((app leaks).includeLatest who view).actor? (app leaks) = none ∧
      reactiveTicks deadlines leaks ((app leaks).includeLatest who view) = 0 := by
  rcases (app leaks).includeLatest_cases who view with idle | ⟨message, _, _, taken⟩
  · rw [idle]; exact ⟨rfl, rfl⟩
  · rw [taken]; exact ⟨rfl, rfl⟩

/-- **What a step of the builder does**, as the calendar tells. -/
structure Stepped (duty : Duty) (cmd : (app leaks).Command) (e next : (app leaks).Execution) :
    Prop where
  kept : Kept next.application
  quiet : Quiet next.application
  changes : Changes duty e next
  acting : ∀ who, cmd.actor? (app leaks) = some who ↔ duty = .turn who
  ticks : reactiveTicks deadlines leaks cmd = if duty = .tick then 1 else 0
  taken : ∀ who, duty = .block who → next.network.waiting who = e.network.waiting who - 1

theorem latest_stepped {duty : Duty} {e next : (app leaks).Execution} (kept : Kept e.application)
    (quiet : Quiet e.application) {who : Player} (takes : duty.Takes who)
    (moved : next ∈ (e.environmentStep (app leaks)
      ((app leaks).includeLatest who (e.observeEnvironment (app leaks)))).support) :
    Stepped duty ((app leaks).includeLatest who (e.observeEnvironment (app leaks))) e next := by
  obtain ⟨after, still, changes⟩ := latest_changes kept quiet takes moved
  obtain ⟨passive, idle⟩ := includeLatest_passive who (e.observeEnvironment (app leaks))
  refine ⟨after, still, changes, fun p => ?_, ?_, fun p is => ?_⟩
  · rw [passive]
    refine ⟨nofun, fun is => ?_⟩
    subst is
    rcases takes with impossible | ⟨impossible, _⟩ <;> cases impossible
  · rw [idle, ite_eq_right]
    rintro rfl
    rcases takes with impossible | ⟨impossible, _⟩ <;> cases impossible
  · subst is
    rcases takes with same | ⟨impossible, _⟩
    · cases same
      exact (app leaks).includeLatest_waiting e next _ moved
    · cases impossible

theorem stepped {remaining : ℕ} {e next : (app leaks).Execution} {cmd : (app leaks).Command}
    (valid : OnSchedule ⟨remaining + 1, none, e⟩)
    (chosen : cmd ∈ (builder risk leaks e.environmentRecall
      (e.observeEnvironment (app leaks))).support)
    (moved : next ∈ (e.environmentStep (app leaks) cmd).support) :
    Stepped (calendar e.environmentRecall.length) cmd e next := by
  have budget : remaining + 1 + e.environmentRecall.length = 22 := valid.budget
  have inside : e.environmentRecall.length < 22 := by omega
  have kept := valid.kept
  have quiet := valid.quiet
  have clock : e.application.clock = hour e.environmentRecall.length := valid.clock
  unfold builder perform at chosen
  have idle {duty : Duty} (still : duty = .lottery ∨ duty = .rest) (wait : cmd = .wait) :
      Stepped duty cmd e next := by
    subst wait
    obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
    cases (PMF.mem_support_pure_iff _ _).mp reached
    rcases still with rfl | rfl <;>
      exact ⟨kept, quiet, .idle rfl nofun, fun _ => ⟨nofun, nofun⟩, rfl, nofun⟩
  cases duty : calendar e.environmentRecall.length with
  | turn who =>
      rw [duty] at chosen
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
      obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
      obtain ⟨selected, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
      refine ⟨kept, quiet, .idle rfl nofun, fun p => ⟨fun same => ?_, fun same => ?_⟩, rfl, nofun⟩
      · cases Option.some.inj same
        rfl
      · cases same
        rfl
  | block who =>
      rw [duty] at chosen
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
      exact latest_stepped kept quiet (.inl rfl) moved
  | lottery =>
      rw [duty] at chosen
      have either : cmd = .wait ∨
          cmd = (app leaks).includeLatest alice (e.observeEnvironment (app leaks)) := by
        simp only at chosen
        split at chosen
        · exact .inr ((PMF.mem_support_pure_iff _ _).mp chosen)
        · exact (support_mix_subset _ _ _ _ _ chosen).imp (PMF.mem_support_pure_iff _ _).mp
            (PMF.mem_support_pure_iff _ _).mp
      rcases either with wait | rfl
      · exact idle (.inl rfl) wait
      · exact latest_stepped kept quiet (.inr ⟨rfl, rfl⟩) moved
  | tick =>
      rw [duty] at chosen
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
      obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
      obtain ⟨state, changed, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
      rw [tick_result quiet] at changed
      cases (PMF.mem_support_pure_iff _ _).mp changed
      refine ⟨⟨kept.started, kept.live, kept.timed, fun late who => ?_, kept.disqualified,
        kept.faithful⟩, quiet, .idle rfl nofun, fun _ => ⟨nofun, nofun⟩, rfl, nofun⟩
      refine valid.committed who ((firstPacket_le who).2.2.1.trans (tick_late _ inside duty ?_))
      rw [← clock]
      exact late
  | close event =>
      rw [duty] at chosen
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
      obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
      obtain ⟨state, changed, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
      by_cases over : result e.application.config event = none
      swap
      · rw [expire_over quiet event over] at changed
        cases (PMF.mem_support_pure_iff _ _).mp changed
        exact ⟨kept, quiet, .idle rfl fun _ same => by cases same; exact over,
          fun _ => ⟨nofun, nofun⟩, rfl, nofun⟩
      have due : e.application.config.cut.Ready event ∧
          ∀ time, e.application.readySince event = some time →
            deadlines.duration event ≤ e.application.clock - time := by
        rcases closing_event _ inside event duty with
          ⟨who, rfl, _, two⟩ | ⟨who, rfl, _, five, late⟩
        · refine ⟨commit_ready (result_eq_none.mp over), fun time known => ?_⟩
          rw [kept.started who over] at known
          cases known
          rw [clock, two]
          cases who <;> decide
        · refine ⟨reveal_ready (result_eq_none.mp over) fun p => result_ne_none.mp
            (valid.committed p ((firstPacket_le p).2.2.1.trans late)), fun time known => ?_⟩
          have early := kept.timed _ time known
          have three : deadlines.duration (reveal who) = 3 := by cases who <;> rfl
          rw [clock, five, three]
          omega
      obtain ⟨last, same, after, still, _, update⟩ :=
        expire_result kept event due.1 due.2
      rw [same] at changed
      cases (PMF.mem_support_pure_iff _ _).mp changed
      exact ⟨after, still, .expiry event rfl over update, fun _ => ⟨nofun, nofun⟩, rfl, nofun⟩
  | rest =>
      rw [duty] at chosen
      exact idle (.inr rfl) ((PMF.mem_support_pure_iff _ _).mp chosen)

/-! ## How the results change -/

theorem Changes.lasting {duty : Duty} {e next : (app leaks).Execution}
    (changes : Changes duty e next) {event : graph.EventId} {value : PublicationResult Bool}
    (known : result e.application.config event = some value) :
    result next.application.config event = some value := by
  cases changes with
  | idle same _ => rw [same]; exact known
  | packet _ other _ _ _ _ open_ update =>
      refine update.keeps ?_
      rw [Function.update_of_ne]
      · exact known
      · rintro rfl
        cases open_.symm.trans known
  | expiry other _ open_ update =>
      refine update.keeps ?_
      rw [Function.update_of_ne]
      · exact known
      · rintro rfl
        cases open_.symm.trans known

/-- A commitment gets its result by a packet of its owner, or it fails when its time is over. -/
theorem Changes.commitment {duty : Duty} {e next : (app leaks).Execution}
    (changes : Changes duty e next) (who : Player) : bound next who = bound e who ∨
      bound e who = none ∧ (duty.Takes who ∨
        duty = .close (commit who) ∧ bound next who = some .failure) := by
  cases changes with
  | idle same _ => exact .inl (by rw [bound, same])
  | packet message event value _ takes effect open_ update =>
      by_cases same : commit who = event
      · subst same
        refine .inr ⟨open_, .inl ?_⟩
        rcases effect.cases with ⟨owner, _⟩ | ⟨impossible, _⟩
        · rw [commit_injective owner]
          exact takes
        · exact absurd impossible (commit_ne_reveal _ _)
      · exact .inl ((update.commits who).trans (Function.update_of_ne same ..))
  | expiry event close open_ update =>
      by_cases same : commit who = event
      · subst same
        exact .inr ⟨open_, .inr ⟨close, (update.commits who).trans (Function.update_self ..)⟩⟩
      · exact .inl ((update.commits who).trans (Function.update_of_ne same ..))

/-- A reveal succeeds by a packet of its owner. It fails when its time is over, or when the
commitment has failed. -/
theorem Changes.revealing {duty : Duty} {e next : (app leaks).Execution}
    (changes : Changes duty e next) (who : Player) : shown next who = shown e who ∨
      shown e who = none ∧ (duty.Takes who ∧ (∃ value, shown next who = some (.success value)) ∨
        shown next who = some .failure ∧
          (duty = .close (reveal who) ∨ bound next who = some .failure)) := by
  cases changes with
  | idle same _ => exact .inl (by rw [shown, same])
  | packet message event value _ takes effect open_ update =>
      by_cases same : reveal who = event
      · subst same
        have now : shown next who = some value := update.keeps (Function.update_self ..)
        refine .inr ⟨open_, .inl ?_⟩
        rcases effect.cases with ⟨impossible, _⟩ | ⟨owner, _, bit, _, rfl, _⟩
        · exact absurd impossible.symm (commit_ne_reveal _ _)
        · exact ⟨by rw [reveal_injective owner]; exact takes, bit, now⟩
      · rcases update.reveals who with unchanged | ⟨before, failed, cause⟩
        · exact .inl (unchanged.trans (Function.update_of_ne same ..))
        · rw [Function.update_of_ne same] at before
          exact .inr ⟨before, .inr ⟨failed, .inr ((update.commits who).trans cause)⟩⟩
  | expiry event close open_ update =>
      by_cases same : reveal who = event
      · subst same
        exact .inr ⟨open_, .inr ⟨update.keeps (Function.update_self ..), .inl close⟩⟩
      · rcases update.reveals who with unchanged | ⟨before, failed, cause⟩
        · exact .inl (unchanged.trans (Function.update_of_ne same ..))
        · rw [Function.update_of_ne same] at before
          exact .inr ⟨before, .inr ⟨failed, .inr ((update.commits who).trans cause)⟩⟩

/-- When the time of an event is over, the event has a result. -/
theorem Changes.closed {duty : Duty} {e next : (app leaks).Execution}
    (changes : Changes duty e next) {event : graph.EventId} (close : duty = .close event) :
    result next.application.config event ≠ none := by
  cases changes with
  | idle same over => rw [same]; exact over event close
  | packet message _ _ _ takes _ _ _ =>
      subst close
      rcases takes with impossible | ⟨impossible, _⟩ <;> cases impossible
  | expiry other close' open_ update =>
      cases close.symm.trans close'
      rw [update.keeps (Function.update_self ..)]
      exact Option.some_ne_none _

/-- **Whatever the players send, the calendar tells the clock, the turns, and which events are
over.** -/
theorem onSchedule : (app leaks).TurnInvariant (builder risk leaks) (fun _ _ _ => True)
    OnSchedule where
  respond remaining who e action valid _ := by
    obtain ⟨kept, quiet, config, view⟩ := respond_kept valid.kept valid.quiet who action
    have past : (e.respond (app leaks) who action).environmentRecall = e.environmentRecall :=
      (app leaks).respond_environmentRecall e who action
    have clock : (e.respond (app leaks) who action).application.clock = e.application.clock :=
      congrArg PublicView.clock view
    refine ⟨?_, kept, quiet, valid.books.respond who action, ?_, fun p => ?_, nofun, fun p => ?_,
      fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
    · rw [past]; exact valid.budget
    · rw [past, clock]; exact valid.clock
    · rw [past, respond_logs_length, ← valid.turn p]
      by_cases same : p = who <;> simp [same, eq_comm (a := who)]
    · rw [past]
      refine ((app leaks).respond_waiting e who p action).trans ?_
      have before := valid.waiting p
      change _ ≤ room p e.environmentRecall.length
      by_cases same : p = who
      · subst same
        obtain ⟨slot, position, duty⟩ := valid.acts p rfl
        rw [ite_eq_left rfl] at before
        have budget : remaining + e.environmentRecall.length = 22 := valid.budget
        change e.environmentRecall.length = slot + 1 at position
        rw [ite_eq_left rfl, position, (room_turn slot (by omega) p duty).2]
        change e.network.waiting p ≤ 0 at before
        omega
      · rw [ite_eq_right same]
        rw [ite_eq_right fun impossible => same (Option.some.inj impossible).symm] at before
        exact before
    · rw [past, bound, config]; exact valid.unborn p
    · rw [past, bound, config]; exact valid.committed p
    · rw [past, shown, config]; exact valid.revealed p
    · rw [past, shown, bound, config]; exact valid.early p
  environment remaining e next cmd valid chosen moved := by
    have past := (app leaks).environmentStep_environmentRecall e next cmd moved
    have count : next.environmentRecall.length = e.environmentRecall.length + 1 := by
      rw [past, List.length_append, List.length_singleton]
    have budget : remaining + 1 + e.environmentRecall.length = 22 := valid.budget
    have inside : e.environmentRecall.length < 22 := by omega
    have step := stepped valid chosen moved
    have budget' : remaining + next.environmentRecall.length = 22 := by omega
    refine ⟨budget', step.kept, step.quiet, valid.books.environment moved, ?_, fun who => ?_,
      fun who active => ⟨_, count, (step.acting who).mp active⟩, fun who => ?_, fun who early => ?_,
      fun who late => ?_, fun who late => ?_, fun who early failed => ?_⟩
    · rw [count, hour_succ, ← step.ticks,
        reactive_environmentStep_clock deadlines leaks e next cmd moved]
      exact congrArg (· + _) valid.clock
    · have before : (e.logs who).length + 0 = turns who e.environmentRecall.length := valid.turn who
      rw [count, turns_succ, (app leaks).environmentStep_recall e next cmd moved, ← before,
        Nat.add_zero]
      simp only [step.acting who]
    · have before : e.network.waiting who ≤ room who e.environmentRecall.length := valid.waiting who
      have less := (app leaks).environmentStep_waiting e next cmd moved who
      change next.network.waiting who ≤ if cmd.actor? (app leaks) = some who then 0 else
        room who next.environmentRecall.length
      split
      · next active =>
          exact (less.trans before).trans
            (room_turn _ inside who ((step.acting who).mp active)).1.le
      · rw [count]
        by_cases block : calendar e.environmentRecall.length = .block who
        · rw [step.taken who block, (room_block _ inside who block).2]
          rw [(room_block _ inside who block).1] at before
          omega
        · exact (less.trans before).trans (room_other _ inside who block)
    · change next.environmentRecall.length < firstPacket who at early
      rw [count] at early
      rcases step.changes.commitment who with same | ⟨open_, takes | ⟨close, _⟩⟩
      · exact same.trans (valid.unborn who (show e.environmentRecall.length < _ by omega))
      · have := (takes_in_time _ inside who takes).2
        omega
      · rcases closing_event _ inside _ close with ⟨p, same, position, _⟩ | ⟨p, same, _⟩
        · have := firstPacket_le who
          have := firstPacket_le p
          omega
        · exact absurd same (commit_ne_reveal _ _)
    · change bindingPacket who ≤ next.environmentRecall.length at late
      rw [count] at late
      rcases late.lt_or_eq with before | now
      · obtain ⟨value, known⟩ := Option.ne_none_iff_exists'.mp
          (valid.committed who (show _ ≤ e.environmentRecall.length by omega))
        exact fun missing => Option.some_ne_none _
          ((step.changes.lasting known).symm.trans missing)
      · exact step.changes.closed (binding_closed _ inside who now)
    · change lastPacket who ≤ next.environmentRecall.length at late
      rw [count] at late
      rcases late.lt_or_eq with before | now
      · obtain ⟨value, known⟩ := Option.ne_none_iff_exists'.mp
          (valid.revealed who (show _ ≤ e.environmentRecall.length by omega))
        exact fun missing => Option.some_ne_none _
          ((step.changes.lasting known).symm.trans missing)
      · exact step.changes.closed (reveal_closed _ inside who now)
    · change next.environmentRecall.length < lastPacket who at early
      rw [count] at early
      rcases step.changes.revealing who with same | ⟨_, ⟨_, value, success⟩ | ⟨_, close | cause⟩⟩
      · exact step.changes.lasting (valid.early who
          (show e.environmentRecall.length < _ by omega) (same.symm.trans failed))
      · cases success.symm.trans failed
      · rcases closing_event _ inside _ close with ⟨p, same, _⟩ | ⟨p, same, position, _⟩
        · exact absurd same.symm (commit_ne_reveal _ _)
        · rw [reveal_injective same] at early
          omega
      · exact cause

end Vegas.Examples.GuessingGame
