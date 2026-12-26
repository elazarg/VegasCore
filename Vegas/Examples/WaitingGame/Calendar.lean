module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRecall
public import Interaction.ReactiveResponseAccounting
public import Interaction.ReactiveSubmissionSerial
public import Interaction.ReactiveTrafficState
public import Interaction.ReactiveTurnInvariant
public import Interaction.MessageInvariant
public import Vegas.Examples.WaitingGame.Results
public import Vegas.Pending.ReactiveServiceProgress

@[expose] public section

/-! # What is known at each step of the calendar

The builder follows a fixed calendar, and only the player that gets the place in the last block
varies. So the number of its commands so far tells the clock and the number of turns that each
player has had. Before the last two commands nobody has a failure, and after them everybody has a
result. All this holds whatever the players send (`Vegas.Examples.WaitingGame.onSchedule`).
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {leaks : Leaks}

/-- How many turns a player has had after a number of commands. -/
def turns : Player → ℕ → ℕ
  | false, n => if n = 0 then 0 else if n ≤ 5 then 1 else 2
  | true, n => if n ≤ 2 then 0 else if n ≤ 6 then 1 else 2

/-- The clock after a number of commands. -/
def hour (n : ℕ) : ℕ := if n ≤ 4 then 0 else if n ≤ 8 then 1 else 2

/-- The number of commands after which a player surely has a result. -/
def lastCall : Player → ℕ
  | false => 10
  | true => 11

/-- The position right after an activation of a player. -/
def Acts : Player → ℕ → Prop
  | false, n => n = 1 ∨ n = 6
  | true, n => n = 3 ∨ n = 7

/-- The block that may take a packet of a player. -/
def Block : Player → ℕ → Prop
  | false, n => n = 1 ∨ n = 7
  | true, n => n = 3 ∨ n = 7

/-- A player that has not sent anything. -/
def Untried (e : (app leaks).Execution) (who : Player) : Prop :=
  ∀ message ∈ e.network.inputs, message.sender ≠ who

/-- What holds at each step, whatever the players send. -/
structure OnSchedule (c : (app leaks).Control) : Prop where
  budget : c.remaining + c.execution.environmentRecall.length = horizon
  kept : Kept c.execution.application
  clock : c.execution.application.clock = hour c.execution.environmentRecall.length
  turn : ∀ who, (c.execution.logs who).length + (if c.actor = some who then 1 else 0) =
    turns who c.execution.environmentRecall.length
  acts : ∀ who, c.actor = some who → Acts who c.execution.environmentRecall.length
  early : c.execution.environmentRecall.length ≤ 9 →
    ∀ who, result c.execution.application.config who ≠ some .failure
  over : ∀ who, lastCall who ≤ c.execution.environmentRecall.length →
    result c.execution.application.config who ≠ none
  sent : c.execution.network.pending ⊆ c.execution.network.inputs
  untried : ∀ who, Untried c.execution who → c.execution.network.nextSerial who = 0 ∧
    result c.execution.application.config who ≠ some (.success true)

/-- The ledger before the first command. -/
abbrev opened : EventGraphRuntime.State graph := State.initial (setup.eventInputs start)

theorem kept_start : Kept opened where
  handle who := State.initial_accepted_binding _ _ _ _ (input_sealed who)
  bit who := State.initial_candidate_binding_success _ _ _ _ (input_sealed who) _
    (by cases who <;> rfl)
  stored who := by cases who <;> rfl
  entered who _ := by
    have ready : (Config.initial (graph := graph) (setup.eventInputs start)).cut.Ready
        (reveal who) := WaitingGame.ready (Finset.notMem_empty _)
    change State.refreshActivated _ 0 (fun _ => none) (reveal who) = _
    unfold State.refreshActivated
    rw [dite_eq_left ready, actor_reveal]
    rfl
  excluded who := ⟨fun impossible => absurd impossible (Finset.notMem_empty _),
    fun impossible => by cases impossible⟩

theorem onSchedule_start : OnSchedule (leaks := leaks)
    ⟨horizon, none, ReactiveApplication.Execution.initial (app leaks) opened⟩ where
  budget := rfl
  kept := kept_start
  clock := rfl
  turn who := by cases who <;> rfl
  acts _ impossible := by cases impossible
  early _ _ impossible := by cases impossible
  over who late := by
    change lastCall who ≤ 0 at late
    cases who <;> cases late
  sent := List.Subset.refl _
  untried _ _ := ⟨rfl, fun impossible => by cases impossible⟩

theorem respond_kept {e : (app leaks).Execution} (kept : Kept e.application) (who : Player)
    (action : (app leaks).Action) :
    Kept (e.respond (app leaks) who action).application ∧
      (e.respond (app leaks) who action).application.config = e.application.config := by
  rcases action with ⟨_ | material⟩
  · exact ⟨kept, rfl⟩
  · exact submit_result kept who material

theorem respond_logs_length (e : (app leaks).Execution) (who other : Player)
    (action : (app leaks).Action) :
    ((e.respond (app leaks) who action).logs other).length =
      (e.logs other).length + if other = who then 1 else 0 := by
  rcases action with ⟨_ | material⟩ <;>
    by_cases same : other = who <;>
      simp [ReactiveApplication.Execution.respond, same]

/-- A step of the builder that is not an expiry can only publish bits that were sent. -/
structure Moves (cmd : (app leaks).Command) (e next : (app leaks).Execution) : Prop where
  kept : Kept next.application
  results : ∀ who, result next.application.config who = result e.application.config who ∨
    result next.application.config who = some (.success true) ∧ ¬ Untried e who ∧
      result e.application.config who = none ∧
      ∃ serial, cmd = .include (who, serial)
  inputs : next.network.inputs = e.network.inputs
  serial : next.network.nextSerial = e.network.nextSerial
  sent : next.network.pending ⊆ e.network.pending

/-- The commands other than the expiries. -/
def Ordinary (cmd : (app leaks).Command) : Prop :=
  ∀ change, cmd = .application change → change = .advanceClock

theorem include_moves {e : (app leaks).Execution} (kept : Kept e.application)
    (sent : e.network.pending ⊆ e.network.inputs) (id : MessageId Player) :
    Moves (.include id) e (e.includePending (app leaks) id) := by
  unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
  cases found : e.network.lookup id with
  | none => exact ⟨kept, fun _ => .inl rfl, rfl, rfl, List.Subset.refl _⟩
  | some message =>
      have waiting : message ∈ e.network.pending := List.mem_of_find?_eq_some found
      have removed : MessagePool.removeFirst id e.network.pending ⊆ e.network.pending :=
        fun other member => MessagePool.mem_of_mem_removeFirst id other _ member
      cases accepted : (app leaks).handle e.application message with
      | none =>
          simp only [accepted]
          exact ⟨kept, fun _ => .inl rfl, rfl, rfl, removed⟩
      | some state =>
          simp only [accepted]
          obtain ⟨open_, after, update⟩ := handle_result kept accepted
          have same : message.id = id := by
            simpa using List.find?_some found
          refine ⟨after, fun who => ?_, rfl, rfl, removed⟩
          change result state.config who = _ ∨ result state.config who = _ ∧ _
          rw [update]
          by_cases own : who = message.sender
          · subst own
            exact .inr ⟨Function.update_self .., fun quiet => quiet message (sent waiting) rfl,
              open_, message.id.2, by rw [← same]; rfl⟩
          · exact .inl (Function.update_of_ne own ..)

theorem ordinary_moves {e next : (app leaks).Execution} (kept : Kept e.application)
    (sent : e.network.pending ⊆ e.network.inputs) {cmd : (app leaks).Command}
    (ordinary : Ordinary cmd) (moved : next ∈ (e.environmentStep (app leaks) cmd).support) :
    Moves cmd e next := by
  obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
  suffices moves : Moves cmd e middle from
    ⟨moves.kept, moves.results, moves.inputs, moves.serial, moves.sent⟩
  cases cmd with
  | wait =>
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact ⟨kept, fun _ => .inl rfl, rfl, rfl, List.Subset.refl _⟩
  | activate who =>
      obtain ⟨selected, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
      exact ⟨kept, fun _ => .inl rfl, rfl, rfl, List.Subset.refl _⟩
  | «include» id =>
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact include_moves kept sent id
  | application cmd =>
      obtain rfl := ordinary cmd rfl
      obtain ⟨state, stepped, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
      rw [tick_result kept] at stepped
      cases (PMF.mem_support_pure_iff _ _).mp stepped
      exact ⟨⟨kept.handle, kept.bit, kept.stored, kept.entered, kept.excluded⟩,
        fun _ => .inl rfl, rfl, rfl, List.Subset.refl _⟩

theorem includeLatest_passive (who : Player) (view : (app leaks).EnvironmentView) :
    Ordinary (includeLatest who view) ∧ (includeLatest who view).actor? (app leaks) = none ∧
      reactiveTicks deadlines leaks (includeLatest who view) = 0 ∧
      ∀ other serial, includeLatest who view = .include (other, serial) → other = who := by
  unfold includeLatest
  split
  · exact ⟨fun _ impossible => (nomatch impossible), rfl, rfl, fun _ _ impossible =>
      (nomatch impossible)⟩
  · next message found =>
      refine ⟨fun _ impossible => (nomatch impossible), rfl, rfl, fun other serial same => ?_⟩
      have owner : message.sender = who := by simpa using List.find?_some found
      rw [← owner, Message.sender, ReactiveApplication.Command.include.inj same]

/-- What the calendar does at each position. -/
theorem command_calendar (slot : ℕ) (view : (app leaks).EnvironmentView)
    (cmd : (app leaks).Command) (chosen : cmd ∈ (command leaks slot view).support)
    (inside : slot < horizon) :
    (slot ≤ 8 → Ordinary cmd) ∧ hour (slot + 1) = hour slot + reactiveTicks deadlines leaks cmd ∧
      (∀ who, turns who (slot + 1) =
        turns who slot + if cmd.actor? (app leaks) = some who then 1 else 0) ∧
      (∀ who, cmd.actor? (app leaks) = some who → Acts who (slot + 1)) ∧
      (∀ who serial, cmd = .include (who, serial) → Block who slot) ∧
      (slot = 9 → cmd = .application (.expire (reveal alice))) ∧
      (slot = 10 → cmd = .application (.expire (reveal bob))) := by
  interval_cases slot
  case «7» =>
    obtain ⟨who, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp chosen
    obtain ⟨ordinary, idle, still, _⟩ := includeLatest_passive who view
    rw [idle, still]
    exact ⟨fun _ => ordinary, rfl, fun p => by cases p <;> rfl, nofun,
      fun p _ _ => by cases p <;> exact .inr rfl, by omega, by omega⟩
  all_goals
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
  case «1» =>
    obtain ⟨ordinary, idle, still, owner⟩ := includeLatest_passive alice view
    rw [idle, still]
    exact ⟨fun _ => ordinary, rfl, fun p => by cases p <;> rfl, nofun,
      fun p serial same => by rw [owner p serial same]; exact .inl rfl, by omega, by omega⟩
  case «3» =>
    obtain ⟨ordinary, idle, still, owner⟩ := includeLatest_passive bob view
    rw [idle, still]
    exact ⟨fun _ => ordinary, rfl, fun p => by cases p <;> rfl, nofun,
      fun p serial same => by rw [owner p serial same]; exact .inl rfl, by omega, by omega⟩
  all_goals
    refine ⟨?_, rfl, fun p => by cases p <;> rfl, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro p acting; cases Option.some.inj acting; first | exact .inl rfl | exact .inr rfl)
    | (intro p acting; cases acting; done)
    | (intro p serial same; cases same; done)
    | (intro _ change same; cases same; done)
    | (intro _ change same; cases same; rfl)
    | exact fun _ => rfl
    | (intro impossible; omega)

/-- An expiry gives a failure to a player without a result, and does nothing else. -/
theorem expiry_step {e next : (app leaks).Execution} (kept : Kept e.application) (who : Player)
    (late : 2 ≤ e.application.clock)
    (moved : next ∈ (e.environmentStep (app leaks) (.application (.expire (reveal who)))).support) :
    Kept next.application ∧ next.network = e.network ∧
      result next.application.config = Function.update (result e.application.config) who
        (some ((result e.application.config who).getD .failure)) := by
  obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
  obtain ⟨state, stepped, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
  cases known : result e.application.config who with
  | none =>
      obtain ⟨after, same, valid, _, update⟩ := expire_result kept who known late
      rw [same] at stepped
      cases (PMF.mem_support_pure_iff _ _).mp stepped
      exact ⟨valid, rfl, update⟩
  | some value =>
      rw [expire_over kept who (by rw [known]; exact Option.some_ne_none _)] at stepped
      cases (PMF.mem_support_pure_iff _ _).mp stepped
      exact ⟨kept, rfl, by rw [Option.getD_some, ← known, Function.update_eq_self]⟩

/-- **Whatever the players send, the calendar tells the clock, the turns and the results.** -/
theorem onSchedule : (app leaks).TurnInvariant (scheduler leaks) (fun _ _ _ => True)
    OnSchedule where
  respond remaining who e action valid _ := by
    obtain ⟨kept, config⟩ := respond_kept valid.kept who action
    have past : (e.respond (app leaks) who action).environmentRecall = e.environmentRecall :=
      (app leaks).respond_environmentRecall e who action
    refine ⟨?_, kept, ?_, fun p => ?_, nofun, ?_, fun p => ?_, ?_, fun p quiet => ?_⟩
    · rw [past]; exact valid.budget
    · rw [past, reactive_respond_clock deadlines leaks]; exact valid.clock
    · rw [past, respond_logs_length, ← valid.turn p]
      by_cases same : p = who <;> simp [same, eq_comm (a := who)]
    · rw [past, config]; exact valid.early
    · rw [past, config]; exact valid.over p
    · rcases action with ⟨_ | material⟩
      · exact valid.sent
      · exact List.append_subset.mpr ⟨valid.sent.trans (List.subset_append_left _ _),
          List.subset_append_right _ _⟩
    · rw [config]
      rcases action with ⟨_ | material⟩
      · exact valid.untried p quiet
      · have other : p ≠ who := fun same => quiet _ (List.mem_append_right _
          (List.mem_singleton_self _)) same.symm
        have before := valid.untried p fun message member => quiet message
          (List.mem_append_left _ member)
        refine ⟨?_, before.2⟩
        change (if p = who then _ else e.network.nextSerial p) = 0
        rw [ite_eq_right other]
        exact before.1
  environment remaining e next cmd valid chosen moved := by
    have past := (app leaks).environmentStep_environmentRecall e next cmd moved
    have count : next.environmentRecall.length = e.environmentRecall.length + 1 := by
      rw [past, List.length_append, List.length_singleton]
    have budget : remaining + 1 + e.environmentRecall.length = horizon := valid.budget
    have inside : e.environmentRecall.length < horizon := by omega
    obtain ⟨ordinary, ticks, advance, acting, _, nine, ten⟩ := command_calendar _ _ cmd chosen
      inside
    have clock : next.application.clock = hour next.environmentRecall.length := by
      rw [count, ticks, reactive_environmentStep_clock deadlines leaks e next cmd moved]
      exact congrArg (· + _) valid.clock
    have turn (who : Player) : (next.logs who).length +
        (if cmd.actor? (app leaks) = some who then 1 else 0) =
          turns who next.environmentRecall.length := by
      rw [count, advance who, (app leaks).environmentStep_recall e next cmd moved]
      exact congrArg (· + _) (valid.turn who)
    have acts (who : Player) (active : cmd.actor? (app leaks) = some who) :
        Acts who next.environmentRecall.length := by
      rw [count]
      exact acting who active
    have budget' : remaining + next.environmentRecall.length = horizon := by omega
    by_cases usual : e.environmentRecall.length ≤ 8
    · have moves := ordinary_moves valid.kept valid.sent (ordinary usual) moved
      refine ⟨budget', moves.kept, clock, turn, acts, fun _ who failed => ?_, fun who late => ?_,
        ?_, fun who quiet => ?_⟩
      · rcases moves.results who with same | ⟨success, _⟩
        · exact valid.early (show e.environmentRecall.length ≤ 9 by omega) who
            (same.symm.trans failed)
        · cases success.symm.trans failed
      · have : 10 ≤ lastCall who := by cases who <;> decide
        change lastCall who ≤ next.environmentRecall.length at late
        omega
      · change next.network.pending ⊆ next.network.inputs
        rw [moves.inputs]
        exact moves.sent.trans valid.sent
      · have before : Untried e who := by
          intro message member
          exact quiet message (by change message ∈ next.network.inputs; rwa [moves.inputs])
        obtain ⟨serial, waiting⟩ := valid.untried who before
        refine ⟨(congrFun moves.serial who).trans serial, fun success => ?_⟩
        rcases moves.results who with same | ⟨_, tried, _⟩
        · exact waiting (same.symm.trans success)
        · exact tried before
    · have expiry (target : Player) (late : 2 ≤ e.application.clock)
          (is : cmd = .application (.expire (reveal target)))
          (others : ∀ who ≠ target, lastCall who ≤ next.environmentRecall.length →
            lastCall who ≤ e.environmentRecall.length) :
          OnSchedule ⟨remaining, cmd.actor? (app leaks), next⟩ := by
        subst is
        obtain ⟨kept, network, update⟩ := expiry_step valid.kept target late moved
        refine ⟨budget', kept, clock, turn, acts, fun early => ?_, fun who due => ?_, ?_,
          fun who quiet => ?_⟩
        · change next.environmentRecall.length ≤ 9 at early
          omega
        · change result next.application.config who ≠ none
          rw [update]
          by_cases same : who = target
          · rw [same, Function.update_self]
            exact Option.some_ne_none _
          · rw [Function.update_of_ne same]
            exact valid.over who (others who same due)
        · change next.network.pending ⊆ next.network.inputs
          rw [network]
          exact valid.sent
        · have before : Untried e who := by
            intro message member
            exact quiet message (by change message ∈ next.network.inputs; rwa [network])
          obtain ⟨serial, waiting⟩ := valid.untried who before
          refine ⟨by change next.network.nextSerial who = 0; rw [network]; exact serial, ?_⟩
          change result next.application.config who ≠ _
          rw [update]
          by_cases same : who = target
          · subst same
            rw [Function.update_self]
            cases known : result e.application.config who with
            | none => exact nofun
            | some value => exact fun success => waiting (known.trans success)
          · rw [Function.update_of_ne same]
            exact waiting
      have hours : e.application.clock = hour e.environmentRecall.length := valid.clock
      have last : horizon = 11 := rfl
      have either : e.environmentRecall.length = 9 ∨ e.environmentRecall.length = 10 := by omega
      rcases either with position | position
      · refine expiry alice (by rw [hours, position]; decide) (nine position) ?_
        intro who other due
        rw [count, position] at due
        cases who
        · exact (other rfl).elim
        · exact absurd due (by decide)
      · refine expiry bob (by rw [hours, position]; decide) (ten position) ?_
        intro who other _
        rw [position]
        cases who
        · decide
        · exact (other rfl).elim

/-- The two kinds of steps of the builder: ordinary ones, and the expiries at the end. -/
theorem step_cases {remaining : ℕ} {e next : (app leaks).Execution} {cmd : (app leaks).Command}
    (valid : OnSchedule ⟨remaining + 1, none, e⟩)
    (chosen : cmd ∈ (scheduler leaks e.environmentRecall
      (e.observeEnvironment (app leaks))).support)
    (moved : next ∈ (e.environmentStep (app leaks) cmd).support) :
    (Ordinary cmd ∧ Moves cmd e next ∧ e.environmentRecall.length ≤ 8 ∧
      ∀ who serial, cmd = .include (who, serial) → Block who e.environmentRecall.length) ∨
    ∃ target, 9 ≤ e.environmentRecall.length ∧ next.network = e.network ∧
      result next.application.config = Function.update (result e.application.config) target
        (some ((result e.application.config target).getD .failure)) := by
  have budget : remaining + 1 + e.environmentRecall.length = horizon := valid.budget
  have last : horizon = 11 := rfl
  obtain ⟨ordinary, _, _, _, blocks, nine, ten⟩ := command_calendar _ _ cmd chosen (by omega)
  have hours : e.application.clock = hour e.environmentRecall.length := valid.clock
  by_cases usual : e.environmentRecall.length ≤ 8
  · exact .inl ⟨ordinary usual, ordinary_moves valid.kept valid.sent (ordinary usual) moved,
      usual, blocks⟩
  · right
    have either : e.environmentRecall.length = 9 ∨ e.environmentRecall.length = 10 := by omega
    rcases either with position | position
    · obtain rfl := nine position
      exact ⟨alice, position.ge,
        (expiry_step valid.kept alice (by rw [hours, position]; decide) moved).2⟩
    · obtain rfl := ten position
      exact ⟨bob, by omega,
        (expiry_step valid.kept bob (by rw [hours, position]; decide) moved).2⟩

/-- **A result never changes.** -/
theorem lasting (who : Player) (value : PublicationResult Bool) :
    (app leaks).TurnInvariant (scheduler leaks) (fun _ _ _ => True)
      fun c => OnSchedule c ∧ result c.execution.application.config who = some value where
  respond remaining p e action valid _ := by
    refine ⟨onSchedule.respond remaining p e action valid.1 trivial, ?_⟩
    change result (e.respond (app leaks) p action).application.config who = _
    rw [(respond_kept valid.1.kept p action).2]
    exact valid.2
  environment remaining e next cmd valid chosen moved := by
    refine ⟨onSchedule.environment remaining e next cmd valid.1 chosen moved, ?_⟩
    have known : result e.application.config who = some value := valid.2
    change result next.application.config who = _
    rcases step_cases valid.1 chosen moved with ⟨_, moves, _, _⟩ | ⟨target, _, _, update⟩
    · rcases moves.results who with same | ⟨_, _, open_, _⟩
      · exact same.trans known
      · cases open_.symm.trans known
    · rw [update]
      by_cases same : who = target
      · subst same
        rw [Function.update_self, known, Option.getD_some]
      · rw [Function.update_of_ne same, known]

end Vegas.Examples.WaitingGame
