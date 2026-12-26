module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveMessageReadout
public import Vegas.Examples.WaitingGame.Calendar

@[expose] public section

/-! # Silence starts a subgame

After Alice's first turn both players know whether Alice has sent a packet: Alice remembers it, and
the next block contains whatever Alice has sent, so Bob sees it at both turns
(`Vegas.Examples.WaitingGame.told`). There is only one history in which Alice has just been silent.
So this history is the root of a subgame (`Vegas.Examples.WaitingGame.silence_subgame`).
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {leaks : Leaks}

/-- Alice's first turn is over, and Alice was silent. -/
def Silent (e : (app leaks).Execution) : Prop :=
  ∃ entry rest, e.logs alice = entry :: rest ∧ entry.action = ⟨none⟩

/-- What is known about Alice's first turn, at each step. -/
inductive Told : (app leaks).Control → Prop
  | start {remaining actor e} (position : e.environmentRecall.length = 0 ∧ actor = none ∨
        e.environmentRecall.length = 1 ∧ actor = some alice)
      (none_ : ∀ who, e.logs who = []) (pending : e.network.pending = [])
      (ledger : e.network.ledger = []) : Told ⟨remaining, actor, e⟩
  | sent {remaining e} (position : e.environmentRecall.length = 1) (bob_ : e.logs bob = [])
      (ledger : e.network.ledger = [])
      (alice_ : Silent e ∧ e.network.pending = [] ∨
        ¬ Silent e ∧ ∃ message, e.network.pending = [message] ∧ message.sender = alice) :
      Told ⟨remaining, none, e⟩
  | taken {remaining actor e} (position : e.environmentRecall.length = 2 ∧ actor = none ∨
        e.environmentRecall.length = 3 ∧ actor = some bob) (bob_ : e.logs bob = [])
      (some_ : e.logs alice ≠ []) (visible : e.network.ledger = [] ↔ Silent e) :
      Told ⟨remaining, actor, e⟩
  | later {remaining actor e} (position : e.environmentRecall.length = 3 ∧ actor = none ∨
        4 ≤ e.environmentRecall.length) (some_ : e.logs alice ≠ [])
      (visible : ∃ entry rest, e.logs bob = entry :: rest ∧
        (entry.beforeView.messages.ledger = [] ↔ Silent e)) : Told ⟨remaining, actor, e⟩

theorem respond_logs (e : (app leaks).Execution) (who : Player) (action : (app leaks).Action) :
    ∃ emitted, (e.respond (app leaks) who action).logs = Function.update e.logs who
      (e.logs who ++ [⟨e.observe (app leaks) who, action, emitted⟩]) := by
  rcases action with ⟨_ | material⟩
  · exact ⟨none, funext fun p => by by_cases same : p = who <;>
      simp [ReactiveApplication.Execution.respond, Function.update, same]⟩
  · refine ⟨some ⟨(who, e.network.nextSerial who), (app leaks).packet
      ((app leaks).submit e.application who material) who (e.network.known who) material⟩,
      funext fun p => ?_⟩
    by_cases same : p = who
    · subst same
      rw [Function.update_self]
      exact ite_eq_left rfl
    · rw [Function.update_of_ne same]
      exact ite_eq_right same

/-- Whether Alice was silent does not change any more. -/
theorem silent_append {e next : (app leaks).Execution} (some_ : e.logs alice ≠ [])
    (more : ∃ rest, next.logs alice = e.logs alice ++ rest) : Silent next ↔ Silent e := by
  obtain ⟨rest, more⟩ := more
  obtain ⟨entry, tail, known⟩ := List.exists_cons_of_ne_nil some_
  unfold Silent
  rw [more, known]
  constructor
  · rintro ⟨_, _, same, silent⟩
    obtain ⟨rfl, _⟩ := List.cons.inj same
    exact ⟨_, _, rfl, silent⟩
  · rintro ⟨_, _, same, silent⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact ⟨_, _, rfl, silent⟩

theorem respond_more (e : (app leaks).Execution) (who other : Player)
    (action : (app leaks).Action) :
    ∃ rest, (e.respond (app leaks) who action).logs other = e.logs other ++ rest := by
  obtain ⟨emitted, logs⟩ := respond_logs e who action
  rw [logs]
  by_cases same : other = who
  · subst same
    exact ⟨_, Function.update_self ..⟩
  · exact ⟨[], by rw [Function.update_of_ne same, List.append_nil]⟩

/-- **At each step the two players know whether Alice was silent at its first turn.** -/
theorem told : (app leaks).TurnInvariant (scheduler leaks) (fun _ _ _ => True)
    fun c => OnSchedule c ∧ Told c where
  respond remaining who e action valid _ := by
    refine ⟨onSchedule.respond remaining who e action valid.1 trivial, ?_⟩
    have past := (app leaks).respond_environmentRecall e who action
    obtain ⟨emitted, logs⟩ := respond_logs e who action
    cases valid.2 with
    | start position none_ pending ledger =>
        obtain ⟨place, acting⟩ := position.resolve_left (fun h => nomatch h.2)
        cases Option.some.inj acting
        have mine : (e.respond (app leaks) alice action).logs alice =
            [⟨e.observe (app leaks) alice, action, emitted⟩] := by
          rw [logs, Function.update_self, none_, List.nil_append]
        have silent : Silent (e.respond (app leaks) alice action) ↔ action = ⟨none⟩ := by
          unfold Silent
          rw [mine]
          constructor
          · rintro ⟨_, _, same, quiet⟩
            obtain ⟨rfl, _⟩ := List.cons.inj same
            exact quiet
          · exact fun quiet => ⟨_, _, rfl, quiet⟩
        refine .sent (by rw [past]; exact place) ?_ ?_ ?_
        · rw [logs, Function.update_of_ne (by decide), none_]
        · rcases action with ⟨_ | material⟩ <;> exact ledger
        · rcases action with ⟨_ | material⟩
          · exact .inl ⟨silent.mpr rfl, pending⟩
          · refine .inr ⟨silent.not.mpr (fun same => nomatch congrArg (·.transmission) same),
              _, congrArg (· ++ [_]) pending, rfl⟩
    | taken position bob_ some_ visible =>
        obtain ⟨place, acting⟩ := position.resolve_left (fun h => nomatch h.2)
        cases Option.some.inj acting
        have same := silent_append some_ (respond_more e bob alice action)
        refine .later (.inl ⟨by rw [past]; exact place, rfl⟩) ?_
          ⟨⟨e.observe (app leaks) bob, action, emitted⟩, [], ?_, ?_⟩
        · rw [logs, Function.update_of_ne (by decide)]
          exact some_
        · rw [logs, Function.update_self, bob_, List.nil_append]
        · rw [same]
          exact visible
    | later position some_ visible =>
        have place := position.resolve_left (fun h => nomatch h.2)
        have same := silent_append some_ (respond_more e who alice action)
        obtain ⟨entry, rest, known, visible⟩ := visible
        obtain ⟨more, longer⟩ := respond_more e who bob action
        refine .later (.inr (by rw [past]; exact place)) ?_ ⟨entry, rest ++ more, ?_, ?_⟩
        · obtain ⟨more, longer⟩ := respond_more e who alice action
          rw [longer]
          exact fun empty => some_ (List.append_eq_nil_iff.mp empty).1
        · rw [longer, known, List.cons_append]
        · rw [same]
          exact visible
  environment remaining e next cmd valid chosen moved := by
    refine ⟨onSchedule.environment remaining e next cmd valid.1 chosen moved, ?_⟩
    have count : next.environmentRecall.length = e.environmentRecall.length + 1 := by
      rw [(app leaks).environmentStep_environmentRecall e next cmd moved, List.length_append,
        List.length_singleton]
    have logs := (app leaks).environmentStep_recall e next cmd moved
    have silent : Silent next ↔ Silent e := by unfold Silent; rw [logs]
    have activated {who : Player} (is : cmd = .activate who) :
        next.network.pending = e.network.pending ∧ next.network.ledger = e.network.ledger := by
      subst is
      obtain ⟨_, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
      exact ⟨rfl, rfl⟩
    change cmd ∈ (command leaks e.environmentRecall.length _).support at chosen
    cases valid.2 with
    | start position none_ pending ledger =>
        have place := (position.resolve_right (fun h => nomatch h.2)).1
        rw [place] at chosen
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        obtain ⟨waiting, taken⟩ := activated rfl
        exact .start (.inr ⟨by rw [count, place], rfl⟩) (fun who => by rw [logs, none_])
          (waiting.trans pending) (taken.trans ledger)
    | sent position bob_ ledger alice_ =>
        rw [position] at chosen
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        have one : (e.logs alice).length + 0 = turns alice e.environmentRecall.length :=
          valid.1.turn alice
        have some_ : e.logs alice ≠ [] := fun empty => by
          rw [empty, position] at one
          cases one
        rw [(includeLatest_passive alice _).2.1]
        refine .taken (.inl ⟨by rw [count, position], rfl⟩) (by rw [logs, bob_])
          (by rw [logs]; exact some_) ?_
        rw [silent]
        rcases alice_ with ⟨quiet, pending⟩ | ⟨loud, message, pending, owner⟩
        · have idle : includeLatest alice (e.observeEnvironment (app leaks)) = .wait := by
            unfold includeLatest
            change (match e.network.pending.reverse.find? _ with
              | none => (.wait : (app leaks).Command) | some message => .include message.id) = _
            rw [pending]
            rfl
          rw [idle] at moved
          obtain ⟨_, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
          cases (PMF.mem_support_pure_iff _ _).mp reached
          exact iff_of_true ledger quiet
        · have pick : includeLatest alice (e.observeEnvironment (app leaks)) =
              .include message.id := by
            unfold includeLatest
            change (match e.network.pending.reverse.find? (fun m => m.sender == alice) with
              | none => (.wait : (app leaks).Command) | some message => .include message.id) = _
            rw [pending]
            simp [owner]
          rw [pick] at moved
          obtain ⟨_, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
          cases (PMF.mem_support_pure_iff _ _).mp reached
          have found : e.network.lookup message.id = some message := by
            unfold MessageNetwork.lookup
            rw [pending]
            simp
          refine iff_of_false (fun empty => ?_) loud
          change (e.includePending (app leaks) message.id).network.ledger = [] at empty
          unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending at empty
          rw [found] at empty
          exact absurd (List.append_eq_nil_iff.mp empty).2 (List.cons_ne_nil _ _)
    | taken position bob_ some_ visible =>
        have place := (position.resolve_right (fun h => nomatch h.2)).1
        rw [place] at chosen
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        obtain ⟨_, taken⟩ := activated rfl
        exact .taken (.inr ⟨by rw [count, place], rfl⟩) (by rw [logs, bob_])
          (by rw [logs]; exact some_) (by rw [taken, silent]; exact visible)
    | later position some_ visible =>
        refine .later (.inr ?_) (by rw [logs]; exact some_) (by rw [logs, silent]; exact visible)
        rw [count]
        omega

/-! ## The history with a silent first turn -/

variable (leaks) in
/-- The game of the ledger. -/
abbrev tree : ExecutionProtocol Player :=
  (menu leaks).protocol (initial leaks) horizon (scheduler leaks)

theorem mem_initial (state : (app leaks).State) (supported : state ∈ (initial leaks).support) :
    state = opened := by
  obtain ⟨source, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).mp supported
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp drawn
  rfl

/-- The facts about the calendar hold in all histories. -/
theorem history_facts (h : (tree leaks).History) {c : (app leaks).Control}
    (here : h.state = some c) : OnSchedule c ∧ Told c :=
  told.history (initial leaks) horizon (fun state supported => by
    obtain rfl := mem_initial state supported
    exact ⟨onSchedule_start, .start (.inl ⟨rfl, rfl⟩) (fun _ => rfl) rfl rfl⟩)
    ((menu leaks).toRawTrace _ _ _ h.trace) c here

variable (leaks) in
/-- The execution at Alice's first turn. -/
def asked : (app leaks).Execution :=
  (ReactiveApplication.Execution.initial (app leaks) opened).sampledActivation (app leaks) alice ∅

/-- With an empty pool, there is nothing to learn. -/
theorem first_step {next : (app leaks).Execution} {cmd : (app leaks).Command}
    (chosen : cmd ∈ (command leaks 0 ((ReactiveApplication.Execution.initial (app leaks)
      opened).observeEnvironment (app leaks))).support)
    (moved : next ∈ ((ReactiveApplication.Execution.initial (app leaks) opened).environmentStep
      (app leaks) cmd).support) : cmd = .activate alice ∧ next = asked leaks := by
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
  refine ⟨rfl, ?_⟩
  rw [ReactiveApplication.Execution.activation_samples] at moved
  obtain ⟨sample, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
  rfl

theorem legal_none {state : (app leaks).ProtocolState} (idle : (app leaks).actor state = none)
    (open_ : ¬ (app leaks).terminal state) :
    (tree leaks).Legal state fun _ => none :=
  ⟨open_, fun who => by
    change ¬ (app leaks).actor state = some who
    rw [idle]
    exact fun impossible => by cases impossible⟩

theorem joint_none {state : (app leaks).ProtocolState} (idle : (app leaks).actor state = none)
    {joint : Player → Option (app leaks).Action} (legal : (tree leaks).Legal state joint) :
    joint = fun _ => none := by
  funext who
  have here := legal.2 who
  cases chosen : joint who with
  | none => rfl
  | some action =>
      rw [chosen] at here
      have active : (app leaks).actor state = some who := here.1
      rw [idle] at active
      cases active

variable (leaks) in
def drawnHistory : (tree leaks).History :=
  (tree leaks).initHistory.extend (joint := fun _ => none)
    (target := some ⟨horizon, none, ReactiveApplication.Execution.initial (app leaks) opened⟩)
    (legal_none rfl id)
    ((PMF.mem_support_map_iff ..).mpr ⟨opened, (PMF.mem_support_map_iff ..).mpr
      ⟨start, (PMF.mem_support_pure_iff _ _).mpr rfl, rfl⟩, rfl⟩)

theorem asked_reached (sample) (drawn : sample ∈ ((app leaks).observePending alice
    ((ReactiveApplication.Execution.initial (app leaks) opened).observationContext
      (app leaks))).support) :
    some (⟨10, some alice, asked leaks⟩ : (app leaks).Control) ∈
      ((app leaks).transition (initial leaks) horizon (scheduler leaks)
        (drawnHistory leaks).state fun _ => none).support := by
  refine (PMF.mem_support_bind_iff ..).mpr ⟨.activate alice,
    (PMF.mem_support_pure_iff _ _).mpr rfl, (PMF.mem_support_map_iff ..).mpr
      ⟨asked leaks, ?_, rfl⟩⟩
  rw [ReactiveApplication.Execution.activation_samples]
  exact (PMF.mem_support_map_iff ..).mpr ⟨sample, drawn, rfl⟩

variable (leaks) in
def askedHistory : (tree leaks).History :=
  (drawnHistory leaks).extend (joint := fun _ => none)
    (target := some ⟨10, some alice, asked leaks⟩)
    (legal_none rfl fun done => Nat.succ_ne_zero 10 done.1)
    (asked_reached _ (PMF.support_nonempty _).choose_spec)

theorem silent_legal : (tree leaks).Legal (askedHistory leaks).state
    fun who => if who = alice then some ⟨none⟩ else none := by
  refine ⟨fun done => Nat.succ_ne_zero 9 done.1, fun who => ?_⟩
  cases who
  · exact ⟨rfl, (ReactiveApplication.ResponseMenu.fromSubmissions_mem ..).mpr trivial⟩
  · exact fun impossible => by cases impossible

variable (leaks) in
/-- The execution after Alice's silent first turn. -/
abbrev silence : (app leaks).Execution := (asked leaks).respond (app leaks) alice ⟨none⟩

variable (leaks) in
/-- **The history in which Alice has been silent at its first turn.** -/
def silentHistory : (tree leaks).History :=
  (askedHistory leaks).extend (target := some ⟨10, none, silence leaks⟩) silent_legal
    ((PMF.mem_support_pure_iff _ _).mpr rfl)

theorem extend_congr {E : ExecutionProtocol Player} {h other : E.History}
    {joint action : ∀ who, Option (E.Action who)} {target reached : E.State}
    {legal : E.Legal h.state joint} {legal' : E.Legal other.state action}
    {realized : target ∈ (E.step h.state ⟨joint, legal⟩).support}
    {realized' : reached ∈ (E.step other.state ⟨action, legal'⟩).support}
    (prior : h = other) (same : joint = action) (state : target = reached) :
    h.extend legal realized = other.extend legal' realized' := by
  subst prior same state
  rfl

/-- There is one empty history. -/
theorem eq_init (h : (tree leaks).History) (here : h.state = none) :
    h = (tree leaks).initHistory := by
  rcases h with ⟨state, trace⟩
  cases trace with
  | start => rfl
  | @extend before _ prior joint legal realized =>
      cases here
      cases before with
      | none =>
          obtain ⟨_, _, impossible⟩ := (PMF.mem_support_map_iff ..).mp realized
          cases impossible
      | some c =>
          rcases c with ⟨_ | remaining, _ | who, e⟩
          · exact (legal.1 ⟨rfl, rfl⟩).elim
          · cases (PMF.mem_support_pure_iff _ _).mp realized
          · obtain ⟨_, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp realized
            obtain ⟨_, _, impossible⟩ := (PMF.mem_support_map_iff ..).mp moved
            cases impossible
          · cases (PMF.mem_support_pure_iff _ _).mp realized

/-- There is one history before the first command. -/
theorem eq_drawn (h : (tree leaks).History) {remaining : ℕ} {e : (app leaks).Execution}
    (here : h.state = some ⟨remaining, none, e⟩) (first : e.environmentRecall.length = 0) :
    h = drawnHistory leaks := by
  rcases h with ⟨state, trace⟩
  cases trace with
  | start => cases here
  | @extend before _ prior joint legal realized =>
      cases here
      cases before with
      | none =>
          obtain ⟨_, supported, same⟩ := (PMF.mem_support_map_iff ..).mp realized
          obtain rfl := mem_initial _ supported
          exact extend_congr (h := ⟨none, prior⟩) (eq_init _ rfl) (joint_none rfl legal) same.symm
      | some c =>
          have facts := (history_facts ⟨_, prior⟩ rfl).1
          rcases c with ⟨_ | left, _ | who, before⟩
          · exact (legal.1 ⟨rfl, rfl⟩).elim
          · cases (PMF.mem_support_pure_iff _ _).mp realized
            have acts := facts.acts who rfl
            change (before.respond (app leaks) who _).environmentRecall.length = 0 at first
            rw [(app leaks).respond_environmentRecall before who _] at first
            change Acts who before.environmentRecall.length at acts
            rw [first] at acts
            cases who <;> rcases acts with acts | acts <;> cases acts
          · obtain ⟨cmd, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp realized
            obtain ⟨next, stepped, same⟩ := (PMF.mem_support_map_iff ..).mp moved
            have executions : next = e :=
              congrArg ReactiveApplication.Control.execution (Option.some.inj same)
            subst executions
            rw [(app leaks).environmentStep_environmentRecall before _ cmd stepped,
              List.length_append] at first
            cases first
          · cases (PMF.mem_support_pure_iff _ _).mp realized
            have acts := facts.acts who rfl
            change (before.respond (app leaks) who _).environmentRecall.length = 0 at first
            rw [(app leaks).respond_environmentRecall before who _] at first
            change Acts who before.environmentRecall.length at acts
            rw [first] at acts
            cases who <;> rcases acts with acts | acts <;> cases acts

/-- There is one history that ends at Alice's first turn. -/
theorem eq_asked (h : (tree leaks).History) {remaining : ℕ} {e : (app leaks).Execution}
    (here : h.state = some ⟨remaining, some alice, e⟩) (first : e.logs alice = []) :
    h = askedHistory leaks := by
  have facts := (history_facts h here).1
  have position : e.environmentRecall.length = 1 := by
    have turn : (e.logs alice).length + 1 = turns alice e.environmentRecall.length :=
      facts.turn alice
    rcases (show Acts alice e.environmentRecall.length from facts.acts alice rfl) with place | place
    · exact place
    · rw [first, place] at turn
      cases turn
  rcases h with ⟨state, trace⟩
  cases trace with
  | start => cases here
  | @extend before _ prior joint legal realized =>
      cases here
      cases before with
      | none =>
          obtain ⟨_, _, impossible⟩ := (PMF.mem_support_map_iff ..).mp realized
          cases impossible
      | some c =>
          rcases c with ⟨_ | left, _ | who, before⟩
          · exact (legal.1 ⟨rfl, rfl⟩).elim
          · cases (PMF.mem_support_pure_iff _ _).mp realized
          · obtain ⟨cmd, chosen, moved⟩ := (PMF.mem_support_bind_iff ..).mp realized
            obtain ⟨next, stepped, same⟩ := (PMF.mem_support_map_iff ..).mp moved
            have origin : before.environmentRecall.length = 0 := by
              have executions : next = e :=
                congrArg ReactiveApplication.Control.execution (Option.some.inj same)
              rw [← executions, (app leaks).environmentStep_environmentRecall before _ cmd stepped,
                List.length_append, List.length_singleton] at position
              omega
            have prior_eq := eq_drawn ⟨_, prior⟩ rfl origin
            have states := congrArg History.state prior_eq
            obtain rfl : left = 10 := Nat.succ.inj
              (congrArg ReactiveApplication.Control.remaining (Option.some.inj states))
            obtain rfl : before = ReactiveApplication.Execution.initial (app leaks) opened :=
              congrArg ReactiveApplication.Control.execution (Option.some.inj states)
            obtain ⟨rfl, rfl⟩ := first_step chosen stepped
            exact extend_congr (h := ⟨_, prior⟩) prior_eq (joint_none rfl legal) same.symm
          · cases (PMF.mem_support_pure_iff _ _).mp realized

/-- Alice's first turn is over in this history, and Alice was silent. -/
def SilentAt (h : (tree leaks).History) : Prop :=
  ∃ c : (app leaks).Control, h.state = some c ∧ Silent c.execution

theorem silent_nonempty {e : (app leaks).Execution} (silent : Silent e) : e.logs alice ≠ [] := by
  obtain ⟨_, _, same, _⟩ := silent
  rw [same]
  exact List.cons_ne_nil _ _

/-- Every history in which Alice was silent continues the one that ends there. -/
theorem reaches_of_silent (h : (tree leaks).History) (silent : SilentAt h) :
    (tree leaks).HistoryReaches (silentHistory leaks) h := by
  rcases h with ⟨state, trace⟩
  induction trace with
  | start =>
      obtain ⟨_, impossible, _⟩ := silent
      cases impossible
  | @extend before target prior joint legal realized ih =>
      by_cases earlier : SilentAt ⟨before, prior⟩
      · obtain ⟨fuel, path⟩ := ih earlier
        exact ⟨fuel + 1, path.trans (.step joint legal realized (.refl 0 _))⟩
      · obtain ⟨c, here, silent⟩ := silent
        cases here
        cases before with
        | none =>
            obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff ..).mp realized
            cases same
            exact (silent_nonempty silent rfl).elim
        | some control =>
            rcases control with ⟨left, _ | who, e⟩
            · cases left with
              | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
              | succ left =>
                  obtain ⟨cmd, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp realized
                  obtain ⟨next, stepped, same⟩ := (PMF.mem_support_map_iff ..).mp moved
                  cases same
                  have logs := (app leaks).environmentStep_recall e next cmd stepped
                  refine (earlier ⟨_, rfl, ?_⟩).elim
                  change ∃ entry rest, e.logs alice = entry :: rest ∧ _
                  rw [← logs]
                  exact silent
            · cases (PMF.mem_support_pure_iff _ _).mp realized
              change Silent (e.respond (app leaks) who ((joint who).getD ⟨none⟩)) at silent
              by_cases first : e.logs alice = []
              · obtain ⟨emitted, logs⟩ := respond_logs e who ((joint who).getD ⟨none⟩)
                have turn : who = alice := by
                  by_contra other
                  refine silent_nonempty silent ?_
                  rw [logs, Function.update_of_ne (fun same => other same.symm), first]
                subst turn
                have prior_eq := eq_asked ⟨_, prior⟩ rfl first
                obtain ⟨entry, rest, same, quiet⟩ := silent
                rw [logs, Function.update_self, first] at same
                obtain ⟨rfl, _⟩ := List.cons.inj same
                change (joint alice).getD ⟨none⟩ = ⟨none⟩ at quiet
                have actions : joint = fun who => if who = alice then some ⟨none⟩ else none := by
                  funext who
                  have here := legal.2 who
                  cases who with
                  | false =>
                      cases chosen : joint false with
                      | none =>
                          rw [chosen] at here
                          exact (here rfl).elim
                      | some action =>
                          rw [show joint alice = some action from chosen] at quiet
                          exact congrArg some quiet
                  | true =>
                      cases chosen : joint true with
                      | none => rfl
                      | some action =>
                          rw [chosen] at here
                          cases here.1
                have states := congrArg History.state prior_eq
                have control := Option.some.inj states
                obtain rfl : left = 10 := congrArg ReactiveApplication.Control.remaining control
                obtain rfl : e = asked leaks :=
                  congrArg ReactiveApplication.Control.execution control
                have same := extend_congr (h := ⟨_, prior⟩) (other := askedHistory leaks)
                  (legal := legal) (legal' := silent_legal) (realized := realized)
                  (realized' := (PMF.mem_support_pure_iff _ _).mpr rfl) prior_eq actions
                  (congrArg (fun action => some (⟨10, none,
                    (asked leaks).respond (app leaks) alice action⟩ : (app leaks).Control)) quiet)
                change (tree leaks).HistoryReaches (silentHistory leaks)
                  ((⟨_, prior⟩ : (tree leaks).History).extend legal realized)
                rw [same]
                exact ⟨0, .refl 0 _⟩
              · exact (earlier ⟨_, rfl, (silent_append first (respond_more e who alice _)).mp
                  silent⟩).elim

theorem silent_of_reaches {fuel : ℕ} {h target : (tree leaks).History}
    (path : (tree leaks).ReachesWithin fuel h target) (silent : SilentAt h) : SilentAt target := by
  induction path with
  | refl => exact silent
  | @step fuel h target joint legal reached realized rest ih =>
      refine ih ?_
      obtain ⟨⟨left, actor, e⟩, here, silent⟩ := silent
      rcases h with ⟨state, trace⟩
      cases here
      change ∃ c : (app leaks).Control, reached = some c ∧ Silent c.execution
      cases actor with
      | none =>
          cases left with
          | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
          | succ left =>
              obtain ⟨cmd, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp realized
              obtain ⟨next, stepped, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
              refine ⟨_, rfl, ?_⟩
              change ∃ entry rest, next.logs alice = entry :: rest ∧ _
              rw [(app leaks).environmentStep_recall e next cmd stepped]
              exact silent
      | some who =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp realized
          exact ⟨_, rfl, (silent_append (silent_nonempty silent)
            (respond_more e who alice _)).mpr silent⟩

theorem silentHistory_silent : SilentAt (silentHistory leaks) :=
  ⟨_, rfl, _, _, rfl, rfl⟩

/-- **Alice's silence starts a subgame**, for every observation rule of the network. -/
theorem silence_subgame :
    ((menu leaks).information (initial leaks) horizon (scheduler leaks)).IsSubgameRoot
      (silentHistory leaks) := by
  rintro who inside outside ⟨_, path⟩ _ active _ active' same
  refine reaches_of_silent outside ?_
  obtain ⟨⟨left, actor, e⟩, here, silent⟩ := silent_of_reaches path silentHistory_silent
  have told_ := (history_facts inside here).2
  change ((menu leaks).signals _ _ _).infoOf who inside.trace =
    ((menu leaks).signals _ _ _).infoOf who outside.trace at same
  rw [(menu leaks).info, (menu leaks).info, here] at same
  change (app leaks).actor inside.state = some who at active
  change (app leaks).actor outside.state = some who at active'
  rw [here] at active
  obtain rfl : actor = some who := active
  cases there : outside.state with
  | none =>
      rw [there] at active'
      cases active'
  | some control =>
      rcases control with ⟨left', actor', e'⟩
      rw [there] at active' same
      obtain rfl : actor' = some who := active'
      have told_' := (history_facts outside there).2
      refine ⟨_, there, ?_⟩
      have info : (e.logs who, e.observe (app leaks) who) =
          (e'.logs who, e'.observe (app leaks) who) := by
        change (if some who = some who then some _ else none) =
          (if some who = some who then some _ else none) at same
        rw [ite_eq_left rfl, ite_eq_left rfl] at same
        exact Option.some.inj same
      have logs := congrArg Prod.fst info
      have views := congrArg Prod.snd info
      change e.logs who = e'.logs who at logs
      cases who with
      | false =>
          change ∃ entry rest, e'.logs alice = entry :: rest ∧ _
          rw [← logs]
          exact silent
      | true =>
          have ledgers : e.network.ledger = e'.network.ledger :=
            congrArg (fun view : (app leaks).PlayerView => view.messages.ledger) views
          cases told_ with
          | start position => rcases position with ⟨_, impossible⟩ | ⟨_, impossible⟩ <;>
              cases impossible
          | taken _ bob_ _ visible =>
              cases told_' with
              | start position => rcases position with ⟨_, impossible⟩ | ⟨_, impossible⟩ <;>
                  cases impossible
              | taken _ _ _ visible' =>
                  exact visible'.mp (ledgers ▸ visible.mpr silent)
              | later _ _ visible' =>
                  obtain ⟨_, _, known, _⟩ := visible'
                  rw [← logs, bob_] at known
                  cases known
          | later _ _ visible =>
              obtain ⟨entry, rest, known, visible⟩ := visible
              cases told_' with
              | start position => rcases position with ⟨_, impossible⟩ | ⟨_, impossible⟩ <;>
                  cases impossible
              | taken _ bob_ _ _ =>
                  rw [logs, bob_] at known
                  cases known
              | later _ _ visible' =>
                  obtain ⟨entry', rest', known', visible'⟩ := visible'
                  rw [← logs, known] at known'
                  obtain ⟨rfl, _⟩ := List.cons.inj known'
                  exact visible'.mp (visible.mpr silent)

end Vegas.Examples.WaitingGame
