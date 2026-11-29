module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerGame

@[expose] public section

/-! # Authentic admission provenance in tick-ledger play -/

noncomputable section

namespace VegasExperiments.TickLedger

open Interaction GameTheory.Math.Probability

variable {Player Builder Watcher Input Body App : Type}
  [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]

local notation "World" => State Player Builder Watcher Body App
local notation "Packet" => Envelope Player Watcher Body
local notation "Move" => Request Player Watcher Input
local notation "Entry" => Admission Player Watcher Body

variable (service : Service Player Builder Watcher Input Body)
  (contract : Contract Player Watcher Input Body App)

/-- The codec can change private application state and encode a wire body.
The ledger authenticates the author and assigns its next serial. -/
def State.Logged (state : World) (packet : Packet) : Prop :=
  ∃ entry ∈ state.admissions, entry.envelope = packet

structure State.Authenticated (state : World) : Prop where
  serial : ∀ entry ∈ state.admissions, entry.envelope.id.2 < state.serial entry.envelope.id.1
  identity : ∀ first ∈ state.admissions, ∀ second ∈ state.admissions,
    first.envelope.id = second.envelope.id → first = second
  inbox : ∀ who packet, packet ∈ state.inbox who → state.Logged packet
  chain : ∀ packet, packet ∈ state.chain.flatMap Block.transactions → state.Logged packet

omit [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher] in
theorem start_authenticated (app : App) : (State.start (Builder := Builder) app :
    World).Authenticated := by
  constructor <;> simp [State.start]

omit [DecidableEq Builder] in
theorem State.admitted_entry (state : World) (id : Id Player Watcher) (packet : Packet)
    (lookup : state.admitted id = some packet) :
    ∃ entry ∈ state.admissions, entry.envelope = packet ∧ entry.envelope.id = id := by
  obtain ⟨entry, location, rfl⟩ := Option.map_eq_some_iff.mp lookup
  exact ⟨entry, List.mem_of_find?_eq_some location, rfl,
    of_decide_eq_true (List.find?_some
      (p := fun candidate : Entry => decide (candidate.envelope.id = id)) location)⟩

omit [DecidableEq Builder] in
theorem State.Authenticated.admitted {state : World} (auth : state.Authenticated)
    (entry : Entry) (member : entry ∈ state.admissions) :
    state.admitted entry.envelope.id = some entry.envelope := by
  have found : (state.admissions.find? fun candidate =>
      decide (candidate.envelope.id = entry.envelope.id)).isSome :=
    List.find?_isSome.mpr ⟨entry, member, by simp⟩
  obtain ⟨chosen, located⟩ := Option.isSome_iff_exists.mp found
  have same := auth.identity chosen (List.mem_of_find?_eq_some located) entry member
    (of_decide_eq_true (List.find?_some
      (p := fun candidate : Entry => decide (candidate.envelope.id = entry.envelope.id)) located))
  unfold State.admitted
  rw [located, same]
  rfl

omit [DecidableEq Builder] in
/-- Every item a sender can cite is an authenticated admission, including
items recovered from the public archive. -/
theorem State.Authenticated.availableEvidence {state : World} (auth : state.Authenticated)
    (close : Nat) (release : Option Nat) (who : Author Player Watcher)
    (packet : Packet) (member : packet ∈ state.availableEvidence close release who) :
    state.Logged packet := by
  rcases List.mem_append.mp member with known | archived
  · unfold State.known at known
    rcases List.mem_append.mp known with earlier | chain
    · rcases List.mem_append.mp earlier with inbox | own
      · exact auth.inbox _ packet inbox
      · obtain ⟨entry, recorded, equality⟩ := List.mem_map.mp (List.mem_filter.mp own).1
        exact ⟨entry, recorded, equality⟩
    · exact auth.chain packet chain
  · obtain ⟨entry, included, equality⟩ := List.mem_map.mp archived
    have recorded : entry ∈ state.admissions := by
      unfold State.archiveAt at included
      split at included
      · exact (List.mem_filter.mp included).1
      · cases included
    exact ⟨entry, recorded, equality⟩

omit [DecidableEq Builder] in
theorem State.request_keeps_entry (state : World) (who : Author Player Watcher)
    (request : Move) (entry : Entry) (member : entry ∈ state.admissions) :
    entry ∈ (state.request service.close service.archiveRelease
      contract.encode who request).admissions := by
  cases request with
  | wait => exact member
  | relay =>
      simp only [State.request]
      split <;> exact member
  | send => exact List.mem_append_left _ member

omit [DecidableEq Builder] in
theorem State.request_clock_chain (state : World) (who : Author Player Watcher)
    (request : Move) :
    let current := state.request service.close service.archiveRelease contract.encode who request
    current.clock = state.clock ∧ current.chain = state.chain := by
  cases request with
  | wait | send => exact ⟨rfl, rfl⟩
  | relay =>
      simp only [State.request]
      split <;> exact ⟨rfl, rfl⟩

omit [DecidableEq Builder] in
theorem State.request_serial_of_ne (state : World) (who other : Author Player Watcher)
    (different : who ≠ other) (request : Move) :
    (state.request service.close service.archiveRelease contract.encode
      who request).serial other = state.serial other := by
  cases request with
  | wait => rfl
  | send => exact ite_eq_right (Ne.symm different)
  | relay =>
      simp only [State.request]
      split <;> rfl

omit [DecidableEq Builder] in
theorem State.Authenticated.request {state : World} (auth : state.Authenticated)
    (who : Author Player Watcher) (request : Move) :
    (state.request service.close service.archiveRelease contract.encode
      who request).Authenticated := by
  cases request with
  | wait => exact auth
  | relay =>
      simp only [State.request]
      split <;> exact ⟨auth.serial, auth.identity, auth.inbox, auth.chain⟩
  | send fee input =>
      let body := (contract.encode state.app who
        (state.availableEvidence service.close service.archiveRelease who) input).2
      let entry : Entry := ⟨state.clock, ⟨(who, state.serial who), ⟨fee, body⟩⟩⟩
      have separate (older : Entry) (member : older ∈ state.admissions) :
          older.envelope.id ≠ entry.envelope.id := by
        intro same
        have prior := auth.serial older member
        rw [same] at prior
        exact (Nat.lt_irrefl _) prior
      constructor
      · intro admitted member
        change admitted ∈ state.admissions ++ [entry] at member
        change admitted.envelope.id.2 < (if admitted.envelope.id.1 = who then
          state.serial who + 1 else state.serial admitted.envelope.id.1)
        rcases List.mem_append.mp member with older | fresh
        · have small := auth.serial admitted older
          split
          · rename_i equality
            rw [equality] at small
            omega
          · exact small
        · cases List.mem_singleton.mp fresh
          simp only [entry, ite_true]
          exact Nat.lt_succ_self _
      · intro first firstMem second secondMem same
        change first ∈ state.admissions ++ [entry] at firstMem
        change second ∈ state.admissions ++ [entry] at secondMem
        rcases List.mem_append.mp firstMem with firstOld | firstNew <;>
          rcases List.mem_append.mp secondMem with secondOld | secondNew
        · exact auth.identity first firstOld second secondOld same
        · cases List.mem_singleton.mp secondNew
          exact (separate first firstOld same).elim
        · cases List.mem_singleton.mp firstNew
          exact (separate second secondOld same.symm).elim
        · exact (List.mem_singleton.mp firstNew).trans (List.mem_singleton.mp secondNew).symm
      · intro peer packet held
        obtain ⟨older, member, same⟩ := auth.inbox peer packet held
        exact ⟨older, List.mem_append_left _ member, same⟩
      · intro packet published
        obtain ⟨older, member, same⟩ := auth.chain packet published
        exact ⟨older, List.mem_append_left _ member, same⟩

private theorem deliver_authenticated (state : World) (auth : state.Authenticated)
    (delivery : Delivery Player Builder Watcher) :
    (state.deliver delivery).Authenticated := by
  unfold State.deliver
  split
  · exact auth
  · rename_i packet lookup
    split
    · exact auth
    · refine ⟨auth.serial, auth.identity, ?_, auth.chain⟩
      intro who copy received
      change copy ∈ (if who = delivery.1 then
        state.inbox who ++ [packet] else state.inbox who) at received
      split at received
      · rcases List.mem_append.mp received with held | new
        · exact auth.inbox who copy held
        · cases List.mem_singleton.mp new
          obtain ⟨entry, member, same, _⟩ := state.admitted_entry delivery.2 packet lookup
          exact ⟨entry, member, same⟩
      · exact auth.inbox who copy received

omit [DecidableEq Builder] in
private theorem publish_authenticated (state : World) (auth : state.Authenticated)
    (who : Builder) (capacity : Nat) (nominations : List (Id Player Watcher)) :
    (state.publish contract who (state.proposal who capacity nominations)).Authenticated := by
  refine ⟨auth.serial, auth.identity, auth.inbox, ?_⟩
  intro packet published
  change packet ∈ (state.chain ++ [_]).flatMap Block.transactions at published
  rw [List.flatMap_append, List.flatMap_singleton] at published
  rcases List.mem_append.mp published with old | new
  · exact auth.chain packet old
  · exact auth.inbox (.builder who) packet (state.proposal_mem_local who capacity nominations
      packet new)

theorem State.Authenticated.fold_deliver {state : World} (auth : state.Authenticated)
    (batch : List (Delivery Player Builder Watcher)) :
    (batch.foldl State.deliver state).Authenticated := by
  induction batch generalizing state with
  | nil => exact auth
  | cons head rest induction => exact induction (deliver_authenticated _ auth head)

omit [DecidableEq Builder] in
private theorem request_append (state : World) (who : Author Player Watcher) (request : Move) :
    ∃ fresh, (state.request service.close service.archiveRelease contract.encode
        who request).admissions = state.admissions ++ fresh ∧
      (∀ entry ∈ fresh, entry.sentAt = state.clock) ∧ fresh.length ≤ 1 := by
  cases request with
  | wait => exact ⟨[], by simp [State.request]⟩
  | relay =>
      simp only [State.request]
      split <;> exact ⟨[], by simp⟩
  | send fee input =>
      refine ⟨[_], rfl, ?_, by simp⟩
      intro entry member
      cases List.mem_singleton.mp member
      rfl

variable [Fintype Player] [Fintype Watcher]

omit [Fintype Watcher] [DecidableEq Builder] in
theorem Service.submitPlayers_of_other_wait (state : World) (joint : Player → Move)
    (who : Player) (idle : ∀ other, other ≠ who → joint other = .wait) :
    service.submitPlayers contract.encode state joint =
      state.request service.close service.archiveRelease contract.encode
        (.inl who) (joint who) := by
  let request (world : World) (player : Player) :=
    world.request service.close service.archiveRelease contract.encode (.inl player) (joint player)
  have quiet (players : List Player) (absent : who ∉ players) (world : World) :
      players.foldl request world = world := by
    induction players with
    | nil => rfl
    | cons first rest induction =>
        have different : first ≠ who := fun same => absent (by simp [same])
        have kept : request world first = world := by
          simp only [request, idle first different, State.request]
        rw [List.foldl_cons, kept]
        exact induction (fun member => absent (List.mem_cons_of_mem _ member))
  have once (players : List Player) (found : who ∈ players) (unique : players.Nodup) :
      players.foldl request state = request state who := by
    induction players with
    | nil => cases found
    | cons first rest induction =>
        rw [List.foldl_cons]
        rcases List.nodup_cons.mp unique with ⟨absent, distinct⟩
        by_cases same : first = who
        · subst first
          exact quiet rest absent _
        · have kept : request state first = state := by
            simp only [request, idle first same, State.request]
          rw [kept]
          exact induction ((List.mem_cons.mp found).resolve_left (Ne.symm same)) distinct
  exact once _ (Finset.mem_toList.mpr (Finset.mem_univ who)) (Finset.nodup_toList _)

/-- Carry a fact about the authored player batch through every watcher request. -/
theorem Service.submit_of_players (valid : World → Prop)
    (stable : ∀ state who request, valid state →
      valid (state.request service.close service.archiveRelease contract.encode (.inr who) request))
    (state : World) (joint : Player → Move)
    (holds : valid (service.submitPlayers contract.encode state joint))
    (submitted : World)
    (reached : submitted ∈ (service.submit contract.encode state joint).support) :
    valid submitted := by
  have watchers (remaining : List Watcher) (law : PMF World)
      (before : ∀ world ∈ law.support, valid world)
      (reached : submitted ∈ (remaining.foldl (fun law who => law.bind fun current =>
        (service.watch who (state.watcherView service.close service.archiveRelease who)).map
          (current.request service.close service.archiveRelease contract.encode (.inr who)))
        law).support) : valid submitted := by
    induction remaining generalizing law with
    | nil => exact before _ reached
    | cons who rest induction =>
        refine induction _ (fun world moved => ?_) reached
        obtain ⟨current, supporting, responded⟩ := (PMF.mem_support_bind_iff _ _ _).mp moved
        obtain ⟨action, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp responded
        exact stable current who action (before current supporting)
  apply watchers _ _ _ reached
  intro world started
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp started
  exact holds

/-- Each admission phase is a finite sequence of local requests, so any
request invariant propagates through every supported authored batch. -/
theorem Service.submit_batch_invariant (valid : World → Prop)
    (state : World) (joint : Player → Move)
    (player : ∀ current who, valid current → valid (current.request service.close
      service.archiveRelease contract.encode (.inl who) (joint who)))
    (watcher : ∀ current who request, valid current → valid (current.request service.close
      service.archiveRelease contract.encode (.inr who) request))
    (holds : valid state)
    (submitted : World)
    (reached : submitted ∈ (service.submit contract.encode state joint).support) :
    valid submitted := by
  have players (remaining : List Player) (current : World) (holds : valid current) :
      valid (remaining.foldl (fun current who =>
        current.request service.close service.archiveRelease contract.encode (.inl who)
          (joint who)) current) := by
    induction remaining generalizing current with
    | nil => exact holds
    | cons who rest induction => exact induction _ (player current who holds)
  exact service.submit_of_players contract valid watcher state joint
    (players _ state holds) submitted reached

theorem Service.submit_preserves (valid : World → Prop)
    (stable : ∀ state who request, valid state →
      valid (state.request service.close service.archiveRelease contract.encode who request))
    (state : World) (joint : Player → Move) (holds : valid state)
    (submitted : World)
    (reached : submitted ∈ (service.submit contract.encode state joint).support) :
    valid submitted :=
  service.submit_batch_invariant contract valid state joint
    (fun current who => stable current (.inl who) (joint who))
    (fun current who => stable current (.inr who)) holds submitted reached

/-- A newly logged envelope was encoded in a request of this batch. Any
projection preserved by admission agrees with the batch's initial snapshot. -/
theorem Service.newAdmission_encoding {Projection : Type}
    (project : App → Projection)
    (stable : ∀ app author known input,
      project (contract.encode app author known input).1 = project app)
    (state submitted : World) (joint : Player → Move)
    (reached : submitted ∈ (service.submit contract.encode state joint).support)
    (entry : Entry) (registered : entry ∈ submitted.admissions)
    (fresh : entry ∉ state.admissions) :
    ∃ app author known price input,
      project app = project state.app ∧
      entry.envelope.sender = author ∧
      entry.envelope.payload.body = (contract.encode app author known input).2 ∧
      ∀ who, author = .inl who → joint who = .send price input := by
  let valid (current : World) := project current.app = project state.app ∧
    ∀ entry ∈ current.admissions, entry ∉ state.admissions →
      ∃ app author known price input, project app = project state.app ∧
        entry.envelope.sender = author ∧
        entry.envelope.payload.body = (contract.encode app author known input).2 ∧
        ∀ who, author = .inl who → joint who = .send price input
  have step (current : World) (author : Author Player Watcher) (request : Move)
      (actual : ∀ who, author = .inl who → request = joint who) (prior : valid current) :
      valid (current.request service.close service.archiveRelease
        contract.encode author request) := by
    cases request with
    | wait => exact prior
    | relay =>
        simp only [State.request]
        split <;> exact prior
    | send fee input =>
        refine ⟨(stable _ _ _ _).trans prior.1, ?_⟩
        intro entry member fresh
        change entry ∈ current.admissions ++ [_] at member
        rcases List.mem_append.mp member with priorEntry | freshEntry
        · exact prior.2 entry priorEntry fresh
        · obtain rfl := List.mem_singleton.mp freshEntry
          exact ⟨current.app, author, _, fee, input, prior.1, rfl, rfl,
            fun who same => (actual who same).symm⟩
  have maintained : valid submitted :=
    service.submit_batch_invariant contract valid state joint
      (fun current who => step current (.inl who) (joint who)
        (fun _ same => congrArg joint (Sum.inl.inj same)))
      (fun current who request => step current (.inr who) request
        (fun _ same => by cases same))
      ⟨rfl, fun _ member fresh => (fresh member).elim⟩ submitted reached
  exact maintained.2 entry registered fresh

theorem Service.submit_clock_chain (state : World) (joint : Player → Move)
    (submitted : World)
    (reached : submitted ∈ (service.submit contract.encode state joint).support) :
    submitted.clock = state.clock ∧ submitted.chain = state.chain := by
  apply service.submit_preserves contract
    (fun world => world.clock = state.clock ∧ world.chain = state.chain)
    _ state joint ⟨rfl, rfl⟩ submitted reached
  rintro world author response ⟨clock, chain⟩
  have step := world.request_clock_chain service contract author response
  exact ⟨step.1.trans clock, step.2.trans chain⟩

/-- At most one new envelope per author enters the current slot. Relays
do not consume an admission, including relays of previously held traffic. -/
theorem Service.submit_new_admissions (state : World) (joint : Player → Move)
    (submitted : World)
    (reached : submitted ∈ (service.submit contract.encode state joint).support) :
    ∃ fresh, submitted.admissions = state.admissions ++ fresh ∧
      (∀ entry ∈ fresh, entry.sentAt = state.clock) ∧
      fresh.length ≤ Fintype.card Player + Fintype.card Watcher := by
  let available (limit : Nat) (world : World) :=
    ∃ fresh, world.admissions = state.admissions ++ fresh ∧
      (∀ entry ∈ fresh, entry.sentAt = state.clock) ∧
      fresh.length ≤ limit ∧ world.clock = state.clock
  have request (limit : Nat) (world : World) (author : Author Player Watcher) (action : Move)
      (valid : available limit world) :
      available (limit + 1)
        (world.request service.close service.archiveRelease contract.encode author action) := by
    obtain ⟨prior, recorded, stamps, bounded, time⟩ := valid
    obtain ⟨issued, appended, fresh, count⟩ := request_append service contract world author action
    refine ⟨prior ++ issued, by rw [appended, recorded, List.append_assoc],
      ?_, by rw [List.length_append]; omega, ?_⟩
    · intro entry member
      rcases List.mem_append.mp member with old | new
      · exact stamps entry old
      · exact (fresh entry new).trans time
    · exact (world.request_clock_chain service contract author action).1.trans time
  have players (suffix : List Player) (prefixSize : Nat)
      (world : World) (valid : available prefixSize world) :
      available (prefixSize + suffix.length) (suffix.foldl (fun st who =>
        st.request service.close service.archiveRelease contract.encode (.inl who)
          (joint who)) world) := by
    induction suffix generalizing prefixSize world with
    | nil => simpa only [List.length_nil, List.foldl_nil, Nat.add_zero] using valid
    | cons who rest induction =>
        have count : prefixSize + 1 + rest.length = prefixSize + (rest.length + 1) := by omega
        simpa only [List.length_cons, List.foldl_cons, count] using
          induction (prefixSize + 1) _ (request prefixSize world (.inl who) (joint who) valid)
  have watchers (suffix : List Watcher) (prefixSize : Nat) (law : PMF World)
      (valid : ∀ world ∈ law.support, available prefixSize world)
      (reached : submitted ∈ (suffix.foldl (fun law who => law.bind fun current =>
        (service.watch who (state.watcherView service.close service.archiveRelease who)).map
          (current.request service.close service.archiveRelease contract.encode (.inr who)))
        law).support) :
      available (prefixSize + suffix.length) submitted := by
    induction suffix generalizing prefixSize law with
    | nil => simpa only [List.length_nil, Nat.add_zero] using valid _ reached
    | cons who rest induction =>
        let submittedHere := law.bind fun current =>
          (service.watch who (state.watcherView service.close service.archiveRelease who)).map
            (current.request service.close service.archiveRelease contract.encode (.inr who))
        have nextValid (world : World) (response : world ∈ submittedHere.support) :
            available (prefixSize + 1) world := by
          obtain ⟨previous, included, chosen⟩ := (PMF.mem_support_bind_iff _ _ _).mp response
          obtain ⟨action, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp chosen
          exact request prefixSize previous (.inr who) action (valid previous included)
        have count : prefixSize + 1 + rest.length = prefixSize + (rest.length + 1) := by omega
        simpa only [List.length_cons, count] using
          induction (prefixSize + 1) submittedHere nextValid reached
  have playerBatch : available (Fintype.card Player) (service.submitPlayers
      contract.encode state joint) := by
    simpa only [Service.submitPlayers, zero_add, Finset.length_toList, Finset.card_univ] using
      players (Finset.univ : Finset Player).toList 0 state ⟨[], by simp⟩
  have batch := watchers (Finset.univ : Finset Watcher).toList (Fintype.card Player) _ (by
    intro candidate member
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
    exact playerBatch) reached
  obtain ⟨fresh, appended, stamps, count, _⟩ := batch
  exact ⟨fresh, appended, stamps, by simpa using count⟩

theorem Service.submit_authenticated (state : World) (auth : state.Authenticated)
    (joint : Player → Move) (submitted : World)
    (reached : submitted ∈ (service.submit contract.encode state joint).support) :
    submitted.Authenticated :=
  service.submit_preserves contract State.Authenticated
    (fun _ who request valid => State.Authenticated.request service contract valid who request)
    state joint auth submitted reached

/-- The sender's serial before the joint move names the fresh envelope on
each supported submission branch. Other senders and watchers cannot claim it. -/
theorem Service.submit_tracks_send (state : World) (auth : state.Authenticated)
    (joint : Player → Move) (who : Player) (fee : Nat) (input : Input)
    (send : joint who = .send fee input) (submitted : World)
    (reached : submitted ∈ (service.submit contract.encode state joint).support) :
    let id : Id Player Watcher := (.inl who, state.serial (.inl who))
    ∃ entry ∈ submitted.admissions, entry.sentAt = submitted.clock ∧
      entry.envelope.id = id ∧ submitted.admitted id = some entry.envelope ∧
      id ∉ (submitted.chain.flatMap Block.transactions).map Message.id := by
  let id : Id Player Watcher := (.inl who, state.serial (.inl who))
  let request (world : World) (player : Player) :=
    world.request service.close service.archiveRelease contract.encode (.inl player) (joint player)
  have persisted (players : List Player) (world : World) (entry : Entry)
      (member : entry ∈ world.admissions) :
      entry ∈ (players.foldl request world).admissions := by
    induction players generalizing world with
    | nil => exact member
    | cons head rest induction =>
        apply induction (request world head)
        exact world.request_keeps_entry service contract (.inl head) (joint head) entry member
  have logs (players : List Player) (world : World) (listed : who ∈ players) :
      ∃ entry ∈ (players.foldl request world).admissions, entry.sentAt = world.clock ∧
        entry.envelope.id = (.inl who, world.serial (.inl who)) := by
    induction players generalizing world with
    | nil => cases listed
    | cons head rest induction =>
        by_cases owner : head = who
        · subst head
          let body := (contract.encode world.app (.inl who)
            (world.availableEvidence service.close service.archiveRelease (.inl who)) input).2
          let entry : Entry := ⟨world.clock, ⟨(.inl who, world.serial (.inl who)), ⟨fee, body⟩⟩⟩
          have recorded : entry ∈ (request world who).admissions := by
            simp only [request, send, State.request]
            exact List.mem_append_right _ (List.mem_singleton_self _)
          exact ⟨entry, persisted rest (request world who) entry recorded, rfl, rfl⟩
        · obtain ⟨entry, member, stamp, identity⟩ := induction (request world head)
            ((List.mem_cons.mp listed).resolve_left (Ne.symm owner))
          have time := (world.request_clock_chain service contract (.inl head) (joint head)).1
          have serial := world.request_serial_of_ne service contract (.inl head) (.inl who)
            (fun equal => owner (Sum.inl.inj equal)) (joint head)
          exact ⟨entry, member, stamp.trans time, by rw [identity, serial]⟩
  have emitted : ∃ entry ∈ submitted.admissions, entry.sentAt = state.clock ∧
      entry.envelope.id = id := by
    apply service.submit_of_players contract (fun world =>
      ∃ entry ∈ world.admissions, entry.sentAt = state.clock ∧ entry.envelope.id = id)
      _ state joint _ submitted reached
    · intro world watcher response
      rintro ⟨entry, member, stamp, identity⟩
      exact ⟨entry, world.request_keeps_entry service contract (.inr watcher) response entry member,
        stamp, identity⟩
    · exact logs _ state (by simp)
  have frame := service.submit_clock_chain contract state joint submitted reached
  obtain ⟨entry, member, stamp, identity⟩ := emitted
  have registered := service.submit_authenticated contract state auth joint submitted reached
  refine ⟨entry, member, stamp.trans frame.1.symm, identity, ?_, ?_⟩
  · change submitted.admitted id = some entry.envelope
    rw [← identity]
    exact registered.admitted entry member
  · rw [frame.2]
    intro included
    obtain ⟨packet, published, packetEq⟩ := List.mem_map.mp included
    obtain ⟨prior, earlier, same⟩ := auth.chain packet published
    have oldSerial := auth.serial prior earlier
    rw [same, packetEq] at oldSerial
    exact Nat.lt_irrefl _ oldSerial

private theorem tick_authenticated (state : World) (auth : state.Authenticated)
    (joint : Player → Move) (next : World)
    (reached : next ∈ (tick service contract state joint).support) :
    next.Authenticated := by
  obtain ⟨closed, resolved, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
  suffices valid : closed.Authenticated from
    ⟨valid.serial, valid.identity, valid.inbox, valid.chain⟩
  unfold resolveSlot at resolved
  obtain ⟨submitted, admitted, routed⟩ := (PMF.mem_support_bind_iff _ _ _).mp resolved
  obtain ⟨batch, _, chosen⟩ := (PMF.mem_support_bind_iff _ _ _).mp routed
  have registered := service.submit_authenticated contract state auth joint submitted admitted
  have afterDeliveries := registered.fold_deliver batch
  obtain ⟨builder, _, nominations⟩ := (PMF.mem_support_bind_iff _ _ _).mp chosen
  obtain ⟨ids, _, publication⟩ := (PMF.mem_support_bind_iff _ _ _).mp nominations
  obtain ⟨published, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp publication
  cases published
  · exact afterDeliveries
  · exact publish_authenticated contract _ afterDeliveries builder service.capacity ids

/-- Every supported legal trace preserves unique authored envelope
identities, including in local inboxes and the canonical chain. -/
theorem authenticated_trace {state : (protocol service contract).State}
    (trace : (protocol service contract).Trace state) :
    ∀ world, state = some world → world.Authenticated := by
  induction trace with
  | start => intro _ impossible; cases impossible
  | @extend before after past joint legal reached induction =>
      intro world result
      subst after
      cases before with
      | none =>
          obtain ⟨app, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          exact start_authenticated app
      | some before =>
          obtain ⟨next, supported, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          exact tick_authenticated service contract before (induction before rfl)
            (fun who => (joint who).getD .wait) _ supported

end VegasExperiments.TickLedger
