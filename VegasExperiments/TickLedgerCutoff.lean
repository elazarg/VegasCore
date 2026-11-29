module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerAdmission
public import VegasExperiments.TickLedgerRefinement
public import Mathlib.Data.List.Dedup

@[expose] public section

/-! # A local builder with a reserved arrival service -/

noncomputable section

namespace VegasExperiments.TickLedger

open Interaction GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player Watcher Input Body App : Type}
  [DecidableEq Player] [DecidableEq Watcher]

local notation "World" => State Player Unit Watcher Body App
local notation "Packet" => Envelope Player Watcher Body
local notation "Arrival" => Delivery Player Unit Watcher
local notation "Move" => Request Player Watcher Input

/-- The builder sees only its local pending copies and the canonical chain.
It nominates the unspent copies in their order of receipt. -/
def unspent (view : BuilderView Player Unit Watcher Body) : List (Id Player Watcher) :=
  let included := (view.chain.flatMap Block.transactions).map Message.id
  (view.inbox.map Message.id).dedup.filter (· ∉ included)

/-- The reference route supplies a builder copy of every submission made
in the current slot. Player and watcher deliveries follow the supplied
gossip law, which can depend on time, earlier arrivals, and relays. -/
def reservedArrivals (gossip : Transport Player Unit Watcher Body) :
    Transport Player Unit Watcher Body := fun view =>
  (gossip view).map fun deliveries =>
    ((view.admissions.filter (fun entry => entry.sentAt == view.clock)).map fun entry =>
      (Peer.builder (), entry.envelope.id)) ++
    deliveries.filter (fun delivery => match delivery.1 with | .builder _ => false | _ => true)

omit [DecidableEq Player] [DecidableEq Watcher] in
/-- The reserved builder deliveries depend only on identifiers and send
slots. They preserve content blindness when the supplied gossip law has it. -/
theorem reservedArrivals_contentBlind (gossip : Transport Player Unit Watcher Body)
    (blind : gossip.ContentBlind) : (reservedArrivals gossip).ContentBlind := by
  intro first second same
  have copies (view : TransportView Player Unit Watcher Body) :
      ((view.admissions.filter (fun entry => entry.sentAt == view.clock)).map fun entry =>
        ((Peer.builder () : Peer Player Unit Watcher), entry.envelope.id)) =
      ((view.metadata.admissions.filter (fun entry => entry.sentAt == view.metadata.clock)).map
        fun entry => (Peer.builder (), entry.id)) := by
    simp only [TransportView.metadata, List.filter_map, List.map_map, Function.comp_def]
  simp only [reservedArrivals, blind first second same, copies, same]

/-- A protected arrival and publication reference for comparison. Capacity
is explicit. Arbitration uses the builder's local order of receipt. -/
def cutoffService (close settle capacity : Nat) (release : Option Nat)
    (gossip : Transport Player Unit Watcher Body)
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move) :
    Service Player Unit Watcher Input Body where
  close := close
  settle := settle
  archiveRelease := release
  capacity := capacity
  transport := reservedArrivals gossip
  proposer := fun _ _ => PMF.pure ()
  select := fun _ view => PMF.pure (unspent view)
  publishes := fun _ _ _ _ => PMF.pure true
  watch := watch

private theorem delivered_chain (state : World) (delivery : Arrival) :
    (state.deliver delivery).chain = state.chain := by
  unfold State.deliver
  split
  · rfl
  · split <;> rfl

private theorem delivered_admitted (state : World) (delivery : Arrival)
    (id : Id Player Watcher) :
    (state.deliver delivery).admitted id = state.admitted id := by
  unfold State.deliver
  split
  · rfl
  · split <;> rfl

/-- A delivery never removes a copy held by any peer. -/
theorem State.mem_inbox_deliver (state : World) (delivery : Arrival)
    (who : Peer Player Unit Watcher) (packet : Packet) (held : packet ∈ state.inbox who) :
    packet ∈ (state.deliver delivery).inbox who := by
  cases admitted : state.admitted delivery.2 with
  | none => simpa only [State.deliver, admitted] using held
  | some copy =>
      simp only [State.deliver, admitted]
      split
      · exact held
      · change packet ∈ (if who = delivery.1 then state.inbox who ++ [copy] else state.inbox who)
        split
        · exact List.mem_append_left _ held
        · exact held

/-- A delivered identifier is now usable locally. Repeated copies retain
the original identifier and do not require another pool entry. -/
theorem State.deliver_hasCopy (state : World) (who : Peer Player Unit Watcher)
    (id : Id Player Watcher) (packet : Packet)
    (admitted : state.admitted id = some packet) :
    id ∈ ((state.deliver (who, id)).inbox who).map Message.id := by
  obtain ⟨entry, _, rfl, identity⟩ := state.admitted_entry id packet admitted
  simp only [State.deliver, admitted]
  split
  · rename_i already
    obtain ⟨held, member, sameId⟩ := List.any_eq_true.mp already
    exact List.mem_map.mpr ⟨held, member, beq_iff_eq.mp sameId⟩
  · change id ∈ ((if who = who then state.inbox who ++ [entry.envelope]
      else state.inbox who).map Message.id)
    rw [ite_eq_left rfl]
    exact List.mem_map.mpr ⟨entry.envelope, List.mem_append_right _ (by simp), identity⟩

theorem fold_deliver_hasCopy (state : World) (batch : List Arrival)
    (who : Peer Player Unit Watcher) (id : Id Player Watcher) (packet : Packet)
    (admitted : state.admitted id = some packet) (routed : (who, id) ∈ batch) :
    id ∈ ((batch.foldl State.deliver state).inbox who).map Message.id := by
  have keep (state : World) (batch : List Arrival)
      (held : id ∈ (state.inbox who).map Message.id) :
      id ∈ ((batch.foldl State.deliver state).inbox who).map Message.id := by
    induction batch generalizing state with
    | nil => exact held
    | cons head rest induction =>
        obtain ⟨packet, member, sameId⟩ := List.mem_map.mp held
        exact induction _ (List.mem_map.mpr ⟨packet,
          state.mem_inbox_deliver head who packet member, sameId⟩)
  induction batch generalizing state with
  | nil => cases routed
  | cons head rest induction =>
      rcases List.mem_cons.mp routed with same | later
      · subst head
        exact keep _ rest (state.deliver_hasCopy who id packet admitted)
      · exact induction _ ((delivered_admitted state head id).trans admitted) later

private theorem fold_deliver_chain (state : World) (batch : List Arrival) :
    (batch.foldl State.deliver state).chain = state.chain := by
  induction batch generalizing state with
  | nil => rfl
  | cons head rest induction => exact (induction _).trans (delivered_chain state head)

theorem proposal_hasCopy (state : World) (capacity : Nat) (id : Id Player Watcher)
    (held : id ∈ (state.inbox (.builder ())).map Message.id)
    (nominated : id ∈ (unspent (state.builderView ())).take capacity) :
    id ∈ (state.proposal () capacity (unspent (state.builderView ()))).map Message.id := by
  obtain ⟨packet, member, sameId⟩ := List.mem_map.mp held
  have found : ((state.inbox (.builder ())).find? (·.id == id)).isSome := by
    exact List.find?_isSome.mpr ⟨packet, member, beq_iff_eq.mpr sameId⟩
  obtain ⟨selected, lookup⟩ := Option.isSome_iff_exists.mp found
  have authenticated := beq_iff_eq.mp
    (List.find?_some (p := fun packet : Packet => packet.id == id) lookup)
  have unconsumed : id ∉ (state.chain.flatMap Block.transactions).map Message.id := by
    have localView := List.mem_of_mem_take nominated
    exact of_decide_eq_true (List.mem_filter.mp localView).2
  refine List.mem_map.mpr ⟨selected, List.mem_filterMap.mpr ⟨id, ?_, lookup⟩, authenticated⟩
  exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr nominated, decide_eq_true unconsumed⟩

variable {contract : Contract Player Watcher Input Body App}
  [Fintype Player] [Fintype Watcher]

/-- Local capacity is a separate service obligation from delivery. -/
def Service.FitsLocalQueue (service : Service Player Unit Watcher Input Body)
    (contract : Contract Player Watcher Input Body App) (state : World)
    (joint : Player → Move) : Prop :=
  ∀ submitted ∈ (service.submit contract.encode state joint).support,
    ∀ batch ∈ (service.transport submitted.networkView).support,
      (unspent ((batch.foldl State.deliver submitted).builderView ())).length ≤ service.capacity

private theorem cutoff_resolves (close settle capacity : Nat) (release : Option Nat)
    (gossip : Transport Player Unit Watcher Body)
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (state final : World) (joint : Player → Move)
    (reached : final ∈ (resolveSlot (cutoffService close settle capacity release gossip watch)
      contract state joint).support) :
    ∃ submitted ∈ ((cutoffService close settle capacity release gossip watch).submit
        contract.encode state joint).support,
      ∃ batch ∈ (reservedArrivals gossip submitted.networkView).support,
        let delivered := batch.foldl State.deliver submitted
        final = delivered.publish contract ()
          (delivered.proposal () capacity (unspent (delivered.builderView ()))) := by
  unfold resolveSlot at reached
  obtain ⟨submitted, input, chosen⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨batch, routed, selection⟩ := (PMF.mem_support_bind_iff _ _ _).mp chosen
  obtain ⟨builder, _, nominations⟩ := (PMF.mem_support_bind_iff _ _ _).mp selection
  cases builder
  obtain ⟨ids, selected, proposal⟩ := (PMF.mem_support_bind_iff _ _ _).mp nominations
  let ready := batch.foldl State.deliver submitted
  have selectEq : ids = unspent (ready.builderView ()) := (PMF.mem_support_pure_iff _ _).mp selected
  subst ids
  obtain ⟨published, posted, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp proposal
  change published ∈ (PMF.pure true).support at posted
  have publication : published = true := (PMF.mem_support_pure_iff _ _).mp posted
  subst published
  exact ⟨submitted, input, batch, routed, rfl⟩

omit [Fintype Player] [Fintype Watcher] in
private theorem reserved_proposal_contains (submitted : World) (gossip : Transport Player Unit
    Watcher Body) (batch : List Arrival) (routed : batch ∈
      (reservedArrivals gossip submitted.networkView).support)
    (entry : Admission Player Watcher Body) (member : entry ∈ submitted.admissions)
    (stamp : entry.sentAt = submitted.clock)
    (admitted : submitted.admitted entry.envelope.id = some entry.envelope)
    (unconsumed : entry.envelope.id ∉ (submitted.chain.flatMap Block.transactions).map Message.id)
    (capacity : Nat)
    (fits : (unspent ((batch.foldl State.deliver submitted).builderView ())).length ≤ capacity) :
    let ready := batch.foldl State.deliver submitted
    entry.envelope.id ∈ (ready.proposal () capacity (unspent (ready.builderView ()))).map
      Message.id := by
  have delivered : (Peer.builder (), entry.envelope.id) ∈ batch := by
    obtain ⟨extra, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp routed
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨member, beq_iff_eq.mpr stamp⟩, rfl⟩
  let ready := batch.foldl State.deliver submitted
  have held := fold_deliver_hasCopy submitted batch (.builder ()) _ entry.envelope
    admitted delivered
  have unspentHere : entry.envelope.id ∈ unspent (ready.builderView ()) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_dedup.mpr held, decide_eq_true ?_⟩
    change entry.envelope.id ∉ (ready.chain.flatMap Block.transactions).map Message.id
    rw [show ready.chain = submitted.chain from fold_deliver_chain submitted batch]
    exact unconsumed
  exact proposal_hasCopy ready capacity _ held
    (by rw [List.take_of_length_le fits]; exact unspentHere)

omit [Fintype Player] [Fintype Watcher] [DecidableEq Player] [DecidableEq Watcher] in
theorem State.published_ids (state : World) (packets : List Packet) :
    ((state.publish contract () packets).chain.flatMap Block.transactions).map Message.id =
      (state.chain.flatMap Block.transactions).map Message.id ++ packets.map Message.id := by
  change ((state.chain ++ [_]).flatMap Block.transactions).map Message.id = _
  rw [List.flatMap_append, List.flatMap_singleton, List.map_append]

/-- At a reserved cutoff the builder receives the packet and publishes it
whenever it fits the local queue. The premise on room can be checked before
publication, including when competing traffic is present. -/
theorem cutoff_publishes_fresh (close settle capacity : Nat) (release : Option Nat)
    (gossip : Transport Player Unit Watcher Body)
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (state final : World) (joint : Player → Move) (id : Id Player Watcher)
    (emitted : ∀ submitted ∈
      ((cutoffService close settle capacity release gossip watch).submit contract.encode
        state joint).support,
      ∃ entry ∈ submitted.admissions, entry.sentAt = submitted.clock ∧
        entry.envelope.id = id ∧ submitted.admitted id = some entry.envelope ∧
        id ∉ (submitted.chain.flatMap Block.transactions).map Message.id)
    (room : (cutoffService close settle capacity release gossip watch).FitsLocalQueue
      contract state joint)
    (reached : final ∈ (resolveSlot (cutoffService close settle capacity release gossip watch)
      contract state joint).support) :
    id ∈ (final.chain.flatMap Block.transactions).map Message.id := by
  obtain ⟨submitted, sent, batch, routed, rfl⟩ := cutoff_resolves
    close settle capacity release gossip watch state final joint reached
  obtain ⟨entry, member, stamp, identity, admitted, unconsumed⟩ := emitted submitted sent
  subst id
  have included := reserved_proposal_contains submitted gossip batch routed entry member stamp
    admitted unconsumed capacity (room submitted sent batch routed)
  rw [State.published_ids]
  exact List.mem_append_right _ included

omit [Fintype Player] [Fintype Watcher] in
private theorem fold_deliver_admissions (state : World) (batch : List Arrival) :
    (batch.foldl State.deliver state).admissions = state.admissions := by
  induction batch generalizing state with
  | nil => rfl
  | cons head rest induction =>
      rw [List.foldl_cons, induction]
      unfold State.deliver
      split
      · rfl
      · split <;> rfl

omit [Fintype Player] [Fintype Watcher] [DecidableEq Player] [DecidableEq Watcher] in
def State.Drained (state : World) : Prop :=
  ∀ entry ∈ state.admissions, entry.envelope.id ∈ (state.chain.flatMap Block.transactions).map
    Message.id

section Capacity

variable (close settle capacity : Nat) (release : Option Nat)
  (gossip : Transport Player Unit Watcher Body)

private theorem fits_of_drained
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity) (state : World)
    (auth : state.Authenticated) (drained : state.Drained) (joint : Player → Move) :
    (cutoffService close settle capacity release gossip watch).FitsLocalQueue
      contract state joint := by
  let service := cutoffService close settle capacity release gossip watch
  intro submitted sent batch _
  obtain ⟨fresh, recorded, _, bounded⟩ := service.submit_new_admissions contract
    state joint submitted sent
  let ready := batch.foldl State.deliver submitted
  have registered := service.submit_authenticated contract state auth joint submitted sent
  have valid := registered.fold_deliver batch
  have frame := service.submit_clock_chain contract state joint submitted sent
  have known : ready.admissions = state.admissions ++ fresh :=
    (fold_deliver_admissions submitted batch).trans recorded
  have chain : ready.chain = state.chain := (fold_deliver_chain submitted batch).trans frame.2
  have subset : unspent (ready.builderView ()) ⊆ fresh.map (fun entry => entry.envelope.id) := by
    intro id contained
    obtain ⟨held, unspentId⟩ := List.mem_filter.mp contained
    obtain ⟨packet, member, same⟩ := List.mem_map.mp (List.mem_dedup.mp held)
    obtain ⟨entry, authored, equalPacket⟩ := valid.inbox (.builder ()) packet member
    have unused : id ∉ (state.chain.flatMap Block.transactions).map Message.id := by
      change (decide (id ∉ (ready.chain.flatMap Block.transactions).map Message.id)) = true
        at unspentId
      rw [chain] at unspentId
      exact of_decide_eq_true unspentId
    rw [known] at authored
    rcases List.mem_append.mp authored with old | new
    · have spent := drained entry old
      rw [equalPacket, same] at spent
      exact (unused spent).elim
    · exact List.mem_map.mpr ⟨entry, new, by rw [equalPacket, same]⟩
  have distinct : (unspent (ready.builderView ())).Nodup :=
    (List.nodup_dedup _).filter _
  exact (distinct.length_le_of_subset subset).trans (by
    rw [List.length_map]
    exact bounded.trans enough)

/-- With one reserved transaction per possible author, the reference cutoff
drains the admitted traffic at each slot. Gossip to other peers is unrestricted. -/
theorem cutoff_drains
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (state final : World) (auth : state.Authenticated) (drained : state.Drained)
    (joint : Player → Move)
    (reached : final ∈ (tick (cutoffService close settle capacity release gossip watch)
      contract state joint).support) :
    final.Drained := by
  let service := cutoffService close settle capacity release gossip watch
  obtain ⟨closed, resolved, updated⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp updated
  obtain ⟨submitted, sent, batch, routed, rfl⟩ := cutoff_resolves
    close settle capacity release gossip watch state closed joint resolved
  let ready := batch.foldl State.deliver submitted
  have routedFrame := service.submit_clock_chain contract state joint submitted sent
  obtain ⟨fresh, recorded, stamps, _⟩ := service.submit_new_admissions contract
    state joint submitted sent
  have stored := (service.submit_authenticated contract state auth joint submitted sent)
  have fits : (unspent (ready.builderView ())).length ≤ capacity :=
    fits_of_drained close settle capacity release gossip watch enough state auth drained joint
      submitted sent batch routed
  intro entry member
  change entry ∈ ready.admissions at member
  have registered : entry ∈ submitted.admissions := by
    rwa [show ready.admissions = submitted.admissions from fold_deliver_admissions _ _] at member
  change entry.envelope.id ∈ ((ready.publish contract () _).chain.flatMap Block.transactions).map
    Message.id
  rw [State.published_ids]
  by_cases included : entry.envelope.id ∈ (submitted.chain.flatMap Block.transactions).map
      Message.id
  · apply List.mem_append_left
    rwa [show ready.chain = submitted.chain from fold_deliver_chain _ _]
  · have new : entry ∈ fresh := by
      rw [recorded] at registered
      rcases List.mem_append.mp registered with old | new
      · exact (included (routedFrame.2 ▸ drained entry old)).elim
      · exact new
    exact List.mem_append_right _ (reserved_proposal_contains submitted gossip batch routed
      entry registered ((stamps entry new).trans routedFrame.1.symm) (stored.admitted entry
        registered) included capacity fits)

theorem cutoff_drained_trace
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    {state : (protocol (cutoffService close settle capacity release gossip watch) contract).State}
    (trace : (protocol (cutoffService close settle capacity release gossip watch) contract).Trace
      state) :
    ∀ world, state = some world → world.Drained := by
  let service := cutoffService close settle capacity release gossip watch
  induction trace with
  | start => intro _ impossible; cases impossible
  | @extend before after past joint legal reached induction =>
      intro world result
      subst after
      cases before with
      | none =>
          obtain ⟨app, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          intro entry member
          cases member
      | some before =>
          obtain ⟨next, supported, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          have auth := authenticated_trace service contract past before rfl
          exact cutoff_drains close settle capacity release gossip watch enough before _
            auth (induction before rfl) (fun who => (joint who).getD .wait) supported

/-- The local queue fits on every legal history when capacity covers one
submission per author. In particular this premise is independent of honest play. -/
theorem cutoff_fits_trace
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (state : World)
    (trace : (protocol (cutoffService close settle capacity release gossip watch) contract).Trace
      (some state))
    (joint : Player → Move) :
    (cutoffService close settle capacity release gossip watch).FitsLocalQueue
      contract state joint :=
  fits_of_drained close settle capacity release gossip watch enough state
    (authenticated_trace (cutoffService close settle capacity release gossip watch)
      contract trace state rfl)
    (cutoff_drained_trace close settle capacity release gossip watch enough trace state rfl) joint

end Capacity

/-- A player's fresh legal submission becomes canonical at this cutoff
when capacity covers one submission per possible author. The sender's identity and freshness
are derived from the initialized execution. -/
theorem cutoff_publishes_send (close settle capacity : Nat) (release : Option Nat)
    (gossip : Transport Player Unit Watcher Body)
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (state next : World) (joint : Player → Move) (who : Player) (fee : Nat) (input : Input)
    (send : joint who = .send fee input)
    (trace : (protocol (cutoffService close settle capacity release gossip watch) contract).Trace
      (some state))
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (reached : next ∈ (tick (cutoffService close settle capacity release gossip watch)
      contract state joint).support) :
    ((.inl who, state.serial (.inl who)) : Id Player Watcher) ∈
      (next.chain.flatMap Block.transactions).map Message.id := by
  obtain ⟨closed, resolved, updated⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp updated
  let service := cutoffService close settle capacity release gossip watch
  have authored := authenticated_trace service contract trace state rfl
  have room := cutoff_fits_trace (contract := contract) close settle capacity release gossip
    watch enough state trace joint
  exact cutoff_publishes_fresh close settle capacity release gossip watch state closed joint _
    (service.submit_tracks_send contract state authored joint who fee input send) room resolved

/-- A revised service retains at least this probability of having included
every admission, uniformly over complete policies that react to revised views. -/
theorem cutoff_revision_drained_probability
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : Transport Player Unit Watcher Body)
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (policies : Policies Player Unit Watcher Input Body)
    (retention : Set.Ioc (0 : ℝ) 1)
    (retained : RetainsTransitions (cutoffService close settle capacity release gossip watch)
      contract policies retention)
    {Public Private : Type} (publicState : App → Public) (privateState : App → Player → Private)
    (profile : Profile (information (cutoffService close settle capacity release gossip watch)
      contract publicState privateState).behavioralSignature)
    (fuel : Nat) :
    let reference := cutoffService close settle capacity release gossip watch
    let revised := information (reference.withPolicies policies) contract publicState privateState
    retention.val ^ fuel ≤
      ((revised.runBehavioral profile fuel).toOuterMeasure
        {history | history.state.elim True State.Drained}).toReal := by
  let reference := cutoffService close settle capacity release gossip watch
  apply revision_event_probability reference contract policies retention retained
    publicState privateState (fun state => state.elim True State.Drained) _ profile fuel
  intro history
  cases world : history.state with
  | none => trivial
  | some state =>
      exact cutoff_drained_trace (contract := contract)
        close settle capacity release gossip watch enough history.trace state world

end VegasExperiments.TickLedger
