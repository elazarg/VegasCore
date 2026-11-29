module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerCutoff

@[expose] public section

/-! # Effects of a single player submission under the local cutoff -/

noncomputable section

namespace VegasExperiments.TickLedger

open Interaction GameTheory.Math.Probability

variable {Player Watcher Input Body App : Type}
  [DecidableEq Player] [DecidableEq Watcher]

local notation "World" => State Player Unit Watcher Body App
local notation "Packet" => Envelope Player Watcher Body
local notation "Entry" => Admission Player Watcher Body
local notation "Move" => Request Player Watcher Input

private theorem proposal_ids_sublist (state : World) (capacity : Nat)
    (ids : List (Id Player Watcher)) :
    List.Sublist ((state.proposal () capacity ids).map Message.id)
      ((ids.take capacity).eraseDups.filter
        (· ∉ (state.chain.flatMap Block.transactions).map Message.id)) := by
  unfold State.proposal
  let inbox := state.inbox (.builder ())
  let lookup (id : Id Player Watcher) := inbox.find? (fun copy : Packet => copy.id == id)
  let eligible := (ids.take capacity).eraseDups.filter
    (· ∉ (state.chain.flatMap Block.transactions).map Message.id)
  change List.Sublist ((eligible.filterMap lookup).map Message.id) eligible
  generalize eligible = allowed
  induction allowed with
  | nil => exact .slnil
  | cons id rest induction =>
      rw [List.filterMap_cons]
      cases found : lookup id with
      | none => exact induction.cons id
      | some packet =>
          have identity := beq_iff_eq.mp (List.find?_some
            (p := fun copy : Packet => copy.id == id) found)
          change packet.id = id at identity
          rw [List.map_cons, identity]
          exact induction.cons_cons id

omit [DecidableEq Player] [DecidableEq Watcher] in
private theorem eraseDups_unique {Key : Type} [BEq Key] [LawfulBEq Key] (ids : List Key) :
    ids.eraseDups.Nodup := by
  cases ids with
  | nil => exact List.nodup_nil
  | cons id rest =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, eraseDups_unique (rest.filter fun other => !(other == id))⟩
      intro repeated
      have distinct := (List.mem_filter.mp (List.mem_eraseDups.mp repeated)).2
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true] at distinct
termination_by ids.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

omit [DecidableEq Player] [DecidableEq Watcher] in
/-- The application update in a block is independent of receipt accumulation. -/
theorem applyBlock_app (contract : Contract Player Watcher Input Body App)
    (clock : Nat) (app : App) (packets : List Packet) :
    (applyBlock contract clock app packets).1 =
      packets.foldl (fun value packet => (contract.accept clock value packet).getD value)
        app := by
  have appResult (traffic : List Packet) (result : App × List (Receipt Player Watcher)) :
      (traffic.foldl (fun (value, receipts) packet =>
        let next := contract.accept clock value packet
        (next.getD value, receipts ++ [⟨packet.id, next.isSome⟩])) result).1 =
      traffic.foldl (fun value packet => (contract.accept clock value packet).getD value)
        result.1 := by
    induction traffic generalizing result with
    | nil => rfl
    | cons _ _ induction => exact induction _
  exact appResult packets (app, [])

omit [DecidableEq Player] [DecidableEq Watcher] in
/-- Filtering inert packets preserves the application result while the
block handler maintains an invariant on its intermediate states. -/
theorem applyBlock_filter_app (contract : Contract Player Watcher Input Body App)
    (clock : Nat) (app : App) (packets : List Packet)
    (keep : Packet → Bool) (valid : App → Prop) (starts : valid app)
    (stable : ∀ state packet next, valid state →
      contract.accept clock state packet = some next → valid next)
    (ignored : ∀ state, valid state → ∀ packet ∈ packets,
      keep packet = false → contract.accept clock state packet = none) :
    (applyBlock contract clock app packets).1 =
      (applyBlock contract clock app (packets.filter keep)).1 := by
  simp only [applyBlock_app]
  have filter (traffic : List Packet) (listed : traffic ⊆ packets)
      (current : App) (validHere : valid current) :
      (traffic.foldl (fun value packet => (contract.accept clock value packet).getD value)
        current) =
      (traffic.filter keep).foldl (fun value packet =>
        (contract.accept clock value packet).getD value) current := by
    induction traffic generalizing current with
    | nil => rfl
    | cons packet tail induction =>
        have remaining : tail ⊆ packets := fun other member =>
          listed (List.mem_cons_of_mem _ member)
        cases retained : keep packet
        · rw [List.filter_cons_of_neg (by simp [retained]), List.foldl_cons,
            ignored current validHere packet (listed (List.mem_cons_self ..)) retained,
            Option.getD_none]
          exact induction remaining current validHere
        · rw [List.filter_cons_of_pos retained, List.foldl_cons, List.foldl_cons]
          apply induction remaining
          cases handles : contract.accept clock current packet with
          | none => exact validHere
          | some next => exact stable current packet next validHere handles
  exact filter packets (fun _ member => member) app starts

private theorem fold_deliver_app (state : World) (batch : List (Delivery Player Unit Watcher)) :
    (batch.foldl State.deliver state).app = state.app := by
  induction batch generalizing state with
  | nil => rfl
  | cons delivery rest induction =>
      rw [List.foldl_cons, induction]
      unfold State.deliver
      split
      · rfl
      · split <;> rfl

private theorem fold_deliver_clock (state : World) (batch : List (Delivery Player Unit Watcher)) :
    (batch.foldl State.deliver state).clock = state.clock := by
  induction batch generalizing state with
  | nil => rfl
  | cons delivery rest induction =>
      rw [List.foldl_cons, induction]
      unfold State.deliver
      split
      · rfl
      · split <;> rfl

variable [Fintype Player] [Fintype Watcher]
variable (contract : Contract Player Watcher Input Body App)

/-- With one sending player, the cutoff's application transition is exactly
that player's fresh call. Watchers may submit arbitrary traffic if their
admission and calls cannot change this application. Routing to all other
peers can depend on the entire available transport history. -/
theorem cutoff_resolve_single_send
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : Transport Player Unit Watcher Body)
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (watchEncode : ∀ app who known input, (contract.encode app (.inr who) known input).1 = app)
    (watchReject : ∀ clock app (packet : Packet) who, packet.sender = .inr who →
      contract.accept clock app packet = none)
    (state : World) (trace : (protocol (cutoffService close settle capacity release gossip watch)
      contract).Trace (some state))
    (joint : Player → Move) (who : Player) (fee : Nat) (input : Input)
    (sends : joint who = .send fee input) (idle : ∀ other, other ≠ who → joint other = .wait) :
    let encoded := contract.encode state.app (.inl who)
      (state.availableEvidence close release (.inl who)) input
    let packet : Packet := ⟨(.inl who, state.serial (.inl who)), ⟨fee, encoded.2⟩⟩
    ((resolveSlot (cutoffService close settle capacity release gossip watch)
      contract state joint).map State.app) =
      PMF.pure ((contract.accept state.clock encoded.1 packet).getD encoded.1) := by
  let service := cutoffService close settle capacity release gossip watch
  let encoded := contract.encode state.app (.inl who)
    (state.availableEvidence close release (.inl who)) input
  let packet : Packet := ⟨(.inl who, state.serial (.inl who)), ⟨fee, encoded.2⟩⟩
  let fresh : Entry := ⟨state.clock, packet⟩
  let player (packet : Packet) := packet.sender.isLeft
  let authored (entry : Entry) := player entry.envelope
  change (resolveSlot service contract state joint).map State.app =
    PMF.pure ((contract.accept state.clock encoded.1 packet).getD encoded.1)
  rw [← PMF.map_const (resolveSlot service contract state joint)
    ((contract.accept state.clock encoded.1 packet).getD encoded.1)]
  apply map_congr_on_support _
  intro final reached
  obtain ⟨submitted, submittedDraw, batch, batchDraw, rfl⟩ := cutoff_resolves
    close settle capacity release gossip watch state final joint reached
  let delivered := batch.foldl State.deliver submitted
  let nominations := unspent (delivered.builderView ())
  let packets := delivered.proposal () capacity nominations
  let valid (world : World) := world.app = encoded.1 ∧ world.admissions.filter authored =
    state.admissions.filter authored ++ [fresh]
  have playerAuthored : authored fresh = true := rfl
  have submittedFrame : valid submitted := by
    apply service.submit_of_players contract valid _ state joint _ submitted submittedDraw
    · intro world watcher request valid
      cases request with
      | wait => exact valid
      | relay =>
          simp only [State.request]
          split <;> exact valid
      | send price material =>
          refine ⟨?_, ?_⟩
          · exact (watchEncode _ _ _ _).trans valid.1
          · change (world.admissions ++ [_]).filter authored = _
            rw [List.filter_append, valid.2]
            simp [authored, player, Message.sender]
    · rw [service.submitPlayers_of_other_wait contract state joint who idle, sends]
      change encoded.1 = encoded.1 ∧ (state.admissions ++ [fresh]).filter authored = _
      exact ⟨rfl, by simp only [List.filter_append, List.filter_cons_of_pos playerAuthored,
        List.filter_nil]⟩
  have freshLogged : fresh ∈ submitted.admissions :=
    (List.mem_filter.mp (show fresh ∈ submitted.admissions.filter authored by
      rw [submittedFrame.2]; exact List.mem_append_right _ (List.mem_singleton_self _))).1
  have nativeAuth := authenticated_trace service contract trace state rfl
  have submittedAuth := service.submit_authenticated contract state nativeAuth joint
    submitted submittedDraw
  have deliveredAuth := submittedAuth.fold_deliver batch
  have clocks := service.submit_clock_chain contract state joint submitted submittedDraw
  have chain : delivered.chain = state.chain := (fold_deliver_chain submitted batch).trans clocks.2
  have drained := cutoff_drained_trace (contract := contract)
    close settle capacity release gossip watch enough trace state rfl
  have fits := cutoff_fits_trace (contract := contract)
    close settle capacity release gossip watch enough state trace joint
      submitted submittedDraw batch batchDraw
  have unspentFresh : packet.id ∉ (submitted.chain.flatMap Block.transactions).map Message.id := by
    rw [clocks.2]
    intro present
    obtain ⟨previous, recorded, same⟩ := List.mem_map.mp present
    obtain ⟨entry, member, envelope⟩ := nativeAuth.chain previous recorded
    have older := nativeAuth.serial entry member
    rw [envelope, same] at older
    exact (Nat.lt_irrefl _) older
  have freshSelected : packet.id ∈ packets.map Message.id :=
    reserved_proposal_contains submitted gossip batch batchDraw fresh freshLogged clocks.1.symm
      (submittedAuth.admitted fresh freshLogged) unspentFresh capacity fits
  have copied (selected : Packet) (member : selected ∈ packets)
      (called : player selected = true) : selected = packet := by
    obtain ⟨entry, logged, same⟩ := deliveredAuth.inbox (.builder ()) selected
      (delivered.proposal_mem_local () capacity nominations selected member)
    have inFilter : entry ∈ submitted.admissions.filter authored := by
      refine List.mem_filter.mpr ⟨by simpa only [fold_deliver_admissions] using logged, ?_⟩
      change player entry.envelope = true
      rwa [same]
    rw [submittedFrame.2] at inFilter
    rcases List.mem_append.mp inFilter with old | new
    · have consumed := drained entry (List.mem_filter.mp old).1
      rw [same] at consumed
      have usable := (proposal_ids_sublist delivered capacity nominations).subset
        (List.mem_map_of_mem (f := Message.id) member)
      have unused : selected.id ∉ (delivered.chain.flatMap Block.transactions).map Message.id :=
        of_decide_eq_true (List.mem_filter.mp usable).2
      exact (unused (chain.symm ▸ consumed)).elim
    · exact same.symm.trans (congrArg Admission.envelope (List.mem_singleton.mp new))
  have included : packet ∈ packets.filter player := by
    obtain ⟨selected, inside, identity⟩ := List.mem_map.mp freshSelected
    have called : player selected = true := by
      change selected.id.1.isLeft = true
      rw [identity]
      rfl
    exact copied selected inside called ▸ List.mem_filter.mpr ⟨inside, called⟩
  have filterLength : (packets.filter player).length ≤ 1 := by
    have distinct : (packets.map Message.id).Nodup :=
      List.Nodup.sublist (proposal_ids_sublist delivered capacity nominations)
        ((eraseDups_unique _).filter _)
    have filtered := distinct.sublist ((List.filter_sublist (p := player)).map Message.id)
    have only : (packets.filter player).map Message.id ⊆ [packet.id] := by
      intro id member
      obtain ⟨selected, found, rfl⟩ := List.mem_map.mp member
      obtain ⟨inside, called⟩ := List.mem_filter.mp found
      simp only [copied selected inside called, List.mem_singleton]
    simpa only [List.length_map, List.length_singleton] using filtered.length_le_of_subset only
  have exactlyOne : packets.filter player = [packet] := by
    cases listEq : packets.filter player with
    | nil => rw [listEq] at included; cases included
    | cons head rest =>
        have empty : rest = [] := by
          rw [listEq, List.length_cons] at filterLength
          exact List.length_eq_zero_iff.mp (by omega)
        rw [listEq, empty, List.mem_singleton] at included
        rw [empty, included.symm]
  have clock : delivered.clock = state.clock :=
    (fold_deliver_clock submitted batch).trans clocks.1
  change (applyBlock contract delivered.clock delivered.app packets).1 = _
  rw [clock, show delivered.app = encoded.1 from
    (fold_deliver_app submitted batch).trans submittedFrame.1]
  rw [applyBlock_filter_app contract state.clock encoded.1 packets player (fun _ => True)
    trivial (fun _ _ _ _ _ => trivial) ?_, exactlyOne]
  · rfl
  · intro app _ envelope _ noPlayer
    cases sender : envelope.sender with
    | inl owner => simp [player, sender] at noPlayer
    | inr watcher => exact watchReject _ _ _ watcher sender

/-- A cutoff block contains only entries admitted during that slot. This
follows from the spent-ID check and the cutoff service guarantee on all past
admissions, even when a peer relays an older envelope in this slot. -/
theorem cutoff_resolve_fresh_packets
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : Transport Player Unit Watcher Body)
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (state closed : World) (trace : (protocol (cutoffService close settle capacity release gossip
      watch) contract).Trace (some state))
    (joint : Player → Move)
    (reached : closed ∈ (resolveSlot (cutoffService close settle capacity release gossip watch)
      contract state joint).support) :
    let service := cutoffService close settle capacity release gossip watch
    ∃ submitted ∈ (service.submit contract.encode state joint).support, ∃ packets,
      closed.app = (applyBlock contract state.clock submitted.app packets).1 ∧
      closed.chain.flatMap Block.transactions = state.chain.flatMap Block.transactions ++ packets ∧
        ∀ packet ∈ packets, ∃ entry ∈ submitted.admissions,
          entry ∉ state.admissions ∧ entry.envelope = packet := by
  let service := cutoffService close settle capacity release gossip watch
  obtain ⟨submitted, sent, batch, _, rfl⟩ := cutoff_resolves
    close settle capacity release gossip watch state closed joint reached
  let delivered := batch.foldl State.deliver submitted
  let selected := unspent (delivered.builderView ())
  let packets := delivered.proposal () capacity selected
  have auth := authenticated_trace service contract trace state rfl
  have registered := service.submit_authenticated contract state auth joint submitted sent
  have routed := registered.fold_deliver batch
  have frames := service.submit_clock_chain contract state joint submitted sent
  have drained := cutoff_drained_trace (contract := contract)
    close settle capacity release gossip watch enough trace state rfl
  refine ⟨submitted, sent, packets, ?_, ?_, ?_⟩
  · change (applyBlock contract delivered.clock delivered.app packets).1 = _
    rw [show delivered.clock = state.clock from
      (fold_deliver_clock submitted batch).trans frames.1,
      show delivered.app = submitted.app from fold_deliver_app submitted batch]
  · change (delivered.chain ++ [_]).flatMap Block.transactions = _
    rw [show delivered.chain = state.chain from
      (fold_deliver_chain submitted batch).trans frames.2, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  · intro packet included
    obtain ⟨entry, recorded, same⟩ := routed.inbox (.builder ()) packet
      (delivered.proposal_mem_local () capacity selected packet included)
    refine ⟨entry, ?_, ?_, same⟩
    · rwa [show delivered.admissions = submitted.admissions from fold_deliver_admissions _ _]
        at recorded
    · intro old
      have spent := drained entry old
      have eligible := (proposal_ids_sublist delivered capacity selected).subset
        (List.mem_map_of_mem (f := Message.id) included)
      have unspent : packet.id ∉ (delivered.chain.flatMap Block.transactions).map Message.id :=
        of_decide_eq_true (List.mem_filter.mp eligible).2
      apply unspent
      rw [show delivered.chain = state.chain from
        (fold_deliver_chain submitted batch).trans frames.2]
      rwa [← same]

/-- A cutoff block cannot include a call from an owner who sends no new
envelope. That owner can still relay, and every other player and watcher
can issue arbitrary requests. Previously admitted IDs are already spent. -/
theorem cutoff_resolve_without_sender
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : Transport Player Unit Watcher Body)
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (state closed : World) (trace : (protocol (cutoffService close settle capacity release gossip
      watch) contract).Trace (some state))
    (joint : Player → Move) (who : Player)
    (silent : ∀ fee input, joint who ≠ .send fee input)
    (reached : closed ∈ (resolveSlot (cutoffService close settle capacity release gossip watch)
      contract state joint).support) :
    let service := cutoffService close settle capacity release gossip watch
    ∃ submitted ∈ (service.submit contract.encode state joint).support, ∃ packets,
      closed.app = (applyBlock contract state.clock submitted.app packets).1 ∧
        ∀ packet ∈ packets, packet.sender ≠ .inl who := by
  let service := cutoffService close settle capacity release gossip watch
  obtain ⟨submitted, sent, packets, applies, _, fresh⟩ :=
    cutoff_resolve_fresh_packets contract close settle capacity release gossip watch enough
      state closed trace joint reached
  let noNew (world : World) :=
    ∀ entry ∈ world.admissions, entry.envelope.sender = .inl who → entry ∈ state.admissions
  have keeps (world : World) (author : Author Player Watcher) (move : Move)
      (quiet : ∀ fee input, author = .inl who → move ≠ .send fee input)
      (holds : noNew world) :
      noNew (world.request close release contract.encode author move) := by
    intro entry member sender
    cases move with
    | wait => exact holds entry member sender
    | relay =>
        simp only [State.request] at member
        split at member <;> exact holds entry member sender
    | send fee input =>
        change entry ∈ world.admissions ++ [_] at member
        rcases List.mem_append.mp member with old | new
        · exact holds entry old sender
        · obtain rfl := List.mem_singleton.mp new
          exact (quiet fee input sender rfl).elim
  have playerRequests (players : List Player) (world : World) (holds : noNew world) :
      noNew (players.foldl (fun current player =>
        current.request close release contract.encode (.inl player) (joint player)) world) := by
    induction players generalizing world with
    | nil => exact holds
    | cons player rest induction =>
        apply induction
        exact keeps world (.inl player) (joint player) (fun fee input same =>
          (Sum.inl.inj same).symm ▸ silent fee input) holds
  have priorOnly : noNew submitted :=
    service.submit_of_players contract noNew
      (fun world watcher move holds => keeps world (.inr watcher) move
        (fun _ _ impossible => by cases impossible) holds)
      state joint (playerRequests _ state (fun _ member _ => member)) submitted sent
  refine ⟨submitted, sent, packets, applies, ?_⟩
  intro packet included sender
  obtain ⟨entry, registered, new, same⟩ := fresh packet included
  exact new (priorOnly entry registered (same.symm ▸ sender))

/-- An idle player batch leaves the application unchanged at the cutoff.
Unrelated watcher traffic and late deliveries of spent IDs can still occur. -/
theorem cutoff_resolve_wait
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : Transport Player Unit Watcher Body)
    (watch : Watcher → WatcherView Player Unit Watcher Body → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (watchEncode : ∀ app who known input, (contract.encode app (.inr who) known input).1 = app)
    (watchReject : ∀ clock app (packet : Packet) who, packet.sender = .inr who →
      contract.accept clock app packet = none)
    (state : World) (trace : (protocol (cutoffService close settle capacity release gossip watch)
      contract).Trace (some state)) :
    ((resolveSlot (cutoffService close settle capacity release gossip watch)
      contract state (fun _ => .wait)).map State.app) = PMF.pure state.app := by
  let service := cutoffService close settle capacity release gossip watch
  let player (packet : Packet) := packet.sender.isLeft
  let authored (entry : Entry) := player entry.envelope
  rw [← PMF.map_const (resolveSlot service contract state (fun _ => .wait)) state.app]
  apply map_congr_on_support _
  intro final reached
  obtain ⟨submitted, sent, batch, _, rfl⟩ := cutoff_resolves
    close settle capacity release gossip watch state final (fun _ => .wait) reached
  let delivered := batch.foldl State.deliver submitted
  let nominations := unspent (delivered.builderView ())
  let packets := delivered.proposal () capacity nominations
  let valid (world : World) := world.app = state.app ∧ world.admissions.filter authored =
    state.admissions.filter authored
  have frame : valid submitted := by
    apply service.submit_of_players contract valid _ state (fun _ => .wait) _ submitted sent
    · intro world watcher request holds
      cases request with
      | wait => exact holds
      | relay =>
          simp only [State.request]
          split <;> exact holds
      | send price input =>
          refine ⟨(watchEncode _ _ _ _).trans holds.1, ?_⟩
          change (world.admissions ++ [_]).filter authored = _
          rw [List.filter_append, holds.2]
          simp [authored, player, Message.sender]
    · unfold Service.submitPlayers
      generalize (Finset.univ : Finset Player).toList = players
      induction players with
      | nil => exact ⟨rfl, rfl⟩
      | cons first rest induction => exact induction
  have auth := authenticated_trace service contract trace state rfl
  have deliveredAuth := (service.submit_authenticated contract state auth _ submitted sent)
    |>.fold_deliver batch
  have drained := cutoff_drained_trace (contract := contract)
    close settle capacity release gossip watch enough trace state rfl
  have chain : delivered.chain = state.chain := (fold_deliver_chain submitted batch).trans
    (service.submit_clock_chain contract state _ submitted sent).2
  have filtered : packets.filter player = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro selected kept
    obtain ⟨member, fromPlayer⟩ := List.mem_filter.mp kept
    obtain ⟨entry, logged, same⟩ := deliveredAuth.inbox (.builder ()) selected
      (delivered.proposal_mem_local () capacity nominations selected member)
    have previously : entry ∈ state.admissions.filter authored := by
      rw [← frame.2]
      refine List.mem_filter.mpr ⟨by simpa only [fold_deliver_admissions] using logged, ?_⟩
      change player entry.envelope = true
      rwa [same]
    have spent := drained entry (List.mem_filter.mp previously).1
    rw [same] at spent
    have selectedId := (proposal_ids_sublist delivered capacity nominations).subset
      (List.mem_map_of_mem (f := Message.id) member)
    exact (of_decide_eq_true (List.mem_filter.mp selectedId).2)
      (chain.symm ▸ spent))
  change (applyBlock contract delivered.clock delivered.app packets).1 = _
  rw [applyBlock_filter_app contract delivered.clock delivered.app packets player (fun _ => True)
    trivial (fun _ _ _ _ _ => trivial) ?_, filtered]
  · exact (fold_deliver_app submitted batch).trans frame.1
  · intro app _ envelope _ noPlayer
    cases sender : envelope.sender with
    | inl owner => simp [player, sender] at noPlayer
    | inr watcher => exact watchReject _ _ _ watcher sender

end VegasExperiments.TickLedger
