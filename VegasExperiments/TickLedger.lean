module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.MessagePool
public import GameTheory.Math.Probability.Support

@[expose] public section

/-! # A ledger with local delivery and open submission ticks -/

noncomputable section

namespace VegasExperiments.TickLedger

open Interaction GameTheory.Math.Probability

inductive Peer (Player Builder Watcher : Type) where
  | player (who : Player)
  | builder (who : Builder)
  | watcher (who : Watcher)
  deriving DecidableEq

structure Wire (Body : Type) where
  fee : Nat
  body : Body

abbrev Author (Player Watcher : Type) := Player ⊕ Watcher
abbrev Envelope (Player Watcher Body : Type) := Message (Author Player Watcher) (Wire Body)
abbrev Id (Player Watcher : Type) := MessageId (Author Player Watcher)

/-- The kernel records the first submission slot separately from the wire data.
A recipient learns when it received a copy. -/
structure Admission (Player Watcher Body : Type) where
  sentAt : Nat
  envelope : Envelope Player Watcher Body

inductive Request (Player Watcher Input : Type) where
  | wait
  | send (fee : Nat) (input : Input)
  | relay (id : Id Player Watcher)

/-- A relay records the physical request under its original identifier. -/
structure Offer (Player Watcher : Type) where
  slot : Nat
  sender : Author Player Watcher
  packet : Id Player Watcher
  relay : Bool

structure Receipt (Player Watcher : Type) where
  packet : Id Player Watcher
  accepted : Bool

structure Block (Player Builder Watcher Body : Type) where
  slot : Nat
  builder : Builder
  transactions : List (Envelope Player Watcher Body)
  receipts : List (Receipt Player Watcher)

abbrev Delivery (Player Builder Watcher : Type) := Peer Player Builder Watcher × Id Player Watcher

/-- The physical state is used by the kernel. The policies below take
separate local projections. -/
structure State (Player Builder Watcher Body App : Type) where
  clock : Nat
  app : App
  admissions : List (Admission Player Watcher Body)
  serial : Author Player Watcher → Nat
  inbox : Peer Player Builder Watcher → List (Envelope Player Watcher Body)
  offers : List (Offer Player Watcher)
  arrivals : List (Nat × Delivery Player Builder Watcher)
  chain : List (Block Player Builder Watcher Body)

structure TransportView (Player Builder Watcher Body : Type) where
  clock : Nat
  admissions : List (Admission Player Watcher Body)
  offers : List (Offer Player Watcher)
  arrivals : List (Nat × Delivery Player Builder Watcher)

structure Header (Player Watcher : Type) where
  id : Id Player Watcher
  sentAt : Nat
  fee : Nat

structure TransportMetadata (Player Builder Watcher : Type) where
  clock : Nat
  admissions : List (Header Player Watcher)
  offers : List (Offer Player Watcher)
  arrivals : List (Nat × Delivery Player Builder Watcher)

def TransportView.metadata {Player Builder Watcher Body : Type}
    (view : TransportView Player Builder Watcher Body) : TransportMetadata Player Builder Watcher :=
  ⟨view.clock, view.admissions.map (fun entry =>
    ⟨entry.envelope.id, entry.sentAt, entry.envelope.payload.fee⟩), view.offers, view.arrivals⟩

abbrev Transport (Player Builder Watcher Body : Type) :=
  TransportView Player Builder Watcher Body → PMF (List (Delivery Player Builder Watcher))

variable {Player Builder Watcher Input Body App : Type}

/-- Content blindness restricts the network's inputs. Emission, fees and
relay timing can still convey information chosen by the players. -/
def Transport.ContentBlind (transport : Transport Player Builder Watcher Body) : Prop :=
  ∀ first second, first.metadata = second.metadata → transport first = transport second

def Transport.ofMetadata
    (transport : TransportMetadata Player Builder Watcher →
      PMF (List (Delivery Player Builder Watcher))) :
    Transport Player Builder Watcher Body := fun view => transport view.metadata

theorem Transport.ofMetadata_contentBlind
    (transport : TransportMetadata Player Builder Watcher →
      PMF (List (Delivery Player Builder Watcher))) :
    (Transport.ofMetadata (Body := Body) transport).ContentBlind :=
  fun _ _ same => congrArg transport same

structure BuilderView (Player Builder Watcher Body : Type) where
  clock : Nat
  inbox : List (Envelope Player Watcher Body)
  received : List (Nat × Id Player Watcher)
  chain : List (Block Player Builder Watcher Body)

structure WatcherView (Player Builder Watcher Body : Type) where
  clock : Nat
  known : List (Envelope Player Watcher Body)
  received : List (Nat × Id Player Watcher)
  chain : List (Block Player Builder Watcher Body)
  archive : Option (List (Admission Player Watcher Body))

structure Policies (Player Builder Watcher Input Body : Type) where
  transport : Transport Player Builder Watcher Body
  proposer : Nat → List (Block Player Builder Watcher Body) → PMF Builder
  select : Builder → BuilderView Player Builder Watcher Body → PMF (List (Id Player Watcher))
  publishes : Builder → Nat → List (Block Player Builder Watcher Body) →
    List (Envelope Player Watcher Body) → PMF Bool
  watch : Watcher → WatcherView Player Builder Watcher Body → PMF (Request Player Watcher Input)

/-- The tick service fixes a clock and capacity configuration. Transport,
selection and publication can be revised separately. -/
structure Service (Player Builder Watcher Input Body : Type)
    extends Policies Player Builder Watcher Input Body where
  close : Nat
  settle : Nat
  archiveRelease : Option Nat
  capacity : Nat

def Service.withPolicies (service : Service Player Builder Watcher Input Body)
    (policies : Policies Player Builder Watcher Input Body) :
    Service Player Builder Watcher Input Body :=
  { service with toPolicies := policies }

/-- The application processes published envelopes, then advances deadlines.
The body can include a typed application call or an audit report. -/
abbrev AdmissionCodec (Player Watcher Input Body App : Type) :=
  App → Author Player Watcher → List (Envelope Player Watcher Body) → Input → App × Body

structure Contract (Player Watcher Input Body App : Type) where
  initial : PMF App
  encode : AdmissionCodec Player Watcher Input Body App
  accept : Nat → App → Envelope Player Watcher Body → Option App
  advance : Nat → App → PMF App

variable [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]

def State.start (value : App) : State Player Builder Watcher Body App :=
  ⟨0, value, [], fun _ => 0, fun _ => [], [], [], []⟩

def State.admitted (state : State Player Builder Watcher Body App) (id : Id Player Watcher) :
    Option (Envelope Player Watcher Body) :=
  (state.admissions.find? fun entry => entry.envelope.id = id).map Admission.envelope

def State.known (state : State Player Builder Watcher Body App) (who : Author Player Watcher) :
    List (Envelope Player Watcher Body) :=
  let peer := who.elim Peer.player Peer.watcher
  state.inbox peer ++ (state.admissions.map Admission.envelope).filter (·.sender == who) ++
    state.chain.flatMap Block.transactions

def State.received (state : State Player Builder Watcher Body App)
    (who : Peer Player Builder Watcher) : List (Nat × Id Player Watcher) :=
  state.arrivals.filterMap fun (clock, recipient, packet) =>
    if recipient = who then some (clock, packet) else none

def State.archiveAt (state : State Player Builder Watcher Body App) (close : Nat)
    (release : Option Nat) :
    Option (List (Admission Player Watcher Body)) :=
  if release.any (fun published => max close published ≤ state.clock) then
    some (state.admissions.filter (·.sentAt < close))
  else none

def State.availableEvidence (state : State Player Builder Watcher Body App) (close : Nat)
    (release : Option Nat) (who : Author Player Watcher) : List (Envelope Player Watcher Body) :=
  state.known who ++ ((state.archiveAt close release).getD []).map Admission.envelope

def State.watcherView (state : State Player Builder Watcher Body App) (close : Nat)
    (release : Option Nat) (who : Watcher) :
    WatcherView Player Builder Watcher Body :=
  ⟨state.clock, state.known (.inr who), state.received (.watcher who), state.chain,
    state.archiveAt close release⟩

def State.networkView (state : State Player Builder Watcher Body App) :
    TransportView Player Builder Watcher Body :=
  ⟨state.clock, state.admissions, state.offers, state.arrivals⟩

/-- Authors may request a fresh submission on every tick. Invalid relay
requests stutter. Admission authenticates the identity by construction. -/
def State.request (state : State Player Builder Watcher Body App) (close : Nat)
    (release : Option Nat) (encode : AdmissionCodec Player Watcher Input Body App)
    (who : Author Player Watcher) :
    Request Player Watcher Input → State Player Builder Watcher Body App
  | .wait => state
  | .send fee input =>
      let encoded := encode state.app who (state.availableEvidence close release who) input
      let serial := state.serial who
      let id := (who, serial)
      { state with
        app := encoded.1
        admissions := state.admissions ++ [⟨state.clock, ⟨id, ⟨fee, encoded.2⟩⟩⟩]
        serial := fun author => if author = who then serial + 1 else state.serial author
        offers := state.offers ++ [⟨state.clock, who, id, false⟩] }
  | .relay id =>
      if (state.availableEvidence close release who).any (·.id == id) then
        { state with offers := state.offers ++ [⟨state.clock, who, id, true⟩] }
      else state

/-- Copies keep their authenticated packet. A later delivery can still
provide audit evidence for an envelope already on chain. -/
def State.deliver (state : State Player Builder Watcher Body App)
    (arrival : Delivery Player Builder Watcher) : State Player Builder Watcher Body App :=
  match state.admitted arrival.2 with
  | none => state
  | some packet =>
      if (state.inbox arrival.1).any (·.id == arrival.2) then state else
        { state with
          inbox := fun observer => if observer = arrival.1 then
            state.inbox observer ++ [packet] else state.inbox observer
          arrivals := state.arrivals ++ [(state.clock, arrival)] }

def State.builderView (state : State Player Builder Watcher Body App) (who : Builder) :
    BuilderView Player Builder Watcher Body :=
  ⟨state.clock, state.inbox (.builder who), state.received (.builder who), state.chain⟩

/-- A selection can spend only a copy held by this builder. Capacity bounds
the number of nominations per block. Canonically published IDs are consumed. -/
def State.proposal (state : State Player Builder Watcher Body App) (who : Builder)
    (capacity : Nat) (ids : List (Id Player Watcher)) : List (Envelope Player Watcher Body) :=
  let published := (state.chain.flatMap Block.transactions).map Message.id
  ((ids.take capacity).eraseDups.filter (· ∉ published)).filterMap fun id =>
    (state.inbox (.builder who)).find? (·.id == id)

omit [DecidableEq Builder] in
theorem State.proposal_mem_local (state : State Player Builder Watcher Body App) (who : Builder)
    (capacity : Nat) (ids : List (Id Player Watcher)) (packet : Envelope Player Watcher Body)
    (nominated : packet ∈ state.proposal who capacity ids) :
    packet ∈ state.inbox (.builder who) := by
  obtain ⟨_, _, found⟩ := List.mem_filterMap.mp nominated
  exact List.mem_of_find?_eq_some found

omit [DecidableEq Builder] in
theorem State.relay_preserves_identity (state : State Player Builder Watcher Body App) (close : Nat)
    (release : Option Nat) (encode : AdmissionCodec Player Watcher Input Body App)
    (who : Author Player Watcher) (id : Id Player Watcher) :
    (state.request close release encode who (.relay id)).admissions = state.admissions ∧
      (state.request close release encode who (.relay id)).serial = state.serial := by
  simp only [State.request]
  split <;> exact ⟨rfl, rfl⟩

def applyBlock (contract : Contract Player Watcher Input Body App) (clock : Nat)
    (value : App) (packets : List (Envelope Player Watcher Body)) :
    App × List (Receipt Player Watcher) :=
  packets.foldl (fun (app, receipts) packet =>
    let next := contract.accept clock app packet
    (next.getD app, receipts ++ [⟨packet.id, next.isSome⟩])) (value, [])

def State.publish (state : State Player Builder Watcher Body App)
    (contract : Contract Player Watcher Input Body App) (builder : Builder)
    (packets : List (Envelope Player Watcher Body)) : State Player Builder Watcher Body App :=
  let (app, receipts) := applyBlock contract state.clock state.app packets
  { state with app, chain := state.chain ++ [⟨state.clock, builder, packets, receipts⟩] }

variable [Fintype Player] [Fintype Watcher]

omit [Fintype Watcher] in
def Service.submitPlayers (service : Service Player Builder Watcher Input Body)
    (encode : AdmissionCodec Player Watcher Input Body App)
    (state : State Player Builder Watcher Body App)
    (joint : Player → Request Player Watcher Input) :
    State Player Builder Watcher Body App :=
  (Finset.univ : Finset Player).toList.foldl
    (fun current who =>
      current.request service.close service.archiveRelease encode (.inl who) (joint who)) state

def Service.submit (service : Service Player Builder Watcher Input Body)
    (encode : AdmissionCodec Player Watcher Input Body App)
    (state : State Player Builder Watcher Body App)
    (joint : Player → Request Player Watcher Input) :
    PMF (State Player Builder Watcher Body App) :=
  (Finset.univ : Finset Watcher).toList.foldl (fun law who => law.bind fun current =>
    (service.watch who (state.watcherView service.close service.archiveRelease who)).map
      (current.request service.close service.archiveRelease encode (.inr who)))
    (PMF.pure (service.submitPlayers encode state joint))

/-- One public tick. Requests use the previous views, the transport samples
a joint arrival batch, and a local proposal can be dropped. An omitted
slot advances application time just like a published slot. -/
def resolveSlot (service : Service Player Builder Watcher Input Body)
    (contract : Contract Player Watcher Input Body App)
    (state : State Player Builder Watcher Body App)
    (joint : Player → Request Player Watcher Input) :
    PMF (State Player Builder Watcher Body App) :=
  (service.submit contract.encode state joint).bind fun submitted =>
  (service.transport submitted.networkView).bind fun batch =>
  let delivered := batch.foldl State.deliver submitted
  (service.proposer delivered.clock delivered.chain).bind fun builder =>
  (service.select builder (delivered.builderView builder)).bind fun nominations =>
  let packets := delivered.proposal builder service.capacity nominations
  (service.publishes builder delivered.clock delivered.chain packets).map fun published =>
    if published then delivered.publish contract builder packets else delivered

def tick (service : Service Player Builder Watcher Input Body)
    (contract : Contract Player Watcher Input Body App)
    (state : State Player Builder Watcher Body App)
    (joint : Player → Request Player Watcher Input) : PMF (State Player Builder Watcher Body App) :=
  (resolveSlot service contract state joint).bind fun closed =>
    (contract.advance (state.clock + 1) closed.app).map fun app =>
      { closed with app, clock := state.clock + 1 }

theorem tick_clock (service : Service Player Builder Watcher Input Body)
    (contract : Contract Player Watcher Input Body App)
    (state next : State Player Builder Watcher Body App)
    (joint : Player → Request Player Watcher Input)
    (reached : next ∈ (tick service contract state joint).support) :
    next.clock = state.clock + 1 := by
  obtain ⟨_, _, realized⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp realized
  rfl

end VegasExperiments.TickLedger
