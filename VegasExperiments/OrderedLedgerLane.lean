module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.OrderedLedgerTransport
public import VegasExperiments.RetainedQueueBackend

@[expose] public section

/-! # Reserved cutoff delivery and local block selection -/

noncomputable section

namespace VegasExperiments.OrderedLedgerLane

open Vegas Vegas.EventGraphRuntime Interaction OrderedLedgerTransport RetainedQueueBackend

variable {Player Payload : Type} [DecidableEq Player]

/-- A batch of authenticated copies travels to one inbox in admission order. -/
def deliver (pool : MessagePool Player Payload) (recipient : Player)
    (traffic : List (Message Player Payload)) : MessagePool Player Payload :=
  run (fun _ _ _ => none) pool
    (traffic.map fun packet => .transport (.arrive recipient packet.id))

theorem deliver_eq (pool : MessagePool Player Payload) (recipient : Player)
    (traffic : List (Message Player Payload))
    (admitted : ∀ packet ∈ traffic, pool.lookup packet.id = some packet) :
    deliver pool recipient traffic =
      { pool with inbox := fun who =>
          if who = recipient then pool.inbox who ++ traffic else pool.inbox who } := by
  induction traffic generalizing pool with
  | nil =>
      simp only [deliver, List.map_nil, run, List.foldl_nil, List.append_nil, ite_self]
  | cons packet rest ih =>
      let next : MessagePool Player Payload :=
        { pool with inbox := fun who =>
            if who = recipient then pool.inbox recipient ++ [packet] else pool.inbox who }
      have delivered : (step pool (.arrive recipient packet.id)).1 = next := by
        simp only [step, MessagePool.deliver, admitted packet (List.mem_cons_self ..), next]
      change deliver (step pool (.arrive recipient packet.id)).1 recipient rest = _
      rw [delivered, ih next (fun message member =>
        admitted message (List.mem_cons_of_mem _ member))]
      congr 1
      funext who
      by_cases same : who = recipient
      · subst who
        simp [next]
      · simp [next, same]

theorem look_up_pending (network : MessageNetwork Player Payload)
    (unique : network.UniqueIds) (packet : Message Player Payload)
    (pending : packet ∈ network.pending) :
    network.lookup packet.id = some packet := by
  unfold MessageNetwork.lookup
  cases found : network.pending.find? (fun candidate => candidate.id = packet.id) with
  | none =>
      have missing := List.find?_eq_none.mp found packet pending
      simp at missing
  | some other =>
      have identified := List.find?_some found
      simp only [decide_eq_true_eq] at identified
      exact congrArg some
        ((unique.pending packet pending).pending other (List.mem_of_find?_eq_some found) identified)

/-- A transport batch starts with the admitted packets and an empty local
inbox. Published messages remain available from the public ledger. -/
def ingress (network : MessageNetwork Player Payload) : MessagePool Player Payload :=
  ⟨network.pending, network.ledger, fun _ => [], fun _ => [], network.nextSerial⟩

section Lane

variable {L : IExpr} [IExpr.ResultTypes L] {graph : EventGraph Player L}
  (observe : Observation graph)

local notation "payload" => WitnessedPacket graph.sequentialize

/-- The reserved route serves the event and author destination at the cutoff.
The builder's inbox need not contain traffic for any other lane. -/
def arrivalPool (event : graph.sequentialize.EventId) (owner : Player)
    (network : MessageNetwork Player (payload)) : MessagePool Player (payload) :=
  deliver (ingress network) owner (eventInbox graph event owner network.pending)

private theorem arrivalPool_eq (event : graph.sequentialize.EventId) (owner : Player)
    (network : MessageNetwork Player (payload)) (unique : network.UniqueIds) :
    arrivalPool event owner network =
      { ingress network with inbox := fun who =>
          if who = owner then eventInbox graph event owner network.pending else [] } := by
  unfold arrivalPool
  rw [deliver_eq (ingress network) owner (eventInbox graph event owner network.pending)
    (fun packet member => look_up_pending network unique packet (List.mem_of_mem_filter member))]
  rfl

/-- The local selection rule chooses a fresh envelope addressed to this lane.
It reads the delivered inbox and the published ledger. -/
def selectPacket (event : graph.sequentialize.EventId) (owner : Player)
    (inbox ledger : List (Packet graph)) : Option (Packet graph) :=
  inbox.reverse.find? fun packet => packet.sender = owner ∧
    packet.payload.call.event? graph.sequentialize = some event ∧ packet.id ∉ ledger.map Message.id

def policy (event : graph.sequentialize.EventId) (owner : Player) :
    BuilderPolicy Player (payload) :=
  fun _ view => (selectPacket event owner view.inbox view.ledger).map Message.id

/-- Run the local builder and export the published call to the application. -/
def command (event : graph.sequentialize.EventId) (owner : Player)
    (network : MessageNetwork Player (payload)) : (app graph observe).Command :=
  let localPool := arrivalPool event owner network
  let block := cutoff (policy event owner) event.val owner localPool
  match (block.ledger.drop network.ledger.length).head? with
  | none => .wait
  | some packet => .include packet.id

theorem command_eq (event : graph.sequentialize.EventId) (owner : Player)
    (execution : (app graph observe).Execution) (unique : execution.network.UniqueIds) :
    command observe event owner execution.network =
      reactiveLatest (rosterTimeouts graph) observe event owner
        (execution.observeEnvironment (app graph observe)) := by
  let lane := eventInbox graph event owner execution.network.pending
  let pool := arrivalPool event owner execution.network
  let view := execution.observeEnvironment (app graph observe)
  have routed := arrivalPool_eq event owner execution.network unique
  have inbox : pool.inbox owner = lane := by simp [pool, lane, routed]
  have ledger : pool.ledger = execution.network.ledger := by rw [show pool = _ from routed]; rfl
  rw [← selection_from_event_inbox graph observe event owner view]
  let selected := selectPacket event owner lane execution.network.ledger
  have nomination : policy event owner event.val (pool.observe owner) =
      selected.map Message.id := by
    simp only [policy, MessagePool.observe, inbox, ledger, selected]
  let filtered : (app graph observe).EnvironmentView :=
    { view with network := { view.network with pending := lane } }
  have selected_eq : (filtered.network.pending.reverse.find? fun packet =>
      packet.sender = owner ∧ packet.payload.call.event? graph.sequentialize = some event ∧
        filtered.Unpublished (app graph observe) packet.id) = selected := by
    change (lane.reverse.find? _) = _
    unfold selected selectPacket
    apply congrArg (fun test => lane.reverse.find? test)
    funext packet
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl
  change command observe event owner execution.network =
    reactiveLatest (rosterTimeouts graph) observe event owner filtered
  unfold reactiveLatest
  rw [selected_eq]
  have actual : (((cutoff (policy event owner) event.val owner pool).ledger).drop
      execution.network.ledger.length).head? = selected := by
    cases picked : selected with
    | none => simp [cutoff, nomination, picked, ledger]
    | some packet =>
        have inLane : packet ∈ lane := List.mem_reverse.mp (List.mem_of_find?_eq_some picked)
        have pending : pool.lookup packet.id = some packet := by
          rw [show pool = _ from routed]
          exact look_up_pending execution.network unique packet (List.mem_of_mem_filter inLane)
        have published := cutoff_publishes_of_selected (policy event owner) event.val owner pool
          packet.id packet pending ⟨packet, inbox ▸ inLane, rfl⟩ (by rw [nomination, picked]; rfl)
        simp [published, ledger]
  have publishedCall : (((cutoff (policy event owner) event.val owner
      (arrivalPool event owner execution.network)).ledger).drop
        execution.network.ledger.length).head? = selected := by
    simpa only [pool] using actual
  simp only [command, publishedCall]
  cases selected <;> rfl

end Lane

end VegasExperiments.OrderedLedgerLane
