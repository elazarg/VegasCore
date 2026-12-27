module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Builder.Reserved
public import Vegas.Ledger.Contract.PublicState

@[expose] public section

/-! # The asynchronous service contract

An environment scheduler of the reactive runtime already chooses every command
from the public environment history: whom to activate, which packet to
include, when to advance the clock, when to expire or sample. The asynchronous
chain model is therefore a contract on schedulers, not a new runtime. A *slot*
is the time between two clock advances, so the public clock counts slots.

The contract has per-event bounds. `delay event` bounds how many slots an
owned event may be ready before its owner is activated, and `bound event` how
many slots an owner's sole packet for a ready event may wait for inclusion.
Together they make a prescribed packet timely when
`delay event + bound event < timeouts.duration event`.

Every requirement quantifies over all legal histories of the raw protocol,
including those in which players deviate. The scheduler is exogenous: it is
fixed with the service and reads only the public environment view.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

/-- Some recorded activation of `owner` saw `event` ready, in the readiness
episode that started at clock `entered`. -/
def OwnerActivatedSince (history : List (reactiveApplication timeouts leaks).EnvironmentEntry)
    (event : graph.EventId) (owner : Player) (entered : Nat) : Prop :=
  ∃ entry ∈ history, entry.command = .activate owner ∧
    entry.beforeView.application.activatedAt event = some entered ∧
    entry.beforeView.application.EventReady event

/-- The native opportunity condition at a fixed execution. -/
def OpportunityAt (execution : (reactiveApplication timeouts leaks).Execution)
    (delay : graph.EventId → Nat) : Prop :=
  ∀ event owner entered, graph.actor? event = some owner →
    execution.application.publicView.EventReady event →
    execution.application.activatedAt event = some entered →
    entered + delay event < execution.application.clock →
    OwnerActivatedSince timeouts leaks execution.environmentRecall event owner entered

/-- **Opportunity within `delay`.** Once an owned event has been ready for more
than `delay event` slots, its owner has been activated since it became ready.
Further activations of anyone are allowed. -/
def Opportunity (initial : PMF (reactiveApplication timeouts leaks).State) (horizon : Nat)
    (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    (delay : graph.EventId → Nat) : Prop :=
  ∀ (control : (reactiveApplication timeouts leaks).Control),
    ((reactiveApplication timeouts leaks).protocol initial horizon scheduler).Trace
      (some control) →
    OpportunityAt timeouts leaks control.execution delay

/-- `entry` emitted a packet authored by the author of `id`, addressed to
`event`, whose identifier is not `id`: another identifier of the same author
for the same event. Relayed packets of other authors do not count. -/
def EmitsOtherFor (entry : (reactiveApplication timeouts leaks).PlayerEntry)
    (event : graph.EventId) (id : MessageId Player) : Prop :=
  ∃ message, entry.emitted = some message ∧ message.sender = id.1 ∧
    message.payload.call.event? graph = some event ∧ message.id ≠ id

/-- The native protected-inclusion condition at a fixed execution, retaining the
same recalled-packet uniqueness and strict timing premises. -/
def ProtectedInclusionAt (execution : (reactiveApplication timeouts leaks).Execution)
    (bound : graph.EventId → Nat) : Prop :=
  ∀ event owner, graph.actor? event = some owner →
  ∀ (earlier later : List (reactiveApplication timeouts leaks).PlayerEntry) entry message,
    execution.logs owner = earlier ++ entry :: later →
    entry.emitted = some message → message.sender = owner →
    message.payload.call.event? graph = some event →
    entry.beforeView.application.publicView.EventReady event →
    (∀ other ∈ earlier ++ later, ¬ EmitsOtherFor timeouts leaks other event message.id) →
    event ∉ execution.application.config.cut.completed →
    entry.beforeView.application.publicView.clock + bound event < execution.application.clock →
    ∃ accepted, (message.id, accepted) ∈ execution.receipts

/-- **Protected inclusion within `bound`.** When an owner has authored a
packet addressed to its event while the event was ready at clock `sent`, and
every packet of its own that the owner ever emits for that event carries the
same identifier,
that packet has a receipt once the clock passes `sent + bound event`, unless the
event has completed. Including any other packet, in any order, is allowed.

Only an owner's sole identifier is protected. Each fresh submission allocates
an identifier owned by its sender. A prescribed owner submits one packet per
event and remains silent afterward. Another player's fresh packet, even one
addressed to the owner's event or carrying forwarded evidence, does not void
the protection: the builder distinguishes authors by signature. An owner that
emits several identifiers for one event deviates from every prescribed client;
what the scheduler then includes is part of that deviation's law, rather than
a guarantee of the contract. -/
def ProtectedInclusion (initial : PMF (reactiveApplication timeouts leaks).State)
    (horizon : Nat) (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    (bound : graph.EventId → Nat) : Prop :=
  ∀ (control : (reactiveApplication timeouts leaks).Control),
    ((reactiveApplication timeouts leaks).protocol initial horizon scheduler).Trace
      (some control) →
    ProtectedInclusionAt timeouts leaks control.execution bound

/-- The asynchronous service contract for a fixed horizon and scheduler, with
per-event reaction bounds `delay` and inclusion bounds `bound`. Finite
branching of the scheduler is a separate instance (`FiniteNature`). -/
structure AsyncContract (initial : PMF (reactiveApplication timeouts leaks).State)
    (horizon : Nat) (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    (delay bound : graph.EventId → Nat) : Prop where
  opportunity : Opportunity timeouts leaks initial horizon scheduler delay
  inclusion : ProtectedInclusion timeouts leaks initial horizon scheduler bound
  completes : CompletesPlay timeouts leaks initial horizon scheduler

/-- Every owned event leaves room for one reaction and one inclusion before its
deadline. -/
def AsyncTimely (delay bound : graph.EventId → Nat) : Prop :=
  ∀ event, (graph.actor? event).isSome → delay event + bound event < timeouts.duration event

/-! ## Service conditions at a fixed native execution -/

/-- A native inclusion contract supplies its fixed-execution condition. -/
theorem ProtectedInclusion.at {initial : PMF (State graph)} {horizon : Nat}
    {scheduler : (reactiveApplication timeouts leaks).Scheduler} {bound : graph.EventId → Nat}
    (inclusion : ProtectedInclusion timeouts leaks initial horizon scheduler bound)
    (control : (reactiveApplication timeouts leaks).Control)
    (trace : ((reactiveApplication timeouts leaks).protocol initial horizon scheduler).Trace
      (some control)) : ProtectedInclusionAt timeouts leaks control.execution bound :=
  inclusion control trace

end Vegas.EventGraphRuntime
