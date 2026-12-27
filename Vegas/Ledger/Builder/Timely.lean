module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Builder.Reserved
public import Vegas.Ledger.Contract.PublicState

@[expose] public section

/-! # Timely builders

The builder chooses every command from the public history: whom to activate, which packet to
include, when to advance the clock, when to expire an event or to sample. A builder is timely if
it gives every owner a turn, includes the packet that the owner sends, and completes the program
by its horizon. A *slot* is the time between two clock advances, so the public clock counts slots.

The bounds are per event. `delay event` bounds how many slots an owned event may be ready before
its owner is activated, and `bound event` how many slots an owner's sole packet for a ready event
may wait for inclusion. A packet sent at the first turn is in time when
`delay event + bound event < deadlines.duration event`.

Every condition quantifies over all legal histories, including those in which players deviate.
The builder is fixed in advance and reads only the public view.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

/-- Some recorded activation of `owner` saw `event` ready, in the readiness
episode that started at clock `entered`. -/
def OwnerActivatedSince (history : List (reactiveApplication deadlines leaks).EnvironmentEntry)
    (event : graph.EventId) (owner : Player) (entered : Nat) : Prop :=
  ∃ entry ∈ history, entry.command = .activate owner ∧
    entry.beforeView.application.readySince event = some entered ∧
    entry.beforeView.application.EventReady event

/-- The reaction bound at a fixed execution. -/
def ReactionBoundAt (execution : (reactiveApplication deadlines leaks).Execution)
    (delay : graph.EventId → Nat) : Prop :=
  ∀ event owner entered, graph.actor? event = some owner →
    execution.application.publicView.EventReady event →
    execution.application.readySince event = some entered →
    entered + delay event < execution.application.clock →
    OwnerActivatedSince deadlines leaks execution.environmentRecall event owner entered

/-- **Reaction bound.** Once an owned event has been ready for more
than `delay event` slots, its owner has been activated since it became ready.
Further activations of anyone are allowed. -/
def ReactionBound (initial : PMF (reactiveApplication deadlines leaks).State) (horizon : Nat)
    (builder : (reactiveApplication deadlines leaks).Builder)
    (delay : graph.EventId → Nat) : Prop :=
  ∀ (control : (reactiveApplication deadlines leaks).Control),
    ((reactiveApplication deadlines leaks).protocol initial horizon builder).Trace
      (some control) →
    ReactionBoundAt deadlines leaks control.execution delay

/-- `entry` emitted a packet authored by the author of `id`, addressed to
`event`, whose identifier is not `id`: another identifier of the same author
for the same event. Relayed packets of other authors do not count. -/
def EmitsOtherFor (entry : (reactiveApplication deadlines leaks).PlayerEntry)
    (event : graph.EventId) (id : MessageId Player) : Prop :=
  ∃ message, entry.emitted = some message ∧ message.sender = id.1 ∧
    message.payload.packet.event? graph = some event ∧ message.id ≠ id

/-- The inclusion bound at a fixed execution, with the same premises on uniqueness and time. -/
def InclusionBoundAt (execution : (reactiveApplication deadlines leaks).Execution)
    (bound : graph.EventId → Nat) : Prop :=
  ∀ event owner, graph.actor? event = some owner →
  ∀ (earlier later : List (reactiveApplication deadlines leaks).PlayerEntry) entry message,
    execution.logs owner = earlier ++ entry :: later →
    entry.emitted = some message → message.sender = owner →
    message.payload.packet.event? graph = some event →
    entry.beforeView.application.publicView.EventReady event →
    (∀ other ∈ earlier ++ later, ¬ EmitsOtherFor deadlines leaks other event message.id) →
    event ∉ execution.application.config.cut.completed →
    entry.beforeView.application.publicView.clock + bound event < execution.application.clock →
    ∃ accepted, (message.id, accepted) ∈ execution.receipts

/-- **Inclusion bound.** When an owner has authored a
packet addressed to its event while the event was ready at clock `sent`, and
every packet of its own that the owner ever emits for that event carries the
same identifier,
that packet has a receipt once the clock passes `sent + bound event`, unless the
event has completed. Including any other packet, in any order, is allowed.

Only an owner's sole identifier is protected. Each fresh submission allocates
an identifier owned by its sender. A prescribed owner submits one packet per
event and remains silent afterward. Another player's fresh packet, even one
addressed to the owner's event or carrying a forwarded certificate, does not void
the protection: the builder distinguishes authors by signature. An owner that
emits several identifiers for one event deviates from every prescribed client;
what the builder then includes is part of that deviation's law, rather than
a guarantee of the contract. -/
def InclusionBound (initial : PMF (reactiveApplication deadlines leaks).State)
    (horizon : Nat) (builder : (reactiveApplication deadlines leaks).Builder)
    (bound : graph.EventId → Nat) : Prop :=
  ∀ (control : (reactiveApplication deadlines leaks).Control),
    ((reactiveApplication deadlines leaks).protocol initial horizon builder).Trace
      (some control) →
    InclusionBoundAt deadlines leaks control.execution bound

/-- **Timely builders**: the conditions for a fixed horizon and builder, with
per-event reaction bounds `delay` and inclusion bounds `bound`. Finite
branching of the builder is a separate instance (`FiniteNature`). -/
structure TimelyBuilder (initial : PMF (reactiveApplication deadlines leaks).State)
    (horizon : Nat) (builder : (reactiveApplication deadlines leaks).Builder)
    (delay bound : graph.EventId → Nat) : Prop where
  reaction : ReactionBound deadlines leaks initial horizon builder delay
  inclusion : InclusionBound deadlines leaks initial horizon builder bound
  completes : CompletesPlay deadlines leaks initial horizon builder

/-- Every owned event leaves room for one reaction and one inclusion before its
deadline. -/
def MeetsDeadlines (delay bound : graph.EventId → Nat) : Prop :=
  ∀ event, (graph.actor? event).isSome → delay event + bound event < deadlines.duration event

/-! ## Conditions on the builder at a fixed execution -/

/-- A ledger inclusion contract supplies its fixed-execution condition. -/
theorem InclusionBound.at {initial : PMF (State graph)} {horizon : Nat}
    {builder : (reactiveApplication deadlines leaks).Builder} {bound : graph.EventId → Nat}
    (inclusion : InclusionBound deadlines leaks initial horizon builder bound)
    (control : (reactiveApplication deadlines leaks).Control)
    (trace : ((reactiveApplication deadlines leaks).protocol initial horizon builder).Trace
      (some control)) : InclusionBoundAt deadlines leaks control.execution bound :=
  inclusion control trace

end Vegas.Ledger
