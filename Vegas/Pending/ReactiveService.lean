module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveRuntime
public import Interaction.ReactivePublication
public import Interaction.MessageNetworkIdentity
public import Vegas.Pending.ServicePlan

@[expose] public section

/-! # Reserved service with one owner activation

A network opportunity can activate any player, include a packet, or wait.
Activation samples private observations using a separate rule. Those samples
are absent from scheduler state and recall.
Application sampling, clock ticks, and expiry remain controlled by the
service contract. Each strategic visit reserves one owner activation followed
by network opportunities and event-addressed inclusion. There is no reaction
roster and no private preparation phase.
Each envelope can be included at most once, including when its call is rejected.
Retrying a call requires a fresh envelope.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

inductive NetworkChoice (Player : Type) where
  | activate (who : Player)
  | include (id : MessageId Player)
  | wait

def NetworkChoice.command (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)) :
    NetworkChoice Player → ((reactiveApplication timeouts) leaks).Command
  | .activate who => .activate who
  | .include id => .include id
  | .wait => .wait

abbrev NetworkPolicy (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)) :=
  List ((reactiveApplication timeouts) leaks).EnvironmentEntry →
    ((reactiveApplication timeouts) leaks).EnvironmentView → PMF (NetworkChoice Player)

/-- A network policy branches finitely at every recall and view. -/
class NetworkPolicy.FiniteSupport {timeouts : EventTimeouts graph}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
    (network : (NetworkPolicy timeouts) leaks) : Prop where
  support_finite : ∀ history view, (network history view).support.Finite

/-- Selection is by event and authenticated author, excluding spent identifiers. -/
def reactiveLatest (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (event : graph.EventId) (owner : Player)
    (view : ((reactiveApplication timeouts) leaks).EnvironmentView) :
      ((reactiveApplication timeouts) leaks).Command :=
  match view.network.pending.reverse.find? (fun message =>
      message.sender = owner ∧ message.payload.call.event? graph = some event ∧
        view.Unpublished ((reactiveApplication timeouts) leaks) message.id) with
  | none => .wait
  | some message => .include message.id

def interactionInstruction (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (network : (NetworkPolicy timeouts) leaks)
    (history : List ((reactiveApplication timeouts) leaks).EnvironmentEntry)
    (view : ((reactiveApplication timeouts) leaks).EnvironmentView) :
    ServiceInstruction graph → PMF ((reactiveApplication timeouts) leaks).Command
  | .player who => PMF.pure (.activate who)
  | .wire => (network history view).map (fun choice =>
      ((reactiveApplication timeouts) leaks).atMostOnceCommand view (choice.command timeouts leaks))
  | .includeLatest event owner => PMF.pure ((reactiveLatest timeouts) leaks event owner view)
  | .sample event => PMF.pure (.application (.executeSample event))
  | .tick => PMF.pure (.application .advanceClock)
  | .expire event => PMF.pure (.application (.expire event))

end Vegas.EventGraphRuntime

-- ReactiveBindingService and ReactiveDisclosureService prove full wire-block
-- realization under prescribed-owner packet integrity. Conflicting packets
-- from earlier deviations by that owner require a separate continuation analysis.
