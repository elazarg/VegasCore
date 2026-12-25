module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Basic
public import Vegas.Game.OnePacket.Delivery.Record

@[expose] public section

/-! # How a delivery moves

One step of the one-packet game is a passage of the delivery record
(`GameTheory.Protocol.InformationModel.Passage`): the program stays where it is or moves
by one step, or the delivery fails or is dropped.

* A scheduler round (`Vegas.ServiceRecord.passage`) moves the program only if it
  executes a sample. Including the packet for the open event completes the event, but
  the program has already moved, when the packet was sent. When an event completes, the
  record takes from the program what the public observes then and what is opened next
  (`Vegas.reaching`). If an event expires, then the program goes on as if the player had omitted
  its action, if the program offers that. Otherwise the delivery fails.
* A player at its turn keeps silent (`Vegas.DeliveryRecord.kept`) or sends its choice
  (`Vegas.DeliveryRecord.sent`). Sending moves the program.

The only hidden value that occurs is the one that is opened next.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Math.Probability GameTheory.Protocol.InformationModel
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} (O : ProgramOutline setup omits)
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- The program stays, and the service record becomes `r`. -/
def stayAt (r : ServiceRecord setup timeouts leaks) (toOpen : Option (Raw L)) :
    Passage (setup.offeredProtocol omits) (DeliveryRecord setup timeouts leaks) :=
  .stays fun _ => ⟨some r, toOpen⟩

/-- The record when the contract reaches the program. The service record depends on what the
public observes then. -/
def reaching (r : setup.informationGraph.PublicObservation → ServiceRecord setup timeouts leaks)
    (x : (setup.offeredProtocol omits).History) : DeliveryRecord setup timeouts leaks where
  service := (shown setup x.state).map fun shown => r shown.observation
  toOpen := (shown setup x.state).bind Shown.toOpen

namespace ServiceRecord

/-- The service record after the initial draw. -/
def start (horizon : Nat) (observation : setup.informationGraph.PublicObservation) :
    ServiceRecord setup timeouts leaks where
  remaining := horizon
  actor := none
  rounds := []
  outside := ⟨⟨[], [], [], fun _ => 0⟩, .justOpened observation State.initialAccepted 0, []⟩
  leaked := fun _ => []
  turns := fun _ => []

variable (r : ServiceRecord setup timeouts leaks)

/-- The effect of a scheduler round in which the contract completes an event. -/
def completing (command : (application setup timeouts leaks).Command)
    (network : MessageNetwork.PublicView Player (WitnessedPacket setup.informationGraph))
    (accepted : AcceptedHandles setup.informationGraph)
    (receipts : List (MessageId Player × Bool))
    (observation : setup.informationGraph.PublicObservation) : ServiceRecord setup timeouts leaks :=
  r.round command ⟨network, .justOpened observation accepted r.contract.clock, receipts⟩ r.leaked

open Classical in
/-- What including a packet does. A packet that names an open event in time completes the
event. The program has already moved. -/
def including (toOpen : Option (Raw L)) (id : MessageId Player) :
    Passage (setup.offeredProtocol omits) (DeliveryRecord setup timeouts leaks) :=
  match r.network.lookup id with
  | none => stayAt (r.round (.include id) r.outside r.leaked) toOpen
  | some message =>
      match (message.payload.call.event? setup.informationGraph).filter fun event =>
          r.contract.EventReady event ∧ r.contract.Timely timeouts event with
      | some event => .stays (reaching (r.completing (.include id)
          (r.network.includePending id).2.publicView
          (r.contract.accept event message.payload.call.handle?)
          (r.outside.receipts ++ [(id, true)])))
      | none => stayAt (r.round (.include id) ⟨(r.network.includePending id).2.publicView,
          r.contract, r.outside.receipts ++ [(id, false)]⟩ r.leaked) toOpen

open Classical in
/-- What it does if the open event expires. The program goes on as if the player had omitted its
action, if it offers that. -/
def expiring (event : setup.informationGraph.EventId) :
    Passage (setup.offeredProtocol omits) (DeliveryRecord setup timeouts leaks) :=
  if omits then .drops (fun x => O.left (if r.Sent then O.before x else x))
    (reaching (r.completing (.application (.expire event)) r.outside.network r.contract.accepted
      r.outside.receipts))
  else .fails

open Classical in
/-- **The passage of a scheduler round.** -/
def passage (toOpen : Option (Raw L)) : (application setup timeouts leaks).Command →
      PMF (Passage (setup.offeredProtocol omits) (DeliveryRecord setup timeouts leaks))
  | .activate who =>
      (leaks who ((application setup timeouts leaks).observationContext r.rounds r.outside)).map
        fun selected => stayAt
          (r.round (.activate who) r.outside (r.network.learn who selected).leaked) toOpen
  | .wait => PMF.pure (stayAt (r.round .wait r.outside r.leaked) toOpen)
  | .include id => PMF.pure (r.including toOpen id)
  | .application .advanceClock =>
      PMF.pure (stayAt (r.round (.application .advanceClock)
        { r.outside with application := { r.contract with clock := r.contract.clock + 1 } }
        r.leaked) toOpen)
  | .application (.expire event) =>
      PMF.pure (if r.contract.EventReady event ∧ r.contract.Due timeouts event ∧
          (setup.informationGraph.actor? event).isSome then r.expiring O event
        else stayAt (r.round (.application (.expire event)) r.outside r.leaked) toOpen)
  | .application (.executeSample event) =>
      PMF.pure (if r.contract.EventReady event ∧ setup.informationGraph.actor? event = none then
          .moves (reaching (r.completing (.application (.executeSample event)) r.outside.network
            r.contract.accepted r.outside.receipts))
        else stayAt (r.round (.application (.executeSample event)) r.outside r.leaked) toOpen)

end ServiceRecord

/-- How a player sends its choice: the way an honest player does, or with another candidate. -/
inductive TurnAct (count : Nat) where
  | send
  | sendWith (slot : Fin count)
  deriving Fintype

/-- The number of the candidate that is used. -/
def TurnAct.number {count : Nat} (way : TurnAct count) (key : TurnKey setup timeouts leaks) : Nat :=
  match way with
  | .send => key.canonicalSlot
  | .sendWith slot => slot

theorem TurnAct.number_within {count : Nat} (way : TurnAct count)
    (key : TurnKey setup timeouts leaks) :
    way.number key < count ∨ way.number key = key.canonicalSlot := by
  cases way with
  | send => exact .inr rfl
  | sendWith slot => exact .inl slot.isLt

namespace DeliveryRecord

variable (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)

/-- **The passage of an automatic step.** An activation of a player who has nothing to
send is automatic too. -/
def passage (d : DeliveryRecord setup timeouts leaks) :
    PMF (Passage (setup.offeredProtocol omits) (DeliveryRecord setup timeouts leaks)) :=
  match d.service with
  | none => PMF.pure (.moves (reaching (ServiceRecord.start horizon)))
  | some r =>
      match r.actor with
      | some who => PMF.pure (stayAt (r.respond who none) d.toOpen)
      | none => (scheduler r.rounds r.outside).bind (r.passage O d.toOpen)

/-- What the player who is being activated knows. -/
def key (d : DeliveryRecord setup timeouts leaks) : Option (TurnKey setup timeouts leaks) :=
  d.service.bind fun r => r.actor.map fun who => ⟨who, r.seen who, r.turns who, d.toOpen⟩

/-- The record after the player at its turn sent a packet, or none. -/
def respond (d : DeliveryRecord setup timeouts leaks)
    (packet : TurnKey setup timeouts leaks → Option (WitnessedPacket setup.informationGraph)) :
    DeliveryRecord setup timeouts leaks :=
  { d with service := d.service.bind fun r => d.key.map fun key =>
      r.respond key.owner (packet key) }

/-- **The effect of silence.** -/
def kept (d : DeliveryRecord setup timeouts leaks) : DeliveryRecord setup timeouts leaks :=
  d.respond fun _ => none

/-- **The effect of sending a choice.** -/
def sent {count : Nat} (d : DeliveryRecord setup timeouts leaks) (way : TurnAct count) :
    DeliveryRecord setup timeouts leaks :=
  d.respond fun key => key.packet (way.number key)

end DeliveryRecord

end Vegas
