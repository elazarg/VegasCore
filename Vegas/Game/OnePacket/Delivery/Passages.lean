module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Basic
public import Vegas.Game.OnePacket.Delivery.Record

@[expose] public section

/-! # How a delivery moves

One step of the one-packet game is a passage of the delivery record
(`GameTheory.Protocol.InformationModel.Passage`): the program stays where it is, moves
by one step, or the delivery fails.

* A scheduler round (`Vegas.ServiceRecord.passage`) moves the program only if it
  executes a sample. Including the packet for the open event completes the event, but
  the program has already moved, when the packet was sent. The delivery fails if an
  event expires.
* A player at its turn chooses between waiting and sending
  (`Vegas.DeliveryRecord.act`). Sending moves the program.

All of this is computed from the delivery record. Hidden values do not occur.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Math.Probability GameTheory.Protocol.InformationModel
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- The values shown. -/
def shownStore (shown : Option (Shown setup)) :
    EventGraph.Store setup.informationGraph.layout :=
  shown.elim (fun _ => none) Shown.store

/-- The program stays, and the service record becomes `r`. -/
def stayAt (r : ServiceRecord setup timeouts leaks) :
    Passage setup.intendedProtocol (DeliveryRecord setup timeouts leaks) :=
  .stays fun x => .of (some r) x.state

/-- The program moves, and the next service record may depend on what the program then
shows the public. -/
def moveTo (r : Option (Shown setup) → ServiceRecord setup timeouts leaks) :
    Passage setup.intendedProtocol (DeliveryRecord setup timeouts leaks) :=
  .moves fun x => .of (some (r (shown setup True x.state))) x.state

namespace ServiceRecord

/-- The service record after the initial draw. -/
def start (horizon : Nat) (shown : Option (Shown setup)) :
    ServiceRecord setup timeouts leaks where
  remaining := horizon
  actor := none
  rounds := []
  outside := ⟨⟨[], [], [], fun _ => 0⟩, PublicView.start (shownStore shown), []⟩
  leaked := fun _ => []
  turns := fun _ => []

variable (r : ServiceRecord setup timeouts leaks)

open Classical in
/-- What the scheduler sees after including a packet. A packet that names an open event
in time completes the event, with the values that the program already shows. -/
def included (shown : Option (Shown setup)) (id : MessageId Player) :
    (application setup timeouts leaks).EnvironmentView :=
  match r.network.lookup id with
  | none => r.outside
  | some message =>
      match (message.payload.call.event? setup.informationGraph).filter fun event =>
          r.contract.EventReady event ∧ r.contract.Timely timeouts event with
      | some event =>
          ⟨(r.network.includePending id).2.publicView,
            r.contract.complete event message.payload.call.handle? (shownStore shown),
            r.outside.receipts ++ [(id, true)]⟩
      | none =>
          ⟨(r.network.includePending id).2.publicView, r.contract,
            r.outside.receipts ++ [(id, false)]⟩

open Classical in
/-- **The passage of a scheduler round.** -/
def passage (shown : Option (Shown setup)) :
    (application setup timeouts leaks).Command →
      PMF (Passage setup.intendedProtocol (DeliveryRecord setup timeouts leaks))
  | .activate who =>
      (leaks who ((application setup timeouts leaks).observationContext r.rounds r.outside)).map
        fun selected => stayAt
          (r.round (.activate who) r.outside (r.network.learn who selected).leaked)
  | .wait => PMF.pure (stayAt (r.round .wait r.outside r.leaked))
  | .include id =>
      PMF.pure (stayAt (r.round (.include id) (r.included shown id) r.leaked))
  | .application .advanceClock =>
      PMF.pure (stayAt (r.round (.application .advanceClock)
        { r.outside with application := { r.contract with clock := r.contract.clock + 1 } }
        r.leaked))
  | .application (.expire event) =>
      PMF.pure (if r.contract.EventReady event ∧ r.contract.Due timeouts event ∧
          (setup.informationGraph.actor? event).isSome then .fails
        else stayAt (r.round (.application (.expire event)) r.outside r.leaked))
  | .application (.executeSample event) =>
      PMF.pure (if r.contract.EventReady event ∧ setup.informationGraph.actor? event = none then
          moveTo fun shown => r.round (.application (.executeSample event))
            { r.outside with application := r.contract.complete event none (shownStore shown) }
            r.leaked
        else stayAt (r.round (.application (.executeSample event)) r.outside r.leaked))

end ServiceRecord

/-- How a player acts at its turn. It waits, or sends its choice the way an honest
player does, or sends it with another candidate. -/
inductive TurnAct (count : Nat) where
  | wait
  | send
  | sendWith (slot : Fin count)
  deriving Fintype

namespace DeliveryRecord

variable (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)

/-- **The passage of an automatic step.** An activation of a player who has nothing to
send is automatic too. -/
def passage (d : DeliveryRecord setup timeouts leaks) :
    PMF (Passage setup.intendedProtocol (DeliveryRecord setup timeouts leaks)) :=
  match d.service with
  | none => PMF.pure (moveTo (ServiceRecord.start horizon))
  | some r =>
      match r.actor with
      | some who => PMF.pure (stayAt (r.respond who none))
      | none => (scheduler r.rounds r.outside).bind (r.passage d.shown)

/-- What the player who is being activated knows. -/
def key (d : DeliveryRecord setup timeouts leaks) : Option (TurnKey setup timeouts leaks) :=
  d.service.bind fun r => r.actor.map fun who => ⟨who, r.seen who, r.turns who, d.shown⟩

/-- **The effect of a way to act.** -/
def act {count : Nat} (d : DeliveryRecord setup timeouts leaks) (way : TurnAct count) :
    Passage setup.intendedProtocol (DeliveryRecord setup timeouts leaks) :=
  match d.service, d.key with
  | some r, some key =>
      match way with
      | .wait => stayAt (r.respond key.owner none)
      | .send => moveTo fun _ => r.respond key.owner (key.packet key.canonicalSlot)
      | .sendWith slot => moveTo fun _ => r.respond key.owner (key.packet slot)
  | _, _ => .fails

end DeliveryRecord

end Vegas
