module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.HonestResponse
public import Vegas.Game.OnePacket.Delivery.Shown
public import Vegas.Game.OnePacket.History.FreshSlots
public import Vegas.Ledger.View.PublicCompletion

@[expose] public section

/-! # The delivery record of a one-packet run

A run of the one-packet game delivers the choices of a program through a network, a
scheduler and a contract. The *service record* (`Vegas.ServiceRecord`) is everything
about a run except the hidden values: what the scheduler sees and remembers, the
packets that leaked to each player, and what each player saw and sent at its turns.
The *delivery record* (`Vegas.DeliveryRecord`) adds one hidden value: the one that the open
event opens. Its owner knows it, and may choose when to send by it.

The rest of the file reads the record: whether the choice for the open event has been
sent (`Vegas.ServiceRecord.Sent`), whose turn it is (`Vegas.DeliveryRecord.turn`),
whose packet is late (`Vegas.DeliveryRecord.late`), and what the player at its turn
knows (`Vegas.DeliveryRecord.key`). It also gives the effect of a response
(`Vegas.ServiceRecord.respond`) and of a scheduler round (`Vegas.ServiceRecord.round`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]

/-- The packet submitted for an event that is ready, if there is one. It is looked up
among all submitted packets, and not among the pending ones: a late packet may be
rejected and leave the pool while its event is still open. -/
def openPacket {graph : EventGraph Player L}
    (inputs : List (Message Player (WitnessedPacket graph))) (view : PublicView graph) :
    Option (Message Player (WitnessedPacket graph)) :=
  inputs.find? fun message => decide (∃ event,
    message.payload.call.event? graph = some event ∧ view.EventReady event)

theorem openPacket_names {graph : EventGraph Player L}
    {inputs : List (Message Player (WitnessedPacket graph))} {view : PublicView graph}
    {message : Message Player (WitnessedPacket graph)}
    (first : openPacket inputs view = some message) :
    message ∈ inputs ∧ ∃ event, message.payload.call.event? graph = some event ∧
      view.EventReady event :=
  ⟨List.mem_of_find?_eq_some first, of_decide_eq_true (List.find?_some
    (p := fun message : Message Player (WitnessedPacket graph) => decide (∃ event,
      message.payload.call.event? graph = some event ∧ view.EventReady event)) first)⟩

theorem openPacket_eq_none {graph : EventGraph Player L}
    {inputs : List (Message Player (WitnessedPacket graph))} {view : PublicView graph} :
    openPacket inputs view = none ↔ ∀ message ∈ inputs, ∀ event,
      message.payload.call.event? graph = some event → ¬ view.EventReady event := by
  unfold openPacket
  rw [List.find?_eq_none]
  simp

/-- The first packet for a ready event is the one that is looked up. -/
theorem openPacket_append {graph : EventGraph Player L}
    {inputs : List (Message Player (WitnessedPacket graph))} {view : PublicView graph}
    (unsent : openPacket inputs view = none) {message : Message Player (WitnessedPacket graph)}
    {event : graph.EventId} (named : message.payload.call.event? graph = some event)
    (ready : view.EventReady event) :
    openPacket (inputs ++ [message]) view = some message := by
  unfold openPacket at unsent ⊢
  rw [List.find?_append, unsent, Option.none_or, List.find?_singleton]
  exact ite_eq_left (decide_eq_true ⟨event, named, ready⟩)

theorem openPacket_congr {graph : EventGraph Player L}
    {inputs : List (Message Player (WitnessedPacket graph))} {first second : PublicView graph}
    (same : first.observation.completionOrder = second.observation.completionOrder) :
    openPacket inputs first = openPacket inputs second := by
  refine congrArg (fun test => inputs.find? test) (funext fun message => ?_)
  refine decide_eq_decide.mpr (exists_congr fun event => and_congr_right fun _ => ?_)
  simp only [PublicView.EventReady, same]

variable [DecidableEq Player]

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

/-- What a player saw at a turn, without hidden values, and the packet it sent. -/
abbrev TurnRecord :=
  OperationalView setup timeouts leaks × Option (Message Player (WitnessedPacket
    setup.informationGraph))

/-- **Everything about a run except the hidden values.** -/
@[ext] structure ServiceRecord where
  /-- Scheduler rounds left. -/
  remaining : Nat
  /-- The player being activated, if any. -/
  actor : Option Player
  /-- The scheduler's earlier views and commands. -/
  rounds : List (application setup timeouts leaks).EnvironmentEntry
  /-- What the scheduler sees now: the public network, the contract, the receipts. -/
  outside : (application setup timeouts leaks).EnvironmentView
  /-- The pending packets leaked to each player. -/
  leaked : Player → List (Message Player (WitnessedPacket setup.informationGraph))
  /-- The earlier turns of each player. -/
  turns : Player → List (TurnRecord setup timeouts leaks)

/-- The service record of a state of the one-packet game. -/
def serviceRecord (control : (application setup timeouts leaks).Control) :
    ServiceRecord setup timeouts leaks where
  remaining := control.remaining
  actor := control.actor
  rounds := control.execution.environmentRecall
  outside := control.execution.observeEnvironment (application setup timeouts leaks)
  leaked := control.execution.network.leaked
  turns who := (control.execution.logs who).map fun entry =>
    (operationalView setup timeouts leaks entry.beforeView, entry.emitted)

variable {setup timeouts leaks}

namespace ServiceRecord

variable (r : ServiceRecord setup timeouts leaks)

/-- The public view of the contract. -/
def contract : PublicView setup.informationGraph := r.outside.application

/-- The message network. -/
def network : MessageNetwork Player (WitnessedPacket setup.informationGraph) :=
  ⟨r.outside.network.pending, r.outside.network.ledger, r.leaked, r.outside.network.inputs,
    r.outside.network.nextSerial⟩

/-- What a player sees now, without hidden values. -/
def seen (who : Player) : OperationalView setup timeouts leaks :=
  (r.contract, r.network.observe who, r.outside.receipts)

/-- The choice for the open event has been sent. -/
def Sent : Prop := (openPacket r.outside.network.inputs r.contract).isSome

/-- The player who kept silent at the first opportunity to act at the open event. -/
def late : Option Player :=
  r.contract.openEvent?.bind fun event => (setup.informationGraph.actor? event).filter fun who =>
    ((r.turns who).find? fun turn => turn.1.1.ownTurn? who = some event).any (·.2.isNone)

/-- The effect of a response that submits the given packet, or none. -/
def respond (who : Player) (packet : Option (WitnessedPacket setup.informationGraph)) :
    ServiceRecord setup timeouts leaks :=
  { r with
    actor := none
    outside := { r.outside with
      network := (packet.elim r.network fun packet =>
        (r.network.submit who packet).2).publicView }
    turns := fun observer => if observer = who then
        r.turns who ++ [(r.seen who, packet.map fun packet => (r.network.submit who packet).1)]
      else r.turns observer }

/-- The effect of a scheduler round that leaves the given public view and leaked
packets. -/
def round (command : (application setup timeouts leaks).Command)
    (outside : (application setup timeouts leaks).EnvironmentView)
    (leaked : Player → List (Message Player (WitnessedPacket setup.informationGraph))) :
    ServiceRecord setup timeouts leaks where
  remaining := r.remaining - 1
  actor := command.actor? (application setup timeouts leaks)
  rounds := r.rounds ++ [⟨r.outside, command⟩]
  outside := outside
  leaked := leaked
  turns := r.turns

end ServiceRecord

@[simp] theorem serviceRecord_network (control : (application setup timeouts leaks).Control) :
    (serviceRecord setup timeouts leaks control).network = control.execution.network := rfl

/-- The packet that a response emits. -/
def emitted (execution : (application setup timeouts leaks).Execution) (who : Player)
    (action : (application setup timeouts leaks).Action) :
    Option (WitnessedPacket setup.informationGraph) :=
  action.transmission.map fun submission =>
    (application setup timeouts leaks).packet
      ((application setup timeouts leaks).submit execution.application who submission) who
      (execution.network.known who) submission

/-- **A response on the service record.** Only the emitted packet matters. -/
theorem serviceRecord_respond (control : (application setup timeouts leaks).Control)
    (who : Player) (action : (application setup timeouts leaks).Action) :
    serviceRecord setup timeouts leaks { control with
      actor := none
      execution := control.execution.respond (application setup timeouts leaks) who action } =
      (serviceRecord setup timeouts leaks control).respond who
        (emitted control.execution who action) := by
  have turns : ∀ (packet : Option (Message Player (WitnessedPacket setup.informationGraph))),
      (control.execution.respond (application setup timeouts leaks) who action).logs who =
        control.execution.logs who ++
          [⟨control.execution.observe (application setup timeouts leaks) who, action, packet⟩] →
      ∀ observer, ((control.execution.respond (application setup timeouts leaks) who
          action).logs observer).map (fun entry =>
            (operationalView setup timeouts leaks entry.beforeView, entry.emitted)) =
        if observer = who then (serviceRecord setup timeouts leaks control).turns who ++
            [((serviceRecord setup timeouts leaks control).seen who, packet)]
          else (serviceRecord setup timeouts leaks control).turns observer := by
    intro packet logs observer
    split
    · rename_i same
      subst same
      rw [logs, List.map_append]
      rfl
    · rename_i different
      rw [(application setup timeouts leaks).respond_recall_other control.execution who observer
        different]
      rfl
  rcases action with ⟨_ | submission⟩
  · refine ServiceRecord.ext rfl rfl rfl rfl rfl (funext (turns none ?_))
    simp [ReactiveApplication.Execution.respond]
  · refine ServiceRecord.ext rfl rfl rfl ?_ rfl (funext (turns (some _) ?_))
    · change ReactiveApplication.EnvironmentView.mk _ _ _ = _
      congr 1
      exact (reactive_respond_application timeouts leaks control.execution who
        ⟨some submission⟩).2
    · simp only [ReactiveApplication.Execution.respond, ↓reduceIte]
      rfl

/-- **A scheduler round on the service record.** -/
theorem serviceRecord_round {remaining : Nat} {actor : Option Player}
    {execution next : (application setup timeouts leaks).Execution}
    {command : (application setup timeouts leaks).Command}
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      command).support) :
    serviceRecord setup timeouts leaks
        ⟨remaining, command.actor? (application setup timeouts leaks), next⟩ =
      (serviceRecord setup timeouts leaks ⟨remaining + 1, actor, execution⟩).round command
        (next.observeEnvironment (application setup timeouts leaks)) next.network.leaked := by
  refine ServiceRecord.ext rfl rfl ?_ rfl rfl (funext fun who => ?_)
  · obtain ⟨next, _, rfl⟩ := PMF.support_map .. ▸ reached
    rfl
  · change (next.logs who).map _ = (execution.logs who).map _
    rw [(application setup timeouts leaks).environmentStep_recall execution next command reached]

variable (setup timeouts leaks) in
/-- What a player at its turn knows about the delivery: what it sees, its earlier
turns, and the value that it opens now, if it opens one. -/
structure TurnKey where
  owner : Player
  seen : OperationalView setup timeouts leaks
  turns : List (TurnRecord setup timeouts leaks)
  toOpen : Option (Raw L)

namespace TurnKey

variable (key : TurnKey setup timeouts leaks)

/-- The event at which the player acts. -/
def event? : Option setup.informationGraph.EventId := key.seen.1.ownTurn? key.owner

/-- The packets the player has sent. -/
def outputs : List (Message Player (WitnessedPacket setup.informationGraph)) :=
  key.turns.filterMap Prod.snd

/-- The commitment for an event with a prepared candidate. -/
def commitment (event : setup.informationGraph.EventId) (slot : Nat) :
    WitnessedPacket setup.informationGraph :=
  ⟨.commitment event (key.owner, .prepared slot), none,
    key.seen.1.tokenFor (.commitment event (key.owner, .prepared slot))⟩

/-- The candidate that an honest player uses. -/
def canonicalSlot : Nat :=
  (publicFreshSlot key.outputs key.owner (key.seen.1.bindingCount key.owner)).getD 0

open Classical in
/-- The candidate meant by a number: the numbered one if it is free, and otherwise the
one that an honest player uses. -/
def slot (number : Nat) : Nat :=
  if SlotCommitted key.outputs key.owner number then key.canonicalSlot else number

/-- The opening of an accepted handle with a value. -/
def opening (event : setup.informationGraph.EventId) (handle : Handle setup.informationGraph)
    (raw : Raw L) : WitnessedPacket setup.informationGraph :=
  ⟨.opening event handle raw, some ⟨handle, raw⟩, key.seen.1.tokenFor (.opening event handle raw)⟩

/-- **The packet that carries a choice of the program.** At a binding it is a
commitment, and the number selects the candidate. At a reveal it opens the value that
was bound. In both cases it does not depend on the choice. -/
def packet (number : Nat) : Option (WitnessedPacket setup.informationGraph) :=
  key.event?.bind fun event =>
    match nodeView setup.informationGraph event with
    | .bind .. => some (key.commitment event (key.slot number))
    | .resolve _ _ binding .. => (key.seen.1.accepted binding.field).bind fun handle =>
        key.toOpen.map (key.opening event handle)
    | .sample .. => none

/-- The player has had this turn before. -/
def Again : Prop := ∃ turn ∈ key.turns, turn.1.1.ownTurn? key.owner = key.event?

/-- What the player knew at each of its chances to act at an event, newest first. The turns are
given newest first too. -/
def chances (owner : Player) (toOpen : Option (Raw L))
    (event : Option setup.informationGraph.EventId) :
    List (TurnRecord setup timeouts leaks) → List (Option (TurnKey setup timeouts leaks))
  | [] => []
  | turn :: earlier => if turn.1.1.ownTurn? owner = event then
      some ⟨owner, turn.1, earlier.reverse, toOpen⟩ :: chances owner toOpen event earlier
    else chances owner toOpen event earlier

/-- The earlier chances of the player to act at the event. -/
def before : List (Option (TurnKey setup timeouts leaks)) :=
  chances key.owner key.toOpen key.event? key.turns.reverse

end TurnKey

variable (setup timeouts leaks) in
/-- **The delivery record**: the service record, and the value that the open event opens, if it
opens one. There is no service record before the initial draw. -/
@[ext] structure DeliveryRecord where
  service : Option (ServiceRecord setup timeouts leaks)
  toOpen : Option (Raw L)

namespace DeliveryRecord

/-- The choice for the open event has been sent. -/
def Sent (d : DeliveryRecord setup timeouts leaks) : Prop := ∃ r ∈ d.service, r.Sent

/-- What the program shows at the point that the contract has reached. -/
def shown (d : DeliveryRecord setup timeouts leaks) : Option (Shown setup) :=
  d.service.map fun r => ⟨r.contract.observation, d.toOpen⟩

open Classical in
/-- The player whose turn it is to act for the program. -/
def turn (d : DeliveryRecord setup timeouts leaks) : Option Player :=
  d.service.bind fun r => if r.Sent then none else
    r.actor.filter fun who => (r.contract.ownTurn? who).isSome

/-- The player whose delivery is late. -/
def late (d : DeliveryRecord setup timeouts leaks) : Option Player :=
  d.service.bind ServiceRecord.late

open Classical in
/-- The chances at which the player who is late has kept silent, as long as it has sent
nothing. -/
def waited (d : DeliveryRecord setup timeouts leaks) :
    List (Option (TurnKey setup timeouts leaks)) :=
  d.service.elim [] fun r => if r.Sent then [] else r.late.elim [] fun who =>
    TurnKey.chances who d.toOpen r.contract.openEvent? (r.turns who).reverse

end DeliveryRecord

variable (setup timeouts leaks) in
/-- The delivery record of a state of the one-packet game. -/
def deliveryRecord (state : (application setup timeouts leaks).ProtocolState) :
    DeliveryRecord setup timeouts leaks where
  service := state.map (serviceRecord setup timeouts leaks)
  toOpen := (nativeDecodedState setup timeouts leaks state).bind (toOpen setup)

end Vegas
