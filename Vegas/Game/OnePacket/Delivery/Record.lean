module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.Response
public import Vegas.Game.OnePacket.Delivery.Shown
public import Vegas.Game.OnePacket.History.FreshSlots
public import Vegas.Ledger.View.PublicCompletion

@[expose] public section

/-! # The delivery record of a one-packet run

A run of the one-packet game delivers the choices of a program through a network, a
builder and a contract. The *run record* (`Vegas.RunRecord`) is everything
about a run except the hidden values: what the builder sees and remembers, the
packets that leaked to each player, and what each player saw and sent at its turns.
The *delivery record* (`Vegas.DeliveryRecord`) adds one hidden value: the one that the open
event opens. Its owner knows it, and may choose when to send by it.

The rest of the file reads the record: whether the choice for the open event has been
sent (`Vegas.RunRecord.Sent`), whose turn it is (`Vegas.DeliveryRecord.turn`),
whose packet is late (`Vegas.DeliveryRecord.late`), and what the player at its turn
knows (`Vegas.DeliveryRecord.key`). It also gives the effect of a response
(`Vegas.RunRecord.respond`) and of a builder round (`Vegas.RunRecord.round`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]

/-- The packet submitted for an event that is ready, if there is one. It is looked up
among all submitted packets, and not among the pending ones: a late packet may be
rejected and leave the pool while its event is still open. -/
def openPacket {graph : EventGraph Player L}
    (inputs : List (Message Player (EnvelopeContent graph))) (view : PublicView graph) :
    Option (Message Player (EnvelopeContent graph)) :=
  inputs.find? fun message => decide (∃ event,
    message.payload.packet.event? graph = some event ∧ view.EventReady event)

theorem openPacket_names {graph : EventGraph Player L}
    {inputs : List (Message Player (EnvelopeContent graph))} {view : PublicView graph}
    {message : Message Player (EnvelopeContent graph)}
    (first : openPacket inputs view = some message) :
    message ∈ inputs ∧ ∃ event, message.payload.packet.event? graph = some event ∧
      view.EventReady event :=
  ⟨List.mem_of_find?_eq_some first, of_decide_eq_true (List.find?_some
    (p := fun message : Message Player (EnvelopeContent graph) => decide (∃ event,
      message.payload.packet.event? graph = some event ∧ view.EventReady event)) first)⟩

theorem openPacket_eq_none {graph : EventGraph Player L}
    {inputs : List (Message Player (EnvelopeContent graph))} {view : PublicView graph} :
    openPacket inputs view = none ↔ ∀ message ∈ inputs, ∀ event,
      message.payload.packet.event? graph = some event → ¬ view.EventReady event := by
  unfold openPacket
  rw [List.find?_eq_none]
  simp

/-- The first packet for a ready event is the one that is looked up. -/
theorem openPacket_append {graph : EventGraph Player L}
    {inputs : List (Message Player (EnvelopeContent graph))} {view : PublicView graph}
    (unsent : openPacket inputs view = none) {message : Message Player (EnvelopeContent graph)}
    {event : graph.EventId} (named : message.payload.packet.event? graph = some event)
    (ready : view.EventReady event) :
    openPacket (inputs ++ [message]) view = some message := by
  unfold openPacket at unsent ⊢
  rw [List.find?_append, unsent, Option.none_or, List.find?_singleton]
  exact ite_eq_left (decide_eq_true ⟨event, named, ready⟩)

theorem openPacket_congr {graph : EventGraph Player L}
    {inputs : List (Message Player (EnvelopeContent graph))} {first second : PublicView graph}
    (same : first.observation.completionOrder = second.observation.completionOrder) :
    openPacket inputs first = openPacket inputs second := by
  refine congrArg (fun test => inputs.find? test) (funext fun message => ?_)
  refine decide_eq_decide.mpr (exists_congr fun event => and_congr_right fun _ => ?_)
  simp only [PublicView.EventReady, same]

variable [DecidableEq Player]

variable (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))

/-- What a player saw at a turn, without hidden values, and the packet it sent. -/
abbrev TurnRecord :=
  OperationalView setup deadlines leaks × Option (Message Player (EnvelopeContent
    setup.programOrderGraph))

/-- **Everything about a run except the hidden values.** -/
@[ext] structure RunRecord where
  /-- Builder rounds left. -/
  remaining : Nat
  /-- The player being activated, if any. -/
  actor : Option Player
  /-- The builder's earlier views and commands. -/
  rounds : List (application setup deadlines leaks).EnvironmentEntry
  /-- What the builder sees now: the public network, the contract, the receipts. -/
  outside : (application setup deadlines leaks).EnvironmentView
  /-- The pending packets leaked to each player. -/
  leaked : Player → List (Message Player (EnvelopeContent setup.programOrderGraph))
  /-- The earlier turns of each player. -/
  turns : Player → List (TurnRecord setup deadlines leaks)

/-- The run record of a state of the one-packet game. -/
def runRecord (control : (application setup deadlines leaks).Control) :
    RunRecord setup deadlines leaks where
  remaining := control.remaining
  actor := control.actor
  rounds := control.execution.environmentRecall
  outside := control.execution.observeEnvironment (application setup deadlines leaks)
  leaked := control.execution.network.leaked
  turns who := (control.execution.logs who).map fun entry =>
    (operationalView setup deadlines leaks entry.beforeView, entry.emitted)

variable {setup deadlines leaks}

namespace RunRecord

variable (r : RunRecord setup deadlines leaks)

/-- The public view of the contract. -/
def contract : PublicView setup.programOrderGraph := r.outside.application

/-- The message network. -/
def network : MessageNetwork Player (EnvelopeContent setup.programOrderGraph) :=
  ⟨r.outside.network.pending, r.outside.network.ledger, r.leaked, r.outside.network.inputs,
    r.outside.network.nextSerial⟩

/-- What a player sees now, without hidden values. -/
def seen (who : Player) : OperationalView setup deadlines leaks :=
  (r.contract, r.network.observe who, r.outside.receipts)

/-- The choice for the open event has been sent. -/
def Sent : Prop := (openPacket r.outside.network.inputs r.contract).isSome

/-- The player who kept silent at the first turn to act at the open event. -/
def late : Option Player :=
  r.contract.openEvent?.bind fun event => (setup.programOrderGraph.actor? event).filter fun who =>
    ((r.turns who).find? fun turn => turn.1.1.ownTurn? who = some event).any (·.2.isNone)

/-- The effect of a response that submits the given packet, or none. -/
def respond (who : Player) (packet : Option (EnvelopeContent setup.programOrderGraph)) :
    RunRecord setup deadlines leaks :=
  { r with
    actor := none
    outside := { r.outside with
      network := (packet.elim r.network fun packet =>
        (r.network.submit who packet).2).publicView }
    turns := fun observer => if observer = who then
        r.turns who ++ [(r.seen who, packet.map fun packet => (r.network.submit who packet).1)]
      else r.turns observer }

/-- The effect of a builder round that leaves the given public view and leaked
packets. -/
def round (command : (application setup deadlines leaks).Command)
    (outside : (application setup deadlines leaks).EnvironmentView)
    (leaked : Player → List (Message Player (EnvelopeContent setup.programOrderGraph))) :
    RunRecord setup deadlines leaks where
  remaining := r.remaining - 1
  actor := command.actor? (application setup deadlines leaks)
  rounds := r.rounds ++ [⟨r.outside, command⟩]
  outside := outside
  leaked := leaked
  turns := r.turns

end RunRecord

@[simp] theorem runRecord_network (control : (application setup deadlines leaks).Control) :
    (runRecord setup deadlines leaks control).network = control.execution.network := rfl

/-- The packet that a response emits. -/
def emitted (execution : (application setup deadlines leaks).Execution) (who : Player)
    (action : (application setup deadlines leaks).Action) :
    Option (EnvelopeContent setup.programOrderGraph) :=
  action.transmission.map fun submission =>
    (application setup deadlines leaks).packet
      ((application setup deadlines leaks).submit execution.application who submission) who
      (execution.network.known who) submission

/-- **A response on the run record.** Only the emitted packet matters. -/
theorem runRecord_respond (control : (application setup deadlines leaks).Control)
    (who : Player) (action : (application setup deadlines leaks).Action) :
    runRecord setup deadlines leaks { control with
      actor := none
      execution := control.execution.respond (application setup deadlines leaks) who action } =
      (runRecord setup deadlines leaks control).respond who
        (emitted control.execution who action) := by
  have turns : ∀ (packet : Option (Message Player (EnvelopeContent setup.programOrderGraph))),
      (control.execution.respond (application setup deadlines leaks) who action).logs who =
        control.execution.logs who ++
          [⟨control.execution.observe (application setup deadlines leaks) who, action, packet⟩] →
      ∀ observer, ((control.execution.respond (application setup deadlines leaks) who
          action).logs observer).map (fun entry =>
            (operationalView setup deadlines leaks entry.beforeView, entry.emitted)) =
        if observer = who then (runRecord setup deadlines leaks control).turns who ++
            [((runRecord setup deadlines leaks control).seen who, packet)]
          else (runRecord setup deadlines leaks control).turns observer := by
    intro packet logs observer
    split
    · rename_i same
      subst same
      rw [logs, List.map_append]
      rfl
    · rename_i different
      rw [(application setup deadlines leaks).respond_recall_other control.execution who observer
        different]
      rfl
  rcases action with ⟨_ | submission⟩
  · refine RunRecord.ext rfl rfl rfl rfl rfl (funext (turns none ?_))
    simp [ReactiveApplication.Execution.respond]
  · refine RunRecord.ext rfl rfl rfl ?_ rfl (funext (turns (some _) ?_))
    · change ReactiveApplication.EnvironmentView.mk _ _ _ = _
      congr 1
      exact (reactive_respond_application deadlines leaks control.execution who
        ⟨some submission⟩).2
    · simp only [ReactiveApplication.Execution.respond, ↓reduceIte]
      rfl

/-- **A builder round on the run record.** -/
theorem runRecord_round {remaining : Nat} {actor : Option Player}
    {execution next : (application setup deadlines leaks).Execution}
    {command : (application setup deadlines leaks).Command}
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      command).support) :
    runRecord setup deadlines leaks
        ⟨remaining, command.actor? (application setup deadlines leaks), next⟩ =
      (runRecord setup deadlines leaks ⟨remaining + 1, actor, execution⟩).round command
        (next.observeEnvironment (application setup deadlines leaks)) next.network.leaked := by
  refine RunRecord.ext rfl rfl ?_ rfl rfl (funext fun who => ?_)
  · obtain ⟨next, _, rfl⟩ := PMF.support_map .. ▸ reached
    rfl
  · change (next.logs who).map _ = (execution.logs who).map _
    rw [(application setup deadlines leaks).environmentStep_recall execution next command reached]

variable (setup deadlines leaks) in
/-- What a player at its turn knows about the delivery: what it sees, its earlier
turns, and the value that it opens now, if it opens one. -/
structure TurnKey where
  owner : Player
  seen : OperationalView setup deadlines leaks
  turns : List (TurnRecord setup deadlines leaks)
  toOpen : Option (Raw L)

namespace TurnKey

variable (key : TurnKey setup deadlines leaks)

/-- The event at which the player acts. -/
def event? : Option setup.programOrderGraph.EventId := key.seen.1.ownTurn? key.owner

/-- The packets the player has sent. -/
def outputs : List (Message Player (EnvelopeContent setup.programOrderGraph)) :=
  key.turns.filterMap Prod.snd

/-- The commitment for an event with a prepared candidate. -/
def commitment (event : setup.programOrderGraph.EventId) (slot : Nat) :
    EnvelopeContent setup.programOrderGraph :=
  ⟨.commitment event (key.owner, .prepared slot), none,
    key.seen.1.credentialFor (.commitment event (key.owner, .prepared slot))⟩

/-- The candidate that an honest player uses. -/
def canonicalSlot : Nat :=
  (publicFreshSlot key.outputs key.owner (key.seen.1.bindingCount key.owner)).getD 0

open Classical in
/-- The candidate meant by a number: the numbered one if it is free, and otherwise the
one that an honest player uses. -/
def slot (number : Nat) : Nat :=
  if SlotCommitted key.outputs key.owner number then key.canonicalSlot else number

/-- The opening of an accepted handle with a value. -/
def opening (event : setup.programOrderGraph.EventId) (handle : Handle setup.programOrderGraph)
    (raw : Raw L) : EnvelopeContent setup.programOrderGraph :=
  ⟨.opening event handle raw, some ⟨handle, raw⟩, key.seen.1.credentialFor
    (.opening event handle raw)⟩

/-- **The packet that carries a choice of the program.** At a binding it is a
commitment, and the number selects the candidate. At a reveal it opens the value that
was bound. In both cases it does not depend on the choice. -/
def packet (number : Nat) : Option (EnvelopeContent setup.programOrderGraph) :=
  key.event?.bind fun event =>
    match nodeView setup.programOrderGraph event with
    | .bind .. => some (key.commitment event (key.slot number))
    | .resolve _ _ binding .. => (key.seen.1.accepted binding.field).bind fun handle =>
        key.toOpen.map (key.opening event handle)
    | .sample .. => none

/-- The player has had this turn before. -/
def Again : Prop := ∃ turn ∈ key.turns, turn.1.1.ownTurn? key.owner = key.event?

/-- What the player knew at each of its chances to act at an event, newest first. The turns are
given newest first too. -/
def chances (owner : Player) (toOpen : Option (Raw L))
    (event : Option setup.programOrderGraph.EventId) :
    List (TurnRecord setup deadlines leaks) → List (Option (TurnKey setup deadlines leaks))
  | [] => []
  | turn :: earlier => if turn.1.1.ownTurn? owner = event then
      some ⟨owner, turn.1, earlier.reverse, toOpen⟩ :: chances owner toOpen event earlier
    else chances owner toOpen event earlier

/-- The earlier chances of the player to act at the event. -/
def before : List (Option (TurnKey setup deadlines leaks)) :=
  chances key.owner key.toOpen key.event? key.turns.reverse

end TurnKey

variable (setup deadlines leaks) in
/-- **The delivery record**: the run record, and the value that the open event opens, if it
opens one. There is no run record before the initial draw. -/
@[ext] structure DeliveryRecord where
  run : Option (RunRecord setup deadlines leaks)
  toOpen : Option (Raw L)

namespace DeliveryRecord

/-- The choice for the open event has been sent. -/
def Sent (d : DeliveryRecord setup deadlines leaks) : Prop := ∃ r ∈ d.run, r.Sent

/-- What the program shows at the point that the contract has reached. -/
def shown (d : DeliveryRecord setup deadlines leaks) : Option (Shown setup) :=
  d.run.map fun r => ⟨r.contract.observation, d.toOpen⟩

open Classical in
/-- The player whose turn it is to act for the program. -/
def turn (d : DeliveryRecord setup deadlines leaks) : Option Player :=
  d.run.bind fun r => if r.Sent then none else
    r.actor.filter fun who => (r.contract.ownTurn? who).isSome

/-- The player whose delivery is late. -/
def late (d : DeliveryRecord setup deadlines leaks) : Option Player :=
  d.run.bind RunRecord.late

open Classical in
/-- The chances at which the player who is late has kept silent, as long as it has sent
nothing. -/
def waited (d : DeliveryRecord setup deadlines leaks) :
    List (Option (TurnKey setup deadlines leaks)) :=
  d.run.elim [] fun r => if r.Sent then [] else r.late.elim [] fun who =>
    TurnKey.chances who d.toOpen r.contract.openEvent? (r.turns who).reverse

end DeliveryRecord

variable (setup deadlines leaks) in
/-- The delivery record of a state of the one-packet game. -/
def deliveryRecord (state : (application setup deadlines leaks).ProtocolState) :
    DeliveryRecord setup deadlines leaks where
  run := state.map (runRecord setup deadlines leaks)
  toOpen := (ledgerDecodedState setup deadlines leaks state).bind (toOpen setup)

end Vegas
