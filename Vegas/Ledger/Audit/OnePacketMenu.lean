module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Audit.Count
public import Vegas.Ledger.Menu.Canonical
public import Vegas.Ledger.Response.PacketConformance
public import Interaction.Recall.SubmissionSerial

@[expose] public section

/-! # The one-packet menu

At every local input the menu keeps silence and every bounded effective
response that transmits a packet the count verdict permits against the
player's own earlier packets. That packet is the signed envelope computed from
own recall and the current view, so the test reads only local data. It keeps
unopenable and wrongly typed bindings, every timing choice and every handle
slot: the verdict restricts the signed packet, not the private material behind
it.

Own recall and the view reconstruct the actual next envelope, and the
player's earlier packets in the actual traffic are exactly those in own
recall. So a response of this menu emits a permitted packet, and earlier
packets keep their verdicts because the new packet has the highest serial of
its sender. At every history of the one-packet game, under any builder, the
count audit therefore charges nobody.
-/

noncomputable section

namespace Vegas.Ledger

section

/-! ## The envelope a player's submission would carry

A player can compute, before sending, the signed envelope of a submission from its own recall and
current view. Response menus use it to test a submission against the public check at sending time.
-/

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
  (bound : graph.EventId → Nat)

/-- The signed envelope a submission would carry, computed from the owner's
recall and current view: the next own serial, the packet, the requested certificate
as the owner can resolve it, and the credential the public view issues for the
packet. -/
def localEnvelope (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (material : (reactiveApplication deadlines leaks).Submission) :
    Message Player (EnvelopeContent graph) :=
  ⟨(who, (reactiveApplication deadlines leaks).submissionCount past),
    ⟨material.prepared.packet,
      material.certificate.resolve who (material.prepared.candidateAfter who
        view.application.candidates) (ReactiveApplication.ResponseMenu.knownPackets past view),
      view.application.publicView.credentialFor material.prepared.packet⟩⟩

end

section

open Interaction GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

/-- Own recall and the current view reconstruct the envelope an actual
submission emits, at every execution whose own recall matches its network. -/
theorem localEnvelope_eq_of_recall (execution : (reactiveApplication deadlines leaks).Execution)
    (input : execution.InputRecall (reactiveApplication deadlines leaks))
    (serial : execution.SerialRecall (reactiveApplication deadlines leaks)) (who : Player)
    (material : (reactiveApplication deadlines leaks).Submission) :
    localEnvelope deadlines leaks who (execution.logs who)
        (execution.observe (reactiveApplication deadlines leaks) who) material =
      ⟨(who, execution.network.nextSerial who), (reactiveApplication deadlines leaks).packet
        ((reactiveApplication deadlines leaks).submit execution.application who material) who
          (execution.network.known who) material⟩ := by
  let app := reactiveApplication deadlines leaks
  have known : ReactiveApplication.ResponseMenu.knownPackets (execution.logs who)
      (execution.observe app who) = execution.network.known who :=
    (app.known_from_recall execution who input).symm
  unfold localEnvelope
  change Message.mk (who, app.submissionCount (execution.logs who)) _ = _
  rw [← serial who, known]
  apply congrArg (Message.mk (who, execution.network.nextSerial who))
  change EnvelopeContent.mk _ _ _ = material.emit
    (app.submit execution.application who material) who (execution.network.known who)
  rw [Submission.emit_eq_resolve, reactiveApplication_submit_publicView deadlines leaks]
  have candidates : (fun slot => (app.submit execution.application who
      material).candidates.lookup (who, slot)) =
      material.prepared.candidateAfter who (execution.observe app who).application.candidates := by
    funext slot
    exact material.prepared.candidateAfter_eq who execution.application slot
  rw [candidates]
  rfl

/-- A response transmitting a packet the count verdict permits against the
player's own earlier packets, as reconstructed from own recall and view. -/
def OnePacketResponse (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (response : (reactiveApplication deadlines leaks).Action) : Prop :=
  ∃ material, response.transmission = some material ∧
    countPermits ((reactiveApplication deadlines leaks).outputs past)
      (localEnvelope deadlines leaks who past view material) = true

/-- The local recall facts under which a submission's verdict is the local one. -/
def CountRecall (execution : (reactiveApplication deadlines leaks).Execution) : Prop :=
  execution.InputRecall (reactiveApplication deadlines leaks) ∧
    execution.SerialRecall (reactiveApplication deadlines leaks) ∧
    execution.InputSerialsInOrder (reactiveApplication deadlines leaks)

theorem countRecall_history {initial : PMF (reactiveApplication deadlines leaks).State}
    {horizon : Nat} {builder : (reactiveApplication deadlines leaks).Builder}
    {control : (reactiveApplication deadlines leaks).Control}
    (trace : ((reactiveApplication deadlines leaks).protocol initial horizon builder).Trace
      (some control)) :
    CountRecall deadlines leaks control.execution :=
  ⟨(reactiveApplication deadlines leaks).history_inputRecall initial horizon builder trace,
    (reactiveApplication deadlines leaks).serialRecall_history builder initial horizon trace,
    (reactiveApplication deadlines leaks).inputSerialsInOrder_history builder initial horizon
      trace⟩

/-- **A submission is judged locally.** The submitted envelope is the local
envelope; it is judged on the new inputs exactly as against the submitter's own
recalled outputs, and every earlier input keeps its verdict. -/
theorem countPermits_respond (execution : (reactiveApplication deadlines leaks).Execution)
    (recalled : CountRecall deadlines leaks execution) (who : Player)
    (material : (reactiveApplication deadlines leaks).Submission) :
    let next := execution.respond (reactiveApplication deadlines leaks) who ⟨some material⟩
    let message : Message Player (reactiveApplication deadlines leaks).Payload :=
      localEnvelope deadlines leaks who (execution.logs who)
        (execution.observe (reactiveApplication deadlines leaks) who) material
    next.network.inputs = execution.network.inputs ++ [message] ∧
      countPermits next.network.inputs message =
        countPermits ((reactiveApplication deadlines leaks).outputs (execution.logs who))
          message ∧
      ∀ other ∈ execution.network.inputs,
        countPermits next.network.inputs other = countPermits execution.network.inputs other := by
  intro next message
  let app := reactiveApplication deadlines leaks
  obtain ⟨input, serial, order⟩ := recalled
  have envelope := localEnvelope_eq_of_recall deadlines leaks execution input serial who material
  have inputs : next.network.inputs = execution.network.inputs ++ [message] := by
    change (execution.respond app who ⟨some material⟩).network.inputs =
      List.append execution.network.inputs [localEnvelope deadlines leaks who
        (execution.logs who) (execution.observe app who) material]
    rw [envelope]
    rfl
  have senderEq : message.sender = who := rfl
  have serialEq : message.id.2 = execution.network.nextSerial who := (serial who).symm
  refine ⟨inputs, ?_, ?_⟩
  · rw [inputs, countPermits_append_self]
    apply countPermits_congr
    exact input.earlier_inputs_iff_outputs message
  · intro other present
    rw [inputs]
    apply countPermits_append_later
    intro newer member owner
    rw [List.mem_singleton.mp member] at owner ⊢
    rw [serialEq, ← senderEq, owner]
    exact (order.serial_lt present).le

theorem countRecall_respond (execution : (reactiveApplication deadlines leaks).Execution)
    (recalled : CountRecall deadlines leaks execution) (who : Player)
    (action : (reactiveApplication deadlines leaks).Action) :
    CountRecall deadlines leaks (execution.respond (reactiveApplication deadlines leaks) who
      action) :=
  ⟨(reactiveApplication deadlines leaks).respond_inputRecall execution who action recalled.1,
    (reactiveApplication deadlines leaks).respond_serialRecall execution who action recalled.2.1,
    ((reactiveApplication deadlines leaks).inputSerialsInOrderInvariant
      (fun _ _ => PMF.pure .wait)).respond execution who action recalled.2.2⟩

/-- Every input is permitted by the count verdict on the current inputs. -/
def CountClean (execution : (reactiveApplication deadlines leaks).Execution) : Prop :=
  CountRecall deadlines leaks execution ∧
    ∀ message ∈ execution.network.inputs, countPermits execution.network.inputs message = true

/-- Clean traffic stays clean under silence and under one-packet responses. -/
theorem countClean_respond (execution : (reactiveApplication deadlines leaks).Execution)
    (clean : CountClean deadlines leaks execution) (who : Player)
    (action : (reactiveApplication deadlines leaks).Action)
    (allowed : action.transmission = none ∨
      OnePacketResponse deadlines leaks who (execution.logs who)
        (execution.observe (reactiveApplication deadlines leaks) who) action) :
    CountClean deadlines leaks
      (execution.respond (reactiveApplication deadlines leaks) who action) := by
  refine ⟨countRecall_respond deadlines leaks execution clean.1 who action, ?_⟩
  rcases action with ⟨transmission⟩
  rcases allowed with silent | ⟨material, sent, permitted⟩
  · change transmission = none at silent
    subst silent
    exact clean.2
  · change transmission = some material at sent
    subst sent
    obtain ⟨inputs, fresh, kept⟩ := countPermits_respond deadlines leaks execution clean.1 who
      material
    intro message member
    rw [inputs] at member
    rcases List.mem_append.mp member with old | new
    · rw [kept message old]
      exact clean.2 message old
    · rw [List.mem_singleton.mp new, fresh]
      exact permitted

theorem countClean_environment (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (clean : CountClean deadlines leaks execution)
    (moved : next ∈ (execution.environmentStep (reactiveApplication deadlines leaks)
      command).support) :
    CountClean deadlines leaks next := by
  let app := reactiveApplication deadlines leaks
  refine ⟨⟨app.environment_inputRecall execution next command clean.1.1 moved,
    app.environment_serialRecall execution next command clean.1.2.1 moved, fun observer => by
      rw [app.environmentStep_inputs execution next command moved,
        app.environmentStep_nextSerial execution next command moved]
      exact clean.1.2.2 observer⟩, ?_⟩
  rw [app.environmentStep_inputs execution next command moved]
  exact clean.2

theorem countClean_initial (state : (reactiveApplication deadlines leaks).State) :
    CountClean deadlines leaks
      (ReactiveApplication.Execution.initial (reactiveApplication deadlines leaks) state) :=
  ⟨⟨(reactiveApplication deadlines leaks).initial_inputRecall state,
    (reactiveApplication deadlines leaks).initial_serialRecall state, fun _ => rfl⟩,
    fun _ member => (List.not_mem_nil member).elim⟩

namespace MessageBounds

variable [Fintype Player] (bounds : MessageBounds graph)

open Classical in
/-- **The one-packet menu.** Silence and every bounded effective response
transmitting a permitted packet. -/
def onePacketActions (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView) :
    Finset (reactiveApplication deadlines leaks).Action :=
  ((bounds.menu deadlines leaks).actions who past view).filter fun response =>
    response.transmission = none ∨ OnePacketResponse deadlines leaks who past view response

theorem mem_onePacketActions (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (response : (reactiveApplication deadlines leaks).Action) :
    response ∈ bounds.onePacketActions deadlines leaks who past view ↔
      response ∈ (bounds.menu deadlines leaks).actions who past view ∧
        (response.transmission = none ∨
          OnePacketResponse deadlines leaks who past view response) := by
  classical
  simp only [onePacketActions, Finset.mem_filter]

theorem silence_onePacket (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView) :
    (⟨none⟩ : (reactiveApplication deadlines leaks).Action) ∈
      bounds.onePacketActions deadlines leaks who past view :=
  (bounds.mem_onePacketActions deadlines leaks who past view _).mpr
    ⟨bounds.canonicalActions_effective deadlines leaks who past view
      (bounds.silence_canonical deadlines leaks who past view), Or.inl rfl⟩

def onePacketMenu : (reactiveApplication deadlines leaks).ResponseMenu where
  actions := bounds.onePacketActions deadlines leaks
  nonempty who past view := ⟨_, bounds.silence_onePacket deadlines leaks who past view⟩

theorem onePacketMenu_in_effective :
    (bounds.onePacketMenu deadlines leaks).IncludedIn (bounds.menu deadlines leaks) :=
  fun who past view _response member =>
    ((bounds.mem_onePacketActions deadlines leaks who past view _).mp member).1

theorem onePacketMenu_in_raw :
    (bounds.onePacketMenu deadlines leaks).IncludedIn (bounds.rawMenu deadlines leaks) :=
  fun who past view _response member => bounds.menu_in_raw deadlines leaks who past view
    (bounds.onePacketMenu_in_effective deadlines leaks who past view member)

/-- **An excluded response transmits a forbidden packet.** A bounded effective
response outside the one-packet menu transmits, and the count verdict forbids
its local envelope against the player's own earlier packets. -/
theorem onePacket_extra (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (response : (reactiveApplication deadlines leaks).Action)
    (available : response ∈ (bounds.menu deadlines leaks).actions who past view)
    (absent : response ∉ bounds.onePacketActions deadlines leaks who past view) :
    ∃ material, response.transmission = some material ∧
      countPermits ((reactiveApplication deadlines leaks).outputs past)
        (localEnvelope deadlines leaks who past view material) = false := by
  rw [mem_onePacketActions] at absent
  cases sent : response.transmission with
  | none => exact (absent ⟨available, Or.inl sent⟩).elim
  | some material =>
      refine ⟨material, rfl, ?_⟩
      cases verdict : countPermits ((reactiveApplication deadlines leaks).outputs past)
          (localEnvelope deadlines leaks who past view material) with
      | false => rfl
      | true => exact (absent ⟨available, Or.inr ⟨material, sent, verdict⟩⟩).elim

/-- Responses of the one-packet menu keep the traffic clean, under every
builder. -/
theorem onePacketMenu_countClean (builder : (reactiveApplication deadlines leaks).Builder) :
    (bounds.onePacketMenu deadlines leaks).RunInvariant builder
      (CountClean deadlines leaks) where
  respond execution who action clean member :=
    countClean_respond deadlines leaks execution clean who action
      ((bounds.mem_onePacketActions deadlines leaks who _ _ action).mp member).2
  environment execution next command clean _ moved :=
    countClean_environment deadlines leaks execution next command clean moved

/-- **Soundness.** At every history of the one-packet game, under any builder
and any initial law, the count audit charges nobody. -/
theorem onePacketMenu_countCharge_zero (initial : PMF (reactiveApplication deadlines leaks).State)
    (horizon : Nat) (builder : (reactiveApplication deadlines leaks).Builder)
    (collector : EvidenceCollector (CountEvidence graph))
    (history : ((bounds.onePacketMenu deadlines leaks).protocol initial horizon builder).History)
    (who : Player) :
    TerminalAudit.charge (reactiveApplication deadlines leaks).stateTraffic
      (countAudit deadlines leaks collector.sample) history.state who = 0 := by
  let app := reactiveApplication deadlines leaks
  have clean := (bounds.onePacketMenu_countClean deadlines leaks builder).history initial horizon
    (fun state _ => countClean_initial deadlines leaks state) history.trace
  have inputs := app.stateTraffic_inputs initial horizon builder
    ((bounds.onePacketMenu deadlines leaks).toRawTrace initial horizon builder history.trace)
  change (app.stateTraffic history.state).map ReactiveApplication.TrafficRecord.envelope =
    history.state.elim [] (fun control => control.execution.network.inputs) at inputs
  unfold TerminalAudit.charge
  apply countAudit_charge_zero deadlines leaks collector
  intro record present
  cases current : history.state with
  | none =>
      rw [current] at present
      exact (List.not_mem_nil present).elim
  | some control =>
      rw [current] at present inputs clean
      change _ = control.execution.network.inputs at inputs
      rw [inputs]
      have member : record.envelope ∈ control.execution.network.inputs := by
        rw [← inputs]
        exact List.mem_map_of_mem present
      exact clean.2 record.envelope member

/-- A retained canonical response lies in the one-packet menu when every packet
it transmits is permitted against the owner's earlier packets. -/
theorem canonical_mem_onePacket (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (response : (reactiveApplication deadlines leaks).Action)
    (retained : response ∈ bounds.canonicalActions deadlines leaks who past view)
    (permitted : ∀ material, response.transmission = some material →
      countPermits ((reactiveApplication deadlines leaks).outputs past)
        (localEnvelope deadlines leaks who past view material) = true) :
    response ∈ bounds.onePacketActions deadlines leaks who past view := by
  refine (bounds.mem_onePacketActions deadlines leaks who past view response).mpr
    ⟨bounds.canonicalActions_effective deadlines leaks who past view retained, ?_⟩
  cases sent : response.transmission with
  | none => exact Or.inl rfl
  | some material => exact Or.inr ⟨material, sent, permitted material sent⟩

end MessageBounds

end

end Vegas.Ledger
