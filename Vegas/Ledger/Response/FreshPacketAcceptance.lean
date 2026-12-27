module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.PacketConformance
public import Vegas.Ledger.Execution.EventStability

@[expose] public section

/-! # Ledger-acceptable fresh packets

The ledger predicate admits opaque binding handles and authentic typed openings.
An opening need not pass its public guards: the handler computes the publication
result and records a disqualification if it fails. The canonical conformance predicate
additionally fixes binding serials.
While a ready event is unfinished, retained public receipts and an authentic
certificate supply the handler's association and private binding conditions.
Initialized-history quiescence supplies activity of its owner; the deadline is
checked at inclusion. No client predicts a successful guarded result.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)

/-- Ledger acceptance permits authentic openings independently of their guarded result.
A binding's candidate need not be the author's canonical serial. -/
def freshPacketAcceptable (view : PublicView graph)
    (message : Message Player (EnvelopeContent graph)) : Prop :=
  match message.payload.packet with
  | .commitment event _ => view.BindingIncludable deadlines ⟨message.id, message.payload.packet⟩ ∧
      message.payload.credential = some ⟨event⟩
  | .opening event candidate raw =>
      view.EventReady event ∧
      (match view.readySince event with
        | none => False
        | some entered => view.clock - entered < deadlines.duration event) ∧
      certifiedOpening message.payload = true ∧
      (match nodeView graph event with
        | .resolve owner payload binding _ _ _ =>
            message.sender = owner ∧ candidate.1 = owner ∧
              view.accepted binding.field = some candidate ∧ raw.ty = payload ∧
              message.payload.credential = some ⟨event⟩
        | .bind .. | .sample .. => False)
  | .malformed _ => False

/-- The ledger opening format does not require successful public guards. -/
theorem freshPacketAcceptable_opening_iff (view : PublicView graph) (id : MessageId Player)
    (event : graph.EventId) (owner : Player) (payload : L.Ty)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks)
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (candidate : Handle graph) (raw : Raw L) (evidence : Option (OpeningCertificate graph))
    (credential : Option (ReadinessCredential graph)) :
    (freshPacketAcceptable deadlines) view
      ⟨id, ⟨.opening event candidate raw, evidence, credential⟩⟩ ↔
      view.EventReady event ∧
      (match view.readySince event with
        | none => False
        | some entered => view.clock - entered < deadlines.duration event) ∧
      certifiedOpening (⟨.opening event candidate raw, evidence, credential⟩ :
        EnvelopeContent graph) = true ∧
      id.1 = owner ∧ candidate.1 = owner ∧ view.accepted binding.field = some candidate ∧
        raw.ty = payload ∧ credential = some ⟨event⟩ := by
  simp only [freshPacketAcceptable, node, Message.sender]

/-- A conforming packet is acceptable. -/
theorem freshEnvelope.acceptable {view : PublicView graph}
    {message : Message Player (EnvelopeContent graph)}
    (conforming : (freshEnvelope deadlines) view message) :
    (freshPacketAcceptable deadlines) view message := by
  rcases message with ⟨id, ⟨packet, evidence, credential⟩⟩
  cases packet with
  | commitment event candidate => exact ⟨conforming.1, conforming.2.2.2⟩
  | opening event candidate raw =>
      exact conforming
  | malformed raw => exact conforming

/-- An acceptable fresh packet carries the readiness credential of its event. -/
theorem freshPacketAcceptable.credentialValid {view : PublicView graph}
    {message : Message Player (EnvelopeContent graph)}
    (conforming : (freshPacketAcceptable deadlines) view message) :
    message.payload.credentialValid = true := by
  rcases message with ⟨id, ⟨packet, evidence, credential⟩⟩
  cases packet with
  | commitment event candidate =>
      obtain ⟨_, credentialed⟩ := conforming
      change credential = some ⟨event⟩ at credentialed
      subst credentialed
      exact EnvelopeContent.credentialValid_commitment _ _ _
  | opening event candidate raw =>
      cases node : nodeView graph event with
      | resolve owner payload binding checks outputEq codeEq =>
          obtain ⟨_, _, _, _, _, _, _, credentialed⟩ :=
            ((freshPacketAcceptable_opening_iff deadlines) view id event owner payload binding
              checks
              outputEq codeEq node candidate raw evidence credential).mp conforming
          subst credentialed
          exact EnvelopeContent.credentialValid_opening _ _ _ _
      | bind _ _ _ _ =>
          simp only [freshPacketAcceptable, node] at conforming
          exact conforming.2.2.2.elim
      | sample _ _ _ _ =>
          simp only [freshPacketAcceptable, node] at conforming
          exact conforming.2.2.2.elim
  | malformed raw => exact conforming.elim

/-- **A commitment stays includable.** On a graph whose simultaneously ready
events have different actors, a commitment includable on a recorded view of its
ready event is accepted at a later state where the event is unfinished and
within its deadline, when the events completed since were ready together with
it and accepted handles changed only at their vacant output fields. -/
theorem bindingIncludable_accepted_of_extends
    (state : State graph) (view : PublicView graph) (id : MessageId Player)
    (event : graph.EventId) (ownerSolitary : graph.OwnerSolitary event)
    (candidate : Handle graph)
    (includable : view.BindingIncludable deadlines ⟨id, .commitment event candidate⟩)
    {extra : List graph.EventId}
    (order : state.publicView.observation.completionOrder =
      view.observation.completionOrder ++ extra)
    (together : ∀ other ∈ extra, graph.ReadyTogether other event)
    (acceptedChanged : ∀ field, state.accepted field ≠ view.accepted field →
      view.accepted field = none ∧ ∃ other ∈ extra, field = .inr other)
    (unfinished : event ∉ state.config.cut.completed)
    (meets : state.WithinDeadline deadlines event)
    (quiescent : ∀ event, ¬ state.AutomaticReady event)
    (invariant : state.BindingInvariant) :
    ∃ next, handle deadlines state ⟨id, .commitment event candidate⟩ = some next := by
  obtain ⟨_active, ready, _, owned⟩ := includable
  have readyNow := ready_of_eventReady_extends order ready unfinished
  have completedExtra : ∀ other ∈ extra, other ∈ state.config.cut.completed := by
    intro other inside
    apply (state.config.history_exact other).mp
    change other ∈ state.publicView.observation.completionOrder
    rw [order]
    exact List.mem_append_right _ inside
  cases node : nodeView graph event with
  | resolve _ _ _ _ _ _ => rw [node] at owned; exact owned.elim
  | sample _ _ _ _ => rw [node] at owned; exact owned.elim
  | bind owner payload outputEq codeEq =>
      rw [node] at owned
      obtain ⟨sender, handleOwner, vacant, unused⟩ := owned
      have eventActor := graph.actor?_of_outputLayout_binding outputEq
      have vacantNow : state.accepted (.inr event) = none := by
        by_contra occupied
        have changed : state.accepted (.inr event) ≠ view.accepted (.inr event) := by
          rw [vacant]
          exact occupied
        obtain ⟨_, other, inside, same⟩ := acceptedChanged _ changed
        cases Sum.inr.inj same
        exact unfinished (completedExtra _ inside)
      have unusedNow : state.HandleUnused candidate := by
        intro field stored
        by_cases kept : state.accepted field = view.accepted field
        · exact unused field (kept ▸ stored)
        · obtain ⟨_, other, inside, rfl⟩ := acceptedChanged field kept
          obtain ⟨otherPayload, layoutEq⟩ := invariant.accepted_typed _ candidate stored
          have otherActor := graph.actor?_of_outputLayout_binding (owner := candidate.1)
            (payload := otherPayload) layoutEq
          have different : other ≠ event := fun same =>
            unfinished (same ▸ completedExtra other inside)
          obtain ⟨cut, otherReady, eventReady⟩ := together other inside
          rw [handleOwner] at otherActor
          exact different
            (ownerSolitary.ready_actor_unique cut eventReady otherReady eventActor otherActor)
      have active : id.1 ∉ state.config.disqualified := by
        change id.1 = owner at sender
        intro inactive
        apply quiescent event
        refine ⟨readyNow, ?_⟩
        rw [eventActor]
        simpa only [sender] using inactive
      exact ⟨_, (handle_commitment_eq deadlines) state id event candidate owner payload outputEq
        codeEq node readyNow meets active sender handleOwner vacantNow unusedNow⟩

/-- An authentic fresh packet is accepted while its event is unfinished and timely.
Other completions must retain its receipt association, and automatic completion
must be quiescent. The guarded result may be either success or public failure. -/
theorem freshPacketAcceptable_accepted_of_extends
    (state : State graph) (view : PublicView graph)
    (message : Message Player (EnvelopeContent graph))
    (conforming : (freshPacketAcceptable deadlines) view message)
    (event : graph.EventId) (ownerSolitary : graph.OwnerSolitary event)
    (named : message.payload.packet.event? graph = some event)
    {extra : List graph.EventId}
    (order : state.publicView.observation.completionOrder =
      view.observation.completionOrder ++ extra)
    (together : ∀ other ∈ extra, graph.ReadyTogether other event)
    (acceptedChanged : ∀ field, state.accepted field ≠ view.accepted field →
      view.accepted field = none ∧ ∃ other ∈ extra, field = .inr other)
    (unfinished : event ∉ state.config.cut.completed)
    (meets : state.WithinDeadline deadlines event)
    (certified : ∀ fact ∈ message.payload.certificate.toList, fact.Holds state)
    (quiescent : ∀ event, ¬ state.AutomaticReady event)
    (invariant : state.BindingInvariant) :
    ∃ next, handle deadlines state ⟨message.id, message.payload.packet⟩ = some next := by
  rcases message with ⟨id, ⟨packet, evidence, credential⟩⟩
  cases packet with
  | malformed raw => exact conforming.elim
  | commitment actual candidate =>
      change some actual = some event at named
      have actualEq : actual = event := Option.some.inj named
      subst actualEq
      exact bindingIncludable_accepted_of_extends deadlines state view
        id actual ownerSolitary candidate conforming.1 order together acceptedChanged unfinished
        meets quiescent invariant
  | opening actual candidate raw =>
      change some actual = some event at named
      have actualEq : actual = event := Option.some.inj named
      subst actualEq
      cases node : nodeView graph actual with
      | resolve owner payload binding checks outputEq codeEq =>
          obtain ⟨ready, _, certifiedPacket, sender, owned, associated, typed, _⟩ :=
            ((freshPacketAcceptable_opening_iff deadlines) view id actual owner payload binding
              checks
              outputEq codeEq node candidate raw evidence credential).mp conforming
          have readyNow := ready_of_eventReady_extends order ready unfinished
          obtain ⟨value, rfl⟩ : ∃ value : L.Val payload, raw = ⟨payload, value⟩ := by
            rcases raw with ⟨kind, value⟩
            change kind = payload at typed
            cases typed
            exact ⟨value, rfl⟩
          have evidenceEq : evidence = some ⟨candidate, ⟨payload, value⟩⟩ := by
            cases evidence with
            | none => simp only [certifiedOpening, Bool.false_eq_true] at certifiedPacket
            | some fact =>
                simp only [certifiedOpening, decide_eq_true_eq] at certifiedPacket
                exact congrArg some certifiedPacket
          have verified : state.candidates.lookup candidate = .openable ⟨payload, value⟩ :=
            certified ⟨candidate, ⟨payload, value⟩⟩ (by simp [evidenceEq])
          have associatedNow : state.accepted binding.field = some candidate := by
            by_contra changed
            have vacant := (acceptedChanged binding.field
              (fun same => changed (same.trans associated))).1
            rw [associated] at vacant
            cases vacant
          have stored := invariant.opening_stored binding candidate value associatedNow verified
          have defined := EventCode.resolveOutput?_isSome binding checks true state.config.store
            (fun field read => state.config.read_available readyNow (by
              rw [← EventCode.readFields_cast outputEq (graph.nodes actual), codeEq]
              exact read))
          let result :=
            (EventCode.resolveOutput? binding checks true state.config.store).get defined
          have resolved : EventCode.resolveOutput? binding checks true state.config.store =
              some result := (Option.some_get defined).symm
          have eventActor : graph.actor? actual = some owner :=
            (EventCode.actor_cast outputEq (graph.nodes actual)).symm.trans
              (congrArg EventCode.actor codeEq)
          have active : id.1 ∉ state.config.disqualified := by
            intro inactive
            apply quiescent actual
            refine ⟨readyNow, ?_⟩
            rw [eventActor]
            simpa only [sender] using inactive
          exact ⟨_, (handle_opening_eq deadlines) state id actual candidate owner payload binding
            checks outputEq codeEq node readyNow meets active sender owned associatedNow value
            verified stored result resolved⟩
      | bind _ _ _ _ =>
          have absent := conforming.2.2.2
          rw [node] at absent
          exact absent.elim
      | sample _ _ _ _ =>
          have absent := conforming.2.2.2
          rw [node] at absent
          exact absent.elim

end Vegas.Ledger
