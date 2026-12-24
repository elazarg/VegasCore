module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.OwnerRecall
public import Vegas.Game.OnePacket.Beliefs.FailureBridge
public import Vegas.Game.OnePacket.Choice.IntendedProjection
public import Vegas.Game.OnePacket.Beliefs.CertificateField
public import Vegas.EventGraph.ResolutionProvenance

@[expose] public section

/-! # What a player's bindings and requests hold

Along a history of the one-packet game:

* the initial handles keep the candidates of their inputs
  (`Vegas.initialSlots_of_trace`), and at a history whose decoded point leaves
  `who` owing no failure, every field accepting a handle of `who` stores a value
  whose candidate is the handle's meaning (`Vegas.ownBinding_candidate`), since a
  failed binding makes its owner owe a failure;
* a recalled request for owned evidence names a handle of the recalling player
  (`Vegas.ownedRequestsOwn_history`);
* at a reveal on `who`'s turn, the late-delivery key holds the value `who`'s
  binding stores (`Vegas.deliveredValue_of_turn`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

section Initial

omit [Fintype Player] [IExpr.ResultTypes L] in
private theorem candidateOfValue_binding_ne_fresh (owner : Player) (payload : L.Ty) :
    ∀ (kind : EventGraph.EventField Player L) (_ : kind = .binding owner payload)
      (value : kind.Value), State.candidateOfValue owner kind value ≠ .fresh := by
  rintro _ rfl value
  change PublicationResult (L.Val payload) at value
  cases value <;> simp [State.candidateOfValue]

/-- **Initial slots keep the candidates of the inputs.** Along every history of
the one-packet game, the inputs are those of a setup draw, and the candidate at
the initial slot of each binding input is the candidate of the input value. -/
theorem initialSlots_of_trace {state}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace state) :
    ∀ control : (application setup timeouts leaks).Control, state = some control →
      ∃ initial ∈ setup.initialDistribution.support,
        control.execution.application.config.inputs = setup.eventInputs initial ∧
        ∀ input owner payload, setup.informationGraph.inputLayout input = .binding owner payload →
          control.execution.application.candidates.lookup (owner, .initial input) =
            State.candidateOfValue owner (setup.informationGraph.inputLayout input)
              (control.execution.application.config.inputs input) := by
  induction trace with
  | start => intro _ initialized; cases initialized
  | @extend before after prior joint legal realized ih =>
      intro control initialized
      subst initialized
      cases before with
      | none =>
          change some control ∈ ((application setup timeouts leaks).transition
            (initialDistribution setup)
            horizon scheduler none joint).support at realized
          rw [ReactiveApplication.transition, PMF.support_map] at realized
          obtain ⟨drawn, drawnMember, drawnEq⟩ := realized
          cases Option.some.inj drawnEq
          have drawnSupport : drawn ∈ (initialDistribution setup).support := drawnMember
          rw [initialDistribution, serviceInitialDistribution, PMF.support_map] at drawnSupport
          obtain ⟨initial, member, rfl⟩ := drawnSupport
          refine ⟨initial, member, rfl, fun input owner payload _ => ?_⟩
          exact State.initial_candidate _ owner (.initial input)
      | some current =>
          obtain ⟨initial, member, inputsEq, candidates⟩ := ih current rfl
          have path := reactive_protocol_graph_steps timeouts leaks
            (initialDistribution setup) horizon
            scheduler current control joint realized
          have kept := (keepsFixedCandidates_step timeouts leaks).transition
            (initialDistribution setup) horizon scheduler current control joint realized
          have sameInputs := EventGraph.Config.Step.path_inputs_eq path
          refine ⟨initial, member, sameInputs.trans inputsEq, fun input owner payload
            layoutEq => ?_⟩
          have before := candidates input owner payload layoutEq
          rw [kept _ (by
            rw [before]
            exact candidateOfValue_binding_ne_fresh owner payload _ layoutEq _), before,
            sameInputs]

end Initial

section Clean

omit [Fintype Player] in
theorem get?_of_store {kind : EventGraph.EventField Player L}
    (ref : EventGraph.FieldRef setup.informationGraph.layout kind)
    {store : EventGraph.Store setup.informationGraph.layout} {value :
      (setup.informationGraph.layout ref.field).Value}
    (stored : store ref.field = some value) :
    ref.get? store = some (cast (congrArg EventGraph.EventField.Value ref.layout_eq) value) := by
  rcases ref with ⟨field, layoutEq⟩
  subst layoutEq
  simp [EventGraph.FieldRef.get?, stored]

/-- The binding invariant holds along every history of the one-packet game. -/
private theorem bindingInvariant_of_trace {control : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
      control)) :
    control.execution.application.BindingInvariant :=
  ((reactiveBindingInvariant timeouts) leaks).history (initialDistribution setup) horizon scheduler
    (fun state member => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ member
      exact State.initial_bindingInvariant _)
    ((bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon
      scheduler trace)

/-- **Accepted bindings of a debt-free owner hold the candidates of their
values.** Along a history of the one-packet game at whose decoded point `who`
owes no failure, every field that accepted a handle of `who` stores a value
whose candidate is the meaning of that handle: an initial binding keeps the
candidate of its input, and a binding event stores a success, since a failed
binding makes its owner owe a failure. -/
theorem ownBinding_candidate {who : Player} {control : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    (debtFree : ∀ point, nativeDecodedState setup timeouts leaks (some control) = some point →
      ¬ ProtocolState.OwesFailure who setup.program point)
    {field : setup.informationGraph.Field} {handle : Handle setup.informationGraph}
    (accepted : control.execution.application.accepted field = some handle)
    (owned : handle.1 = who) :
    ∃ value, control.execution.application.config.store field = some value ∧
      control.execution.application.candidates.lookup handle =
        State.candidateOfValue who (setup.informationGraph.layout field) value := by
  have valid := bindingInvariant_of_trace (timeouts := timeouts) trace
  obtain ⟨payload, layoutEq⟩ := valid.accepted_typed field handle accepted
  rw [owned] at layoutEq
  cases field with
  | inl input =>
      have inputEq : setup.informationGraph.inputLayout input = .binding who payload := layoutEq
      have initialAccepted := accepted_initial_of_trace (timeouts := timeouts) trace inputEq
      rw [accepted] at initialAccepted
      cases Option.some.inj initialAccepted
      obtain ⟨_, _, _, candidates⟩ := initialSlots_of_trace (timeouts := timeouts) trace control rfl
      exact ⟨_, rfl, candidates input who payload inputEq⟩
  | inr event =>
      obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp
        (valid.accepted_present _ handle accepted)
      refine ⟨value, stored, ?_⟩
      let ref : EventGraph.FieldRef setup.informationGraph.layout (.binding who payload) :=
        ⟨.inr event, layoutEq⟩
      have read := get?_of_store ref stored
      cases result : cast (congrArg EventGraph.EventField.Value layoutEq) value with
      | success bound =>
          rw [result] at read
          obtain ⟨found, foundAccepted, _, lookupEq⟩ := valid.success_provenance ref bound read
          change control.execution.application.accepted (.inr event) = some found at foundAccepted
          rw [accepted] at foundAccepted
          cases Option.some.inj foundAccepted
          rw [lookupEq]
          exact (State.candidateOfValue_binding_success _ value who payload layoutEq bound
            result).symm
      | failure =>
          exfalso
          rw [result] at read
          obtain ⟨rank, ⟨residual⟩, record⟩ := failedBindingRecord_history (timeouts := timeouts)
            (failureProfile setup.program) horizon scheduler
            ((bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon
              scheduler trace)
          have done := valid.accepted_complete event handle accepted
          have owes := record event done who payload layoutEq read _ residual.decode
          exact debtFree _ (decodedPoint_eq residual) owes

end Clean

section Requests

variable (setup timeouts leaks) in
/-- **Owned requests name own handles.** Every recalled transmission requesting
owned evidence requests a fact about a handle of the recalling player. -/
def OwnedRequestsOwn (execution : (application setup timeouts leaks).Execution) : Prop :=
  ∀ who, ∀ recalled ∈ execution.logs who, ∀ submission,
    recalled.action.transmission = some submission →
    ∀ fact, submission.evidence = .owned fact → fact.handle.1 = who

omit [Fintype Player] in
private theorem handle_owner_of_normalize {who : Player}
    {candidates : CandidateSlot setup.informationGraph → CommitmentCandidate (Raw L)}
    {known : List (Message Player (WitnessedPacket setup.informationGraph))}
    {fact : OpeningFact setup.informationGraph}
    (normal : (EvidenceRequest.owned fact).normalize who candidates known = .owned fact) :
    fact.handle.1 = who := by
  cases resolved : (EvidenceRequest.owned fact).resolve who candidates known with
  | none =>
      rw [EvidenceRequest.normalize, resolved] at normal
      cases normal
  | some found =>
      simp only [EvidenceRequest.resolve] at resolved
      split at resolved
      · rename_i owned
        exact owned.1
      · cases resolved

/-- Owned requests name own handles along every history of the one-packet
game. -/
theorem ownedRequestsOwn_history
    {control : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
      control)) :
    OwnedRequestsOwn setup timeouts leaks control.execution :=
  (show (bounds.onePacketMenu timeouts leaks).ServiceInvariant scheduler
      (OwnedRequestsOwn setup timeouts leaks) from
    { respond := fun execution who action valid member => by
        let app := application setup timeouts leaks
        intro observer recalled entryMember submission sent fact owned
        rw [respond_recall timeouts leaks] at entryMember
        split at entryMember
        · rename_i same
          subst same
          rcases List.mem_append.mp entryMember with old | new
          · exact valid observer recalled old submission sent fact owned
          · obtain rfl := List.mem_singleton.mp new
            rcases action with ⟨transmission⟩
            change transmission = some submission at sent
            subst sent
            have normal := ((bounds.menu_mem timeouts leaks observer _ _ _).mp
              ((bounds.mem_onePacketActions timeouts leaks observer _ _ _).mp
                member).1).2
            have normalEvidence := congrArg (fun response : app.Action =>
              response.transmission.map WitnessedSubmission.evidence) normal
            simp only [ReactiveApplication.SubmissionNormalization.action,
              Option.map_some] at normalEvidence
            have request := Option.some.inj normalEvidence
            change submission.evidence.normalize observer (submission.call.candidateAfter observer
              (fun slot => execution.application.candidates.lookup (observer, slot)))
                (ReactiveApplication.ResponseMenu.knownPackets (execution.logs observer)
                  (execution.observe app observer)) = submission.evidence at request
            rw [owned] at request
            exact handle_owner_of_normalize request
        · exact valid observer recalled entryMember submission sent fact owned
      environment := fun execution next command valid _ reached => by
        intro observer recalled member
        rw [(application setup timeouts leaks).environmentStep_recall execution next command
          reached] at member
        exact valid observer recalled member }).history
    (initialDistribution setup) horizon (fun _ _ _ _ member => (List.not_mem_nil member).elim) trace

end Requests

omit [Fintype Player] in
/-- At a reveal that is the owner's turn, the delivered value is the owner's
stored binding. -/
theorem deliveredValue_of_turn {who : Player} {view : (application setup timeouts leaks).PlayerView}
    {event : setup.informationGraph.EventId} (turn : view.application.publicView.ownTurn? who =
      some event)
    {owner : Player} {payload : L.Ty}
    {binding : EventGraph.FieldRef setup.informationGraph.layout (.binding owner payload)}
    {checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload)}
    {outputEq : setup.informationGraph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .resolve owner payload binding checks}
    (resolveView : nodeView setup.informationGraph event =
      .resolve owner payload binding checks outputEq codeEq) :
    deliveredValue setup timeouts leaks who view =
      some ⟨.binding owner payload, binding.get? view.application.observation.store⟩ := by
  unfold deliveredValue
  rw [turn]
  simp only [resolveView]

end Vegas
