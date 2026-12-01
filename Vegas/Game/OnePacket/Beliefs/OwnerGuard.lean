module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.OwnerRecall
public import Vegas.Game.OnePacket.Beliefs.FailureBridge
public import Vegas.Game.OnePacket.Choice.IntendedProjection
public import Vegas.Game.OnePacket.Beliefs.CertificateField
public import Vegas.Game.OnePacket.History.SwapSymmetry
public import Vegas.EventGraph.ResolutionProvenance

@[expose] public section

/-! # The swap guard of the owner swap

Fix two information sites of a player `who` with the same late-delivery key, at
neither of which `who` owes a failure at the decoded point of any history, and
the owner swap between their views (`Vegas.ownerSwap`). The swap guard holds at
every history of the first site (`Vegas.ownerSwap_guard`), provided the setup
prior is closed under the swap of `who`'s inputs:

* the inputs are allowed: the initial handles of `who` keep the candidates of
  their inputs (`Vegas.initialSlots_of_trace`), so the swap of an initial state
  is the initial state of the swapped inputs;
* accepted commitments are compatible: every field accepting a handle of `who`
  stores a value whose candidate is the handle's meaning
  (`Vegas.ownBinding_candidate`), since a failed binding makes its owner owe a
  failure; so the pair at the field and the pair at the handle are the same
  transposition, or both absent (`Vegas.ownerPairs_of_accepted`);
* ready and completed reveals are fixed: a ready reveal of `who` is its turn,
  whose binding both keys deliver alike, and a completed reveal published the
  success its binding holds, or `who`'s reveal failed
  (`Vegas.RevealRecord`, `Vegas.revealRecord_history`), which is a debt;
* recalled owned requests are fixed: they name handles of the recalling player
  (`Vegas.ownedRequestsOwn_history`), and when that player is `who` the
  envelope carrying the fact is recalled at both sites, so the fact holds
  at both and the handle carries no pair.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}

section Pairs

omit [IExpr.ResultTypes L] in
open Classical in
private theorem pairs_of_candidateOfValue (who : Player) (payload : L.Ty) :
    ∀ (kind : EventGraph.EventField Player L) (kindEq : kind = .binding who payload)
      (left right : kind.Value),
      ((if left = right ∨ kind.IsFailure left ∨ kind.IsFailure right then none
          else some (left, right)) = none ∧
        (match State.candidateOfValue who kind left, State.candidateOfValue who kind right with
          | .openable first, .openable second =>
              if first = second then none else some (first, second)
          | _, _ => none) = none) ∨
      ∃ first second : L.Val payload,
        (if left = right ∨ kind.IsFailure left ∨ kind.IsFailure right then none
          else some (left, right)) =
          some (cast (congrArg EventGraph.EventField.Value kindEq.symm) (.success first),
            cast (congrArg EventGraph.EventField.Value kindEq.symm) (.success second)) ∧
        (match State.candidateOfValue who kind left, State.candidateOfValue who kind right with
          | .openable first, .openable second =>
              if first = second then none else some (first, second)
          | _, _ => none) = some (⟨payload, first⟩, ⟨payload, second⟩) := by
  rintro _ rfl left right
  change PublicationResult (L.Val payload) at left right
  cases left with
  | failure =>
      left
      simp [State.candidateOfValue, EventGraph.EventField.IsFailure]
  | success first =>
      cases right with
      | failure =>
          left
          simp [State.candidateOfValue, EventGraph.EventField.IsFailure]
      | success second =>
          by_cases same : first = second
          · subst same
            left
            simp [State.candidateOfValue]
          · right
            refine ⟨first, second, ?_, ?_⟩
            · simp [EventGraph.EventField.IsFailure, same]
            · simp [State.candidateOfValue, same]

/-- **Owner pairs at a binding of `who`.** When both views store a value at a
binding field of `who` and hold, at a slot, the candidate of that value, the
owner pairs carry either no pair at the field and the handle, or the two typed
successes and their raw values. -/
theorem ownerPairs_of_candidateOfValue {who : Player}
    {first second : PlayerView setup.informationGraph} {field : setup.informationGraph.Field}
      {payload : L.Ty}
    (layoutEq : setup.informationGraph.layout field = .binding who payload)
    {slot : CandidateSlot setup.informationGraph} {left right : (setup.informationGraph.layout
      field).Value}
    (firstStore : first.observation.store field = some left)
    (secondStore : second.observation.store field = some right)
    (firstCandidate : first.candidates slot = State.candidateOfValue who _ left)
    (secondCandidate : second.candidates slot = State.candidateOfValue who _ right) :
    ((ownerPairs who first second).pair field = none ∧
        ownerHandlePairs who first second (who, slot) = none) ∨
      ∃ firstValue secondValue : L.Val payload,
        (ownerPairs who first second).pair field =
          some (cast (congrArg EventGraph.EventField.Value layoutEq.symm) (.success firstValue),
            cast (congrArg EventGraph.EventField.Value layoutEq.symm)
              (.success secondValue)) ∧
        ownerHandlePairs who first second (who, slot) =
          some (⟨payload, firstValue⟩, ⟨payload, secondValue⟩) := by
  have privateTo := privateTo_of_binding layoutEq
  change ownerValuePair who first second field = none ∧ _ ∨
    ∃ firstValue secondValue : L.Val payload, ownerValuePair who first second field = _ ∧ _
  unfold ownerValuePair ownerHandlePairs
  simp only [privateTo, ↓reduceIte, firstStore, secondStore, firstCandidate, secondCandidate]
  exact pairs_of_candidateOfValue who payload _ layoutEq left right

end Pairs

end Vegas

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

section Reveals

variable (setup timeouts leaks) in
/-- **The reveal record.** The configuration decodes at a prefix, and every
completed reveal either published the success its binding holds, or its owner's
reveal failed at the decoded point. -/
def RevealRecord (profile : BehavioralProfile setup.program)
    (execution : (application setup timeouts leaks).Execution) : Prop :=
  ∃ rank, Nonempty (SourceResidual setup profile rank execution.application.config) ∧
    ∀ event ∈ execution.application.config.cut.completed, ∀ owner payload binding checks
      outputEq codeEq,
      nodeView setup.informationGraph event = .resolve owner payload binding checks outputEq codeEq
        →
      ∀ result, (⟨.inr event, outputEq⟩ : EventGraph.FieldRef setup.informationGraph.layout
          (.publication payload)).get? execution.application.config.store = some result →
        (∃ value, result = .success value ∧
          binding.get? execution.application.config.store = some (.success value)) ∨
        DecodedHolds (ProtocolState.RevealFailed owner setup.program) rank
          execution.application.config

omit [Fintype Player] in
/-- Every initialized native history retains each publication's successful binding
or the source failure recorded by its failed output. -/
theorem revealRecord_history (profile : BehavioralProfile setup.program)
    {control : (application setup timeouts leaks).Control}
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control)) :
    RevealRecord setup timeouts leaks profile control.execution := by
  obtain ⟨rank, ⟨residual⟩, _record⟩ := SourceFailureRecord.history profile horizon scheduler trace
  have native := trace
  change (((reactiveApplication timeouts) leaks).protocol (initialDistribution setup)
    horizon scheduler).Trace (some control) at native
  rw [initialDistribution, serviceInitialDistribution_eq_inputs
    (deps := setup.informationDependencies) setup]
    at native
  obtain ⟨inputs, _supported, invariant⟩ := (reactive_history_invariant timeouts) leaks
    (setup.initialDistribution.map setup.eventInputs) horizon scheduler native
  refine ⟨rank, ⟨residual⟩, ?_⟩
  intro event completed owner payload binding checks outputEq codeEq _view result read
  cases result with
  | success value =>
      exact Or.inl ⟨value, rfl, invariant.reachable.publication_binding event owner payload
        binding checks outputEq codeEq value read⟩
  | failure =>
      right
      intro point decoded
      have below := (residual.checkpoint.ordered.2 event).mp completed
      unfold sourceServicePrefix? serviceSourcePrefix? at decoded
      have readOutput : (outputRef setup.program event).get?
          control.execution.application.config.store =
            some (cast (congrArg EventGraph.EventField.Value outputEq.symm)
              (PublicationResult.failure : PublicationResult (L.Val payload))) := by
        change control.execution.application.config.outputs event = _
        change cast (congrArg Option (congrArg EventGraph.EventField.Value outputEq))
          (control.execution.application.config.outputs event) = some .failure at read
        have castSome {A B : Type} (same : A = B) (value : B) :
            cast (congrArg Option same) (some (cast same.symm value)) = some value := by
          cases same
          rfl
        rw [← castSome (congrArg EventGraph.EventField.Value outputEq) .failure] at read
        exact (cast_inj _).mp read
      exact ProtocolState.revealFailed_of_decode_failure setup.program event.val rank
        (ContextRefs.initial setup.context (outputLayout setup.program)) []
        (Revelations.initial setup.context) (outputRef setup.program) _ _ _ _ event.isLt below
        owner payload outputEq decoded
        ((eventOwner?_eq_actor setup.program event).trans
          (nodeView_resolve_actor outputEq codeEq)) readOutput

end Reveals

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

section Guard

/-- **Owner pairs at an accepted handle.** At two histories of the one-packet
game at whose decoded points `who` owes no failure, with the same accepted
handles, a field of `who` accepting a handle carries either no pair at the field
and the handle, or the two typed successes and their raw values. -/
theorem ownerPairs_of_accepted {who : Player} {first second : (application setup timeouts
  leaks).Control}
    (firstTrace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
      first))
    (secondTrace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
      second))
    (firstDebtFree : ∀ point, nativeDecodedState setup timeouts leaks (some first) = some point →
      ¬ ProtocolState.OwesFailure who setup.program point)
    (secondDebtFree : ∀ point, nativeDecodedState setup timeouts leaks (some second) = some point →
      ¬ ProtocolState.OwesFailure who setup.program point)
    (acceptedEq : first.execution.application.accepted = second.execution.application.accepted)
    {field : setup.informationGraph.Field} {slot : CandidateSlot setup.informationGraph} {payload :
      L.Ty}
    (layoutEq : setup.informationGraph.layout field = .binding who payload)
    (accepted : first.execution.application.accepted field = some (who, slot)) :
    let firstView := first.execution.application.playerView who
    let secondView := second.execution.application.playerView who
    ((ownerPairs who firstView secondView).pair field = none ∧
        ownerHandlePairs who firstView secondView (who, slot) = none) ∨
      ∃ firstValue secondValue : L.Val payload,
        (ownerPairs who firstView secondView).pair field =
          some (cast (congrArg EventGraph.EventField.Value layoutEq.symm) (.success firstValue),
            cast (congrArg EventGraph.EventField.Value layoutEq.symm)
              (.success secondValue)) ∧
        ownerHandlePairs who firstView secondView (who, slot) =
          some (⟨payload, firstValue⟩, ⟨payload, secondValue⟩) := by
  intro firstView secondView
  obtain ⟨left, leftStore, leftCandidate⟩ :=
    ownBinding_candidate (timeouts := timeouts) firstTrace firstDebtFree accepted rfl
  obtain ⟨right, rightStore, rightCandidate⟩ :=
    ownBinding_candidate (timeouts := timeouts) secondTrace secondDebtFree (acceptedEq ▸
      accepted) rfl
  have visible := (privateTo_of_binding layoutEq).1
  exact ownerPairs_of_candidateOfValue layoutEq
    ((EventGraph.playerStore_of_visible _ who _ field visible).trans leftStore)
    ((EventGraph.playerStore_of_visible _ who _ field visible).trans rightStore)
    leftCandidate rightCandidate

omit [Fintype Player] in
/-- A field that is not visible to `who` carries no owner pair. -/
theorem ownerPairs_of_not_visible {who : Player} {first second : PlayerView setup.informationGraph}
    {field : setup.informationGraph.Field} (hidden : ¬ setup.informationGraph.fieldVisibleTo who
      field) :
    (ownerPairs who first second).pair field = none := by
  change ownerValuePair who first second field = none
  have notPrivate : ¬ PrivateTo who field := fun privateTo => hidden privateTo.1
  unfold ownerValuePair
  simp [notPrivate]

omit [Fintype Player] in
/-- A handle of another player carries no owner pair. -/
theorem ownerHandlePairs_of_ne {who : Player} {first second : PlayerView setup.informationGraph}
    {handle : Handle setup.informationGraph} (different : handle.1 ≠ who) :
    ownerHandlePairs who first second handle = none := by
  unfold ownerHandlePairs
  simp [different]

omit [Fintype Player] in
/-- A binding field of another player is not visible to `who`. -/
theorem not_visible_of_binding {who owner : Player} {field : setup.informationGraph.Field}
    {payload : L.Ty} (layoutEq : setup.informationGraph.layout field = .binding owner payload)
    (different : owner ≠ who) : ¬ setup.informationGraph.fieldVisibleTo who field := by
  unfold EventGraph.fieldVisibleTo
  rw [layoutEq]
  exact different

omit [Fintype Player] in
/-- A field both views store alike carries no owner pair. -/
theorem ownerPairs_of_store_eq {who : Player} {first second : PlayerView setup.informationGraph}
    {field : setup.informationGraph.Field}
    (same : first.observation.store field = second.observation.store field) :
    (ownerPairs who first second).pair field = none := by
  change ownerValuePair who first second field = none
  unfold ownerValuePair
  split_ifs
  · rw [same]
    cases second.observation.store field with
    | none => rfl
    | some value => simp
  · rfl

omit [Fintype Player] in
/-- A slot both views hold alike carries no owner pair. -/
theorem ownerHandlePairs_of_candidates_eq {who : Player} {first second : PlayerView
  setup.informationGraph}
    {slot : CandidateSlot setup.informationGraph} (same : first.candidates slot = second.candidates
      slot) :
    ownerHandlePairs who first second (who, slot) = none := by
  unfold ownerHandlePairs
  simp only [↓reduceIte]
  rw [same]
  cases second.candidates slot with
  | openable raw => simp
  | fresh | unopenable => rfl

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

end Guard

section Main

/-- **The swap guard of the owner swap at every history of the first site.**
Take two information sites of `who` with the same late-delivery key, at neither
of which `who` owes a failure at the decoded point of any history (the negation
of `Vegas.OwingAgent` at the site's agent), and the owner swap between their
views. When the setup prior is closed under the swap of the inputs of the
first site's histories, the swap guard holds at every history of the first site. -/
theorem ownerSwap_guard {who : Player}
    {site₁ site₂ : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationSite who}
    {past₁ past₂ : List (application setup timeouts leaks).PlayerEntry}
    {view₁ view₂ : (application setup timeouts leaks).PlayerView}
    (firstSite : site₁.1 = some (past₁, view₁)) (secondSite : site₂.1 = some (past₂, view₂))
    (sameKey : lateKey setup timeouts leaks who site₁.1 = lateKey setup timeouts leaks who site₂.1)
    (firstDebtFree : ∀ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site₁.1, ∀ point,
      nativeDecodedState setup timeouts leaks history.1.state = some point →
        ¬ ProtocolState.OwesFailure who setup.program point)
    (secondDebtFree : ∀ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site₂.1, ∀ point,
      nativeDecodedState setup timeouts leaks history.1.state = some point →
        ¬ ProtocolState.OwesFailure who setup.program point)
    (priorClosed : ∀ initial ∈ setup.initialDistribution.support,
      (∃ history : (onePacketInformation setup timeouts leaks bounds horizon
          scheduler).InformationHistory who site₁.1, ∃ control : (application setup timeouts
            leaks).Control,
        history.1.state = some control ∧
          control.execution.application.config.inputs = setup.eventInputs initial) →
      ∃ other ∈ setup.initialDistribution.support, setup.eventInputs other =
        (ownerSwap who view₁.application view₂.application).inputs (setup.eventInputs initial))
    (history : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (member : (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
      history.trace = site₁.1) :
    SwapGuardState setup timeouts (ownerSwap who view₁.application view₂.application)
      (swapAllowed (ownerSwap who view₁.application view₂.application)) history.state := by
  -- The two histories and their views.
  obtain ⟨state₁, trace₁⟩ := history
  have firstMember := member
  rw [onePacket_infoOf, firstSite] at member
  cases state₁ with
  | none => cases member
  | some control₁ =>
  obtain ⟨⟨history₂, secondMember⟩, -⟩ := site₂.2
  have secondInfo := secondMember
  rw [onePacket_infoOf, secondSite] at secondInfo
  cases state₂Eq : history₂.state with
  | none => rw [state₂Eq] at secondInfo; cases secondInfo
  | some control₂ =>
  have trace₂ : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
    control₂) :=
    state₂Eq ▸ history₂.trace
  rw [state₂Eq] at secondInfo
  simp only [ReactiveApplication.observe] at member secondInfo
  split at member
  · split at secondInfo
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj member).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj secondInfo).symm
      have firstDebt : ∀ point, nativeDecodedState setup timeouts leaks (some control₁) = some
        point →
          ¬ ProtocolState.OwesFailure who setup.program point := fun point decoded =>
        firstDebtFree ⟨⟨some control₁, trace₁⟩, firstMember⟩ point decoded
      have secondDebt : ∀ point, nativeDecodedState setup timeouts leaks (some control₂) = some
        point →
          ¬ ProtocolState.OwesFailure who setup.program point := fun point decoded =>
        secondDebtFree ⟨history₂, secondMember⟩ point (by rw [state₂Eq]; exact decoded)
      rw [firstSite, secondSite] at sameKey
      simp only [lateKey, Option.some.injEq, LateKey.mk.injEq] at sameKey
      obtain ⟨-, currentEq, recalledEq, deliveredEq⟩ := sameKey
      simp only [operationalView, Prod.mk.injEq] at currentEq
      have publicEq : control₁.execution.application.publicView =
          control₂.execution.application.publicView := currentEq.1
      have acceptedEq : control₁.execution.application.accepted =
          control₂.execution.application.accepted := congrArg PublicView.accepted publicEq
      have valid₁ := bindingInvariant_of_trace (timeouts := timeouts) trace₁
      have firstRaw := (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup)
        horizon scheduler trace₁
      have secondRaw := (bounds.onePacketMenu timeouts leaks).toRawTrace
        (initialDistribution setup) horizon scheduler trace₂
      change SwapGuard setup timeouts (ownerSwap who (control₁.execution.application.playerView who)
        (control₂.execution.application.playerView who))
        (swapAllowed (ownerSwap who (control₁.execution.application.playerView who)
          (control₂.execution.application.playerView who))) control₁.execution
      refine ⟨?_, ?_, ?_, ?_, HiddenSwap.expired_ofPairs _ _ _⟩
      · -- The inputs: initial handles are compatible, and the prior is closed.
        obtain ⟨initial, initialMember, inputsEq, -⟩ := initialSlots_of_trace (timeouts := timeouts)
          trace₁ control₁ rfl
        have drawnMember : ∀ draw ∈ setup.initialDistribution.support,
            EventGraphRuntime.State.initial (graph := setup.informationGraph) (setup.eventInputs
              draw) ∈
              (initialDistribution setup).support := fun draw drawMember => by
          rw [initialDistribution, serviceInitialDistribution, PMF.support_map]
          exact ⟨draw, drawMember, rfl⟩
        have compatible : (ownerSwap who (control₁.execution.application.playerView who)
            (control₂.execution.application.playerView who)).InitialHandlesCompatible := by
          unfold ownerSwap
          apply HiddenSwap.initialHandlesCompatible_ofPairs
          intro input owner payload layoutEq
          by_cases owned : owner = who
          · subst owned
            exact ownerPairs_of_accepted (timeouts := timeouts) trace₁ trace₂ firstDebt secondDebt
              acceptedEq
              (field := .inl input) layoutEq (accepted_initial_of_trace (timeouts := timeouts)
                trace₁ layoutEq)
          · exact Or.inl ⟨ownerPairs_of_not_visible
              (not_visible_of_binding (field := .inl input) layoutEq owned),
              ownerHandlePairs_of_ne owned⟩
        refine ⟨_, drawnMember initial initialMember, inputsEq.symm, ?_⟩
        rw [State.swap_initial _ compatible]
        obtain ⟨other, otherMember, otherEq⟩ := priorClosed initial initialMember
          ⟨⟨⟨some control₁, trace₁⟩, firstMember⟩, control₁, rfl, inputsEq⟩
        have target := drawnMember other otherMember
        rw [otherEq] at target
        exact target
      · -- Accepted commitments: the pairs at the event and at the handle match.
        intro event candidate accepted
        obtain ⟨payload, layoutEq⟩ := valid₁.accepted_typed _ candidate accepted
        obtain ⟨owner, slot⟩ := candidate
        by_cases owned : owner = who
        · subst owned
          rcases ownerPairs_of_accepted (timeouts := timeouts) trace₁ trace₂ firstDebt secondDebt
            acceptedEq layoutEq
              accepted with ⟨eventNone, handleNone⟩ | ⟨left, right, eventPair, handlePair⟩
          · exact HiddenSwap.bindCompatible_ofPairs_none _ _ eventNone handleNone
          · exact HiddenSwap.bindCompatible_ofPairs _ _ layoutEq left right eventPair handlePair
        · exact HiddenSwap.bindCompatible_ofPairs_none _ _
            (ownerPairs_of_not_visible (not_visible_of_binding layoutEq owned))
            (ownerHandlePairs_of_ne owned)
      · -- Ready and completed reveals read bindings both views store alike.
        intro event active
        unfold RevealFixed
        cases resolveView : nodeView setup.informationGraph event with
        | bind | sample => trivial
        | resolve owner payload binding checks outputEq codeEq =>
            have bindingLayout : setup.informationGraph.layout binding.field = .binding owner
              payload :=
              binding.layout_eq
            by_cases owned : owner = who
            · subst owned
              have getEq : binding.get? control₁.execution.application.config.store =
                  binding.get? control₂.execution.application.config.store := by
                have visible := (privateTo_of_binding bindingLayout).1
                have masked : ∀ store : EventGraph.Store setup.informationGraph.layout,
                    binding.get? (setup.informationGraph.playerStore owner store) = binding.get?
                      store :=
                  fun store => EventGraph.FieldRef.get?_congr binding _ _
                    (EventGraph.playerStore_of_visible _ owner store _ visible)
                rcases active with ready | completed
                · -- A ready reveal of the owner is its turn: both keys deliver its binding.
                  have actor : setup.informationGraph.actor? event = some owner :=
                    nodeView_resolve_actor outputEq codeEq
                  have firstTurn := ownTurn?_of_ready setup control₁.execution.application ready
                    actor
                  have secondTurn : control₂.execution.application.publicView.ownTurn? owner =
                      some event := publicEq ▸ firstTurn
                  rw [deliveredValue_of_turn (timeouts := timeouts) (view :=
                    control₁.execution.observe
                      (application setup timeouts leaks) owner) firstTurn resolveView,
                    deliveredValue_of_turn (timeouts := timeouts) (view :=
                      control₂.execution.observe
                      (application setup timeouts leaks) owner) secondTurn resolveView]
                        at deliveredEq
                  have viewGet := eq_of_heq (Sigma.mk.inj (Option.some.inj deliveredEq)).2
                  exact (masked _).symm.trans (viewGet.trans (masked _))
                · -- A completed reveal published its binding: the publication is public.
                  have publicField : setup.informationGraph.fieldPublic (.inr event) := by
                    unfold EventGraph.fieldPublic
                    change (setup.informationGraph.outputLayout event).IsPublic
                    rw [outputEq]
                    trivial
                  have publicStore := congrArg (fun view : PublicView setup.informationGraph =>
                    view.observation.store (.inr event)) publicEq
                  change (if setup.informationGraph.fieldPublic (.inr event) then
                      control₁.execution.application.config.store (.inr event) else none) =
                    (if setup.informationGraph.fieldPublic (.inr event) then
                      control₂.execution.application.config.store (.inr event) else none)
                    at publicStore
                  simp only [publicField, ↓reduceIte] at publicStore
                  obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp
                    ((control₁.execution.application.config.output_available event).mpr completed)
                  change control₁.execution.application.config.store (.inr event) = some value
                    at stored
                  have secondStored := publicStore ▸ stored
                  have secondCompleted :
                      event ∈ control₂.execution.application.config.cut.completed := by
                    apply (control₂.execution.application.config.output_available event).mp
                    change (control₂.execution.application.config.store (.inr event)).isSome
                    rw [secondStored]
                    rfl
                  let publication : EventGraph.FieldRef setup.informationGraph.layout
                      (.publication payload) := ⟨.inr event, outputEq⟩
                  have firstRead := get?_of_store publication stored
                  have secondRead := get?_of_store publication secondStored
                  have noFailure : ∀ {control : (application setup timeouts leaks).Control},
                      (∀ point, nativeDecodedState setup timeouts leaks (some control) = some
                        point →
                        ¬ ProtocolState.OwesFailure owner setup.program point) →
                      ∀ {rank} (_ : SourceResidual setup (failureProfile setup.program) rank
                        control.execution.application.config),
                      ¬ DecodedHolds (ProtocolState.RevealFailed owner setup.program) rank
                        control.execution.application.config :=
                    fun debt _ residual failed => debt _ (decodedPoint_eq residual)
                      (Or.inl (ProtocolState.RevealFailed.indebted _ _
                        (failed _ residual.decode)))
                  obtain ⟨_, ⟨firstResidual⟩, firstRecord⟩ :=
                    revealRecord_history (timeouts := timeouts) (failureProfile setup.program)
                      firstRaw
                  obtain ⟨_, ⟨secondResidual⟩, secondRecord⟩ :=
                    revealRecord_history (timeouts := timeouts) (failureProfile setup.program)
                      secondRaw
                  rcases firstRecord event completed owner payload binding checks outputEq codeEq
                      resolveView _ firstRead with ⟨first, firstResult, firstBound⟩ | failed
                  · rcases secondRecord event secondCompleted owner payload binding checks
                        outputEq codeEq resolveView _ secondRead with
                      ⟨second, secondResult, secondBound⟩ | failed
                    · rw [firstBound, secondBound, firstResult.symm.trans secondResult]
                    · exact (noFailure secondDebt secondResidual failed).elim
                  · exact (noFailure firstDebt firstResidual failed).elim
              have storeEq : control₁.execution.application.config.store binding.field =
                  control₂.execution.application.config.store binding.field := by
                unfold EventGraph.FieldRef.get? at getEq
                exact (cast_inj _).mp getEq
              have visible := (privateTo_of_binding bindingLayout).1
              refine ⟨?_, fun candidate accepted => ?_⟩
              · change EventGraph.pairSwap ((ownerPairs owner _ _).pair binding.field) = id
                rw [ownerPairs_of_store_eq ((EventGraph.playerStore_of_visible _ owner _ _
                  visible).trans (storeEq.trans (EventGraph.playerStore_of_visible _ owner _ _
                    visible).symm))]
                rfl
              · obtain ⟨other, candidateLayout⟩ := valid₁.accepted_typed _ candidate accepted
                have candidateOwner : candidate.1 = owner :=
                  (EventGraph.EventField.binding.inj (candidateLayout.symm.trans bindingLayout)).1
                obtain ⟨candidateOwner', slot⟩ := candidate
                change candidateOwner' = owner at candidateOwner
                subst candidateOwner
                obtain ⟨left, leftStore, leftCandidate⟩ :=
                  ownBinding_candidate (timeouts := timeouts) trace₁ firstDebt accepted rfl
                obtain ⟨right, rightStore, rightCandidate⟩ :=
                  ownBinding_candidate (timeouts := timeouts) trace₂ secondDebt (acceptedEq ▸
                    accepted) rfl
                rw [storeEq, rightStore] at leftStore
                cases Option.some.inj leftStore
                change EventGraph.pairSwap (ownerHandlePairs candidateOwner' _ _
                  (candidateOwner', slot)) = id
                rw [ownerHandlePairs_of_candidates_eq (leftCandidate.trans rightCandidate.symm)]
                rfl
            · refine ⟨?_, fun candidate accepted => ?_⟩
              · change EventGraph.pairSwap ((ownerPairs who _ _).pair binding.field) = id
                rw [ownerPairs_of_not_visible (not_visible_of_binding bindingLayout owned)]
                rfl
              · obtain ⟨other, candidateLayout⟩ := valid₁.accepted_typed _ candidate accepted
                have candidateOwner : candidate.1 = owner :=
                  (EventGraph.EventField.binding.inj (candidateLayout.symm.trans bindingLayout)).1
                change EventGraph.pairSwap (ownerHandlePairs who _ _ candidate) = id
                rw [ownerHandlePairs_of_ne (candidateOwner ▸ owned)]
                rfl
      · -- Owned requests in recall certify values both views hold alike.
        intro player recalled recalledMember submission sent
        cases owned : submission.evidence with
        | none | forward => trivial
        | owned fact =>
            change EventGraph.pairSwap (ownerHandlePairs who _ _ fact.handle) fact.raw = fact.raw
            have own := ownedRequestsOwn_history (timeouts := timeouts) trace₁ player recalled
              recalledMember submission
              sent fact owned
            by_cases same : player = who
            · rw [same] at recalledMember own
              obtain ⟨message, emitted, evidence, -⟩ := ownedRequestsEmitted_history (timeouts :=
                timeouts) bounds trace₁
                who recalled recalledMember submission sent
              have carried := evidence fact owned
              have decoded : fact ∈ message.payload.evidence.toList := by
                rw [carried]
                exact List.mem_singleton_self fact
              have firstInput := output_mem_inputs_of_trace (timeouts := timeouts) bounds trace₁ who
                message
                (List.mem_filterMap.mpr ⟨recalled, recalledMember, emitted⟩)
              have firstSound : ((packetEvidence timeouts) leaks).Sound control₁.execution :=
                ((packetEvidence timeouts) leaks).history_sound (initialDistribution setup) horizon
                  scheduler firstRaw
              have firstHolds : fact.Holds control₁.execution.application :=
                firstSound.inputs message firstInput fact decoded
              have mapped := recalledEq ▸ List.mem_map_of_mem
                (f := fun entry : (application setup timeouts leaks).PlayerEntry =>
                  (operationalView setup timeouts leaks entry.beforeView, entry.emitted))
                    recalledMember
              obtain ⟨entry, entryMember, entryEq⟩ := List.mem_map.mp mapped
              have entryEmitted : entry.emitted = some message :=
                (congrArg Prod.snd entryEq).trans emitted
              have secondInput := output_mem_inputs_of_trace (timeouts := timeouts) bounds trace₂
                who message
                (List.mem_filterMap.mpr ⟨entry, entryMember, entryEmitted⟩)
              have secondSound : ((packetEvidence timeouts) leaks).Sound
                  control₂.execution :=
                ((packetEvidence timeouts) leaks).history_sound (initialDistribution setup) horizon
                  scheduler secondRaw
              have secondHolds : fact.Holds control₂.execution.application :=
                secondSound.inputs message secondInput fact decoded
              have handleEq : fact.handle = (who, fact.handle.2) := Prod.ext own rfl
              unfold OpeningFact.Holds at firstHolds secondHolds
              rw [handleEq] at firstHolds secondHolds ⊢
              rw [ownerHandlePairs_of_candidates_eq (firstHolds.trans secondHolds.symm)]
              rfl
            · rw [ownerHandlePairs_of_ne (fun ownerEq => same (own.symm.trans ownerEq))]
              rfl
    · cases secondInfo
  · cases member

end Main

end Vegas
