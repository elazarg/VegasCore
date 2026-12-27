module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.View.ShownAction

@[expose] public section

/-! # What including a packet shows

The ledger handles an included packet. `Vegas.handle_playerView_congr` says when two states that
look the same to a player still look the same after handling the same packet. Commitments and
packets that no event accepts give nothing away. An opening does, but only the value that it
opens, so the two states have to hold the same commitment there.
-/

noncomputable section

namespace Vegas

open EventGraph EventGraphRuntime Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}

/-- An authentic opening of the same stored value has the same public and
focal private effect, including disqualification control. -/
theorem handle_opening_playerView_congr
    {event : graph.EventId} {owner : Player} {payload : L.Ty}
    {binding : FieldRef graph.layout (.binding owner payload)}
    {checks : List (GuardCheck graph.layout payload)}
    {outputEq : graph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventCode graph.layout) outputEq)
      (graph.nodes event) = .resolve owner payload binding checks}
    (node : nodeView graph event =
      .resolve owner payload binding checks outputEq codeEq)
    (left right : State graph) (focal : Player)
    (views : left.playerView focal = right.playerView focal)
    (leftReady : left.config.cut.Ready event) (rightReady : right.config.cut.Ready event)
    (leftInvariant : left.BindingInvariant) (rightInvariant : right.BindingInvariant)
    (value : L.Val payload)
    (leftStored : binding.get? left.config.store = some (.success value))
    (rightStored : binding.get? right.config.store = some (.success value))
    (id : MessageId Player) (candidate : Handle graph) (raw : Raw L) :
    (handle timeouts left ⟨id, .opening event candidate raw⟩).map
        (fun state => state.playerView focal) =
      (handle timeouts right ⟨id, .opening event candidate raw⟩).map
        (fun state => state.playerView focal) := by
  classical
  have publics := congrArg PlayerView.publicView views
  have accepted : left.accepted = right.accepted := congrArg PublicView.accepted publics
  have status : left.config.disqualified = right.config.disqualified :=
    congrArg (fun view : PublicView graph => view.observation.disqualified) publics
  have clocks : left.clock = right.clock := congrArg PublicView.clock publics
  have activations : left.activatedAt = right.activatedAt := congrArg PublicView.activatedAt publics
  by_cases inactive : id.1 ∈ left.config.disqualified
  · simp only [handle, Message.sender, inactive, ← status, ite_true, Option.map_none]
  have rightActive : id.1 ∉ right.config.disqualified := by rwa [← status]
  by_cases timely : left.WithinDeadline timeouts event
  · have rightTimely : right.WithinDeadline timeouts event := by
      unfold State.WithinDeadline at timely ⊢
      rw [← activations, ← clocks]
      exact timely
    by_cases sender : id.1 = owner
    · by_cases handleOwner : candidate.1 = owner
      · by_cases associated : left.accepted binding.field = some candidate
        · have rightAssociated : right.accepted binding.field = some candidate := by
            rwa [← accepted]
          obtain ⟨leftHandle, leftAccepted, _leftOwner, leftLookup⟩ :=
            leftInvariant.success_provenance binding value leftStored
          have leftHandleEq : leftHandle = candidate :=
            Option.some.inj (leftAccepted.symm.trans associated)
          subst leftHandle
          obtain ⟨rightHandle, rightAccepted, _rightOwner, rightLookup⟩ :=
            rightInvariant.success_provenance binding value rightStored
          have rightHandleEq : rightHandle = candidate :=
            Option.some.inj (rightAccepted.symm.trans rightAssociated)
          subst rightHandle
          by_cases sameRaw : raw = ⟨payload, value⟩
          · subst raw
            have stores : graph.publicStore left.config.store =
                graph.publicStore right.config.store :=
              congrArg (fun view : PublicView graph =>
                view.observation.store) publics
            have resolved : EventCode.resolveOutput? binding checks true left.config.store =
                EventCode.resolveOutput? binding checks true right.config.store := by
              unfold EventCode.resolveOutput?
              rw [leftStored, rightStored]
              simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
              rw [← GuardCheck.allAccepted?_publicStore checks left.config.store,
                ← GuardCheck.allAccepted?_publicStore checks right.config.store, stores]
            have available : (EventCode.resolveOutput? binding checks true
                left.config.store).isSome = true := by
              apply EventCode.resolveOutput?_isSome
              intro field read
              apply left.config.read_available leftReady
              rw [← EventCode.readFields_cast outputEq
                (graph.nodes event), codeEq]
              exact read
            obtain ⟨result, evaluated⟩ := Option.isSome_iff_exists.mp available
            rw [handle_opening_eq timeouts left id event candidate
                owner payload binding checks outputEq codeEq node leftReady timely inactive
                sender handleOwner associated value leftLookup leftStored result evaluated,
              handle_opening_eq timeouts right id event candidate
                owner payload binding checks outputEq codeEq node rightReady rightTimely
                rightActive sender handleOwner rightAssociated value rightLookup rightStored
                result (resolved ▸ evaluated)]
            simp only [Option.map_some]
            apply congrArg some
            apply State.complete_playerView_congr left right focal publics
              (left.playerView_observation_eq right focal views)
              (congrArg PlayerView.candidates views)
              event leftReady rightReady _ _ _ _ (fun _ => rfl) (fun _ => rfl)
            rw [left.config.completion_newlyDisqualified_of_code event outputEq
              (.resolve owner payload binding checks) codeEq,
              right.config.completion_newlyDisqualified_of_code event outputEq
                (.resolve owner payload binding checks) codeEq, status]
          · have leftFalse : left.candidates.verify candidate raw = false := by
              apply Bool.eq_false_of_not_eq_true
              intro valid
              have lookup := (CommitmentCandidates.verify_eq_true_iff _ _ _).mp valid
              rw [leftLookup] at lookup
              exact sameRaw (CommitmentCandidate.openable.inj lookup).symm
            have rightFalse : right.candidates.verify candidate raw = false := by
              apply Bool.eq_false_of_not_eq_true
              intro valid
              have lookup := (CommitmentCandidates.verify_eq_true_iff _ _ _).mp valid
              rw [rightLookup] at lookup
              exact sameRaw (CommitmentCandidate.openable.inj lookup).symm
            simp [handle, Message.sender, leftReady, rightReady, timely, rightTimely, node,
              sender, handleOwner, associated, rightAssociated, leftFalse, rightFalse]
        · have rightUnassociated : right.accepted binding.field ≠ some candidate := by
            rwa [← accepted]
          simp [handle, Message.sender, leftReady, rightReady, timely, rightTimely, node,
            sender, handleOwner, associated, rightUnassociated]
      · simp [handle, Message.sender, leftReady, rightReady, timely, rightTimely, node,
          sender, handleOwner]
    · simp [handle, Message.sender, inactive, rightActive, leftReady, rightReady,
        timely, rightTimely, node, sender]
  · have rightLate : ¬ right.WithinDeadline timeouts event := by
      unfold State.WithinDeadline at timely ⊢
      rw [← activations, ← clocks]
      exact timely
    simp [handle, Message.sender, inactive, rightActive, leftReady, rightReady, timely, rightLate]

/-- An opening of a reveal whose binding stores no successful value is rejected. -/
theorem handle_opening_eq_none_of_not_success
    (state : State graph) (id : MessageId Player) (event : graph.EventId)
    (candidate : Handle graph) (raw : Raw L) {owner : Player} {payload : L.Ty}
    {binding : FieldRef graph.layout (.binding owner payload)}
    {checks : List (GuardCheck graph.layout payload)}
    {outputEq : graph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks}
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (failed : ∀ value, binding.get? state.config.store ≠ some (.success value)) :
    handle timeouts state ⟨id, .opening event candidate raw⟩ = none := by
  simp only [handle, node, failed, dite_false]
  split_ifs <;> first | rfl | (split <;> rfl)

/-- An opening of a reveal sent by anyone but its owner is rejected. -/
theorem handle_opening_eq_none_of_sender_ne
    (state : State graph) (id : MessageId Player) (event : graph.EventId)
    (candidate : Handle graph) (raw : Raw L) {owner : Player} {payload : L.Ty}
    {binding : FieldRef graph.layout (.binding owner payload)}
    {checks : List (GuardCheck graph.layout payload)}
    {outputEq : graph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks}
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (other : (⟨id, .opening event candidate raw⟩ : Message Player (Payload graph)).sender ≠ owner) :
    handle timeouts state ⟨id, .opening event candidate raw⟩ = none := by
  simp only [handle, node, other, dite_false]
  split_ifs <;> rfl

/-- An opening of a reveal that is not ready is rejected. -/
theorem handle_opening_eq_none_of_not_ready
    (state : State graph) (id : MessageId Player) (event : graph.EventId)
    (candidate : Handle graph) (raw : Raw L) (pending : ¬ state.config.cut.Ready event) :
    handle timeouts state ⟨id, .opening event candidate raw⟩ = none := by
  simp [handle, pending]

/-- Two states that look the same to `who` still do after handling the same packet, if they show
the same whenever a player other than `who` opens its commitment at a ready reveal. -/
theorem handle_playerView_congr (left right : State graph) (who : Player)
    (views : left.playerView who = right.playerView who)
    (leftInvariant : left.BindingInvariant) (rightInvariant : right.BindingInvariant)
    (message : Message Player (Payload graph))
    (opened : ∀ event candidate raw, message.payload = .opening event candidate raw →
      graph.actor? event = some message.sender → message.sender ≠ who →
      left.config.cut.Ready event → ∀ action, shownAction left.config.store event action =
        shownAction right.config.store event action) :
    (handle timeouts left message).map (fun state => state.playerView who) =
      (handle timeouts right message).map (fun state => state.playerView who) := by
  classical
  obtain ⟨id, packet⟩ := message
  have cuts := cut_eq_of_publicView_eq (congrArg PlayerView.publicView views)
  cases packet with
  | malformed raw => simp [handle]
  | commitment named candidate =>
      exact handle_commitment_playerView_congr _ left right who id named candidate views
  | opening named candidate raw =>
      by_cases ready : left.config.cut.Ready named
      swap
      · rw [handle_opening_eq_none_of_not_ready left id named candidate raw ready,
          handle_opening_eq_none_of_not_ready right id named candidate raw (by rwa [← cuts])]
      have rightReady : right.config.cut.Ready named := by rwa [← cuts]
      cases node : nodeView graph named with
      | bind owner payload outputEq codeEq => simp [handle, node]
      | sample payload law outputEq codeEq => simp [handle, node]
      | resolve owner payload binding checks outputEq codeEq =>
          by_cases sent : (⟨id, .opening named candidate raw⟩ :
              Message Player (Payload graph)).sender = owner
          swap
          · rw [handle_opening_eq_none_of_sender_ne left id named candidate raw node sent,
              handle_opening_eq_none_of_sender_ne right id named candidate raw node sent]
          have shown : ∀ action, shownAction left.config.store named action =
              shownAction right.config.store named action := by
            by_cases own : owner = who
            · subst own
              have observations := State.playerView_observation_eq left right owner views
              exact shownAction_congr_of_stored node
                ((binding.get?_playerStore owner left.config.store rfl).symm.trans
                  ((congrArg (fun observation : graph.PlayerObservation owner =>
                    binding.get? observation.store) observations).trans
                    (binding.get?_playerStore owner right.config.store rfl)))
            · exact opened named candidate raw rfl
                (sent ▸ nodeView_resolve_actor outputEq codeEq) (sent ▸ own) ready
          by_cases successful : ∃ value, binding.get? left.config.store = some (.success value)
          · obtain ⟨value, leftStored⟩ := successful
            exact handle_opening_playerView_congr node left right who views ready rightReady
              leftInvariant rightInvariant value leftStored
              (stored_of_shownAction node shown leftStored) id candidate raw
          · push Not at successful
            rw [handle_opening_eq_none_of_not_success left id named candidate raw node successful,
              handle_opening_eq_none_of_not_success right id named candidate raw node
                (fun value stored => successful value
                  (stored_of_shownAction node (fun action => (shown action).symm) stored))]

end Vegas
