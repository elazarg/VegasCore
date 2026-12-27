module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Response.EvidenceNormalization
public import Vegas.Ledger.Execution.AcceptedOutput

@[expose] public section

/-! # What a player has seen is fixed by its record and its values

A player `who` compares two states of the application in which it has the same values and its
handles have the same meanings. Take an earlier state of each, with the same public view, by
which the player had sent the same packets (`Vegas.OwnerEarlier`). Then the player saw the
same at both (`Vegas.playerView_eq_of_settled`). A stored value stays, a used handle keeps its
meaning, and a completed event of the player records the stored value or a disclosure, if
nothing of the player has failed (`Vegas.OwnerSettled`).

A response is recorded with the packet that it emitted (`Vegas.RecordedResponse`). So equal
packets come from equal responses (`Vegas.RecordedResponse.action_eq`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}

section States

variable (who : Player)

/-- A field is private to `who`: `who` sees it and it is not public. -/
def PrivateTo (field : setup.informationGraph.Field) : Prop :=
  setup.informationGraph.fieldVisibleTo who field ∧ ¬ setup.informationGraph.fieldPublic field

variable {who} in
/-- A binding field of `who` is private to `who`. -/
theorem privateTo_of_binding {field : setup.informationGraph.Field} {payload : L.Ty}
    (layoutEq : setup.informationGraph.layout field = .binding who payload) :
    PrivateTo who field := by
  refine ⟨?_, ?_⟩
  · unfold EventGraph.fieldVisibleTo
    rw [layoutEq]
    rfl
  · unfold EventGraph.fieldPublic
    rw [layoutEq]
    exact id

/-- The prepared slots of `who` named by commitments among some packets. -/
def NamedSlot (packets : List (Message Player (WitnessedPacket setup.informationGraph)))
    (serial : Nat) : Prop :=
  ∃ message ∈ packets, ∃ event,
    message.payload.call = .commitment event (who, .prepared serial)

variable (setup) in
/-- Every initial handle carries the meaning of its input. -/
def InitialCandidates (state : EventGraphRuntime.State setup.informationGraph) : Prop :=
  ∀ player input, state.candidates.lookup (player, .initial input) =
    State.candidateOfValue player (setup.informationGraph.inputLayout input)
      (state.config.inputs input)

variable (setup) in
/-- An application state grows into another: stored fields stay stored, fixed
meanings stay, and the history only grows. -/
def StateGrows (before after : EventGraphRuntime.State setup.informationGraph) : Prop :=
  KeepsStore before after ∧ KeepsFixedCandidates before after ∧
    before.config.history <+: after.config.history

theorem StateGrows.refl (state : EventGraphRuntime.State setup.informationGraph) :
    StateGrows setup state state :=
  ⟨fun _ _ stored => stored, fun _ _ => rfl, List.prefix_refl _⟩

theorem StateGrows.trans {first second third : EventGraphRuntime.State setup.informationGraph}
    (left : StateGrows setup first second) (right : StateGrows setup second third) :
    StateGrows setup first third := by
  refine ⟨fun field value stored => right.1 field value (left.1 field value stored),
    fun handle fixed => ?_, left.2.2.trans right.2.2⟩
  have middle := left.2.1 handle fixed
  rw [right.2.1 handle (by rw [middle]; exact fixed), middle]

/-- **An earlier state**, by which `who` had sent some packets: the later state has grown from
it, and there exactly the slots that the packets do not name were fresh. -/
structure OwnerEarlier (packets : List (Message Player (WitnessedPacket setup.informationGraph)))
    (before current : EventGraphRuntime.State setup.informationGraph) : Prop where
  grows : StateGrows setup before current
  fresh : ∀ serial, before.candidates.lookup (who, .prepared serial) = .fresh ↔
    ¬ NamedSlot who packets serial
  initial : InitialCandidates setup before

/-- **A settled state of `who`.** No field private to `who` stores a failure, every completed
binding stores the value its action binds, and every completed reveal of `who` disclosed. -/
structure OwnerSettled (state : EventGraphRuntime.State setup.informationGraph) : Prop where
  noFailure : ∀ field, PrivateTo who field → ∀ value, state.config.store field = some value →
    ¬ (setup.informationGraph.layout field).IsFailure value
  bindAction : ∀ completion ∈ state.config.history, ∀ owner payload
    (outputEq : setup.informationGraph.outputLayout completion.event = .binding owner payload),
    cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
        (setup.informationGraph.nodes completion.event) = .bind owner payload →
      state.config.outputs completion.event = some (cast (congrArg EventGraph.EventField.Value
        outputEq.symm) ((completion.decision.bind fun action =>
          cast (congrArg EventGraph.EventField.Action outputEq) action).getD .failure))
  disclosed : ∀ completion ∈ state.config.history,
    setup.informationGraph.actor? completion.event = some who → ∀ payload
    (outputEq : setup.informationGraph.outputLayout completion.event = .publication payload),
      completion.decision.map (cast (congrArg EventGraph.EventField.Action outputEq)) = some true

omit [IExpr.ResultTypes L] in
/-- What a player's initial handle means depends only on what the player sees. -/
theorem candidateOfValue_congr (kind : EventGraph.EventField Player L) (left right : kind.Value)
    (same : kind.VisibleTo who → left = right) :
    State.candidateOfValue who kind left = State.candidateOfValue who kind right := by
  cases kind with
  | publicData | publication | privateInput => rfl
  | binding owner payload =>
      by_cases owned : owner = who
      · rw [same owned]
      · simp only [State.candidateOfValue, owned, ↓reduceIte]

variable {who} {state first second before after : EventGraphRuntime.State setup.informationGraph}

private theorem OwnerSettled.binding_decision (settled : OwnerSettled who state)
    (record : setup.informationGraph.Completion) (member : record ∈ state.config.history)
    (payload : L.Ty)
    (outputEq : setup.informationGraph.outputLayout record.event = .binding who payload)
    (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes record.event) = .bind who payload) :
    ∃ value, record.decision = some (cast (congrArg EventGraph.EventField.Action outputEq.symm)
      (some (.success value))) ∧ state.config.outputs record.event =
        some (cast (congrArg EventGraph.EventField.Value outputEq.symm) (.success value)) := by
  have output := settled.bindAction record member who payload outputEq codeEq
  have noFailure := settled.noFailure (.inr record.event) (privateTo_of_binding outputEq) _ output
  have general : ∀ kind : EventGraph.EventField Player L,
      ∀ same : kind = .binding who payload, kind.IsFailure
        (cast (congrArg EventGraph.EventField.Value same.symm) .failure) := by
    rintro _ rfl
    rfl
  have notFailure : (record.decision.bind fun action =>
      cast (congrArg EventGraph.EventField.Action outputEq) action).getD .failure ≠ .failure := by
    intro failed
    apply noFailure
    rw [failed]
    exact general _ outputEq
  cases chosen : record.decision.bind (fun action =>
      cast (congrArg EventGraph.EventField.Action outputEq) action) with
  | none => exact (notFailure (by rw [chosen]; rfl)).elim
  | some result =>
      cases result with
      | failure => exact (notFailure (by rw [chosen]; rfl)).elim
      | success value =>
          obtain ⟨action, selected, typed⟩ := Option.bind_eq_some_iff.mp chosen
          refine ⟨value, ?_, ?_⟩
          · rw [selected]
            congr 1
            rw [← typed]
            simp
          · simpa only [chosen, Option.getD_some] using output

private theorem OwnerSettled.decision_isSome (settled : OwnerSettled who state)
    (record : setup.informationGraph.Completion) (member : record ∈ state.config.history)
    (owned : setup.informationGraph.actor? record.event = some who) :
    record.decision.isSome := by
  cases view : nodeView setup.informationGraph record.event with
  | sample payload law outputEq codeEq =>
      rw [nodeView_sample_actor outputEq codeEq] at owned
      cases owned
  | bind owner payload outputEq codeEq =>
      cases Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
      obtain ⟨value, selected, _⟩ := settled.binding_decision record member payload outputEq codeEq
      rw [selected]
      rfl
  | resolve owner payload binding checks outputEq codeEq =>
      have selected := settled.disclosed record member owned payload outputEq
      cases absent : record.decision with
      | none => simp [absent] at selected
      | some action => rfl

/-- Two own completions of the same event are equal if the player's values are. -/
private theorem OwnerSettled.completion_eq (settled : OwnerSettled who first)
    (settled' : OwnerSettled who second)
    (store : ∀ field, setup.informationGraph.fieldVisibleTo who field →
      first.config.store field = second.config.store field)
    {left right : setup.informationGraph.Completion} (member : left ∈ first.config.history)
    (member' : right ∈ second.config.history) (same : left.publicEvent = right.publicEvent)
    (own : setup.informationGraph.actor? left.event = some who) : left = right := by
  rcases left with ⟨event, decision, default⟩
  rcases right with ⟨event', decision', default'⟩
  obtain ⟨rfl, rfl⟩ : event = event' ∧ default = default' := Prod.mk.inj same
  suffices decision = decision' by rw [this]
  cases view : nodeView setup.informationGraph event with
  | bind owner payload outputEq codeEq =>
      obtain rfl : owner = who :=
        Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans own)
      obtain ⟨value, chosen, stored⟩ := settled.binding_decision _ member payload outputEq codeEq
      obtain ⟨value', chosen', stored'⟩ :=
        settled'.binding_decision _ member' payload outputEq codeEq
      have values := stored.symm.trans
        ((store (.inr event) (privateTo_of_binding (field := .inr event) outputEq).1).trans stored')
      obtain rfl := PublicationResult.success.inj ((cast_inj _).mp (Option.some.inj values))
      exact chosen.trans chosen'.symm
  | resolve owner payload binding checks outputEq codeEq =>
      exact Option.map_injective (fun _ _ same => (cast_inj _).mp same)
        ((settled.disclosed _ member own payload outputEq).trans
          (settled'.disclosed _ member' own payload outputEq).symm)
  | sample payload law outputEq codeEq =>
      rw [nodeView_sample_actor outputEq codeEq] at own
      cases own

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem filter_eq_of_keys {α β : Type} (test : α → Bool) (key : α → β) :
    ∀ left right : List α, left.map key = right.map key →
      (∀ x ∈ left, ∀ y ∈ right, key x = key y → test x = test y) →
      (∀ x ∈ left, ∀ y ∈ right, key x = key y → test x = true → x = y) →
      left.filter test = right.filter test
  | [], [], _, _, _ => rfl
  | [], _ :: _, keys, _, _ => by cases keys
  | _ :: _, [], keys, _, _ => by cases keys
  | x :: xs, y :: ys, keys, sameTest, same => by
      obtain ⟨head, tail⟩ := List.cons.inj keys
      have rest := filter_eq_of_keys test key xs ys tail
        (fun a member b other => sameTest a (.tail _ member) b (.tail _ other))
        (fun a member b other => same a (.tail _ member) b (.tail _ other))
      have test_ := sameTest x (.head _) y (.head _) head
      cases passes : test x with
      | false =>
          rw [List.filter_cons_of_neg (by simp [passes]),
            List.filter_cons_of_neg (by simp [← test_, passes]), rest]
      | true =>
          rw [List.filter_cons_of_pos passes, List.filter_cons_of_pos (test_ ▸ passes), rest,
            same x (.head _) y (.head _) head passes]

/-- **The player saw the same** at two earlier states with the same public view, if it had
sent the same packets, and if it ends with the same values and the same meanings. -/
theorem playerView_eq_of_settled {packets : List (Message Player (WitnessedPacket
      setup.informationGraph))}
    (settled : OwnerSettled who first) (settled' : OwnerSettled who second)
    (store : ∀ field, setup.informationGraph.fieldVisibleTo who field →
      first.config.store field = second.config.store field)
    (candidates : ∀ slot, first.candidates.lookup (who, slot) =
      second.candidates.lookup (who, slot))
    (earlier : OwnerEarlier who packets before first)
    (earlier' : OwnerEarlier who packets after second)
    (publicEq : before.publicView = after.publicView) :
    before.playerView who = after.playerView who := by
  have orders : before.config.history.map EventCompletion.event =
      after.config.history.map EventCompletion.event :=
    congrArg (fun view : PublicView setup.informationGraph => view.observation.completionOrder)
      publicEq
  have disqualifications : before.config.disqualifications = after.config.disqualifications :=
    congrArg (fun view : PublicView setup.informationGraph => view.observation.disqualifications)
      publicEq
  have keys : before.config.history.map EventCompletion.publicEvent =
      after.config.history.map EventCompletion.publicEvent := by
    have events := congrArg (fun disqualifications => disqualifications.events.reverse)
        disqualifications
    change (before.config.history.map EventCompletion.newlyDisqualified).reverse.reverse =
      (after.config.history.map EventCompletion.newlyDisqualified).reverse.reverse at events
    simp only [List.reverse_reverse] at events
    change before.config.history.map (fun x => (x.event, x.newlyDisqualified)) =
      after.config.history.map (fun x => (x.event, x.newlyDisqualified))
    rw [← List.zip_map', ← List.zip_map', orders, events]
  have inputs : ∀ input, setup.informationGraph.fieldVisibleTo who (.inl input) →
      before.config.inputs input = after.config.inputs input := fun input visible =>
    Option.some.inj ((earlier.grows.1 (.inl input) _ rfl).symm.trans
      ((store (.inl input) visible).trans (earlier'.grows.1 (.inl input) _ rfl)))
  have stores : setup.informationGraph.playerStore who before.config.store =
      setup.informationGraph.playerStore who after.config.store := by
    funext field
    by_cases visible : setup.informationGraph.fieldVisibleTo who field
    · rw [EventGraph.playerStore_of_visible _ _ _ _ visible,
        EventGraph.playerStore_of_visible _ _ _ _ visible]
      cases field with
      | inl input => exact congrArg some (inputs input visible)
      | inr event =>
          have present : (before.config.outputs event).isSome =
              (after.config.outputs event).isSome := by
            rw [Bool.eq_iff_iff, before.config.output_available, after.config.output_available,
              ← before.config.history_exact, ← after.config.history_exact, orders]
          change before.config.outputs event = after.config.outputs event
          cases left : before.config.outputs event with
          | none =>
              rw [left] at present
              exact (Option.not_isSome_iff_eq_none.mp (by simp [← present])).symm
          | some value =>
              obtain ⟨value', right⟩ := Option.isSome_iff_exists.mp
                (present.symm.trans (congrArg Option.isSome left))
              rw [right]
              exact (earlier.grows.1 (.inr event) value left).symm.trans
                ((store (.inr event) visible).trans (earlier'.grows.1 (.inr event) value' right))
    · rw [EventGraph.playerStore_of_hidden _ _ _ _ visible,
        EventGraph.playerStore_of_hidden _ _ _ _ visible]
  have own : setup.informationGraph.ownCompletions who before.config.history =
      setup.informationGraph.ownCompletions who after.config.history := by
    refine filter_eq_of_keys _ EventCompletion.publicEvent _ _ keys ?_ ?_
    · intro left member right member' same
      have events : left.event = right.event := congrArg Prod.fst same
      by_cases owned : setup.informationGraph.actor? left.event = some who
      · have here := settled.decision_isSome left (earlier.grows.2.2.subset member) owned
        have there := settled'.decision_isSome right (earlier'.grows.2.2.subset member')
          (events ▸ owned)
        simp [owned, ← events, here, there]
      · simp [owned, ← events]
    · intro left member right member' same owned
      exact settled.completion_eq settled' store (earlier.grows.2.2.subset member)
        (earlier'.grows.2.2.subset member') same (of_decide_eq_true owned).1
  have meanings : ∀ slot, before.candidates.lookup (who, slot) =
      after.candidates.lookup (who, slot) := by
    rintro (input | serial)
    · rw [earlier.initial, earlier'.initial]
      exact candidateOfValue_congr who _ _ _ (inputs input)
    · by_cases fresh : before.candidates.lookup (who, .prepared serial) = .fresh
      · exact fresh.trans ((earlier'.fresh serial).mpr ((earlier.fresh serial).mp fresh)).symm
      · have fresh' : after.candidates.lookup (who, .prepared serial) ≠ .fresh := fun fresh' =>
          fresh ((earlier.fresh serial).mpr ((earlier'.fresh serial).mp fresh'))
        exact (earlier.grows.2.1 _ fresh).symm.trans
          ((candidates _).trans (earlier'.grows.2.1 _ fresh'))
  unfold State.playerView
  congr 1
  · exact EventPlayerObservation.ext orders stores own disqualifications
  · exact funext meanings

end States

section Responses

variable {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
variable (who : Player)

/-- **A recorded preparation.** A commitment names a prepared handle of `who`
whose meaning is the supplied value, or unopenable without one; any other call
supplies no value. -/
def PreparationRecorded (state : EventGraphRuntime.State setup.informationGraph)
    (call : Submission setup.informationGraph) : Prop :=
  match call.packet with
  | .commitment _ handle => ∃ serial, handle = (who, .prepared serial) ∧
      state.candidates.lookup handle = call.opening.elim .unopenable .openable
  | .opening .. | .malformed _ => call.opening = none

/-- **A recorded response.** Silence emits nothing; a transmission emits an
envelope carrying its call, its evidence request is the canonical request of the
emitted evidence among the known packets, and its preparation is recorded. -/
def RecordedResponse (state : EventGraphRuntime.State setup.informationGraph)
    (known : List (Message Player (WitnessedPacket setup.informationGraph)))
    (entry : (application setup timeouts leaks).PlayerEntry) : Prop :=
  match entry.action.transmission with
  | none => entry.emitted = none
  | some submission => ∃ message, entry.emitted = some message ∧
      message.payload.call = submission.call.packet ∧
      submission.evidence = EvidenceRequest.canonical known message.payload.evidence ∧
      PreparationRecorded who state submission.call

variable {who} in
/-- **Equal packets come from equal responses**, if the handles of the player end with equal
meanings. -/
theorem RecordedResponse.action_eq {first second : EventGraphRuntime.State setup.informationGraph}
    (candidates : ∀ slot, first.candidates.lookup (who, slot) =
      second.candidates.lookup (who, slot))
    {known : List (Message Player (WitnessedPacket setup.informationGraph))}
    {left right : (application setup timeouts leaks).PlayerEntry}
    (recorded : RecordedResponse (timeouts := timeouts) who first known left)
    (recorded' : RecordedResponse (timeouts := timeouts) who second known right)
    (emitted : left.emitted = right.emitted) : left.action = right.action := by
  rcases left with ⟨_, ⟨transmission⟩, packet⟩
  rcases right with ⟨_, ⟨transmission'⟩, packet'⟩
  change packet = packet' at emitted
  subst emitted
  cases transmission with
  | none =>
      cases transmission' with
      | none => rfl
      | some _ =>
          obtain ⟨message, sent, _⟩ := recorded'
          cases (show packet = none from recorded).symm.trans sent
  | some submission =>
      obtain ⟨message, sent, call, evidence, prepared⟩ := recorded
      cases transmission' with
      | none => cases (show packet = none from recorded').symm.trans sent
      | some submission' =>
          obtain ⟨message', sent', call', evidence', prepared'⟩ := recorded'
          obtain rfl : message = message' := Option.some.inj
            ((show packet = some message from sent).symm.trans sent')
          rcases submission with ⟨⟨call_, opening⟩, request⟩
          rcases submission' with ⟨⟨call'_, opening'⟩, request'⟩
          obtain rfl : call_ = call'_ := call.symm.trans call'
          obtain rfl : request = request' := evidence.trans evidence'.symm
          suffices opening = opening' by rw [this]
          cases call_ with
          | commitment event handle =>
              obtain ⟨serial, rfl, meaning⟩ := prepared
              obtain ⟨_, _, meaning'⟩ := prepared'
              have same : opening.elim .unopenable .openable =
                  opening'.elim .unopenable CommitmentCandidate.openable :=
                meaning.symm.trans ((candidates (.prepared serial)).trans meaning')
              cases opening <;> cases opening' <;> cases same <;> rfl
          | opening | malformed =>
              exact (show opening = none from prepared).trans
                (show opening' = none from prepared').symm

end Responses

end Vegas
