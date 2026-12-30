module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Policy.ActionBacktranslation
public import Vegas.Compile.Decoding.Prefix
public import Vegas.Game.Ledger.Basic
public import Vegas.Source.Abstract.Omission

@[expose] public section

/-! # Encoding the offered choices

At a decoded view, every offered action encodes at the event whose turn it is, and the player owns
that event (`Vegas.decodeViewPrefix?_offered`). An offered action that omits nothing commits a value
or opens (`Vegas.commitsValue_of_offered`). Such a commitment encodes to a successful binding
(`Vegas.encodeEventAction?_commitsValue`), and an omission to the empty action
(`Vegas.encodeEventAction?_omits`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A source action binds a successful value whenever it is a commitment. -/
def SourceProgram.OwnAction.CommitsValue : OwnAction Player L → Prop
  | .commit _ _ _ choice => ∃ value, choice = some (.success value)
  | .reveal .. => True

/-- A source action binding a successful value encodes, at a binding event, to a
successful binding value. -/
theorem encodeEventAction?_commitsValue :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (event : Fin (eventCount program)) →
    (action : OwnAction Player L) → action.CommitsValue →
    ∀ encoded, encodeEventAction? program event action = some encoded →
    ∀ owner payload (binding : outputLayout program event = .binding owner payload),
      ∃ value : L.Val payload,
        encoded = cast (congrArg EventGraph.EventField.Action binding.symm)
          (some (PublicationResult.success value))
  | _, _, .ret _, event, _, _, _, _ => nomatch event
  | _, _, .sample name fresh law next, event, action, commits, encoded, encodes => by
      cases event using Fin.cases with
      | zero => cases encodes
      | succ tail =>
          exact encodeEventAction?_commitsValue next tail action commits encoded encodes
  | _, _, .commit name owner fresh guard next, event, action, commits, encoded, encodes => by
      cases event using Fin.cases with
      | zero =>
          intro bindingOwner bindingPayload binding
          cases binding
          cases action with
          | reveal => cases encodes
          | commit actionOwner actionName actionPayload choice =>
              obtain ⟨value, rfl⟩ := commits
              simp only [encodeEventAction?, Fin.cases_zero] at encodes
              split_ifs at encodes with ownerEq nameEq payloadEq
              subst payloadEq
              exact ⟨value, (Option.some.inj encodes).symm⟩
      | succ tail =>
          exact encodeEventAction?_commitsValue next tail action commits encoded encodes
  | _, _, .reveal published owner name fresh selected unresolved next, event, action, commits,
      encoded, encodes => by
      cases event using Fin.cases with
      | zero =>
          intro _ _ binding
          cases binding
      | succ tail =>
          exact encodeEventAction?_commitsValue next tail action commits encoded encodes

/-- An action that sends nothing encodes to the empty commitment, or to keeping the value closed. -/
theorem encodeEventAction?_omits {action : OwnAction Player L} (fails : action.sent = none) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (event : Fin (eventCount program)) →
    ∀ encoded, encodeEventAction? program event action = some encoded →
      (∀ owner payload (binding : outputLayout program event = .binding owner payload),
        cast (congrArg EventGraph.EventField.Action binding) encoded = none) ∧
      ∀ payload (publication : outputLayout program event = .publication payload),
        cast (congrArg EventGraph.EventField.Action publication) encoded = false
  | _, _, .ret _, event, _, _ => nomatch event
  | _, _, .sample name fresh law next, event, encoded, encodes => by
      cases event using Fin.cases with
      | zero => cases encodes
      | succ tail => exact encodeEventAction?_omits fails next tail encoded encodes
  | _, _, .commit name owner fresh guard next, event, encoded, encodes => by
      cases event using Fin.cases with
      | zero =>
          refine ⟨fun _ _ binding => ?_, fun _ publication => (by cases publication)⟩
          cases binding
          cases action with
          | reveal => cases encodes
          | commit actionOwner actionName actionPayload choice =>
              cases choice with
              | some => cases fails
              | none =>
                  simp only [encodeEventAction?, Fin.cases_zero] at encodes
                  split_ifs at encodes with ownerEq nameEq payloadEq
                  subst payloadEq
                  exact (Option.some.inj encodes).symm
      | succ tail => exact encodeEventAction?_omits fails next tail encoded encodes
  | _, _, .reveal published owner name fresh selected unresolved next, event, encoded, encodes => by
      cases event using Fin.cases with
      | zero =>
          refine ⟨fun _ _ binding => (by cases binding), fun _ publication => ?_⟩
          cases publication
          cases action with
          | commit => cases encodes
          | reveal actionOwner actionName attempt =>
              cases attempt with
              | true => cases fails
              | false =>
                  simp only [encodeEventAction?, Fin.cases_zero] at encodes
                  split_ifs at encodes with ownerEq nameEq
                  exact (Option.some.inj encodes).symm
      | succ tail => exact encodeEventAction?_omits fails next tail encoded encodes

section View

variable {Field : Type} [DecidableEq Field] {layout : Field → EventGraph.EventField Player L}

/-- Offered actions encode at the decoded rank. The source actor is the
syntactic event owner filtered by the same disqualification status. -/
theorem decodeViewPrefix?_offered {omits : Bool} (who : Player) :
    ∀ (count : Nat) {Γ : SourceCtx Player L} {O : Finset VarId}
      (program : SourceProgram Player L Γ O) (refs : ContextRefs layout Γ)
      (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
      (store : EventGraph.Store layout) (own : List (OwnAction Player L))
      (disqualifications : Disqualifications Player) (view : ProtocolView who program),
      decodeViewPrefix? who program refs outputs count store own disqualifications = some view →
      (∀ action ∈ ProtocolView.offered omits who program view,
        ∃ event : Fin (eventCount program), event.val = count ∧
          (encodeEventAction? program event action).isSome) ∧
      (ProtocolView.actor who program view = some who →
        ∃ event : Fin (eventCount program), event.val = count ∧
          eventOwner? program event = some who) ∧
      (∀ event : Fin (eventCount program), event.val = count →
        ProtocolView.actor who program view =
          match eventOwner? program event with
          | none => none
          | some owner => if owner ∈ disqualifications.disqualified then none else some owner)
  | 0, _, _, .ret _, _, _, _, _, _, _, _ =>
      ⟨fun _ member => member.elim, fun turn => (by cases turn), fun event => Fin.elim0 event⟩
  | 0, _, _, .sample _ _ _ _, _, _, _, _, _, view, decoded => by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      refine ⟨fun _ member => member.elim, fun turn => (by cases turn), fun event named => ?_⟩
      obtain rfl : event = ⟨0, Nat.succ_pos _⟩ := Fin.ext named
      rfl
  | 0, _, _, .commit _ owner _ _ _, _, _, _, _, disqualifications, view, decoded => by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      refine ⟨fun action member => ?_, fun turn => ⟨⟨0, Nat.succ_pos _⟩, rfl, ?_⟩,
        fun event named => ?_⟩
      · obtain ⟨_, _, _, rfl⟩ := member
        exact ⟨⟨0, Nat.succ_pos _⟩, rfl, by simp [encodeEventAction?]⟩
      · change (if owner ∈ disqualifications.disqualified then none else some owner) =
          some who at turn
        split at turn
        · cases turn
        · exact turn
      · obtain rfl : event = ⟨0, Nat.succ_pos _⟩ := Fin.ext named
        rfl
  | 0, _, _, .reveal _ owner _ _ _ _ _, _, _, _, _, disqualifications, view, decoded => by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      refine ⟨fun action member => ?_, fun turn => ⟨⟨0, Nat.succ_pos _⟩, rfl, ?_⟩,
        fun event named => ?_⟩
      · obtain ⟨_, _, rfl⟩ := member
        exact ⟨⟨0, Nat.succ_pos _⟩, rfl, by simp [encodeEventAction?]⟩
      · change (if owner ∈ disqualifications.disqualified then none else some owner) =
          some who at turn
        split at turn
        · cases turn
        · exact turn
      · obtain rfl : event = ⟨0, Nat.succ_pos _⟩ := Fin.ext named
        rfl
  | _ + 1, _, _, .ret _, _, _, _, _, _, _, decoded => by cases decoded
  | count + 1, _, _, .sample _ _ _ next, _, _, _, _, disqualifications, view, decoded => by
      obtain ⟨later, laterDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
      obtain ⟨available, owned, actorEq⟩ :=
        decodeViewPrefix?_offered who count next _ _ _ _ disqualifications later laterDecoded
      refine ⟨fun action member => ?_, fun turn => ?_, fun event named => ?_⟩
      · obtain ⟨event, named, encoded⟩ := available action member
        exact ⟨event.succ, by simp [named], by simpa [encodeEventAction?] using encoded⟩
      · obtain ⟨event, named, ownerEq⟩ := owned turn
        exact ⟨event.succ, by simp [named], by simpa [eventOwner?] using ownerEq⟩
      · cases event using Fin.cases with
        | zero => cases named
        | succ tail =>
            simp only [eventOwner?, Fin.cases_succ]
            exact actorEq tail (by simpa using named)
  | count + 1, _, _, .commit _ _ _ _ next, _, _, _, _, disqualifications, view, decoded => by
      obtain ⟨later, laterDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
      obtain ⟨available, owned, actorEq⟩ :=
        decodeViewPrefix?_offered who count next _ _ _ _ disqualifications later laterDecoded
      refine ⟨fun action member => ?_, fun turn => ?_, fun event named => ?_⟩
      · obtain ⟨event, named, encoded⟩ := available action member
        exact ⟨event.succ, by simp [named], by simpa [encodeEventAction?] using encoded⟩
      · obtain ⟨event, named, ownerEq⟩ := owned turn
        exact ⟨event.succ, by simp [named], by simpa [eventOwner?] using ownerEq⟩
      · cases event using Fin.cases with
        | zero => cases named
        | succ tail =>
            simp only [eventOwner?, Fin.cases_succ]
            exact actorEq tail (by simpa using named)
  | count + 1, _, _, .reveal _ _ _ _ _ _ next, _, _, _, _, disqualifications, view, decoded => by
      obtain ⟨later, laterDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
      obtain ⟨available, owned, actorEq⟩ :=
        decodeViewPrefix?_offered who count next _ _ _ _ disqualifications later laterDecoded
      refine ⟨fun action member => ?_, fun turn => ?_, fun event named => ?_⟩
      · obtain ⟨event, named, encoded⟩ := available action member
        exact ⟨event.succ, by simp [named], by simpa [encodeEventAction?] using encoded⟩
      · obtain ⟨event, named, ownerEq⟩ := owned turn
        exact ⟨event.succ, by simp [named], by simpa [eventOwner?] using ownerEq⟩
      · cases event using Fin.cases with
        | zero => cases named
        | succ tail =>
            simp only [eventOwner?, Fin.cases_succ]
            exact actorEq tail (by simpa using named)

/-- An offered action that omits nothing commits a successful value or attempts the reveal. -/
theorem commitsValue_of_offered {omits : Bool} {who : Player} {action : OwnAction Player L}
    (sends : action.sent ≠ none) : ∀ {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O) (view : ProtocolView who program),
    action ∈ ProtocolView.offered omits who program view →
      action.CommitsValue ∧ ∀ owner name, action ≠ .reveal owner name false
  | _, _, .ret _, _, member => member.elim
  | _, _, .sample _ _ _ next, view, member => by
      cases view with
      | inl _ => exact member.elim
      | inr later => exact commitsValue_of_offered sends next later member
  | _, _, .commit _ _ _ _ next, view, member => by
      cases view with
      | inl _ =>
          obtain ⟨_ | value, _, _, rfl⟩ := member
          · exact (sends rfl).elim
          · exact ⟨⟨value, rfl⟩, fun _ _ same => (by cases same)⟩
      | inr later => exact commitsValue_of_offered sends next later member
  | _, _, .reveal _ _ _ _ _ _ next, view, member => by
      cases view with
      | inl _ =>
          obtain ⟨_ | _, _, rfl⟩ := member
          · exact (sends rfl).elim
          · exact ⟨trivial, fun _ _ same => (by cases same)⟩
      | inr later => exact commitsValue_of_offered sends next later member

end View

section Ledger

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

/-- The view of a decoded point is the view decoded at its rank. -/
private theorem decodeViewPrefix?_rank (who : Player)
    (execution : (application setup deadlines leaks).Execution) (rank : Nat)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank execution.application.config = some point) :
    decodeViewPrefix? who setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program)) (outputRef setup.program)
      rank (setup.programOrderGraph.playerStore who execution.application.config.store)
      (decodeCompletions setup.program
        ((setup.programOrderGraph.ownCompletions who execution.application.config.history)))
      execution.application.config.disqualifications =
      some (ProtocolState.observe who setup.program point) := by
  refine (decodeViewPrefix?_playerStore (graph := setup.programOrderGraph) who rank setup.program _
    _ _
    _ _).trans ?_
  exact decodeViewPrefix?_eq_observe who rank setup.program _ [] _ _ _ _ _ point decoded

/-- At a player's turn, every offered action encodes at the open event. -/
theorem encodeEventAction?_isSome_of_offered {omits : Bool} (who : Player)
    (execution : (application setup deadlines leaks).Execution) (rank : Nat)
    (ordered : execution.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank execution.application.config = some point)
    (event : setup.programOrderGraph.EventId)
    (turn : execution.application.publicView.ownTurn? who = some event)
    (action : OwnAction Player L)
    (offered : action ∈ ProtocolView.offered omits who setup.program
      (ProtocolState.observe who setup.program point)) :
    (encodeEventAction? setup.program event action).isSome := by
  have ready : execution.application.config.cut.Ready event :=
    (execution.application.publicView_eventReady event).mp
      (PublicView.ownTurn?_spec _ who event turn).1
  have atRank : event.val = rank :=
    (show execution.application.config.cut.IsPrefix event.val from
      ⟨event.isLt.le, fun other =>
        execution.application.config.cut.mem_completed_iff_lt_of_ready ready⟩).unique ordered
  obtain ⟨available, _, _⟩ := decodeViewPrefix?_offered who rank setup.program _ _ _ _
    execution.application.config.disqualifications _
    (decodeViewPrefix?_rank (deadlines := deadlines) who execution rank point decoded)
  obtain ⟨site, named, encoded⟩ := available action offered
  obtain rfl : site = event := Fin.ext (named.trans atRank.symm)
  exact encoded

end Ledger

end Vegas
