module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.GuardPrediction
public import Vegas.Source.Protocol.SetupRecall
public import GameTheoryExtensions.Protocol.MenuRestriction

@[expose] public section

/-! # The abstract game

The abstract game of a program is the game that the designer analyzes. At an
owner's commit it offers only the values the guard is predicted to accept from
the owner's observation (`Vegas.SourceGuard.predicts`); at an owner's reveal it
offers only the attempt.

In the *game with omissions* a player may also omit what it is asked to do: commit to nothing,
or withhold the opening. Everything that the two games share is stated for both at once: the
parameter `omits` of `Vegas.SourceProgram.Setup.offeredProtocol` and
`Vegas.SourceProgram.Setup.offeredModel` says whether players may omit an action.

The menus are restrictions of the source menus under the value rule, so the model is a menu
restriction of the game with disqualification and embeds into it
(`Vegas.SourceProgram.Setup.offeredRestriction`).

The definitions are total: where no value is predicted to be accepted, a player can only omit the
commitment, even if players may not omit actions. A well-formed setup
(`Vegas.SourceProgram.Setup.WellFormed`) never reaches such a commit: every
guard is satisfiable at every commit the abstract game reaches, given its
author's observation, and the initial law binds a value in every commitment
variable.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Values

variable {Γ : SourceCtx Player L} {owner : Player} {name : VarId} {payload : L.Ty}

/-- The values a guard is predicted to accept, judged from `who`'s observation;
every value when `who` does not own the commitment. -/
def predictedValues (who : Player) (guard : SourceGuard L Γ owner name payload)
    (observation : SourceObservation L who Γ) : Set (L.Val payload) :=
  {value | ∀ same : owner = who, guard.predicts (same ▸ observation) value = true}

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- At the owner's own observation, the predicted values are those the guard is
predicted to accept. -/
theorem mem_predictedValues_self (guard : SourceGuard L Γ owner name payload)
    (observation : SourceObservation L owner Γ) (value : L.Val payload) :
    value ∈ predictedValues owner guard observation ↔ guard.predicts observation value = true :=
  ⟨fun predicted => predicted rfl, fun accepted same => by cases same; exact accepted⟩

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- If the guard is predicted to accept some value, then there is a predicted value. -/
theorem predictedValues_ne_empty {guard : SourceGuard L Γ owner name payload}
    {observation : SourceObservation L owner Γ}
    (satisfiable : ∃ value, guard.predicts observation value = true) :
    predictedValues owner guard observation ≠ ∅ :=
  let ⟨value, accepted⟩ := satisfiable
  Set.ne_empty_iff_nonempty.mpr ⟨value, (mem_predictedValues_self guard observation _).mpr accepted⟩

end Values

/-- Every guard is satisfiable at every commit the abstract game reaches from a
configuration: some value is predicted to be accepted from the author's
observation. Reachability follows chance support, predicted values at commits
and opening at reveals. -/
def GuardsSatisfiableFrom : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    SourceProgram Player L Γ O → Config Player L Γ → Prop
  | _, _, .ret _, _ => True
  | _, _, .sample name _ law next, config =>
      ∀ value ∈ (L.evalDist law (sourcePublicEnv config.state)).support,
        GuardsSatisfiableFrom next (sampleSuccessor name config value)
  | _, _, .commit name owner _ guard next, config =>
      (∃ value, guard.predicts (sourceObserve owner config.state) value = true) ∧
      ∀ value, guard.predicts (sourceObserve owner config.state) value = true →
        GuardsSatisfiableFrom next (commitSuccessor name guard config (some (.success value)))
  | _, _, .reveal published _ _ _ source _ next, config =>
      GuardsSatisfiableFrom next (revealSuccessor published source config true)

namespace ProtocolView

/-- **The actions that the rules offer** at a program point: a predicted value at a commit, opening
at a reveal. A player may do nothing instead if `omits` says so, and at a commit also if no value is
predicted. -/
def offered (omits : Bool) (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolView who program →
      Set (OwnAction Player L)
  | _, _, .ret _ => fun _ => ∅
  | _, _, .sample _ _ _ next => Sum.elim (fun _ => ∅) (offered omits who next)
  | _, _, .commit (payload := payload) name owner _ guard next =>
      Sum.elim
        (fun view => {action | ∃ choice : Option (L.Val payload),
          (∀ value ∈ choice, value ∈ predictedValues who guard view.observation) ∧
            (choice = none → omits = true ∨ predictedValues who guard view.observation = ∅) ∧
              action = .commit owner name payload (choice.map .success)})
        (offered omits who next)
  | _, _, .reveal _ owner name _ _ _ next =>
      Sum.elim
        (fun _ => {action | ∃ opens, (opens = false → omits = true) ∧
          action = .reveal owner name opens})
        (offered omits who next)

omit [IExpr.ResultTypes L] in
/-- It is a player's turn if it owns the instruction and has not failed. -/
theorem turn_iff {owner who : Player} {failed : Finset Player} :
    (if owner ∈ failed then none else some owner) = some who ↔ who = owner ∧ owner ∉ failed := by
  split_ifs with gone
  · exact iff_of_false nofun fun turn => turn.2 gone
  · exact ⟨fun same => ⟨(Option.some.inj same).symm, gone⟩, fun turn => congrArg some turn.1.symm⟩

/-- The local menu for the offered actions. -/
def offeredMenu (omits : Bool) (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (view : ProtocolView who program)
    (choice : Option (OwnAction Player L)) : Prop :=
  match choice with
  | some action => actor who program view = some who ∧ action ∈ offered omits who program view
  | none => actor who program view ≠ some who

/-- The offered actions are source actions under every admission. -/
theorem offered_subset {omits : Bool} (who : Player) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (admission : AdmissionRules program) → (view : ProtocolView who program) →
      offered omits who program view ⊆ available who program admission view
  | _, _, .ret _, _, _ => fun _ impossible => impossible.elim
  | _, _, .sample _ _ _ next, admission, view => by
      cases view with
      | inl _ => exact fun _ impossible => impossible.elim
      | inr later => exact offered_subset who next admission later
  | _, _, .commit _ _ _ _ next, admission, view => by
      cases view with
      | inl _ =>
          rintro action ⟨choice, _, _, rfl⟩
          refine ⟨choice.map .success, ?_, rfl⟩
          cases choice with
          | none => trivial
          | some value => exact AdmissionRule.admits_success _ _
      | inr later => exact offered_subset who next (fun site => admission (some site)) later
  | _, _, .reveal _ _ _ _ _ _ next, admission, view => by
      cases view with
      | inl _ => exact fun _ ⟨opens, _, same⟩ => ⟨opens, same⟩
      | inr later => exact offered_subset who next admission later

/-- What is offered to players who may not omit actions is offered to players who may. -/
theorem offered_mono (omits : Bool) (who : Player) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (view : ProtocolView who program) →
      offered false who program view ⊆ offered omits who program view
  | _, _, .ret _, _ => fun _ impossible => impossible.elim
  | _, _, .sample _ _ _ next, view => by
      cases view with
      | inl _ => exact fun _ impossible => impossible.elim
      | inr later => exact offered_mono omits who next later
  | _, _, .commit _ _ _ _ next, view => by
      cases view with
      | inl _ =>
          exact fun _ ⟨choice, follows, forced, same⟩ =>
            ⟨choice, follows, fun gone => .inr ((forced gone).resolve_left nofun), same⟩
      | inr later => exact offered_mono omits who next later
  | _, _, .reveal _ _ _ _ _ _ next, view => by
      cases view with
      | inl _ =>
          exact fun _ ⟨opens, must, same⟩ => ⟨opens, fun refuses => (nomatch must refuses), same⟩
      | inr later => exact offered_mono omits who next later

theorem offeredMenu_subset (omits : Bool) (who : Player) {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (admission : AdmissionRules program) (view : ProtocolView who program)
    (choice : Option (OwnAction Player L)) (legal : offeredMenu omits who program view choice) :
    menu who program admission view choice := by
  cases choice with
  | none => exact legal
  | some action => exact ⟨legal.1, offered_subset who program admission view legal.2⟩

/-- Whoever acts is offered an action. -/
theorem offered_nonempty (omits : Bool) (who : Player) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (view : ProtocolView who program) → actor who program view = some who →
      (offered omits who program view).Nonempty
  | _, _, .ret _, _, acts => nomatch acts
  | _, _, .sample _ _ _ next, view, acts => by
      cases view with
      | inl _ => cases acts
      | inr later => exact offered_nonempty omits who next later acts
  | _, _, .commit _ _ _ guard next, view, acts => by
      cases view with
      | inl view =>
          by_cases empty : predictedValues who guard view.observation = ∅
          · exact ⟨_, none, nofun, fun _ => .inr empty, rfl⟩
          · obtain ⟨value, predicted⟩ := Set.ne_empty_iff_nonempty.mp empty
            exact ⟨_, some value, fun _ same => Option.some.inj same ▸ predicted, nofun, rfl⟩
      | inr later => exact offered_nonempty omits who next later acts
  | _, _, .reveal _ _ _ _ _ _ next, view, acts => by
      cases view with
      | inl _ => exact ⟨_, true, nofun, rfl⟩
      | inr later => exact offered_nonempty omits who next later acts

theorem offeredMenu_nonempty (omits : Bool) (who : Player) {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O) (view : ProtocolView who program) :
    ∃ choice, offeredMenu omits who program view choice := by
  by_cases acts : actor who program view = some who
  · obtain ⟨action, offered⟩ := offered_nonempty omits who program view acts
    exact ⟨some action, acts, offered⟩
  · exact ⟨none, acts⟩

end ProtocolView

namespace Setup

variable (setup : Setup (Player := Player) (L := L))

/-- A well-formed setup: the initial law binds a value in every commitment variable,
and every guard is satisfiable at every commit the abstract game reaches. -/
structure WellFormed : Prop where
  initialValues : ∀ initial ∈ setup.initialDistribution.support,
    ∀ {x : VarId} {owner : Player} {payload : L.Ty}
      (var : HasVar setup.context x (.commitment owner payload)),
      ∃ value, initial.get var = .success value
  guardsSatisfiable : ∀ initial ∈ setup.initialDistribution.support,
    GuardsSatisfiableFrom setup.program (Config.initial initial)

variable (omits : Bool)

/-- The offered actions at a setup protocol state. -/
def offeredAvailable (state : setup.ProtocolState) (who : Player) : Set (OwnAction Player L) :=
  (setup.protocolObserve who state).elim ∅ (ProtocolView.offered omits who setup.program)

theorem offeredAvailable_subset (admission : AdmissionRules setup.program)
    (state : setup.ProtocolState) (who : Player) :
    setup.offeredAvailable omits state who ⊆
      (setup.disqualificationProtocol admission).available state who := by
  cases state with
  | none => exact fun _ impossible => impossible.elim
  | some state =>
      exact ProtocolView.offered_subset who setup.program admission
        (ProtocolState.observe who setup.program state)

theorem offeredProgress (admission : AdmissionRules setup.program)
    (state : setup.ProtocolState) (_ : ¬ (setup.disqualificationProtocol admission).terminal state)
    : ∃ joint, IsLegalJoint ((setup.disqualificationProtocol admission).active state)
      (setup.offeredAvailable omits state) joint := by
  cases state with
  | none => exact ⟨fun _ => none, fun _ impossible => impossible⟩
  | some state =>
      choose joint legal using fun who => ProtocolView.offeredMenu_nonempty omits who setup.program
        (ProtocolState.observe who setup.program state)
      refine ⟨joint, fun who => ?_⟩
      have member := legal who
      revert member
      cases joint who <;> exact id

/-- **The protocol of a program**: the game with disqualification under the value rule, with the
offered actions. -/
abbrev offeredProtocol : ExecutionProtocol Player :=
  (setup.disqualificationProtocol (AdmissionRules.values setup.program)).restrictAvailable
    (setup.offeredAvailable omits) (setup.offeredAvailable_subset omits _)
    (setup.offeredProgress omits _)

/-- The local menu of offered actions. -/
def offeredMenu (who : Player) : setup.ProtocolView who → Set (Option (OwnAction Player L))
  | none => {choice | choice = none}
  | some view => {choice | ProtocolView.offeredMenu omits who setup.program view choice}

/-- The menu contains exactly the legal choices. -/
theorem mem_offeredMenu (who : Player) (state : setup.ProtocolState)
    (choice : Option (OwnAction Player L)) :
    choice ∈ setup.offeredMenu omits who (setup.protocolObserve who state) ↔
      LegalOption (setup.offeredProtocol omits) state who choice := by
  cases state with
  | none =>
      cases choice with
      | none => exact ⟨fun _ impossible => impossible, fun _ => rfl⟩
      | some action =>
          exact ⟨fun chosen => (nomatch (show some action = none from chosen)),
            fun legal => legal.1.elim⟩
  | some state => cases choice <;> exact Iff.rfl

/-- The menu describes the same legal choices inside every admission rule. -/
theorem offeredMenu_adequate (admission : AdmissionRules setup.program)
    (who : Player) {state : setup.ProtocolState}
    (trace : (setup.offeredProtocol omits).Trace state) (choice : Option (OwnAction Player L)) :
    choice ∈ setup.offeredMenu omits who
        ((setup.disqualificationModel admission).infoOf who
          (restrictAvailable.trace (E := setup.disqualificationProtocol admission)
            (included := setup.offeredAvailable_subset omits admission)
            (progress := setup.offeredProgress omits admission) trace)) ↔
      LegalOption (setup.offeredProtocol omits) state who choice := by
  rw [show (setup.disqualificationModel admission).infoOf who
      (restrictAvailable.trace (E := setup.disqualificationProtocol admission)
        (included := setup.offeredAvailable_subset omits admission)
        (progress := setup.offeredProgress omits admission) trace) =
          setup.protocolObserve who state from setup.protocol_info admission who _]
  exact setup.mem_offeredMenu omits who state choice

/-- **The information model of a program**: the game with disqualification under the value
rule, with the offered actions only. -/
def offeredModel : InformationModel (setup.offeredProtocol omits) :=
  (setup.disqualificationModel (AdmissionRules.values setup.program)).restrictMenu
    (setup.offeredMenu omits)
    (setup.offeredMenu_adequate omits (AdmissionRules.values setup.program))

variable {omits} in
/-- A player observes its view of the current state. -/
theorem offered_info (who : Player) {state : setup.ProtocolState}
    (trace : (setup.offeredProtocol omits).Trace state) :
    (setup.offeredModel omits).infoOf who trace = setup.protocolObserve who state :=
  ((setup.disqualificationModel _).restrictMenu_infoOf _ _ who trace).trans
    (setup.protocol_info _ who _)

theorem offeredMenu_subset (admission : AdmissionRules setup.program) (who : Player)
  (view : setup.ProtocolView who) :
    setup.offeredMenu omits who view ⊆
      (setup.disqualificationModel admission).menu who view := by
  cases view with
  | none => exact fun _ chosen => chosen
  | some view =>
      exact fun choice legal => ProtocolView.offeredMenu_subset omits who setup.program admission
        view choice legal

/-- The game of offered actions embeds into arbitrary sitewise admission,
including the full rule, with the same states and transition laws. -/
def offeredRestriction (admission : AdmissionRules setup.program) :
  (setup.offeredModel omits).ActionRestriction
    (setup.disqualificationModel admission) :=
  (setup.disqualificationModel admission).menuRestriction
    (available := setup.offeredAvailable omits)
    (included := setup.offeredAvailable_subset omits admission)
    (progress := setup.offeredProgress omits admission)
    (setup.offeredMenu omits) (setup.offeredMenu_adequate omits admission)
    (setup.offeredMenu_subset omits admission)

/-- The information model of a program has decision recall. -/
theorem offeredModel_decisionRecall : (setup.offeredModel omits).DecisionRecall :=
  (setup.offeredModel omits).decisionRecall_of_perfectRecall
    ((setup.disqualificationModel _).restrictMenu_perfectRecall _ _
      (setup.protocol_perfectRecall _))

/-- The protocol of the abstract game: nobody may omit an action. -/
abbrev abstractProtocol : ExecutionProtocol Player := setup.offeredProtocol false

/-- **The abstract game.** The game with disqualification under the value
rule, offering only predicted values at commits and the attempt at reveals. -/
abbrev abstractModel : InformationModel setup.abstractProtocol := setup.offeredModel false

/-- The local menu of the abstract game. -/
abbrev abstractMenu (who : Player) : setup.ProtocolView who → Set (Option (OwnAction Player L)) :=
  setup.offeredMenu false who

/-- The abstract game embeds into every game with disqualification. -/
abbrev abstractRestriction (admission : AdmissionRules setup.program) :=
  setup.offeredRestriction false admission

/-- The protocol of the game with omissions. -/
abbrev omissionProtocol : ExecutionProtocol Player := setup.offeredProtocol true

/-- **The game with omissions**: the abstract game with one more choice at every decision, which is
to omit the binding or withhold the opening. -/
abbrev omissionModel : InformationModel setup.omissionProtocol := setup.offeredModel true

/-- The abstract game embeds into the game with omissions. -/
def omissionRestriction : setup.abstractModel.ActionRestriction setup.omissionModel :=
  setup.omissionModel.menuRestriction
    (available := setup.offeredAvailable false)
    (included := fun state who => by
      cases state with
      | none => exact fun _ impossible => impossible.elim
      | some state => exact ProtocolView.offered_mono true who setup.program _)
    (progress := setup.offeredProgress false (.values setup.program))
    (setup.offeredMenu false)
    (fun who _ trace choice => by
      rw [setup.offered_info who]
      exact setup.mem_offeredMenu false who _ choice)
    fun who view => by
      cases view with
      | none => exact fun _ chosen => chosen
      | some view =>
          rintro (_ | action) legal
          · exact legal
          · exact ⟨legal.1, ProtocolView.offered_mono true who setup.program view legal.2⟩

end Setup

end Vegas.SourceProgram
