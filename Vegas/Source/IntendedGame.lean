module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.GuardPrediction
public import Vegas.Source.SetupProtocolRecall
public import GameTheoryExtensions.Protocol.MenuRestriction

@[expose] public section

/-! # The intended game

The intended game of a source program is its source game in which every owned
commitment holds a value the guard accepts and every owned reveal opens. At an
owner's commit it offers only the values the guard is predicted to accept from
the owner's observation (`Vegas.SourceGuard.predicts`); at an owner's reveal it
offers only opening.

There is a second game in which a player may also omit what it is asked to do: commit to nothing,
or not open. Everything that the two games share is stated for both at once: the parameter
`omits` of `Vegas.SourceProgram.Setup.offeredProtocol` and
`Vegas.SourceProgram.Setup.offeredModel` says whether players may omit an action. The intended
game is the one with `omits := false`.

The menus are restrictions of the source menus under the value interface, so the model is a menu
restriction of the source information model and embeds into it
(`Vegas.SourceProgram.Setup.offeredRestriction`).

The definitions are total: where no value is predicted to be accepted and players may not omit a
commitment, the commit menu is the full value menu. A well-formed setup
(`Vegas.SourceProgram.Setup.WellFormed`) never reaches such a commit: every
guard is satisfiable at every commit the intended game reaches, given its
author's observation, and the initial law binds a value in every commitment
cell.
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

/-- The values the intended game offers at a commit: the predicted values, or
every value when none is predicted. -/
def intendedValues (who : Player) (guard : SourceGuard L Γ owner name payload)
    (observation : SourceObservation L who Γ) : Set (L.Val payload) :=
  {value | value ∈ predictedValues who guard observation ∨
    predictedValues who guard observation = ∅}

omit [DecidableEq Player] [IExpr.ResultTypes L] in
theorem intendedValues_nonempty (who : Player) (guard : SourceGuard L Γ owner name payload)
    (observation : SourceObservation L who Γ) :
    ∃ value, value ∈ intendedValues who guard observation := by
  by_cases empty : predictedValues who guard observation = ∅
  · exact ⟨L.someValue payload, Or.inr empty⟩
  · obtain ⟨value, predicted⟩ := Set.ne_empty_iff_nonempty.mp empty
    exact ⟨value, Or.inl predicted⟩

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- At the owner's own observation, the predicted values are those the guard is
predicted to accept. -/
theorem mem_predictedValues_self (guard : SourceGuard L Γ owner name payload)
    (observation : SourceObservation L owner Γ) (value : L.Val payload) :
    value ∈ predictedValues owner guard observation ↔ guard.predicts observation value = true :=
  ⟨fun predicted => predicted rfl, fun accepted same => by cases same; exact accepted⟩

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- Once some value is predicted to be accepted, the intended values at the
owner's observation are exactly the predicted ones. -/
theorem mem_intendedValues_self (guard : SourceGuard L Γ owner name payload)
    (observation : SourceObservation L owner Γ)
    (satisfiable : ∃ value, guard.predicts observation value = true) (value : L.Val payload) :
    value ∈ intendedValues owner guard observation ↔ guard.predicts observation value = true := by
  obtain ⟨witness, accepted⟩ := satisfiable
  have nonempty : predictedValues owner guard observation ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr
      ⟨witness, (mem_predictedValues_self guard observation _).mpr accepted⟩
  exact (or_iff_left nonempty).trans (mem_predictedValues_self guard observation value)

end Values

/-- Every guard is satisfiable at every commit the intended game reaches from a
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

/-- The actions the intended game offers at a program point: predicted values
at a commit, opening at a reveal. -/
def intendedAvailable (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolView who program →
      Set (OwnAction Player L)
  | _, _, .ret _ => fun _ => ∅
  | _, _, .sample _ _ _ next => Sum.elim (fun _ => ∅) (intendedAvailable who next)
  | _, _, .commit (payload := payload) name owner _ guard next =>
      Sum.elim
        (fun view => {action | ∃ value ∈ intendedValues who guard view.observation,
          action = .commit owner name payload (some (.success value))})
        (intendedAvailable who next)
  | _, _, .reveal _ owner name _ _ _ next =>
      Sum.elim (fun _ => {.reveal owner name true}) (intendedAvailable who next)

/-- The actions of the game in which players may omit an action: at a commit a predicted value or
nothing, at a reveal opening or not. -/
def withholdingAvailable (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolView who program →
      Set (OwnAction Player L)
  | _, _, .ret _ => fun _ => ∅
  | _, _, .sample _ _ _ next => Sum.elim (fun _ => ∅) (withholdingAvailable who next)
  | _, _, .commit (payload := payload) name owner _ guard next =>
      Sum.elim
        (fun view => {action | ∃ choice : Option (L.Val payload),
          (∀ value ∈ choice, value ∈ predictedValues who guard view.observation) ∧
            action = .commit owner name payload (choice.map .success)})
        (withholdingAvailable who next)
  | _, _, .reveal _ owner name _ _ _ next =>
      Sum.elim (fun _ => {action | ∃ opens, action = .reveal owner name opens})
        (withholdingAvailable who next)

/-- The actions that the rules offer, if players may omit an action or not. -/
def offered (omits : Bool) (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (view : ProtocolView who program) :
    Set (OwnAction Player L) :=
  match omits with
  | false => intendedAvailable who program view
  | true => withholdingAvailable who program view

/-- The local menu for the offered actions. -/
def offeredMenu (omits : Bool) (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (view : ProtocolView who program)
    (choice : Option (OwnAction Player L)) : Prop :=
  match choice with
  | some action => actor who program view = some who ∧ action ∈ offered omits who program view
  | none => actor who program view ≠ some who

/-- The intended actions are source actions under every admission. -/
theorem intendedAvailable_subset (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (admission : CommitmentInterface program) →
    (view : ProtocolView who program) →
      intendedAvailable who program view ⊆ available who program admission view
  | _, _, .ret _, _, _ => fun _ impossible => impossible.elim
  | _, _, .sample _ _ _ next, admission, view => by
      cases view with
      | inl _ => exact fun _ impossible => impossible.elim
      | inr later => exact intendedAvailable_subset who next admission later
  | _, _, .commit _ _ _ _ next, admission, view => by
      cases view with
      | inl _ =>
          rintro action ⟨value, _, rfl⟩
          exact ⟨some (.success value), CommitmentAdmission.admits_success _ _, rfl⟩
      | inr later =>
          exact intendedAvailable_subset who next (fun site => admission (some site)) later
  | _, _, .reveal _ _ _ _ _ _ next, admission, view => by
      cases view with
      | inl _ =>
          rintro action rfl
          exact ⟨true, rfl⟩
      | inr later => exact intendedAvailable_subset who next admission later

theorem withholdingAvailable_subset (who : Player) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (admission : CommitmentInterface program) → (view : ProtocolView who program) →
      withholdingAvailable who program view ⊆ available who program admission view
  | _, _, .ret _, _, _ => fun _ impossible => impossible.elim
  | _, _, .sample _ _ _ next, admission, view => by
      cases view with
      | inl _ => exact fun _ impossible => impossible.elim
      | inr later => exact withholdingAvailable_subset who next admission later
  | _, _, .commit _ _ _ _ next, admission, view => by
      cases view with
      | inl _ =>
          rintro action ⟨choice, _, rfl⟩
          refine ⟨choice.map .success, ?_, rfl⟩
          cases choice with
          | none => trivial
          | some value => exact CommitmentAdmission.admits_success _ _
      | inr later =>
          exact withholdingAvailable_subset who next (fun site => admission (some site)) later
  | _, _, .reveal _ _ _ _ _ _ next, admission, view => by
      cases view with
      | inl _ => exact fun _ => id
      | inr later => exact withholdingAvailable_subset who next admission later

/-- The offered actions are source actions under every admission. -/
theorem offered_subset (omits : Bool) (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (admission : CommitmentInterface program)
    (view : ProtocolView who program) :
    offered omits who program view ⊆ available who program admission view := by
  cases omits
  · exact intendedAvailable_subset who program admission view
  · exact withholdingAvailable_subset who program admission view

theorem offeredMenu_subset (omits : Bool) (who : Player) {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (admission : CommitmentInterface program) (view : ProtocolView who program)
    (choice : Option (OwnAction Player L)) (legal : offeredMenu omits who program view choice) :
    menu who program admission view choice := by
  cases choice with
  | none => exact legal
  | some action => exact ⟨legal.1, offered_subset omits who program admission view legal.2⟩

/-- Whoever acts is offered an action. -/
theorem offered_nonempty (omits : Bool) (who : Player) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (view : ProtocolView who program) → actor who program view = some who →
      (offered omits who program view).Nonempty
  | _, _, .ret _, _, acts => nomatch acts
  | _, _, .sample _ _ _ next, view, acts => by
      cases view with
      | inl _ => cases acts
      | inr later =>
          cases omits
          · exact offered_nonempty false who next later acts
          · exact offered_nonempty true who next later acts
  | _, _, .commit _ _ _ guard next, view, acts => by
      cases view with
      | inl view =>
          cases omits
          · obtain ⟨value, intended⟩ := intendedValues_nonempty who guard view.observation
            exact ⟨_, value, intended, rfl⟩
          · exact ⟨_, none, nofun, rfl⟩
      | inr later =>
          cases omits
          · exact offered_nonempty false who next later acts
          · exact offered_nonempty true who next later acts
  | _, _, .reveal _ _ _ _ _ _ next, view, acts => by
      cases view with
      | inl _ =>
          cases omits
          · exact ⟨_, rfl⟩
          · exact ⟨_, true, rfl⟩
      | inr later =>
          cases omits
          · exact offered_nonempty false who next later acts
          · exact offered_nonempty true who next later acts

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

/-- A well-formed setup: the initial law binds a value in every commitment cell,
and every guard is satisfiable at every commit the intended game reaches. -/
structure WellFormed : Prop where
  initialValues : ∀ initial ∈ setup.initialDistribution.support,
    ∀ {x : VarId} {owner : Player} {payload : L.Ty}
      (cell : HasVar setup.context x (.commitment owner payload)),
      ∃ value, initial.get cell = .success value
  guardsSatisfiable : ∀ initial ∈ setup.initialDistribution.support,
    GuardsSatisfiableFrom setup.program (Config.initial initial)

variable (omits : Bool)

/-- The offered actions at a setup protocol state. -/
def offeredAvailable (state : setup.ProtocolState) (who : Player) : Set (OwnAction Player L) :=
  (setup.protocolObserve who state).elim ∅ (ProtocolView.offered omits who setup.program)

theorem offeredAvailable_subset (admission : CommitmentInterface setup.program)
    (state : setup.ProtocolState) (who : Player) :
    setup.offeredAvailable omits state who ⊆
      (setup.executionProtocol admission).available state who := by
  cases state with
  | none => exact fun _ impossible => impossible.elim
  | some state =>
      exact ProtocolView.offered_subset omits who setup.program admission
        (ProtocolState.observe who setup.program state)

theorem offeredProgress (admission : CommitmentInterface setup.program)
    (state : setup.ProtocolState) (_ : ¬ (setup.executionProtocol admission).terminal state) :
    ∃ joint, IsLegalJoint ((setup.executionProtocol admission).active state)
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

/-- **The protocol of a program**: the source protocol under the value interface with the offered
actions. -/
abbrev offeredProtocol : ExecutionProtocol Player :=
  (setup.executionProtocol (CommitmentInterface.values setup.program)).restrictAvailable
    (setup.offeredAvailable omits) (setup.offeredAvailable_subset omits _)
    (setup.offeredProgress omits _)

/-- The local menu of offered actions. -/
def offeredMenu (who : Player) : setup.ProtocolView who → Set (Option (OwnAction Player L))
  | none => {choice | choice = none}
  | some view => {choice | ProtocolView.offeredMenu omits who setup.program view choice}

/-- The menu describes the same legal choices inside every binding admission interface. -/
theorem offeredMenu_adequate (admission : CommitmentInterface setup.program)
    (who : Player) {state : setup.ProtocolState}
    (trace : (setup.offeredProtocol omits).Trace state) (choice : Option (OwnAction Player L)) :
    choice ∈ setup.offeredMenu omits who
        ((setup.informationModel admission).infoOf who
          (restrictAvailable.trace (E := setup.executionProtocol admission)
            (included := setup.offeredAvailable_subset omits admission)
            (progress := setup.offeredProgress omits admission) trace)) ↔
      LegalOption (setup.offeredProtocol omits) state who choice := by
  rw [show (setup.informationModel admission).infoOf who
      (restrictAvailable.trace (E := setup.executionProtocol admission)
        (included := setup.offeredAvailable_subset omits admission)
        (progress := setup.offeredProgress omits admission) trace) =
          setup.protocolObserve who state from setup.protocol_info admission who _]
  cases state with
  | none =>
      cases choice with
      | none => exact ⟨fun _ impossible => impossible, fun _ => rfl⟩
      | some action =>
          exact ⟨fun chosen => (nomatch (show some action = none from chosen)),
            fun legal => legal.1.elim⟩
  | some state => cases choice <;> exact Iff.rfl

/-- **The information model of a program**: the source information model under the value
interface, with the offered actions only. -/
def offeredModel : InformationModel (setup.offeredProtocol omits) :=
  (setup.informationModel (CommitmentInterface.values setup.program)).restrictMenu
    (setup.offeredMenu omits)
    (setup.offeredMenu_adequate omits (CommitmentInterface.values setup.program))

variable {omits} in
/-- A player observes its view of the current state. -/
theorem offered_info (who : Player) {state : setup.ProtocolState}
    (trace : (setup.offeredProtocol omits).Trace state) :
    (setup.offeredModel omits).infoOf who trace = setup.protocolObserve who state :=
  ((setup.informationModel _).restrictMenu_infoOf _ _ who trace).trans
    (setup.protocol_info _ who _)

theorem offeredMenu_subset (admission : CommitmentInterface setup.program) (who : Player)
  (view : setup.ProtocolView who) :
    setup.offeredMenu omits who view ⊆
      (setup.informationModel admission).menu who view := by
  cases view with
  | none => exact fun _ chosen => chosen
  | some view =>
      exact fun choice legal => ProtocolView.offeredMenu_subset omits who setup.program admission
        view choice legal

/-- The game of offered actions embeds into arbitrary sitewise admission,
including the full forfeiture game, with the same states and transition laws. -/
def offeredRestriction (admission : CommitmentInterface setup.program) :
  (setup.offeredModel omits).ActionRestriction
    (setup.informationModel admission) :=
  (setup.informationModel admission).menuRestriction
    (available := setup.offeredAvailable omits)
    (included := setup.offeredAvailable_subset omits admission)
    (progress := setup.offeredProgress omits admission)
    (setup.offeredMenu omits) (setup.offeredMenu_adequate omits admission)
    (setup.offeredMenu_subset omits admission)

/-- The information model of a program has decision recall. -/
theorem offeredModel_decisionRecall : (setup.offeredModel omits).DecisionRecall :=
  (setup.offeredModel omits).decisionRecall_of_perfectRecall
    ((setup.informationModel _).restrictMenu_perfectRecall _ _ (setup.protocol_perfectRecall _))

/-- **The intended protocol**: nobody may omit an action. -/
abbrev intendedProtocol : ExecutionProtocol Player := setup.offeredProtocol false

/-- **The intended model.** The source information model under the value
interface, offering only predicted values at commits and opening at reveals. -/
abbrev intendedModel : InformationModel setup.intendedProtocol := setup.offeredModel false

/-- The intended local menu. -/
abbrev intendedMenu (who : Player) : setup.ProtocolView who → Set (Option (OwnAction Player L)) :=
  setup.offeredMenu false who

/-- The intended game embeds into every source game. -/
abbrev intendedRestriction (admission : CommitmentInterface setup.program) :=
  setup.offeredRestriction false admission

end Setup

end Vegas.SourceProgram
