module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Protocol.StateHistory
public import Vegas.Game.Program.AbstractPreservation
public import Vegas.Game.Replay.View
public import Vegas.Ledger.Audit.OnePacketMenu
public import Vegas.Source.Abstract.StateHistory

@[expose] public section

/-! # The program history that a ledger history replays

A ledger state decodes to a program point, read off its completed prefix
(`Vegas.decodedPoint`). The initial state decodes to the entry of the program
(`Vegas.decodedPoint_initial`), and a completed event advances the point by a step of the program
(`Vegas.decodedPoint_step`). The actor of the decoded point is the owner of the ready event
(`Vegas.decodedPoint_actor`).

The *replay* of a ledger state is the history of the program that ends in the decoded point
(`Vegas.programHistory?`). A state of a program determines its history, so there is at most one.
There is none if the completed events are not those of a play of the program, for instance if a
player has omitted an action that it may not omit. A player who is activated knows its view of the
decoded point (`Vegas.projectView_of_infoOf`).
-/

noncomputable section

namespace Vegas.SourceProgram.ProtocolState

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- **A source step reads only the acting player's choice.** Stepping with one
choice for every player is stepping with that choice for the acting player and
nothing for the others. -/
theorem step_actingJoint : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    (choice : Option (OwnAction Player L)) →
    step program state (fun _ => choice) =
      step program state (fun who =>
        if ProtocolView.actor who program (observe who program state) = some who then choice
        else none)
  | _, _, .ret _, _, _ => rfl
  | _, _, .sample _ _ _ next, state, choice => by
      cases state with
      | inl config => rfl
      | inr rest =>
          simp only [step, Sum.elim_inr, observe, ProtocolView.actor]
          rw [step_actingJoint next rest choice]
  | _, _, .commit _ owner _ _ next, state, choice => by
      cases state with
      | inl config =>
          by_cases inactive : owner ∈ config.disqualified
          · simp [step, observe, ProtocolView.actor, inactive, commitSuccessor]
          · simp [step, observe, ProtocolView.actor, inactive]
      | inr rest =>
          simp only [step, Sum.elim_inr, observe, ProtocolView.actor]
          rw [step_actingJoint next rest choice]
  | _, _, .reveal _ owner _ _ _ _ next, state, choice => by
      cases state with
      | inl config =>
          by_cases inactive : owner ∈ config.disqualified
          · simp [step, observe, ProtocolView.actor, inactive, revealSuccessor]
          · simp [step, observe, ProtocolView.actor, inactive]
      | inr rest =>
          simp only [step, Sum.elim_inr, observe, ProtocolView.actor]
          rw [step_actingJoint next rest choice]

end Vegas.SourceProgram.ProtocolState

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction GameTheory.Protocol.InformationModel Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section

variable (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)

/-- A source point at which some history of the abstract game ends. -/
def AbstractReached (point : ProtocolState setup.program) : Prop :=
  ∃ history : setup.abstractProtocol.History, history.state = some point

section Decoding

open Classical in
/-- Read the current source point at the configuration's completed prefix.
The total reader returns none when the cut or typed variables do not decode. -/
def decodedPoint (config : setup.programOrderGraph.Config) : setup.ProtocolState :=
  if ordered : ∃ rank, config.cut.IsPrefix rank then
    orderedPrefix? setup ordered.choose config
  else none

variable {setup deadlines}

/-- At a completed prefix, the decoded point is the terminal configuration at that prefix. -/
theorem decodedPoint_eq_of_isPrefix {config : setup.programOrderGraph.Config} {rank : Nat}
    (ordered : config.cut.IsPrefix rank) :
    decodedPoint setup config = orderedPrefix? setup rank config := by
  have exists_ordered : ∃ rank, config.cut.IsPrefix rank := ⟨rank, ordered⟩
  unfold decodedPoint
  rw [dite_eq_left_of_eq_true (eq_true exists_ordered), show exists_ordered.choose = rank from
    EventOrder.Cut.IsPrefix.unique exists_ordered.choose_spec ordered]

/-- A ledger endpoint's decoded source point has exactly its disqualifications. -/
theorem decodedPoint_disqualifications {setup : Setup (Player := Player) (L := L)}
    {config : setup.programOrderGraph.Config} {point : ProtocolState setup.program}
    (decoded : decodedPoint setup config = some point) :
    ProtocolState.disqualifications setup.program point = config.disqualifications := by
  unfold decodedPoint at decoded
  split at decoded
  · exact decodeSourcePrefix?_disqualifications _ _ _ _ _ _ _ _ _ _ decoded
  · cases decoded

/-- Decoding to a regular point certifies that the ledger set of disqualified players is empty. -/
theorem disqualified_eq_empty_of_decodedRegular {setup : Setup (Player := Player) (L := L)}
    {config : setup.programOrderGraph.Config} {point : ProtocolState setup.program}
    (decoded : decodedPoint setup config = some point)
    (regular : ProtocolState.Regular setup.program point) : config.disqualified = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro who present
  apply ProtocolState.not_disqualified_of_regular who setup.program point regular
  rw [ProtocolState.disqualified_eq_disqualifications]
  rw [decodedPoint_disqualifications decoded]
  exact present

/-- At a configuration with a source residual, the decoded point is the
residual's point. -/
theorem decodedPoint_eq {profile : BehavioralProfile setup.program} {rank : Nat}
    {config : setup.programOrderGraph.Config} (residual : SourceResidual setup profile rank config)
    : decodedPoint setup config =
      some (residual.point.lift (ProtocolState.entry residual.program residual.source)) := by
  have ordered : ∃ rank, config.cut.IsPrefix rank := ⟨rank, residual.reads.checkpoint.ordered⟩
  unfold decodedPoint
  rw [dite_eq_left_of_eq_true (eq_true ordered), show ordered.choose = rank from
    EventOrder.Cut.IsPrefix.unique ordered.choose_spec residual.reads.checkpoint.ordered]
  exact residual.decode

/-- **Completing the ready event moves the decoded point by one source step.**
At a configuration with a source residual, completing the ready event with an
action reaches a configuration whose decoded point is in the support of the
source step of the decoded action from the previous decoded point. -/
theorem decodedPoint_step {profile : BehavioralProfile setup.program} {rank : Nat}
    {before : setup.programOrderGraph.Config} (residual : SourceResidual setup profile rank before)
    (event : setup.programOrderGraph.EventId) (ready : before.cut.Ready event)
    (action : setup.programOrderGraph.Action event) (after : setup.programOrderGraph.Config)
    (member : after ∈ (before.step event ready action).support) :
    ∃ point next, decodedPoint setup before = some point ∧
      decodedPoint setup after = some next ∧
      next ∈ (ProtocolState.step setup.program point
        (fun _ => decodeEventAction setup.program event action)).support := by
  obtain ⟨next, reached⟩ := residual.step event ready action after member
  exact ⟨_, _, decodedPoint_eq residual, decodedPoint_eq next, reached⟩

end Decoding

section Joint

/-- **The acting joint** of a source choice at a setup state: the choice for the
acting player and nothing for the others; nothing for anybody before setup. -/
def actingJoint : setup.ProtocolState → Option (OwnAction Player L) →
    Player → Option (OwnAction Player L)
  | none, _ => fun _ => none
  | some point, choice => fun who =>
      if ProtocolView.actor who setup.program (ProtocolState.observe who setup.program point) =
          some who then choice
      else none

/-- The setup step with the acting joint of a choice is the source step with
that choice for everybody. -/
theorem protocolStep_actingJoint (point : ProtocolState setup.program)
    (choice : Option (OwnAction Player L)) :
    setup.protocolStep (some point) (actingJoint setup (some point) choice) =
      (ProtocolState.step setup.program point (fun _ => choice)).map some := by
  rw [ProtocolState.step_actingJoint]
  rfl

end Joint

section Replay

variable (leaks : MessageNetwork.LeakRule Player
    (EnvelopeContent setup.programOrderGraph))

/-- Read the source point of the actual current ledger configuration,
preserving none before initialization. The point may lie outside abstract play. -/
def ledgerDecodedState : (application setup deadlines leaks).ProtocolState → setup.ProtocolState
  | none => none
  | some control => decodedPoint setup control.execution.application.config

/-- **The history of the program that the contract has played**: the one that ends in the decoded
point. There is at most one (`Vegas.SourceProgram.Setup.offered_state_injective`), and none if the
completed events are not those of a play of the program. -/
def programHistory? {omits : Bool} (state : (application setup deadlines leaks).ProtocolState) :
    Option (setup.offeredProtocol omits).History :=
  (setup.offeredProtocol omits).historyAt? (ledgerDecodedState setup deadlines leaks state)

variable {setup deadlines leaks}

theorem programHistory?_eq_some {omits : Bool}
    {state : (application setup deadlines leaks).ProtocolState}
    {history : (setup.offeredProtocol omits).History} :
    programHistory? setup deadlines leaks state = some history ↔
      history.state = ledgerDecodedState setup deadlines leaks state :=
  historyAt?_eq_some setup.offered_state_injective

variable [Fintype Player] {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

/-- **The projected view of a player who is activated** is its view of the point that the contract
has reached. -/
theorem projectView_of_infoOf {who : Player} {past : List (application setup deadlines
  leaks).PlayerEntry}
    {view : (application setup deadlines leaks).PlayerView}
    (onLedger : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).History)
    (seen : ((bounds.onePacketMenu deadlines leaks).information (initialDistribution setup) horizon
      builder).infoOf who onLedger.trace =
      some (past, view)) :
    projectView setup deadlines leaks who (some (past, view)) =
      setup.protocolObserve who (ledgerDecodedState setup deadlines leaks onLedger.state) := by
  obtain ⟨state, trace⟩ := onLedger
  have observed : ((bounds.onePacketMenu deadlines leaks).information
    (initialDistribution setup) horizon
      builder).infoOf who trace = (application setup deadlines leaks).observe who state :=
    (bounds.onePacketMenu deadlines leaks).info (initialDistribution setup) horizon builder who
      trace
  rw [observed] at seen
  cases state with
  | none => cases seen
  | some control =>
      by_cases active : control.actor = some who
      · simp only [ReactiveApplication.observe, active, ↓reduceIte] at seen
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj seen)
        obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (deadlines := deadlines)
          (failureProfile setup.program)
          (bounds.onePacketMenu deadlines leaks) horizon builder trace control rfl
        change _ = setup.protocolObserve who (decodedPoint setup _)
        rw [decodedPoint_eq residual, projectView_observe setup deadlines leaks who
          control.execution rank
          residual.reads.checkpoint.ordered _ residual.decode]
      · simp [ReactiveApplication.observe, active] at seen

end Replay

end

section Actor

/-- Any decoded ready point uses the graph's disqualification filter, including raw states. -/
theorem decodedPoint_actor {setup : Setup (Player := Player) (L := L)} (who : Player)
    {config : setup.programOrderGraph.Config} {event : setup.programOrderGraph.EventId}
    (ready : config.cut.Ready event) {point : ProtocolState setup.program}
    (decoded : decodedPoint setup config = some point) :
    ProtocolView.actor who setup.program (ProtocolState.observe who setup.program point) =
      (setup.programOrderGraph.actor? event).filter
        (fun owner => decide (owner ∉ config.disqualified))
        := by
  unfold decodedPoint at decoded
  split at decoded
  · rename_i ordered
    have current : config.cut.IsPrefix event.val :=
      ⟨event.isLt.le, fun query =>
        setup.programOrderGraph.sequentialize_mem_completed_iff_lt_of_ready _ ready⟩
    have rank : event.val = ordered.choose := current.unique ordered.choose_spec
    have inside : ordered.choose < eventCount setup.program := rank ▸ event.isLt
    have actor := decodeSourcePrefix?_actor who ordered.choose setup.program _ _ _ _ _ _ _ point
      decoded inside
    rw [actor, eventOwner?_eq_actor]
    have same : event = ⟨ordered.choose, inside⟩ := Fin.ext rank
    subst same
    rfl
  · cases decoded

end Actor

section Start

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}

/-- The decoded point of the ledger initial state of a setup draw is the entry
point of that draw. -/
theorem decodedPoint_initial (initial : State L setup.context) :
    decodedPoint setup (Ledger.State.initial (graph := setup.programOrderGraph)
      (setup.eventInputs initial)).config =
      some (ProtocolState.entry setup.program (Config.initial initial)) :=
  decodedPoint_eq (SourceResidual.initial setup (failureProfile setup.program) initial)

end Start

end Vegas
