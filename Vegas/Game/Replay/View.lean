module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Completion
public import Vegas.Game.Replay.StepClosed
public import Vegas.Source.Abstract.FailureChoice

@[expose] public section

/-! # What the ledger shows of the program

The source view of a ledger information state decodes the store that the player sees and its own
completions (`Vegas.projectView`). At a ledger state whose configuration decodes, it is the
player's view of the decoded program point (`Vegas.projectView_observe`). Every history of the
ledger decodes at its completed prefix (`Vegas.protocol_sourceResidual`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  GameTheory.Math.Probability Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))

/-- The source view a ledger player view of the supplied ledger shows `who`:
its masked store read at the length of its completion order, with its own
completions decoded to source actions. It is `none` at a view carrying another
player's identity and where decoding fails. -/
def sourceViewOf (who : Player) (view : (application setup deadlines leaks).PlayerView) :
    setup.ProtocolView who :=
  if same : view.application.who = who then
    let observed : setup.programOrderGraph.PlayerObservation who := same ▸
      view.application.observation
    decodeViewPrefix? who setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program))
      (outputRef setup.program) observed.completionOrder.length observed.store
      (decodeCompletions setup.program
        (observed.ownActions))
      observed.disqualifications
  else none

/-- **The projected source view.** The source view a ledger information state
of the supplied ledger shows its owner: at a decision input, the source view of
its current player view (`Vegas.sourceViewOf`); `none` at a non-decision
input. -/
def projectView (who : Player) : (application setup deadlines leaks).Info → setup.ProtocolView who
  | none => none
  | some (_, view) => sourceViewOf setup deadlines leaks who view

/-- **The projection is the decoded point's view.** At an execution whose
configuration decodes at its completed prefix to a source point, the projected
view of `who`'s observation, whatever its recall, is `who`'s view of that point. -/
theorem projectView_observe (who : Player) (execution : (application setup deadlines
  leaks).Execution)
    (rank : Nat) (ordered : execution.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank execution.application.config = some point)
    (past : List (application setup deadlines leaks).PlayerEntry) :
    projectView setup deadlines leaks who
      (some (past, execution.observe (application setup deadlines leaks) who)) =
      setup.protocolObserve who (some point) := by
  change sourceViewOf setup deadlines leaks who (execution.observe (application setup deadlines
    leaks) who) = _
  unfold sourceViewOf
  rw [dite_eq_left
    (show (execution.observe (application setup deadlines leaks) who).application.who = who from
      rfl)]
  change decodeViewPrefix? who setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program)) (outputRef setup.program)
      (setup.programOrderGraph.playerObserve who
        execution.application.config).completionOrder.length
      (setup.programOrderGraph.playerStore who execution.application.config.store)
      (decodeCompletions setup.program
        ((setup.programOrderGraph.ownCompletions who execution.application.config.history)))
      execution.application.config.disqualifications = _
  rw [EventGraph.playerObserve_completionOrder, List.length_map,
    EventGraph.Config.history_length_of_isPrefix execution.application.config ordered]
  refine (decodeViewPrefix?_playerStore (graph := setup.programOrderGraph) who rank setup.program _
    _ _
    _ _).trans ?_
  exact decodeViewPrefix?_eq_observe who rank setup.program _ [] _ _ _ _ _ point decoded

variable {setup deadlines leaks}

/-- **Every ledger history decodes.** Every configuration of a history of any
response menu of the supplied ledger, under any builder, has a source
residual at some prefix, for every source profile. -/
theorem protocol_sourceResidual (profile : BehavioralProfile setup.program)
    (menu : (application setup deadlines leaks).ResponseMenu) (horizon : Nat)
    (builder : (application setup deadlines leaks).Builder) :
    ∀ {state} (_trace : (menu.protocol (initialDistribution setup) horizon builder).Trace state)
      (control : (application setup deadlines leaks).Control), state = some control →
      ∃ rank,
        Nonempty (SourceResidual setup profile rank control.execution.application.config) := by
  intro state trace control current
  exact SourceResidual.of_rawTrace profile horizon builder
    (menu.toRawTrace (initialDistribution setup) horizon builder trace) control current

/-- The source point decoded from an initialized ledger history retains
provenance of disqualifications, including through automatic completion. -/
theorem publicationsDisqualified_of_decode
    {menu : (application setup deadlines leaks).ResponseMenu} {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    (history : (menu.protocol (initialDistribution setup) horizon builder).History)
    (control : (application setup deadlines leaks).Control) (current : history.state = some control)
    {rank : Nat} (ordered : control.execution.application.config.cut.IsPrefix rank)
    {point : ProtocolState setup.program}
    (decoded : orderedPrefix? setup rank control.execution.application.config = some point) :
    ProtocolState.PublicationsDisqualified setup.program point := by
  obtain ⟨found, ⟨residual⟩, valid⟩ :=
    decodedState_history_of_stepClosed (profile := failureProfile setup.program)
      (property := ProtocolState.PublicationsDisqualified setup.program)
      (fun before joint after holds reached =>
        ProtocolState.publicationsDisqualified_step setup.program before after joint holds reached)
      (fun initial _ => ProtocolState.publicationsDisqualified_entry setup.program
        (Config.initial initial)) menu horizon builder history.trace control current
  have same := EventOrder.Cut.IsPrefix.unique ordered residual.reads.checkpoint.ordered
  subst same
  exact valid point decoded

end Vegas
