module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceCompletion
public import Vegas.Game.SourceServiceDecodedDebt
public import Vegas.Source.Exclusion

@[expose] public section

/-! # States at which only the player itself can have failed

The source view of a native information state decodes the store that the player sees and its own
completions (`Vegas.projectView`). At a native state whose configuration decodes, it is the
player's view of the decoded program point (`Vegas.projectView_observe`). Every history of the
runtime decodes at its completed prefix (`Vegas.protocol_sourceResidual`).

A program point is *forced* for a player if no reveal of the player has failed there, and no
other player is excluded or owes a failure (`Vegas.ForcedPoint`). So the player may have bound a
bad value, which nobody has seen yet. An information state is forced if one of its histories
decodes to a forced point (`Vegas.forcedAgent`). Every point of the intended game is forced for
every player (`Vegas.forcedPoint_of_intended`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace ProtocolState

/-- A program point at which a publication written by one of `who`'s reveals
failed. Publications are public, so every player observes it. -/
def RevealFailed (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → Prop
  | _, _, .ret _ => fun _ => False
  | _, _, .sample _ _ _ next => Sum.elim (fun _ => False) (RevealFailed who next)
  | _, _, .commit _ _ _ _ next => Sum.elim (fun _ => False) (RevealFailed who next)
  | _, _, .reveal _ owner _ _ _ _ next =>
      Sum.elim (fun _ => False)
        (fun rest => (owner = who ∧ (base next rest).get .here = .failure) ∨
          RevealFailed who next rest)

/-- A failed reveal is a debt: the player owes, and has paid, a failed reveal. -/
theorem RevealFailed.indebted {who : Player} : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    RevealFailed who program state → Indebted who program state
  | _, _, .ret _, _, failed => failed.elim
  | _, _, .sample _ _ _ next, state, failed => by
      cases state with
      | inl _ => exact failed.elim
      | inr rest => exact RevealFailed.indebted next rest failed
  | _, _, .commit _ _ _ _ next, state, failed => by
      cases state with
      | inl _ => exact failed.elim
      | inr rest => exact RevealFailed.indebted next rest failed
  | _, _, .reveal _ _ _ _ _ _ next, state, failed => by
      cases state with
      | inl _ => exact failed.elim
      | inr rest =>
          rcases failed with own | later
          · exact Or.inl own
          · exact Or.inr (RevealFailed.indebted next rest later)

end ProtocolState

end Vegas.SourceProgram

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  GameTheory.Math.Probability EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section

section Runtime

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

/-- The source view a native player view of the supplied runtime shows `who`:
its masked store read at the length of its completion order, with its own
completions decoded to source actions. It is `none` at a view carrying another
player's identity and where decoding fails. -/
def sourceViewOf (who : Player) (view : (application setup timeouts leaks).PlayerView) :
    setup.ProtocolView who :=
  if same : view.application.who = who then
    let observed : setup.informationGraph.PlayerObservation who := same ▸
      view.application.observation
    decodeViewPrefix? who setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program))
      (outputRef setup.program) observed.completionOrder.length observed.store
      (decodeCompletions setup.program
        (observed.ownActions))
      observed.defaults
  else none

/-- **The projected source view.** The source view a native information state
of the supplied runtime shows its owner: at a decision input, the source view of
its current player view (`Vegas.sourceViewOf`); `none` at a non-decision
input. -/
def projectView (who : Player) : (application setup timeouts leaks).Info → setup.ProtocolView who
  | none => none
  | some (_, view) => sourceViewOf setup timeouts leaks who view

/-- **The projection is the decoded point's view.** At an execution whose
configuration decodes at its completed prefix to a source point, the projected
view of `who`'s observation, whatever its recall, is `who`'s view of that point. -/
theorem projectView_observe (who : Player) (execution : (application setup timeouts
  leaks).Execution)
    (rank : Nat) (ordered : execution.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank execution.application.config = some point)
    (past : List (application setup timeouts leaks).PlayerEntry) :
    projectView setup timeouts leaks who (some (past, execution.observe (application setup timeouts
      leaks) who)) =
      setup.protocolObserve who (some point) := by
  change sourceViewOf setup timeouts leaks who (execution.observe (application setup timeouts leaks)
    who) = _
  unfold sourceViewOf
  rw [dite_eq_left
    (show (execution.observe (application setup timeouts leaks) who).application.who = who from
      rfl)]
  change decodeViewPrefix? who setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program)) (outputRef setup.program)
      (setup.informationGraph.playerObserve who execution.application.config).completionOrder.length
      (setup.informationGraph.playerStore who execution.application.config.store)
      (decodeCompletions setup.program
        ((setup.informationGraph.ownCompletions who execution.application.config.history)))
      execution.application.config.defaults = _
  rw [EventGraph.playerObserve_completionOrder, List.length_map,
    EventGraph.Config.history_length_of_isPrefix execution.application.config ordered]
  refine (decodeViewPrefix?_playerStore (graph := setup.informationGraph) who rank setup.program _
    _ _
    _ _).trans ?_
  exact decodeViewPrefix?_eq_observe who rank setup.program _ [] _ _ _ _ _ point decoded

variable {setup timeouts leaks}

/-- **Every native history decodes.** Every configuration of a history of any
response menu of the supplied runtime, under any scheduler, has a source
residual at some prefix, for every source profile. -/
theorem protocol_sourceResidual (profile : BehavioralProfile setup.program)
    (menu : (application setup timeouts leaks).ResponseMenu) (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler) :
    ∀ {state} (_trace : (menu.protocol (initialDistribution setup) horizon scheduler).Trace state)
      (control : (application setup timeouts leaks).Control), state = some control →
      ∃ rank,
        Nonempty (SourceResidual setup profile rank control.execution.application.config) := by
  intro state trace control current
  exact SourceResidual.of_rawTrace profile horizon scheduler
    (menu.toRawTrace (initialDistribution setup) horizon scheduler trace) control current

/-- The source point decoded from an initialized native history retains
publication-default provenance, including through automatic completion. -/
theorem publicationsDefaulted_of_decode
    {menu : (application setup timeouts leaks).ResponseMenu} {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler}
    (history : (menu.protocol (initialDistribution setup) horizon scheduler).History)
    (control : (application setup timeouts leaks).Control) (current : history.state = some control)
    {rank : Nat} (ordered : control.execution.application.config.cut.IsPrefix rank)
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup rank control.execution.application.config = some point) :
    ProtocolState.PublicationsDefaulted setup.program point := by
  obtain ⟨found, ⟨residual⟩, valid⟩ :=
    decodedState_history_of_stepClosed (profile := failureProfile setup.program)
      (property := ProtocolState.PublicationsDefaulted setup.program)
      (fun before joint after holds reached =>
        ProtocolState.publicationsDefaulted_step setup.program before after joint holds reached)
      (fun initial _ => ProtocolState.publicationsDefaulted_entry setup.program
        (Config.initial initial)) menu horizon scheduler history.trace control current
  have same := EventOrder.Cut.IsPrefix.unique ordered residual.checkpoint.ordered
  subst same
  exact valid point decoded

variable (setup timeouts)

/-- **A forced source point for `who`.** No reveal of `who` has failed, and
every other player is neither excluded nor owes a failed reveal. `who` itself
may hold bad bindings: it may be indebted to a guard, or hold a failed binding. -/
def ForcedPoint (who : Player) (point : ProtocolState setup.program) : Prop :=
  ¬ ProtocolState.RevealFailed who setup.program point ∧
    ∀ other, other ≠ who →
      ¬ ProtocolState.Excluded other setup.program point ∧
        ¬ ProtocolState.OwesFailure other setup.program point

variable (leaks)

/-- An initialized native state whose configuration decodes at its completed
prefix to a forced source point for `who`. -/
def ForcedState (who : Player) : (application setup timeouts leaks).ProtocolState → Prop
  | none => False
  | some control => ∃ rank point, control.execution.application.config.cut.IsPrefix rank ∧
      sourceServicePrefix? setup rank control.execution.application.config = some point ∧
      ForcedPoint setup who point

variable {setup timeouts leaks}

/-- **The forced region.** An information state of `who` is forced when some
native history at it is in a forced state for `who`. This is a property of the
information state alone. -/
def forcedAgent (menu : (application setup timeouts leaks).ResponseMenu)
    (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler) (who : Player)
    (info : (menu.information initial horizon scheduler).InfoState who) : Prop :=
  ∃ history : (menu.protocol initial horizon scheduler).History,
    (menu.information initial horizon scheduler).infoOf who history.trace = info ∧
      ForcedState setup timeouts leaks who history.state

/-- A history in a forced state makes its information state forced. -/
theorem forcedAgent_of_history {menu : (application setup timeouts leaks).ResponseMenu}
    {initial : PMF (application setup timeouts leaks).State} {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler} {who : Player}
    (history : (menu.protocol initial horizon scheduler).History)
    (forced : ForcedState setup timeouts leaks who history.state) :
    forcedAgent (timeouts := timeouts) menu initial horizon scheduler who
      ((menu.information initial horizon scheduler).infoOf who history.trace) :=
  ⟨history, rfl, forced⟩

end Runtime

end

section Intended

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}

/-- **Intended points are forced** for every player. -/
theorem forcedPoint_of_intended (who : Player) {point : ProtocolState setup.program}
    (intended : ProtocolState.Intended setup.program point) : ForcedPoint setup who point :=
  ⟨fun failed => ProtocolState.Intended.not_owesFailure who setup.program point intended
      (Or.inl (ProtocolState.RevealFailed.indebted setup.program point failed)),
    fun other _ => ⟨ProtocolState.not_excluded_of_intended other setup.program point intended,
      ProtocolState.Intended.not_owesFailure other setup.program point intended⟩⟩

end Intended

end Vegas
