module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.LateCompletion
public import Vegas.Game.OnePacket.Choice.IntendedProjection
public import Vegas.Game.OnePacket.History.ForcedPrefix
public import Vegas.Game.OnePacket.Beliefs.HonestForced
public import Vegas.Game.OnePacket.Beliefs.ProjectedDecision

@[expose] public section

/-! # Forced debt-free first activations

**A forced debt-free first activation.** At a history of a first activation of
a forced player, where no player owes a failure at the decoded point, the
configuration is the completed prefix of the site's rank and decodes there to a
point of the intended game reached by the intended game
(`Vegas.firstActivation_history_facts`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)
  [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)]

local notation "onePacketN" =>
  onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon scheduler

omit [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)] in
/-- **A forced debt-free first activation.** At a history of a first activation
of `who` for its pending event, forced for `who` with no player owing a failure
at the decoded point, `who` is deciding at an execution whose recall has never
activated the event, whose configuration is the completed prefix of the site's
rank and decodes there to a point of the intended game reached by the intended
game. -/
theorem firstActivation_history_facts (wellFormed : setup.WellFormed) {who : Player}
    (site : (onePacketN).InformationSite who) {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who site.1 = some event)
    (first : ¬ LateDelivery setup timeouts leaks who site.1)
    (history : (onePacketN).InformationHistory who site.1)
    (forced : ForcedState setup timeouts leaks who history.1.state)
    (regular : ∀ point, nativeDecodedState setup timeouts leaks history.1.state = some point →
      ∀ player, ¬ ProtocolState.OwesFailure player setup.program point) :
    ∃ (remaining : Nat) (execution : (application setup timeouts leaks).Execution)
      (point : ProtocolState setup.program),
      history.1.state = some ⟨remaining, some who, execution⟩ ∧
      site.1 = some (execution.logs who, execution.observe (application setup timeouts leaks)
        who) ∧
      (∀ entry ∈ execution.logs who, ¬ ActivatedAt setup timeouts leaks who event entry) ∧
      execution.application.config.cut.IsPrefix (siteRank (timeouts := timeouts) site.1) ∧
      sourceServicePrefix? setup (siteRank (timeouts := timeouts) site.1)
        execution.application.config = some point ∧
      ProtocolState.Intended setup.program point ∧ IntendedReached setup point := by
  let menu := bounds.onePacketMenu timeouts leaks
  obtain ⟨start, observed⟩ := history
  change ForcedState setup timeouts leaks who start.state at forced
  change ∀ point, nativeDecodedState setup timeouts leaks start.state = some point → _ at regular
  have observedState : (application setup timeouts leaks).observe who start.state = site.1 :=
    (menu.info (initialDistribution setup) horizon scheduler who start.trace).symm.trans observed
  rcases startState : start.state with _ | ⟨remaining, actor, execution⟩
  · rw [startState] at forced
    exact forced.elim
  rw [startState] at observedState regular forced
  have actorEq : actor = some who := by
    by_contra different
    simp only [ReactiveApplication.observe, different, ↓reduceIte] at observedState
    rw [← observedState] at pending
    cases pending
  subst actorEq
  simp only [ReactiveApplication.observe, ↓reduceIte] at observedState
  have trace : (menu.protocol (initialDistribution setup) horizon scheduler).Trace
      (some ⟨remaining, some who, execution⟩) := startState ▸ start.trace
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some ⟨remaining, some who, execution⟩) :=
    menu.toRawTrace (initialDistribution setup) horizon scheduler trace
  have pendingAt : pendingEvent setup timeouts leaks who (some (execution.logs who,
      execution.observe (application setup timeouts leaks) who)) = some event := by
    rw [observedState]
    exact pending
  obtain ⟨turn, _, owned, _⟩ := pendingEvent_spec (timeouts := timeouts) pendingAt
  have never : ∀ entry ∈ execution.logs who, ¬ ActivatedAt setup timeouts leaks who event entry :=
    fun entry member activated => first
      ⟨_, _, event, observedState.symm, pending, entry, member, activated⟩
  -- The decoded point is intended and reached by the intended game.
  obtain ⟨point, pointDecoded, forcedPoint⟩ := (forcedState_iff_decodedPoint (timeouts := timeouts)
    _).mp forced
  obtain ⟨found, ordered, _⟩ := pendingAt_history (timeouts := timeouts) rawTrace
  have rankEq : siteRank (timeouts := timeouts) site.1 = found := by
    rw [← observedState]
    change (execution.application.config.history.map EventCompletion.event).length = found
    rw [List.length_map]
    exact EventGraph.Config.history_length_of_isPrefix _ ordered
  have decoded : sourceServicePrefix? setup found execution.application.config = some point :=
    (decodedPoint_eq_of_isPrefix ordered).symm.trans pointDecoded
  obtain ⟨decodedRank, ⟨residual⟩, holds⟩ := decodedState_intended_or_owes (timeouts := timeouts)
    wellFormed
    (failureProfile setup.program) menu horizon scheduler trace _ rfl
  have sameRank := EventOrder.Cut.IsPrefix.unique residual.checkpoint.ordered ordered
  subst sameRank
  have residualDecoded := residual.decode
  generalize residual.lift (ProtocolState.entry residual.program residual.source) = residualPoint
    at residualDecoded
  rw [decoded, Option.some.injEq] at residualDecoded
  subst residualDecoded
  have intendedPoint : ProtocolState.Intended setup.program point := by
    rcases holds point decoded with intendedHere | ⟨player, owed⟩
    · exact intendedHere
    · exact (regular point pointDecoded player owed).elim
  obtain ⟨replay, replayed⟩ := intendedHistory?_isSome_of_debtFree (timeouts := timeouts) wellFormed
    trace _ rfl
    (fun found foundDecoded player => regular found foundDecoded player)
  have reached : IntendedReached setup point :=
    ⟨replay, (intendedHistory?_state (timeouts := timeouts) trace replayed).trans pointDecoded⟩
  have freshOf : ∀ control, ¬ StoreEventFailed control.execution.application.config.store
      event → siteFresh (timeouts := timeouts) who site.1 control := fun control notFailed => by
    simpa only [siteFresh, pending] using notFailed
  rw [rankEq]
  exact ⟨remaining, execution, point, rfl, observedState.symm, never, ordered, decoded,
    intendedPoint, reached⟩

end Vegas
