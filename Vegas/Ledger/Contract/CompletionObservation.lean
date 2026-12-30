module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Basic
public import Vegas.Ledger.Contract.AutomaticCompletion
public import Vegas.EventGraph.Information.ObservationStep

@[expose] public section

/-! # Ledger observations of paired graph completions -/

noncomputable section

namespace Vegas.Ledger

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- Freezing a common handle preserves equality of one player's candidate
catalogue. The two foreign catalogues need not agree. -/
theorem candidates_accept_observe_congr
    (left right : CommitmentCandidates Player (CandidateSlot graph) (Raw L))
    (viewer : Player) (candidate : Handle graph)
    (observations : (fun slot => left.lookup (viewer, slot)) =
      fun slot => right.lookup (viewer, slot)) :
    (fun slot => (left.freeze candidate).lookup (viewer, slot)) =
      fun slot => (right.freeze candidate).lookup (viewer, slot) := by
  funext slot
  by_cases same : (viewer, slot) = candidate
  · subst candidate
    rw [CommitmentCandidates.lookup_freeze_self, CommitmentCandidates.lookup_freeze_self,
      congrFun observations slot]
  · rw [CommitmentCandidates.lookup_freeze_other _ _ _ same,
      CommitmentCandidates.lookup_freeze_other _ _ _ same, congrFun observations slot]

/-- Equal ledger player views remain equal when the same public acceptance
variable and opaque candidate handle are installed on both sides. -/
theorem State.acceptHandle_playerView_congr (left right : State graph) (viewer : Player)
    (views : left.playerView viewer = right.playerView viewer)
    (field : graph.Field) (candidate : Handle graph) :
    ({ left with
        accepted := Function.update left.accepted field (some candidate)
        candidates := left.candidates.freeze candidate } : State graph).playerView viewer =
      ({ right with
          accepted := Function.update right.accepted field (some candidate)
          candidates := right.candidates.freeze candidate } : State graph).playerView viewer := by
  have publicEq := congrArg PlayerView.publicView views
  have observed := left.playerView_observation_eq right viewer views
  have candidatesEq := candidates_accept_observe_congr left.candidates right.candidates
    viewer candidate (congrArg PlayerView.candidates views)
  have acceptedEq := congrArg PublicView.accepted publicEq
  have publicObserved := congrArg PublicView.observation publicEq
  have clockEq := congrArg PublicView.clock publicEq
  have readySinceEq := congrArg PublicView.readySince publicEq
  unfold State.playerView State.publicView
  congr 1
  congr 1
  exact congrArg (fun accepted => Function.update accepted field (some candidate)) acceptedEq

/-- A completion's public result, disqualification entry and own action determine its
observation effect. Ledger clocks add no dependence on foreign hidden bindings. -/
theorem State.complete_playerView_congr (left right : State graph) (viewer : Player)
    (publicEq : left.publicView = right.publicView)
    (observationEq : graph.playerObserve viewer left.config =
      graph.playerObserve viewer right.config)
    (candidatesEq : (fun slot => left.candidates.lookup (viewer, slot)) =
      fun slot => right.candidates.lookup (viewer, slot))
    (event : graph.EventId) (leftReady : left.config.cut.Ready event)
    (rightReady : right.config.cut.Ready event)
    (leftAction rightAction : graph.Action event)
    (leftValue rightValue : (graph.outputLayout event).Value)
    (values : graph.fieldVisibleTo viewer (.inr event) → leftValue = rightValue)
    (actions : graph.actor? event = some viewer → leftAction = rightAction)
    (publicEffect :
      (EventGraph.completion graph event
        (left.config.actualDecision event leftAction) leftValue).newlyDisqualified =
      (EventGraph.completion graph event
        (right.config.actualDecision event rightAction) rightValue).newlyDisqualified) :
    (left.complete event leftReady leftAction leftValue).playerView viewer =
      (right.complete event rightReady rightAction rightValue).playerView viewer := by
  have observed := playerObserve_complete_congr viewer left.config right.config observationEq
    event leftReady rightReady leftAction rightAction leftValue rightValue values actions
    publicEffect
  have publicObserved := publicObserve_eq_of_playerObserve_eq viewer _ _ observed
  have cuts := cut_eq_of_completionOrder_eq _ _
    (congrArg EventPlayerObservation.completionOrder observed)
  have acceptedEq := congrArg PublicView.accepted publicEq
  have clockEq := congrArg PublicView.clock publicEq
  have readySinceEq := congrArg PublicView.readySince publicEq
  have nextSince :
      State.refreshReady (left.config.complete event leftReady leftAction leftValue)
          left.clock left.readySince =
        State.refreshReady (right.config.complete event rightReady rightAction rightValue)
          right.clock right.readySince := by
    funext query
    simp only [State.refreshReady, cuts]
    rw [show left.clock = right.clock from clockEq,
      show left.readySince = right.readySince from readySinceEq]
  have nextPublic : (left.complete event leftReady leftAction leftValue).publicView =
      (right.complete event rightReady rightAction rightValue).publicView := by
    unfold State.publicView State.complete
    congr 1
  unfold State.playerView
  change PlayerView.mk viewer _ _ _ = PlayerView.mk viewer _ _ _
  rw [nextPublic]
  dsimp only [State.complete]
  rw [observed, candidatesEq]

end Vegas.Ledger

namespace Vegas.Ledger.State

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- Automatic eligibility depends only on the publicly retained frontier and disqualifications. -/
theorem automaticReady_congr (left right : State graph) (viewer : Player)
    (views : left.playerView viewer = right.playerView viewer) (event : graph.EventId) :
    left.AutomaticReady event ↔ right.AutomaticReady event := by
  have observations := left.playerView_observation_eq right viewer views
  have cuts := cut_eq_of_completionOrder_eq left.config right.config
    (congrArg EventPlayerObservation.completionOrder observations)
  have disqualifications : left.config.disqualified = right.config.disqualified :=
    congrArg EventPlayerObservation.disqualified observations
  unfold AutomaticReady
  rw [cuts, disqualifications]

/-- Paired mechanical failure completions reveal no extra hidden information. -/
theorem completeFailure_playerView_congr (left right : State graph) (viewer : Player)
    (views : left.playerView viewer = right.playerView viewer) (event : graph.EventId)
    (leftReady : left.config.cut.Ready event) (rightReady : right.config.cut.Ready event) :
    (left.completeFailure event leftReady).playerView viewer =
      (right.completeFailure event rightReady).playerView viewer := by
  have publicEq := congrArg PlayerView.publicView views
  have observations := left.playerView_observation_eq right viewer views
  have candidatesEq := congrArg PlayerView.candidates views
  have disqualifications : left.config.disqualified = right.config.disqualified :=
    congrArg EventPlayerObservation.disqualified observations
  cases node : nodeView graph event with
  | bind owner payload outputEq codeEq =>
      simp only [completeFailure, node]
      apply complete_playerView_congr left right viewer publicEq observations candidatesEq
        event leftReady rightReady
      · exact fun _ => rfl
      · exact fun _ => rfl
      · rw [left.config.completion_bind_none_newlyDisqualified event owner payload outputEq codeEq,
          right.config.completion_bind_none_newlyDisqualified event owner payload outputEq codeEq,
          disqualifications]
  | resolve owner payload binding checks outputEq codeEq =>
      simp only [completeFailure, node]
      apply complete_playerView_congr left right viewer publicEq observations candidatesEq
        event leftReady rightReady
      · exact fun _ => rfl
      · exact fun _ => rfl
      · rw [left.config.completion_resolve_newlyDisqualified event owner payload binding checks
          outputEq codeEq, right.config.completion_resolve_newlyDisqualified event owner payload
          binding checks outputEq codeEq, disqualifications]
  | sample payload law outputEq codeEq =>
      simpa only [completeFailure, node] using views

/-- Paired automatic completions preserve the viewer's complete ledger view. -/
theorem completeAutomatic_playerView_congr (left right : State graph) (viewer : Player)
    (views : left.playerView viewer = right.playerView viewer) (event : graph.EventId)
    (leftEligible : left.AutomaticReady event) (rightEligible : right.AutomaticReady event) :
    (left.completeAutomatic event leftEligible).playerView viewer =
      (right.completeAutomatic event rightEligible).playerView viewer :=
  completeFailure_playerView_congr left right viewer views event leftEligible.1 rightEligible.1

private theorem choose_eq_of_predicate_eq {α : Type} (left right : α → Prop)
    (same : left = right) (leftExists : ∃ value, left value)
    (rightExists : ∃ value, right value) :
    Classical.choose leftExists = Classical.choose rightExists := by
  cases same
  rfl

/-- Bounded automatic completion is a congruence of the complete ledger player view. -/
theorem drainFuel_playerView_congr (fuel : Nat) (left right : State graph) (viewer : Player)
    (views : left.playerView viewer = right.playerView viewer) :
    (drainFuel fuel left).playerView viewer = (drainFuel fuel right).playerView viewer := by
  induction fuel generalizing left right with
  | zero => exact views
  | succ fuel ih =>
      have predicates : left.AutomaticReady = right.AutomaticReady := by
        funext event
        exact propext (automaticReady_congr left right viewer views event)
      by_cases leftPending : ∃ event, left.AutomaticReady event
      · have rightPending : ∃ event, right.AutomaticReady event := by
          rwa [← predicates]
        have chosen := choose_eq_of_predicate_eq left.AutomaticReady right.AutomaticReady
          predicates leftPending rightPending
        simp only [drainFuel, dite_eq_left leftPending, dite_eq_left rightPending]
        apply ih
        have rightEligible : right.AutomaticReady (Classical.choose leftPending) := by
          rw [chosen]
          exact Classical.choose_spec rightPending
        have paired := completeAutomatic_playerView_congr left right viewer views
          (Classical.choose leftPending) (Classical.choose_spec leftPending) rightEligible
        simpa only [chosen] using paired
      · have rightClear : ¬ ∃ event, right.AutomaticReady event := by
          rwa [← predicates]
        simpa only [drainFuel, dite_eq_right leftPending, dite_eq_right rightClear] using views

/-- Full automatic completion uses the same public fuel and preserves equal ledger views. -/
theorem drain_playerView_congr (left right : State graph) (viewer : Player)
    (views : left.playerView viewer = right.playerView viewer) :
    left.drain.playerView viewer = right.drain.playerView viewer := by
  have observations := left.playerView_observation_eq right viewer views
  have cuts := cut_eq_of_completionOrder_eq left.config right.config
    (congrArg EventPlayerObservation.completionOrder observations)
  have fuel : left.config.remaining = right.config.remaining := by
    unfold EventGraph.Config.remaining
    rw [cuts]
  unfold drain
  rw [fuel]
  exact drainFuel_playerView_congr _ left right viewer views

end Vegas.Ledger.State
